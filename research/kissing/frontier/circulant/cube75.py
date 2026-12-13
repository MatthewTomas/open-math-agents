"""Finite certificate for seven residual directions with vanishing first harmonic.
Only integer and rational arithmetic. Run directly without Python -O.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Enable assertions to check the certificate.")

# r=2 cos(2pi/7) is the sole root above 1 of r^3+r^2-2r-1.
S = 10**18
lo = 1246979603717467061
hi = lo + 1
def cubic(t):
    return t**3 + t*t*S - 2*t*S**2 - S**3
assert cubic(lo)<0<cubic(hi)
O = (0,0,0)
I = (1,0,0)
r = (0,1,0)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(x,a):return tuple(a*t for t in x)
def mul(x,y):
    # r^3=1+2r-r^2 and r^4=-1-r+3r^2.
    a,b,c=x
    d,e,f=y
    u,v=b*f+c*e,c*f
    return (a*d+u-v,a*e+b*d+2*u-v,a*f+b*e+c*d-u+3*v)
def interval(x):
    a,b,c=x
    z = a*S*S
    return (z+min(b*lo,b*hi)*S+min(c*lo**2,c*hi**2),
            z+max(b*lo,b*hi)*S+max(c*lo**2,c*hi**2))
def sign(x):
    if x==O:return 0
    m,M=interval(x)
    assert m>0 or M<0
    return 1 if m>0 else -1
def det(x,y,z):
    a,b,c=x
    d,e,f=y
    u,v,w=z
    return add(sub(mul(a,sub(mul(e,w),mul(f,v))),mul(b,sub(mul(d,w),mul(f,u)))),
               mul(c,sub(mul(d,v),mul(e,u))))
def rec(a,b):
    L=[a,b]
    while len(L)<7:L.append(sub(mul(r,L[-1]),L[-2]))
    return L
# Columns of the matrix giving constant, cosine and sine constraints.
C=list(zip([I]*7,rec(scale(I,2),r),rec(O,I)))
def det2(x,y):
    return sub(mul(x[0],y[1]),mul(x[1],y[0]))
def canonical(s):
    return min(w[j:]+w[:j] for w in (s,s[::-1]) for j in range(7))
reps=sorted({canonical(s) for s in product([-1,1],repeat=7)})
assert len(reps)==18
D=10**10

# Use a common positive denominator for the unsigned coordinates in a single
# orthant. Positive mean uses two equations. Mean zero uses all three.
def vertices(s):
    V=set()
    for n,determinant in ((2,det2),(3,det)):
        M=[tuple(scale(z,j) for z in col[-n:]) for col,j in zip(C,s)]
        for free in combinations(range(7),n):
            fixed=[j for j in range(7) if j not in free]
            A=[M[j] for j in free]
            denominator=determinant(*A)
            order=sign(denominator)
            assert order
            positive=scale(denominator,order)
            L,U=interval(positive)
            assert U>=L>0
            for bits in product((0,1),repeat=len(fixed)):
                if sum(bits)==0: continue
                rhs=(O,)*n
                numbers=[O]*7
                for j,b in zip(fixed,bits):
                    if b:
                        numbers[j]=positive
                        rhs=tuple(sub(a,c) for a,c in zip(rhs,M[j]))
                for i,j in enumerate(free):
                    num=scale(determinant(*(A[:i]+[rhs]+A[i+1:])),order)
                    if sign(num)<0 or sign(sub(positive,num))<0: break
                    numbers[j]=num
                else:
                    total=O
                    for val,sg in zip(numbers,s): total=add(total,scale(val,sg))
                    if sign(total)<0: continue
                    if n==3: assert total==O
                    lows,highs=[],[]
                    for val in numbers:
                        l,u=interval(val)
                        lows.append(max(0,l*D//U))
                        highs.append(min(D,(u*D+L-1)//L))
                        assert 0<=lows[-1]<=highs[-1]<=D
                        assert highs[-1]-lows[-1]<=2
                    m=interval(total)[0]*D//U
                    assert m>=0
                    V.add((tuple(lows),tuple(highs),m))
    return sorted(V)

# For nonnegative u in a given sign orthant s define
# B(u,v)=.952 <u,v> + .75 <s,u><s,v>/7.
# Each entry of T is <= 3500 D^2 B(u,v).
checked=0
for s in reps:
    V=vertices(s)
    T=[[3332*sum(a*b for a,b in zip(v[0],w[0]))+375*v[2]*w[2]
        for w in V] for v in V]
    count=0
    for i,j,k,l in combinations_with_replacement(range(len(V)),4):
        N=sum(a*b*c*d for a,b,c,d in zip(V[i][1],V[j][1],V[k][1],V[l][1]))
        P=T[i][j]+T[i][k]+T[i][l]+T[j][k]+T[j][l]+T[k][l]
        assert 21000*N<=P*D*D
        count+=1
    checked+=count
    print(''.join('+' if j==1 else '-' for j in s),len(V),'nonzero boxes,',count,'mixed inequalities')
print('Verified',checked,'mixed inequalities with coefficient .048 and mean penalty .75.')

# Scalar comparisons for the energy bound.
def enclosure(a):
    return tuple(F(b,2*S*S) for b in interval(a))
t1,t2,t3=[enclosure(C[i][1]) for i in (1,2,3)]
assert F('.623')<t1[0]<t1[1]<F('.624')
assert -F('.223')<t2[0]<t2[1]<-F('.222')
assert -F('.901')<t3[0]<t3[1]<-F('.9009')
def h(x): return x**4-x*x/4
def R(a,b,c): return F(16,7)*(F(3,4)+2*(h(a)+h(b)+h(c)))-3
a0,a1=F('.81'),F('.846011')
assert R(a0,0,0)<0
# Bounds from lambda0>=0, lambda1>=0
assert (1+t2[1]-2*t3[0])/(2*(t1[0]-t3[1]))<a1
assert (t1[1]-t3[0])/(-t3[1])*2<F('3.39')
assert (a1-a0)*(t1[1]-t3[0])/(t2[0]-t3[1])<F('.1')
assert 2*a0*t1[0]-1-2*F('.4')*t2[1]>-F('.2')*t3[0]
assert 1-2*a0*t2[1]+t3[0]-2*F('.19')*t1[1]>0
assert 1-2*a0*t3[1]+2*F('.4')*t1[0]>0
assert 7+14*(a1**2+F('.25')+F('.19')**2)<F('21.1')
assert R(a1,0,F('.1'))<F('.23')
assert F(32,7)*(4*a0**3-a0/2)>7
assert F('.23')<F(5,12)*F('.8')**2
v=F(2,7)*F('.048')
low=v*(F('29.4')-F(4,7)*F('21.1'))-v*v*F('21.1')/(4*F(5,12))
assert low>F('.235')
assert F(2,7)*5*F('3.39')<5
print('All scalar inequalities passed. Completed-square lower intercept:',low,'> .235.')
