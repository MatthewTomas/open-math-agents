"""Certify an l4 bound for the four-dimensional high Fourier subspace of R^7.
Integer operations only. Neither vertices nor comparison signs use floating point.
"""
from itertools import combinations, combinations_with_replacement, product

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
def orbits(s):
    for x in [s,s[::-1]]:
        for j in range(7):
            y=x[j:]+x[:j]
            yield y
            yield tuple(-t for t in y)
def representatives():
    return sorted({min(orbits(s)) for s in product([-1,1],repeat=7)})
D=10**11
def vertices(s):
    M=[tuple(scale(z,j) for z in col) for col,j in zip(C,s)]
    V=set()
    for fixed in combinations(range(7),4):
        free=[j for j in range(7) if j not in fixed]
        A=[M[j] for j in free]
        denominator=det(*A)
        order=sign(denominator)
        assert order
        positive=scale(denominator,order)
        L,U=interval(positive)
        for bits in product((0,1),repeat=4):
            if sum(bits)==0:continue
            rhs=(O,O,O)
            vertex=[(0,0)]*7
            for j,v in zip(fixed,bits):
                vertex[j]=(v*D,v*D)
                if v:rhs=tuple(sub(a,b) for a,b in zip(rhs,M[j]))
            for i,j in enumerate(free):
                num=scale(det(*(A[:i]+[rhs]+A[i+1:])),order)
                if sign(num)<0 or sign(sub(positive,num))<0:break
                low,high=interval(num)
                vertex[j]=(low*D//U,(high*D+L-1)//L)
            else:
                assert all(0<=a<=b<=D+1 for a,b in vertex)
                V.add(tuple(vertex))
    return sorted(V)

checked=0
for s in representatives():
    V=vertices(s)
    C2={(i,j):sum(a[0]*b[0] for a,b in zip(V[i],V[j]))
        for i,j in combinations_with_replacement(range(len(V)),2)}
    count=0
    for indices in combinations_with_replacement(range(len(V)),4):
        N=sum(a[1]*b[1]*c[1]*d[1] for a,b,c,d in zip(*(V[j] for j in indices)))
        P=sum(C2[i,j] for i,j in combinations(indices,2))
        assert 250*6*N<=237*D*D*P
        count+=1
    checked+=count
    print(''.join('+' if j==1 else '-' for j in s), len(V),'nonzero vertex boxes,',count,'mixed inequalities')
print('Verified',checked,'mixed bounds. Sum fourth powers <= (237/250) sum squares for the unit box.')

# Scalar enclosures for the perturbation argument
from fractions import Fraction as F
def enclosure(a):
    return tuple(F(b,2*S*S) for b in interval(a))
(t1,t2,t3)=[enclosure(C[i][1]) for i in (1,2,3)]
assert F('.623') < t1[0] < t1[1] < F('.624')
assert -F('.223') < t2[0] < t2[1] < -F('.222')
assert -F('.901') < t3[0] < t3[1] < -F('.9009')
a_lo=(1+t2[0]-2*t3[1])/(2*(t1[1]-t3[0]))
a_hi=(1+t2[1]-2*t3[0])/(2*(t1[0]-t3[1]))
assert F('.84601073')<a_lo<a_hi<F('.84601074')
assert F('1.524') < t1[0]-t3[1] < t1[1]-t3[0] < F('1.525')
assert F('.678') < t2[0]-t3[1] < t2[1]-t3[0] < F('.679')
J=F('.00000074')
assert 2*F('1.525')*(a_hi-F('.8460105'))<J
assert 7*J/(2*F('.678')) < F('.000004')
assert 7*J/F('.9009') < F('.0025')**2
assert 7*J < F('.0023')**2
assert (F('.0023')+F('.901')*F('.0025')+F('.000004'))/F('1.524') < F('.0031')
assert F('.0031')+F('.0025')+F('.000004') < F('.00561')
assert 7*F('.0031')/2 < F('.011')
assert 1-a_hi-7*F('.00561')/2 > F('.134')
assert 1-a_lo+7*F('.00561')/2 < F('.174')
assert 7+14*(F('.858')**2+F('.25')+F('.174')**2)<F('21.3')
def H(t): return t**4-t*t/4
assert F(16,7)*(F('.75')+2*(H(F('.846011'))+6*F('.011')**2+H(F('.134'))))-3<F('.223')
assert F('.223') < F(5,12)*F('.8')**2
assert 17*5*2*J < F('.0113')**2
assert 7*F('.263')**2 < F('.7')**2
w=F(8,7)*F('.013')
assert w*(F('29.4')-F(4,7)*F('21.3'))-w*w*F('21.3')/(4*F(5,12))-F(16,7)*F('.0113') > F('.227')
print('All scalar checks passed for C7 mean edge magnitude at least 0.8460105.')
