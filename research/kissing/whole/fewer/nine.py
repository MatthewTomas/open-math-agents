"""Rational interval certificate for the nine-cycle with circulant Gram."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Assertions required")
B=10**6
def trig(k,c,s):
    # cos(3 theta) = 1/2 at theta=20 deg, -1/2 at 40 and 80 deg.
    def cubic(v):return 8*v**3-6*v*B**2-(1 if k==20 else -1)*B**3
    if k==80:
        assert 0<c<c+1<B//2 and cubic(c)>0>cubic(c+1)
    else:
        assert B//2<c<c+1<B and cubic(c)<0<cubic(c+1)
    assert s>0 and (s-10)**2+(c+1)**2<B*B<(s+10)**2+c*c
    return (c,c+1),(s-10,s+10)
def neg(t):return (-t[1],-t[0])
c20,s20=trig(20,939692,342020)
c40,s40=trig(40,766044,642787)
c80,s80=trig(80,173648,984807)
r=866025
assert 4*r*r<3*B*B<4*(r+1)**2
assert 100*s20[1]<18*(B+c20[0])
assert c20[1]<940000 and c40[0]>766000 and c80[0]>173000
phases=[((B,B),(0,0)),(neg(c20),s20),(c40,neg(s40)),((-B//2,-B//2),(r,r+1)),(c80,neg(s80))]
phases.extend((c,neg(s)) for c,s in reversed(phases[1:]))
def low(y,z,T):
    # Minimum of x^2(1-x^2) on [y/T,z/T] intersect [-1,1], scaled by T^4.
    assert -T<=z and y<=T
    if y<=0<=z:return 0
    a,b=max(-T,y),min(T,z)
    return min(a*a*(T*T-a*a),b*b*(T*T-b*b))
def verify(step=4):
    D=1000;T=B*D*D
    boxes=skips=0
    worst=None
    for h in range(0,180,step):
        J=h+step
        bands=[(D*c[0]-max(h*s[1],J*s[1]),D*c[1]-min(h*s[0],J*s[0])) for c,s in phases]
        gaps=[]
        for j in range(3):
            triple=bands[j::3]
            row=[]
            for L in (triple,[neg(p) for p in triple]):
                a=max(p for p,q in L);b=max(q for p,q in L)
                row.append([(max(a-q,0),b-p) for p,q in L])
            gaps.append(row)
        for lo in range(490,1340,step):
            hi=lo+step
            if any(lo*a>2*T for pair in gaps for row in pair for a,b in row):
                skips+=1;continue
            bound=sum(min(sum(low(T-hi*b,T-lo*a,T) for a,b in row) for row in pair) for pair in gaps)
            ratio=F(2*bound*D**4,9*hi**2*(D*D+J**2)*T**4)
            if worst is None or ratio<worst:worst=ratio
            boxes+=1
    print('tested',boxes,'infeasible',skips,'minimum',worst,float(worst))
    assert worst>F('.06546')>F('.06') and boxes+skips==9585
if __name__=='__main__':verify()
def constants():
    h=lambda a:a**4-a*a/4
    assert h(F('.82'))<F('.30')
    assert F('.94')*F('.89')-F('.173')*F('.11')<F('.82')
    assert F('.766')*F('.89')-F('.94')*F('.11')>F('.5')
    assert F('.5')+F('.44')*F('.72')<F('.82')
    assert F('1.266')*F('.79')>1
    assert F('.5')+F('.44')*F('.79')<F('.848')
    assert F('.49')**2*(1+F('.18')**2)<F('.5')**2
    assert F('1.34')**2>F(16,9)
    assert F('.205')**2>F(1,24) and F('.578')**2>F(1,3)
    assert (1-F('.783')**2)*F(3,2)>F('.06')*F(9,2)
    assert F(3,4)*F(1,9)>F('.06')
    weight=F(5,9);v=weight*F('.06')/2
    u=F(9,2)*F('.72');w=F(9,2)*F('.79')
    upper=9*weight**2*(F(3,4)+2*h(F('.848')))-F(15,4)
    lower=v*2*u*(F('4.2')-weight*w)-2*v*v*w*w/(4*F(5,12))
    assert upper<F('.208')<F('.236')<lower
    print('R upper',upper,float(upper),'R lower',lower,float(lower))
if __name__=='__main__':constants()
