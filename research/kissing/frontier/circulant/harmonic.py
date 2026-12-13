"""Exact scalar interval checks for the first Fourier bound in harmonic.md."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions to check the certificate.")

class Box:
    def __init__(self,a,b=None):
        self.l=Q(a)
        self.u=Q(b) if b is not None else self.l
        assert self.l<=self.u
    def __neg__(self): return Box(-self.u,-self.l)
    def __add__(self,other):
        o=box(other)
        return Box(self.l+o.l,self.u+o.u)
    __radd__=__add__
    def __sub__(self,other):return self+(-box(other))
    def __rsub__(self,other):return (-self)+other
    def __mul__(self,other):
        o=box(other)
        v=[s*t for s,t in product([self.l,self.u],[o.l,o.u])]
        return Box(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,other):
        o=box(other)
        assert o.l*o.u>0
        return self*Box(1/o.u,1/o.l)
    def inside(self,low,high):return Q(low)<self.l<=self.u<Q(high)
    def away(self,v):return self.l>Q(v) or self.u<-Q(v)
def box(x): return x if isinstance(x,Box) else Box(x)

r=Box('1.246979603717467061','1.246979603717467062')
def cubic(t):return t**3+t**2-2*t-1
assert cubic(r.l)<0<cubic(r.u)
t1=r/2
t2=(r*r-2)/2
t3=-Q(1,2)-t1-t2
t=[Box(1),t1,t2,t3,t3,t2,t1]
def cos_pi_over_7(j):
    return (1 if j%2==0 else -1)*t[(4*j)%7]
eps=Q(1,10**9)
eta=Q('.00014')
assert 7*eps<(Q('.6')*eta)**2
rho,sig=[0],[0]
for k in (1,2,3):
    a,b,c=[cos_pi_over_7((k+2)*m) for m in (1,2,3)]
    d,e,f=[cos_pi_over_7((k-2)*m) for m in (1,2,3)]
    det=a*f-c*d
    assert det.away('.6')
    rho.append((b*f-c*e)/det)
    sig.append((b*d-a*e)/det)
    print('Mode',k,'rho and sigma (illustrative)',float(rho[-1].l),float(sig[-1].l))
ra=[Q('.308'),Q('1.802'),Q('.644')]
rc=[Q('1.555'),Q('.802'),Q('.199')]
for bounds,exact in [(ra,rho),(rc,sig)]:
    for p,y in zip(bounds,exact[1:]):
        assert y.inside(-p,p)
assert (2*(-t1*rho[2]+t2+t3*sig[2])).away('4.137')
assert (2*(rho[3]+1-sig[3])).inside(0,'3.69')
assert (2*(t1-t3)/(-t3)).inside(0,'3.39')
assert (2*(t2-t3)/(-t3)).inside('1.5',2)
assert ((1+t2-2*t3)/(2*(t1-t3))).inside('.846','.846011')
assert (2*(t1-t3)).inside(0,'3.05')
assert (2*(t2-t3)).inside('1.35',2)
assert Q('3.05')*(Q('.846011')-Q('.76'))<Q('1.35')*Q('.2')

g,K=Q('.646'),Q('.9841')
A,B=Q('.76'),Q('.846011')
def h(x):return x**4-x*x/4
def linear(x):return Q(16,7)*(Q('.75')+2*(h(g)+(h(K)-h(g))*(x-g)/(K-g)))-3
assert linear(A)<0 and linear(B)<1<Q(5,12)*Q('1.8')**2
assert (2*K-g)**2>3*(1-g*g)
for a,d,l in product([A,B],[0,Q('.2')],[0,eps]):
    b=Q('.5')-d
    c=(l-1+2*t1*a-2*t2*b)/(2*t3)
    assert c.inside('-.155',0)
    l2=1-2*t2*a+2*t3*b+2*t1*c
    assert l2.u<Q('.65')-Q('.41')*a+Q('2.12')*d
for a,d,l in product([Q('.835'),B],[0,Q('.01')],[0,eps]):
    b=Q('.5')-d
    c=(l-1+2*t1*a-2*t2*b)/(2*t3)
    assert c.inside('-.155','-.14')
assert Q('.155')**2<Q('.025')
assert Q('.155')+3*Q('.155')**2<Q('.25')
assert h(Q('.14'))+Q('.25')*(Q('6.3')*Q('.01')**2+Q('.0004'))<-Q('.004')
assert K+g+2*A>3
assert (K-g)/2<Q('.17')
assert 2*(t1-t3).u*eta<Q('.00044')
assert 4*eta<Q('.0006')
assert ra[1]**2/Q('4.137')**2<Q('.191')
assert eta+ra[1]*Q('.00044')/Q('4.137')<Q('.00034')
def variance(bounds):return 2*sum(v*v for v in bounds)
def err(bounds):return 4*eta*Q('.2')*sum(bounds)+2*len(bounds)*eta**2
assert variance(ra)<Q('7.52') and err(ra)<Q('.0004')
assert variance(rc)<Q('6.3') and err(rc)<Q('.0004')
other=[ra[0],ra[2]]
assert variance(other)<Q('1.02')
assert err(other)+4*Q('.17')*Q('.00034')<Q('.0004')

# Error in the approximate cube estimate and the completed square.
assert 4-2*Q('.952')<Q('2.1')
assert 2*Q('.952')<Q('2.1')
assert 21*Q('2.1')**2<100
assert (Q(20,7)*2)**2*17*6*2*eps<Q('.003')**2
v=Q(2,7)*Q('.048')
w=Q(2,7)*Q('.75')
assert 4*w/7-w*w/(4*Q(5,12))>0 and Q('4.2')*w==Q('.9')

# Prove the scalar inequality on the whole rectangle by dyadic subdivision.
# For fixed a the polynomial C(a) V - 3 V^2/(K-a) is increasing
# on 0 <= V <= (K-a)(a-g), as its derivative is at least C(A)-6(B-g).
def C(a): return K*K+2*K*a+3*a*a-Q('.25')
assert C(A)>6*(B-g)
def upper_diff(x,y,d,e):
    # x <= a <= y, d <= .5-b <= e
    Z=Q('3.39')*(B-x)-Q('1.5')*d
    if Z<0:return None
    Y=Q('.65')-Q('.41')*x+Q('2.12')*e
    V=min((K-x)*(y-g),Q('7.52')*e*e+Q('.0004'),
          Q('.191')*Z*(Y+Q('3.69')*e+Q('.0006'))+Q('1.02')*e*e+Q('.0004'))
    assert C(y)>=6*V/(K-x)
    T=7+14*(y*y+V+Q('.275')+Q('6.3')*e*e+Q('.0004'))
    loss=Q('.004') if x>=Q('.835') and e<=Q('.01') else 0
    lhs=Q(16,7)*(Q('.75')+2*(h(y)+C(y)*V-3*V*V/(K-x)-loss))-3
    rhs=v*(Q('29.4')-Q(4,7)*T)-Q('.9')*Z-v*v*T/(4*Q(5,12))-Q('.003')
    return lhs-rhs
def check(x,y,d,e,depth):
    upper=upper_diff(x,y,d,e)
    if upper is None:return (1,0,depth)
    if upper<-Q('.001'):return (0,1,depth)
    assert depth<24,(x,y,d,e,upper)
    m,n=(x+y)/2,(d+e)/2
    a,b,c=zip(*(check(a,b,p,q,depth+1)
         for (a,b),(p,q) in product(((x,m),(m,y)),((d,n),(n,e)))))
    return sum(a),sum(b),max(c)
empty,closed,level=check(A,B,Q(0),Q('.2'),0)
print('Verified',empty,'infeasible and',closed,'strictly excluded rectangles at maximum depth',level)
print('All exact comparisons passed. First Fourier quantity > 1/1000000000.')
