"""Exact scalar interval checks for the first Fourier bound in README.md."""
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
from checkcube import check as cube
from math import isqrt
eps=Q(1,5000)
# Linear relations on the nonconstant modes. Each row has columns a,c.
for k,(aa,cc) in enumerate(zip([('.308','.183','.511'),('1.802','.592','.369'),('.644','.118','.474')],
                              [('1.555','.737','.183'),('.802','.592','.132'),('.199','.474','.328')]),1):
    u,v,w=[cos_pi_over_7((k+2)*m) for m in (1,2,3)]
    x,y,z=[cos_pi_over_7((k-2)*m) for m in (1,2,3)]
    det=w*x-u*z
    a=[(-v*z+w*y)/det,z/(2*det),-w/(2*det)]
    c=[(u*y-v*x)/det,x/(2*det),-u/(2*det)]
    for row,bounds in [(a,aa),(c,cc)]:
        for p,r in zip(row,bounds):assert p.inside(-Q(r),Q(r))
    if k==2:
        # r=f2^*Gf0. Eliminate b[2] from a[2] using this equation.
        R=[2*(-t1*a[i]+t3*c[i]+(t2 if i==0 else 0)) for i in range(3)]
        for v,m in zip([a[0]/R[0],a[1]-a[0]*R[1]/R[0],a[2]-a[0]*R[2]/R[0]],['.436','.2','.467']):
            assert v.inside(-Q(m),Q(m))
g,K=Q('.66173'),Q('.9775')
A,B=Q('.76'),Q('.846011')
def h(x):return x**4-x*x/4
def C(a):return K*K+2*K*a+3*a*a-Q('.25')
S=Q('1.732051')
assert S*S>3 and S>g+K and S<2*K
assert (2*(t1-t3)/(-t3)).inside(0,'3.39')
assert (2*(t2-t3)/(-t3)).inside('1.5',2)
assert ((1+t2-2*t3)/(2*(t1-t3))).inside('.846',B)
assert (2*(t1-t3)).inside(0,'3.05') and (2*(t2-t3)).inside('1.35',2)
assert Q('3.05')*(B-A)<Q('1.35')*Q('.2')
assert Q(16,7)*(Q('.75')+2*(h(g)+(h(K)-h(g))*(A-g)/(K-g)))<3
for a,d,l in product([A,B],[0,Q('.2')],[0,eps]):
    b=Q('.5')-d
    c=(l-1+2*t1*a-2*t2*b)/(2*t3)
    assert c.inside('-.155',0)
    l2=1-2*t2*a+2*t3*b+2*t1*c
    assert l2.u<Q('.65')-Q('.41')*a+Q('2.12')*d
assert Q('.155')**2<Q('.025')
assert Q('.155')+3*Q('.155')**2<Q('.25')
assert K+g+2*A>3 and C(A)>6*(B-g)
assert 12*g*g-Q('.5')>Q('4.75')
# Convex bounds at every vertex of the edge polytope. Candidate slopes
# were chosen numerically. Intercepts are recalculated exactly here.
vertices=[x for x in product([g,K,S-K],repeat=7) if all(x[i-1]+x[i]<=S for i in range(7))]
vertices.append((S/2,)*7)
assert len(vertices)>=310
def vertex(x):
    F=sum(t[(3*(i-j))%7].l*x[i]*x[j] for i,j in product(range(7),repeat=2))/49
    return sum(x)/7,sum(y*y for y in x)/7-2*F,sum(map(h,x))/7-Q('4.75')*F
features=list(map(vertex,vertices))
def cuts(i,slopes):
    return [(m,max(row[i]-m*row[0] for row in features)) for m in map(Q,slopes)]
squares=cuts(1,['1.47057','1.572084','1.559413'])
quartics=cuts(2,['1.698923','.49012','1.430285','1.512961','1.325161','1.238271'])
print('Convex upper bounds checked at',len(vertices),'candidate vertices.')
params=[[Q(2,7)*v for v in cube(n+'.json')] for n in ('fixed','small','medium','weak')]
assert all(Q(4,7)*w0>=Q('.6')*w0*w0 for v,w0,w1 in params)
def root(z):return Q(isqrt(int(z*10**18))+1,10**9)
def sq(z):return z*z
def upper(x,y,d,e):
    Z=Q('3.39')*(B-x)-Q('1.5')*d
    if Z<0:return None
    Y=Q('.65')-Q('.41')*x+Q('2.12')*e
    p0=root(eps*Z);p2=root(eps*Y);p3=root(eps*Q('3.5'))
    a1=Q('.308')*e+Q('.183')*p2+Q('.511')*p0
    a3=Q('.644')*e+Q('.118')*p3+Q('.474')*p2
    c1=Q('1.555')*e+Q('.737')*p2+Q('.183')*p0
    c2=Q('.802')*e+Q('.592')*p3+Q('.132')*eps
    c3=Q('.199')*e+Q('.474')*p3+Q('.328')*p2
    w=2*(a3+e+c3)
    a2=min(Q('1.802')*e+Q('.592')*p3+Q('.369')*eps,
           Q('.436')*root(Z*(Y+w)/2)+Q('.2')*p3+Q('.467')*eps)
    Vc=2*(c1*c1+c2*c2+c3*c3)
    V=min((K-x)*(y-g),2*(a1*a1+a2*a2+a3*a3),2*a3*a3-x*x+min(m*y+n for m,n in squares))
    if V<0:return None
    assert C(y)>=6*V/(K-x)
    E=min(h(y)+C(y)*V-3*V*V/(K-x),Q('4.75')*a3*a3+min(m*y+n for m,n in quartics))
    cm=(box(-1)+2*t1*x-2*t2*(Q('.5')-e))/(2*t3)
    assert cm.u<0
    T=7+14*(y*y+V+Q('.275')+Vc)
    m=max(0,Q('.5')-7*e)
    lhs=Q(16,7)*(Q('.75')+2*(E+min(0,h(cm.u)+Vc/4)-d*m*m*(Q('.5')+m)))-3
    rhs=max([0]+[v*(Q('29.4')-Q(4,7)*T)-Q('4.2')*(w0*Z+2*w1*eps)
                 -Q('.6')*(v*v*T+sq(2*w1*eps)+4*w0*Z*w1*eps)
                 for v,w0,w1 in params])
    return lhs-rhs
def check(x,y,d,e,depth=0):
    gap=upper(x,y,d,e)
    if gap is None:return (1,0,depth)
    if gap<-Q('0.00004'):return (0,1,depth)
    assert depth<21,(float(x),float(y),float(d),float(e),float(gap))
    m,n=(x+y)/2,(d+e)/2
    a,b,c=zip(*(check(a,b,p,q,depth+1)
         for (a,b),(p,q) in product(((x,m),(m,y)),((d,n),(n,e)))))
    return sum(a),sum(b),max(c)
empty,closed,level=check(A,B,Q(0),Q('.2'))
print('Verified',empty,'infeasible and',closed,'strictly excluded rectangles at maximum depth',level)
print('All exact checks passed. First Fourier quantity >',eps)
