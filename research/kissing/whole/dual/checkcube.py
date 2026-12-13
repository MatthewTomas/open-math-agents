"""Verify a seven-dimensional cube inequality using rational bounds throughout."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import isqrt
import json,sys
if not __debug__:raise RuntimeError('Assertions must be enabled')
D=10**17
def cubic(x):return x**3+x*x-2*x-1
s=Q(124697960371746706,D)
assert cubic(s)<0<cubic(s+Q(1,D)) and 1<s<2
# r_j=2*cos(2*pi*j/7): r_2=r_1^2-2, r_3=-1-r_1-r_2.
r=[Q(2),s,s*s-2,1-s-s*s]
def canon(v):return min(tuple(sign*x for x in p[i:]+p[:i]) for sign in [-1,1] for p in [v,v[::-1]] for i in range(7))
V=sorted({canon(v) for v in product([-1,0,1],repeat=7) if any(v)})
def minimum(a,h,l,u):
    # Global minimum is at an endpoint or in [-sqrt(a/6),sqrt(a/6)].
    # On a slightly shorter central interval use a tangent at a bracketed minimizer.
    f=lambda x:x*x*(a-x*x)+2*h*x
    df=lambda x:2*x*(a-2*x*x)+2*h
    m=min(f(l),f(u))
    b=Q(isqrt(int(a*D*D/6)),D)
    assert b*b<=a/6<(b+Q(1,D))**2 and -1<=l<=u<=1
    # Extend the two central endpoints for the possible slivers of width 1/D.
    for t in [-b,b]:
        if l-Q(1,D)<=t<=u+Q(1,D):
            m=min(m,f(t)-(6+2*abs(h))/D)
    x=max(-b,l);y=min(b,u)
    if x>=y or df(x)>=0 or df(y)<=0:return m
    for _ in range(20):
        z=(x+y)/2
        if df(z)>=0:y=z
        else:x=z
    return min(m,f(x)+df(x)*(y-x))
def check(path):
    R,B,C,U,records=json.loads(Path(path).read_text())
    R,B,C,U=map(Q,(R,B,C,U))
    assert 0<R<1 and 0<B<10 and 0<C<100 and 0<U<=1
    assert 1-U**2>=R
    # Global maximizer is at the endpoints or has absolute value <=U.
    assert 3*U*U+2*U>=(B+2*C)/7-R
    # Rounded version of the positive penalty matrix B*P0+C*P1.
    M=[(B+C*x)/7 for x in r]
    eps=C/D # each cosine coefficient errs by at most 6/D
    it=iter(records)
    count=splits=depth=0
    margin=Q(1000)
    def recurse(bounds,d):
        nonlocal count,splits,depth,margin
        t=next(it)
        if type(t)==int:
            splits+=1
            assert 0<=t<len(bounds)
            l,u=bounds[t];mid=(l+u)/2
            for interval in [(l,mid),(mid,u)]:
                sub=bounds.copy();sub[t]=interval
                recurse(sub,d+1)
            return
        assert len(t)==7 and all(type(z)==int for z in t)
        t=[Q(z,10**8) for z in t]
        h=[sum(M[min(abs(i-j),7-abs(i-j))]*t[j] for j in range(7)) for i in range(7)]
        scale=sum(map(abs,t))
        gap=-sum(x*y for x,y in zip(t,h))-eps*scale*(14+scale)
        rest=iter(bounds)
        for z,y in zip(v,h):
            if z:gap+=-R+2*y*z
            else:gap+=minimum(1-R,y,*next(rest))
        assert gap>0,(v,d,float(gap))
        margin=min(margin,gap);count+=1;depth=max(depth,d)
    for v in V:recurse([(-U,U)]*v.count(0),0)
    stop=object()
    assert next(it,stop) is stop and count==len(V)+splits
    print(path,'exact coefficients',R,B,C,'radius',U,'classes',len(V),'leaves',count,'depth',depth,'margin above',int(margin*10**9),'/ 10^9')
    return R,B,C
if __name__=='__main__':
    for file in sys.argv[1:] or ['fixed.json']:check(file)
