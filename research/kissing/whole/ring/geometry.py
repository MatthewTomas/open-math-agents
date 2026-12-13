"""Rational interval bounds for the Gram matrix of the 7-cycle."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

D=10**9
pairs=list(combinations(range(7),2))
edges=[(j,j+1) for j in range(6)]+[(0,6)]
orders=[(pairs.index(edges[0]),pairs.index(e)) for e in edges[1:]]+[(pairs.index(edges[1]),pairs.index(edges[6]))]
# Each pair of incident edges is completed by a nonedge, since no triangle occurs.
wedges=[]
for a,b in combinations(edges,2):
    c=tuple(sorted(set(a)^set(b)))
    if len(c)==2:
        assert c not in edges
        wedges.append((pairs.index(a),pairs.index(b),pairs.index(c)))

def initial():
    lo=[];hi=[]
    for a,b in pairs:
        if (a,b) not in edges:
            lo.append(-D//2);hi.append(D//2);continue
        leaves=[r for r in range(7) if r not in (a,b) and all(tuple(sorted([x,r])) not in edges for x in (a,b))]
        strong=any(e not in edges for e in combinations(leaves,2))
        hi.append(-66173*D//100000 if strong else -D//2)
        cap=9775
        lo.append(-cap*D//10000)
    return lo,hi

def limits():
    lam=F('.00366')
    c=F(3,4)*(F(5,36)-2*lam/3)**2
    b17=17*c-F(7,64)+7*lam/4-7*lam*lam
    assert b17>F('.13431')
    assert 17*F(25,27)/256-28*F(1,96)**2>F('.05844')
    assert F(25,54)<(1-F(5,72))**2
    for a,b in [(F('.25'),F('.15')),(F('.15'),F('.126'))]:
        assert all(a*(x+y)+b*x*y<F('.024') for x in [-2 if b==F('.126') else F('-3.3'),F('.045')] for y in [-2 if b==F('.126') else F('-3.3'),F('.045')])

def tighten(L,U):
    # Only the angle between two incident edges and their opposite pair.
    lo=L.copy();hi=U.copy()
    for _ in range(2):
        changed=False
        for a,b in orders:
            if hi[a]>hi[b]:hi[a]=hi[b];changed=True
            if lo[b]<lo[a]:lo[b]=lo[a];changed=True
            if hi[a]<lo[a] or hi[b]<lo[b]:return None
        for a,b,c in wedges:
            x=-hi[a];y=-hi[b];s=hi[c]
            xx=(D*D-x*x); yy=(D*D-y*y); ss=(D*D-s*s)
            # floor lower bound, allowing a one-unit safety margin
            l=(x*y-isqrt(xx*yy)-1)//D
            if l>lo[c]:
                if l>hi[c]:return None
                lo[c]=l; changed=True
            # cos(A-B), for B>=A. Here x,y>=1/2 and s<=1/2.
            for p,w,ww in ((a,y,yy),(b,x,xx)):
                l=(-w*s-isqrt(ww*ss)-1)//D
                if l>lo[p]:
                    if l>hi[p]:return None
                    lo[p]=l;changed=True
        if not changed:break
    return lo,hi

def line(l,u,q):
    # Secant upper bound when h(x)-secant(x)=(x-l)(x-u)P(x), P>=0.
    # Otherwise a tangent at z works iff (x+z)^2+2z^2 <= q.
    p=l+u
    y=min(2*u,max(2*l,-p))
    if y*y+2*p*y+4*(l*l+l*u+u*u-q)>=0:
        m=p*(l*l+u*u-q)
        return m,l*l*(l*l-q)-l*m
    def right(w):return (isqrt(3*q-2*w*w)-w)//3
    z=max(-right(-l),min(right(u),(l+u)//2))
    if max((l+z)**2,(u+z)**2)+2*z*z<=q:
        return z*(4*z*z-2*q),z*z*(q-3*z*z)
    # Fallback for a rounding error at a contact point.
    h=q-max(l*l,u*u)
    if h>=0:
        z=(l+u)//2
        return -2*h*z,h*z*z
    return -h*p,h*l*u

def grid(lo,hi,q=250):
    Q=q*D*D//1000
    return [line(l,u,Q) for l,u in zip(lo,hi)]
