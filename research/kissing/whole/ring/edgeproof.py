"""Integral four-vertex rows retaining base-to-exceptional deficits."""
from geometry import D,pairs,edges,grid
from itertools import combinations
from fractions import Fraction as F
def test(mask):
    E=set(edges)
    S={i for i in range(7) if mask>>i&1}
    A={i for e in E if set(e)<=S for i in e}
    assert 2<=len(A)<4 and len(S)==4
    m=17+4-len(A)
    val=14828 if m==18 else 16224
    # Multiply by 72. Two active endpoints contribute 144 h, and a
    # single active endpoint contributes 71 h after moving the deficit.
    v=[0 if not {i,j}<=S else (144 if {i,j}<=A else (71 if i in A or j in A else 0)) for i,j in pairs]
    return v,val
masks=[]
for a in sorted(combinations(range(7),4)):
    if any(tuple(sorted([i,j])) in edges for i,j in combinations(a,2)):
        if any((i-1)%7 not in a and (i+1)%7 not in a for i in a):
            masks.append(sum(1<<i for i in a))
V=[test(z) for z in masks]
scale=72*D**4
def check():
    c=F(3,4)*(F(5,36)-F(2,3)*F('.00366'))**2
    for n,b in [(18,14828),(19,16224)]:
        assert c*n-F(7,64)+F(7,4)*F('.00366')-7*F('.00366')**2>F(b,10**5)
def row(k,L,U):
    assert type(k)==int and 0<=k<len(V)
    v,val=V[k]
    c=-val*(scale//100000);a=[]
    for y,(m,b) in zip(v,grid(L,U)):
        a.append(y*m);c+=y*b
    return c,a
