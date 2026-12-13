"""Exact constants for near-pairs.md, supplementing the structural proof."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
g,k,c,root=map(F,['.6458','.98412','1.5751','.707107'])
eps=F(1,10**6)
half=F(1,2)
def h(x):return x**4-x*x/4
assert (half+F(9,10**7))**2<=F(1,4)+eps
assert 20*(F(1,4)+20*eps+F('.251'))<11
assert 420*F('.251')*(F(41,36)**2-F(31,36)**2)<60
assert F(25,27)*(19*11+101)+60<350
assert F(429,3070)-350*eps>2*h(g) and g*g>F('.4')
assert (2*k-g)**2>3*(1-g*g) and 2*k>g
assert (1+F(1,48))**2<c*c/2
assert root**2>half
for a,b in combinations_with_replacement([g,k],2):
    for r in [(a+b-1)/2,half]:
        upper=h(a)+h(b)+h(1-r)+c*((2-r)*root+r-a-b)
        print(a,b,r,upper)
        assert upper<F('.74974')
assert 17*F(3,4)+(6+8*F('.74974'))/4+441*F('.251')*eps<F(441,28)
print("All rational checks passed.")
