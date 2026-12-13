"""Exact arithmetic checks for wagner.md. No numerical optimization."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

g, k, lam, root = map(Q, ('.646','.9841','1.577','.707107'))
assert Q('.41739') > g*g
threshold = Q('.41739')
assert 2*threshold*(threshold-Q(1,4)) < Q(429,3070)
assert 2*k-g>0 and (2*k-g)**2>3*(1-g*g)
assert (1+Q(1,48))**2 < lam**2 / 2
assert root**2 > Q(1,2)
# Check the exact expansion under z = 1-2w, as integer polynomials.
assert [Q(-7,2)+Q(23,2)-9+2, -23+36-12, -36+24, -16] == [1,1,-12,-16]

def conflict(i,j):
    return (i-j)%8 in (1,4,7)

for i in range(8):
    assert [(a,b) for a,b in combinations_with_replacement((0,1,3,6),2)
            if conflict(i+a,i+b)] == [(0,1)]

def h(x):
    return x**4-x**2/4

def upper(a,b,r):
    return h(a)+h(b)+h(1-r)+lam*((2-r)*root+r-a-b)

rows = [(749388,563325),(673497,656106),(745841,748886)]
for (a,b),bounds in zip(combinations_with_replacement((g,k),2),rows):
    for r,ceiling in zip(((a+b-1)/2,Q(1,2)),bounds):
        f = upper(a,b,r)
        assert Q(ceiling-1,10**6)<f<=Q(ceiling,10**6)<Q(3,4)
        print('a',a,'b',b,'r',r,'exact upper',f,'rounded up',Q(ceiling,10**6))
print('All six upper bounds passed.')
