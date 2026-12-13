"""Exact scalar checks for the strengthened row inequality and the long-edge bound."""
from fractions import Fraction as F
from itertools import combinations
if not __debug__:raise RuntimeError('Enable assertions')
t,k=F(5,36),F(7,80)
L=F('.00391')
def D(x):return F(81,100)*(t-x)*(x*x+(2-4*k)*x+2*k*k-F(2,27))
def deriv(x):return F(81,100)*((t-x)*(2*x+2-4*k)-(x*x+(2-4*k)*x+2*k*k-F(2,27)))
assert t<2-4*k and deriv(k)>0
assert D(k)+deriv(k)*(t-k)==F(99937,25600000)<L
assert 1-2*k*k>F('.98') and 1-2*t-2*k*k>0
assert 1-2*k*k>F(25,27)
def bound(m):return F(25*m,1728)-F(7,64)-L*(m*t-F(7,4))-7*L**2
def h(u):return u**2*(u**2-F(1,4))
assert bound(19)==F(43720205491,270000000000)>2*h(F('.66014'))
print('R lower for 19 good rows',bound(19),'absolute product > .66014')
# Find a 19-good-row set for each outside edge, including the opposite endpoint.
for edges,targets in [('01 06 12 23 34 45 56',[(i,(i+1)%7,(i+2)%7,(i+3)%7) for i in range(7)]),
                      ('01 03 12 23 26 34 45 56',[(3,4,5,6),(4,5,6,2)])]:
    E={frozenset(map(int,e)) for e in edges.split()}
    for p,u,v,q in targets:
        assert all(frozenset(e) in E for e in [(p,u),(u,v),(v,q)])
        for a,b,c in [(p,u,q),(v,q,p)]:
            assert any({e for e in E if e<={a,b,c,d}}=={frozenset((a,b))}
                       for d in set(range(7))-{a,b,c})
    print(edges,'valid paths',len(targets))
A=F('.9785')
assert 2*(1-A)<F('.21')**2
x=F('.66')
for y in map(F,['.6645','.6672','.668']):
    low=(x-F(1,2))**2/(1-A)-1
    high=1-(2*x-F('.21'))**2/2
    assert 0<low<high<F(1,2)
    slack=bound(19)+F('.98')*min(-h(low),-h(high))-2*h(y)
    assert slack>0
    print('raising',x,'to',y,'positive margin',slack)
    x=y
assert x>A/2 and (x-A/2)**2>F(3,4)*(1-A*A)
print('Adjacent edge forced above and below .668. Central edge magnitude < .9785.')
