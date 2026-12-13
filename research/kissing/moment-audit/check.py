"""Exact arithmetic checks for the exceptional-pair bound and its optional refinement."""
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt

c = F(5, 12)
assert c - F(2, 3) == -F(1, 4)
assert -c / 5 + F(1, 21) + F(1, 28) == 0
assert F(21, 28) == F(3, 4)
assert F(1, 16) == 2 * c * F(3, 40)
assert 28 * F(1, 16) ** 2 == F(7, 64)
assert F(5, 6) ** 2 / F(3, 4) == F(25, 27)
assert F(25, 27) - F(31, 36)**2 == F(239, 1296)
assert 1 + F(239, 1296) == F(1535, 1296)
assert F(25, 27) * F(1, 64) == F(25, 1728)
a = F(367, 432)
b = F(20, 3)
u = F(2, 3)
assert 1 - F(5, 36)*(u + 1/u)/2 == a
assert F(5, 36)*32/u == b
assert a+b/64 > 0
d = F(25, 27) - a*a
def H(y):
    return y*(y-F(1,4))

for m in (18, 19):
    base = m * F(25,1728)-F(7,64)
    R = base*F(1296,1535)
    R2 = base-m*d*d/(8*a*b)
    assert R2 > R
    print('m',m,'base R >=', R, 'refined R >=', R2)
    if m == 19:
        assert R == F(429,3070)
        assert R > 2*H(F('0.41739'))
        assert R2 > 2*H(F('0.42439'))
        print('y lower bounds, decimal approximations',
              *(0.125+sqrt(1/64+float(r/2)) for r in [R,R2]))
    else:
        assert R/2 == F(783,12280) > F('0.06376')
        assert R2/2 > F('0.06723')

# Construct fourth-order traceless tensors directly, never using a special-functions library.
samples = [(F(1),0,0,0,0), (0,F(1),0,0,0),
           (F(3,5),F(4,5),0,0,0), (F(1,2),F(1,2),F(1,2),F(1,2),0),
           tuple(F(t,31) for t in [2,4,6,8,29])]
indices = list(product(range(5),repeat=4))
def harmonic(x):
    assert sum(z*z for z in x) == 1
    g = {}
    for i,j,k,l in indices:
        trace2 = (int(i==j)*x[k]*x[l]+int(i==k)*x[j]*x[l]+int(i==l)*x[j]*x[k]
                  +int(j==k)*x[i]*x[l]+int(j==l)*x[i]*x[k]+int(k==l)*x[i]*x[j])
        trace4 = int(i==j and k==l)+int(i==k and j==l)+int(i==l and j==k)
        g[i,j,k,l] = x[i]*x[j]*x[k]*x[l] - F(trace2,9) + F(trace4,63)
    for k,l in product(range(5),repeat=2):
        assert sum(g[i,i,k,l] for i in range(5)) == 0
    return g
tensors = list(map(harmonic,samples))
for (x,g),(y,h) in product(zip(samples,tensors), repeat=2):
    r = sum(u*v for u,v in zip(x,y))**2
    assert sum(g[ii]*h[ii] for ii in indices) == r*r - F(2,3)*r + F(1,21)
print('All 25 direct fourth tensor contractions passed.')

# Verify expansion (4) against the unexpanded squared norm. Explicit Gram data
# use twenty D5 roots and an extra unit direction. Every arithmetic operation is rational.
roots = []
for i,j in combinations(range(5),2):
    for sign in (-1,1):
        x = [0]*5
        x[i],x[j] = 1,sign
        roots.append(x)
def evaluate(extra):
    rows = roots+[extra]
    norms = [sum(t*t for t in r) for r in rows]
    I = range(21)
    y = [[F(sum(x*z for x,z in zip(rows[i],rows[j]))**2, norms[i]*norms[j]) for j in I] for i in I]
    G = {i for i in I if all(j==i or y[i][j] <= F(1,4) for j in I)}
    Hm = [[H(u) for u in r] for r in y]
    g2 = [[u-F(1,5) for u in r] for r in y]
    g4 = [[u*u-F(2,3)*u+F(1,21) for u in r] for r in y]
    Q = {i: F(3,4)-sum(Hm[i]) for i in G}
    R = 2*sum(Hm[i][j] for i,j in combinations(I,2) if i not in G and j not in G)
    L = -2*sum(Hm[i][j] for i,j in combinations(I,2) if i in G or j in G)
    assert R >= L >= sum(Q.values())
    r = [sum(g2[i])+F(3,40) for i in I]
    w = [min(F(5,36), max(-F(5,36),F(10,9)*r[i])) if i in G else F(0) for i in I]
    for i in G:
        assert r[i]**2 + Q[i] >= F(1,64)
        assert 2*w[i]*F(5,6)*r[i]-F(3,4)*w[i]**2 >= F(25,27)*(F(1,64)-Q[i])
    norm = sum(c*g2[i][j]*(1-w[i])*(1-w[j])+g4[i][j]*(1+w[i])*(1+w[j])
               for i,j in product(I,repeat=2)) + (F(28,16)-sum(w))**2/28
    rhs = sum(2*w[i]*F(5,6)*r[i]-F(3,4)*w[i]**2 for i in G)
    rhs += -2*sum(Hm[i][j]*(1+w[i])*(1+w[j]) for i,j in combinations(I,2)
                  if i in G or j in G)
    assert R+F(7,64)-rhs == norm >= 0
    print('Direct square check passed for',len(G),'good rows and deficit',L)

for x in [roots[0], [1,1,1,1,0], [1,2,3,5,8], [1,1,1,0,0]]:
    evaluate(x)
