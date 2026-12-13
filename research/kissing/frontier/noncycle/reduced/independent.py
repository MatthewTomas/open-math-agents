"""Direct integer endpoint replay of graph 5, without the main verifier.

Multiply each necessary inequality by its prescribed scale, evaluate it on
the two endpoints of each variable, and maximize the sum one variable at a
time. All matrices use integer numerators. The inverse test uses cofactors.
"""
import gzip
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

V = range(7)
PAIRS = list(combinations(V, 2))
EDGE_SET = {frozenset(int(x) for x in p) for p in "01 03 12 14 23 26 34 45 56".split()}
D, A = 10**9, 10**6

def validate_bounds():
    # Nonadjacent disjoint pairs raise the number of good rows to 19.
    left = 2 * Fraction(646,1000)**2 * (Fraction(646,1000)**2-Fraction(1,4))
    right = Fraction(1296,1535) * (Fraction(25*19,1728)-Fraction(7,64))
    assert left < right
    # Check the two chosen symmetry reductions separately.
    for perm in ([0,3,2,1,4,5,6], [0,1,4,3,2,6,5]):
        assert {frozenset(perm[i] for i in edge) for edge in EDGE_SET} == EDGE_SET
    for n, bound in [(1,11530), (2,5510)]:
        d = Fraction(1,8*n)
        q = (d-Fraction(1,20))*Fraction(5,6)
        charge = Fraction(25,27) - (1-Fraction(10,9)*d)**2
        assert charge >= 0
        assert 17*Fraction(25,27)*d*d - 28*q*q > (1+charge)*Fraction(bound,100000)

def initial(i,j):
    if {i,j} not in EDGE_SET:
        return (-D//2,D//2)
    for pair in combinations(set(V)-{i,j},2):
        full = set(pair) | {i,j}
        if sum(edge <= full for edge in EDGE_SET) == 1:
            return (-D,-646*D//1000)
    return (-D,-D//2)

def det(X):
    # Fraction-free elimination with row pivots.
    Y = [list(row) for row in X]
    n = len(Y)
    sign = p = 1
    for j in range(n-1):
        r = next((k for k in range(j,n) if Y[k][j]),None)
        if r is None:
            return 0
        if r != j:
            Y[j],Y[r] = Y[r],Y[j]
            sign *= -1
        for k in range(j+1,n):
            for l in range(j+1,n):
                a = Y[k][l]*Y[j][j] - Y[k][j]*Y[j][l]
                assert a % p == 0
                Y[k][l] = a//p
        p = Y[j][j]
    return sign*Y[-1][-1]

def matrix(f):
    return [[f(i,j) for j in V] for i in V]

@lru_cache(None)
def support(index):
    w, b, g = json.loads(Path(f'cuts/c{index}.json').read_text())
    assert len(w) == 7 and sum(w) == 4*A and all(type(r) is int and r > 0 for r in w)
    for Q in b,g:
        assert len(Q) == 7 and all(len(row)==7 for row in Q)
        assert all(type(Q[i][j]) is int and Q[i][j]==Q[j][i] for i in V for j in V)
    assert all(5*b[i][i]+4*w[i] >= 0 for i in V)
    J = matrix(lambda i,j: 7*w[i]*(i==j)-10*b[i][j])
    for Q in (J,
              matrix(lambda i,j: 3*w[i]*(i==j)+b[i][j]),
              matrix(lambda i,j: 3*w[i]*(i==j)-100*b[i][j])):
        for k in range(1,8):
            assert det([row[:k] for row in Q[:k]]) > 0
    d = det(J)
    adj = matrix(lambda i,j: (-1)**(i+j)*det([[J[u][v] for v in V if i!=v] for u in V if j!=u]))
    assert all(sum(J[i][k]*adj[k][j] for k in V)==d*(i==j) for i in V for j in V)
    Q = matrix(lambda i,j: 7*w[i]*adj[i][j]*w[j] - d*w[i]*(i==j))
    for s in product((-1,0,1),repeat=7):
        active = [i for i in V if s[i]]
        assert sum(Q[i][j]*s[i]*s[j] for i in active for j in active) <= 0
    # Rnum is 1000 A^3 times the gradient of the concave quadratic.
    bg = matrix(lambda i,j: sum(b[i][k]*g[k][j] for k in V))
    Rnum = matrix(lambda i,j: (500*(w[i]*bg[j][i]+bg[i][j]*w[j])
                              +300*sum(bg[i][k]*b[k][j] for k in V)
                              -32*w[i]*w[j]*g[i][j]))
    Lnum = matrix(lambda i,j: Rnum[i][j] - 2100*A*A*b[i][j])
    fixed = 1532*A*A*sum(r*r for r in w) - 6000*A**4
    fixed += 2*A*sum(Lnum[i][i] for i in V)
    fixed -= sum(Rnum[i][j]*g[j][i] for i in V for j in V)
    linear = [4*A*Lnum[i][j]*D**3 for i,j in PAIRS]
    poly = [4000*A**2*w[i]*w[j] for i,j in PAIRS]
    return fixed*D**4, linear, poly

def hbound(l,u,z):
    # Evaluate the secant at an endpoint, or the quadratic tangent.
    if l >= 205000000 or u <= -205000000:
        assert 24 * min(l*l,u*u) >= D*D and l*u > 0
        return z*z*(z*z-D*D//4)
    r = D*D//4 - max(u*u,l*l)
    assert r >= 0
    mid = (u+l)//2
    return r*mid*(mid-2*z)

def test(box,rows,counts):
    constant = 0
    linear = [0]*21
    quartic = [0]*21
    extra_square = [0]*21
    for tag,num,v in rows:
        counts[tag]+=1
        assert type(num) is int and num>0
        if tag=='O':
            assert type(v) is int and v in (0,1)
            a,b = ((0,2),(6,8))[v]
            linear[a] -= num
            linear[b] += num
        elif tag=='B':
            assert type(v) is int and 0<=v<147
            c,l,q = support(v)
            constant += c*num
            for j in range(21):
                linear[j] += num*l[j]
                quartic[j] += num*q[j]
                extra_square[j] += num*q[j]
        else:
            assert len(v)==7 and all(type(z) is int for z in v)
            norm = sum(x*x for x in v)
            if tag=='P':
                constant += num*D*norm
                target,multiplier = linear, 2*num
            elif tag=='W':
                assert min(v)>=0 and sum(v)>0
                constant += num*D**4*(12*norm-3*sum(v)**2)
                target,multiplier = quartic, 32*num
            else:
                assert tag=='R' and min(v)>=0 and max(v)<=2 and sum(v)==8
                charge = 5510 if 1 in v else 11530
                constant += num*D**4*(75000*norm-1200000-4*charge)//100000
                target,multiplier = quartic, 2*num
            for k,(i,j) in enumerate(PAIRS):
                target[k] += multiplier*v[i]*v[j]
    value = constant
    for k,(l,u) in enumerate(box):
        value += max(linear[k]*z + quartic[k]*hbound(l,u,z)
                     + extra_square[k]*(D*D//125*2)*z*z for z in (l,u))
    assert value<0

def visit(stream,box,counts):
    node = json.loads(next(stream))
    if node[0] != 'S':
        test(box,node,counts)
        return 1,0
    _,k,r=node
    assert type(k) is type(r) is int and 0<=k<21
    l,u = box[k]
    assert l<r<u
    high,low=box.copy(),box.copy()
    high[k],low[k]=(r,u),(l,r)
    n,a=visit(stream,high,counts)
    m,b=visit(stream,low,counts)
    return n+m,1+max(a,b)

if __name__ == '__main__':
    validate_bounds()
    counts = Counter()
    with gzip.open('graph5.jsonl.gz','rt') as f:
        n,d = visit(f,[initial(*p) for p in PAIRS],counts)
        assert next(f,None) is None
    print('Graph 5 replayed with endpoint sums, cofactor matrices and leading minors.')
    print('Leaves',n,'depth',d,'inequalities',sum(counts.values()),dict(counts))
    print('Distinct B matrices used and checked',support.cache_info().currsize)
