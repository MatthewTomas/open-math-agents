"""Exact test of every boundary support, by fraction-free elimination."""
from itertools import product

def check_support(b,w,m):
    # Input b is 10^6 B and w is 10^6 diag(T). Use units of 10^-8.
    # Fix arbitrary signed boundary coordinates and maximize over the rest.
    M=[m*v for v in w]
    G=[[100*z for z in row] for row in b]
    def visit(N,d,S,first):
        # On the remaining coordinates the effective matrix is N/d.
        assert d>0
        diag=sum(N[i][i] for i in S)
        edges=[(i,j,2*N[i][j]) for i in S for j in S if i<j]
        for signs in product((-1,1),repeat=len(S)-1):
            v=dict(zip(S,(1,)+signs))
            assert diag+sum(a*v[i]*v[j] for i,j,a in edges)<=0
        if len(S)==1:return
        for j in S:
            if j<first:continue
            rest=[i for i in S if i!=j]
            p=d*M[j]-N[j][j]
            assert p>0
            R=[[0]*7 for _ in range(7)]
            for i in rest:
                for k in rest:
                    num=N[i][k]*p+N[i][j]*N[j][k]
                    assert num%d==0
                    R[i][k]=num//d
            visit(R,p,rest,j+1)
    visit(G,1,list(range(7)),0)
