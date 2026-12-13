"""Enumerate small incompatibility graphs by increasing number of vertices.
Only the final graphs need the minimum-degree restriction.
"""
from itertools import combinations, permutations, product

def canonical(A):
    degree = [len(x) for x in A]
    groups = [[i for i,d in enumerate(degree) if d==t] for t in sorted(set(degree))]
    def labels():
        for ps in product(*(permutations(g) for g in groups)):
            p=sum(ps,())
            yield tuple(int(j in A[i]) for i,j in combinations(p,2))
    return min(labels())

def graphs(N,d):
    state=[[]]
    for n in range(N):
        nxt={}
        for A in state:
            for k in range(min(3,n)+1):
                for nb in combinations(range(n),k):
                    if any(len(A[i])>=3 or A[i].intersection(nb) for i in nb):continue
                    B=[a|{n} if i in nb else a for i,a in enumerate(A)]+[set(nb)]
                    if any(len(a)+N-1-n<d for a in B):continue
                    if any(all(j not in A[i] for i,j in combinations(p,2))
                           for p in combinations(set(range(n))-set(nb),3)):continue
                    nxt[canonical(B)]=B
        state=list(nxt.values())
    return state

for n in (7,8):
    print(n,'points')
    for G in graphs(n,n-5):
        # For an edge, can we find two independent vertices disjoint from both neighborhoods?
        edges=[]; weak=[]
        for i,j in combinations(range(n),2):
            if j in G[i]:
                edges.append(f'{i}{j}')
                if not any(l not in G[k] for k,l in combinations(set(range(n))-G[i]-G[j],2)):
                    weak.append(edges[-1])
        print('edges',' '.join(edges),'weak edges',weak)
