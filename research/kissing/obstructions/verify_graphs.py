"""Exhaustive labeled graph audit for the C5 and M8 classifications in pairs.md."""
from itertools import combinations

def regular(n,degree):
    nbr=[set() for i in range(n)]
    def visit(i):
        if i==n:
            yield tuple(frozenset(r) for r in nbr)
            return
        extra=degree-len(nbr[i])
        eligible=[j for j in range(i+1,n) if len(nbr[j])<degree]
        for future in combinations(eligible,extra):
            for j in future:
                nbr[i].add(j);nbr[j].add(i)
            yield from visit(i+1)
            for j in future:
                nbr[i].remove(j);nbr[j].remove(i)
    yield from visit(0)

def independent(A,subset):
    return all(j not in A[i] for i,j in combinations(subset,2))

def classify(A,v=0):
    n=len(A)
    if n==5:
        order=[v,min(A[v])]
        for i in range(3):
            order.append(next(iter(A[order[-1]]-{order[-2]})))
        assert len(set(order))==n
        return order
    inside=set(range(n))-A[v]-{v}
    ends=[p for p in inside if len(A[p]&inside)==1]
    assert len(ends)==2
    p,s=ends
    q,=A[p]&inside
    r,=A[s]&inside
    assert r in A[q] and len({p,q,r,s})==4
    label=[v,None,q,p,None,s,r,None]
    for i in A[v]:
        pair=A[i]&inside
        idx={frozenset((p,r)):7,frozenset((p,s)):4,frozenset((q,s)):1}[pair]
        assert label[idx] is None
        label[idx]=i
    return label

for n,d in [(5,2),(8,3)]:
    counts=[0,0,0]
    for G in regular(n,d):
        counts[0]+=1
        if not all(independent(G,r) for r in G):continue
        counts[1]+=1
        if any(independent(G,s) for s in combinations(range(n),d+1)):continue
        counts[2]+=1
        order=classify(G)
        for i,j in combinations(range(n),2):
            assert (order[j] in G[order[i]])==((j-i in (1,n-1)) or (n==8 and j-i==4))
    print(n,'vertices, degree',d,': all regular, triangle-free, independence bound:',counts)
    assert counts[2] == (12 if n==5 else 2520)
print('Every surviving graph matches the labeling in pairs.md.')
