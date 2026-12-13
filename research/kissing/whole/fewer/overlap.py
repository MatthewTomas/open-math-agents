"""Check the case of 31 individual roots, of which 22 belong to antipodal pairs."""
from roots import *
from itertools import permutations
def representatives():
    actions=[]
    for p in permutations(V):
        for u in product((-1,1),repeat=4):
            signs=(1,)+u
            actions.append([E.index((min(p[a],p[b]),max(p[a],p[b]),s*signs[a]*signs[b])) for a,b,s in E])
    seen=set()
    for T in combinations(range(20),9):
        M=frozenset(T)
        if M in seen: continue
        seen.update(frozenset(p[i] for i in T) for p in actions)
        yield M
    assert len(seen)==comb(20,9)

def blocks(R):
    # A signed root is an unordered pair of signed coordinate labels.
    return [frozenset([(a,s),(b,s*eps)]) for (a,b,eps),s in R]

def estimate(F):
    axes={x for e in F for x in e}
    if any(sum(x in e for e in F)==8 for x in axes):return "full star"
    if len(axes)==5 and len(set(i for i,s in axes))==5:return "coherent"
    capacity=0
    for a in axes:
        counts=[sum(a in e and any(k==j for k,s in e) for e in F) for j in V if j!=a[0]]
        if min(counts)>0:capacity+=(1,2,3,4,8)[counts.count(2)]
    for triple in combinations(axes,3):
        if not all(frozenset(e) in F for e in combinations(triple,2)):continue
        outside=set(V)-{i for i,s in triple}
        assert len(outside)==2
        labels=[]
        for j in outside:
            counts=[sum(frozenset([x,(j,s)]) in F for x in triple) for s in (-1,1)]
            labels.append(tuple(sorted(counts)))
        capacity+=1 if safe(*sorted(labels)) else 2
    assert capacity<=9,(capacity,F)
    return "numeric"

if __name__=='__main__':
    check_vertices()
    seen=Counter();obs=Counter()
    for T in representatives():
        result=evaluate(T)
        seen[result]+=1
        if result=="unresolved":
            for sig in product((-1,1),repeat=9):
                F=blocks([(E[k],s) for k,s in zip(T,sig)])
                obs[estimate(F)]+=1
    print('Checked',comb(20,9),'sets with',sum(seen.values()),'orbit representatives.')
    print('Standard checks:',seen)
    print('Checks on the remaining orientations:',obs)
