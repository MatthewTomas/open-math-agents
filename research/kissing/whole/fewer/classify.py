"""Check graph reductions for 16 opposite pairs. No external dependencies."""
from collections import Counter
from itertools import combinations
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
def code(G):
    V=range(len(G))
    def label(colors):
        while True:
            key=[(colors[i],tuple(sorted(colors[j] for j in G[i]))) for i in V]
            rank={r:i for i,r in enumerate(sorted(set(key)))}
            nextc=[rank[r] for r in key]
            if nextc==colors:break
            colors=nextc
        if len(rank)==len(G):
            order=sorted(V,key=colors.__getitem__)
            return ''.join('1' if j in G[i] else '0' for i,j in combinations(order,2))
        C=Counter(colors)
        c=min((k for k in C if C[k]>1),key=lambda k:(C[k],k))
        return min(label([colors[j] if j!=i else len(rank) for j in V]) for i in V if colors[i]==c)
    return label([len(x) for x in G])

def independent(G,S):return all(j not in G[i] for i,j in combinations(S,2))
def graphs(N,s=4):
    state=[[]]
    for v in range(N):
        nxt={}
        for G in state:
            for d in range(min(s,v)+1):
                for A in combinations(range(v),d):
                    if not independent(G,A) or any(len(G[i])==s for i in A):continue
                    if any(independent(G,C) for C in combinations(set(range(v))-set(A),s)):continue
                    H=[a|{v} if j in A else a for j,a in enumerate(G)]+[set(A)]
                    # Every remaining vertex can add at most one edge per current vertex.
                    if min(map(len,H))+(N-1-v)<N-8:continue
                    nxt[code(H)]=H
        state=list(nxt.values())
    return state

def parse(text):
    G=[set() for _ in range(7)]
    for a,b in text.split():
        G[int(a)].add(int(b));G[int(b)].add(int(a))
    return G

OPEN={code(parse('01 06 12 23 34 45 56')):'2',
      code(parse('01 03 12 23 26 34 45 56')):'3'}

def project(G,A):
    V=sorted(set(range(len(G)))-set(A)-set().union(*(G[i] for i in A)))
    return [{j for j,x in enumerate(V) if x in G[v]} for v in V]

def status(G):
    for i,j in combinations(range(len(G)),2):
        if j not in G[i] and len(project(G,[i,j]))>=5:return 'excludes18'
    hits=set()
    for i in range(len(G)):
        H=project(G,[i])
        if len(H)<7:continue
        assert len(H)==7
        k=code(H)
        if k not in OPEN:return 'excludes17'
        hits.add(OPEN[k])
    return 'promotes'+'+'.join(sorted(hits)) if hits else 'core'

def strong(G):
    return [(a,b) for a,b in combinations(range(len(G)),2) if b in G[a] and
        any(independent(G,S) for S in combinations(set(range(len(G)))-G[a]-G[b],3))]
if __name__=='__main__':
    for n in [9,10,11,12]:
        H=graphs(n)
        print(n,len(H),Counter(map(status,H)),flush=True)
        print('Core strong edge counts',Counter(len(strong(G)) for G in H if status(G)=='core'),flush=True)
        records=[]
        for G in H:
            ed=' '.join(str(i)+'-'+str(j) for i,j in combinations(range(n),2) if i in G[j])
            tag=status(G)
            if tag=='core' and n in (9,10):
                seen={0}
                for _ in G:seen.update(set().union(*(G[i] for i in seen)))
                assert len(seen)==n
                if n==9:
                    for size in range(1,5):
                        for S in combinations(range(n),size):
                            if independent(G,S):
                                assert len(set().union(*(G[i] for i in S)))>size
            records.append(f'{tag} {len(strong(G))} {ed}')
        assert Path(f'order{n}.txt').read_text().splitlines()==records
