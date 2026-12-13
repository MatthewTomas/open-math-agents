"""Check every D5 subset with at least 12 paired lines, using exact arithmetic."""
from itertools import combinations,product
from collections import Counter
from cap import safe
from vertex import vertices
from math import comb
if not __debug__:raise RuntimeError("Assertions must be enabled")
V=range(5)
E=[(a,b,d) for a,b in combinations(V,2) for d in [-1,1]]
TR=[frozenset([E.index((a,b,d)),E.index((a,c,e)),E.index((b,c,d*e))]) for a,b,c in combinations(V,3) for d,e in product([-1,1],repeat=2)]
ST=[frozenset([E.index((min(i,j),max(i,j),s)) for j,s in zip([j for j in V if j!=i],bits)]) for i in V for bits in product([-1,1],repeat=4)]
def check_vertices():
 for m in (0,1):
  extra=[(1,0,0,0,1,1), (0,0,1,1,0,1) if m==0 else (0,1,0,1,0,1),
         (2,1,1,0,0,3) if m==0 else (1,2,1,0,0,3)]
  W=vertices(extra)
  assert len(W)==13
  for v in W:
   if sum(x*x for x in v)>=2:
    assert sum(x*x for x in v)==2 and v[0]+v[1]+v[2]+v[m]==3
 print('Verified two auxiliary bounds with 13 vertices each.')
def triangle_data(T,S):
 core={j for i in T for j in E[i][:2]}
 L=min(core);signs={L:1}
 for j in T:
  a,b,sg=E[j]
  if a==L:signs[b]=sg
 assert all(signs[E[j][0]]*signs[E[j][1]]==E[j][2] for j in T)
 ns=[]
 for i in set(V)-core:
  count=[0,0]
  for j in S:
   a,b,sg=E[j]
   if a==i and b in core:count[int(signs[b]==sg)]+=1
   if b==i and a in core:count[int(signs[a]==sg)]+=1
  ns.append(tuple(sorted(count)))
 slots=tuple(2*j+int(signs[E[j][0]]>0) for j in T)
 return slots,1 if safe(*sorted(ns)) else 2

def matching(demands):
 owner={}
 def visit(i,seen):
  for j in demands[i]:
   if j in seen: continue
   seen.add(j)
   if j not in owner or visit(owner[j],seen):
    owner[j]=i
    return True
  return False
 return all(visit(i,set()) for i in range(len(demands)))

def fallback(S,tri,stars):
 # Check every pattern of absent oriented roots on target lines.
 # Relative labels are 2*j and 2*j+1 for the two signs of line j.
 slots=[]
 for x,w in tri:
  slots.extend([(sum(1<<i for i in x),w),(sum(1<<(i^1) for i in x),w)])
 centers={next(iter(set.intersection(*(set(E[j][:2]) for j in t)))) for t in stars}
 star_masks=[]
 for c in centers:
  L=[[(2*j+int((a==c or sg>0))) for j in S for a,b,sg in [E[j]] if {a,b}=={c,i}] for i in V if i!=c]
  for flip in (0,1):star_masks.append([sum(1<<(i^flip) for i in l) for l in L])
 for signs in product((1,2,3),repeat=len(S)):
  F=sum(s<<(2*j) for s,j in zip(signs,sorted(S)))
  value=sum(w for mask,w in slots if mask&F==mask)
  for L in star_masks:
   if all(mask&F for mask in L):
    d=sum(bool(z & (z-1)) for z in [mask&F for mask in L])
    value+=(1,2,3,4,8)[d]
  if value>sum(1+(s==3) for s in signs):return False
 return True
def evaluate(S):
 tri=[];demands=[]
 for t in TR:
  if t<=S:
   item=triangle_data(t,S)
   tri.append(item);demands.extend([t]*item[1])
 stars=[s for s in ST if s<=S]
 if matching(demands+stars):return 'matching'
 if fallback(S,tri,stars):return 'direct'
 return 'unresolved'

if __name__=='__main__':
 check_vertices()
 for n in range(9):
  cnt=Counter(evaluate(frozenset(T)) for T in combinations(range(20),n))
  print('Missing lines',n,'matching',cnt['matching'],'direct',cnt['direct'],'unresolved',cnt['unresolved'])
  assert cnt['matching']+cnt['direct']==comb(20,n)
