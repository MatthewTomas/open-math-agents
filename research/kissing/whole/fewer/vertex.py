from fractions import Fraction as F
from itertools import combinations

def solve(eqs):
 a=[list(map(F,row)) for row in eqs]
 for j in range(5):
  u=next((i for i in range(j,5) if a[i][j]),None)
  if u is None:return
  a[j],a[u]=a[u],a[j]
  a[j]=[v/a[j][j] for v in a[j]]
  for i in range(5):
   if i!=j and a[i][j]:a[i]=[v-a[i][j]*w for v,w in zip(a[i],a[j])]
 return tuple(row[-1] for row in a)
def vertices(more):
 rows=[(1,0,0,0,0,1),(-1,1,0,0,0,0),(0,-1,1,0,0,0),(0,0,-1,1,0,0),(0,0,-1,0,1,0),(0,0,0,-1,0,0),(0,0,0,0,-1,0),(0,-1,-1,0,0,-1)]+more
 V=set()
 for eq in combinations(rows,5):
  z=solve(eq)
  if z and all(sum(u*v for u,v in zip(r,z))<=r[-1] for r in rows):V.add(z)
 return sorted(V)
if __name__=='__main__':
 for cond in [[(1,0,0,0,1,1),(0,0,1,1,0,1),(2,1,1,0,0,3)],[(0,1,0,0,1,1),(1,0,0,1,0,1),(1,2,1,0,0,3)],[(1,0,0,0,1,1),(1,1,1,0,0,2)]]:
  vv=vertices(cond)
  print(len(vv))
  for v in vv:
   if sum(x*x for x in v)>=2:print(v)
