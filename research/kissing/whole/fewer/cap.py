from vertex import *
from functools import lru_cache
from itertools import product
@lru_cache(None)
def hull(k,l):
 rows=[(-1,-1,-1,0,0,-2)]
 for n,j in [(k,3),(l,4)]:
  if n<3:
   row=[0]*5+[1];row[j]=row[n]=1
   rows.append(tuple(row))
 m,n=sorted((k,l))
 if m==0 and n<=2:
  row=[-1,-1,-1,0,0,-3];row[0 if n==2 else 1]=-2
  rows.append(tuple(row))
 return vertices(rows)
@lru_cache(None)
def check(k,l,m,n,s,t):
 for a,b,c,d,e in hull(k,l):
  for x,y,z,u,v in hull(m,n):
   w=a*z+b*y+c*x+s*d*u+t*e*v
   if w<1 or (w==1 and a+b+c>2 and x+y+z>2):return False
 return True
@lru_cache(None)
def safe(P,Q):
 for a,b,c,d in product(range(2),repeat=4):
  if not check(P[a],Q[b],P[c],Q[d],1 if a==c else -1,1 if b==d else -1):return False
 return True
if __name__=='__main__':
 for P,Q in combinations([(0,0)]*2+[(i,j) for j in range(1,4) for i in range(j+1)]*2,2):
  if sum(P+Q)<=6 and P<=Q:print(P,Q,safe(P,Q))
