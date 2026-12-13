"""Exact arithmetic for a projection inequality on seven coordinates."""
from fractions import Fraction as Q
from itertools import product,combinations
from functools import lru_cache
import json
from pathlib import Path
A=10**6
D=10**9
K=range(7)
edges=list(combinations(K,2))
def mat(f):return [[f(i,j) for j in K] for i in K]
def add(*X):return mat(lambda i,j:sum(x[i][j] for x in X))
def sc(c,x):return mat(lambda i,j:c*x[i][j])
def mul(x,y,*z):
 m=mat(lambda i,j:sum(x[i][p]*y[p][j] for p in K))
 return m if not z else mul(m,*z)
def tr(x):return sum(x[i][i] for i in K)
def invpos(x):
 # positivity of each successive pivot proves positive definiteness
 M=[[Q(v) for v in x[i]]+[Q(int(j==i)) for j in K] for i in K]
 for i in K:
  pivot=M[i][i]
  assert pivot>0
  M[i]=[v/pivot for v in M[i]]
  for j in K:
   if i!=j:
    u=M[j][i];M[j]=[a-u*b for a,b in zip(M[j],M[i])]
 return [row[7:] for row in M]
def asinteger(x):
 assert int(x)==x
 return int(x)
def check(data):
 w,b,g=data
 assert len(w)==len(b)==len(g)==7 and all(type(x)==int and x>0 for x in w) and sum(w)==4*A
 for h in (b,g):
  assert all(len(row)==7 and all(type(z)==int for z in row) for row in h)
  assert all(h[i][j]==h[j][i] for i,j in edges)
 T=mat(lambda i,j:Q(w[i],A) if i==j else Q(0))
 B=sc(Q(1,A),b);G=sc(Q(1,A),g)
 M=sc(Q(7,10),T)
 assert all(5*b[i][i]>=-4*w[i] for i in K)
 invpos(add(B,sc(3,T)))
 invpos(add(sc(Q(3,100),T),sc(-1,B)))
 if fast(B,M):pass
 else:slow(B,M)
 # Linearization
 R=add(sc(Q(1,2),mul(T,G,B)),sc(Q(1,2),mul(B,G,T)),sc(Q(3,10),mul(B,G,B)),sc(Q(-32,1000),mul(T,G,T)))
 L=add(R,sc(Q(-21,10),B))
 c=Q(766,1000)*tr(mul(T,T))-3-tr(mul(R,G))/2+tr(L)
 # all linear coefficients and constants scaled by Cscale
 return ([2*w[i]*w[j] for i,j in edges],[asinteger(2*L[i][j]*Cscale) for i,j in edges],asinteger(c*Cscale))
def fast(B,M):
 C=add(mul(M,invpos(add(M,sc(-1,B))),M),sc(-1,M))
 # Common positive multiplier makes checking the ternary inequalities fast.
 from math import lcm
 k=lcm(*(x.denominator for row in C for x in row))
 E=mat(lambda i,j:asinteger(C[i][j]*k))
 for v in product((-1,0,1),repeat=7):
  if v>(0,)*7:
   if sum(E[i][j]*v[i]*v[j] for i in K for j in K)>0:return False
 return True
def slow(B,M):
 # For each support set, only optimize coordinates off that support.
 for mask in range(1,128):
  S=[i for i in K if mask>>i&1]
  U=[i for i in K if not mask>>i&1]
  C=mat(lambda i,j: M[i][j]-B[i][j] if i in U and j in U else Q(i==j))
  Cinv=invpos(C)
  for signs in product((-1,1),repeat=len(S)-1):
   v=[0]*7
   for i,x in zip(S,(1,)+signs):v[i]=x
   y=[sum(B[i][j]*v[j] for j in S) for i in K]
   test=sum(v[i]*y[i] for i in S)+sum(y[i]*Cinv[i][j]*y[j] for i in U for j in U)
   assert test<=0, (mask,signs,float(test))
Cscale=2000*A**4
@lru_cache(None)
def cert(idx):return check(json.loads(Path('../focused/cuts/c%d.json'%idx).read_text()))
def line(idx,grid,lo,hi):
 t,y,c=cert(idx)
 # h(z/D)+.016(z/D)^2 bounded by separate secants for the extra square
 out=[]; const=c*D**4
 for j,(m,b) in enumerate(grid):
  f=t[j]*(Cscale//A**2)
  out.append(y[j]*D**3+f*(m+(16*D**2//1000)*(lo[j]+hi[j])))
  const+=f*(b-(16*D**2//1000)*lo[j]*hi[j])
 return out,const
if __name__=='__main__':
 if not __debug__:raise RuntimeError('assertions disabled')
 for name in sorted(Path('cuts').glob('c*.json')):
  check(json.loads(name.read_text()))
  print('checked',name)
