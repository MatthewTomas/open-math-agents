"""Exact arithmetic for a projection inequality on seven coordinates."""
from fractions import Fraction as Q
from itertools import combinations
from support import check_support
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
 w,b,g=data[:3]
 assert len(data) in (3,4,5)
 direct=len(data)==5
 if direct:assert data[3]=="quartic"
 rounding=len(data)==4
 if rounding: assert data[3] in ("half","half92","full92")
 improved=rounding and data[3].endswith("92")
 rounding=rounding and data[3]!="full92"
 if rounding: assert all(x in (A//2,A) for x in w)
 assert len(w)==len(b)==len(g)==7 and all(type(x)==int and x>0 for x in w) and sum(w)==4*A
 for h in (b,g):
  assert all(len(row)==7 and all(type(z)==int for z in row) for row in h)
  assert all(h[i][j]==h[j][i] for i,j in edges)
 T=mat(lambda i,j:Q(w[i],A) if i==j else Q(0))
 B=sc(Q(1,A),b);G=sc(Q(1,A),g)
 if not direct:assert all(5*b[i][i]>=-4*w[i] for i in K)
 invpos(add(B,sc(Q(33,10) if direct else (2 if rounding else 3),T)))
 invpos(add(sc(Q(45,1000),T),sc(-1,B)))
 if direct:
  import quartic
  quartic.check(w,b,data[4])
 else:check_support(b,w,92 if improved else 70)
 if rounding:
  R=add(sc(Q(3,10),mul(T,G,B)),sc(Q(3,10),mul(B,G,T)),sc(Q(252,1000),mul(B,G,B)),sc(Q(-48,1000),mul(T,G,T)))
  L=add(R,sc(Q(-497,400),B))
  c=Q(774,1000)*tr(mul(T,T))-Q(305844,100000)-tr(mul(R,G))/2+tr(L)
  return ([2*w[i]*w[j] for i,j in edges],[asinteger(2*L[i][j]*Cscale) for i,j in edges],asinteger(c*Cscale))
 # Linearization
 R=add(sc(Q(1,2),mul(T,G,B)),sc(Q(1,2),mul(B,G,T)),sc(Q(3,10),mul(B,G,B)),sc(Q(-48,1000),mul(T,G,T)))
 L=add(R,sc(Q(-21,10),B))
 c=Q(774,1000)*tr(mul(T,T))-3-tr(mul(R,G))/2+tr(L)
 # all linear coefficients and constants scaled by Cscale
 return ([2*w[i]*w[j] for i,j in edges],[asinteger(2*L[i][j]*Cscale) for i,j in edges],asinteger(c*Cscale))
Cscale=2000*A**4
@lru_cache(None)
def cert(idx):
 path=Path('cuts/c%d.json'%idx)
 return check(json.loads(path.read_text()))
