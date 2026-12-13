"""Certificate for an eleven-vertex remainder with edges of cyclic lengths 1,4."""
from fractions import Fraction as F
from classify import *
if not __debug__:raise RuntimeError('Enable assertions')
V=range(11)
G=[{(i+t)%11 for t in (-4,-1,1,4)} for i in V]
assert set(strong(G))=={tuple(sorted([i,(i+1)%11])) for i in V}
assert [code(H) for H in graphs(11) if status(H)=='core']==[code(G)]
h=lambda t:t**4-t**2/4
g=F('.646')
assert 2*h(g)<F(429,3070)
m=(h(F(1))-h(g))/(1-g)
C=[-m,0,0,-F(3,2),0]
constant=F(3,4)-m-F(3,4)
v=[100,84,42,-14,-65,-96,-96,-65,-14,42,84]
def corr(k):
 w=[v[(k*i)%11] for i in V]
 return [sum(w[i]*w[(i+j)%11] for i in V)*(2 if j else 1) for j in range(6)]
M=[corr(k) for k in range(4)]
rows=[[F(row[j+1]) for row in M]+[-C[j]] for j in (0,1,3,4)]
for i in range(4):
 a=rows[i][i];assert a
 rows[i]=[x/a for x in rows[i]]
 for j in range(4):
  if j!=i:
   rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
weights=[r[-1] for r in rows]
assert min(weights)>0
print('autocorrelations',M,'dual',weights)
for row,w in zip(M,weights):
 constant+=row[0]*w
 C=[a+b*w for a,b in zip(C,row[1:])]
assert all(C[j]==0 for j in (0,1,3,4)) and C[2]>0
upper=constant+C[2]/2
assert upper<F(9,20)
print('linear coefficient',C[2],'constant',constant)
print('upper',upper,float(upper),'<',F(9,20))
