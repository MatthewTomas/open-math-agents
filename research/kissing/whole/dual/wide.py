"""Exact projection check by local quadratic upper bounds on the cube."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
D=10**6
U=740000
beta=120000
V=[v for v in product((-1,0,1),repeat=7) if v>(0,)*7]
if not __debug__:raise RuntimeError("Assertions required")
def pd(m):
    a=[list(map(Q,r)) for r in m]
    for k,r in enumerate(a):
        assert r[k]>0
        for i in range(k+1,len(a)):
            t=a[i][k]/r[k]
            for j in range(k+1,len(a)):a[i][j]-=t*r[j]
def initial(t,B):
    assert len(t)==len(B)==7 and sum(t)==4*D and all(type(x)==int and x>0 for x in t)
    assert all(len(r)==7 and all(type(x)==int for x in r) for r in B)
    assert U**2+beta*D<D**2
    for i in range(7):
        assert (3*U**2+2*U*D)*t[i]>=-B[i][i]*D**2
        for j in range(i):assert B[i][j]==B[j][i]
    pd([[beta*t[i]*(i==j)-D*B[i][j] for j in range(7)] for i in range(7)])
def evaluate(t,B,L,H,x):
    total=0;err=[]
    for i in range(7):
        l,h,y=L[i],H[i],x[i]
        assert l<=y<=h and type(y)==int
        a=D**2*sum(b*z for b,z in zip(B[i],x))
        total+=y*a+t[i]*y*y*(y*y-D*D)
        p=a+t[i]*y*(2*y*y-D*D)
        q=t[i]*(max(l*l+2*l*y,h*h+2*h*y)+3*y*y-D*D+beta*D)
        u,v=l-y,h-y
        val=max(u*(2*p+q*u),v*(2*p+q*v))
        if q<0 and p+q*u>=0>=p+q*v:
            val=max(val,-(p*p//q))
        total+=val;err.append(val)
    return total,err
def domain(v):
    return [D*x if x else -U for x in v],[D*x if x else U for x in v]
def check(file):
    t,B,records=json.loads(Path(file).read_text())
    initial(t,B)
    it=iter(records)
    leaves=depth=0
    def tree(L,H,d):
        nonlocal leaves,depth
        n=next(it)
        if type(n)==int:
            assert 0<=n<7
            m=(L[n]+H[n])//2
            assert L[n]<m<H[n]
            a=H.copy();a[n]=m
            b=L.copy();b[n]=m
            tree(L,a,d+1);tree(b,H,d+1)
        else:
            assert type(n)==list and len(n)==7
            gap,_=evaluate(t,B,L,H,n)
            assert gap<=0
            leaves+=1;depth=max(depth,d)
    for v in V:tree(*domain(v),0)
    done=object()
    assert next(it,done) is done
    print('Checked all',len(V),'nonzero sign classes in',leaves,'boxes at depth',depth)
    return [Q(a,D) for a in t],[[Q(x,D) for x in r] for r in B]
if __name__=='__main__':check('wide.json')
