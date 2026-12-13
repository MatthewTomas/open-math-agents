"""Integer replay for 16 pairs with ten residual points."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip,json,sys
from classify import strong,code,status,graphs
if not __debug__:raise RuntimeError("Assertions required")
N=10; D=10**9
P=list(combinations(range(N),2))
def thresholds():
    g=F('.6617')
    assert g<F('.66173')
    for n,t in ((1,F('.1')),(2,F('.054'))):
        d=F(1,8*n)
        r=F(5,6)*(F(21,5)-(F(17,4)-d))
        z=F(25,27);a=(1-F(10,9)*d)**2
        val=(16*z*d*d-28*r*r)/(1+max(0,z/n-a))
        assert val>t
        print('denominator',n,'lower',val,'used',t)
def init(G):
    s=strong(G)
    return [(-D,-6617*D//10000 if (i,j) in s else -D//2) if j in G[i] else (-D//2,D//2) for i,j in P]
def ends(l,u):
    f=lambda x:x*x*(x*x-D**2//4)
    if u<=-205*D//1000 or l>=205*D//1000:
        assert 24*min(u*u,l*l)>D**2
        return f(l),f(u)
    r=D**2//4-max(l*l,u*u);assert r>=0
    m=(l+u)//2
    return r*m*(m-2*l),r*m*(m-2*u)
def test(box,rows):
    linear=[[0,0] for ij in P]
    quartic=[ends(*b) for b in box]
    constant=0
    for typ,mul,v in rows:
        assert type(mul)==int and mul>0
        assert len(v)==N and all(type(z)==int for z in v)
        if typ=='P':
            constant+=mul*sum(z*z for z in v)*D
            func=box
        else:
            assert min(v)>=0 and sum(v)>0
            func=quartic
            if typ=='W':
                # 20 H(v) - 3 sum(v)^2
                constant-=3*sum(v)**2*mul*D**4
                mul*=20
            else:
                assert typ=='R' and max(v)<=2 and sum(v)==10
                t=54 if 1 in v else 100
                constant-=(15*D**4+4*t*(D**4//1000))*mul
            constant+=3*sum(z*z for z in v)*mul*(D**4//4)
        for j,(u,w) in enumerate(P):
            b=2*mul*v[u]*v[w]
            linear[j][0]+=b*func[j][0]
            linear[j][1]+=b*func[j][1]
    return constant+sum(map(max,linear))
def replay(path):
    with gzip.open(path,'rt') as fp:
        G=[set() for _ in range(N)]
        for i,j in json.loads(next(fp)):
            assert 0<=i<j<N
            G[i].add(j);G[j].add(i)
        assert status(G)=='core'
        def walk(box):
            row=json.loads(next(fp))
            if row[0]=='S':
                _,i,b=row
                assert type(i)==type(b)==int and 0<=i<len(P)
                l,u=box[i];assert l<b<u
                x=box.copy();x[i]=(l,b)
                y=box.copy();y[i]=(b,u)
                return walk(y)+walk(x)
            assert test(box,row)<0
            return 1
        leaves=walk(init(G))
        assert not fp.read()
        print(path,leaves,'leaves')
        return code(G)
if __name__=='__main__':
    thresholds()
    paths=sys.argv[1:] or sorted(Path('certs').glob('*.gz'))
    catalog=list(graphs(10))
    assert len(catalog)==285 and paths
    if not sys.argv[1:]:assert {p.name for p in paths}=={"g219.gz","g280.gz","g283.gz","g284.gz"}
    excluded=set()
    for path in paths:
        idx=int(Path(path).stem[1:])
        key=replay(path)
        assert code(catalog[idx])==key and key not in excluded
        excluded.add(key)
    print('Distinct exclusions:',len(excluded))
