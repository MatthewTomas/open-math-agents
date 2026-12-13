"""Standalone endpoint replay using principal and augmented determinants."""
from itertools import combinations,product
from math import isqrt
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json,sys,gzip
if not __debug__:raise RuntimeError('Assertions required')
D=10**9
A=10**6
V=range(7)
P=list(combinations(V,2))
edge={tuple(map(int,p)) for p in '01 03 12 23 26 34 45 56'.split()}
scale=2*10**63
def graph():
    lam=Q('.00366')
    c=Q(3,4)*(Q(5,36)-2*lam/3)**2
    assert 17*c-Q(7,64)+7*lam/4-7*lam**2 > Q('.13431')
    assert Q(101,1728)>Q('.05844')
    assert Q('.282')**2<Q('.08') and 3*Q('.282')**2+2*Q('.282')>Q('.8')
    p=[1,0,3,2,6,5,4]
    assert {tuple(sorted([p[i],p[j]])) for i,j in edge}==edge
    out=[]
    for (a,b) in P:
        if (a,b) not in edge:
            out.append((-D//2,D//2))
            continue
        m=500000000
        for r,s in combinations(set(V)-{a,b},2):
            if len(edge & set(combinations(sorted([a,b,r,s]),2)))==1:
                m=661730000
        cap=950000000 if (a,b)==(2,3) else (977500000 if (a,b) in ((4,5),(5,6)) else D)
        out.append((-cap,-m))
    return out

triples=[tuple(P.index(tuple(sorted(p))) for p in ((a,k),(b,k),(a,b)))
         for k in V for a,b in combinations([r for r in V if tuple(sorted([k,r])) in edge],2)]
def narrow(box):
    out=box.copy()
    for i,j,k in triples:
        x,y,z=-box[i][1],-box[j][1],box[k][1]
        assert D>=x>=D//2 and D>=y>=D//2 and abs(z)<=D//2
        for p,a,b in [(k,x,y),(i,-z,y),(j,-z,x)]:
            rad=(D*D-a*a)*(D*D-b*b)
            low=(a*b-isqrt(rad)-1)//D
            assert a*b-low*D>=0 and (a*b-low*D)**2>=rad
            if low>out[p][1]:return
            if low>out[p][0]:out[p]=low,out[p][1]
    return out

def determinant(M):
    n=len(M)
    X=[row.copy() for row in M]
    d=1
    for j in range(n-1):
        assert X[j][j]>0
        for i in range(j+1,n):
            for k in range(j+1,n):
                a=X[i][k]*X[j][j]-X[i][j]*X[j][k]
                assert a%d==0
                X[i][k]=a//d
        d=X[j][j]
    return X[-1][-1]

def mat(f):
    return [[f(i,j) for j in V] for i in V]

@lru_cache(None)
def matrix(index):
    folder=Path('original') if index<236 else Path('cuts')
    data=json.loads((folder/f'c{index}.json').read_text())
    assert len(data) in [3,4]
    w,b,g=data[:3]
    kind='plain' if len(data)==3 else data[3]
    assert kind in ['plain','full92','half92','half']
    half=kind.startswith('half')
    assert len(w)==7 and all(type(z)==int and z>0 for z in w) and sum(w)==4*A
    if half:assert all(z==A or z==A//2 for z in w)
    for m in [b,g]:
        assert len(m)==7 and all(len(r)==7 for r in m)
        assert all(type(m[i][j])==int and m[i][j]==m[j][i] for i in V for j in V)
    assert all(5*b[i][i]+4*w[i]>=0 for i in V)
    scaleM=92 if kind.endswith('92') else 70
    C=mat(lambda i,j:100*b[i][j])
    L=mat(lambda i,j:scaleM*w[i]*(i==j)-C[i][j])
    for N in [L,mat(lambda i,j:3*w[i]*(i==j)-C[i][j]),
              mat(lambda i,j:(2 if half else 3)*w[i]*(i==j)+b[i][j])]:
        assert determinant(N)>0
    for s in product((-1,0,1),repeat=7):
        if s<=(0,)*7:continue
        U=[i for i in V if s[i]==0]
        y=[sum(C[i][j]*s[j] for j in V) for i in V]
        q=-sum(y[i]*s[i] for i in V)
        M=[[L[i][j] for j in U]+[y[i]] for i in U]+[[y[i] for i in U]+[q]]
        assert determinant(M)>=0
    # The matrix r is 1000 A^3 times the derivative of the matrix quadratic.
    c,d,e=(300,252,2485) if half else (500,300,4200)
    bg=mat(lambda i,j:sum(b[i][l]*g[l][j] for l in V))
    r=mat(lambda i,j:
        c*(bg[i][j]*w[j]+bg[j][i]*w[i])+d*sum(bg[i][l]*b[l][j] for l in V)
        -32*w[i]*w[j]*g[i][j])
    l=mat(lambda i,j:2*r[i][j]-e*A*A*b[i][j])
    diag=1532*A*A*sum(z*z for z in w)-6000*A**4
    if half:diag-=5844*A**4//50
    diag+=A*sum(l[i][i] for i in V)-sum(r[i][j]*g[i][j] for i in V for j in V)
    return (kind,diag*D**4,[2*A*D**3*l[i][j] for i,j in P],
            [4000*A*A*w[i]*w[j] for i,j in P])

@lru_cache(200000)
def endpoints(a,b,q):
    q=q*D*D//1000
    def value(z):return z*z*(z*z-q)
    # Factor out (x-a)(x-b) in the difference between h and the secant.
    s=a+b
    def p(z):return z*z+2*s*z+4*(a*a+a*b+b*b-q)
    if min(p(2*a),p(2*b))>=0 and (not 2*a<=-s<=2*b or p(-s)>=0):
        return value(a),value(b)
    # The exact tangent test includes both endpoints.
    r=(a+b)//2
    top=(isqrt(3*q-2*b*b)-b)//3
    bottom=-((isqrt(3*q-2*a*a)+a)//3)
    z=max(bottom,min(top,r))
    if all(t*t+2*z*t+3*z*z<=q for t in (a,b)):
        return tuple(value(z)+(4*z**3-2*q*z)*(t-z) for t in (a,b))
    c=max(a*a,b*b)-q
    if c<=0:
        return tuple(c*(r*r+2*r*(t-r)) for t in (a,b))
    return c*a*a,c*b*b

def leaf(box,rows,counts):
    con=0
    lin=[0]*21
    bare=[0]*21
    plus=[0]*21
    for tag,n,v in rows:
        assert type(n)==int and n>0
        if tag=='B':
            assert type(v)==int and v>=0
            kind,y,l,q=matrix(v)
            counts[kind]+=1
            con+=n*y
            for k in range(21):
                lin[k]+=n*l[k]
                plus[k]+=n*q[k]
            continue
        counts[tag]+=1
        if tag=='O':
            assert v==0
            lin[2]-=n*scale//D
            lin[6]+=n*scale//D
            continue
        assert len(v)==7 and all(type(z)==int for z in v)
        norm=sum(z*z for z in v)
        if tag=='P':
            con+=n*scale*norm//25000000
            vec,mul=lin,n*scale*2//(25000000*D)
        elif tag=='W':
            assert min(v)>=0 and sum(v)==1000
            con+=n*scale*(12*norm-3000000)//1000000
            vec,mul=bare,n*scale*32//(1000000*D**4)
        else:
            assert tag=='R' and sum(v)==8 and min(v)>=0 and max(v)<=2
            loss=5844 if 1 in v else 13431
            con+=n*scale*((3*norm-48)*100000-16*loss)//1600000
            vec,mul=bare,n*scale//(2*D**4)
        for k,(i,j) in enumerate(P):vec[k]+=mul*v[i]*v[j]
    for k,(a,b) in enumerate(box):
        l=a*lin[k];r=b*lin[k]
        for arr,q in ((plus,234),(bare,250)):
            if arr[k]:
                x,y=endpoints(a,b,q)
                l+=arr[k]*x;r+=arr[k]*y
        con+=max(l,r)
    assert con<0

def visit(stream,box,counts):
    record=json.loads(next(stream))
    box=narrow(box)
    if box is None:
        assert record==['X']
        return 1,0
    if record[0]!='S':
        leaf(box,record,counts)
        return 1,0
    _,k,z=record
    assert type(k)==type(z)==int and 0<=k<21
    a,b=box[k]
    assert a<z<b
    U=box.copy();U[k]=z,b
    L=box.copy();L[k]=a,z
    m,d=visit(stream,U,counts)
    n,e=visit(stream,L,counts)
    return m+n,max(d,e)+1

if __name__=='__main__':
    for path in sys.argv[1:]:
        counts=Counter()
        with gzip.open(path,'rt') as stream:
            n,d=visit(stream,graph(),counts)
            assert next(stream,None) is None
        print('Graph 3, independent check, leaves',n,'depth',d,'rows',sum(counts.values()))
        print('Inequalities',dict(counts),'distinct matrices',matrix.cache_info().currsize)
