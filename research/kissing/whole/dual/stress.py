"""Check a rational seven-point example and the neighborhood excluded by a new cube test."""
from wide import Q,Path,D,json,check,pd
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"ring"))
from envelope import params
K=range(7)
def tr(x):return sum(x[i][i] for i in K)
def mul(x,y):return [[sum(a*b for a,b in zip(r,c)) for c in zip(*y)] for r in x]
def norm(y):return sum(a*a for a in y)
def h(x):return x*x*(x*x-Q(1,4))
def gram():
    Y=json.loads(Path('survivor.json').read_text())
    assert len(Y)==7 and all(len(y)==4 and all(type(u)==int for u in y) for y in Y)
    d=10000
    X=[[Q(v,d*d+norm(y)) for v in [2*d*a for a in y]+[d*d-norm(y)]] for y in Y]
    G=mul(X,list(zip(*X)))
    assert all(G[i][i]==1 for i in K)
    pd([r[:5] for r in G[:5]])
    for i,j in combinations(K,2):
        if j-i in (1,6):assert Q('-.857')<G[i][j]<Q('-.828')
        else:assert abs(G[i][j])<Q('.5')
    r=Q('1.24697960371746');s=r+Q(1,10**14)
    f=lambda x:x**3+x*x-2*x-1
    assert 1<r<s<2 and f(r)<0<f(s)
    c=[2,r,r*r-2,1-r-r*r]
    lam=1+sum(c[min(j-i,7+i-j)]*G[i][j] for i,j in combinations(K,2))/7
    assert Q('.005')+Q(18,10**14)<lam<Q('.00501')-Q(18,10**14)
    print('Five-dimensional rational directions with Fourier quantity between .005 and .00501')
    return G
def ordinary(G):
    pd([[h(x)-Q('3.196')/16 for x in r] for r in G])
    # Thus R > .196 for all nonnegative weights summing to 4.
    assert 2*Q(3,23)*4*Q(5,48)<Q('.196')
    for i in K:
        r=2+2*G[i][(i+1)%7]
        for y in set(params)|{None}:
            if y==5000:continue
            if y is None:c,b=Q(3,16),1
            else:
                z=Q(y,10000)
                b=2-2/z+Q(1,4)/z**3;c=2*z+Q(3,4)/z-Q(5,2)
            gain=Q('4.2')*c*r-Q('1.8')*b*r*r-c*c/b+4*b*(r*r/4-c/(2*b))**2
            assert 2*gain<Q('.196')
    for S in combinations(K,4):
        E={i for i in S if (i+1)%7 in S or (i-1)%7 in S}
        if len(E) not in (2,3):continue
        assert sum((2 if i in E and j in E else Q(71,72) if i in E or j in E else 0)*h(G[i][j]) for i,j in combinations(S,2))>Q('.16224')
    print('All-weight energy surplus above .196. Integral, half, simultaneous, isolated and edge tests pass.')
def older(G):
    # Use integers for the 383*14 comparisons, before any affine relaxation.
    root=Path('../ring')
    paths=[root/l.split()[1] for l in (root/'SHA256SUMS').read_text().splitlines() if 'cuts/c' in l]
    assert len(paths)==383
    from math import lcm
    den=lcm(*(x.denominator for r in G for x in r))
    worst=None
    mats=[]
    for p in paths:
        w,b,_,kind,*extra=json.loads(p.read_text())
        assert kind in ('full92','quartic') and sum(w)==4*D
        mats.append((w,b))
    for sign in (1,-1):
        for off in K:
            g=[[int(G[(off+sign*i)%7][(off+sign*j)%7]*den) for j in K] for i in K]
            h4=[[x*x*(4*x*x-den*den) for x in row] for row in g]
            for w,b in mats:
                m=mul(b,g)
                t=sum(w[i]*w[j]*h4[i][j] for i in K for j in K)
                z=sum(w[i]*m[j][i]*g[i][j] for i in K for j in K)
                s=sum(m[i][j]*m[j][i] for i in K for j in K)
                gap=5*t-60*den**4*D**2-42*tr(m)*den**3*D+(10*z+3*s)*den**2
                if worst is None or gap<worst:worst=gap
    value=Q(worst,20*den**4*D**2)
    print('Minimum margin on the 383 earlier projection tests in 14 orders',float(value))
    assert value>Q('.18')
def stronger(G):
    w,b=check('wide.json')
    R=sum(w[i]*w[j]*h(G[i][j]) for i in K for j in K)-3
    m=mul(b,G)
    F=R-Q('2.1')*tr(m)+Q('.5')*sum(w[i]*m[j][i]*G[i][j] for i in K for j in K)+Q('.15')*tr(mul(m,m))
    l=0
    for i,j in combinations(K,2):
        g=G[i][j]
        a=w[i]*w[j]*(4*g**3-g/2)-Q('2.1')*b[i][j]+Q('.5')*(w[i]*m[j][i]+w[j]*m[i][j])+Q('.3')*sum(m[i][k]*b[k][j] for k in K)
        l+=2*abs(a)
    u=Q('6.06')*16+Q('.15')*sum(abs(x) for row in b for x in row)**2
    print('New margin',float(F),'linear bound',float(l),'quadratic bound',float(u))
    assert F<-Q('.014')
    delta=Q(29,100000)
    assert F+l*delta+u*delta**2<0
    print('Exclusion verified for entrywise radius',delta)
if __name__=='__main__':
    G=gram();ordinary(G);older(G);stronger(G)
