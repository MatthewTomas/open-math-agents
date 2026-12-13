"""The same rank test after diagonal scaling. Exact row, optional numerical search."""
from itertools import combinations
D=10**9
A=10000
S=100
pairs=list(combinations(range(7),2))
def row(data,lo,hi):
    """Scaled as in rank.py. Round each slope down and compensate in the constant with the upper endpoint."""
    if len(data)==2:r,u=data;s=[S]*7
    else:r,u,s=data
    assert type(r)==int and r>=0 and len(u)==7
    n=len(u[0])
    assert 0<=n<=7 and all(len(a)==n and all(type(z)==int for z in a) for a in u)
    assert len(s)==7 and all(type(z)==int for z in s)
    assert D%(A*A)==0
    f=D//(A*A)
    C=sum((s[i]**2*D-S*S*(r+f*sum(z*z for z in a)))**2 for i,a in enumerate(u))-2*(r*S*S)**2
    lin=[]
    for k,(i,j) in enumerate(pairs):
        h=s[i]*s[j]
        y=S*S*f*sum(x*z for x,z in zip(u[i],u[j]))
        C+=2*(y*y-h*h*int(lo[k])*int(hi[k]))
        b=2*h*(h*int(lo[k]+hi[k])-2*y)
        m=b//S**4
        C+=(b-m*S**4)*int(hi[k])
        lin.append(m)
    return -((-C)//S**4),lin

def suggest(d,V):
    """Original unweighted suggestion."""
    import numpy as np
    for k in range(3,8):
        r=sum(d[:k])/(k-2)
        if k==7 or r<=d[k]:break
    if r<=0 or not np.isfinite(r):return None
    U=V[:,k:]*np.sqrt(np.maximum(d[k:]-r,0))
    return [int(round(r*D)),np.rint(U*A).astype(int).tolist()]

def scaled(G,L,U,iters=6):
    """A few projected ascent steps using the gradient of the optimized spectral bound."""
    import numpy as np
    i,j=np.triu_indices(7,1)
    x=G[i,j]
    var=(np.asarray(U)/D-x)*(x-np.asarray(L)/D)
    W=np.zeros((7,7));W[i,j]=W[j,i]=var
    s=np.ones(7); best=-1e100
    for _ in range(iters):
        H=G*np.outer(s,s)
        d,V=np.linalg.eigh(H)
        for k in range(3,8):
            r=sum(d[:k])/(k-2)
            if k==7 or r<=d[k]:break
        if r<=0:break
        v=s**2;w=W@v
        score=r*r*(k-2)-d[:k]@d[:k]-w@v
        if score>best:best=score;b=s
        else:break
        grad=4*((V[:,:k]**2)@(d[:k]*(r-d[:k]))/s-w*s)
        grad-=s*(s@grad)/7
        n=np.linalg.norm(grad)
        if n<1e-10:break
        s=np.maximum(s+.32*grad/n,.05)
        s*=np.sqrt(7)/np.linalg.norm(s)
    if best<=-1e99:return None
    s=np.rint(b*S).astype(int)
    data=suggest(*np.linalg.eigh(G*np.outer(s,s)/S**2))
    return data+[s.tolist()] if data else None
