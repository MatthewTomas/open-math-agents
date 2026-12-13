"""Exact box implementation of the arbitrary residual-row inequality."""
from itertools import combinations
D=10**9;A=1000
pairs=list(combinations(range(7),2))
scale=12*D**4*A*A
def psi(z):
    return z*z*(13*D*D-12*z*z)
def line(data,L,U):
    w,u,x=data
    assert len(w)==len(u)==7 and len(x)==21 and all(type(z)==int for z in w+u+x)
    assert sum(w)==4*A and min(w)>=0 and min(u)>=0 and all(23*y<=3*z for y,z in zip(u,w))
    p=[(-33*A+z)*D**4 for z in w]
    step=5*D**4*A//2
    const=(9*sum(z*z for z in w+u)-36*A*A)*D**4
    lin=[]
    for k,(i,j) in enumerate(pairs):
        a,b=L[k],U[k]
        P=psi(x[k])
        p[i]+=w[j]*P;p[j]+=w[i]*P
        def value(y):
            h=y*(12*y-3*D*D)
            q=y*(13*D*D-12*y)
            return 2*(w[i]*w[j]*h+u[i]*u[j]*abs(h)+(u[i]*w[j]+u[j]*w[i])*abs(q-P))
        lo=min(a*a,b*b) if a*b>0 else 0;hi=max(a*a,b*b)
        lval=value(lo);rval=value(hi)
        m=(rval-lval+hi-lo-1)//(hi-lo) if hi>lo else 0
        const+=lval-m*lo
        if m>=0:
            lin.append(m*(a+b));const-=m*a*b
        else:
            z=(a+b)//2
            lin.append(2*m*z);const-=m*z*z
    const-=2*sum(y*min(t%step,(-t)%step) for y,t in zip(u,p))
    return const,lin

def pick(G):
    import numpy as np
    H=G**4-G**2/4
    try:t=np.linalg.solve(H+1e-7*np.eye(7),np.ones(7))
    except np.linalg.LinAlgError:return None
    t=np.clip(t,0,5)
    if t.sum()<.01:return None
    t=4*t/t.sum()
    R=t@H@t-3
    if R>.11:return None
    w=np.rint(t*A).astype(int);w[w.argmax()]+=4*A-w.sum()
    t=w/A
    s=.75-H@t+5/6*(G**2@t-4.2)
    e=abs(s-5/24*np.rint(s*24/5))
    v=np.minimum(e/.75,t*3/23)
    B=abs(H)-.75*np.eye(7)
    for _ in range(4):v=np.clip((e-B@v)/.75,0,t*3/23)
    if 2*v@e-v@abs(H)@v<R-.002:return None
    u=np.minimum(np.rint(v*A).astype(int),3*w//23)
    return [w.tolist(),u.tolist(),[int(round(G[i,j]*D)) for i,j in pairs]]
