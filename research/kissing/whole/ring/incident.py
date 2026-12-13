"""Edge-mass rows. Coefficients checked exactly on each interval."""
from geometry import D,pairs,edges,grid
A=1000
scale=179200*A*A*D**4
I=[pairs.index(e) for e in edges]
def poly(x):
    z=2*D+2*x
    return -1575*D**4+35280*z*D**3-82152*z*z*D**2+10752*z**3*D-27648*z**4
def secants(lo,hi,w):
    m=[];b=[]
    for idx,k in enumerate(I):
        l,u=lo[k],hi[k]
        mass=w[idx]+w[(idx+1)%7]
        def value(x):
            z=2*D+2*x
            return 4*A*poly(x)+175*mass*(8*z*z-3*D*D)**2
        fl,fu=value(l),value(u)
        a=(fu-fl)//(u-l) if l<u else 0
        assert a*(u-l)==fu-fl
        m.append(a);b.append(fl-l*a)
    return m,b
def row(data,L,U):
    w,u=data
    assert len(w)==len(u)==7 and all(type(x)==int and x>=0 for x in w+u)
    assert sum(w)==4*A and all(u[i]+u[i-1]<=w[i] for i in range(7))
    con=4*(33600*sum(z*z for z in w)-134400*A*A)*D**4
    slopes=[]
    for (i,j),(m,b) in zip(pairs,grid(L,U)):
        f=358400*w[i]*w[j]
        slopes.append(f*m);con+=f*b
    a,b=secants(L,U,w)
    for j,k in enumerate(I):
        con-=b[j]*u[j]
        slopes[k]-=a[j]*u[j]
    return con,slopes

def suggest(H,p,steps=10):
    import numpy as np
    M=np.eye(7);M=np.concatenate([M,.5*(M+np.roll(M,1,axis=0))],axis=1)
    K=M.T@H@M
    q=np.concatenate([np.zeros(7),p/2])
    # Accelerated projected gradient on the weight simplex.
    v=np.ones(14)*(4/14);x=v
    for k in range(steps):
        y=x-.16*(2*(K@x)-q)
        z=np.sort(y)[::-1]
        t=max((np.cumsum(z)-4)/np.arange(1,15))
        y=np.maximum(y-t,0)
        x=y+k/(k+3)*(y-v);v=y
    v=np.rint(2*A*v).astype(int)
    v[v.argmax()]+=8*A-v.sum()
    w=np.rint(M@v/2).astype(int);w[w.argmax()]+=4*A-w.sum()
    u=np.where(p>0,np.maximum(0,v[7:]//4-1),0)
    if w.min()<0 or (w-u-np.roll(u,1)).min()<0:return None
    return [w.tolist(),u.tolist()]

def pick(G,x,lo,hi):
    import numpy as np
    h=G**4-.25*G*G
    try:t=np.linalg.solve(h+1e-6*np.eye(7),np.ones(7))
    except np.linalg.LinAlgError:return None
    t=np.maximum(t,.01);t=t*4/t.sum()
    if t@h@t>3.15:return None
    w=np.rint(A*t).astype(int);w[w.argmax()]+=4*A-w.sum()
    m,b=secants(lo,hi,w.tolist())
    p=[(m[i]*x[k]*D+b[i])/(179200*A*D**4) for i,k in enumerate(I)]
    if max(p)<.0001:return None
    r=w.copy();u=np.zeros(7,dtype=int)
    for i in np.argsort(-np.array(p)):
        if p[i]<=0:continue
        j=(i+1)%7
        y=min(r[i],r[j])
        r[i]-=y;r[j]-=y;u[i]+=y
    return w.tolist(),u.tolist()
