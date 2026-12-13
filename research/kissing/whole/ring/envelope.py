"""Bounds on the sum of the two residual vectors of each edge. Integer arithmetic."""
from fractions import Fraction as Q
from bisect import bisect_left, bisect_right
from functools import lru_cache
D=10**9
A=1000
K=179200*D**4
I=[0,6,11,15,18,20,5]
# For each interval of length .005 from .74 through .86 choose the optimizing y near its middle.
nodes=[500]+list(range(740,1001,5))
params=[5000]+[4977,4930,4884,4838,4790,4740,4690,4640,4590,4540,4485,4430,4377,4322,4267,4212,4153,4096,4036,3976,3915,3852,3790,3750]+[3750]*28
assert len(nodes)==1+len(params)
def coeff(i,y):
    if y==5000:return (0,0,0)
    y=Q(y,10000)
    assert Q(3,8)<=y<Q(1,2)
    c=2*y+Q(3,4)/y-Q(5,2)
    b=2-2/y+Q(1,4)/y**3
    assert 0<c<=Q(1,4) and b>=c and 1/(2*y*y)>=2-b
    assert -Q('3.6')*b+Q('.96')*c*c+3*b<0
    r=2-2*Q(i,1000)
    m=Q('4.2')*c*r-Q('1.8')*b*r*r-c*c/b
    p=b*(r*r/4-c/(2*b))**2
    loss=Q('.48')*r*r*(c-2*b*r/3)**2+Q(2,21)*b*b*r**4
    return (int(m*K//1),int(p*K//1),int(-loss*K//1))
def point(j):
    return tuple(coeff(nodes[j],params[k]) for k in (j-1,j) if 0<=k<len(params))
table=[point(j) for j in reversed(range(len(nodes)))]
X=[-i*(D//1000) for i in nodes[::-1]]
def h(x):return 179200*x*x*(x*x-D*D//4)
H=list(map(h,X))
def at(v,p,s):
    return min(m*A+u*p+l*s for m,u,l in v)
def endpoint(x,p,s):
    j=bisect_right(X,x)-1
    if x==X[-1]:return at(table[-1],p,s)
    assert 0<=j<len(X)-1
    l,u=X[j],X[j+1]
    return (at(table[j],p,s)*(u-x)+at(table[j+1],p,s)*(x-l))//(u-l)
@lru_cache(maxsize=15000)
def line(l,u,p,s,w):
    # lower bound on Phi minus w*h, followed by restoring w times the h secant.
    f=endpoint(l,p,s);g=endpoint(u,p,s)
    m=(g-f)//(u-l) if l<u else 0
    b=f-m*l
    i,j=bisect_right(X,l),bisect_left(X,u)
    if i<j:
        z=179200*w*(l+u)*(l*l+u*u-D*D//4)
        c=w*h(l)-z*l
        for k in range(i,j):b=min(b,at(table[k],p,s)+c+(z-m)*X[k]-w*H[k])
    return m,b
def secants(lo,hi,w,u=None):
    a=[];b=[]
    s=2*A if u is None else sum(u)
    for i,k in enumerate(I):
        j=(i+1)%7
        v=max(w[i],w[j])*2
        if u is not None and u[i]:v=2*w[i]*w[j]//u[i]
        f,g=line(int(lo[k]),int(hi[k]),int(w[i])+int(w[j]),int(s),int(v))
        a.append(f);b.append(g)
    return a,b
if __name__=='__main__':
    for t in [500,740,750,780,800,820,830,840,850,860,890,910,920,940,960,977]:
        x=-t*10**6
        print(t, endpoint(x,1000,2000)/(K*A))
