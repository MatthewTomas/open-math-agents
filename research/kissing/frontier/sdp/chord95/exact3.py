"""Independent proof verifier. No third-party dependencies."""
from fractions import Fraction as Q
from itertools import combinations
import sys,json,gzip,proof as cutlib
if not __debug__:raise RuntimeError("Enable assertions")
D=10**9
PAIRS=list(combinations(range(7),2))
GRAPHS={
    1:'01 05 12 23 26 34 45 56',
    3:'01 03 12 23 26 34 45 56',
    4:'01 03 12 16 23 25 34 45 46',
    5:'01 03 12 14 23 26 34 45 56',
    6:'01 03 06 12 14 23 25 34 45 56',
}
def setup(k):
    E={tuple(map(int,e)) for e in GRAPHS[k].split()}
    lo=[];hi=[]
    for a,b in PAIRS:
        if (a,b) not in E:
            lo.append(-D//2);hi.append(D//2)
            continue
        others=[x for x in range(7) if x!=a and x!=b and tuple(sorted([x,a])) not in E and tuple(sorted([x,b])) not in E]
        strong=any(t not in E for t in combinations(others,2))
        lo.append(-D);hi.append(-646*D//1000 if strong else -D//2)
    assert k==3
    hi[PAIRS.index((2,3))]=-950*D//1000
    return lo,hi
def thresholds():
    assert 2*Q('.646')**2*(Q('.646')**2-Q(1,4))<Q(429,3070)
    for n,minimal in [(1,Q('.11530')),(2,Q('.0551'))]:
        d=Q(1,8*n)
        center=Q(4)+Q(2*n-1,8*n)
        r=Q(5,6)*(Q(21,5)-center)
        correction=1+max(Q(0),Q(25,27)-(1-Q(10,9)*d)**2)
        value=(17*Q(25,27)*d*d-28*r*r)/correction
        assert value>minimal
        print('denominator',n,'exact lower',value,'certificate lower',minimal)
def grid(lo,hi):
    out=[]
    for l,u in zip(lo,hi):
        if u<=-205*D//1000 or l>=205*D//1000:
            assert 12*min(abs(u),abs(l))**2>D*D//2
            m=(l+u)*(l*l+u*u-D*D//4)
            c=l**4-l*l*(D*D//4)-l*m
        else:
            amp=max(abs(l),abs(u))
            assert amp<=D//2
            r=D**2//4-amp*amp
            mid=(l+u)//2
            m=-2*r*mid;c=r*mid*mid
        out.append((m,c))
    return out
def margin(lo,hi,proof):
    coef=[0]*21
    constant=0
    lines=grid(lo,hi)
    for kind,mul,v in proof:
        if kind=='O':
            assert type(mul)==int and mul>0 and type(v)==int and v==0
            less,more=((0,3),(1,2))
            coef[PAIRS.index(more)]+=mul
            coef[PAIRS.index(less)]-=mul
            continue
        if kind=="B":
            assert type(mul)==int and mul>0 and type(v)==int
            z,a=cutlib.line(v,lines,lo,hi)
            constant+=mul*a
            for j in range(21):coef[j]+=mul*z[j]
            continue
        assert len(v)==7 and all(type(u)==int for u in v)
        assert type(mul)==int and mul>0
        norm=sum(w*w for w in v)
        if kind=='P':
            constant+=mul*norm*D
            for j,(a,b) in enumerate(PAIRS):
                coef[j]+=mul*2*v[a]*v[b]
        else:
            if kind=='R':
                assert min(v)>=0 and max(v)<=2 and sum(v)==8
                extra=11530 if all(x%2==0 for x in v) else 5510
                constant+=mul*((3*norm-48)*(D**4//4)-4*extra*(D**4//100000))
                factor=2
            else:
                assert kind=='W' and min(v)>=0 and sum(v)>0
                constant+=mul*(12*norm-3*sum(v)**2)*D**4
                factor=32
            for j,(a,b) in enumerate(PAIRS):
                m,c=lines[j]
                scale=mul*factor*v[a]*v[b]
                coef[j]+=scale*m
                constant+=scale*c
    return -(constant+sum(y*(u if y>0 else l) for y,l,u in zip(coef,lo,hi)))
def verify(k,path=None):
    assert k==3
    with gzip.open(path or 'graph%d.jsonl.gz'%k,'rt') as stream:
        stack=[(*setup(k),0)]
        leaves=0;rows=0;maxdepth=0
        for line in stream:
            lo,hi,depth=stack.pop()
            maxdepth=max(maxdepth,depth)
            data=json.loads(line)
            if data[0]=='S':
                _,j,b=data
                assert type(j)==type(b)==int and 0<=j<21 and lo[j]<b<hi[j]
                left=hi.copy();left[j]=b
                right=lo.copy();right[j]=b
                stack.extend([(lo,left,depth+1),(right,hi,depth+1)])
            else:
                assert margin(lo,hi,data)>0
                leaves+=1;rows+=len(data)
        assert not stack,'Incomplete tree'
        print('graph',k,GRAPHS[k],'leaves',leaves,'inequalities',rows,'max depth',maxdepth)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    thresholds()
    for k in map(int,sys.argv[1:]):verify(k)
