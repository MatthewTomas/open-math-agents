"""Independent integer arithmetic checker of the tree and matrix inputs."""
import gzip,json,sys
from geometry import pairs,initial,tighten,grid,D,limits
import proof

if not __debug__:raise RuntimeError('Assertions required')

# Normalization constant per row. All rows are evaluated with the same common multiple.
C=proof.Cscale*D**4
K={'O':C//D, 'P':C//(D*5000**2), 'W':C//(D**4*10**6), 'R':C//(4*D**4), 'B':1}
def margin(lo,hi,data):
    constant=0
    linear=[0]*21;bare=[0]*21;shift=[0]*21
    for tag,n,v in data:
        assert type(n)==int and n>0
        a=n*K[tag]
        if tag=='B':
            assert type(v)==int and v>=0
            t,y,c=proof.cert(v)
            constant+=n*c*D**4
            q=n*(proof.Cscale//proof.A**2)
            for j in range(21):
                linear[j]+=n*y[j]*D**3
                shift[j]+=q*t[j]
        elif tag=='O':
            assert v==0
            linear[pairs.index((1,2))]+=a
            linear[pairs.index((0,3))]-=a
        else:
            assert len(v)==7 and all(type(z)==int for z in v)
            norm=sum(x*x for x in v)
            if tag=='P':
                constant+=a*norm*D
                row,f=linear,2*a
            elif tag=='R':
                assert min(v)>=0 and max(v)<=2 and sum(v)==8
                loss=5844 if 1 in v else 13431
                constant+=a*(75000*norm-1200000-4*loss)*(D**4//100000)
                row,f=bare,2*a
            else:
                assert tag=='W' and sum(v)==1000 and min(v)>=0
                constant+=a*(12*norm-3000000)*D**4
                row,f=bare,32*a
            for j,(u,w) in enumerate(pairs):
                row[j]+=f*v[u]*v[w]
    for r,q in ((bare,250),(shift,234)):
        if any(r):
            for j,(m,b) in enumerate(grid(lo,hi,q)):
                linear[j]+=r[j]*m
                constant+=r[j]*b
    return -(constant+sum(z*(u if z>0 else l) for l,u,z in zip(lo,hi,linear)))

def verify(path):
    limits()
    stack=[(*initial(),0)]
    leaves=0;rows=0;depth=0
    with gzip.open(path,'rt') as stream:
        for line in stream:
            L,U,d=stack.pop();depth=max(depth,d)
            data=json.loads(line)
            box=tighten(L,U)
            if box is None:
                assert data==['X']
                leaves+=1
                continue
            lo,hi=box
            if data[0]=='S':
                _,j,b=data
                assert type(j)==type(b)==int and 0<=j<21 and lo[j]<b<hi[j]
                left=hi.copy();left[j]=b
                right=lo.copy();right[j]=b
                stack.extend([(lo,left,d+1),(right,hi,d+1)])
            else:
                assert margin(lo,hi,data)>0
                leaves+=1;rows+=len(data)
    assert not stack,'Incomplete proof'
    print('verified',path,'graph 3, leaves',leaves,'rows',rows,'depth',depth,'matrices',proof.cert.cache_info().currsize)
if __name__=='__main__':
    for path in sys.argv[1:]:verify(path)
