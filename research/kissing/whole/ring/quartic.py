"""Certify one cube inequality via concavity on the interior cells."""
from itertools import product
D=10**5
R=39*D//100
V=[v for v in product((-1,0,1),repeat=7) if v>(0,)*7]
def check(w,b,centers):
    # Requires B <= .045 T, which is verified by the caller.
    assert 3*R**2+2*D*R>=123*D*D//100
    assert all(100*b[i][i]>=-123*w[i] for i in range(7))
    assert len(centers)==len(V)
    for s,center in zip(V,centers):
        assert len(center)==s.count(0) and all(type(z)==int and abs(z)<=R for z in center)
        it=iter(center)
        x=[v*D if v else next(it) for v in s]
        value=0
        for j,row in enumerate(b):
            a=x[j]; y=D*D*sum(z*u for z,u in zip(row,x))
            value+=a*y+w[j]*a*a*(a*a-D*D)
            if s[j]:continue
            error=y+w[j]*a*(2*a*a-D*D)
            if abs(a)==R and a*error>=0:continue
            gap=w[j]*(955*D*D//1000-R*R-2*R*abs(a)-3*a*a)
            assert gap>0
            value+=(error*error+gap-1)//gap
        assert value<=0, (s,value)
