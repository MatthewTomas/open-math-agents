"""Exact high-edge cuts from the frame lower bound and two-coordinate deficits."""
from fractions import Fraction as F
D=10**9
def validate():
    assert F(4,5)*F(12,5)*(F(51,4)-F(17**2,28))<(F('3.4')-F('1.24'))**2
    assert F('.9775')<1-F(2,5)**2/8
    assert 2*F('.875')**2-1>F('.5')
    assert F(71,72)*F('1.24')/2>F('.61')
    for n in (2,3):
        assert (1-F(10,9)*F(1,8*n)-F(25,54*n))*F('1.24')>F('.85')
def line(u,b):
    assert type(b)==int and b>=0
    if u<=875000000 or not b:return 0,0
    m=b*(D//100)
    c=-m*875000000-m*m//8
    c=min(c,(u-D//2)*(D-u)-m*u)
    return m,c
def coeff(den,v):
    if den==0:return 0,12400
    if den==2 and 1 not in v:return 13431,6100
    if den==2:return 5844,8500
    if den==3:return 2597,8500
    raise ValueError('denominator')
def affine(lo,hi,data,h,P):
    den,v,m=data
    assert den in (0,2,3)
    assert len(v)==len(m)==7 and all(type(x)==int for x in v+m)
    assert min(v)>=0 and sum(v)>0 and sum(v)%4==0
    n=sum(v)//4
    if den:assert n==den and max(v)<=n
    extra,rate=coeff(den,v)
    C=D**4*(3*sum(x*x for x in v)//1)//4-(300000+extra)*n*n*(D**4//100000)
    A=[]
    for j,(i,k) in enumerate(P):
        slope,b=h[j];w=2*v[i]*v[k]
        C+=b*w;A.append(slope*w)
        if j<7:
            a,c=line(-lo[j],m[j])
            R=n*min(v[i],v[k])*rate*(D**2//10000)
            A[j]+=R*a;C-=R*c
    return A,C,D**4*n*n
