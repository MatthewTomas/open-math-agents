"""Rational checks for the edge-sum fourth-moment lower bound."""
from fractions import Fraction as Q
if not __debug__:raise RuntimeError('Enable assertions')
def check():
    # Convex cubic endpoint, with uniform second derivative >=5.
    x=Q(4,5)
    P=2-Q(43,8)*x+4*x*x-x**3/2
    d=-Q(43,8)+8*x-3*x*x/2
    assert P==Q('.004') and d==Q('.065') and P>d*d/10
    assert Q(2,15)-Q(1,21)==Q(3,35)
    assert Q(2,15)+Q(1,21)==Q(19,105)
    assert Q(21)*Q(3,35)==Q('1.8')
    assert Q(2)*Q(4,5)/(4*Q(5,12))==Q('.96')
    assert 1-Q(2,3)+Q(1,21)==Q(8,21)
    # Actual allowed clipping, n=2,3.
    for n in (2,3):
        d=Q(1,8*n)
        eta=Q(5,6)*(d-Q(1,20))
        assert 17*Q(25,27)*d*d-28*eta**2>Q('.05844' if n==2 else '.02597')
        assert (1-Q(10,9)*d)**2>=Q(25,27*n)
        for w in (-Q(10,9)*d,Q(10,9)*d):
            assert 1+w-Q(25,54*n)>=Q('.75')*(1+w)
            for r in (Q('.045'),Q('.49')):
                assert Q(1,6)+w*(4*r/3-Q(1,6))<=Q(3,16)*(1+w)
    # Upper bound for the second derivative on 0<=r<=1.
    # P'' <= -3.6 + .96*c^2 + positive endpoint & m terms.
    # (r^2(c−2r/3)^2)'' >= -c^2, and m'' = -38/105.
    assert -Q('3.6')+Q('.96')*Q(3,16)**2+4*Q(3,4)+Q(28,96)*Q(38,105)+Q(28)*Q(38,105)*Q(3,80)<0

def phi(r,n=0,pairmass=0):
    theta=Q('.75') if n else Q(1)
    c=Q(1,6) if n else Q(3,16)
    eta=Q(5,6)*(Q(1,8*n)-Q(1,20)) if n else 0
    m=c*r/5-Q(19,105)*r*r if n else 0
    return theta*(Q('4.2')*c*r-Q('1.8')*r*r-c*c+pairmass*(r*r/4-c/2)**2-28*eta*m
              -theta*(Q('.96')*r*r*(c-2*r/3)**2+Q(4,21)*r**4+14*m*m))
if __name__=='__main__':
    check()
    for s in ['.82','.89','.96']:
        r=2-2*Q(s)
        print(s,'unrestricted, no endpoint bonus:',phi(r),float(phi(r)))
    print('All fraction checks passed.')
