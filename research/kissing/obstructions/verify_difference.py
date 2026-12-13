"""Exact changes of constants in difference.md. See also check_near.py."""
from fractions import Fraction as F
delta, eps, e0 = F(1,20000), F(22,10**6), F(1,10**8)
lo,hi = F('1.732'),F('1.733')
a=F('.646')
assert lo**2<3<hi**2
assert (1+delta*hi/2)**2/(4-delta**2)<F(1,4)+eps
assert ((2+delta**2)/(4-delta**2))**2<F(1,4)+e0
assert 20*(F('.25')+20*eps+F('.251'))<11
assert F('.14802')-330*eps>2*(a**4-a**2/4)
M=F('.000753')
assert F('.251')*(306*e0+136*eps)<M<2*(F('.75')-F('.749388'))
assert lo*a>F('.354') and (lo*a-F('.354'))**2>1-a*a
assert F('.998')**2<1-F('.05')**2 and (F('.998')-hi*F('.05'))/2>F('.455')
assert 2*F('.177')**2/F('2.18')>F(1,36)
assert (a+F('.64'))**2<3*(1-a*a)
assert lo*F('.05')/F('2.72')>F(1,36)
assert lo*F('.177')/8>F(1,36)
error=(50+F(8,6))*M+F('1.92')/200+18*eps
assert error<F('.05')
print('Distance limit',delta,'combined error',error,'<',F(1,20))
