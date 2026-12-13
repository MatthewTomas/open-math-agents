"""Exact checks of the scalar estimates in planar.md and stronger-input.md."""
from fractions import Fraction as F
from math import comb

def d2(u):
    return 4*u*(1-u)*(2*u-F(1,4))**2

for lower,upper,target in [
    (F('.32'),F('.995'),F('.24')),
    (F('.32'),F('.988'),F('.3635')),
    (F(5,12),F('.969'),F('.574')),
]:
    for u in [lower,upper]:
        assert d2(u)>target**2
assert F('.979')**2 < F('.96') and F('.825')**2 > F('.68')
assert ((F('.979')-F('.825'))/2)**2 > F('.005')
assert F('.11')**2 > F('.012')
assert F('.24')*F('.5')/F('.22')>F('.3635')
assert F('.3635') > F('.545')*2/3
assert 2*F('.36')*(2*F('.36')**2-F('.25')) < F('.007')
assert F('.007')**2 < 3*(F('.545')/(8*F('1.36')))**2
assert 3*F('1.155')**2>4 and 27*F('.385')**2>4
assert F('1.155')+F('.845')**2/8 < F('1.245')
assert F('1.245')*(F('.27')+F('.385')*(F('.5')-F('.27')**2))==F('.5408697075')<F('.545')
a=[-F('1.155'),16*F('.545')-F('.845'),2-12*F('1.155'),-12*F('.845'),24]
l,u=F('.27'),F('.5')
b=[sum(a[j]*comb(j,i)*l**(j-i)*(u-l)**i for j in range(i,5)) for i in range(5)]
c=[sum(b[i]*comb(k,i)/comb(4,i) for i in range(k+1)) for k in range(5)]
assert c==[F('.03461622'),F('.100312845'),F(489497,6000000),F('.026425'),F('.05')]
assert all(x>0 for x in c)
print('Quartic Bernstein coefficients:',c)
assert (48*F('.969')-26)**2>420
assert F('1.733')**2>3
assert (4*F('.924')**2-2)**2>2
assert 0<2-4*F('.383')**2 and (2-4*F('.383')**2)**2<2
assert -2+F('1.16')*F('1.733')/2+F('1.25')*F('.924')<F('.161')
assert F('.58')+F('1.25')*F('.383')<F('1.059')
assert F('.161')**2+F('1.059')**2<F('1.072')**2
assert (F('3.072')/3)**3/F('2.9')<F('.371')
assert F('.371')**2<3*(F('.574')*3/8)**2
print('Both sets of rational scalar bounds passed.')
