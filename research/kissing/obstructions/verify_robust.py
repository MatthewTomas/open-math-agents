"""Independent rational checks for c5-robust.md."""
from fractions import Fraction as Q

def d2(u):
    return 4*u*(1-u)*(2*u-Q(1,4))**2

assert Q('1.095')**2<Q('1.2') and Q('.775')**2>Q('.6')
assert (Q('1.095')-Q('.775'))/2 == Q('.16')
assert 2*Q('.16')**2/4>Q(1,80)
assert Q(3,4)/8**2>Q(1,80)**2
assert 1-Q('.16')**2<Q('.98')
for u in (Q('.4'),Q('.98')):
    assert d2(u)>Q('.45')**2
assert 2*(Q('.45')-2*Q('.545')/3)>Q('.17')
assert 3*Q(3,16)**2 < (Q('.45')-Q('.17')/2)**2
assert 2*(1+Q(160,3))==Q(326,3)
eps=Q(1,10**6)
assert Q(1,4)+eps<Q('.251')
assert 414*Q('.251')<104
energy=104*eps
assert Q(4,5)*Q(12,5)*energy<Q('.0142')**2
assert 326*energy/(9*Q('.17'))<Q('.0222')
assert Q('.0142')+Q('.0222')<Q('.037')
assert (8*Q(104,6)+18)*eps<Q('.001')
print('All rational scalar comparisons passed.')
print('Deficit contribution < .0142, angular contribution < .0222.')
print('Rounding contribution < .001. Sum < .0374 versus required .05.')
