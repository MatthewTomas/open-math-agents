from fractions import Fraction as Q

eps=Q(6,10**6)
m=19
a,b=Q(367,432),Q(20,3)
h=lambda t:t**4-t*t/4
assert (Q(1,2)+Q('0.00000599'))**2 < Q(1,4)+eps
assert Q(1,4)+eps<Q('.251')
assert 20*(Q('.25')+20*eps+Q('.251'))<11
assert 11*m*a*a+2*a*b*11*m/64+420*Q('.251')*Q(41,36)**2 < 330
assert Q(233582525741,1578032824320)>Q('.14802')
assert Q('.14802')-330*eps>2*h(Q('.646'))
assert 441*Q('.251')*eps<2*(Q('.75')-Q('.749388'))
assert Q('.999')**2<1-Q('.04')**2
assert Q('1.732')**2<3<Q('1.733')**2
assert Q('.5')*Q('.999')-Q('.02')*Q('1.733')>Q('.464')
assert 4*(1-Q('.464'))==Q('2.144')
assert 2*Q('.16')**2/Q('2.144')>Q(1,42)
assert Q('1.341')**2<Q('1.8') and Q('.633')**2>Q('.4')
assert (Q('1.341')-Q('.633'))/2>Q('.35')
assert Q('1.732')*Q('.04')/Q('2.6')>Q(1,42)
assert Q('1.732')*Q('.16')/8>Q(1,42)
for u in [Q('.4'),Q('.9744')]:
    assert 4*u*(1-u)*(2*u-Q(1,4))**2>Q('.53')**2
assert 2*(Q('.53')-2*Q('.545')/3)==Q(1,3)
assert 3*Q('1.733')/16<2*Q('.545')/3
assert 414*Q('.251')<104
end=58*104*eps+Q('1.92')/(4*58)+(8*Q(104,6)+18)*eps
assert end<Q('.05')
print('Larger tolerance passed all exact scalar checks.')
print('Total bound on distance to the quarter-grid:',end,'<',Q(1,20))
