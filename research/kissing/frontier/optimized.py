"""Exact checks for the two-exceptional-row bound in optimized.md."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O to check assertions.")
t=F(5,36)
k=F(1,12)
L=F('.00366')
C=F(3,4)*(t-2*L/3)**2
a=1-2*k*k
b=2*(1-2*k)
def A(w):return a+b*w-w*w
def h(x):return x**4-x*x/4
assert a==F(71,72) and b==F(5,3)
assert F(81,100)*t*t==F(1,64)
assert (F(3,4)*t+(1-2*k)/64+L/2)/F(3,4)<F('.17')
assert F(3,4)*t>L/2
assert A(-F('.17'))>0 and A(F('.17'))>0
# Verify the polynomial identity at five points. Both sides have degree <=4.
g=[F(10635819073,1200000000000),F('.184675914438'),F('.859359375'),-F('1.1026125')]
def G(z):return sum(g[i]*z**i for i in range(4))
for z in map(F,range(-2,3)):
    q=F(81,100)*(t*t-z*z)
    N=F(3,4)*z+(1-2*k)*q-L/2
    assert (F(3,4)+q)*(q*a-C)+N*N==(t-z)*G(z)
x=-F(1,11)
assert G(x)>F('.000005')
assert abs(g[1]+2*g[2]*x+3*g[3]*x*x)<F('.0011')
assert g[3]<0 and g[2]+g[3]*(t+2*x)>F('.9')
assert 4*F('.9')*F('.000005')>F('.0011')**2
B=19*C-F(7,64)+F(7,4)*L-7*L*L
assert B==F(5475836099,33750000000)
assert B>2*h(F('.66033'))
print('Good-row lower intercept:',B,'absolute product > .66033.')

# Rounding the compatible terms on both exceptional rows.
assert A(-F('.055'))>8*b*F('.055') and A(F('.055'))>8*b*F('.055')
def H(y):return y*(y-F('.25'))
def delta(y):return 2*H(y)+L-b*(y-F('.375'))
assert F('.66033')**2>F('.435')
assert 4*F('.451')-F(1,2)-b<0
assert F('.062')<delta(F('.44'))<delta(F('.435'))<F(5,24)
assert F(3,4)+H(F('.44'))<F('.834')
w=F('.038')
P=w*F('.062')-F('.834')*w*w
x0=F('.66173')
assert x0*x0<F('.44') and B+2*P>2*h(x0)
print('Exceptional row bonus each:',P,'absolute product >',x0)

# Four-point deduction. Use the smaller outside magnitude as x.
T=F('.9775')
x1=F('.6715')
assert x1>T/2 and (x1-T/2)**2>F(3,4)*(1-T*T)
assert 2*(1-T)<F('.213')**2
assert x1*x1<F('.451')
assert F(3,4)+h(x1)<F('.841') and F(3,4)+h(x1)+F(1,64)<F('.86')
w=F('.035')
assert w*delta(x1*x1)-F('.841')*w*w>F('.001')
def low(x):return (x-F('.5'))**2/(1-T)-1
def high(x):return 1-(2*x-F('.213'))**2/2
assert 0<low(x0)<low(x1)<high(x1)<high(x0)<F('.5')
def gap(l,r):
    s,t=low(l),high(l)
    q=min(-h(s),-h(t))
    lower=b*(s*s+q)-delta(l*l)
    upper=b*(t*t+F(1,64))-delta(r*r)
    d=max(F(0),min(lower,F(5,12)-upper))
    bonus=max(w*d-F('.86')*w*w for w in map(F,['0','.035','.055']))
    return B+F('.001')+a*q+bonus-2*h(r)
steps=100
xs=[x0+i*(x1-x0)/steps for i in range(steps+1)]
margin=min(gap(l,r) for l,r in zip(xs,xs[1:]))
assert margin>F('.0003')
print('Four-point contradiction across',steps,'intervals with gap > .0003.')
print('Central edge magnitude <',T)
