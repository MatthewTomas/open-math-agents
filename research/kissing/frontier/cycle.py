"""Rational bounds for the cyclic counterexample to a residual-only strategy."""
from fractions import Fraction as F
def cubic(x): return x**3+x*x-2*x-1
r,s=F('1.2469796037'),F('1.2469796038')
assert cubic(r)<0<cubic(s)
u,v=r/2,s/2
# t_2 = (r^2-2)/2, t_3 = -1/2-t_1-t_2
p,q=(r**2-2)/2,(s**2-2)/2
l,h=-F(1,2)-v-q,-F(1,2)-u-p
assert -1<l<h<p<q<0<u<v<1
a=F(21,25)
# c = (2*a*t1-1-t2)/(2*t3)
num0,num1=2*a*u-1-q,2*a*v-1-p
assert 0<num0<num1
cmin,cmax=num1/(2*h),num0/(2*l)
assert F('-.14984')<cmin<cmax<F('-.14982')
# modes 0,2,3. The two modes +/-1 vanish by construction.
assert 2-2*a+2*cmin>F('.02')
assert 1-2*a*q+l+2*cmin*v>F('.28')
assert 1-2*a*h+u+2*cmax*q>F('3.2')
def H(t): return t**4-t*t/4
# Very loose worst case -1/64 on the negative third-neighbor term suffices.
energy=(F(3,4)+2*H(a)-F(2,64))/7
assert energy>F(3,16)
print('Five positive eigenvalues. The other two are zero by the formula for c.')
print('All probability weights have energy at least',energy,'>',F(3,16))
