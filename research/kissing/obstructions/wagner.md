# Excluding eight residual points with the Wagner graph

**Claim.** A 42-point spherical kissing code in $\mathbb R^5$ cannot consist of 17 antipodal pairs and eight other points whose incompatibility graph is the Wagner graph $M_8$. Here all points have unit norm, distinct points have inner product at most $1/2$, and incompatibility means inner product strictly below $-1/2$. The graph $M_8$ on indices modulo eight has edges $i\sim i+1$ and $i\sim i+4$.

This geometric argument assumes the indicated graph. Reducing all possible residual graphs to this one is a separate step. It uses only the [21-vector bound and positive kernels](strong-bound.md) and the inequalities proved below. Terminating decimals denote exact rationals. The [arithmetic checker](verify_wagner.py) reproduces the constants and the six corner bounds.

## The eight-cycle and its opposite pairs

Denote the eight points by $x_i$, and put $a_i=-x_i\cdot x_{i+1}$. For each cyclic edge take the four points indexed by $i,i+1,i+3,i+6$ together with one representative of each antipodal pair. The last two of the four are compatible with each other and with both endpoints, so we have 19 good rows among 21. The [exceptional-pair bound](strong-bound.md) yields
$$
a_i^2>.41739>.646^2.
$$
Set $g=.646$, $k=.9841$. The path from $x_i$ via $-x_{i+1}$ to $x_{i+2}$ has angular length $\arccos a_i+\arccos a_{i+1}\ge\pi/3$. Consequently
$$
g\le a_i\le \cos(\pi/3-\arccos g)
=\tfrac12(g+\sqrt{3(1-g^2)})<k. \tag{1}
$$

Write $s_i=1+x_i\cdot x_{i+4}\in[0,1/2]$ and set
$$
u_i=(-1)^i(x_i-x_{i+4})/2,\qquad v_i=(-1)^i(x_i+x_{i+4})/2.
$$
Then $u_{i+4}=-u_i$, $v_{i+4}=v_i$, $\|u_i\|^2=1-s_i/2$ and $\|v_i\|^2=s_i/2$. In the block starting at $i$ use the abbreviations
$$
a=a_i,\quad b=a_{i+4},\quad s=s_i,\quad t=s_{i+1},
\quad r=\sqrt{st},\quad z=s+t.
$$
The two cross inner products $x_i\cdot x_{i+5}$ and $x_{i+4}\cdot x_{i+1}$ sum to at most one, so
$$
(a+b-1)/4\le v_i\cdot v_{i+1}\le r/2.
$$
Since $a+b=2u_i\cdot u_{i+1}+2v_i\cdot v_{i+1}$, we have
$$
(a+b-1)/2\le r\le1/2,\qquad a+b-r\le 2u_i\cdot u_{i+1}. \tag{2}
$$

For the four blocks $i=0,1,2,3$, the sum of $u_i\cdot u_{i+1}$ equals $u_0\cdot(u_1-u_3)+u_2\cdot(u_1+u_3)$. By Cauchy–Schwarz and the parallelogram identity this is at most
$$
\sqrt{2(\|u_0\|^2+\|u_2\|^2)(\|u_1\|^2+\|u_3\|^2)}
\le\frac1{\sqrt2}\sum_{i=0}^3\|u_i\|^2.
$$
Hence the four quantities
$$
C_i=a+b-r-\frac{2-z/2}{\sqrt2}
$$
have nonpositive sum by (2), because $\sum_i(2-z/2)=2\sum_i\|u_i\|^2$.

## A strict block estimate

Let $h(x)=x^4-x^2/4$, $\lambda=1.577$. We prove
$$
h(a)+h(b)+\tfrac12(h(1-s)+h(1-t))-\lambda C_i<3/4. \tag{3}
$$

For fixed $r$ the dependence on $z$ in twice the left side comes from
$$
\begin{aligned}
h(1-s)+h(1-t)-\lambda z/\sqrt2
={}&3/2-(7/2+\lambda/\sqrt2)z
+\tfrac{23}4(z^2-2r^2)\\
&-4(z^3-3r^2z)+z^4-4r^2z^2+2r^4.
\end{aligned}
$$
As $2r\le z\le1$, the derivative has $r^2$ coefficient $12-8z\ge0$. Substituting $r^2\le z^2/4$ bounds that derivative above by
$$
-7/2+23z/2-9z^2+2z^3-\lambda/\sqrt2.
$$
Writing $w=(1-z)/2$ gives $1+w-12w^2-16w^3-\lambda/\sqrt2\le1+1/48-\lambda/\sqrt2<0$. Thus the largest upper bound comes from $z=2r$, that is $s=t=r$. It suffices to bound
$$
F(a,b,r)=h(a)+h(b)+h(1-r)+\lambda\big((2-r)/\sqrt2+r-a-b\big).
$$

On $[1/2,1]$, $h''(x)=12x^2-1/2>0$. For fixed $a,b$, convexity in $r$ on (2) therefore reduces the bound to $r=(a+b-1)/2$ and $r=1/2$. After either substitution the result is convex in $(a,b)$ on $[g,k]^2$, so it is bounded by its corner values. Replacing $1/\sqrt2$ by $.707107$ increases each value. The table shows upper bounds rounded upwards.

| $a$ | $b$ | $r=(a+b-1)/2$ | $r=1/2$ |
|---:|---:|---:|---:|
| .646 | .646 | .749388 | .563325 |
| .646 | .9841 | .673497 | .656106 |
| .9841 | .9841 | .745841 | .748886 |

These are all below $3/4$, proving (3).

## Contradiction

Summing (3) over the four blocks counts every cycle edge once and every diameter twice with coefficient $1/2$. Since $\sum C_i\le0$ and $h$ is even, the sum of $h(x_i\cdot x_j)$ over the twelve edges is strictly less than three. The remaining unordered pairs contribute nonpositively.

Give each of the 17 base representatives weight one and each of the eight residual points weight $1/2$. Since $h(x\cdot y)-1/28$ is a positive semidefinite kernel, the weighted sum over ordered pairs including the diagonal is at least $21^2/28$. All off-diagonal pairs involving a base representative contribute nonpositively. The upper bound on the weighted sum is therefore strictly less than
$$
17(3/4)+\tfrac14(8(3/4)+2\cdot3)=21^2/28,
$$
a contradiction.
