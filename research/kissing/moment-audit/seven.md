# A narrow exclusion for the seven-cycle case in dimension five

Suppose 17 unit base vectors $g$ in $\mathbb R^5$ have pairwise absolute inner products at most $1/2$. Suppose each is also absolutely compatible with seven unit vectors $x_0,\ldots,x_6$ (indices modulo seven). Assume the cyclic neighbors have negative inner products below $-1/2$ and all nonneighbors have absolute inner products at most $1/2$. Put
$$
 a_i=-x_i\cdot x_{i+1},\qquad b_i=x_i\cdot x_{i+2},\qquad c_i=x_i\cdot x_{i+3}.
$$
Bars denote arithmetic means. I obtain
$$
 \bar a < 0.8460105.
$$
For comparison, the seven vectors alone obey the sharp elementary bound $\bar a\le a_*\simeq0.846010735815$. The improvement above uses the 17 base directions. It leaves most of the seven-cycle case open. Each individual edge also obeys $a_i^2>0.42439$ by the [nineteen-row bound](README.md), taking the base together with $x_{i+3},x_{i+5}$ as good rows.

All finite decimals in the proof below denote exact rational numbers. The [certificate](c7_certificate.py) checks the finite inequality and the scalar comparisons using integer and rational arithmetic. Its [output](c7-certificate.log) records the counts. Run `python3 c7_certificate.py` with assertions enabled.

## A Fourier inequality on a cube

Set $\theta=2\pi/7$. Let $P$ be orthogonal projection in $\mathbb R^7$ onto the constant, cosine and sine vectors of frequency one. For every $z$ with $Pz=0$ and $|z_i|\le1$,
$$
 \sum_i z_i^4\le(237/250)\sum_i z_i^2. \tag{1}
$$
Here are the details of the finite certificate. The three equations for $Pz=0$ have columns $(1,2\cos(i\theta),\sin(i\theta)/\sin\theta)$ in the real cubic field with generator $r=2\cos\theta$. The recurrence $t_{j+1}=rt_j-t_{j-1}$ yields all columns. The identity $1+2\sum_{j=1}^3\cos(j\theta)=0$ gives $r^3+r^2-2r-1=0$. Since $\theta<\pi/3$, the root is greater than one. The cubic is strictly increasing there and the script brackets the root between successive multiples of $10^{-18}$.

Fix a sign pattern and absorb its signs into the columns, leaving all coordinates in $[0,1]$. Rotations, reversal and simultaneous sign reversal reduce the 128 patterns to nine representatives. Every triple of columns is independent because a line meets a circle in at most two points. Hence at each vertex at least four box constraints are active. Enumerate four fixed coordinates, set them to zero or one, and solve for the other three by Cramer's rule. Each sign check uses reduced cubic-field arithmetic with rational enclosing intervals. A zero reduced polynomial gives exact zero. Any undecided comparison would fail the check. Keep coordinate enclosures for each feasible nonzero vertex, allowing duplicates.

For every quadruple of vertices $u^1,\ldots,u^4$ with repetition, verify
$$
 6\sum_i u_i^1 u_i^2 u_i^3 u_i^4
 \le (237/250)\sum_{j<k} u^j\cdot u^k.
$$
Use upper endpoints on the left and lower endpoints on the right. All coordinates are nonnegative. A quadruple containing the origin automatically satisfies the condition. There are 357,316 other checked inequalities. Averaging over four independent draws from any convex combination of vertices proves (1) at its barycenter.

For $|z_i|\le1/2$ without the subspace restriction, (1) implies
$$
 \sum_i z_i^2(1/4-z_i^2)\ge .013\|z\|^2-2\|Pz\|. \tag{2}
$$
Indeed put $u=(I-P)z$, $\eta=\|Pz\|$. The diagonal entries of $P$ are $3/7$, so $|u_i|\le1/2+\sqrt{3/7}\,\eta$. Shrink $u$ by the divisor $1+2\sqrt{3/7}\,\eta$ to obtain $v$ inside the half-sized cube. Since $\|v\|\le\sqrt7/2$, $\|u-v\|\le\sqrt3\eta$ and orthogonality gives $\|z-v\|\le2\eta$. The derivative of $t^4-.237t^2$ on $[-1/2,1/2]$ has absolute value at most $.263$ (check the endpoints and the two roots of $12t^2=.474$). The sum of these polynomials is therefore $.7$-Lipschitz on that cube. By (1) applied to $2v$ it is nonpositive at $v$. This proves (2) with room to spare.

## What near equality of the spectral bound forces

Write $t_i=\cos(i\theta)$ and let $X$ be the matrix with rows $x_i^T$. The nonnegative quantities
$$
 \lambda_0=\|\sum_i x_i\|^2/7=1-2\bar a+2\bar b+2\bar c,\qquad
 \lambda_1=\|\sum_i e^{\mathrm i i\theta}x_i\|^2/7
 =1-2t_1\bar a+2t_2\bar b+2t_3\bar c
$$
satisfy
$$
 \lambda_1-t_3\lambda_0+2(t_2-t_3)(1/2-\bar b)
 =2(t_1-t_3)(a_*-\bar a),\qquad
 a_* = \frac{1+t_2-2t_3}{2(t_1-t_3)}.
$$
All terms on the left are nonnegative. Equality is attained for the seven-vector Gram matrix with constant entries $a_i=a_*$, $b_i=1/2$, $c_i=a_*-1$. Its Fourier eigenvalues at frequencies 0 and $\pm1$ vanish, and the pairs at frequencies $\pm2,\pm3$ lie in $(.28,.29)$ and $(3.21,3.22)$ respectively, so it has rank four.

Assume $\bar a\ge.8460105$. The right side is less than $J=.00000074$. Consequently
$$
 \operatorname{Tr}(X^TPX)=\lambda_0+2\lambda_1\le2J,\qquad
 \sum_i(1/2-b_i)<.000004.
$$
Define $A_i=a_i+a_{i-1}$, $B_i=b_i+b_{i-2}$ and $C_i=c_i+c_{i-3}$. Taking the row inner product with the constant sum, and the real part of the first Fourier sum rotated to index $i$, gives
$$
 |1-A_i+B_i+C_i|<.0025,\qquad
 |1-t_1A_i+t_2B_i+t_3C_i|<.0023.
$$
These estimates follow by Cauchy from $7\lambda_0$ and $7\lambda_1$. Subtract $t_3$ times the first expression from the second. Since $|B_i-1|<.000004$, we get $|A_i-2a_*|<.0031$ and then $|C_i-2(a_*-1)|<.00561$. Alternately summing around each odd seven-cycle inverts the pair sums with a factor at most $7/2$. In particular
$$
 |a_i-a_*|<.011,\quad a_i<.858,\quad -.174<c_i<-.134.
$$
Put $A=X^TX$, $H(t)=t^4-t^2/4$. Then
$$
 \operatorname{Tr}(A^2)<21.3,\qquad
 R:=\tfrac{16}{49}\sum_{i,j}H(x_i\cdot x_j)-3<.223. \tag{3}
$$
The first bound uses $7+14(.858^2+.25+.174^2)$. For the second, $H''\le12$ and $H'(a_*)>0$ give $\overline{H(a_i)}\le H(.846011)+6(.011)^2$ by Taylor's inequality and $\bar a\le a_*$. Also $H(b_i)\le0$ and $H(c_i)\le H(.134)$. Apply these three bounds to $R=\tfrac{16}7[3/4+2\overline{H(a_i)+H(b_i)+H(c_i)}]-3$.

## The extra cost of the base directions

Use weight one on each base vector and $4/7$ on each cycle vector, with total weight 21. Define $D=\sum_g gg^T+(4/7)A-(21/5)I$, $E=\|D\|_F^2$. The [degree-two and degree-four decomposition](../obstructions/strong-bound.md) bounds the weighted energy below by $21^2/28+(5/12)E$. The base off-diagonal terms are nonpositive. The base diagonal contributes $17(3/4)$, so
$$
 R\ge\tfrac5{12}E+\tfrac87\sum_g\sum_i (g\cdot x_i)^2(1/4-(g\cdot x_i)^2). \tag{4}
$$
By (3), $\|D\|_F<.8$. Hence $\sum_g gg^T\preceq5I$. Applying Cauchy gives
$$
 \sum_g\|PXg\|\le\sqrt{17\sum_g\|PXg\|^2}
 \le\sqrt{17\cdot5\operatorname{Tr}(X^TPX)}<.0113.
$$
Also
$$
 \sum_g\|Xg\|^2=29.4-\tfrac47\operatorname{Tr}(A^2)+\langle D,A\rangle.
$$
Use (2) in (4), write $w=(8/7)\cdot .013$, and complete a square in $D$. This gives
$$
 R\ge w(29.4-\tfrac47\cdot21.3)
   -\frac{w^2\cdot21.3}{4(5/12)}-\tfrac{16}7\cdot.0113
 >.227,
$$
contradicting (3).
