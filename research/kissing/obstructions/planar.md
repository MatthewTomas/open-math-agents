# A weighted obstruction for the five residual points

**Working claim.** Suppose 18 unit vectors in $\mathbb R^5$ have pairwise absolute inner products at most $1/2$. Call them the base. Suppose five other unit vectors $x_i$, indexed modulo five, have absolute inner products at most $1/2$ against every base vector. They cannot satisfy both
$$
x_i\cdot x_{i+1}\le-\sqrt{8/25},\qquad |x_i\cdot x_{i+2}|\le1/2.
$$
The threshold $8/25$ on the squared inner product is an input to this proof. Deducing it from the weaker strict cycle condition requires a separate argument. All finite decimals below denote exact rationals.

The earlier [five-cycle investigation](https://aleckriebel.github.io/Math/research/kissing-number-5/) motivates the setting. Here the five weights can differ. This draft awaits review by a specialist.

## Why a weighted energy suffices

Put $h(t)=t^4-t^2/4$, $H(a)=h(\cos a)$, $L=\pi/3$, $A=\arccos\sqrt{.32}$. Write
$$
\alpha_i=\arccos(-x_i\cdot x_{i+1}),\quad
\beta_i=\arccos(x_i\cdot x_{i+2}),\quad
\delta_i=\beta_i-L,\quad S=\sum_i\delta_i.
$$
For probability weights $w_i$ we seek
$$
\sum_{i,j}w_iw_j h(x_i\cdot x_j)\le1/4. \tag{1}
$$

Indeed $h(x\cdot y)-1/28$ is a positive semidefinite kernel on the unit sphere in $\mathbb R^5$. One way to see this is to add the degree-four monic zonal kernel $t^4-2t^2/3+1/21$ to $5/12$ times the degree-two kernel $t^2-1/5$. Both are positive multiples of the usual Gegenbauer kernels. With base weights one and residual weights $3w_i$, the total energy is at least $21^2/28$. All off-diagonal terms involving a base vector are nonpositive, so by (1) it is at most $18(3/4)+9/4=21^2/28$. Thus (1) cannot be strict. Every base-to-residual inner product with positive residual weight must belong to $\{0,\pm1/2\}$.

We will prove (1) with strict inequality unless the five residual directions lie in a plane. In that plane the five lines will be distinct, with all five weights positive. A nonzero projection of a base vector onto this plane can have inner product zero on at most one line and absolute inner product $1/2$ on at most two lines. Thus every base vector is orthogonal to the plane. This is impossible since the base Gram matrix would have rank at most three and trace 18, but squared Frobenius norm at most $18+18\cdot17/4<18^2/3$.

## Metric constraints

The spherical triangle inequality applied to the alternating lift $x_0,-x_1,x_2,-x_3,x_4,-x_0$ and its rotations gives
$$
\sum\alpha_i\ge\pi,\quad
L\le\beta_i\le\alpha_i+\alpha_{i+1}\le2A,\quad
\beta_{i+1}+\beta_{i+3}\ge\pi-\alpha_i,\quad
\alpha_i+\alpha_{i+1}+\alpha_{i+2}+\beta_{i+3}\ge\pi. \tag{2}
$$
For the third inequality use the two-chord path from $x_{i+1}$ via $x_{i+3}$ to $x_i$. The fourth compares the three alternating steps from $x_i$ to $-x_{i+3}$ with the direct angular distance. In particular $L-A\le\alpha_i\le A<L$.

## Compression to a planar polygon

Choose numbers $v_i\ge0$, $\sum_i v_i=L$, and define
$$
a_i=L-v_{i+1}-v_{i+3},\qquad B_i=L+v_i.
$$
Then $\sum_i a_i=\pi$ and $a_i+a_{i+1}=B_i\ge L$. We choose them so $a_i\le\alpha_i$ for all $i$, hence also $a_i\ge L-A>0$.

If $S<L$, put $z=(L-S)/5$ and $v_i=\delta_i+z$. Then (2) gives $\alpha_i-a_i\ge2z$ and $B_i=\beta_i+z$.

If $S\ge L$, we can choose $0\le v_i\le\delta_i$ and $v_{i+1}+v_{i+3}\ge p_i:=L-\alpha_i$. Here is a proof. First minimize $\sum_i v_i$ subject to those inequalities, leaving out the sum equality. The constraints are feasible at $v=\delta$ by (2). By finite linear-programming duality the minimum equals
$$
\max_{z_i\ge0}\left(\sum_i p_i z_i-\sum_j\delta_j (z_{j-1}+z_{j-3}-1)_+\right),\qquad u_+=\max(u,0).
$$
Coordinates exceeding one can be cut to one without decreasing the objective, since $p_i\le\delta_{i+1}+\delta_{i+3}$. In the unit cube the objective is linear on each cell cut out by $z_i+z_{i+2}=1$. Each vertex is binary or all half. Indeed a fractional coordinate can be pinned only by such equalities with other fractional coordinates. Along a path their values alternate between $t$ and $1-t$ and can move, so a fractional vertex requires a cycle. The graph is a five-cycle.

The all-half value is $\sum p_i/2\le L$. For binary support $F$, subtract $\delta_j$ whenever both $j-1,j-3$ belong to $F$. It suffices to check the following cases up to rotation.

* A singleton costs at most $L$. An adjacent pair costs at most $L$ by (2). A pair at distance two is bounded by adding the missing intermediate vertex, which adds its nonnegative $p_i$ and no penalty.
* For $F=\{0,1,2\}$ the value is $p_0+p_1+p_2-\delta_3\le L$ by the last inequality of (2).
* For $F=\{0,2,4\}$ the value is $p_0+p_2+p_4-\delta_3-\delta_0\le p_0+p_4\le L$.
* For $F=\{0,1,2,4\}$ the extra cost over $\{0,1,2\}$ is $p_4-\delta_0-\delta_2\le0$.
* Full support gives $\sum p_i-S\le L$.

Thus the minimum is at most $L$. Interpolate between a minimizer and $\delta$ to get sum $L$. Write
$$
e_i=\alpha_i-a_i\ge0,\qquad y_i=\beta_i-B_i=\delta_i-v_i\ge0.
$$
Since $\beta_i\le\alpha_i+\alpha_{i+1}$, we have $y_i\le e_i+e_{i+1}$.

## Exact quadrature and positive weights

Place five planar lines at successive angles $\theta_i$ starting at zero, with successive gaps $a_i$ modulo $\pi$. Define $w_i$ as the mean over $[0,\pi]$ of
$$
P_i(\theta)=\prod_{j\ne i}\frac{\sin(\theta-\theta_j)}{\sin(\theta_i-\theta_j)}.
$$
These functions lie in the five-dimensional span of $1,\cos2\theta,\sin2\theta,\cos4\theta,\sin4\theta$. Since their values at the five nodes form the identity matrix they are a basis. The weights therefore integrate that span exactly and sum to one.

For consecutive gaps $a,b,c,d,e$ in cyclic order, let $B=a+b=L+x$. Consider the weight $w_1$ at the node between $a$ and $b$, with indices rotated as needed. By expanding the product of four sines,
$$
8w_1\sin a\sin b\sin(b+c)\sin(a+e)
=\cos(c-e)-2\cos d\cos B.
$$
For example the numerator before simplification is $2\cos c\cos e+\cos(c+2d+e)$, since $c+d+e=\pi-B$. We have $c,e\le2L-B=L-x$ by $c+d,d+e\ge L$. As $c+e=2L-x-d$, this gives $|c-e|\le d-x$. The right side is at least
$$
\cos(d-x)-2\cos d\cos(L+x)=2\sin x\cos(d-\pi/6)\ge\sqrt3\sin x.
$$
When $x=0$ it is strictly positive because $c,e<L$ gives $|c-e|<d$. Thus every weight is positive. Define
$$
C=\frac{1-\cos B}{2\sin a\sin b}\ge1,\qquad
W(B)=\frac{\sqrt3\sin(B-L)}{4(1-\cos B)}.
$$
We have $w_1\ge C W(B)$, using $\sin(b+c),\sin(a+e)\le1$. Also $w_i\le1/3$ by integrating $(1+2\cos(2\theta-2\theta_i))^2$, which has mean three and value nine at $\theta_i$.

Finally $H(\theta)=(2+3\cos2\theta+\cos4\theta)/8$. The weighted double sum on the planar lines therefore equals $1/4$. It remains to compare each of the actual ten terms with this planar sum.

## Scalar estimates

For $t\in[L-A,A]$, put $D(t)=-H'(t)=2\sqrt{u(1-u)}(2u-1/4)$, $u=\cos^2 t$. This expression is log-concave in $u$ for $1/4<u<1$. Since $\sin(L-A)=(\sqrt{.96}-\sqrt{.68})/2>.075$, we have $.32\le u<.995$. At both endpoints $.32,.995$ the expression exceeds $.24$, hence $D(t)>.24$ throughout. For $u\le.988$ both endpoint values on $[.32,.988]$ exceed $.3635$ by squaring. Consequently with $a,b,C$ as above
$$
C D(t)>.3635\qquad(\min(a,b)\le t\le A). \tag{3}
$$
Indeed in the remaining case $u>.988$ we have $\sin t<.11$ and $\sin a\sin b<.11$, so $C>.5/.22$. For any chord angle in $[L,2L]$, we also have $|H'|\le\sqrt3/8$ from $0\le u\le1/4$.

The main estimate for an increasing chord angle is
$$
H(B+y)-H(B)\le .545\, W(B)y
\qquad(L\le B\le B+y\le2A). \tag{4}
$$
It is immediate when $y=0$ or $B=L$ since $H\le0$ on this interval. For $B\ge\pi/2$ a positive derivative is at most $2(.36)(2(.36)^2-1/4)<.007$ since $|\cos t|\le.36$ there. Meanwhile $W(B)\ge\sqrt3/(8\cdot1.36)$. For $B<\pi/2$ we can shorten any crossing interval to end at $\pi/2$, since $H(\pi/2)=0$ is largest.

It remains to take $L<B<B+y\le\pi/2$. Write $p=\pi/2-B$, $q=p-y$, $s=\sin p$, $t=\sin q$, so $0\le t<s<1/2$. Put $U=1/4-s^2=\sin(B-L)\sin(\pi/6+p)$. If the difference is positive then
$$
\frac{H(B+y)-H(B)}{y W(B)}
=\frac{4(1-s)\sin(\pi/6+p)}{\sqrt3}
\frac{s-t}{y}(s+t)(1-t^2/U)
\le (1-s)(1.155+2s)(s+t)(1-t^2/U).
$$
Here $(s-t)/y\le1$, $2/\sqrt3<1.155$, and $\cos p\le1$.

For $s\le.27$ bound $(1-s)(1.155+2s)\le1.245$ by completing the square. Also
$$
(s+t)(1-t^2/U)\le s+\frac2{\sqrt{27}}\sqrt U
\le s+.385(.5-s^2).
$$
The first step maximizes $t-t^3/U$, the second uses $\sqrt U\le.5-s^2$. The last expression increases up to $.27$, where multiplication by $1.245$ gives $.5408697075<.545$.

For $.27\le s\le.5$, completing a square gives $(s+t)(1-t^2/U)\le s+U/(4s)=.75s+1/(16s)$ when $s<.5$. The polynomial
$$
16s(.545)-(1-s)(1.155+2s)(12s^2+1)
$$
is positive on the closed interval. To verify it exactly, substitute $s=.27+.23z$ and expand in the basis $\binom4j z^j(1-z)^{4-j}$, $j=0,\ldots,4$. Its coefficients in that order are
$$
.03461622,\quad .100312845,\quad 489497/6000000,\quad .026425,\quad .05 .
$$
This proves (4).

## Energy comparison

When $S\ge L$, put $D_i=H(a_i)-H(\alpha_i)$. For the consecutive gaps $a=a_0$, $b=a_1$, and $B=B_0$, (3) gives $CD_j\ge.3635 e_j$ for $j=0,1$, strictly if $e_j>0$. By (4), $y_0\le e_0+e_1$ and $w_i\le1/3$,
$$
\begin{aligned}
2w_0 w_2(H(\beta_0)-H(B))
&\le 2(.545)W(B)w_0w_2(e_0+e_1)\\
&\le \tfrac{2(.545)}3 W(B)(w_0e_0+w_2e_1)\\
&\le w_1(w_0D_0+w_2D_1).
\end{aligned}
$$
The last step uses $w_1\ge CW(B)$ and $2(.545)/3<.3635$. It is strict if either $e_j>0$, including when $W(B)=0$ by positivity of $w_1$. Sum cyclically. Every edge pays twice, so the total weighted energy cannot increase from the planar value. Equality requires all $e_i=0$.

When $S<L$, the edge savings exceed $2z(.24)\sum w_iw_{i+1}$, and the chord cost is at most $z(\sqrt3/8)\sum w_iw_{i+2}$. For completeness, put $r_i=1-3w_i\ge0$, so $\sum r_i=2$. The chord graph is triangle free, hence $\sum r_i r_{i+2}\le1$: successively move all mass of two nonadjacent positive vertices to the one with larger neighbor mass until the support is a clique, then apply the product bound. Expanding gives $\sum w_iw_{i+2}\le2/9$. From $\sum w_i^2\le1/3$ it follows that $\sum w_iw_{i+1}\ge1/9$. Thus the savings strictly exceed the cost.

This proves (1), with equality only when $\sum\alpha_i=\pi$. The alternating lift in (2) is then a shortest path to the antipode, hence lies on a great circle. Explicitly, every intermediate point after the first and before the last lies on the unique shorter arc from $-x_1$ to $-x_0$, because the first step has positive length and equality leaves exactly their angular distance. All gaps are positive, so the five projective lines are distinct. The initial rank contradiction completes the argument.
