# A circulant nine-point remainder is impossible

Suppose a 41-point kissing configuration of unit vectors in five dimensions contains 16 antipodal pairs. The other nine points cannot have a circulant Gram matrix in any ordering. This is a statement about all inner products. A nine-cycle as the incompatibility graph alone does not imply that symmetry.

Take one vector $g$ from each of the 16 pairs. These base directions have absolute inner products at most $1/2$ with each other and with all nine remaining points $x_i$. Let $X$ have rows $x_i^T$, $G=XX^T$ and $h(t)=t^4-t^2/4$. Assume $G$ circulant. Edges where $G_{ij}<-1/2$ cannot form triangles by the norm of a triple sum. There is at least one edge by the [21-vector bound](../../obstructions/strong-bound.md). Step 3 gives a triangle. Of the steps $1,2,4$ modulo nine no two can occur, since doubling one gives the other up to sign. Reindex so the edges have step one and put $G_{01}=-a$.

## Energy and frequency support

Give all base directions weight one and all other points weight $t=5/9$. Put
$$
 D=\sum_g gg^T+t X^TX-(21/5)I,\quad
 R=t^2\sum_{i,j} h(G_{ij})-15/4 .
$$
The [positive kernels](../../obstructions/strong-bound.md) with total weight 21, dropping nonpositive off-diagonal contributions between base directions, give
$$
 9t^2(3/4+2h(a))-15/4\ \ge\ R\ \ge \tfrac5{12}\|D\|_F^2+\tfrac t8\sum_g\sum_i z_{gi}^2(1-z_{gi}^2),
 \qquad z_g=2Xg. \tag{1}
$$
Indeed the base diagonal contributes $16(3/4)$, and the cross terms have both orders. In particular $h(a)\ge.30$, so $a>.82$.

Write $G_{0j}=\sum_{k=0}^4 p_k\cos(2\pi kj/9)$. The coefficients are nonnegative and sum to one, since $G$ is positive semidefinite with unit diagonal. Each $p_k>0$ at nonzero frequency uses two dimensions, with eigenvalues $9p_k/2$. At most two such frequencies occur by rank. Frequency 4 is necessary since all other first-step cosines are at least $-1/2$. Frequency 3 is also necessary. Otherwise the other first-step cosines are at least $.173$, and $a>.82$ forces $p_4>.89$ using $\cos(20^\circ)<.94$. This gives $G_{02}>.766(.89)-.94(.11)>.5$, impossible.

Consequently the range of $G$ and hence that of $X$ lies in the span of the constants and frequencies 3 and 4. With $p=p_4$,
$$
 .82<a\le.5+.44p,\qquad .5\ge G_{02}\ge-.5+1.266p .
$$
Thus $.72<p<.79$, $a<.848$ and (1) gives $R<.208$.

## A cube estimate from three triples

Let $P$ be orthogonal projection onto the real frequency-4 space. For $z\in[-1,1]^9$ supported on frequencies $0,3,4$ as above,
$$
 \sum_i f(z_i)\ge.06\|Pz\|^2,\qquad f(y)=y^2(1-y^2). \tag{2}
$$
Write $z_i=u_{i\bmod3}+r\cos(8\pi i/9+\theta)$ with $r\ge0$. Each of the three residue classes has three cosine terms spaced $120^\circ$ apart. Their sum is zero and their squares sum to $3/2$. Thus $\|Pz\|^2=9r^2/2$, giving $r\le\sqrt2$. In fact $r\le4/3$ since a triple in the cube has squared norm after centering at most $8/3$, by maximizing the convex squared norm at the eight sign vertices.

If $r\le1/2$, round each triple to its nearest ternary vector (entries $-1,0,1$). For a nonconstant result its centered norm is at least $\sqrt{2/3}$, at least $4/3$ of the original centered norm. For a constant result its centered norm is zero. Either way the rounding distance is at least a third of the original centered norm. Since $f(y)\ge(3/4)\operatorname{dist}(y,\{-1,0,1\})^2$ on the cube, (2) follows.

For $r\ge1/2$ fix $r,\theta$ and minimize separately over the feasible interval for each $u_j$. An interior minimum requires the second derivative $6-36u_j^2-18r^2$ to be nonnegative, so $r\le1/\sqrt3$ and $|u_j|\le1/\sqrt{24}$. In that triple all entries have magnitude below $.783$. Its contribution alone is at least $(1-.783^2)3r^2/2>.06(9r^2/2)$. It remains to check the endpoints of all three intervals.

Cyclic shifts, global negation and reversal allow $0\le\theta\le10^\circ$. Indeed the first two operations generate shifts by multiples of $20^\circ$. Set $A=r\cos\theta$, $b=\tan\theta$, so $.49\le A\le1.34$ and $0\le b\le.18$. Write $v_i=\cos(8\pi i/9)-b\sin(8\pi i/9)$. For each triple and either sign $s$, the endpoint entries up to overall sign are
$$
 1-A\big(\max_{j\text{ in triple}} sv_j-sv_i\big).
$$

The [integer check](nine.py) covers this rectangle by closed boxes of width $.004$ in each variable. The final box can extend beyond the stated upper endpoint. Cosines at $20,40,80$ degrees are bracketed using the triple-angle cubic and monotonicity on the relevant side of $1/2$. Positive sines are bracketed by squaring. For each box it bounds the three gaps in parentheses by interval arithmetic. A gap with lower bound times the lower endpoint for $A$ greater than two makes the entire box infeasible. Otherwise the minimum of $f$ on each entry interval intersected with the cube is bounded using the endpoints and zero when present, since $f$ is concave in $y^2$. Sum these lower bounds, choosing the smaller sign total for each triple, and divide by the upper bound on $9A^2(1+b^2)/2$. Of 9,585 boxes, 2,075 are infeasible and the smallest remaining lower ratio exceeds $.06546$. This proves (2).

## The contradiction

Let $Y=X^TPX$, $v=.06t/2$ and $\lambda=9p/2$. The two nonzero eigenvalues of $Y$ are $\lambda$, and $\operatorname{tr}(Y X^TX)=2\lambda^2$. Apply (2) to $z_g$ in (1) to get
$$
 R\ge\tfrac5{12}\|D\|_F^2+v\operatorname{tr}(Y\sum_g gg^T)
 \ge 2v\lambda(4.2-t\lambda)-\frac{2v^2\lambda^2}{4(5/12)}.
$$
The second inequality completes the square in $D$. With $3.24<\lambda<3.555$ this gives $R>.236$, contradicting $R<.208$. Run `python3 nine.py` to repeat the [finite checks](nine.log).
