# A quantitative obstruction using all 17 base directions

Use the graph 2 setting and notation in the [first Fourier argument](../../frontier/circulant/harmonic.md). For 41 points in five dimensions with 17 opposite pairs, the seven remaining unit vectors $x_0,\ldots,x_6$ have edges of inner product below $-1/2$ precisely between consecutive vertices mod seven. The present argument proves
$$
 \lambda_1=\tfrac17\left\|\sum_j e^{2\pi\mathrm i j/7}x_j\right\|^2>1/5000 .
$$
The proof uses all 17 base directions, one unit vector from each opposite pair. Run the following in this directory with Python 3.9 or newer.

~~~sh
python3 -B balanced.py
~~~

[The verifier](balanced.py) and [cube checker](checkcube.py) use exact rational arithmetic. [The log](balanced.log) records the outcome. This is a written proof with computer checks. It does not exclude every seven-cycle.

## A uniform cube estimate

For $z\in[-1,1]^7$, let $P_0,P_1$ be the orthogonal projections onto the constant and first sine/cosine modes respectively. For each listed triple $(r,B,C)$ we have
$$
 \sum_i(z_i^2-z_i^4)\ \ge\ r\|z\|^2-z^T H z,\qquad H=BP_0+CP_1. \tag{1}
$$

| Certificate | $r$ | $B$ | $C$ | Interior radius $u$ |
|---|---:|---:|---:|---:|
| [fixed](fixed.json) | .0467 | 1.65 | 10.05 | .74 |
| [small](small.json) | .0436 | .80 | 8.10 | .63 |
| [medium](medium.json) | .0376 | .60 | 6.10 | .52 |
| [weak](weak.json) | .0290 | .65 | 4.10 | .39 |

At a maximum of the right side minus the left side of (1), vary one interior coordinate from $y$ to $x$. The derivative vanishes at $y$, so the change factors as
$$
 (x-y)^2(x^2+2xy+3y^2+r-1-H_{ii}).
$$
Taking $x=\pm1$ of the sign of $y$ gives $3y^2+2|y|\le H_{ii}-r=(B+2C)/7-r$. Thus every interior coordinate has magnitude at most $u$. If all are interior, (1) follows from $1-u^2\ge r$ and $H\succeq0$.

For the remaining cases, record each boundary sign and mark every free coordinate with zero. Cyclic permutation, reversal and global negation preserve the inequality, giving 105 classes. Start each free coordinate in $[-u,u]$. An integer record bisects the indicated free interval, left half first. Each terminal record supplies a vector $t$ of integers divided by $10^8$. Since $H$ is positive semidefinite,
$$
 z^THz\ \ge\ 2(Ht)^Tz-t^THt .
$$
The checker minimizes the resulting separable lower bound one coordinate at a time. For $(1-r)x^2-x^4+2(Ht)_i x$ a minimum is at an interval endpoint or in the central convex region $|x|\le\sqrt{(1-r)/6}$. The checker brackets a central stationary point by bisection and uses a tangent lower bound. It rounds this region inward to a multiple of $10^{-17}$ and covers the two possible slivers by a derivative bound. Entries of $H$ are approximated with absolute error at most $C/10^{17}$ using the cubic for $2\cos(2\pi/7)$. The checker subtracts this error multiplied by $\|t\|_1(14+\|t\|_1)$ before requiring strict positivity. Every tree must be exhausted.

## Means and nonconstant terms

Write $a_i=-x_i\cdot x_{i+1}$, $b_i=x_i\cdot x_{i+2}$, $c_i=x_i\cdot x_{i+3}$, with means $a,b,c$, and put $d=1/2-b$. Set $X$ to have rows $x_i^T$, $G=XX^T$, $A=X^TX$, $h(s)=s^4-s^2/4$, and
$$
 R=\tfrac{16}7\left(3/4+2\operatorname{avg}_i(h(a_i)+h(b_i)+h(c_i))\right)-3.
$$
With $t_j=\cos(2\pi j/7)$ and $f_j$ the unit Fourier vectors, set $\lambda_j=f_j^*G f_j=1-2at_j+2bt_{2j}+2ct_{3j}$. Assume $\lambda_1\le\epsilon=1/5000$. The [refined adjacent-edge bounds](../../frontier/optimized.md) give $g=.66173\le a_i\le K=.9775$. The secant bound on $h(a_i)$ and $R\ge0$ give $a>.76$. The nonnegative terms in
$$
 \lambda_1-t_3\lambda_0+2(t_2-t_3)d=1+t_2-2t_3-2(t_1-t_3)a
$$
give $a<.846011$, $0\le d<.2$, $\lambda_0\le Z=3.39(.846011-a)-1.5d$. Substitution of $c=(\lambda_1-1+2t_1a-2t_2b)/(2t_3)$ gives $-.155<c<0$ and $\lambda_2\le Y=.65-.41a+2.12d$. Also $\lambda_3\le3.5$ by trace and conjugacy.

Use the centered coefficients $v[k]=\tfrac17\sum_i v_i e^{-2\pi\mathrm i k(i+m/2)/7}$ for steps $m=1,2,3$ of $a,b,c$ respectively. Put $C_j=\cos(\pi j/7)$. Summing the two orientations of each edge gives, for $p\ne q$,
$$
 f_p^*G f_q=2(-C_{p+q}a[p-q]+C_{2(p+q)}b[p-q]+C_{3(p+q)}c[p-q]).
$$
For $k=1,2,3$, use $p=k+q$ and $q=1,-1$. Solve these two linear equations for $a[k],c[k]$ in terms of $b[k]$ and the two left sides. The magnitude of $b[k]$ is at most $d$ since $1/2-b_i\ge0$. Cauchy bounds the other two inputs by $\sqrt{\epsilon\lambda_{k+1}}$ and $\sqrt{\epsilon\lambda_{k-1}}$. The checker verifies these upper bounds on the absolute coefficients of the three inputs in each row.

| $k$ | $a[k]$ | $c[k]$ |
|---|---|---|
| 1 | .308, .183, .511 | 1.555, .737, .183 |
| 2 | 1.802, .592, .369 | .802, .592, .132 |
| 3 | .644, .118, .474 | .199, .474, .328 |

Let $\alpha_j,\gamma_j$ be the resulting upper bounds on $|a[j]|,|c[j]|$. Put $w=2(\alpha_3+d+\gamma_3)$, bounding $|f_2^*Gf_{-2}|$ by the same identity and conjugacy. As in [the earlier proof](../../frontier/circulant/harmonic.md), $2|f_2^*Gf_0|^2\le Z(Y+w)$. Use $f_2^*Gf_0=2(-t_1a[2]+t_2b[2]+t_3c[2])$ to eliminate $b[2]$ in the formula for $a[2]$. Hence we can also bound $\alpha_2$ by
$$
 .436\sqrt{Z(Y+w)/2}+.2\sqrt{3.5\epsilon}+.467\epsilon .
$$
All coefficient enclosures use rational intervals. Parseval bounds the variances of $a_i,c_i$ by $V=2\sum\alpha_j^2,V_c=2\sum\gamma_j^2$. Reduce $V$ further using $(K-a)(a-g)$.

## Seven edges and their neighbors

By Cauchy, $a_i+a_{i+1}\le\|x_i+x_{i+2}\|\le\sqrt3\le S=1.732051$. Consider the polytope cut out by these adjacent sum bounds and $g\le a_i\le K$. At a vertex, every connected component of tight adjacent sums is pinned by a coordinate endpoint, or is the entire odd cycle. Indeed, on an unpinned path a small alternating perturbation in either direction preserves feasibility. The entire tight cycle gives the single constant $S/2$. Because $S>g+K$, an endpoint pinned at $g$ has no tight neighbors. The possible vertex coordinates in the other cases are therefore $g,K,S-K$. The checker examines a superset of the vertices with 1,137 candidates.

Both of the following functions are convex in the seven entries.
$$
 \operatorname{avg}a_i^2-2|a[3]|^2,\qquad
 \operatorname{avg}h(a_i)-4.75|a[3]|^2 .
$$
For the first, subtracting the two conjugate modes leaves a squared norm. For the second, $h''(x)\ge12g^2-1/2>4.75$, so the subtraction preserves convexity. For a list of rational slopes the checker subtracts a slope times $a$ and takes a rigorous upper bound on the maximum at these vertices. Restoring the linear term and the indicated multiples of $\alpha_3^2$ gives upper bounds on the two averages. The first tightens $V$ after subtracting $a^2$.

For the second average also use [the Taylor and weighted Cauchy bound](../../frontier/circulant/harmonic.md)
$$
 h(a)+(K^2+2Ka+3a^2-1/4)V-3V^2/(K-a).
$$
The checker verifies monotonicity on the variance range. For the other averages use $\operatorname{avg}h(c_i)\le\min(0,h(c)+V_c/4)$ by the quadratic remainder estimate there, and $\operatorname{avg}h(b_i)\le-dm^2(1/2+m)$ with $m=\max(0,1/2-7d)$. For the latter inequality either $m=0$ or every $b_i\ge m$. These estimates bound $R$ from above.

## Using the entire base

Let $D=\sum_j g_jg_j^T+(4/7)A-4.2I$ for the 17 base vectors $g_j$. Set $M=X^TP_0X$, $N=X^TP_1X$, $v=2r/7$, $w_0=2B/7$, $w_1=2C/7$. Apply (1) to $2Xg_j$ in [the weighted energy bound](../../frontier/circulant/README.md) to obtain
$$
 R\ge\tfrac5{12}\|D\|_F^2+
 \langle vA-w_0M-w_1N,4.2I-\tfrac47 A+D\rangle .
$$
Complete the square in $D$. All three matrices are positive semidefinite, $\operatorname{tr}M=\lambda_0$, $\operatorname{tr}N=2\lambda_1$, and $\langle M,A\rangle\ge\|M\|_F^2$. Since $(4/7)w_0\ge.6w_0^2$, the $M$ square can be dropped. The mixed inner product $\langle M,N\rangle$ is at most $2Z\epsilon$. Write $T=7+14(a^2+V+.275+V_c)\ge\operatorname{tr}(A^2)$. Thus
$$
 R\ge v(29.4-\tfrac47T)-4.2(w_0 Z+2w_1\epsilon)
  -.6(v^2T+4w_1^2\epsilon^2+4w_0w_1 Z\epsilon).
$$
Use the largest of these four bounds and zero.

The checker subdivides the whole $(a,d)$ rectangle. On each subrectangle use the lower endpoints to bound $Z$, the lower $a$ and upper $d$ for $Y$ and the upper bound on $c$, and the upper endpoints in the increasing positive terms. The smaller $d$ is used in the prefactor of the $b_i$ loss and the larger $d$ in $m$. The computation rejects 29 empty rectangles and proves a gap above $.00004$ on 4,094 more. No rectangles remain. This proves the stated result.
