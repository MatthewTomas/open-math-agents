# A quantitative gap for the five-cycle

**Claim.** Let $b_1,\ldots,b_{18}$ and $x_0,\ldots,x_4$ be unit vectors in $\mathbb R^5$. Assume, with indices on $x$ taken modulo five,
$$
x_i\cdot x_{i+1}\le-\sqrt{2/5},\qquad |x_i\cdot x_{i+2}|\le1/2.
$$
Then some squared inner product between distinct base indices, or between a base and a residual vector, must exceed $1/4+10^{-6}$.

This is an explicit version of the [five-point obstruction](planar.md). It uses its planar comparison to choose the weights, but requires no equality case or near-planarity theorem for the actual vectors. The reduction of near-opposite pairs to the hypotheses is a separate step.

## Uniform lower bounds for the weights

Use the angle notation and the compression in [the five-point proof](planar.md), taking $A=\arccos\sqrt{2/5}$ and $\eta=L-A$. Both actual and comparison edge angles belong to $[\eta,A]$. Here $0<\eta<\pi/6$ and $\sin\eta=(\sqrt{1.2}-\sqrt{.6})/2>.16$.

We show that the quadrature weights satisfy
$$
1/80\le w_i\le1/3. \tag{1}
$$
For the weight $w_1$ with cyclic gaps $a,b,c,d,e$ and $B=a+b=L+x$, the numerator in that proof satisfies
$$
N=\cos(c-e)-2\cos d\cos B\ge\sqrt3\sin x.
$$
When $0\le x\le\eta$, the bounds $c,e\le L-\eta$ and $c+e=2L-x-d$ give $|c-e|\le d+x-2\eta$. This improves the earlier bound $d-x$ and gives
$$
\begin{aligned}
N&\ge\sqrt3\sin x+\cos(d+x-2\eta)-\cos(d-x)\\
&=\sqrt3\sin x+2\sin(d-\eta)\sin(\eta-x)\\
&\ge\sqrt3\sin x+2\sin^2(\eta-x)\ge2\sin^2\eta .
\end{aligned}
$$
Here $d\ge2\eta-x$, $d\le A<\pi/2$, and $\sin^2\eta-\sin^2(\eta-x)=\sin(2\eta-x)\sin x\le(\sqrt3/2)\sin x$. For $x\ge\eta$ the original bound gives $N\ge\sqrt3\sin\eta>2\sin^2\eta$, since $x\le2A-L<L$. The denominator of $w_1$ is at most $8\sin a\sin b\le4(1-\cos B)$. If $B\le\pi/2$ this is at most four, so $w_1\ge2(.16)^2/4>1/80$. Otherwise $x>\pi/6$, so $N\ge\sqrt3/2$ and the denominator is at most eight. This proves the lower bound. The upper bound is the original quadrature square test.

## A strict energy comparison

Put $h(t)=t^4-t^2/4$, $H(t)=h(\cos t)$, and
$$
E=\sum_{i,j}w_iw_j h(x_i\cdot x_j),\qquad
T=\sum_i w_iw_{i+1}(\alpha_i-a_i),\qquad
U=\sum_i w_iw_{i+2}|\beta_i-B_i|.
$$
On $[\eta,A]$ the loss rate $-H'$ exceeds $.45$. Indeed $u=\cos^2 t\in[.4,.98]$ and $2\sqrt{u(1-u)}(2u-1/4)>.45$ at both endpoints, which suffices by log-concavity.

If $S\ge L$, set $e_i=\alpha_i-a_i$ and $y_i=\beta_i-B_i\le e_i+e_{i+1}$ as before. The scalar inequality (4) of [the five-point proof](planar.md) and $W(B_i)\le w_{i+1}$ give
$$
 w_iw_{i+2}\left(H(\beta_i)-H(B_i)\right)
 \le \frac{.545}{3}\left(w_iw_{i+1}e_i+w_{i+1}w_{i+2}e_{i+1}\right).
$$
The total unordered chord gain is at most $2(.545)T/3$. Collect the two contributions to each $e_i$ and apply (1) to obtain
$$
U\le \sum_i (w_iw_{i+2}+w_{i-1}w_{i+1})e_i\le(160/3)T.
$$

If $S<L$, each $e_i\ge2z$, $B_i-\beta_i=z$, and $\sum w_iw_{i+1}\ge1/9$, $\sum w_iw_{i+2}\le1/3$ as in the five-point proof. Hence $T\ge2z/9$, $U\le z/3\le3T/2$. The unordered chord gain is at most $(\sqrt3/8)U\le(3\sqrt3/16)T$.

The comparison energy equals $1/4$, and actual edge losses are at least $.45 T$. Accounting for both orders of each pair now gives in either case
$$
1/4-E\ge .17 T,\qquad U\le(160/3)T. \tag{2}
$$

The same quadrature integrates $\cos^2$ exactly. For each residual vertex the weighted sum of its squared planar inner products is $1/2$. Since the derivative of $\cos^2$ has absolute value at most one, the actual sums $P_i=\sum_j w_j(x_i\cdot x_j)^2$ satisfy
$$
\sum_i w_i |P_i-1/2|\le2(T+U)\le(326/3)T. \tag{3}
$$

## Rounding the base contribution

Suppose all the stated squared inner products involving the base are at most $1/4+\epsilon$, where $\epsilon=10^{-6}$. Use weight one on each base vector and $3w_i$ on each residual vector, for total weight 21. Write
$$
Z=\sum_j b_j b_j^T+3\sum_i w_i x_i x_i^T-(21/5)I.
$$
By the explicit [positive kernels](strong-bound.md), the total ordered weighted $h$ sum is at least $21^2/28+(5/12)\|Z\|_F^2$. A base off-diagonal or cross entry has positive part at most $.251\epsilon$. Their total ordered weight is $18\cdot17+2\cdot18\cdot3=414$. For $y_{ij}=(x_i\cdot b_j)^2$ let $Q_i=\sum_j(y_{ij}(1/4-y_{ij}))_+$. Retaining the negative cross terms and using $18(3/4)+9/4=21^2/28$ gives
$$
(5/12)\|Z\|_F^2+9(1/4-E)+6\sum_i w_i Q_i\le104\epsilon. \tag{4}
$$
In particular $T\le104\epsilon/(9\cdot.17)$ by (2).

Write $A_i=\sum_j y_{ij}$. By tracelessness of $Z$,
$$
|A_i+3P_i-21/5|=|\langle Z,x_ix_i^T-I/5\rangle|\le\sqrt{4/5}\,\|Z\|_F .
$$
Averaging and using (3) and (4) gives
$$
\sum_i w_i |A_i-2.7|\le\sqrt{(4/5)(12/5)104\epsilon}
 +326\frac{104\epsilon}{9\cdot.17}<.037. \tag{5}
$$
For $0\le y\le1/4$, its distance to the nearer of $0,1/4$ is at most $8y(1/4-y)$. For $1/4<y\le1/4+\epsilon$ its distance to $1/4$ is at most $\epsilon$. Rounding the 18 summands individually therefore shows
$$
\sum_i w_i\operatorname{dist}(A_i,\tfrac14\mathbb Z)
 \le 8\sum_i w_i Q_i+18\epsilon
 \le (8\cdot104/6+18)\epsilon<.001.
$$
But $2.7$ has distance $.05$ from the nearest multiple of $1/4$. The triangle inequality and (5) would give $.05<.037+.001$, impossible.
