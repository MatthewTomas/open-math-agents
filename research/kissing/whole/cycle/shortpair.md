# A lower bound contributed by nearly opposite residual directions

This gives the additional **Y** inequalities used by the earlier cycle calculation. The calculation works for any graph with residual edges of magnitude at most $.9775$ and no positive inner product above $1/2$. All distinct pairs touching the base are compatible in absolute value.

Use the 17 base directions $g$ and seven residual directions $x_i$ in five dimensions. Let $G_{ij}=x_i\cdot x_j$, $h(s)=s^4-s^2/4$, $H_{ij}=h(G_{ij})$, and take nonnegative weights $t_i$ of sum four. Write $R=t^THt-3$ as before. Set
$$
 f(a)=
 \begin{cases}
 0 & a\le 7/8,\\
 \min\big((a-1/2)(1-a),\ 2(a-7/8)^2\big)&7/8<a\le .9775.
 \end{cases}
$$
Then, summing over unordered residual edges,
$$
 R\ge B+\gamma\sum_{ij}\min(t_i,t_j) f(-G_{ij}), \tag{1}
$$
with the following choices.

| Allowed $t_i$ | $B$ | $\gamma$ |
|---|---:|---:|
| Arbitrary | 0 | 1.24 |
| Multiples of $1/3$ in $[0,1]$ | .02597 | .85 |
| Multiples of $1/2$ in $[0,1]$ | .05844 | .85 |
| Zero or one | .13431 | .61 |

## A base frame and a two-coordinate bound

Let $M=\sum_g gg^T$. Applying the [positive kernel decomposition](../../obstructions/strong-bound.md) just to these 17 vectors gives
$$
 \tfrac5{12}\|M-3.4I\|_F^2\le17(3/4)-17^2/28.
$$
For any unit vector $v$, test the traceless difference against $vv^T-I/5$ of squared norm $4/5$. Cauchy–Schwarz gives $v^TMv>1.24$.

Consider an edge with magnitude $a=-x_i\cdot x_j>7/8$. For each $g$ put $u=2g\cdot x_i$ and $v=-2g\cdot x_j$. Then $|u|,|v|\le1$ and $d=|u-v|\le L=\sqrt{8(1-a)}<1$. For fixed $d$,
$$
 u^2(1-u^2)+v^2(1-v^2)
 \ge d^2\min\left(\tfrac12-\tfrac18 L^2,\frac{(1-L)^2(2-L)}L\right).
$$
Indeed the left side is a concave quadratic in $((u+v)/2)^2$. At zero it equals $d^2(1/2-d^2/8)$. At the other endpoint $(1-d/2)^2$ it equals $(1-d)^2d(2-d)$. Both ratios to $d^2$ decrease with $d$ when $0<d<1$, and $d=0$ is immediate.

Write $q_{gi}=(g\cdot x_i)^2(1/4-(g\cdot x_i)^2)$. Divide the last display by 16 and sum over $g$, using $\sum_g d^2=4(x_i+x_j)^TM(x_i+x_j)\ge 8(1.24)(1-a)$. We obtain
$$
 2\sum_g(q_{gi}+q_{gj})\ge1.24 f(a).
$$
For the second branch of the minimum this uses
$$
 (1-a)\frac{(1-L)^2(2-L)}L
 =8(a-7/8)^2\frac{L(2-L)}{(1+L)^2}\ge2(a-7/8)^2,
$$
since $.4<L<1$ and $4L(2-L)-(1+L)^2=(5L-1)(1-L)\ge0$.

No two edges of magnitude above $7/8$ share a vertex. If they did, their other endpoints would have inner product above $2(7/8)^2-1>1/2$. Thus
$$
 2\sum_{g,i}t_iq_{gi}\ge1.24\sum_{ij}\min(t_i,t_j)f(-G_{ij}). \tag{2}
$$

## Combining the estimate with row rounding

For arbitrary weights use $R\ge2\sum_{g,i}t_iq_{gi}$ from the ordinary weighted energy identity. For weights zero or one, the [optimized 17-row argument](../../frontier/optimized.md) with zero test coefficients on all four residual rows retains the additional amount $(71/72)\sum_{g,i}t_iq_{gi}$ on top of $.13431$. Indeed the pair allocation $A(w_g)+A(0)$ pays $A(0)=71/72$ on each base-to-residual pair after paying the good row. Apply (2).

For multiples of $1/n$ with $n=2,3$ use [the weighted rounding identity](../../frontier/sdp/rounding.md). Its proof by $nt_i$ copies also works for $n=3$. Let $d=1/(8n)$ and $\eta=(5/6)(d-1/20)$. Clip the base test weights to $\pm 10d/9$ as there. Multiplying the row rounding inequality by $25/27$ leaves a charge of $25/(27n)$ times the total base-row deficit. The ordered base-pair coefficient is at least $(1-10d/9)^2-25/(27n)>0$. Retaining the cross contribution gives
$$
 R\ge17(25/27)d^2-28\eta^2
 +2(1-10d/9-25/(54n))\sum_{g,i}t_i q_{gi}.
$$
Combining with (2) gives the two remaining rows of the table.

## Affine lower bounds

If an edge variable $a$ has upper endpoint $u\le7/8$, use zero. Otherwise for every $m\ge0$ the following affine lower bound is valid on $a\le u\le.9775$,
$$
 f(a)\ge ma+\min\left(-7m/8-m^2/8,\ (u-1/2)(1-u)-mu\right).
$$
Below $7/8$ the right side is nonpositive. Above $7/8$ the first line is tangent to the quadratic $2(a-7/8)^2$, and the second line is bounded by the decreasing function $(a-1/2)(1-a)$ at and to the left of $u$. This is the rule used in [shortpair.py](shortpair.py), with slopes stored in hundredths.
