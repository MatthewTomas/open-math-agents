# An edge-sum fourth-moment inequality

This inequality uses all 17 base directions at once, including when the residual edge magnitudes are below $7/8$. There is no circulant assumption. Use the [weighted moment notation](../../frontier/sdp/rounding.md) for $G,H,R=t^THt-3,t$ with seven residual directions and nonnegative weights of sum four. The [exact scalar checks](mixed.py) have a [short log](mixed.log).

For an edge $e=ij$, write $v_e=x_i+x_j$, $a_e=-G_{ij}$ and $r_e=\|v_e\|^2=2-2a_e$. Choose edge weights $u_e\ge0$ with
$$
 \sum_{e\ni i}u_e\le t_i\quad\text{for every vertex }i.
$$
The edges need not be disjoint. For instance one can take $u_{ij}=\min(t_i,t_j)/2$ on all edges of a cycle or $u_{ij}=\min(t_i,t_j)$ on a matching.

| Residual weights | $B$ | $c$ | $\theta$ | $\eta$ | Range of $r_e$ when $u_e>0$ |
|---|---:|---:|---:|---:|---|
| Arbitrary | 0 | $3/16$ | 1 | 0 | $[0,1]$ |
| Multiples of $1/2$ in $[0,1]$ | .05844 | $1/6$ | $.75$ | $1/96$ | $[.045,.49]$ |
| Multiples of $1/3$ in $[0,1]$ | .02597 | $1/6$ | $.75$ | $-1/144$ | $[.045,.49]$ |

Set $m(r)=0$ in the first case and $m(r)=cr/5-19r^2/105$ in the other two. Then
$$
 R\ge B+\sum_e u_e\Phi(r_e,t_i+t_j),\qquad
 \Phi(r,p)=\theta\left[\begin{aligned}
 &4.2cr-1.8r^2-c^2+p(r^2/4-c/2)^2-28\eta m(r)\\
 &\quad-\theta\Big(.96r^2(c-2r/3)^2+\tfrac4{21}r^4+14m(r)^2\Big)
 \end{aligned}\right]. \tag{1}
$$
The nonnegative endpoint term with coefficient $p$ can be discarded for a weaker estimate. In the unrestricted case the resulting edge coefficients at $a=.82,.89,.96$ exceed $.0115,.0504,.0162$ respectively.

## Two-coordinate inequality

For $f(s)=s^2(1-s^2)$ and $z,y\in[-1,1]$ write $d=|z+y|$. We claim
$$
 f(z)+f(y)\ge\tfrac12 d^2(3/4-d^2). \tag{2}
$$
Only $d\le1$ needs attention. At fixed $d$ the left side is a concave quadratic in $((z-y)/2)^2$ on $[0,(1-d/2)^2]$. The value at the first endpoint is $d^2(1/2-d^2/8)$, which suffices. At the second endpoint it equals $d(1-d)^2(2-d)$. The required comparison after dividing by $d>0$ reduces to
$$
 P(d)=2-(43/8)d+4d^2-d^3/2\ge0.
$$
Here $P''\ge5$ on $[0,1]$, $P(.8)=.004$ and $P'(.8)=.065$, so $P\ge.004-.065^2/10>0$.

In particular, for each base direction $g$ put $s=g\cdot v_e$. Applying (2) to $2g\cdot x_i,2g\cdot x_j$ and dividing by 16 gives
$$
 q_{gi}+q_{gj}\ge\tfrac12\big((3/16)s^2-s^4\big),\qquad
 q_{gi}=(g\cdot x_i)^2(1/4-(g\cdot x_i)^2). \tag{3}
$$

## The available energy

Write $Z(y)=yy^T-I/5$ on unit vectors and let $F(y)$ denote the harmonic fourth tensor from the weighted moment argument. Let $D,F$ be the corresponding sums over all 21 units of mass. In the unrestricted case take $w_g=0$ and $b=0$. In the other cases take $n=2,3$ respectively, $d=1/(8n)$, $b=25/(54n)$, and
$$
 w_g=\tfrac{10}{9}\left(\sum_p b_p(g\cdot y_p)^2-17/4+d\right)
 \quad\text{clipped to }[-10d/9,10d/9],
$$
where $b_p$ is the individual weight, one on each base vector and $t_i$ on each residual vector. Put
$$
 D'=D-\sum_g w_g Z(g),\quad F'=F+\sum_g w_g F(g),\quad S=\sum_g w_g .
$$
By [weighted rounding](../../frontier/sdp/rounding.md), keeping the constant coordinate and the entire base-to-residual coefficient,
$$
 R\ge B+\tfrac5{12}\|D'\|_F^2+\|F'\|^2+(28\eta-S)^2/28
 +2\sum_{g,i}t_i(1+w_g-b)q_{gi}. \tag{4}
$$
The same rounding proof works with three copies per unit of mass, as in [the high-edge argument](shortpair.md). For arbitrary weights (4) follows directly by discarding only the off-diagonal base-to-base losses.

For both grid cases $|w_g|\le5/72$. On the stated range of $r$,
$$
 1+w_g-b\ge\theta(1+w_g),\qquad
 c+w_g(4r/3-c)\le(3/16)(1+w_g).
$$
Both follow by checking corners. For the unrestricted case these are equalities. Since $q_{gi}\ge0$, the last sum in (4) therefore pays at least
$$
 \theta\sum_e u_e\sum_g
 \big[(c+w_g(4r_e/3-c))(g\cdot v_e)^2-(1+w_g)(g\cdot v_e)^4\big]. \tag{5}
$$
Here the coefficient of $q_{gi}$ used to pay each edge is nonnegative, and the incidence condition prevents double counting.

## Expansion and two squares

Fix $e$ and abbreviate $v=v_e$, $r=r_e$. Put $Z_v=vv^T-rI/5$ and let $F_v$ be the projection of $v^{\otimes4}$ onto traceless symmetric fourth tensors. For a unit vector $y$, put $s=y\cdot v$. Then
$$
 \langle Z(y),Z_v\rangle=s^2-r/5,\qquad
 \langle F(y),F_v\rangle=s^4-(2r/3)s^2+r^2/21.
$$
Consequently the summand of (5) at $g$ is
$$
 (c-2r/3)(1-w_g)\langle Z(g),Z_v\rangle
 -(1+w_g)\langle F(g),F_v\rangle
 +cr/5-3r^2/35-w_gm(r).
$$
For each residual direction the corresponding expression with zero $w$ is just $cs^2-s^4=c^2/4-(s^2-c/2)^2$. For either endpoint its scalar $s$ is $r/2$. Summing over the base by subtracting the residual contribution from the full sum, we obtain the lower bound
$$
 4.2cr-1.8r^2-c^2+(t_i+t_j)(r^2/4-c/2)^2
 +(c-2r/3)\langle D',Z_v\rangle-\langle F',F_v\rangle-S m(r).
$$

Complete squares in $D',F',28\eta-S$ in (4). For any collection of test vectors $A_e$,
$\|\sum_e u_e A_e\|^2\le2\sum_e u_e\|A_e\|^2$
by $\sum u_e\le2$ and Cauchy. The squared norms of $Z_v,F_v$ are $4r^2/5$ and $8r^4/21$. Thus the losses from the first two squares are bounded above by $\theta^2\sum u_e[.96r_e^2(c-2r_e/3)^2+(4/21)r_e^4]$. The constant coordinate contributes at least $-\sum u_e[28\eta\theta m(r_e)+14\theta^2 m(r_e)^2]$. This proves (1).

## Affine use

For fixed $p\in[0,4]$, $\Phi(r,p)$ is concave on $[0,1]$. To check this, the second derivative of $r^2(c-2r/3)^2$ is bounded below by $-c^2$, and that of $(r^2/4-c/2)^2$ is at most $3/4$. Moreover $m\le3/80$ and $m''$ is zero or $-38/105$. Thus the second derivative after dividing by $\theta$ is at most
$$
 -3.6+.96(3/16)^2+4(3/4)+(28/96)(38/105)+28(38/105)(3/80)<0.
$$
A secant on any box for $r$ therefore gives an affine lower bound. Apply the range restriction to the entire box when a grid case is used on an edge.
