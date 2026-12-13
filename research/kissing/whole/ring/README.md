# A seven-cycle with seventeen antipodal pairs has first Fourier energy below 0.12

Suppose a 41-point kissing configuration in five dimensions contains 17 antipodal pairs. Suppose the seven remaining directions $x_0,\ldots,x_6$ have incompatibility graph the cycle $0,1,\ldots,6,0$. An incompatibility means inner product below $-1/2$. Put $G_{ij}=x_i\cdot x_j$ and let $\zeta=\exp(2\pi\mathrm i/7)$. Then
$$
 \lambda_1=\frac17\left\|\sum_{j=0}^6\zeta^j x_j\right\|^2 < \frac3{25}.
$$
No rotational or reflection symmetry of the Gram matrix is assumed. The bound leaves smaller first Fourier energies open.

## Replay

The [certificate](generalized12.gz) covers the whole region $\lambda_1\ge3/25$. The exact Python verifier checked **22,268 leaves, 192,359 inequalities and 383 distinct projection matrices** with maximum depth 68. Its [log](replay12.log) gives the count of each kind of row. This is a written proof with a finite computation. There is no Lean verification of the tree.

Use Python 3.9 or later with assertions enabled from this directory. The replay requires only the standard library and the files listed in [SHA256SUMS](SHA256SUMS).

~~~sh
python3 verify.py generalized12.gz
shasum -a 256 -c SHA256SUMS
~~~

## Initial intervals

All indexing of the seven directions is modulo seven. Write $a_j=-G_{j,j+1}$. The [19-row bound](../../frontier/optimized.md) applies to every edge by adjoining $x_{j+3}$ and $x_{j+5}$ to the 17 base directions. Every four consecutive points also satisfy the hypotheses of the [four-point argument](../../frontier/edge.md), since for each outside edge the opposite endpoint is one of these two good directions. Thus each $a_j$ lies in $[.66173,.9775]$ by the refined estimate. Each nonedge inner product lies in $[-.5,.5]$. By cyclic relabeling and possible reversal assume $a_0\ge a_j$ for all $j$, and $a_1\ge a_6$. These operations preserve $\lambda_1$.

At every node [geometry.py](geometry.py) tightens the intervals twice by propagating the ordering and [the two-edge triangle bounds](../chord/README.md#initial-intervals-and-propagation). Empty intervals certify immediate contradictions. The variables remain real throughout, including on shared endpoints of closed intervals.

## The inequalities

Use the [graph 3 proof](../chord/README.md) for the tree format, weighted energy and the precise quartic upper bounds. Write $h(s)=s^4-s^2/4$, $H_{ij}=h(G_{ij})$, and $R=t^THt-3$ for nonnegative weights of sum four.

* **P, O, W and R** use Gram positivity, the orders above, $R\ge0$ and the [rounding bounds](../../frontier/sdp/rounding.md). The integral threshold $.13431$ follows from the 17-row specialization of [the optimized test](../../frontier/optimized.md) as in [graph 3](../chord/README.md#necessary-inequalities). The half-unit threshold is $.05844$.
* **L** imposes $\lambda_1\ge3/25$. In $7\lambda_1=7+\sum_{i<j}2\cos(2\pi(i-j)/7)G_{ij}$ the three cosine coefficients are approximated by $1.246979604,-.445041868,-1.801937736$. Each approximation has error below $10^{-9}$. Indeed $z=2\cos(2\pi/7)$ is the unique root in $(1,2)$ of $z^3+z^2-2z-1=0$ by the seventh-root sum and monotonicity. The other two coefficients are $z^2-2$ and $1-z-z^2$. [verify.py](verify.py) brackets this root rationally and credits $21\cdot10^{-9}$ for the combined error.
* **E** selects four residual vertices including one or two isolates in their induced graph. Adjoin those isolates to the 17 good directions. For $m=18,19$ respectively, the [optimized row test](../../frontier/optimized.md) with auxiliary weights zero on all exceptional directions gives $2\sum h\ge B_m+(71/72)\sum(-h)$, where the left sum is over unordered pairs of exceptional vertices. The right sum uses only the pairs between exceptional vertices and the chosen isolates. Other nonnegative losses can be dropped. The [checker](edgeproof.py) uses $B_{18}=.14828$ and $B_{19}=.16224$. It does not use the larger thresholds on the sum over all four vertices.
* **I** uses [the unrestricted edge-mass bound](../cycle/mixed.md) including the endpoint contribution. The quantities $t_i,u_e$ in [incident.py](incident.py) have denominator 1,000. The checker compares the incident sum with the mass of each vertex. For $r=2+2G_{ij}$, the numerator of $\Phi(r,0)$ after multiplication by $44,800$ is $-1575+35280r-82152r^2+10752r^3-27648r^4$. The coefficient of $t_i+t_j$ after multiplication by $179,200$ is $175(8r^2-3)^2$. The lower bound uses secants of these combined concave polynomials.
* **M** uses the [parameterized version](../dual/envelope.md#the-m-rows). The coefficient checks, interpolation and secant adjustment appear in [envelope.py](envelope.py) and [parameter.py](parameter.py).
* **Q** is the unrestricted version of [simultaneous residual rounding](../cycle/simultaneous.md). The [row checker](simultaneous.py) uses a fixed reference for each Gram entry and the absolute-value error bound there. In the variable $s^2$ it rounds the secant slope up while keeping the left endpoint fixed, so the affine upper bound can only increase.
* **K** is the [rank-five inequality after diagonal rescaling](../dual/envelope.md#the-k-rows), implemented in [weighted.py](weighted.py).
* **B** uses the [ordinary projection inequality](../../frontier/sdp/projection.md), with the cube test and constants below.

The tree header is the lower cutoff for $\lambda_1$ in units of $10^{-9}$. Every leaf uses a positive integer combination of scaled necessary inequalities. The normalizations in [verify.py](verify.py) are positive integers and do not rely on any numerical optimizer. Each resulting affine expression has a strictly negative maximum over the leaf box. The verifier requires both children at every split, rejects extra nodes and checks exhaustion of all pending boxes.

## Projection and interior cube tests

The matrix inputs used here have one of two labels, full92 and quartic. In both cases $T=\operatorname{diag}(t)$, $t_i>0$, $\sum_i t_i=4$. The [matrix checker](proof.py) imposes $B\prec .045T$. It also requires $B\succ-3T$ in the first case and $B\succ-3.3T$ in the second case. In the [projection upper bound](../../frontier/sdp/projection.md) replace $.016$ by $.024$ throughout. This remains valid because $.25(\alpha+\beta)+.15\alpha\beta-.024<0$ at all corners of $[-3.3,.045]^2$. Accordingly the transferred quartic is $s^4-.226s^2$ and the gradient term uses $-.048TG_0T$.

Define
$$
 f(z)=z^TBz-\sum_i t_i z_i^2(1-z_i^2).
$$
We need $f\le0$ on the seven-cube $[-1,1]^7$. At a maximizer any interior coordinate $u=z_i$ satisfies $3u^2+2|u|\le-B_{ii}/t_i$, by [the endpoint comparison](../chord/README.md#matrix-bounds-and-the-cube-test). In the full92 case $B_{ii}\ge-.8t_i$, so [support.py](support.py) applies the same $.92T$ elimination as for graph 3.

For quartic inputs $B_{ii}\ge-1.23t_i$. Thus all interior coordinates have absolute value at most $.39$. Record the boundary signs and interior positions as a ternary vector, one per sign-reversal class. When all coordinates are interior, $f(z)\le(.045-1+.39^2)z^TTz\le0$. Otherwise the certificate supplies a reference $z$ matching the fixed boundary signs and with the other coordinates in $[-.39,.39]$. For any candidate $y$ in that cell, set $e=y-z$. Expand the quartics exactly, use $e^TBe\le.045e^TTe$, and bound $y_i^2+2y_i z_i+3z_i^2\le.39^2+.78|z_i|+3z_i^2$ on interior coordinates. This gives
$$
 f(y)\le f(z)+\sum_{i\ \mathrm{interior}}(2d_i e_i-k_i e_i^2),
$$
where
$$
 d_i=(Bz)_i+t_i z_i(2z_i^2-1),\qquad
 k_i=t_i(.955-.39^2-.78|z_i|-3z_i^2)>0.
$$
Each summand is at most $d_i^2/k_i$. It is at most zero if $|z_i|=.39$ and $z_i d_i\ge0$, since then $d_i e_i\le0$. [quartic.py](quartic.py) uses these upper bounds and rounds each quotient up after integer rescaling. It checks the resulting sum is nonpositive on all 1,093 nonzero sign-reversal classes. The centers are supplied as integers in units of $10^{-5}$.

## Search record

The final tree combines consecutive prefixes from four runs. The verifier needs only the combined file. A prefix, a numerical near-solution, or an unfinished run at a smaller cutoff gives no exclusion on its own.
