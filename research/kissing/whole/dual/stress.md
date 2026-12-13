# A seven-point example inside the open interval

The 383 projection matrices used to prove [the upper bound of .12](../ring/README.md) do not suffice to exclude every smaller value. Here is a specific set of seven rational unit vectors in five dimensions that passes all 383 projection tests, even before the use of tangent and secant upper bounds. It also passes the other families of tests in that calculation, apart from the assumption that the first Fourier energy is at least .12. A stronger projection test excludes this example and a neighborhood around it. The example consists of just the seven directions. It gives no construction of 41 points.

Run the following from this directory to reproduce [the recorded checks](stress.log).

~~~sh
python3 -B stress.py
~~~

## The example

For each integer four-tuple $z$ in [the data](survivor.json) put $d=10000$ and form the unit vector
$$
 x=\frac{(2dz,\ d^2-\|z\|^2)}{d^2+\|z\|^2}.
$$
Write $G$ for the resulting Gram matrix and $H_{ij}=h(G_{ij})$ where $h(x)=x^4-x^2/4$. [The verifier](stress.py) checks that five vectors are linearly independent, each consecutive inner product lies between $-.857$ and $-.828$, and every other off-diagonal entry lies strictly between $-.5$ and $.5$. A rational bracket on the first cosine coefficient of width $10^{-14}$ gives errors below $6\cdot10^{-14}$ on the other coefficients, as in the upper-bound proof. The first Fourier energy lies strictly between $.005$ and $.00501$.

* P and K hold since these are actual vectors in five dimensions. O is arranged by cyclic shift and reversal.
* $H-(3.196/16)\mathbf{1}\mathbf{1}^T$ is positive definite by rational elimination. Thus $R=t^THt-3>.196$ for every real $t$ of sum four. This covers W and R. It covers the unrestricted Q test since the distance to $(5/24)\mathbb Z$ is at most $5/48$ and $2(3/23)\cdot4\cdot(5/48)<.196$. The verifier also checks each four-element subset used in E.
* For I and M take $p=4$ in each of the [edge bonuses](envelope.md) and omit the nonpositive terms involving the total edge mass. Even twice the resulting bound is below $.196$ on every edge for all the parameters used. The sum of edge masses is at most two.
* For every projection input, take $t,B$ as stored and $T=\operatorname{diag}(t)$. The exact margin
$$
 F(G)=R-2.1\operatorname{tr}(BG)+.5\operatorname{tr}(BGTG)+.15\operatorname{tr}(BGBG)
$$
  exceeds $.18$ for each of the seven rotations and their reversals. Thus every B inequality used in that upper-bound tree holds here. The orderings include any one needed by O.

## A new projection inequality

[This certificate](wide.json) contains new weights and a new matrix, followed by a tree for each nonzero ternary sign pattern up to overall sign. In particular these coefficients are allowed outside the earlier restricted range. The [checker](wide.py) verifies $B\prec .12T$ and $3u^2+2u\ge-B_{ii}/t_i$ at $u=.74$. By the [one-coordinate maximum test](../chord/README.md#matrix-bounds-and-the-cube-test) for
$$
 f(q)=q^TBq+\sum_i t_i(q_i^4-q_i^2)
$$
on the unit cube, all interior coordinates of a maximizer have magnitude at most $u$. If they are all interior, then $f(q)\le(.12+u^2-1)q^TTq\le0$.

In each remaining sign class the boundary coordinates are fixed and the free coordinates start in $[-u,u]$. Integers specify bisections of one interval, lower child first. A terminal record gives a reference point $z$ in the box. Let $q=z+e$ be any point in that box. As $e^TBe\le.12e^TTe$, direct expansion yields
$$
 f(q)\le f(z)+\sum_i(2p_i e_i+k_i e_i^2),
$$
where $p_i=(Bz)_i+t_i(2z_i^3-z_i)$ and $k_i$ is $t_i$ times the maximum of $s^2+2sz_i+3z_i^2-1+.12$ at the two endpoints for coordinate $i$. Convexity in $s$ suffices for this replacement. The checker maximizes each quadratic at the endpoints and also at its vertex if concave and the vertex is inside. It rounds upward in integer units. All 3,241 boxes give an upper bound of at most zero. Consequently $f\le0$ and the [ordinary projection inequality](../../frontier/sdp/projection.md) requires $F\ge0$ at the Gram matrix of any possible seven residual vectors.

For these new coefficients, $F(G)<-.014$. A whole neighborhood is also excluded. If $G+E$ is another Gram matrix with unit diagonal and $|E_{ij}|\le\delta$, the absolute linear contribution is at most $L\delta$ with
$$
 L=\sum_{i\ne j}\left|
 t_it_j h'(G_{ij})-2.1B_{ij}
 +.5(TGB+BGT)_{ij}+.3(BGB)_{ij}
 \right|.
$$
The quadratic and higher contributions are at most
$$
 \left(6.06\cdot16+.15\left(\sum_{ij}|B_{ij}|\right)^2\right)\delta^2.
$$
Indeed $h''\le12$ on $[-1,1]$, $\operatorname{tr}(BETE)\le.12\operatorname{tr}(TETE)$, and each product in the last trace has two entries of $E$. The rational upper bound on $F(G+E)$ remains negative for $\delta=29/100000$. This calculation uses all 17 base directions through the projection inequality. It does not cover the whole interval of first Fourier energies.
