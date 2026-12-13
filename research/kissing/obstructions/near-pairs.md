# How close to opposite can the pairs be?

This extension of [the two bounds](pairs.md) gives an explicit tolerance. Put $\epsilon=10^{-6}$. Say a pair is almost opposite when $\|x+y\|\le 9\cdot10^{-7}$ for its two unit vectors. A configuration of 41 points has at most 17 such pairs. A configuration of 42 points has at most 16. The tolerance is small. No claim of optimality is intended.

There is a stronger statement that uses no pairing. In **any** five-dimensional kissing configuration, form the graph in which an edge means
$$
 x\cdot y<-\sqrt{1/4+\epsilon}.
$$
Every independent set of 18 vertices leaves at most four other vertices with no neighbor in that set. Every independent set of 17 vertices leaves at most seven other vertices with no neighbor in that set. In particular, in a 41-point configuration every independent 18-set has at least 19 distinct neighbors outside it.

For the proof, take 18 or 17 unit vectors as a base. Require each base vector to have squared inner product at most $1/4+\epsilon$ with all other vectors in the argument. Require all distinct residual points to have ordinary inner products at most $1/2$. We prove that five residual points are impossible with 18 base vectors, and eight are impossible with 17. The independent-set statement follows directly. To deduce the pair bounds, select a representative $x$ of each almost opposite pair. For any point $z$ outside its pair,
$$
 -1/2-9\cdot10^{-7}\le -y\cdot z+(x+y)\cdot z=x\cdot z\le1/2.
$$
The squared bound follows by squaring. Pairs cannot overlap since two points within $9\cdot10^{-7}$ of $-x$ are less than one apart. The representatives form the base, and only the selected pairs are removed from the residual points.

## One exceptional pair with a tolerance

In the [21-vector estimate](strong-bound.md), take exactly 19 good rows and relax their squared bound to $1/4+\epsilon$. Use all the same algebraic definitions with the original entries. In particular $q=-h$ for pairs meeting the good rows can now be as small as $-.251\epsilon$.

For the rounding calculation only, clip any excess in a good row at $1/4$. Let $r',Q'$ denote the clipped values. Then $|r-r'|\le20\epsilon$ and $Q\ge Q'-20(.251)\epsilon$. For $|r|\le1/8$ the change in $r^2$ has magnitude at most $20\epsilon(1/4+20\epsilon)$. We obtain
$$
 r^2+Q\ge1/64-11\epsilon.
$$
The same inequality is immediate outside $[-1/8,1/8]$ since $Q'\ge0$. In equation (3) of that proof, replace $Q$ on the right by $Q+11\epsilon$. The estimate holds inside the clipping interval by the displayed inequality, and outside by $Q+11\epsilon\ge0$.

Equation (4) is unchanged. Its last term is at least
$$
 (31/36)^2 L-60\epsilon.
$$
Indeed all coefficients $(1+w_i)(1+w_j)$ lie between $(31/36)^2$ and $(41/36)^2$. The error for negative terms is bounded by $420(.251)\epsilon$ times the difference of those endpoints. Also $Z\le L+101\epsilon$, since each of the cross terms in $L-Z$ is at least $-.251\epsilon$ and there are only $19\cdot2$ of them. The looser constant 101 suffices. As before $L\le R$ by the total Gram identity. Collecting terms gives
$$
 R\ge429/3070-350\epsilon
 >2h(.6458).
$$
Here $(25/27)(19\cdot11+101)+60<350$ and $1296/1535<1$. Since $h$ is nonpositive on $[-1/2,1/2]$ and increases above $1/2$, the exceptional pair has absolute inner product greater than $.6458$. In particular 21 mutually compatible vectors are impossible even at this tolerance.

## The two residual graphs

On residual points only, use the **original** graph with threshold $-1/2$. This graph has no triangles. The 21-vector result excludes independent triples with 18 base points, and independent four-sets with 17.

With 18 base points the five residuals would again form a five-cycle. Each edge has squared inner product greater than $.6458^2>.4$, using the same isolated third vertex as in [section 2](pairs.md). The [quantitative five-cycle estimate](c5-robust.md) rules this out.

With 17 base points the eight residuals must have minimum degree at least three. Otherwise move a vertex with at most two neighbors into the base, retain five of its nonneighbors, and apply the previous paragraph. No sign reversal is needed. The [classification in section 3](pairs.md) now gives the Wagner graph. Use the same 19 good rows for each cyclic edge as before, with the relaxed bound. Thus the magnitude $-x_i\cdot x_{i+1}$ lies in $[.6458,.98412]$ by the same two-step angular inequality.

Repeat the [four-block inequality](wagner.md) with $g=.6458$, $k=.98412$ and $\lambda=1.5751$. The derivative bound remains strictly negative, and the six corner bounds are all below $.74974$. These are exact rational comparisons recorded in [the accompanying check](verify_near.py). Consequently the sum over the twelve edges is less than $4(.74974)$. Give each base vector weight one and each of the eight residual points weight $1/2$. The ordered energy is less than
$$
 17(3/4)+\tfrac14\big(8(3/4)+8(.74974)\big)+441(.251)\epsilon
 <21^2/28.
$$
The added term bounds every possible positive contribution off the diagonal involving a base vector, since the total weight is 21. This contradicts the unchanged positive kernel bound. Both assertions follow.
