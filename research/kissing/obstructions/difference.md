# Pairs within one part in 20,000 of opposite

**Claim.** In the unit-vector normalization, call two distinct points $x,y$ close to opposite if
$$
 \|x+y\|\le\delta=1/20000.
$$
A five-dimensional kissing configuration of 41 points contains at most 17 such pairs. A configuration of 42 points contains at most 16. This strengthens the [exact-pair conclusion](pairs.md). The small tolerance describes a neighborhood of the excluded cases. Configurations without these pairs remain possible under this test.

This argument uses the [quantitative five-cycle comparison](c5-robust.md) and the [refined row test and shared error estimate](../moment-audit/audit-near.md). We give the changes in constants and all error terms here. Terminating decimals are rational numbers. See the [exact checks](verify_difference.py).

## Choose directions for the pairs

No two selected pairs can share a point, since then two different points would be within $2\delta<1$ of one another. Select 18 pairs in the first case or 17 pairs in the second. Replace each pair $x,y$ by one **base direction**
$$
 b=\frac{x-y}{\|x-y\|}.
$$
Only use this change for the proof. The remaining five or eight original points are the residual points, and their original one-sided inequalities are unchanged.

Write $\epsilon=22\cdot10^{-6}$, $\epsilon_0=10^{-8}$. Two estimates give different error budgets.

* For a residual point $z$, it suffices to consider $|b\cdot z|\ge1/2$. Since $x+y$ is orthogonal to $b$, we have $|(x+y)\cdot z|\le\delta\sqrt{1-(b\cdot z)^2}\le\delta\sqrt3/2$. Expressing $x-y$ as $2x-(x+y)$ and using the reverse expression for $y-x$ gives
  $$
  (b\cdot z)^2\le\frac{(1+\delta\sqrt3/2)^2}{4-\delta^2}<1/4+\epsilon.
  $$
* For two different pairs,
  $$
  (x-y)\cdot(u-v)=2(x\cdot u+y\cdot v)-(x+y)\cdot(u+v)\le2+\delta^2.
  $$
  Swapping $u,v$ bounds the negative. Hence two base directions have squared inner product at most $((2+\delta^2)/(4-\delta^2))^2<1/4+\epsilon_0$.

## The residual graphs

Use the original graph on residuals with edges at inner product below $-1/2$. The [deficit-dependent calculation](../moment-audit/audit-near.md) for 19 good rows only needs the looser $\epsilon$ for all such rows. Its rounding error is still below $11\epsilon$ since $20(.25+20\epsilon+.251)<11$. With $R$ twice the quartic entry of the sole exceptional pair and $h(t)=t^4-t^2/4$ it gives
$$
 R>.14802-330\epsilon>2h(.646).
$$
This excludes 21 mutually compatible directions even at the relaxed squared threshold. The [same graph argument](near-pairs.md) forces a five-cycle for 18 base directions. With 17 base directions either a vertex of degree at most two can be moved into the base, leaving five of its nonneighbors, or the graph is the eight-vertex Wagner graph. The moved vertex is one of the original residual points, so only the looser bound applies to its products with the original base. Every cyclic edge used in either proof has magnitude greater than $.646$, by adjoining the appropriate nonneighbors as before.

## An error budget for both graphs

In the ordered energy use base weights one. Give residuals total weight three for five points, or four for eight points. A term involving the base with squared inner product at most $1/4+\eta$ has positive part at most $.251\eta$, for $\eta\le\epsilon$. In the 18-pair case there are $18\cdot17=306$ ordered base terms and cross weight $2\cdot18\cdot3=108$. In the 17-pair case the original base terms number $17\cdot16=272$, and the cross weight is $2\cdot17\cdot4=136$. After moving one residual into the base the looser allowance applies to $2\cdot17=34$ ordered terms involving the new base vector and the original base, and to $2\cdot17\cdot3=102$ cross weight from the original base. The new base vector has nonpositive quartic against all retained residuals. The total weight requiring the looser allowance is $34+102=136$. In particular the total positive error in every case is bounded by
$$
 M=.000753 > .251(306\epsilon_0+136\epsilon).
$$
For the Wagner graph the [original corners](wagner.md) therefore suffice, since $M<2(.75-.749388)$.

## Sharper five-cycle comparison

Use $L=\pi/3$, $A=\arccos(.646)$ and $\eta=L-A$ in [the comparison](c5-robust.md). We have $\sin\eta=(\sqrt3(.646)-\sqrt{1-.646^2})/2>.177$. The same numerator estimates give $w_i\ge1/36$ for all five weights. In detail, for $B=L+x$ the numerator is at least both $2\sin^2\eta$ and $\sqrt3\sin x$.

* If $\sin x\le.05$, then $\cos B>.455$. The denominator is below $2.18$, and $2(.177)^2/2.18>1/36$.
* If $\sin x>.05$ and $x\le\eta$, then $\cos B\ge\cos(2L-A)=(\sqrt{3(1-.646^2)}-.646)/2>.32$. The denominator is below $2.72$, and $\sqrt3(.05)/2.72>1/36$.
* If $x\ge\eta$, use $\sqrt3(.177)/8>1/36$.

The derivative and chord estimates of [the shared budget proof](../moment-audit/audit-near.md) still apply, since the edge interval shrank. With its notation, $1/4-E\ge T/3$, $U\le24T$, and $\sum w_i|P_i-1/2|\le50T$. In particular, with $A_0=(5/12)\|Z\|_F^2$,
$$
 A_0+3T+6\sum_i w_iQ_i\le M.
$$
The weighted mean error of the row sums $A_i$ from $2.7$ is at most
$$
 \sqrt{1.92A_0}+150T\le50M+1.92/(4\cdot50),
$$
by completing a square. The mean distance of those sums from multiples of $1/4$ is at most $8M/6+18\epsilon$ by rounding. The two upper bounds sum to less than $.05$, the distance from $2.7$ to the nearest such multiple. This contradicts the triangle inequality and finishes both cases.
