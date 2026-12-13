# Independent audit of the opposite-pair bounds

I found no mathematical gap in the versions of [pairs](../obstructions/pairs.md), [Wagner](../obstructions/wagner.md), [near pairs](../obstructions/near-pairs.md) and [quantitative five-cycle](../obstructions/c5-robust.md) reviewed here. These are checks of the arguments and scalar inequalities. They do not verify the entire proof in a formal system.

* **Graph cases.** In a triangle-free graph with independence number at most two on five vertices, every vertex has degree two. In the eight-point case, the four nonneighbors of a vertex induce three edges. Excluding a triangle and a three-leaf star leaves the four-vertex path. Assigning the three outside neighbors to the three nonconsecutive pairs on that path gives the labels stated in the draft. In the tolerance argument it is valid to add the low-degree vertex to the base with no sign reversal, since all its retained residual nonneighbors satisfy the original absolute bound.
* **Wagner signs.** The factor $(-1)^i$ reverses sign on every cyclic edge. The cross entries enter $v_i\cdot v_{i+1}$ with a minus sign, giving the stated lower bound. The change $u_4=-u_0$ gives precisely the minus sign on the fourth block. Subtracting $\lambda C_i$ in each block is correct since $\sum C_i\le0$ and $\lambda>0$. The derivative in $z$ has the stated upper bound and the corner reduction is convex on the entire enlarged rectangle. Both sets of six rational corner checks passed.
* **Tolerance.** Signed deficits are handled correctly. In particular $L-Z$ consists of the 38 cross terms counted once, so its lower bound can even be improved to $-38(.251)\epsilon$. The original coefficient 101 is safe. The gap between $429/3070-350\epsilon$ and $2h(.6458)$ at $\epsilon=10^{-6}$ is about $0.00004408$. The corresponding upper edge cap is approximately $0.98411613$, below $0.98412$. Here the positive number being bounded is the magnitude $-x_i\cdot x_{i+1}$.
* **Five-cycle.** In the small-$x$ branch the sign of the cosine difference is positive. Its extra factor is $2\sin(d-\eta)\sin(\eta-x)$, with $d-\eta\ge\eta-x\ge0$. Every edge increment occurs twice in the chord sum. Ordered energy therefore loses at least $2(.45-2(.545)/3)T>.17T$ in the first branch. The second branch gives a larger constant. The total off-diagonal base weight is 414 and the ordered cross deficit is $6\sum w_iQ_i$. The two terms in the bound on $\sum w_i|A_i-2.7|$ total approximately $0.03629030$, below $0.037$. The rounding contribution is smaller than $0.001$.

## Optional larger tolerance

The following modification proves the same assertions with $\epsilon=6\cdot10^{-6}$ and an almost-opposite distance of $5.99\cdot10^{-6}$. The [exact scalar checks](check_near.py) use only fractions.

### Exceptional pair

Keep the notation of [the row test](../obstructions/strong-bound.md), and set $m=19$. Clipping squared inner products as in the tolerance proof gives $r_i^2+Q_i\ge1/64-11\epsilon$ at this new tolerance as well. Write $q_{ij}^+=\max(q_{ij},0)$ and $Q_i^+=\sum_{j\ne i}q_{ij}^+$ on good rows. Let $L^+$ be twice the unordered sum of $q_{ij}^+$ over pairs meeting a good row.

In the [deficit-dependent test](README.md) use $t_i=\min(Q_i^++11\epsilon,1/64)$ and $w_i=(10/9)\operatorname{sgn}(r_i)\sqrt{1/64-t_i}$ on good rows, zero on other rows. As before $|r_i|\ge\sqrt{1/64-t_i}$ and $a+b t_i\le1+w_i\le41/36$ with $a=367/432$, $b=20/3$. Set $T_0=\sum t_i$. By equation (4) of the row test,
$$
 R+7/64\ge25m/1728-(25/27)T_0+a^2 L^+
    +2ab\sum_i Q_i^+t_i-420(.251)(41/36)^2\epsilon.
$$
The last term pays for every signed negative entry, including both orders. Also
$$
 L^+\ge T_0-11m\epsilon,\qquad
 \sum_{i\in G}Q_i^+ t_i\ge T_0^2/m-11m\epsilon/64.
$$
The sum in the first display involving $Q_i^+$ ranges over good rows. Completing the same square as before gives
$$
 R\ge233582525741/1578032824320-
 [11ma^2+2ab(11m/64)+420(.251)(41/36)^2]\epsilon
 >.14802-330\epsilon>2h(.646).
$$
Consequently the original edge bounds $.646$ and $.9841$ suffice in the Wagner argument. The six block bounds remain at most $.749388$. The allowed ordered error $441(.251)\epsilon$ is smaller than the gap $2(.75-.749388)$. This excludes the eight-residual case once the five-residual case is established.

### Five-cycle weights and a shared budget

Use the notation of [the quantitative five-cycle comparison](../obstructions/c5-robust.md). Its lower weight bound can be sharpened to $1/42$.

* If $\sin x\le.04$ then $\cos B=\cos(L+x)>.464$ and the denominator is below $2.144$. The numerator is at least $2(.16)^2$, yielding the claim.
* If $\sin x>.04$ and $x\le\eta$ then the numerator exceeds $\sqrt3(.04)$ and the denominator is at most $4(1-\cos(2L-A))<2.6$. Here $\cos(2L-A)=(\sqrt{1.8}-\sqrt{.4})/2>.35$.
* If $x\ge\eta$, use numerator at least $\sqrt3(.16)$ and denominator at most eight.

On the edge interval $u=\cos^2 t$ lies in $[.4,.9744]$. The same log-concave derivative bound is above $.53$ at the endpoints. Therefore
$$
 1/4-E\ge2(.53-2(.545)/3)T=T/3,\quad
 U\le28T,\quad \sum_i w_i |P_i-1/2|\le58T.
$$
The $S<L$ branch gives stronger estimates since $3\sqrt3/16<2(.545)/3$. Put $A_0=(5/12)\|Z\|_F^2$. The original energy comparison now gives $A_0+3T+6\sum w_iQ_i\le104\epsilon$. Use the same budget for both contributions, then maximize a quadratic in $\sqrt{A_0}$. This yields
$$
 \sum_iw_i|A_i-2.7|\le\sqrt{1.92 A_0}+174T
 \le 58(104\epsilon)+1.92/(4\cdot58).
$$
Adding the rounding contribution $(8\cdot104/6+18)\epsilon$ still gives less than $.05$, a contradiction. Finally $(1/2+5.99\cdot10^{-6})^2<1/4+\epsilon$, proving the distance claim.
