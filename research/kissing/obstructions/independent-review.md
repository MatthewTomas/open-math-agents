# Independent audit of the 18-pair obstruction

*This review was performed by a separate AI agent.*

I found no invalid step in [the good-row bound](strong-bound.md), [the five-cycle argument](planar.md), or the bridge below. This is a mathematical review, with exact rational arithmetic checks for the numerical constants. It is separate from Lean verification and does not settle whether a general 41-point code exists.

## Bridge

If there are at least 18 antipodal pairs, select 18 and leave five points unused. Each representative from those pairs is absolutely compatible with all other representatives and the five remaining points, since its negative is also in the code. Join two remaining points when their dot product is strictly below $-1/2$.

* A triangle would have a vector sum of negative squared norm. An independent triple, together with the representatives, would have 21 good rows. This is impossible since the strong bound gives $R\ge252/1535>0$ while $X$ is empty.
* Each vertex has at most two neighbors since its neighbors are independent. It also has at most two nonneighbors among the other four, since three such vertices would have to form a triangle. The graph is therefore a five-cycle.
* For edge $i,i+1$, choose $i+3$ as the isolated third point. Now there are 19 good rows. The single exceptional squared product $y$ satisfies $2(y^2-y/4)\ge429/3070$. In particular $y>2/5$, since $y\ge1/4$ and $2((2/5)^2-(2/5)/4)=3/25<429/3070$. All nonedges satisfy the absolute bound. This supplies the hypotheses of the planar argument, including the stronger threshold used below.

Thus any 41-point code would have at most 17 antipodal pairs. This includes the possibility that another opposite pair was left among the five.

## Checks on the drafts

* The rank-four traceless projection has the correct six and three multiplicities. Its constant contribution combines with the degree-two and scalar terms to cancel exactly. The reflected vector has norm squared $R-L+7/64$. With the clipped coefficients, each edge touching a good row contributes $2q_{ij}(1+w_i)(1+w_j)$, including edges across the partition. The rounding argument uses twelve full off-diagonal entries and one possible remainder in $[4,17/4]$. I recomputed the $m=18,19,21$ bounds as $783/6140,429/3070,252/1535$ on $R$.
* The three-step and two-chord distance inequalities have the stated orientations. In the compression linear program the penalty for index $j$ is attached to $z_{j-1}+z_{j-3}$. Fractional vertices need a cycle of tight fractional edges, forcing the whole odd cycle at half. The listed binary cases cover every rotation class except the trivial empty support. Increasing the minimizing weights toward the feasible upper vector preserves the inequalities.
* The sine-product average and denominator both acquire a minus sign in the displayed order of the five nodes. Their quotient gives the stated positive weight. The degree-four quadrature gives the mean $1/4$ for the double sum, and its nonnegative square test gives $w_i\le1/3$. The chord comparison has the correct factor of two, since every edge appears twice after the cyclic sum. Equality puts the lifted path on a single semicircle. All gaps are positive, so five distinct lines force zero projection of every base vector. Rank at most three contradicts the trace bound.
* For the original weaker threshold $8/25$, squaring the derivative comparisons gives positive margins at $.32,.988,.995$. The small-$s$ estimate is $.5408697075$. I recomputed the five Bernstein coefficients exactly as $1730811/50000000$, $20062569/200000000$, $489497/6000000$, $1057/40000$ and $1/20$. The last comparison has margin $.3635-2(.545)/3=1/6000$.

## Shorter estimates for the 18-pair application

The bridge allows $A=\arccos\sqrt{2/5}$ in place of $\arccos\sqrt{8/25}$. The following simplifications use that change, so the weaker standalone claim should keep the original proof if retained.

1. Since $\sin(L-A)=(\sqrt{6/5}-\sqrt{3/5})/2>3/20$, one has $2/5\le u<49/50$ on edge angles. By log-concavity the endpoint tests give $D>9/20$. It suffices to use $w_1\ge W(B)$ throughout.
2. On $[\pi/2,2A]$, $0\le\cos^2 t\le1/25$ increases, so $H$ cannot increase. For $L<B<\pi/2$ shorten a crossing interval to end at $\pi/2$. When the difference is positive, retain the draft's factorization of the ratio. Its first factor, including the sine difference quotient, is at most $(1-s)(2/\sqrt3+2s)\le2/3+1/\sqrt3<5/4$. For $s\le1/4$, $(s+t)(1-t^2/U)\le s+t\le1/2$. For $1/4\le s<1/2$, dropping $-t^3/U$ and completing a square bounds this by $3s/4+1/(16s)\le1/2$ since $(6s-1)(2s-1)\le0$. The ratio is at most $5/8$. Thus $2(5/8)/3=5/12<9/20$, with the same strictness argument for edges.
3. For $S<L$, put $r_i=1-3w_i$. Then $\sum w_iw_{i+1}=(1+\sum r_i r_{i+1})/9\ge1/9$, while $\sum w_iw_{i+2}\le1/3$. Since $|H'|\le1/4$ on $[L,2L]$, savings exceed $z/10$ and cost is at most $z/12$.
