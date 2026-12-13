# Sixteen opposite pairs and fewer in five dimensions

Take a set of unit vectors in $\mathbb R^5$ with distinct points having inner product at most $1/2$. Select $m$ opposite pairs and call the other points residuals. On the residuals join $x,y$ when $x\cdot y<-1/2$. The graph records which lines are incompatible in absolute value.

## Results for 41 and 42 points

The deductions below use the [18-pair bound](../../obstructions/pairs.md), the [seven-point reductions](../../frontier/README.md), and the [exclusion of graph 3](../chord/README.md). They **do not require closing the seven-cycle** left open in the 17-pair case. They are paper arguments with finite integer checks, without a Lean proof of the entire deduction.

* Among **41 points with 16 selected pairs**, there are 170 graph types on the nine residuals that prevent increasing the pair count while keeping 41 points on the original lines. Another five types reduce to the seven-cycle on 17 pairs. For every graph, a [circulant residual Gram matrix is impossible](nine.md). This rules out a symmetry assumption, not the entire nine-cycle graph.
* Among **42 points with 16 selected pairs**, at most 39 graph types on the ten residuals survive the tests here. Four of 43 types that passed the graph reduction failed [the additional energy test](#four-certificates-for-42-points). Each surviving graph has minimum degree at least three.
* Even with fewer than 16 pairs, a 41-point configuration cannot share [twelve paired lines or 31 individual roots](roots.md) with any single rotated copy of $D_5$. The remaining points need not be roots.

None of these claims bounds the unrestricted kissing number by 40. In particular the graph results do not guarantee that a configuration can be made more symmetric.

## An exact test for adjoining antipodes

Take an independent set $U$ of residual vertices. Its outside neighborhood $N(U)$ is the set of residual vertices adjacent to at least one member of $U$. Put $k=|U|$, $d=|N(U)|$. Delete the neighborhood and add the antipode of every member of $U$. This gives a configuration of
$$
 n+k-d\quad\text{points with at least}\quad m+k\quad\text{pairs}. \tag{1}
$$
If an antipode was already present, it was among the deleted neighbors. All retained points have absolute inner product at most $1/2$ with each new paired direction. The remaining graph is exactly the induced graph after deleting $U\cup N(U)$.

When all original pairs have been selected, this is optimal among operations confined to the original unoriented lines. A new paired line must be compatible with both signs of every retained line. The new paired lines therefore come from an independent set, and every line in its neighborhood has to go. Retaining the original pairs never hurts since they were already compatible with every line. In particular the pair count can increase at fixed size by line reuse if and only if some nonempty independent set has $d\le k$.

The condition $d\le k$ cannot follow merely from the previous elementary graph restrictions. An odd cycle of length $2s+1$ for $s\ge3$ has independence number $s$ and has $d\ge k+1$ for every nonempty independent set. Indeed its clockwise and counterclockwise neighbor sets have size $k$, and equality of these two sets would force invariance under rotation by two positions. This graph example makes no geometric existence claim.

### General consequences with fewer pairs

There are no triangles, since the sum of three pairwise adjacent unit vectors would have negative squared norm. Every independent set together with the $m$ base representatives gives mutually compatible directions, so $k\le20-m$ by [the row theorem](../../obstructions/strong-bound.md). A neighborhood is independent, giving the same upper bound on degrees. Applying (1) gives the following tests to every independent set, including when $m<16$.

| New pair count | Necessary lower bound on $d$ | Restriction at equality |
|---|---:|---|
| $m+k\ge18$ | $n+k-40$ | Result has 40 points |
| $m+k=17$ | $n+k-41$ | Seven residual vertices induce the seven-cycle |
| $m+k=16$ | $n+k-42$ | Ten residual vertices have one of the surviving graph types below |

The last row uses the separate 43-point argument below. For instance, with 15 pairs among 41 points, any independent pair with at most two neighbors in total must have exactly two and leave a seven-cycle. An independent triple needs at least four neighbors. For 42 points and 15 pairs these two requirements increase by one. **Conditionally**, if the 17-pair seven-cycle is excluded for 41 points, the $m+k=17$ lower bound increases by one, and the five nine-vertex graphs reducing to that cycle also disappear.

A strongest choice of pairs among all configurations on the original lines at fixed size has $d\ge k+1$ for every nonempty independent residual set. This gives further structure. No connected component is bipartite, since its larger part would violate that inequality. Moreover deleting any one vertex leaves a disjoint cover by edges and odd cycles. To prove this, in the remaining graph take any vertex set $S$ and let $U$ be the isolated vertices of its induced subgraph. Its open neighborhood contains $S\setminus U$ as well as the remaining neighbors of $U$, of which at least $|U|$ survive outside $S$. Thus Hall's condition holds between two copies of the vertices joined by the adjacency relation. A perfect matching gives a permutation consisting of cycles along graph edges. Split its even cycles into pairs. For nine residual vertices this actually gives a perfect matching after every single deletion, since two odd cycles would need at least ten vertices. The stronger line-reuse obstruction motivates tests moving the lines themselves, such as the [root argument](roots.md).

## Graph counts

The [enumerator](classify.py) creates graphs one vertex at a time, keeping one representative per isomorphism type. The initial restrictions are no triangle, independence number at most four, maximum degree four, and minimum degree at least $r-8$ on $r$ residuals. Indeed moving one vertex to the base via (1) cannot leave eight other residuals beside 17 pairs. During construction a vertex may still acquire at most one neighbor per vertex yet to be added.

The canonical labeling refines degree colors by neighbor color multisets. When a class has more than one vertex, it chooses an invariant class and tries distinguishing each of its members before refining again. The minimum complete adjacency word is invariant under relabeling and identical words give isomorphic graphs. Extension by every eligible neighborhood therefore loses no types.

First discard any graph admitting a two-vertex independent set whose promotion leaves five or more residuals. Next check every single promotion leaving seven vertices. Only [graph 2](../../frontier/README.md), the seven-cycle, remains open. The [counts](classify.log) record graph 3 separately so the dependence on its [new exclusion](../chord/README.md) can be checked.

| Residuals | Initial | Discarded via 18 pairs | Discarded via earlier 17-pair results | Discarded via graph 3 | Promotes to seven-cycle | No promotion tested succeeds |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 287 | 46 | 51 | 15 | 5 | 170 |
| 10 | 285 | 120 | 111 | 11 | 0 | 43 |
| 11 | 44 | 34 | 9 | 0 | 0 | 1 |

For nine vertices a promotion by three or more lines preserving 41 points would leave 19 or more pairs at that size, already impossible. With ten vertices a promotion to 17 pairs leaving just 41 points is already included. The connectivity conclusion applies only to the graphs labeled `core`. For nine vertices each such graph has strict neighborhood expansion as above, so every component needs an odd cycle of length at least five. For ten vertices the minimum degree three forces at least six vertices per component, since the two ends of any edge have disjoint neighborhoods. The enumerator also checks connectivity directly for both core lists. A graph promoting to a seven-cycle can be disconnected, as shown by a disjoint edge and seven-cycle.

## Four certificates for 42 points

The four graphs have zero-based indices 219, 280, 283 and 284 in [the ten-vertex list](order10.txt). In [cuts.py](cuts.py) the verifier reads the actual edges, recomputes the initial intervals and checks the canonical graph identity against a fresh enumeration. The [certificates](certs) range over real Gram entries, with no rationality assumption on the points.

Use the P, W and R inequalities of [the seven-vertex calculation](../../frontier/noncycle/README.md) with 16 base directions and ten residuals. Write $G$ for the residual Gram matrix, $H_{ij}=G_{ij}^4-G_{ij}^2/4$ and $t$ for nonnegative residual weights summing to five.

* P is $v^T Gv\ge0$ for arbitrary integer $v$. If an edge has three independent vertices outside both endpoint neighborhoods, the 16 base directions and those three provide 19 good rows. The [sharper exceptional-pair bound](../../frontier/optimized.md) then permits the upper endpoint $-.6617$ on this edge.
* W is $t^THt\ge15/4$ by applying the positive kernel with total weight 21. For $t=5v/\sum v$, the checker uses $20v^THv-3(\sum v)^2\ge0$.
* R uses $0\le t_i\le1$ in multiples of $1/p$, $p=1$ or $2$. Set $R=t^THt-15/4$, $d=1/(8p)$, $b=(5/6)(21/5-17/4+d)$. The same reflected tensor expansion gives
$$
 R\ge\frac{16(25/27)d^2-28b^2}
 {1+\max(0,25/(27p)-(1-10d/9)^2)}.
$$
  In the base row rounding step repeat each off-diagonal squared entry $p$ times its weight. Inside the central cell the sum, after the fixed diagonal is restored, is $p(17/4-d+r_i)$ for the deviation $r_i$ from the cell center. Concentrating at the endpoints leaves a remainder $p(d+r_i)$, so $pQ_i\ge p^2(d^2-r_i^2)$. Outside the cell the conclusion $r_i^2+Q_i/p\ge d^2$ is immediate. Thus the clipped row estimate costs $25Q_i/(27p)$ and the ordered pair terms repay at least $(1-10d/9)^2 L$, where $\sum Q_i\le L\le R$. This yields the displayed formula. The bounds are $633/6140>.10$ and $379/6912>.054$. The checker takes $t=v/2$, using the stronger bound when all entries of $v$ are even.

The same convex secant and concave quadratic tangent as in the seven-point proof give affine upper bounds on each interval. The checker directly evaluates each affine bound at both endpoints, adds the inequalities with positive multipliers and requires a strictly negative maximum. Three certificates need a single box and one uses two boxes sharing their split endpoint. [The replay](cuts.log) checks all five boxes.

## Alternative calculation at size 43

This is a weaker, separate argument for the 16-pair case. It is included for the graph reduction with fewer pairs. The single eleven-vertex graph has edges at steps $1,4$ modulo eleven after relabeling. Each step-one edge has three independent vertices outside both endpoint neighborhoods, so the [original row test](../../obstructions/strong-bound.md) permits its interval $[-1,-.646]$. A step-four entry lies in $[-1,-1/2]$.

Let $\mu_j$ be the mean of $G_{i,i+j}$ over $i$ and let $F$ be the mean of $h(G_{i,i+1})+h(G_{i,i+4})$, where $h(x)=x^4-x^2/4$. The uniform residual weight $5/11$ gives $(25/11)(3/4+2F)\ge15/4$, so $F\ge9/20$. The secants on the two edge intervals give an affine upper bound in $\mu_1,\mu_4$. The [exact check](eleven.py) adds four nonnegative quantities to this upper bound. For each integer vector $v$ they are positive multiples of
$$
 \sum_i v_i^2+2\sum_{j=1}^5\left(\sum_i v_i v_{i+j}\right)\mu_j,
$$
the average squared norm of a linear combination of the eleven vectors under cyclic shifts. The multipliers cancel all coefficients except a positive one at $\mu_3\le1/2$. The [resulting upper bound](eleven.log) is below $.44$, impossible. This argument uses no symmetry assumption on the Gram entries.

## Replay

Run `bash verify.sh` in this directory. It checks the saved order lists and logs without writing files. Python 3.9 or later with assertions enabled suffices for the checks, which do not need external packages. The earlier tensor, graph and pair results are inputs to this verification.
