# The seven points left over in five dimensions

Imagine 41 equal balls touching a central one. Suppose 34 of them form 17 pairs directly across the center from each other. Look at the other seven. Connect two if they are more than 120 degrees apart as viewed from the center. The proposed result is that **the links must form a seven-point loop, with at most one extra link**. This describes which pairs are far apart. The points need not trace a flat ring.

The evidence consists of a written geometric argument with exact computer checks. It rules out four of the six graph types for this particular number of opposite pairs. It leaves two types to investigate and says nothing here about configurations with fewer than 17 pairs. Finding seven points that satisfy these tests would still require fitting all 17 opposite pairs around them.

## How six possibilities become two

Normalize to unit vectors. Distinct points have inner product at most $1/2$. An edge denotes an inner product below $-1/2$. The 17 representatives of opposite pairs have absolute inner products at most $1/2$ with one another and with all seven remaining points. Call them the base.

A triangle would give a negative squared norm for the sum of its three vectors. Four pairwise nonadjacent vertices together with the base would give 21 mutually compatible vectors, excluded by the [row theorem](../obstructions/strong-bound.md). Thus each neighborhood has size at most three. At a vertex with at most one neighbor, keep five nonneighbors and add the antipode of the vertex after discarding all its neighbors. This gives 18 pairs and five remaining points, contradicting [the five-point exclusion](../obstructions/pairs.md). So each degree is two or three.

The [enumeration](graphs.py) gives [six graphs up to relabeling](graphs.log). It adds vertices one by one, rejecting any triangle or independent four-set, and any degree that cannot reach the required minimum or already exceeds three. Sorting by degree and trying all permutations within equal degrees gives a complete canonical label.

| Graph | Outcome | Complete terminal boxes | Inequalities |
|---|---|---:|---:|
| [1](noncycle/README.md) | Excluded | 3,244 | 51,285 |
| [2](circulant/README.md) | Open for unequal spacing | — | — |
| [3](sdp/chord95/README.md) | Open for a restricted extra edge | — | — |
| [4](sdp/README.md) | Excluded | 14,908 | 183,576 |
| [5](noncycle/reduced/README.md) | Excluded | 27,821 | 327,706 |
| [6](noncycle/README.md) | Excluded | 2,114 | 27,545 |
| Four whole exclusions | | 48,087 | 590,112 |

For the four exclusions all 21 pairwise inner products range over real intervals. Each split covers its parent completely, including the shared endpoint. A positive combination of necessary inequalities has a strictly negative upper bound on every terminal box. This is impossible for a feasible configuration. The [base projection argument](sdp/projection.md) strengthens the usual energy comparisons. Separate programs checked the two largest certificates a second time.

## What remains

* **Graph 2** is the cycle $0,1,2,3,4,5,6,0$. Every edge has magnitude strictly between $.66173$ and $.9775$ by the [four-point argument](edge.md) and [sharper exceptional-row estimate](optimized.md). The [circulant proof](circulant/README.md) excludes all configurations in which a cyclic shift preserves every inner product. A [Fourier extension](circulant/harmonic.md) excludes additional nonsymmetric cases.
* **Graph 3** is the cycle $0,1,2,6,5,4,3,0$ plus edge $23$. The [extra edge must satisfy](sdp/chord95/README.md) $-.95<g_{23}<-1/2$. That restricted exclusion was checked in a separate 10,852 boxes with 134,603 inequalities. The [four-point argument](edge.md) and its [refinement](optimized.md) also give $-g_{45},-g_{56}<.9775$.
* **Open step.** A broad graph 3 search reached an inconclusive region. The plain cycle survived unrestricted tests too. The [combined rounding and projection bound](sdp/rounding.md) offers an additional test for future searches. A partial tree, a failed optimization or an approximate matrix gives no exclusion of a whole graph.

## Replay

Use Python 3.9 or newer with assertions enabled. Run the following from this directory.

~~~sh
bash verify.sh
~~~

The [runner](verify.sh) uses only the Python standard library. The [verification log](verification.log) records graph generation, all complete trees above, two independent replays, the refined edge bounds and the checks for the seven-cycle. It does not verify the written geometric derivations in Lean.

## A seven-point example showing the limit of the energy argument

Use the circulant $7\times7$ Gram matrix with first row
$$
 (1,-a,1/2,c,c,1/2,-a),\qquad
 a=21/25,\quad c=\frac{2at_1-1-t_2}{2t_3},\quad t_j=\cos(2\pi j/7).
$$
Here $-.14984<c<-.14982$. The eigenvalues are $1-2at_j+t_{2j}+2ct_{3j}$ for $0\le j<7$. Two vanish by construction, at $j=\pm1$. The eigenvalues at $0,\pm2,\pm3$ exceed $.02,.28,3.2$ respectively. The [rational checks](cycle.py) isolate $2t_1$ as the root above one of $r^3+r^2-2r-1=0$. Thus the matrix is realized by seven unit vectors in five dimensions. All their pairwise inner products are at most $1/2$, and the incompatibility graph is exactly the seven-cycle.

For any probability weights, the residual energy $E$ from [the first proof](../obstructions/pairs.md) is a convex quadratic, since its matrix is positive semidefinite. Averaging the seven cyclic shifts of a minimizer gives uniform weights without increasing the energy. Even the minimum is
$$
 E_{\min}=\frac{3/4+2h(a)+2h(c)}7\ \ge\
 \frac{3/4+2h(21/25)-2/64}{7}>3/16.
$$
That last strict inequality blocks the same residual-only comparison that closed the five- and eight-point cases. The seven vectors do **not** supply the other 34 points of a counterexample.

The [original mean-edge calculation](../moment-audit/seven.md) excludes the narrow range with mean edge magnitude at least $0.8460105$. Here the mean is $0.84$. The later [circulant argument](circulant/README.md) excludes this specific example by using its required compatibility with the base.
