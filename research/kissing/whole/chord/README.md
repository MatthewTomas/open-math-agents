# Excluding graph 3 with seventeen antipodal pairs

Suppose 41 distinct unit vectors in $\mathbb R^5$ have pairwise inner products at most $1/2$. Select 17 antipodal pairs, taking one vector from each as a base. The seven remaining vectors cannot have [graph 3](../../frontier/graphs.log). The graph in question has edges $01,03,12,23,26,34,45,56$, where an edge means that the inner product is below $-1/2$. This result concerns that graph only.

The written argument uses [the previous exclusion](../../frontier/sdp/chord95/README.md) for $g_{23}\le-.95$. The complete [new tree](stage2.gz) treats the remaining range, including the common endpoint. Its **40,414 leaves** use 459,012 inequalities at depths up to 45. Two integer arithmetic implementations replayed the entire tree. There is no Lean check of this tree.

## Replay

Use Python 3.9 or later with assertions enabled from this directory.

~~~sh
python3 exact3.py stage2.gz
python3 independent.py stage2.gz
shasum -a 256 -c SHA256SUMS
~~~

All numerical inputs and verifier code for this tree are local. The programs require only the standard library. The [first replay](exact3.log) uses [the tree checker](exact3.py), [interval arithmetic](geometry.py), [matrix tests](proof.py) and [integer elimination](support.py). The [second replay](independent_local.log) uses [an independent implementation](independent.py) with augmented determinants and direct evaluation at the interval endpoints. The two data folders hold [indices 0 through 235](original) and [indices 236 through 673](cuts). Of those inputs 640 distinct matrices occur in the proof.

The graph-specific starting bounds have separate proofs. The reader should check the [chord exclusion](../../frontier/sdp/chord95/README.md) and [optimized row estimates](../../frontier/optimized.md) along with this tree.

## Initial intervals and propagation

Let $G=(g_{ij})$ be the Gram matrix of the seven residual vectors. Use the 21 upper off-diagonal entries in lexicographic order. All the unknowns are real. Each diagonal is one, each nonedge lies in $[-1/2,1/2]$ and each edge lies in $[-1,-1/2]$. We need only $g_{23}\ge-.95$ by the previous chord exclusion. Reflection by $(0\,1)(2\,3)(4\,6)$ preserves the graph and the chord restriction, so impose $g_{03}\le g_{12}$.

For edges $01,26,34,45,56$ one can select two mutually nonadjacent residual vertices outside both endpoint neighborhoods. The verifier tests this directly. These vertices and the 17 base directions are 19 good rows when the edge endpoints are included. The [optimized 19-row bound](../../frontier/optimized.md) gives $g_{ij}\le-.66173$. In the paths $3,4,5,6$ and $4,5,6,2$ the outside edges each have such a test containing the opposite path endpoint. For the first path use $1,6$ for edge $34$ and $1,3$ for edge $56$. For the second use $0,2$ for edge $45$ and $0,4$ for edge $26$. Hence the four-point consequence of that same bound gives $g_{45},g_{56}\ge-.9775$.

For a path with two edges take $x,y$ to be lower bounds on their magnitudes, and $s$ an upper bound for the opposite nonedge. The spherical distances to the negative of the middle point are at most $\arccos x,\arccos y$. The distance between the outside points is at least $\arccos s$. The triangle inequality gives the nonedge a lower bound
$$
 xy-\sqrt{(1-x^2)(1-y^2)}.
$$
Because $s\le1/2\le y$, the first edge has inner product at least
$$
 -ys-\sqrt{(1-y^2)(1-s^2)}.
$$
The other edge has the analogous bound with $x$ in place of $y$. These three lower bounds are applied at every node. For $D=10^9$, store interval endpoints in units of $1/D$. A scaled lower bound of the form $(a-\sqrt b)/D$ rounds down safely to $\lfloor(a-\lfloor\sqrt b\rfloor-1)/D\rfloor$ for integer $a,b$. An empty interval certifies a contradiction immediately.

## Necessary inequalities

Write $H_{ij}=h(g_{ij})$ for $h(s)=s^4-s^2/4$. Each base direction has absolute inner product at most $1/2$ against every other base direction and every residual vector because its antipode belongs to the code.

* **P** uses $v^TGv\ge0$ on any integer vector.
* **O** uses $g_{12}-g_{03}\ge0$ from the reflection.
* **W** uses $R=t^THt-3\ge0$ for nonnegative weights of sum four, by [weighted kernel positivity](../../frontier/noncycle/README.md).
* **R** uses $0\le t_i\le1$ in half units, again summing to four. The bound $R\ge.05844$ follows from [the half-unit rounding argument](../../frontier/sdp/rounding.md). For integral weights we use $R\ge.13431$ as justified below.
* **B** uses positive weights of sum four. It imposes [the projection bound](../../frontier/sdp/projection.md) or [its additive half-unit version](../../frontier/sdp/rounding.md). Details of the test appear below.

For integral weights take the 17 base vectors and the four selected residual directions. Apply [the optimized row argument](../../frontier/optimized.md) with $m=17$ and auxiliary weights $w_i=0$ on all four exceptional rows. To see why the number of exceptional pairs does not obstruct this use, expand the square in [equation (4) of the rounding argument](../../frontier/sdp/rounding.md). Its pair sum involves only pairs touching a base direction. The four residual directions contribute their ordered off-diagonal energy $R$ on the left. No sign condition on these six interactions is needed. Retain the constant component $(7/4-\sum w_i)^2/28$ and apply the row estimate (2) of the optimized argument on each base direction. The additional cross terms are nonnegative. With $\lambda=.00366$ this yields
$$
 R\ge 17\cdot\tfrac34(5/36-2\lambda/3)^2-7/64+7\lambda/4-7\lambda^2
     >.13431 .
$$

## Matrix bounds and the cube test

Each matrix input stores the vector $t$ and two symmetric matrices $B,G_0$, as integer numerators with common denominator $10^6$. Put $T=\operatorname{diag}(t)$. Require $B_{ii}\ge-.8t_i$. An optional fourth field distinguishes the tests in this table.

| Input type | $M$ | Lower bound on $B$ | Projection inequality | Uses |
|---|---|---|---|---:|
| Three arrays | $.7T$ | $-3T$ | Ordinary | 25,912 |
| full92 | $.92T$ | $-3T$ | Ordinary | 152,419 |
| half | $.7T$ | $-2T$ | Half-unit | 1,891 |
| half92 | $.92T$ | $-2T$ | Half-unit | 856 |

All matrix inequalities are strict in the positive definite order. In all cases $B\prec.03T$. The half-unit test additionally requires all weights to be half units between zero and one.

We need $z^TBz\le\sum_i t_i z_i^2(1-z_i^2)$ throughout $[-1,1]^7$. At a maximizer of the left side minus the right side, let $u$ be one interior coordinate. With the others fixed write the objective as $f(x)$. Stationarity at $u$ gives the exact identity
$$
 f(x)-f(u)=(x-u)^2\left[t_i(x^2+2ux+3u^2-1)+B_{ii}\right].
$$
Take the endpoint $x$ with the sign of $u$, choosing either endpoint at zero. Maximality gives $3u^2+2|u|\le -B_{ii}/t_i\le.8$, so $|u|<.282$ and $u^2<.08$. Thus either value of $M$ in the table is valid. Record all boundary coordinates in a ternary vector $s$, setting interior coordinates to zero. At the maximizer the sum on the right is at least $(z-s)^TM(z-s)$.

Write $U$ for the zero coordinates of $s$. The maximum over all interior deviations, allowing real values on $U$, is
$$
 s^TBs+(Bs)_U^T[(M-B)_{UU}]^{-1}(Bs)_U .
$$
Both checkers require this expression to be nonpositive for every nonzero $s$ up to reversing all signs. The zero vector is automatic. The first eliminates one free coordinate $j$ at a time from an effective matrix $N$, replacing the remaining block by $N_{rr}+N_{rj}N_{jr}/(M_{jj}-N_{jj})$. Here $r$ denotes all remaining coordinates. The positive pivot follows from $M-B\succ0$ and is checked at each elimination. The second checks the sign of the determinant of the block matrix with upper-left block $(M-B)_{UU}$, last column $(Bs)_U$ above the diagonal, and last diagonal entry $-s^TBs$. Its determinant is the positive determinant of the first block times the negative of the displayed expression.

The ordinary test requires
$$
 R-2.1\operatorname{tr}(BG)+.5\operatorname{tr}(BGTG)+.15\operatorname{tr}(BGBG)\ge0.
$$
The half-unit test at $\kappa=.6$ requires
$$
 R-.05844-1.2425\operatorname{tr}(BG)+.3\operatorname{tr}(BGTG)+.126\operatorname{tr}(BGBG)\ge0 .
$$
For either test write the last two terms as $\alpha\operatorname{tr}(BGTG)+\beta\operatorname{tr}(BGBG)$. Subtract $.016\operatorname{tr}(TGTG)$ from this quadratic and transfer it to the weighted quartic sum. The remaining quadratic is nonpositive on symmetric matrices, by the corner checks in the two projection proofs. Its tangent at $G_0$ is an upper bound,
$$
 \operatorname{tr}(KG)-\operatorname{tr}(KG_0)/2,\qquad
 K=\alpha(TG_0B+BG_0T)+2\beta BG_0B-.032TG_0T .
$$

## Box verification

For $z=Dg_{ij}$ and $q=.25D^2$ or $.234D^2$, bound $f(z)=z^4-qz^2$ above by an affine function throughout $[l,u]$. The second choice incorporates the added square in B. The secant works when
$$
 P(z)=z^2+(l+u)z+l^2+lu+u^2-q\ge0
$$
on the interval, since the error is $(z-l)(z-u)P(z)$. Its minimum is found by clipping the vertex to the interval. Otherwise a tangent at $r$ works when $(z+r)^2+2r^2\le q$ at both endpoints. Indeed the error then factors as $(z-r)^2((z+r)^2+2r^2-q)$. The verifier checks this condition. As a fallback $f(z)\le(\max(l^2,u^2)-q)z^2$ permits a tangent for nonpositive coefficient or a secant for positive coefficient.

Each split record contains a coordinate and a strictly interior scaled endpoint. The upper child comes first and both children include the split point. Every other record is either an empty box marker X or a list of rows with positive integer multipliers. P normalizes $v$ by 5,000, W takes $t=4v/1000$, and R takes $t=v/2$. B uses a matrix input index. Every expression uses the common positive scale $2000(10^6)^4D^4$. Each checker requires the maximum of the combined affine expression to be strictly negative, obtained by maximizing each coordinate separately. Each also requires exactly one complete binary tree.

