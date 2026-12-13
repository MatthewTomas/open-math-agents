# The extra link in graph 3

Suppose [graph 3](../../graphs.log) occurs. In its order $0,1,2,6,5,4,3,0$ the extra edge is $23$. We show $-.95<g_{23}<-1/2$. This is a partial exclusion. The argument does not rule out graph 3.

## Replay

In this directory run the following with Python 3.9 or newer with assertions enabled.

~~~sh
python3 exact3.py 3
~~~

The [complete tree](graph3.jsonl.gz) for $g_{23}\le-.95$ uses [the integer verifier](exact3.py), [matrix checker](proof.py) and the matrices in the [sibling collection](../focused/cuts). The [result](replay.log) is 10,852 leaves to depth 41 and 134,603 inequalities. These include 98,558 P, 16,889 R, 12,602 W, 5,571 O and 983 B inequalities, with 74 distinct B matrices.

Start with [P, W and R](../../noncycle/README.md), rounding the R thresholds down to $.11530$ and $.0551$ respectively. Retain the usual $-.646$ edge cutoff whenever 19 good rows are available. Restrict the box to $g_{23}\le-.95$. For O impose $g_{03}\le g_{12}$ by the permutation $(0\,1)(2\,3)(4\,6)$. This preserves the graph and the restriction on $g_{23}$. Every configuration has an allowed labeling.

Use the [projection inequality B](../projection.md) with one refinement of its cube test. If the full inverse test fails, keep the coordinates on the boundary fixed. For $s$ recording those coordinates and zero elsewhere let $U$ be the set of its zero coordinates. The vector $e=z-s$ vanishes outside $U$. The maximum over $e_U$ of $(s+e)^TB(s+e)-e^TMe$ is
$$
 s^TBs+(Bs)_U^T[(M-B)_{UU}]^{-1}(Bs)_U.
$$
Completing the square is valid since $M-B$ is positive definite. The second test requires this maximum to be nonpositive for every nonzero ternary $s$ up to overall sign. For $s=0$ the maximum is zero. Thus either test suffices. The rest of B and the integer endpoint calculation are unchanged.

## Second calculation

A second tree in the working project used the [refined rounding bounds](../rounding.md), the [19-row refinement](../../../moment-audit/README.md) and initial triangle bounds on the four adjacent edges. It also covered $g_{23}\le-.95$, in 4,253 leaves. The first tree above is sufficient for the conclusion. Several earlier runs with weaker restrictions left part of the box open. Their output is not proof evidence.
