# The fourth possible graph is impossible

Suppose a 41-point kissing configuration in five dimensions has 17 opposite pairs. Its other seven points cannot have graph 4 from [the list](../graphs.log). In that graph the pairs with inner product below $-1/2$ are exactly $01,03,12,16,23,25,34,45,46$. All inner products are free to vary over real intervals.

## How to check it

In this directory run the following command using Python 3.9 or newer with assertions enabled.

~~~sh
python3 exact4.py 4
~~~

This replays [the entire tree](graph4.jsonl.gz) using [the checker](exact4.py), [rational matrix tests](proof.py) and [the cut data](cuts). The [verified result](exact4.log) covers 14,908 leaves to depth 35. It uses 183,576 inequalities, including 20,652 applications of the projection bound. The file checksums are in [SHA256SUMS](SHA256SUMS).

## Why the computation proves an exclusion

Use the three tests P, W, R of [the seven-point certificate proof](../noncycle/README.md). For half-unit weights we use the lower threshold $.0551$, which is below $303/5495$. We add the [projection inequality B](projection.md). It constrains all seven points by the fact that their scalar products against each of the 17 base directions have absolute value at most $1/2$. In the tree 42 distinct rational matrix certificates are used. No symmetry assumption on the Gram matrix is made.

Each node starts with a closed box of possible inner products. Each split covers its parent in full. The checker requires a negative upper bound on a positive combination of necessary constraints at every leaf. It also checks that the stack of unfinished regions is empty. Thus no realizable Gram matrix lies in the initial box. This is a computer-assisted written proof. Lean verification covers the [21-vector theorem](../../obstructions/RowBound.lean) used to narrow certain initial intervals.

