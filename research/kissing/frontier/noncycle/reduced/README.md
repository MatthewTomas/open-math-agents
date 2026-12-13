# Exclusion of the fifth residual graph

This folder studies the fifth seven-vertex graph in [the list of possibilities](../../graphs.log). The edges are $01,03,12,14,23,26,34,45,56$. The arguments concern only the case of 17 opposite pairs in a 41-point kissing configuration in five dimensions.

Two exact replays of [the complete certificate](graph5.jsonl.gz) rule out the graph. Each checked **27,821 leaves**, with maximum depth 39 and 327,706 inequalities in total. Each calculation used only the Python standard library. Run these commands from this folder.

~~~sh
python3 exact4.py 5
python3 independent.py
shasum -a 256 -c SHA256SUMS
~~~

The [first replay](verified.log) uses [exact4.py](exact4.py), whose name reflects its origin in the fourth graph argument. The [second replay](independent.log) uses [independent.py](independent.py) and imports nothing from the first. It checks the graph automorphisms and edge bounds again, uses leading principal minors and cofactors for matrix tests, runs all 2,187 ternary sign patterns for each of 133 distinct matrices, and maximizes the combined affine function by directly evaluating the two endpoints in each coordinate. A recursive walk of the tree requires precisely two children per split and exhausts all records.

## Inequalities

Use the three kinds of inequalities in [the general certificate argument](../README.md). Here the R rows for weights in half units use the slightly stronger rounded lower bound $.0551$, still below $303/5495$. In addition, the present verifier handles two kinds of rows.

* **B** uses the [projection inequality](../../sdp/projection.md), which tests all 17 base-to-point compatibility conditions. Each B row stores the index of an exact matrix certificate. [proof.py](proof.py) reads the three arrays from `cuts/c<index>.json`, checks all required definiteness, integrality and ternary-vector conditions with rational arithmetic, and recomputes its affine expression on the current box. The overall scale is $2000(10^6)^4(10^9)^4$.
* **O** records one of two ordering inequalities, $g_{01}\le g_{03}$ or $g_{12}\le g_{14}$, multiplied by $10^9$. The permutation swapping 1 and 3 preserves the graph, so choose that swap if necessary to meet the first inequality. The simultaneous swaps of 2 with 4 and 5 with 6 preserve both the graph and the first inequality, so use them to meet the second. The two inequalities together therefore lose no possible configurations. They apply to graph 5 specifically, hence the verifier checks the graph identifier before permitting this proof.

The proof uses 212,573 P rows, 30,244 W rows, 28,449 R rows, 45,963 B rows, and 10,477 O rows. The numerical matrix generation and linear programs suggest certificates. Neither process participates in either exact replay.

