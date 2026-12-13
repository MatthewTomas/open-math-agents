# Exact exclusions for seven residual points

Assume 41 distinct unit vectors in $\mathbb R^5$ satisfy $x\cdot y\le1/2$ whenever $x\ne y$. Select 17 antipodal pairs. Take one vector from each as a base, and call the seven others $x_0,\ldots,x_6$. A residual edge $ij$ means $g_{ij}=x_i\cdot x_j<-1/2$. A nonedge means $|g_{ij}|\le1/2$. Each base vector is compatible in absolute value with every residual vector and every other base vector.

Number the six graphs by their order in [the enumeration](../graphs.log). The certificates below exclude the listed graphs for all real Gram entries. No finite alphabet of inner products is assumed. This is a computer-assisted mathematical argument, without a Lean verification.

| Graph | Residual edges | Certified leaves | Inequalities | Maximum depth |
|---|---|---:|---:|---:|
| [1](graph1.jsonl.gz) | 01 05 12 23 26 34 45 56 | 3,244 | 51,285 | 27 |
| [5](reduced/README.md) | 01 03 12 14 23 26 34 45 56 | 27,821 | 327,706 | 39 |
| [6](graph6.jsonl.gz) | 01 03 06 12 14 23 25 34 45 56 | 2,114 | 27,545 | 24 |

For graphs 1 and 6 run `python3 exact.py 1 6` in this folder. See [the verification log](verified.log) and [file checksums](SHA256SUMS).
For graph 5 use the [additional projection and symmetry arguments](reduced/README.md). Run `python3 exact4.py 5` and `python3 independent.py` **inside the reduced folder**. These two replays check [the complete tree](reduced/graph5.jsonl.gz) with different arithmetic. The older trials `graph5.jsonl.gz`, `augmented5.jsonl.gz`, `matrix/graph5.jsonl.gz`, and `pilot-graph4.jsonl.gz` are incomplete. They are preserved for diagnosis only.

## Necessary conditions

The unknowns are the 21 off-diagonal entries of the residual Gram matrix $G$, with $g_{ii}=1$. An edge gets the closed interval $[-1,-1/2]$, a nonedge $[-1/2,1/2]$. For any edge with two mutually nonadjacent residual vertices outside both endpoint neighborhoods, the 17 base vectors and those two vertices form 19 good rows when the endpoints are added. By [the exceptional-pair bound](../../obstructions/strong-bound.md), $g_{ij}^2>.41739$. We narrow the edge interval to $[-1,-.646]$ in this case. The verifier determines this property directly from the graph.

There are three families of linear or polynomial inequalities. Write $h(x)=x^4-x^2/4$ and $H_{ij}=h(g_{ij})$.

* **P.** For any vector $v$, $v^T Gv\ge0$ by the Gram property.
* **W.** For nonnegative weights $t_i$ with sum four, $t^T Ht\ge3$. Apply the positive kernel $h(x\cdot y)-1/28$ to the 17 base vectors of weight one and the seven points of weights $t_i$. The total energy is at least $21^2/28$. The base diagonal contributes $17(3/4)$, with all other terms involving the base nonpositive.
* **R.** For $n\in\{1,2\}$ and $t_i\in\{0,1/n,\ldots,1\}$ with sum four, write $R=t^T Ht-3$. Then $R\ge .11530$ if $n=1$ and $R\ge.04934$ if $n=2$. The inequalities actually have room to spare.

### Derivation of R

Use the [tensor proof](../../obstructions/strong-bound.md) with weight $b_i=1$ on the 17 base indices and $b_i=t_i$ on the seven residual indices. Here $y_{ij}$ is the squared inner product of the corresponding vectors in the combined list, and $q_{ij}=y_{ij}(1/4-y_{ij})$ on off-diagonal pairs touching the base. Put
$$
D=\sum b_i z_i,\quad F=\sum b_i g_i^{(4)},\quad
L=2\sum_{i<j\,\text{touching base}} b_i b_j q_{ij}.
$$
Here $g_i^{(4)}$ is the fourth-order tensor denoted $g_i$ in that proof. With $c=5/12$, the same energy identity gives $c\|D\|^2+\|F\|^2=R-L$. For each base row set
$$
A_i=\sum_j b_j y_{ij},\quad \delta_i=A_i-21/5,\quad
Q_i=\sum_{j\ne i} b_j q_{ij}.
$$
The row identity is $c\delta_i+\langle g_i^{(4)},F\rangle=-Q_i$ and $\sum_{i\,\text{base}}Q_i\le L\le R$.

Take $d=1/(8n)$ and $m=4+(2n-1)/(8n)$, and put $r_i=A_i-m$. We have
$$
r_i^2+Q_i\ge d^2.
$$
In fact this expression is concave separately in each of the off-diagonal $y_{ij}$ since its quadratic coefficient is $b_j^2-b_j\le0$. Its minimum over the box $[0,1/4]$ in those variables occurs at a vertex. There $Q_i=0$ and $A_i$ is a multiple of $1/(4n)$, at distance at least $d$ from $m$.

Put $q=(5/6)(21/5-m)$ and $v=(\sqrt c D,-F,\sqrt{28}q)$. Then $\|v\|^2=R-L+28q^2$ and its inner product with the kernel feature $a_i$ of a base vector is $(5/6)r_i+Q_i$. On the base let $w_i$ equal $10r_i/9$ clipped to $[-10d/9,10d/9]$. Use zero on residual indices. As in the tensor proof,
$$
2w_i(5/6)r_i-(3/4)w_i^2\ge (25/27)(d^2-Q_i).
$$
Expand $\|v-\sum_{i\,\text{base}}w_i a_i\|^2\ge0$. The contributions for each pair touching the base, including the term from $L$, are $2 b_i b_j q_{ij}(1+w_i)(1+w_j)$. Thus
$$
 R+28q^2\ge 17(25/27)d^2-[(25/27)-(1-10d/9)^2]L.
$$
For both denominators the bracket is nonnegative. Taking $L\le R$ gives $R\ge177/1535$ for $n=1$ and $R\ge303/5495$ for $n=2$. The verifier checks the exact fractions against the rounded thresholds used in the certificates.

## Verifying a certificate

For graphs 1 and 6 only [exact.py](exact.py) and the compressed certificate for the chosen graph are required. The verifier uses standard Python integer arithmetic and exact fractions. Each file is a complete binary tree written in preorder. At an internal node, the record `["S",j,b]` splits the current closed interval for coordinate $j$ at the strictly interior point $b/10^9$. Both subboxes include the split point. The upper subbox is read first. All 21 coordinates use lexicographic order of unordered pairs from $0,\ldots,6$. Every leaf gives a list of records `[kind,multiplier,v]` using the three families above. The multiplier must be a positive integer.

The variables in a leaf are $z=10^9 g_{ij}$, which are still **real numbers**. Put $D_0=10^9$. The verifier computes integer $m,c$ giving
$$
 D_0^4 h(z/D_0)\le mz+c
$$
over each entire closed interval $[l,u]$ of scaled coordinates. Where the interval lies entirely above $.205D_0$ or below $-.205D_0$, $h$ is convex, so use the secant. Else $B=\max(|l|,|u|)\le D_0/2$ and
$$
 D_0^4 h(z/D_0)\le -(D_0^2/4-B^2) z^2.
$$
Use the tangent upper bound for this concave quadratic at $\lfloor(l+u)/2\rfloor$. These substitutions are valid for W and R because all products of weights are nonnegative.

The integer affine inequalities in the verifier are obtained as follows. P multiplies $v^T Gv\ge0$ by $D_0$. W uses $t=4v/\sum v$ for nonnegative nonzero $v$ and multiplies $t^T Ht-3\ge0$ by $(\sum v)^2D_0^4$. R uses $t=v/2$ and multiplies the inequality by $4D_0^4$, using the stronger threshold when all entries of $v$ are even. The weighted sum of all these affine expressions must be nonnegative throughout any feasible portion of the box. The verifier maximizes the sum by independently choosing the appropriate endpoint in each coordinate. A strictly negative maximum is a contradiction. Exact tree exhaustion ensures all possibilities are covered.

The generator uses a floating point linear solver to suggest subdivisions and multipliers. Its numerical output has no authority in the verifier. The certificate tree, including every cut and its integer multiplier, suffices to check the proof independently.


