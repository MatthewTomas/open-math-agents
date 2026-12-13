# A constraint from all 17 base directions at once

Let $X$ have the seven remaining unit vectors as rows, $G=XX^T$, and $H_{ij}=h(G_{ij})$ for $h(u)=u^4-u^2/4$. Let $t$ have positive entries summing to four, $T=\operatorname{diag}(t)$ and $M=.7T$. Assume the 17 base directions $g$ are mutually compatible and compatible with all seven other points, in each case meaning absolute inner product at most $1/2$.

A matrix $B$ can supply a constraint on $G$ if it passes the following tests.

* $B$ is real symmetric and $-3T\prec B\prec .03T$. Here $\prec$ means the difference is positive definite.
* $B_{ii}\ge-.8t_i$.
* For all $s\in\{-1,0,1\}^7$,
  $$
  s^T[M(M-B)^{-1}M-M]s\le0.
  $$

All three are checked using exact fractions in [proof.py](proof.py). It tests positive definiteness by successive elimination pivots. Symmetry under overall sign reversal leaves 1,093 nonzero ternary vectors to check.

## From ternary vectors to the whole cube

For every $z\in[-1,1]^7$,
$$
 z^T Bz \le \sum_i t_i z_i^2(1-z_i^2). \tag{1}
$$
At a maximizer of the left side minus the right side, each coordinate in the open interval has nonpositive second derivative. Thus $2B_{ii}-2t_i+12t_i z_i^2\le0$, giving $z_i^2\le.3$. Write $s_i=z_i$ at a boundary coordinate and zero elsewhere. With $e=z-s$ the sum on the right is at least $e^TMe$. Therefore the maximum is at most
$$
 \max_{z\in\mathbb R^7} z^TBz-(z-s)^TM(z-s)
 =s^T[M(M-B)^{-1}M-M]s\le0 .
$$
The inverse exists because $M-B$ is positive definite.

## From the cube to an inequality on the Gram matrix

Put $D=\sum_g gg^T+X^TTX-4.2I$. The [weighted degree-two and degree-four inequality](../../obstructions/strong-bound.md) gives
$$
 t^T Ht-3\ge\tfrac5{12}\|D\|_F^2+
 2\sum_{g,i}t_i(g\cdot x_i)^2(1/4-(g\cdot x_i)^2).
$$
Apply (1) to $z=2Xg$ for each $g$. The last sum including its factor two is at least
$$
 \tfrac12\operatorname{tr}\big[B(4.2G-GTG)\big]+\tfrac12\langle X^TBX,D\rangle .
$$
Completing a square in $D$ leaves the necessary inequality
$$
 0\le t^THt-3-2.1\operatorname{tr}(BG)
 +.5\operatorname{tr}(BGTG)+.15\operatorname{tr}(BGBG). \tag{2}
$$
In particular (2) uses all the base-to-residual compatibility conditions. No choice of seven points that violates it can be extended with those base directions.

## Upper bound by an affine function on a box

Define the quadratic form on symmetric matrices
$$
 Q(Y)=.5\operatorname{tr}(BYTY)+.15\operatorname{tr}(BYBY)-.016\operatorname{tr}(TYTY).
$$
In an eigenbasis for $T^{-1/2}BT^{-1/2}$, each squared entry of $T^{1/2}YT^{1/2}$ has coefficient
$$
 .25(\alpha+\beta)+.15\alpha\beta-.016,
$$
where $\alpha,\beta$ are the two eigenvalues for that entry. On $[-3,.03]^2$ this bilinear function is negative at all four corners, hence negative throughout. Thus $Q(Y)\le0$.

For any symmetric rational reference matrix $G_0$ put
$$
 R=.5(TG_0B+BG_0T)+.3BG_0B-.032TG_0T.
$$
Expanding $Q(G-G_0)\le0$ gives $Q(G)\le\operatorname{tr}(RG)-\operatorname{tr}(RG_0)/2$. Consequently the right side of (2) is bounded above by
$$
 \sum_{ij} t_it_j[h(G_{ij})+.016G_{ij}^2]-3+
 \operatorname{tr}((R-2.1B)G)-\operatorname{tr}(RG_0)/2.
$$

Use the [box upper bounds](../noncycle/README.md) for $h$ and the secant for the added square. In particular $g^2\le(l+u)g-lu$ for $g\in[l,u]$. The resulting affine function must be nonnegative at a feasible point. For each certificate row of kind B, [the verifier](exact4.py) uses these coefficients with positive overall scale $2000(10^6)^4(10^9)^4$. Each rational test matrix stores $t,B,G_0$ as integers divided by $10^6$. As in the original tree, the verifier maximizes a positive combination of these necessary inequalities separately on each coordinate of a real box.

The numerical optimizer suggests the matrices. Passing the rational tests and checking every leaf of a complete tree are necessary before counting a graph as excluded by this method.
