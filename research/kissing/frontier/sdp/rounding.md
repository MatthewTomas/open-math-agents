# Combining row rounding and projection in five dimensions

Let $g_1,\ldots,g_{17}$ and $x_0,\ldots,x_6$ be unit vectors in $\mathbb R^5$. Assume
$$
 |g_a\cdot g_b|\le 1/2\quad(a\ne b),\qquad
 |g_a\cdot x_j|\le 1/2.
$$
No bound on $x_i\cdot x_j$ is needed. Let $X$ have rows $x_j^T$, let $G=XX^T$, and write $H_{ij}=h(G_{ij})$ with $h(s)=s^4-s^2/4$. For weights $0\le t_j\le1$ with $\sum_j t_j=4$, put $T=\operatorname{diag}(t)$ and $R=t^THt-3$.

The following lower bounds hold even when some weights are zero.

| Allowed weights | Lower bound on $R$ |
|---|---|
| $t_j\in\{0,1\}$ | $190826750383/1578032824320>.12$ |
| $t_j\in\{0,1/2,1\}$ | $101/1728>.05844$ |

For the second row there is an additional matrix inequality. Suppose a real symmetric matrix $B$ satisfies
$$
 z^TBz\le \sum_j t_j z_j^2(1-z_j^2)
 \quad\text{for all } z\in[-1,1]^7. \tag{1}
$$
Then for every $0\le\kappa\le151/231$,
$$
 R\ \ge\ \frac{101}{1728}
  +\frac{\kappa}{2}\operatorname{tr}\!\left[B\left(\frac{497}{120}G-GTG\right)\right]
  -\frac{7\kappa^2}{20}\operatorname{tr}(BGBG). \tag{2}
$$
In particular $B=0$ recovers the second row. The additive constant comes from keeping the unused squared norm in the rounding argument. Two separate lower bounds on the same energy cannot in general be added.

## Weighted moment identities

Index the combined list of unit vectors by $p$, write its members as $v_p$, and let $b_p=1$ on the base and $b_p=t_j$ on the remaining points. Call the set of base indices $I_0$. Put
$$
 y_{pq}=(v_p\cdot v_q)^2,\qquad
 q_{pq}=y_{pq}(1/4-y_{pq})
$$
for distinct indices touching the base, so $q_{pq}\ge0$ there. In formulas involving all pairs, $y_{pq}$ has the same definition without restrictions. Let $\mathcal P$ be the set of unordered pairs touching the base. Define
$$
 L=2\sum_{\{p,q\}\in\mathcal P} b_pb_q q_{pq},\qquad
 Q_a=\sum_{p\ne a}b_p q_{ap}\quad(a\in I_0).
$$

Here is the [tensor decomposition](../../obstructions/strong-bound.md) used below. Set $c=5/12$, $Z_p=v_pv_p^T-I/5$, and
$$
 F_p=v_p^{\otimes4}-\frac19\operatorname{Sym}_6(v_p^{\otimes2}\otimes I)
           +\frac1{63}\operatorname{Sym}_3(I\otimes I).
$$
The two symmetrizations sum, respectively, the six placements of one identity and the three pairings of four slots. Contracting two slots of the three unscaled tensors gives $v_pv_p^T$, $9v_pv_p^T+I$, and $7I$. Thus $F_p$ is traceless, and pairing it with $F_q$ amounts to pairing it with $v_q^{\otimes4}$. This gives $\langle F_p,F_q\rangle=y_{pq}^2-2y_{pq}/3+1/21$. Consequently
$$
 A_p=(\sqrt c\,Z_p,F_p,1/\sqrt{28}),\qquad
 \langle A_p,A_q\rangle=h(v_p\cdot v_q),
$$
using ordinary Euclidean products on tensors. In particular $\|A_p\|^2=3/4$.

Let $D=\sum_p b_p Z_p$ and $F=\sum_p b_p F_p$. Since $\sum_p b_p=21$, expanding the total energy and one base row gives
$$
 c\|D\|_F^2+\|F\|^2=R-L,\qquad
 c\left(\sum_p b_py_{ap}-21/5\right)+\langle F_a,F\rangle=-Q_a.
$$
Indeed the total energy is $17(3/4)+t^THt-L$, whose constant component is $21^2/28$. In a base row the constant component $21/28$ cancels the diagonal $3/4$.

## A rounding identity with a remainder

Let $n=1$ or $2$ and assume all $nb_p$ are integers. Define
$$
 d=\frac1{8n},\qquad m=\frac{17}{4}-d,\qquad
 r_a=\sum_p b_py_{ap}-m,\qquad
 \eta=\frac56(21/5-m).
$$
For any base row,
$$
 r_a^2+Q_a/n\ \ge\ d^2. \tag{3}
$$
To prove this, replace each off-diagonal entry $y_{ap}$ by $nb_p$ copies of that number. Denote these copies by $z_k$. The left side is
$$
 \left(1-m+\frac1n\sum_k z_k\right)^2+
 \frac1{n^2}\sum_k z_k(1/4-z_k).
$$
It is affine in each $z_k$ separately. Its minimum on the full box $[0,1/4]^{20n}$ occurs at a vertex, where the second term vanishes. The number $1+\sum_k z_k/n$ is then a multiple of $1/(4n)$, at distance at least $d$ from $m$. Allowing the copies to vary independently in this argument only enlarges the domain.

Put $V=(\sqrt c\,D,-F,\sqrt{28}\eta)$. The identities above give
$$
 \|V\|^2=R-L+28\eta^2,\qquad
 \langle V,A_a\rangle=\tfrac56 r_a+Q_a .
$$
Let $w_p$ be arbitrary real numbers on the base and zero elsewhere. Expanding a square gives the exact formula
$$
\begin{aligned}
 R+28\eta^2
 &=\left\|V-\sum_a w_a A_a\right\|^2
   +\sum_a\left(\tfrac53 w_ar_a-\tfrac34w_a^2\right)\\
 &\quad+2\sum_{\{p,q\}\in\mathcal P}b_pb_q q_{pq}(1+w_p)(1+w_q).
\end{aligned} \tag{4}
$$
Here and below sums over $a$ range over the base. The constant term in each product comes from $L$, the linear terms from $\sum_a 2w_a Q_a$, and the quadratic term from off-diagonal base pairs.

## Integral weights

Use the [deficit-dependent choice from the moment audit](../../moment-audit/README.md#a-stronger-deficit-dependent-test) with 17 good rows. Here $d=1/8$ and $\eta=1/16$. Set
$$
 u_a=\min(Q_a,1/64),\qquad
 w_a=\tfrac{10}{9}\operatorname{sgn}(r_a)\sqrt{1/64-u_a},
$$
with $u_p=w_p=0$ off the base. By (3), $|r_a|\ge\sqrt{1/64-u_a}$, so the diagonal summand in (4) is at least $C(1/64-u_a)$ for $C=25/27$.

For $a_0=367/432$ and $b_0=20/3$ we have
$$
 1+w_p\ \ge\ 1-\tfrac5{36}\sqrt{1-64u_p}\ \ge\ a_0+b_0u_p.
$$
The second step uses $\sqrt z\le(2/3+3z/2)/2$. With $U=\sum_a u_a$, the pair term in (4) is at least
$$
 a_0^2 L+2a_0 b_0\sum_a u_a Q_a
 \ \ge\ a_0^2 U+2a_0 b_0 U^2/17,
$$
since $L\ge\sum_a Q_a\ge U$. Dropping the squared norm and minimizing the resulting quadratic in $U$ gives
$$
 R\ge\frac{17C}{64}-\frac7{64}
       -\frac{17(C-a_0^2)^2}{8a_0 b_0}
   =\frac{190826750383}{1578032824320}>.12 .
$$

## Half-unit weights

Now $d=1/16$ and $\eta=1/96$. Take $w_a$ to be $10r_a/9$ clipped to $[-5/72,5/72]$. The diagonal summand in (4) is $Cr_a^2$ when $|r_a|\le d$. Outside that interval it increases with $|r_a|$ from $Cd^2$. In both cases it is at least $C(d^2-Q_a/2)$ by (3).

Charge the loss $(C/2)\sum_a Q_a$ against the pair term in (4). Each unordered base pair retains coefficient
$$
 (1+w_a)(1+w_b)-C/2\ \ge\ (67/72)^2-25/54>0
$$
in units of $2q_{ab}$. Each base-to-residual pair retains coefficient $1+w_a-C/4$ in units of $2t_j q_{aj}$ because it occurs only once in $\sum_a Q_a$. For all allowed $w_a$,
$$
 \frac{1+w_a-C/4}{1-w_a}
 \ \ge\ \frac{1-5/72-25/108}{1+5/72}=\frac{151}{231}.
$$
Hence for $0\le\kappa\le151/231$,
$$
 R\ge\frac{101}{1728}
     +\left\|V-\sum_a w_a A_a\right\|^2
     +2\kappa\sum_{a,j}(1-w_a)t_j q_{aj}, \tag{5}
$$
where $17C/256-28/96^2=101/1728>.05844$. The last two terms are nonnegative, proving the second row of the table.

## Keeping the projection contribution

Write $S=\sum_a w_a$, $u=28\eta-S$, $D'=D-\sum_a w_a Z_a$. Then $D'$ is traceless. Keeping just the degree-two and constant components of the norm in (5) gives $c\|D'\|_F^2+u^2/28$. Also
$$
 P=\sum_a (1-w_a)g_ag_a^T
  =\left(\frac{497}{120}+\frac u5\right)I-X^TTX+D',
$$
since $(21-28\eta)/5=497/120$.

Let $J=X^TBX$. Applying (1) to $z=2Xg_a$ gives $2\sum_j t_j q_{aj}\ge g_a^T J g_a/2$. Consequently the final term in (5) is at least $\kappa\operatorname{tr}(JP)/2$. On expanding $P$, the terms depending on $D'$ and $u$ are bounded below by completing two squares,
$$
\begin{aligned}
 &c\|D'\|_F^2+\frac\kappa2\langle J,D'\rangle
  +\frac{u^2}{28}+\frac{\kappa u}{10}\operatorname{tr}J\\
 &\quad\ge -\frac{3\kappa^2}{20}
       \left(\operatorname{tr}(J^2)-\frac{(\operatorname{tr}J)^2}{5}\right)
       -\frac{7\kappa^2}{100}(\operatorname{tr}J)^2\\
 &\quad\ge -\frac{7\kappa^2}{20}\operatorname{tr}(J^2).
\end{aligned}
$$
For the first square one can replace $J$ by $J-(\operatorname{tr}J)I/5$ because $D'$ is traceless. The last step uses $(\operatorname{tr}J)^2\le5\operatorname{tr}(J^2)$. Cyclicity of the trace gives $\operatorname{tr}(J^2)=\operatorname{tr}(BGBG)$ and yields (2).

## Proposed use in a search and limitations

The following is a proposal for future certificates. The proofs above do not rely on the numerical experiment.

For positive weights the [cube test](projection.md) supplies a sufficient check of (1). Put $M=.7T$, require $B_{ii}\ge-.8t_i$ and $M-B\succ0$, and test $s^T[M(M-B)^{-1}M-M]s\le0$ for all ternary vectors $s$. Indeed at a maximizer of the difference in (1), the second derivative at an interior coordinate is nonpositive, forcing $z_i^2\le.3$. Setting those coordinates to zero and leaving the boundary coordinates unchanged gives a ternary $s$. The right side of (1) is at least $(z-s)^TM(z-s)$. Maximizing $z^TBz-(z-s)^TM(z-s)$ on all of $\mathbb R^7$ gives the tested expression. For zero weights one can work on the positive support and set the omitted rows and columns of $B$ to zero.

A convenient choice for exact arithmetic is $\kappa=.6$, with the extra condition $-2T\prec B\prec .03T$ on the positive support. Equation (2) then implies
$$
 0\le t^THt-3.05844-1.2425\operatorname{tr}(BG)
       +.3\operatorname{tr}(BGTG)+.126\operatorname{tr}(BGBG).
$$
The quadratic form
$$
 Q(Y)=.3\operatorname{tr}(BYTY)+.126\operatorname{tr}(BYBY)
                  -.016\operatorname{tr}(TYTY)
$$
is nonpositive on symmetric $Y$. In an eigenbasis of $T^{-1/2}BT^{-1/2}$ on the support, the coefficient of each squared entry of $T^{1/2}YT^{1/2}$ is $.15(\alpha+\beta)+.126\alpha\beta-.016$. The three distinct corner values on $[-2,.03]^2$ are $-14/125$, $-15953/50000$, and $-34433/5000000$. Bilinearity proves the claim.

For any symmetric reference $G_0$, let
$$
 K=.3(TG_0B+BG_0T)+.252BG_0B-.032TG_0T.
$$
Expanding $Q(G-G_0)\le0$ bounds $Q(G)$ by $\operatorname{tr}(KG)-\operatorname{tr}(KG_0)/2$. Thus a candidate necessary condition for a box verifier is
$$
 0\le\sum_{ij} t_i t_j\big[h(G_{ij})+.016G_{ij}^2\big]
       -3.05844+\operatorname{tr}((K-1.2425B)G)-\operatorname{tr}(KG_0)/2.
$$
The [usual upper bounds on a box](../noncycle/README.md) and the secant upper bound on each added square make this affine. This version requires checking the half-unit weights and the changed constants, including the stronger lower matrix bound.

