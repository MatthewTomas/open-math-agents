# Simultaneous rounding of all seven residual rows

Assume 17 base directions and seven residual unit vectors as in [the weighted moment argument](../../frontier/sdp/rounding.md). Use its symbols $G,H,T,R,Q_a,L,c,F,D$ and $A_p$ throughout. This argument applies to any residual graph. In particular it needs no rank hypothesis beyond dimension five.

Let $t$ be nonnegative with sum four. Choose one of these two sets of constants.

| Residual weights | $B$ | $\eta$ | $\gamma$ |
|---|---:|---:|---:|
| Arbitrary | 0 | 0 | $3/23$ |
| All entries in $\{0,1/2,1\}$ | $101/1728$ | $1/96$ | $.09$ |

Write $G^{\circ 2}$ for entrywise squares and $|H|$ for entrywise absolute values. Define
$$
 p_i=3/4+\eta-(Ht)_i+\tfrac56\left((G^{\circ 2}t)_i-21/5\right),
 \qquad e_i=\operatorname{dist}(p_i,\tfrac5{24}\mathbb Z).
$$
For every $0\le u_i\le\gamma t_i$, one has
$$
 R\ge B+2\sum_i u_i e_i-u^T|H|u. \tag{1}
$$
Thus any one of the $2^7$ subsets of rows can receive its own test by taking $u_i=\gamma t_i$ on that subset and zero elsewhere. For a single row $i$ the cost is just $3u_i^2/4$.

## Proof

Take the reflected vector $V=(\sqrt c D,-F,\sqrt{28}\eta)$. For arbitrary weights set $w_a=0$ on every base row. For the half-unit case set $w_a$ equal to $10r_a/9$ clipped at $\pm5/72$ as in the weighted argument. Write $Y=V-\sum_a w_a A_a$ and $q_{ai}=(g_a\cdot x_i)^2(1/4-(g_a\cdot x_i)^2)$. The total energy identity for arbitrary weights, and the half-unit charge in the proof of equation (5) of the weighted argument, give
$$
 R\ge B+\|Y\|^2+2\sum_{a,i} t_i(1+w_a-s) q_{ai},
$$
where $s=0$ for arbitrary weights and $s=25/108$ in the half-unit case. Keep the full coefficient at this stage. Direct expansion on a residual row gives
$$
 \langle Y,A_i\rangle=p_i+\tfrac56\sum_a (g_a\cdot x_i)^2+\sum_a(1+w_a)q_{ai}.
$$
Indeed the degree-four contribution is eliminated using
$c\langle D,Z_i\rangle+\langle F,F_i\rangle=(Ht)_i-3/4-\sum_a q_{ai}$.

Rounding every compatible squared dot to the nearer endpoint changes it by at most eight times its deficit. Hence $|\langle Y,A_i\rangle|\ge e_i-\sum_a(20/3+1+w_a)q_{ai}$. In both cases
$$
 \gamma(20/3+1+w_a)\le 1+w_a-s.
$$
In the half-unit case check this at the smallest $w_a=-5/72$, where $(1+w_a-s)/(20/3+1+w_a)=151/1641>.09$. Choose $U=\sum_i u_i\operatorname{sgn}(\langle Y,A_i\rangle)A_i$, using either sign at zero. Applying $\|Y\|^2\ge 2\langle Y,U\rangle-\|U\|^2$ and $\|U\|^2\le u^T|H|u$ proves (1).

## An affine test on a box

A direct bound uses any fixed reference matrix $G^*$ with diagonal one. Put $\psi(s)=13s^2/12-s^4$ and evaluate $e_i^*$ there. Then
$$
 e_i\ge e_i^*-\sum_{j\ne i}t_j|\psi(G_{ij})-\psi(G^*_{ij})|.
$$
Let $r_i=u_i/t_i$ when $t_i>0$ and zero otherwise. Equation (1) implies
$$
 0\le\tfrac34\sum_i(t_i^2+u_i^2)-3-B-2\sum_i u_i e_i^*
 +2\sum_{i<j}t_it_j\left[h(s)+r_ir_j|h(s)|+(r_i+r_j)|\psi(s)-\psi(G^*_{ij})|\right],
$$
with $s=G_{ij}$ in each summand. Within a fixed edge or nonedge interval the bracket is convex in $s^2$. Indeed it is the maximum of two quadratic polynomials in $s^2$, each with leading coefficient at least $1-\gamma^2-2\gamma>0$. Over any interval $[l,r]$ for $s$, first upper bound the bracket by a secant over the corresponding interval for $s^2$. If its slope is positive, substitute $s^2\le(l+r)s-lr$. Otherwise use $s^2\ge2ms-m^2$ for any chosen midpoint $m$. This gives an affine upper bound in the original Gram entry.
