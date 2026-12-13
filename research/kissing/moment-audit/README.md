# Audit of the 21-vector moment bound

The proposed estimates pass the algebraic audit. The [stronger direct proof](../obstructions/strong-bound.md) gives $y>0.41739$ for a single exceptional pair, where $y$ is its squared inner product. A refinement below gives $y>0.42439$. The argument is analytic. The [exact arithmetic checks](check.py) test identities and constants on examples. They do not constitute a formal proof.

## Original argument

Use ordered pairs including the diagonal in $\sum H$. Write $z_i=x_ix_i^T-I/5$, $D=\sum z_i$, $B=\sum z_i\otimes z_i$, $T=B-6I/5$ on the 14-dimensional traceless symmetric space. Since $\|z_i\|^2=4/5$, we have $\operatorname{Tr} B=84/5$, $\operatorname{Tr} T=0$. With $E=\|D\|^2$, $V=\operatorname{Tr} T^2$, expanding $H$ in $\langle z_i,z_j\rangle$ gives
$$
 \sum_{i,j} H_{ij}=\operatorname{Tr} B^2+3E/20-441/100
 =63/4+3E/20+V.
$$
The diagonal sum alone is $63/4$.

The operator $C(A)=DA+AD-2\operatorname{Tr}(DA)I/5$ is traceless as a linear map on that space. Diagonalize $D$ with entries $d_i$ summing to zero. On off-diagonal symmetric matrices $C$ has eigenvalues $d_i+d_j$ for $i<j$. Their squares sum to $3E$. On traceless diagonal matrices the operator is $2PDP$ with $P=I-\mathbf1\mathbf1^T/5$. Its squared Frobenius norm is $4(1-2/5)E=12E/5$. Both blocks have trace zero. Since $z_i^2=3z_i/5+4I/25$,
$$
 \langle C,T\rangle=2\sum_i\operatorname{Tr}(Dz_i^2)=6E/5.
$$
Cauchy gives $V\ge4E/15$, including the trivial case $E=0$. Writing $\delta_i=\langle z_i,D\rangle$ gives $\sum_i\delta_i=E$ and $\sum_i\delta_i^2=\langle D,BD\rangle\le(6/5+\sqrt V)E$.

For $m$ good rows, let $R$ be twice the unordered exceptional sum, counting all pairs among the other $21-m$ vectors, including negative values. A good row has $Q_i\ge .01-.15\delta_i-\delta_i^2$ by the endpoint argument in the direct proof. The total ordered deficit is at least the sum over good rows. Completing the square on each omitted row gives
$$
 R\ge m/100-(21-m)(3/40)^2-(6/5+\sqrt V+3/20-5/12)E.
$$
Always $V\le R$ and $E\le12R/5$. At $m=18$, $R\le0.04$ gives $R\ge0.054325$. At $m=19$, $y\le0.32$ gives $R\le0.0448$, using the maximum of $2y(y-1/4)$ over $[0,.32]$. The lower bound exceeds $0.0556$ by using $\sqrt{0.0448}<0.212$. Both proposed contradictions are valid.

## A stronger deficit-dependent test

Keep the notation of [the direct proof](../obstructions/strong-bound.md), especially its equation (4). The expansion there holds for any real weights supported on $G$. For each good row set
$$
 t_i=\min(Q_i,1/64),\qquad
 w_i=\tfrac{10}{9}\operatorname{sgn}(r_i)\sqrt{1/64-t_i}.
$$
Take $t_i=w_i=0$ on $X$. Since $|r_i|\ge\sqrt{1/64-t_i}$, the diagonal part of (4) is at least $25(1/64-t_i)/27$ per good row. This includes $r_i=0$, where $t_i=1/64$.

The inequality $\sqrt z\le(u+z/u)/2$ with $u=2/3$ gives
$$
 1+w_i\ge1-\tfrac5{36}\sqrt{1-64t_i}
 \ge a+b t_i,\qquad a=367/432,\quad b=20/3.
$$
It also holds for indices in $X$. In the last term in (4), dropping the nonnegative $b^2 t_i t_j$ contribution gives at least
$$
 a^2L+2ab\sum_{i\in G}Q_i t_i\ge a^2 L+2ab\sum_{i\in G} t_i^2.
$$
Write $T=\sum_{i\in G}t_i$. Since $L\ge T$ and $\sum t_i^2\ge T^2/m$ for positive $m$, completing a square yields
$$
 R\ge\frac{25m}{1728}-\frac7{64}
   -(25/27-a^2)T+2abT^2/m
 \ge\frac{25m}{1728}-\frac7{64}
   -\frac{m(25/27-a^2)^2}{8ab}.
$$
In particular the following statements hold.

* With 19 good rows, $R\ge233582525741/1578032824320$. Hence $y>0.42439$.
* With 18 good rows, $R\ge11789146559/87668490240$. The unordered sum over the three exceptional pairs exceeds $0.06723$.
* In an 18-pair, five-cycle configuration, each cycle edge occurs in a triple with one additional compatible vertex. Each edge thus satisfies the **19-row** bound. Its projective angle is below $\arccos\sqrt{0.42439}$.

## Comparison and limits

[Kriebel’s five-dimensional research notebook](https://aleckriebel.github.io/Math/research/kissing-number-5/) describes the five-cycle case and a quartic bound on a restricted metric face. [The aiXiv record for the three-point bound](https://aixiv.online/abs/2611.02115) reports at most 18 antipodal pairs in a 41-point code in dimension five, conditional in that formalization on the classical antipodal theorem. The present calculations concern an edge constraint within the 18-pair case. They do not resolve the global kissing number, establish priority, or by themselves rule out such a code.

Run `python3 check.py` in this directory to reproduce [the checks](verification.log). The script uses only the standard library, rational arithmetic for the inequalities, 25 explicit tensor contractions and four direct expansions on configurations of 21 directions. Printed decimal square roots are illustrative.
