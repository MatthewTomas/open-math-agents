# A bound for exceptional pairs among 21 unit vectors in five dimensions

Let $x_1,\ldots,x_{21}$ be unit vectors in $\mathbb R^5$. Call an index good if $|x_i\cdot x_j|\le 1/2$ for every $j\ne i$. Fix a set $G$ of $m$ good indices and let $X$ be its complement. Write
$$
y_{ij}=(x_i\cdot x_j)^2,\qquad H_{ij}=y_{ij}^2-y_{ij}/4,
\qquad R=2\sum_{i<j,\ i,j\in X} H_{ij}.
$$
Then
$$
R\ \ge\ \frac{1296}{1535}\left(\frac{25m}{1728}-\frac7{64}\right). \tag{1}
$$
In particular, for $m=19$ the only exceptional pair has $R\ge429/3070$. Its squared inner product $y$ satisfies
$$
 y\ge \frac18+\sqrt{\frac1{64}+\frac{429}{6140}}>0.41739>0.40.
$$
For $m=18$ the sum of $H$ over the three unordered exceptional pairs is at least $783/12280>0.06376$. Both bounds apply even when some exceptional pairs are compatible.

## Positive kernels

Write $z_i=x_i x_i^T-I/5$. Under the Frobenius product these matrices have Gram entries $y_{ij}-1/5$. Let $g_i$ be the symmetric fourth-order tensor
$$
 x_i^{\otimes4}-\tfrac19\operatorname{Sym}_6(x_i^{\otimes2}\otimes I)
     +\tfrac1{63}\operatorname{Sym}_3(I\otimes I).
$$
Here the first symmetrization **sums** the six choices of slots for $I$ and the second sums the three pairings. Contracting any two slots gives zero. Indeed the three contractions before applying the coefficients are $x_ix_i^T$, $9x_ix_i^T+I$ and $7I$. Hence $g_i$ is orthogonal to every summand containing a factor $I$. Taking its inner product with $g_j$ therefore amounts to contracting it against $x_j^{\otimes4}$, giving
$$
 \langle g_i,g_j\rangle=y_{ij}^2-\tfrac23y_{ij}+\tfrac1{21}.
$$
Set $c=5/12$ and $a_i=(\sqrt c\,z_i,g_i,1/\sqrt{28})$ in the orthogonal direct sum of the three spaces. Then $\langle a_i,a_j\rangle=H_{ij}$, including $H_{ii}=3/4$.

## Total and row identities

For each unordered pair with at least one good index put $q_{ij}=-H_{ij}\ge0$, with $q_{ji}=q_{ij}$. Let $L$ be twice the sum of these $q_{ij}$ over unordered pairs. Define $Q_i=\sum_{j\ne i} q_{ij}$ for $i\in G$. Then $Z=\sum_{i\in G}Q_i\le L$, as cross pairs contribute only once to $Z$.

Put $D=\sum_i z_i$, $F=\sum_i g_i$ and $\delta_i=\langle z_i,D\rangle=\sum_j y_{ij}-21/5$. Summing the Gram entries and using $21^2/28=21(3/4)$ gives
$$
 c\|D\|^2+\|F\|^2=R-L.
$$
Thus $L\le R$. In a good row, subtract the diagonal and use $21/28=3/4$ to obtain
$$
 c\delta_i+\langle g_i,F\rangle=-Q_i.
$$
Reflecting the fourth-order component and adjusting the constant component gives a useful test vector
$$
 v=(\sqrt c\,D,-F,\sqrt{28}/16),\qquad
 \|v\|^2=R-L+7/64,\qquad
 \langle v,a_i\rangle=\tfrac56(\delta_i+3/40)+Q_i\quad(i\in G).
$$

## Rounding a good row

Let $r_i=\delta_i+3/40$. Then
$$
 r_i^2+Q_i\ge 1/64. \tag{2}
$$
To see this, put $A=\sum_j y_{ij}$. Outside $[4,17/4]$ the inequality follows from $|r_i|=|A-33/8|\ge1/8$. Inside this interval, the twenty off-diagonal entries lie in $[0,1/4]$ and sum to $A-1$. Their sum of squares is maximized with twelve entries $1/4$, one entry $A-4$ and all others zero. One can move mass from a smaller interior entry to a larger one until an endpoint is reached and repeat. Thus $Q_i\ge(A-4)(17/4-A)=1/64-r_i^2$.

## A quadratic test

Take $w_i$ to be $10r_i/9$ clipped to $[-5/36,5/36]$ on $G$ and zero on $X$. By (2),
$$
 2w_i\tfrac56r_i-\tfrac34w_i^2\ge
 \tfrac{25}{27}(1/64-Q_i)\qquad(i\in G). \tag{3}
$$
For $|r_i|\le1/8$ the left side is $25r_i^2/27$. Beyond the clipping threshold it increases with $|r_i|$ from $25/(27\cdot64)$.

Expand $\|v-\sum_i w_i a_i\|^2\ge0$, move $L$ to the right and collect all terms involving $q_{ij}$. The result is
$$
 R+7/64\ge
 \sum_{i\in G}\left(2w_i\tfrac56r_i-\tfrac34 w_i^2\right)
 +2\sum_{i<j,\ \{i,j\}\cap G\ne\varnothing}
 q_{ij}(1+w_i)(1+w_j). \tag{4}
$$
In this expansion the constant $1$ in the last product comes from $L$, the linear terms from $2\sum w_iQ_i$ and the quadratic term from the Gram matrix. Since $1+w_i\ge31/36$, (3) and (4) imply
$$
 R+7/64\ge \frac{25m}{1728}-\frac{25}{27}Z+\frac{961}{1296}L
 \ge \frac{25m}{1728}-\frac{239}{1296}R.
$$
This proves (1).

## Application to eighteen antipodal pairs

Suppose a 41-point kissing code has 18 antipodal pairs. Choose one representative of each pair. These 18 rows are compatible with every vector from the remaining five. Take any three of those five. If exactly one pair among the three violates absolute compatibility, the third vector is a nineteenth good row. The exceptional inner product is negative, so the acute projective angle of this pair is at most
$$
 \arccos\sqrt{1/8+\sqrt{1/64+429/6140}}.
$$
If the five incompatibilities form a five-cycle, every edge occurs in a triple of this type. This argument gives an edge bound. It does not by itself exclude a five-cycle.
