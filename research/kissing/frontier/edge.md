# A sharper bound for a pair and its neighbors

Use the [21-vector notation](../obstructions/strong-bound.md). There are $m$ good rows, each compatible in absolute value with every other vector. Write $R$ for the ordered off-diagonal sum of $h(s)=s^4-s^2/4$ over the other rows, and $Q_i$ for the sum of $q_{ij}=-h(x_i\cdot x_j)$ in a good row, excluding the diagonal. Let $C$ be the sum of $q_{ij}$ over pairs with exactly one good row, each counted once. Then
$$
 R\ge \frac{25m}{1728}-\frac7{64}
   -L\left(\frac{5m}{36}-\frac74\right)-7L^2 +.98 C,
   \qquad L=.00391. \tag{1}
$$
In particular with 19 good rows the only exceptional pair must have absolute inner product **greater than .66014**. This strengthens the earlier $.646$ bound. It is a written argument, with [exact scalar checks](edge.py) and [output](edge.log).

## Recover the constant coordinate

Put $t=5/36$, $k=7/80$, $r_i=\sum_j(x_i\cdot x_j)^2-33/8$. On good rows use the [deficit-dependent test](../moment-audit/README.md)
$$
 w_i=\frac{10}{9}\operatorname{sgn}(r_i)\sqrt{\max(0,1/64-Q_i)}.
$$
Use zero elsewhere. Thus $|w_i|\le t$. Since $r_i^2+Q_i\ge1/64$, the diagonal contribution $2w_i(5/6)r_i-(3/4)w_i^2$ is at least $(25/27)\max(0,1/64-Q_i)$.

Write $S=\sum w_i$. Equation (4) of the [original test](../obstructions/strong-bound.md) discards the squared norm of $v-\sum w_i a_i$. Its last coordinate alone contributes $(7/4-S)^2/28$. Keep this term on the right.

For each good row put $l_i=\max(0,-w_i)$, $f(l)=2kl-k^2-l^2/2$ and $A(l)=1-2l+2f(l)$. On a pair of good rows,
$$
 2(1+w_i)(1+w_j)\ge2(1-l_i)(1-l_j)\ge A(l_i)+A(l_j)
$$
since $l_i l_j-f(l_i)-f(l_j)=(l_i+l_j-2k)^2/2$. On a pair with just one good row, $2(1+w_i)-A(l_i)\ge1-2f(l_i)\ge1-2k^2>.98$. Thus the pair terms pay at least $\sum A(l_i)Q_i+.98 C$ over the good rows.

For $w_i\ge0$, $A(0)=1-2k^2>25/27$, so the diagonal and the allocated pair terms pay at least $25/1728$. If $w_i=-l<0$, then $Q_i=(81/100)(t^2-l^2)$. Any shortfall from $25/1728$ is at most $(t+l)D(l)$ with
$$
 D(l)=\tfrac{81}{100}(t-l)\big(l^2+(2-4k)l+2k^2-2/27\big).
$$
This cubic is concave on $[0,t]$ since $t<2-4k$. Its tangent at $k$ has positive slope and value $99937/25600000<L$ at $t$. The row contribution in all cases is at least $25/1728-L(t-w_i)$. Sum over the good rows and use
$$
 (7/4-S)^2/28+LS\ge(7/4)L-7L^2
$$
to obtain (1). For $m=19$ the first four terms of (1) equal $B=43720205491/270000000000>2h(.66014)$.

## A four-point consequence

In the setting of [17 pairs and seven residual points](README.md), consider consecutive edges $pu,uv,vq$ with $p,v$ and $u,q$ nonedges. Assume the pair $p,u$ can be tested with 19 good rows including $q$, and $v,q$ can be tested with 19 good rows including $p$. Each test uses the 17 base directions and two other residual vertices for its good rows. This applies to every four consecutive vertices in graph 2 and to the paths $3,4,5,6$ and $4,5,6,2$ in graph 3, as checked by enumeration.

Write $a=-u\cdot v$, $b=-p\cdot u$, $c=-v\cdot q$, $s=p\cdot q$, using vertex names for vectors. Both tests count the pair $p,q$ in $C$. Consequently
$$
 2h(b),\,2h(c)\ \ge B+.98(-h(s)).
$$

Suppose $a\ge A=.9785$. Then $\|u+v\|\le\sqrt{2(1-A)}<.21$. If $b,c\ge x\ge.66$, then
$$
 \frac{(x-1/2)^2}{1-A}-1\le s\le 1-\frac{(2x-.21)^2}{2}.
$$
Indeed $(p+q)\cdot(u+v)\le -2(x-1/2)$, giving the lower bound. For the upper bound use $q\cdot u=q\cdot(u+v)-q\cdot v\ge x-.21$ and $\|q-p\|\ge(q-p)\cdot u$.

Start at $x=.66$ from (1). On the resulting positive interval for $s$, the minimum of $-h(s)$ is at one of the endpoints by concavity in $s^2$. Substitute that minimum into both tests. The [rational comparisons](edge.py) raise the common lower bound successively to $.6645$, $.6672$, then $.668$. Yet the spherical triangle with vertices $p,-u,v$ has $p\cdot v\le1/2$. It gives $b\le A/2+\sqrt{3(1-A^2)/4}<.668$, a contradiction. Thus **$a<.9785$**.

This bounds every edge magnitude in graph 2 and the edges $45,56$ in graph 3. The [separate chord certificate](sdp/chord95/README.md) treats edge $23$ of graph 3.
