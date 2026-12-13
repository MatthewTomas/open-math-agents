# Weights on the exceptional rows

This strengthens the estimates in [the four-point argument](edge.md). With 19 good directions among 21 unit vectors in five dimensions, the exceptional pair has absolute inner product **greater than .66173**. In the four-point setting of that argument, the middle edge has magnitude **less than .9775**. The [scalar checks](optimized.py) use exact fractions and give [this log](optimized.log). The argument is a written proof with finite calculations.

## A row inequality for all 21 directions

Retain $r_i=\sum_j(x_i\cdot x_j)^2-33/8$ and the notation of the [original row calculation](../obstructions/strong-bound.md). Let $p,u$ be the two exceptional indices and let
$$
 h(s)=s^4-s^2/4,\qquad y=(x_p\cdot x_u)^2,\qquad R=2y(y-1/4).
$$
For every index $i$ let $Q_i$ sum $-h(x_i\cdot x_j)$ over all pairs incident to $i$ except the diagonal and the exceptional pair. All summands are nonnegative. Fix
$$
 k=1/12,\qquad \lambda=.00366,\qquad
 a=1-2k^2=71/72,\qquad b=2(1-2k)=5/3,\qquad A(w)=a+bw-w^2.
$$

Use arbitrary real weights $w_i$ on **all** indices and put $S=\sum_iw_i$. Relative to equation (4) of the original proof, the exceptional pair now contributes $-R(w_p+w_u+w_pw_u)$ on the right. Indeed for each exceptional $i$ the inner product $\langle v,a_i\rangle$ is $(5/6)r_i+Q_i-R/2$, accounting for the linear terms, and the exceptional Gram entry is $R/2$, accounting for the product. Keep the constant coordinate of the norm as in [the earlier refinement](edge.md), using
$$
 (7/4-S)^2/28\ge 7\lambda/4-7\lambda^2-\lambda S.
$$
For a compatible pair the difference $2(1+w_i)(1+w_j)-A(w_i)-A(w_j)$ equals $(w_i+w_j+2k)^2$. Hence
$$
 R\ge -7/64+7\lambda/4-7\lambda^2
 +\sum_i \big[(br_i-\lambda)w_i-\tfrac34 w_i^2+A(w_i)Q_i\big]
 -R(w_p+w_u+w_pw_u). \tag{1}
$$

## The 19 good rows

Set $t=5/36$. On a good row omit the index and let $z$ be $10r/9$ clipped to $[-t,t]$. Put
$$
 q=.81(t^2-z^2),\qquad w=\frac{(3/4)z+(1-2k)q-\lambda/2}{3/4+q}.
$$
The row rounding inequality gives $q\le Q$. Since $q\le1/64$, $|w|<.17$ and $A(w)>0$. At either clipping endpoint $w$ has the sign of $z$, so $brw\ge(3/2)zw$ in all cases. The row in (1) therefore contributes at least
$$
 aq+\frac{((3/4)z+(1-2k)q-\lambda/2)^2}{3/4+q}
 \ \ge\ C=\tfrac34(t-2\lambda/3)^2. \tag{2}
$$
To verify the last comparison, multiply the difference by $3/4+q$. The result factors as $(t-z)G(z)$ with
$$
 G(z)=\tfrac{10635819073}{1200000000000}+.184675914438z+.859359375z^2-1.1026125z^3.
$$
At $x=-1/11$, $G(x)>.000005$ and $|G'(x)|<.0011$. The exact coefficient of $(z-x)^2$ after subtracting the tangent is $.859359375-1.1026125(z+2x)>.9$ on $[-t,t]$. Completing a square proves $G(z)>0$.

With both exceptional weights zero, (1) gives
$$
 R\ge B+a(Q_p+Q_u),\qquad
 B=19C-7/64+7\lambda/4-7\lambda^2
   =\frac{5475836099}{33750000000}>2h(.66033). \tag{3}
$$
In particular $R>0$ and $y>.435$.

## Rounding each exceptional row

Since $R>0$, use $-Rw_pw_u\ge-(R/2)(w_p^2+w_u^2)$ in (1). We now choose the exceptional weights independently. For either exceptional row choose one specified good neighbor with squared inner product $z$ and put $q=z(1/4-z)$. Alternatively choose no specified neighbor and put $z=q=0$. Write $Q'=Q_i-q$. Rounding each remaining compatible squared inner product to the nearer of $0,1/4$ changes its value by at most eight times its deficit, by $\min(s,1/4-s)\le8s(1/4-s)$. Thus
$$
 r_i=y-3/8+z+n/4+e,\qquad n\in\mathbb Z,\qquad |e|\le8Q'.
$$
Here the diagonal contributes one, and $1-33/8=-3/8-11/4$.

For $0\le w\le.055$ choose $w_i$ of magnitude $w$ with sign matching $b(z+q)-\delta(y)+bn/4$, where
$$
 \delta(y)=2y(y-1/4)+\lambda-b(y-3/8).
$$
The sign at zero can be chosen either way. Because $A(w_i)\ge8b|w_i|$, the $Q'$ contribution covers the rounding error. Thus this row adds to $B$ at least
$$
 aq+w\operatorname{dist}\big(b(z+q)-\delta(y),\tfrac5{12}\mathbb Z\big)
   -(3/4+R/2+q)w^2. \tag{4}
$$
This replaces the corresponding $aQ_i$ in (3).

If $y>.44$, the claimed pair bound follows immediately. Otherwise $.435<y\le.44$ and $.062<\delta(y)<5/24$, since $\delta$ decreases on this interval. Take no specified neighbor on either row and $w=.038$. The quadratic coefficient in (4) is below $.834$, so each adds at least
$$
 P=.038(.062)-.834(.038)^2=143963/125000000.
$$
Then $R\ge B+2P>2h(.66173)$, proving the first assertion.

## Four consecutive points

Use the paths $p,u,v,q$ in the last section of [the four-point proof](edge.md). In this section $q$ denotes a vertex. Suppose $-u\cdot v\ge T=.9775$. Reverse the order if necessary so that $x=-p\cdot u\le -v\cdot q$, and put $s=p\cdot q$. The two outside edges admit 19-good-row tests with the opposite endpoint among the good rows. We have
$$
 .66173<x\le T/2+\sqrt{3(1-T^2)/4}<.6715.
$$
The upper bound follows from the triangle $p,-u,v$ with $p\cdot v\le1/2$. As $\|u+v\|<.213$, the two vector inequalities in the earlier proof give
$$
 L(x)=\frac{(x-1/2)^2}{1-T}-1\le s\le U(x)=1-\frac{(2x-.213)^2}2.
$$
These endpoints lie in $(0,1/2)$. In the test for $p,u$, use (4) on $u$ with no specified neighbor and $w=.035$. This gives a contribution above $.001$, since $\delta(x^2)\ge\delta(.6715^2)$ and $3/4+h(x)<.841$.

On $p$ use the specified neighbor $q$, with squared inner product $s^2$ and deficit $-h(s)$. Split $[.66173,.6715]$ into 100 equal closed intervals. For each such interval $[l,r]$, the monotonicity of $L,U$ gives $L(l)\le s\le U(l)$. The deficit lies between $Q=\min(-h(L(l)),-h(U(l)))$ and $1/64$ by concavity in $s^2$. Thus the argument of the distance function in (4) is bounded below and above by
$$
 d_-=b(L(l)^2+Q)-\delta(l^2),\qquad
 d_+=b(U(l)^2+1/64)-\delta(r^2).
$$
Here $\delta$ decreases throughout the indicated range. The distance is therefore at least $d=\max(0,\min(d_-,5/12-d_+))$, and the quadratic coefficient in (4) is below $.86$. On all 100 intervals the [exact arithmetic check](optimized.py) gives
$$
 2h(r)+.0003 < B+.001+aQ+\max_{w\in\{0,.035,.055\}}(wd-.86w^2)
 \le R=2h(x)\le 2h(r),
$$
a contradiction. This proves the central edge bound under the same graph assumptions as the earlier four-point argument.
