# Two tests for an uneven seven-cycle

The [upper bound verifier](../ring/verify.py) uses the following inequalities. The first improves the edge bonus in the [fourth-moment argument](../cycle/mixed.md). The second uses the fact that seven directions in five dimensions satisfy at least two independent linear relations. Neither requires exact symmetry of the angles.

## The M rows

Use nonnegative weights $t_i$ of sum four. Let $u_e\ge0$ have total $U$, with the sum of incident weights at most $t_i$ for each vertex. Thus $U\le2$. Write $R=t^THt-3$, $h(x)=x^4-x^2/4$, $H_{ij}=h(G_{ij})$. For an edge $ij$ put $x=G_{ij}$, $r=2+2x$ and $p=t_i+t_j$. Choose a parameter $3/8\le y<1/2$ separately for each edge and set
$$
 b=2-2/y+1/(4y^3),\qquad c=2y+3/(4y)-5/2 .
$$
Only the finitely many parameter values in [the checker](../ring/envelope.py) are needed. It checks $0<c\le1/4$, $b\ge c$ and $1/(2y^2)\ge2-b$ at each one. We can also choose zero as the whole contribution of any edge.

For $z_1,z_2\in[-1,1]$ and $s=|z_1+z_2|/2$ we have
$$
 \frac{z_1^2(1-z_1^2)+z_2^2(1-z_2^2)}8\ge c s^2-b s^4.
$$
At fixed $s$ the left side is concave in $(z_1-z_2)^2$ so it suffices to check two endpoints. Equal entries give $(s^2-s^4)/4$, sufficient by $c\le1/4$ and $b\ge c$. At the other endpoint one entry has absolute value one. The excess factors exactly as
$$
 s(s-y)^2\left((b-2)s+1/(2y^2)\right)\ge0.
$$

Use $z_1=2g\cdot x_i,z_2=2g\cdot x_j$ on each base row $g$. The unrestricted argument in [the edge-sum proof](../cycle/mixed.md) now uses $cs^2-bs^4$ in place of $cs^2-s^4$. This equals $c^2/(4b)-b(s^2-c/(2b))^2$. On the two edge endpoints the squared projection is $r^2/4$. In the two completions of squares use the actual bound $\|\sum u_e A_e\|^2\le U\sum u_e\|A_e\|^2$. This gives $R\ge\sum_e u_e\Phi_e$ with
$$
 \Phi_e=4.2cr-1.8br^2-c^2/b+pb(r^2/4-c/(2b))^2
 -U\left(.48r^2(c-2br/3)^2+\tfrac2{21}b^2r^4\right).
$$
For fixed parameters this is concave on $0\le r\le1$. The second derivative of $r^2(c-2br/3)^2$ is at least $-c^2$ by completing a square. The second derivative of $(r^2/4-c/(2b))^2$ is at most $3/4$. Hence the second derivative of $\Phi_e$ is at most $-3.6b+.96c^2+3b<0$, checked exactly.

The checker uses the zero contribution below edge magnitude $.74$, then intervals of width $.005$ up to one. At each knot use the smaller of the two adjoining bounds, rounding down the constant, the coefficient of $p$ and the coefficient of $U$ separately. The linear interpolation between these knot values is a lower bound throughout by concavity for the common parameter of that segment. Write $P$ for this piecewise linear bound. Its endpoint evaluations may be rounded down again.

On a box $l\le x\le h_0$ let $L$ denote the secant upper bound on $h(x)$. For $u_e>0$ take $v=\lfloor1000(2t_it_j/u_e)\rfloor/1000$. Seek an affine function $J$ under $P+v(L-h)$, starting with the line between the endpoint values of $P$, rounding its slope down and lowering its intercept until every intervening knot passes. This works throughout since the right side is concave on each segment. Now
$$
 2t_it_j h-u_e\Phi_e\ \le\ 2t_it_j L-u_e J,
$$
as $u_ev\le 2t_it_j$. This is why the code can use the extra term involving the secant even where $J$ exceeds $P$. The integers for the endpoint bonus use units of $1/(179200\cdot10^{36}\cdot1000)$ and the variable is $10^9x$. The [row builder](../ring/parameter.py) checks the weights and adds all terms after multiplication by a common positive factor. It only needs the case with the edge weights supplied to the checker.

## The K rows

For any real diagonal matrix $S$, $SGS$ has a kernel of dimension at least two. Choose any $r\ge0$ and any real matrix $V$ with seven rows. Let $Y=rI+VV^T$. On two orthonormal vectors from the kernel, $SGS-Y$ has images of norm at least $r$. Extending them to an orthonormal basis gives
$$
 \|SGS-Y\|_F^2-2r^2\ge0.
$$
The diagonal terms are fixed. Off the diagonal replace $x^2$ by its secant $(l+h_0)x-lh_0$ in each squared error. The resulting affine expression is still nonnegative. The [integer verifier](../ring/weighted.py) uses denominators $100,10^9,10^4$ for $S,r,V$ respectively. For older two-entry records it takes $S=I$. When a slope is rounded down, its discarded part multiplied by the upper endpoint is added to the intercept, which is finally rounded up. The numerical routines for proposing matrices are never needed in verification.
