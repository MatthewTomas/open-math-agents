# Shorter scalar comparison given a stronger input

This variant of [the five-point argument](planar.md) assumes $\cos^2\alpha_i\ge5/12$. The deduction of that stronger bound is separate. The metric constraints, planar compression, positive quadrature, and the final rank argument are unchanged. The stronger bound lets us use only $w_1\ge W(B)$, without the correction factor $C$.

Set $A=\arccos\sqrt{5/12}$ and retain the earlier $H,L$. Then $D(t)=-H'(t)>.574$ for $L-A\le t\le A$. Indeed $u=\cos^2 t$ lies between $5/12$ and $(\sqrt5+\sqrt{21})^2/48<.969$. The log-concave function $2\sqrt{u(1-u)}(2u-1/4)$ exceeds $.574$ at both endpoints $5/12,.969$ by squaring. On $[L,2L]$ we still have $|H'|\le\sqrt3/8$.

For $S<L$, use the elementary triangle-free estimate $\sum w_iw_{i+2}\le1/4$ directly on the weights. Moving all the mass of each nonadjacent positive pair onto the vertex with larger weighted neighborhood leaves a clique eventually, without decreasing the sum. Since $w_i\le1/3$, we have $\sum w_iw_{i+1}\ge1/12$. Thus the edge savings exceed $2z(.574)/12$, more than the chord cost $z(\sqrt3/8)/4$.

For $S\ge L$ consider any chord with actual angle $\beta=B+y$ and positive gain $H(\beta)-H(B)$. We have $L<B<\pi/2$. Indeed $H(L)=0$ and $H$ decreases between $\pi/2$ and $2A$, since $\cos^2(2A)=1/36<1/8$. Also $\cos^2\beta<\cos^2 B$. Otherwise the chord would have crossed $\pi/2$ with both squares at most $1/36$, where $u^2-u/4$ decreases. Positivity then forces $\cos^2 B+\cos^2\beta<1/4$, hence $\cos^2\beta<1/8$ and $\beta>3\pi/8$. For $x=B-L$ the positive gain satisfies
$$
\frac{H(\beta)-H(B)}{y}
= \sin(B+\beta)\frac{\sin y}{y}
(1/4-\cos^2 B-\cos^2\beta)
\le \sin(B+3\pi/8)\sin(B+L)\sin x.
$$
Here $B+\beta<\pi$ follows from $\cos^2\beta<\cos^2 B$.

Apply the arithmetic-geometric mean inequality to $2(1-\cos B)$, $1.16\sin(B+L)$, $1.25\sin(B+3\pi/8)$. Their sum is
$$
2+(-2+1.16\sqrt3/2+1.25\sin(3\pi/8))\cos B
 +(.58+1.25\cos(3\pi/8))\sin B
<2+\sqrt{.161^2+1.059^2}<3.072.
$$
The component bounds follow from $\sqrt3<1.733$, $\sin(3\pi/8)<.924$, $\cos(3\pi/8)<.383$. Therefore
$$
(1-\cos B)\sin(B+L)\sin(B+3\pi/8)
<\frac{(3.072/3)^3}{2.9}<.371<.574\,\frac{3\sqrt3}{8}.
$$
Consequently $H(\beta)-H(B)\le(3/2)(.574)W(B)y$ for every chord. As $y\le e_0+e_1$, $w_0,w_2\le1/3$, and $w_1\ge W(B)$, this gives
$$
2w_0w_2(H(\beta)-H(B))\le .574\,w_1(w_0e_0+w_2e_1).
$$
Summing cyclically, the edge savings strictly dominate this bound whenever any $e_i>0$. In the remaining planar case the same equality obstruction as in [the full proof](planar.md) applies.
