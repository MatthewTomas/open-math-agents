# No circulant seven-point remainder can accompany 17 opposite pairs

**Claim.** In $\mathbb R^5$, let $g_1,\ldots,g_{17}$ be unit vectors with absolute inner products at most $1/2$ between distinct indices. There cannot be seven additional unit vectors $x_i$ with all $|g_j\cdot x_i|\le1/2$ whose Gram matrix is circulant with first row
$$
(1,-a,b,c,c,b,-a),\qquad a>1/2,\qquad |b|,|c|\le1/2.
$$
In particular the [example with $a=.84$](../README.md) cannot extend to a 41-point kissing configuration. Any circulant seven-point remainder for 17 opposite pairs would have this form after permuting the indices. Indeed the [graph reduction](../README.md) gives minimum degree two and maximum degree three, while a circulant graph on seven vertices has even degree. A single pair of opposite steps modulo seven generates a seven-cycle.

The obstruction uses one missing Fourier mode and a bound for vectors in a cube. All finite decimals are rational. The [certificate](certificate.py) verifies the finite comparisons with integer and rational arithmetic. Run `python3 certificate.py` for the [recorded output](certificate.log).

## Energy and the missing mode

Use $h(u)=u^4-u^2/4$, write $X$ for the matrix with rows $x_i^T$, and put
$$
 A=X^TX,\quad D=\sum_jg_jg_j^T+\tfrac47 A-\tfrac{21}5 I,
 \qquad R=\tfrac{16}7\big(3/4+2h(a)+2h(b)+2h(c)\big)-3.
$$
Give the base directions weight one and the seven remaining points weight $4/7$ each. The [positive kernels](../../obstructions/strong-bound.md) give a lower bound $21^2/28+(5/12)\|D\|_F^2$ on the ordered weighted $h$ sum. The base diagonal contributes $17(3/4)$, other base terms are nonpositive, and the remaining seven points alone contribute $R+3$. Thus
$$
 R\ge\tfrac5{12}\|D\|_F^2+\tfrac87\sum_j\sum_i
   (g_j\cdot x_i)^2(1/4-(g_j\cdot x_i)^2). \tag{1}
$$
In particular $R\ge0$, and $h(b),h(c)\le0$ force $a>.81$.

Put $\theta=2\pi/7$, $t_j=\cos(j\theta)$. The eigenvalues of $XX^T$ are
$$
 \lambda_j=1-2at_j+2bt_{2j}+2ct_{3j},\qquad 0\le j\le6.
$$
In particular $\lambda_0\ge0$ gives $c\ge a-b-1/2>-.19$. Write $a_*=(1+t_2-2t_3)/(2(t_1-t_3))$ and $L=.846011-a$. The identity
$$
 \lambda_1-t_3\lambda_0+2(t_2-t_3)(1/2-b)=2(t_1-t_3)(a_*-a)
$$
has three nonnegative terms on the left. Since $a_*<.846011$, this gives
$$
 L>0,\qquad \lambda_0<3.39L,\qquad b>.4.
$$
For the last two bounds use $2(t_1-t_3)/(-t_3)<3.39$ and $(t_1-t_3)(.846011-.81)/(t_2-t_3)<.1$. Next $2ct_3\ge2at_1-1-2bt_2>-.2t_3$, so $c<-.1$. These bounds also give $\lambda_2,\lambda_3>0$, by $t_1\in(.623,.624)$, $t_2\in(-.223,-.222)$, $t_3\in(-.901,-.9009)$. The two conjugate pairs already account for four positive eigenvalues. As the rank is at most five, $\lambda_1=\lambda_6=0$. In particular,
$$
 \sum_{i=0}^6 e^{\mathrm i i\theta} x_i=0. \tag{2}
$$

Using the bounds above,
$$
 \operatorname{Tr}(A^2)=7+14(a^2+b^2+c^2)<21.1,\qquad R<.23-7L. \tag{3}
$$
Indeed $h(c)\le h(.1)$, $h(b)\le0$, $\tfrac{32}7 h'(a)>7$ on $[.81,.846011]$, and $\tfrac{16}7(3/4+2h(.846011)+2h(.1))-3<.23$.

## A cube inequality

For $z\in[-1,1]^7$ with $\sum_i e^{\mathrm i i\theta}z_i=0$, let $P_0$ be projection onto the constant vectors. We claim
$$
 \sum_i(z_i^2-z_i^4)\ge .048\|z\|^2-\|P_0z\|^2. \tag{4}
$$
Here $\|P_0z\|^2=(\sum z_i)^2/7$. This finite inequality differs from the [earlier cube estimate](../../moment-audit/seven.md) by allowing a nonzero mean and charging a penalty for it.

By changing all signs, suppose $\sum z_i\ge0$. In an orthant with fixed signs $s_i$ write $z_i=s_i u_i$, $0\le u_i\le1$. The Fourier constraint gives two linear equations with columns
$$
 s_i(2\cos(i\theta),\ \sin(i\theta)/\sin\theta).
$$
The mean condition is $s\cdot u\ge0$. Define $B_s(u,v)=.952\,u\cdot v+(s\cdot u)(s\cdot v)/7$. At each ordered quadruple of vertices of the resulting polytope, the certificate verifies
$$
 6\sum_i u_i^1u_i^2u_i^3u_i^4
 \ \le\ \sum_{j<k}B_s(u^j,u^k). \tag{5}
$$
If any vertex is zero this is automatic. Taking four independent draws from a convex combination of vertices and averaging (5) gives $\sum u_i^4\le B_s(u,u)$ at its barycenter. This is exactly (4).

Here is how the finite verification covers the whole polytope.

* Cyclic shifts and reversal reduce all sign patterns to 18 representatives. If the mean is positive at a vertex then at least five coordinates are fixed at zero or one. If the mean is zero, at least four are fixed. Every pair of the Fourier columns is independent because seven is odd. After adjoining the mean equation, every triple of columns is independent because a line meets a circle at most twice. Hence the script can enumerate the vertices by fixing five or four coordinates and solving for the others by Cramer's rule. It omits fixed coordinates all zero, which force the origin.
* Put $r=2\cos\theta$. Both Fourier rows satisfy $v_{i+1}=rv_i-v_{i-1}$. The seventh-root sum gives $r^3+r^2-2r-1=0$. Since $r>1$ and the cubic increases there, the script brackets $r$ between consecutive multiples of $10^{-18}$. Arithmetic on the reduced polynomials is exact. The script uses intervals to certify signs, and fails on any unresolved comparison.
* Let $N=10^{10}$. For each feasible nonzero vertex the script stores lower and upper integer bounds for $Nu_i$ and a nonnegative lower bound for $N(s\cdot u)$. Thus the integer $T$ formed with coefficients $833,125$ bounds $875N^2B_s$ from below. The products in (5) use upper bounds. Sorting indices suffices because both sides are symmetric in the four vertices. Repeated enclosures of one vertex are harmless. The script verifies 4,015,971 mixed inequalities.

## The base directions force too much loss

Apply (4) to $z=2Xg_j$ using (2). Put
$$
 S=\sum_j\|Xg_j\|^2,\qquad U=\sum_j\|P_0Xg_j\|^2,\qquad v=\tfrac27(.048).
$$
By (1),
$$
 R\ge\tfrac5{12}\|D\|_F^2+vS-\tfrac27 U. \tag{6}
$$
Since $R<.23$, (1) gives $\|D\|_F<.8$ and $\sum_jg_jg_j^T\preceq5I$. Consequently
$$
 U\le5\operatorname{Tr}(X^TP_0X)=5\lambda_0<5(3.39)L,\qquad
 S=29.4-\tfrac47\operatorname{Tr}(A^2)+\langle D,A\rangle .
$$
Complete the square in $D$ in (6) and use (3) to obtain
$$
 R>v(29.4-\tfrac47(21.1))-\frac{v^2(21.1)}{4(5/12)}-5L
  >.235-5L.
$$
This contradicts $R<.23-7L$ because $L>0$.
