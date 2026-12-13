# A seven-cycle must have a nonzero first Fourier component

Let the 17 base directions and seven unit vectors $x_i$ satisfy the [same base and cross compatibility conditions](README.md). On the seven points suppose only that the incompatibility graph is a seven-cycle in the given order, with all pairwise inner products at most $1/2$. No symmetry of the Gram matrix is required. With $\theta=2\pi/7$ we prove
$$
 \lambda_1=\tfrac17\Big\|\sum_{i=0}^6 e^{\mathrm i i\theta}x_i\Big\|^2>10^{-9}.
$$
The norm is the complex Euclidean norm. This rules out the whole missing-mode case and a neighborhood of it, leaving the general seven-cycle open. The proof uses a [sharper cube certificate](cube75.py) and a second [rational interval check](harmonic.py). The latter has a [short verification log](harmonic.log).

## First constraints on the means

Index modulo seven and put $a_i=-x_i\cdot x_{i+1}$, $b_i=x_i\cdot x_{i+2}$, $c_i=x_i\cdot x_{i+3}$. Write $a,b,c$ for their means and $d=1/2-b$. As in the circulant proof, let $G=XX^T$, $A=X^TX$, $D=\sum_j g_jg_j^T+(4/7)A-(21/5)I$, $h(u)=u^4-u^2/4$. Use
$$
 R=\tfrac{16}7\big(3/4+2\operatorname{avg}_i(h(a_i)+h(b_i)+h(c_i))\big)-3.
$$
The ordered energy argument still gives equation (1) of [the circulant proof](README.md). In particular $R\ge0$.

Every edge satisfies $g=.646<a_i<K=.9841$. Indeed $x_{i+3},x_{i+5}$ and the 17 base points make 19 good rows for the pair $x_i,x_{i+1}$, so the [19-row bound](../../obstructions/strong-bound.md) gives the lower endpoint. The path $x_i,-x_{i+1},x_{i+2}$ has length at least $\pi/3$ on the unit sphere, giving the upper endpoint. Replace $h(a_i)$ by the secant through $g,K$ and discard the nonpositive $h(b_i)$ and $h(c_i)$. This upper bound on $R$ is negative at $a=.76$, so $a>.76$.

Let $f_p$ have entries $e^{\mathrm i p i\theta}/\sqrt7$, and put $\lambda_p=f_p^*Gf_p$, $t_p=\cos(p\theta)$. These are diagonal entries in the Fourier basis, and $\lambda_p=1-2at_p+2bt_{2p}+2ct_{3p}$. As before,
$$
 \lambda_1-t_3\lambda_0+2(t_2-t_3)d=2(t_1-t_3)(a_*-a),\qquad
 a_*=\frac{1+t_2-2t_3}{2(t_1-t_3)}<B=.846011.
$$
Consequently $a<B$, $0\le d<.2$ and
$$
 0\le\lambda_0\le Z=3.39(B-a)-1.5d.
$$
The secant bound at $B$ gives $R<1$. Therefore $\|D\|_F<1.8$ and $\sum_j g_jg_j^T\preceq 6I$.

Assume henceforth $\lambda_1\le10^{-9}$. Since $c=(\lambda_1-1+2at_1-2bt_2)/(2t_3)$, we have
$$
 -.155<c<0,\qquad \lambda_2\le Y=.65-.41a+2.12d.
$$
If $a\ge.835$ and $d\le.01$ then $c<-.14$. These are affine comparisons checked at the box corners.

## Relations between the Fourier coefficients

Use the following centered coefficients for $u=a,b,c$ with $m=1,2,3$ respectively,
$$
 u[k]=\tfrac17\sum_i u_i e^{-\mathrm i k(i+m/2)\theta}.
$$
For $p\ne q\pmod 7$, directly combining the two orders of each edge gives
$$
 f_p^*Gf_q=2\big(-C_{p+q}a[p-q]+C_{2(p+q)}b[p-q]+C_{3(p+q)}c[p-q]\big),\qquad
 C_j=\cos(j\pi/7).
$$

For $k=1,2,3$ take $q=1,-1$ and $p=k+q$. Each left side has modulus at most $\sqrt{7\cdot10^{-9}}$ since $G$ is positive semidefinite with trace seven and $\lambda_{-1}=\lambda_1$. Define $\rho_k,\sigma_k$ by the two equations
$$
 C_{k\pm2}\rho_k-C_{3(k\pm2)}\sigma_k=C_{2(k\pm2)}.
$$
The determinants have absolute values above $.6$ and the coefficients have absolute values at most one. Cramer's rule thus gives, with $\eta=.00014$,
$$
 |a[k]-\rho_k b[k]|\le\eta,\qquad |c[k]-\sigma_k b[k]|\le\eta.
$$
The certificate checks
$$
 |\rho_k|<(.308,1.802,.644)_k,\qquad
 |\sigma_k|<(1.555,.802,.199)_k.
$$
All cosine values here are in the same cubic field as before since $C_j=(-1)^j t_{4j}$.

We have $|b[k]|\le d$ for $k=1,2,3$ by taking Fourier coefficients of the nonnegative sequence $1/2-b_i$. Parseval therefore bounds the two variances by
$$
 V_a=2\sum_{k=1}^3|a[k]|^2\le7.52d^2+.0004,\qquad
 V_c=2\sum_{k=1}^3|c[k]|^2\le6.3d^2+.0004.
$$
For instance the first follows by summing $2(|\rho_k|d+\eta)^2$ and using $d\le.2$ in the error terms.

### A stronger bound from three modes

Write $r=f_2^*Gf_0$, $w=f_2^*Gf_{-2}$. The preceding coefficients give
$$
 \begin{aligned}
 |r|&\ge4.137|b[2]|-.00044,\\
 |w|&\le3.69d+.0006.
 \end{aligned}
$$
Indeed $r=2(-t_1 a[2]+t_2 b[2]+t_3 c[2])$ and $|2(-t_1\rho_2+t_2+t_3\sigma_2)|>4.137$. The error is at most $2(t_1-t_3)\eta$. For $w$, the relation $u[4]=(-1)^m\overline{u[3]}$ gives $w=2\overline{a[3]+b[3]-c[3]}$, with $|2(\rho_3+1-\sigma_3)|<3.69$ and error at most $4\eta$.

The compression of $G$ to frequencies $2,-2$ has largest eigenvalue $\lambda_2+|w|$. The projection of $G f_0$ onto this span has squared norm $2|r|^2$. Applying Cauchy–Schwarz in the $G$ form between $f_0$ and a unit vector along this projection yields
$$
 2|r|^2\le \lambda_0(\lambda_2+|w|).
$$
This holds also when the projection is zero. Set $x=|a[2]|$. Subtracting the midpoint of $[g,K]$ in its Fourier sum gives $x<.17$. Also $x\le(1.802/4.137)|r|+.00034$, so
$$
 2x^2\le .191\cdot 2|r|^2+4(.17)(.00034).
$$
The two remaining frequencies contribute at most $2\sum_{k=1,3}(|\rho_k|d+\eta)^2$. Including also the variance bound from the endpoints of $[g,K]$ gives
$$
 V_a\le V=\min\left\{(K-a)(a-g),\quad 7.52d^2+.0004,\quad
 .191 Z(Y+3.69d+.0006)+1.02d^2+.0004\right\}. \tag{1}
$$

## Upper energy bound

Put $C(a)=K^2+2Ka+3a^2-1/4$. For $x\in[g,K]$ there is an exact expansion
$$
 h(x)=h(a)+h'(a)(x-a)+C(a)(x-a)^2
       -(K-x)(x+K+2a)(x-a)^2.
$$
Here $x+K+2a>3$. By weighted Cauchy–Schwarz,
$$
 \operatorname{avg}_i (K-a_i)(a_i-a)^2
 \ge \frac{(\operatorname{avg}_i (K-a_i)(a_i-a))^2}{K-a}
 =\frac{V_a^2}{K-a}.
$$
Thus $\operatorname{avg} h(a_i)\le h(a)+C(a)V-3V^2/(K-a)$, since $C(a)u-3u^2/(K-a)$ is increasing up to $(K-a)(a-g)$ on this range.

If $a\ge.835$ and $d\le.01$ then $\operatorname{avg} h(c_i)\le h(c)+.25V_c<-.004$. Indeed the quadratic remainder coefficient $c_i^2+2c_ic+3c^2-1/4$ is at most $.155+3(.155)^2<.25$. Put $J=.004$ in this region and zero elsewhere. We obtain
$$
 R\le\tfrac{16}7\left(3/4+2\left(h(a)+C(a)V-3V^2/(K-a)-J\right)\right)-3. \tag{2}
$$

## Lower energy bound

Let $P$ be the orthogonal projection to frequencies $\pm1$, and $P_0$ the projection to constants. For any $z\in[-1,1]^7$ write $\delta=\|Pz\|$. Then
$$
 \sum_i(z_i^2-z_i^4)\ge .048\|z\|^2-.75\|P_0z\|^2-10\delta. \tag{3}
$$
To prove this, set $u=(I-P)z/(1+\sqrt{2/7}\,\delta)$. Since $P$ has diagonal $2/7$, $u$ is in the cube, and $\|z-u\|\le\sqrt3\delta$ by orthogonality and $\|u\|\le\sqrt7$. The derivative of $x^4-.952 x^2$ has absolute value at most $2.1$ on $[-1,1]$. Apply the sharper cube estimate below to $u$ and use $2.1\sqrt{21}<10$ and $\|P_0u\|\le\|P_0z\|$.

The sharper cube estimate is equation (4) of [the circulant proof](README.md) with the mean penalty lowered from one to $.75$. In its proof replace $B_s$ by $.952\,u\cdot v+.75(s\cdot u)(s\cdot v)/7$. The [sharper certificate](cube75.py) uses integer coefficients $3332$ and $375$ to bound $3500N^2 B_s$ from below. The [same 4,015,971 inequalities pass](cube75.log).

Take $z=2Xg_j$ for each base vector. The total projection error satisfies
$$
 \sum_j\|P(2Xg_j)\|\le 2\sqrt{17\cdot6\operatorname{Tr}(X^TPX)}
 =2\sqrt{17\cdot6\cdot2\lambda_1}.
$$
Put $v=(2/7)(.048)$, $w_0=(2/7)(.75)$ and $F=X^TP_0X$. By the weighted energy bound and (3),
$$
 R\ge\tfrac5{12}\|D\|_F^2+
 \left\langle vA-w_0F,\tfrac{21}5 I-\tfrac47 A+D\right\rangle-.003.
$$
Here $.003$ covers $(20/7)\sum_j\|P(2Xg_j)\|$. We have $\operatorname{Tr}(F)=\lambda_0$, $\operatorname{Tr}(F^2)=\lambda_0^2$, and $\langle F,A\rangle\ge\lambda_0^2$ since $A-F$ is positive semidefinite. Also
$$
 \operatorname{Tr}(A^2)\le T=7+14(a^2+V+.275+6.3d^2+.0004)
$$
using $b_i^2\le.25$ and $c^2<.025$. Complete the square in $D$ and drop the nonnegative contributions from the cross term and $(4w_0/7-w_0^2/(4(5/12)))\lambda_0^2$. This gives
$$
 R\ge v(29.4-\tfrac47 T)-.9Z-\frac{v^2T}{4(5/12)}-.003. \tag{4}
$$

## The final two-variable comparison

The [certificate](harmonic.py) verifies that (2) is strictly below (4) on the entire rectangle $[.76,.846011]\times[0,.2]$ where $Z\ge0$. It bounds each subrectangle $[x,y]\times[p,q]$ as follows.

* Use $x,p$ to upper bound $Z$, discarding any box with a negative upper bound. Use $x,q$ to upper bound $Y$.
* In the minimum (1), use $(K-x)(y-g)$ in the first branch. Elsewhere replace $d$ by $q$ and $Z,Y$ by their upper bounds. Denote the resulting upper bound on $V$ by $V'$. Use $y,V',q$ to upper bound $T$.
* In (2), replace $h(a)$ by $h(y)$ and the polynomial in $V$ by $C(y)V'-3(V')^2/(K-x)$. The script checks $C(y)\ge6V'/(K-x)$ to certify monotonicity. Use $J=.004$ only on boxes fully inside its stated region.
* Compare with (4) using the upper bounds on $Z,T$. If the gap is at most $.001$, bisect both coordinates and repeat.

The calculation ends after 19 infeasible boxes and 453 strictly excluded boxes, at depth at most seven. This contradicts the assumption $\lambda_1\le10^{-9}$.
