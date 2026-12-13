# Independent check of the seven-point arguments

*This review was performed by a separate AI agent.*

I found no gap in the [example](../README.md) or the [circulant exclusion](README.md). I reran `graphs.py`, `cycle.py` and `certificate.py`. All passed. This review covers the mathematics and Python arithmetic. It does not certify the arguments in Lean.

* **Example.** Division by the negative denominator in the formula for $c$ reverses the numerator bounds. All five nonzero eigenvalues have positive lower bounds. Convexity and cyclic averaging give the uniform minimum, bounded below by $17021159/87500000>3/16$. Thus this residual-only energy test fails even after optimizing the weights.
* **Fourier signs.** In the identity controlling $a$, both $-t_3$ and $t_2-t_3$ are positive. The inequality $2ct_3>-.2t_3$ gives $c<-.1$ since $t_3<0$. Modes $2,3,4,5$ are positive. Rank at most five then forces the conjugate modes $1,6$ to vanish together.
* **Cube certificate.** The mean restriction is valid after global negation. Fixing five coordinates, or four with the mean equation active, covers all vertices by the indicated independence of columns. The determinant signs, cubic reductions and outward rounding are consistent. As an extra numerical check, I solved directly in signed coordinates with fixed entries in $\{-1,0,1\}$. The 2,955 nonzero vertex occurrences across all 128 sign patterns matched the script to six decimal places. The exact certificate checks 4,015,971 mixed inequalities. The coefficient $5250=6\cdot875$ accounts for the six pairs. Four independent draws average the coordinate products to the fourth powers of the means, and each pair averages to the same bilinear form.
* **Base contribution.** Substituting $z=2Xg$ scales the quartic deficit by 16 and the squared norms by 4, giving the multiplier $(8/7)(4/16)=2/7$. The projection trace equals $\lambda_0$. Completing the square gives lower intercept $4506924/19140625>.235$, with penalty less than $5L$. This contradicts the upper bound $.23-7L$.

The exclusion requires a circulant Gram matrix. A seven-cycle as an incompatibility graph alone does not imply that symmetry.
