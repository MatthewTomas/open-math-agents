# Independent review of the branch certificates

*This review was performed by a separate AI agent.*

I found no gap in the [necessary inequalities](README.md) or [integer verifier](exact.py). I verified graphs 1 and 6 twice, once with `python3 exact.py 1 6` and once using a separate recursive traversal and endpoint calculation. The graph labels and initial edge intervals agree with [the graph enumeration](../graphs.log).

| Graph | Leaves | P | R | W | Total inequalities |
|---|---:|---:|---:|---:|---:|
| 1 | 3,244 | 42,442 | 2,741 | 6,102 | 51,285 |
| 6 | 2,114 | 20,903 | 3,612 | 3,030 | 27,545 |

I checked the rounding step independently. Leave out the diagonal and repeat each off-diagonal entry $y_{ij}$ of a base row $n b_j$ times. Inside the cell $|r_i|\le d$, the new sum lies between consecutive multiples of $1/4$. Concentrating mass at the endpoints leaves a single remainder $n(d+r_i)$, so $nQ_i\ge n^2(d^2-r_i^2)$. Outside the cell the required bound follows from $Q_i\ge0$. The reflected tensor test then gives the stated lower bounds $177/1535$ and $303/5495$.

In the second traversal I evaluated both ends of the secant using the exact quartic. On the remaining intervals I evaluated the upper tangent using $-r(z^2-(z-m)^2)$ with $r=D_0^2/4-B^2$ and integer midpoint $m$. Every P, R and W term was scaled separately before adding the two endpoint values for each coordinate. The sum of the larger values and the diagonal constants was strictly negative at every leaf. The upper child comes first and the shared boundary belongs to both children. Both trees ended exactly at the final record.

These results concern two graphs with arbitrary real inner products inside their prescribed intervals. Partial trees and floating-point solver outcomes do not count as exclusions. This is a computer-assisted mathematical review without Lean verification.
