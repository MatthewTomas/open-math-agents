# Opposite pairs in five-dimensional kissing configurations

**Research draft · 13 December 2026**

A kissing configuration in $\mathbb R^5$ is a set of unit vectors whose distinct members have inner products at most $1/2$. An opposite or antipodal pair has the form $\{x,-x\}$.

**Claim.** A configuration of 41 points contains at most **17** antipodal pairs. A configuration of 42 points contains at most **16**. Thus a 41-point configuration must leave at least seven points unpaired, and a 42-point configuration at least ten.

The [extension to nearly opposite pairs](difference.md) gives the same limits whenever each selected pair satisfies $\|x+y\|\le1/20000$.

The proof below and its three linked sections use real inequalities throughout. Numerical searches play no part in the deduction. This is a proposed proof of two restricted bounds. It leaves open whether either size is possible, as well as the unrestricted [Left to Solve question](https://lefttosolve.com/p/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24). Lean checked two components. The full deduction still needs formal verification and human review.

## What changes in this argument

[Nyam-Osor, version 2, §6](https://aixiv.online/abs/2611.01607) gives caps of 18 and 17 respectively, using the classical antipodal bound. [Kriebel's research notebook](https://aleckriebel.github.io/Math/research/kissing-number-5/) describes the five-cycle obstruction at 18 pairs and a quartic estimate on one face of its metric constraints. The [Left to Solve discussion](https://lefttosolve.com/api/desk/board?problem=wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24&since=2317851) includes a 21-vector moment and rounding argument by @nikcron in note 2318370.

We use a reflected fourth-degree tensor and a separate rounding estimate in every compatible row. These give a strong lower bound for the size of a single exceptional inner product. For the five-cycle we choose unequal weights by integrating on a circle. For eight remaining points we bound the energy of a graph made from an eight-cycle and the four edges joining opposite vertices. Each estimate uses the actual vectors, with no discretization or assumption of symmetry beyond the specified pairs.

## 1. Two tools from one polynomial

Write $h(t)=t^4-t^2/4$. Call two vectors compatible if their **absolute** inner product is at most $1/2$. There are two consequences of the [tensor and rounding calculation](strong-bound.md).

1. For unit vectors $u_i$ and real weights $b_i$,
   $$
   \sum_{i,j} b_i b_j h(u_i\cdot u_j)\ \ge\ \frac{(\sum_i b_i)^2}{28}.
   $$
   This follows from the explicit Gram representation in that calculation by keeping the constant component. The diagonal entry is $3/4$. For compatible vectors the entry is nonpositive.
2. Among 21 unit vectors, if every pair except possibly one is compatible, the exceptional pair has
   $$
   y=(u_i\cdot u_j)^2,\qquad 2y(y-1/4)\ge429/3070.
   $$
   In particular $y>0.41739$ and $|u_i\cdot u_j|>0.646$. This rules out 21 pairwise compatible vectors outright.

Take one representative from each of $m$ selected antipodal pairs. Every representative is compatible with all remaining points and the other representatives, by applying the original one-sided condition to both signs. Call the $m$ representatives the base. Form a graph on the remaining points, joining $x,y$ whenever $x\cdot y<-1/2$. Every nonedge is compatible.

The graph has no triangle, since three vectors on a triangle would have a sum with negative squared length. An independent set has size at most $20-m$ by tool 2. Thus every neighborhood also has size at most $20-m$.

Give each representative weight one and the remaining points weights $(21-m)w_i$, where $w_i\ge0$ and $\sum w_i=1$. By tool 1, dropping all off-diagonal terms involving a representative,
$$
 \frac{63}{4}=\frac{21^2}{28}
 \le \frac{3m}{4}+(21-m)^2 E,\qquad
 E=\sum_{i,j} w_iw_j h(x_i\cdot x_j).
$$
Thus every choice of probability weights must have
$$
 E\ge \frac{3}{4(21-m)}. \tag{1}
$$
Equality requires every dropped term of positive weight to vanish.

## 2. Five points after 18 pairs

Suppose we can select 18 pairs from 41 points. On the remaining five points the maximum degree is two. If a vertex had three nonneighbors, two of them would be nonadjacent by triangle-freeness, giving an independent triple with that vertex. Thus every degree is two, forcing a five-cycle.

Index the vertices modulo five in cycle order. For any edge $i,i+1$, vertex $i+3$ is adjacent to neither endpoint. The 18 representatives, those endpoints and this third point give exactly the 21 vectors of tool 2. It follows that **every cycle edge** satisfies $x_i\cdot x_{i+1}<-0.646$.

The [five-point inequality](planar.md) applies since $0.646^2>8/25$. It constructs positive weights with $E\le1/4$. The construction uses the triangle inequalities to choose five lines on a circle whose weighted polynomial averages can be computed exactly. It then compares the actual ten pairs to those planar lines. Equality forces all five points to lie on distinct lines in a plane.

By (1) equality is necessary. Every base vector must therefore have inner product in $\{0,\pm 1/2\}$ with every one of those five points. A nonzero planar projection can be perpendicular to at most one line and have absolute inner product $1/2$ on at most two lines. All 18 base vectors would be perpendicular to the plane. Their Gram matrix would have rank at most three, impossible since its squared Frobenius norm is at least $18^2/3$ by Cauchy–Schwarz, and at most $18+18\cdot17/4$ by compatibility. This proves the first claim.

## 3. Eight points after 17 pairs

Suppose we can select 17 pairs from 42 points. The remaining graph has eight vertices and maximum degree three. If a vertex $x$ has degree at most two, discard its neighbors and include $-x$. If $-x$ was present then it was among the discarded neighbors. The resulting configuration has at least 41 points, since the new point is compatible with all retained points other than $x$. We can retain 18 pairs and discard any surplus points to leave exactly 41, contradicting section 2. Every vertex must therefore have degree three.

Here is the full graph classification in this case. Fix a vertex $v$ and its three independent neighbors. The other four vertices induce exactly three edges, since six of their twelve incident edge ends go to the neighbors of $v$. A triangle is impossible. A star would give four independent vertices consisting of its leaves and $v$. The four vertices must form a path $p,q,r,s$ in this order. Each neighbor of $v$ connects to two nonconsecutive vertices of the path. The choices are $pr,ps,qs$. Vertex $r$ needs one outside neighbor and so does $q$, forcing one copy of each choice. Label $v=0$ and $p,q,r,s=3,2,6,5$ respectively. Label the neighbors of types $pr,ps,qs$ by $7,4,1$. The edges are precisely
$$
 i\sim i+1,\qquad i\sim i+4 \qquad (\bmod\ 8).
$$

For each cycle edge $i,i+1$, vertices $i+3,i+6$ are nonadjacent and are adjacent to neither endpoint. Joining these four vertices to the 17 representatives again gives tool 2. Set $a_i=-x_i\cdot x_{i+1}$. Then $a_i>0.646$, and the upper bound
$$
 a_i\le \cos(\pi/3-\arccos(0.646))<0.9841
$$
follows by the triangle inequality along $x_i,-x_{i+1},x_{i+2}$, whose endpoints are at least $\pi/3$ apart.

The [eight-point inequality](wagner.md) now gives $\sum_{\{i,j\}\text{ edge}} h(x_i\cdot x_j)<3$. With uniform weights $1/8$, the diagonal contributes $8(3/4)$ before division by 64, while the nonedges contribute at most zero. Thus $E<(6+2\cdot3)/64=3/16$, contradicting (1) for $m=17$. This proves the second claim.

## Scope and checks

The proof needs no assumption that an extremal configuration has any opposite pairs. It says what must hold **if** a configuration of one of the stated sizes exists. None of its bounds eliminate 41 points with 17 pairs or fewer, or 42 points with 16 pairs or fewer.

Matthew Tomas selected the research direction. Codex developed and checked the arguments with separate agent reviews. See the [review of the five-point deduction](independent-review.md), [alternative scalar comparison](stronger-input.md), [exact arithmetic for the moment calculation](../moment-audit/README.md) and [checks for the five-point comparison](verify_scalars.log). This draft makes no priority claim.

### Formal verification

* [RowBound.lean](RowBound.lean) proves the 21-vector estimate directly from the real coordinates and unit-length hypotheses. In particular, its signed exceptional-pair theorem proves the strict $-0.646$ threshold. It includes both positive Gram representations.
* [Wagner.lean](Wagner.lean) proves the quartic block comparison on the larger interval $[0.6458,0.98412]$ used in the [first robustness argument](near-pairs.md). The bound uses $0.707107$ in place of $1/\sqrt{2}$ on the more demanding side. Since $s+t\le1$, this implies the comparison needed for the spectral sum. The original numerical table with a different multiplier was checked independently using rational arithmetic.
* Neither file contains the entire geometric argument. In particular, the five-cycle comparison, graph reduction, and extension to nearly opposite pairs are written proofs. The [verification log](verification.log) includes separate Lean kernel replay for both files and the arithmetic tests. See the package README for the checker commands.

See also the [extended review](../moment-audit/audit-near.md), [exact graph enumeration](verify_graphs.log), and [seven-point obstruction to continuing this method](../frontier/README.md).
