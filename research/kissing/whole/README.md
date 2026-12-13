# One loop survives the 17-pair tests

In five dimensions, suppose 41 equal balls touch a central ball without overlapping. If 34 form 17 directly opposite pairs, look at the other seven. Draw a link between two when the angle at the center exceeds 120 degrees. **The links must form one loop through all seven points, with no extra links.** This describes who is linked to whom. Their angles can vary, and they need not lie in a plane.

The proposed proof uses all 34 paired balls. For a pair it suffices to store one unit direction $g$. Its opposite forces $|g\cdot x|\le1/2$ for every other direction $x$ outside that pair. Summing the resulting constraints over all 17 pairs rules out configurations that pass tests on the seven points alone.

## What the checks establish

| Part of the argument | Terminal boxes | Inequalities |
|---|---:|---:|
| [First four excluded graphs](../frontier/README.md) | 48,087 | 590,112 |
| [Loop with an extra link, first range](../frontier/sdp/chord95/README.md) | 10,852 | 134,603 |
| [Loop with an extra link, remaining range](chord/README.md) | 40,414 | 459,012 |
| Five full exclusions out of six | 99,353 | 1,183,727 |
| [Part of the last loop with high first Fourier energy](ring/README.md) | 22,268 | 192,359 |

Every box represents intervals of real numbers. The computer checks that the intervals cover the stated cases and that the supplied arithmetic proves a contradiction on each one. The geometric reasons the inequalities must hold are written arguments. A second program also checked the 40,414-box tree.

For the plain loop, imagine numbering the seven positions around a clock face. Weight the seven unit directions by the horizontal positions of their clock marks and add them. Do that again with the vertical positions. The sum of the two squared lengths divided by seven is a measure of imbalance called the first Fourier energy. It captures one aspect of the shape. A possible arrangement must satisfy
$$
 1/5000 < \lambda_1 = \frac17\left\|\sum_{j=0}^6 e^{2\pi \mathrm i j/7}x_j\right\|^2 < 3/25.
$$
See the [lower bound](dual/README.md), [upper bound](ring/README.md), and [edge and rank calculations](dual/envelope.md). [Exact cyclic symmetry was excluded separately](../frontier/circulant/README.md).

There is a concrete obstacle to just repeating the upper-bound tests. [Seven explicit directions](dual/stress.md) have first Fourier energy between .005 and .00501. They pass all 383 projection tests from that tree in every cyclic order and reversal. A stronger test using all 17 pairs excludes them, including perturbations of every pairwise inner product by up to .00029. It leaves other shapes in the interval open.

## Fewer pairs

[The nine-point classification](fewer/README.md) starts from 287 graph types when 41 balls include 16 pairs. It rules out 112 types, including 15 by the new extra-link result. Five more would require an example of the unresolved seven-point loop after moving some balls to opposite positions. The other 170 cannot gain a pair while keeping 41 balls on their existing lines through the center. A [repeating arrangement](fewer/nine.md) of the nine points is excluded if some ordering preserves all pairwise inner products when each label shifts forward by one place.

A [separate result](fewer/roots.md) concerns the standard 40-point arrangement called $D_5$. Keeping any twelve of its original opposite pairs rules out 41 balls even with every other position free. Even without keeping the pairs, any proposed 41-ball configuration can occupy at most 30 of the 40 positions in any one rotated copy. Thus moving just a few balls from that arrangement cannot produce a counterexample.

## Limits and verification

The general seven-point loop, configurations with fewer opposite pairs, and the upper bounds in six and seven dimensions remain open in this work. The [Left to Solve statement](https://lefttosolve.com/p/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24) requires exact answers in all three dimensions. These results do not establish a new unrestricted kissing number. They have not been fully formalized in Lean or reviewed by a subject specialist.

Run the two commands below from this directory with Python 3.9 or newer, assertions enabled, Bash and shasum. The [new checks](verification-final.log) include the smaller-pair computations. No numerical solver is needed for replay.

~~~sh
bash ../frontier/verify.sh
bash verify.sh
~~~
