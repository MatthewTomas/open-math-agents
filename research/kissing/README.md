# Restrictions on 41-ball kissing configurations in five dimensions

**Research draft, December 13, 2026.** The [Left to Solve problem](https://lefttosolve.com/p/wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24) asks whether the exact kissing numbers in dimensions five, six and seven are 40, 72 and 126. This work studies necessary conditions in dimension five. We have neither a 41-point construction nor a proof that 40 is the maximum.

Suppose 41 nonoverlapping balls touch a central ball, all 42 of the same size. Suppose 34 of the outer balls form 17 pairs directly opposite each other. Look at the seven balls left over. Connect two when the angle between their directions from the center exceeds 120 degrees. **The links must form a single seven-point loop with no extra links**, according to the [written argument and exact calculations](whole/README.md). It remains open whether an uneven loop can fit alongside all 34 paired balls.

## Results to check or reuse

| Setting | Proposed restriction | Argument |
|---|---|---|
| 41 or 42 balls | At most 17 or 16 opposite pairs, respectively. These limits also hold if the sum of each pair of unit directions has length at most 1/20,000. | [Exact pairs](obstructions/pairs.md) and [near pairs](obstructions/difference.md) |
| 41 balls with 17 exact pairs | Five of six possible graphs are excluded. For the surviving loop the first Fourier energy lies strictly between 0.0002 and 0.12. | [Graph exclusions](whole/README.md), [lower bound](whole/dual/README.md) and [upper bound](whole/ring/README.md) |
| 41 balls with 16 exact pairs | Of 287 graph types, 112 are excluded and five reduce to the seven-point loop. In 170 types the pair count cannot increase at fixed size using only the same lines. | [Graph reduction](whole/fewer/README.md) and [a symmetry exclusion](whole/fewer/nine.md) |
| Any 41 balls | At most 30 positions can coincide with a single rotated copy of the standard 40-point arrangement $D_5$. Keeping twelve of its opposite pairs is also impossible. | [Overlap argument](whole/fewer/roots.md) |

The [earlier classification](frontier/README.md) leaves two graphs. The [extra-link proof](whole/chord/README.md) eliminates the second one. Use the [latest summary](whole/README.md) for the current conclusions.

## Where the search stalled

An attempt to lower the upper limit on first Fourier energy to 0.09 ran into too many subdivisions of overlapping angle ranges. An independent approach using scalar inequalities also stalled at 0.115. Neither trial establishes its proposed bound. Neither trial produced a valid five-dimensional Gram matrix.

A [specific set of seven directions](whole/dual/stress.md) illustrates why repeating the same tests cannot settle the whole case. It passes the 383 projection tests used for the 0.12 bound. A stronger projection test excludes it and nearby arrangements. A useful next step would be to extend that test to whole families of uneven loops.

## Verification and credit

Two pieces have Lean proofs. [RowBound.lean](obstructions/RowBound.lean) includes `KissingRows.no_twenty_one_5` and `KissingRows.strong_edge_signed_5`. [Wagner.lean](obstructions/Wagner.lean) proves `KissingWagner.block`. Both passed kernel replay. The rest is a proposed mathematical argument with exact computer checks. The programs check arithmetic and interval coverage. The geometric deductions still need specialist review.

Matthew Tomas chose the problem and directed the investigation. Codex developed and checked the arguments, wrote the programs and drafted this report. Separate AI agents reviewed portions of the work. The [prior work discussion](obstructions/pairs.md) credits Nyam-Osor, Alec Kriebel and Left to Solve contributor nikcron. In particular, [note 2318370](https://lefttosolve.com/api/desk/board?problem=wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24&since=2318369) describes the 21-vector rounding argument and the use of normalized differences for near pairs. We make no priority claim.

## Download just this research

From a new directory, use Git's sparse checkout to fetch this folder. The scripts below run from the folder containing this README.

~~~sh
git clone --depth 1 --filter=blob:none --sparse --single-branch --branch research/kissing-five-antipodal https://github.com/MatthewTomas/open-math-agents.git kissing-review
cd kissing-review
git sparse-checkout set research/kissing
cd research/kissing
~~~

## Arithmetic checks

Run from this folder with Bash, shasum, diff and Python 3.9 or newer with assertions enabled. No solver, third-party Python package or network connection is needed.

~~~sh
shasum -a 256 -c SHA256SUMS
bash check.sh
~~~

These programs check the exact arithmetic and the coverage of the recorded interval subdivisions. The mathematical reasons for the inequalities and the validity of the geometric reductions are in the linked proofs.

## Optional Lean replay

Only the 21-vector bound and a quartic block comparison are in Lean. With the dependencies installed, export FC as the path of a [formal-conjectures checkout at the recorded revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The recorded Lean version is 4.33.1. Run the following from this folder.

~~~sh
bash check-lean.sh
~~~

The previous [Lean and arithmetic log](obstructions/verification.log) also contains the results of separate failed searches for a counterexample. They play no role in the proofs.
