# Twelve fixed pairs in the five-dimensional root configuration

**Claim.** A five-dimensional kissing configuration containing twelve antipodal pairs of a single orthogonal copy of $D_5$ has at most 40 points. The other points may be arbitrary real vectors. The last section also bounds the overlap of a hypothetical 41-point code with any such copy by **30 individual roots**, counting both signs.

Scale every point to norm $\sqrt2$. Distinct points now have inner product at most one. In this normalization the roots are the 40 vectors $\pm e_i\pm e_j$ for $0\le i<j<5$. A root line consists of a root and its negative. Let $S$ denote the root lines on which at least one orientation is missing from the code. By hypothesis $|S|\le8$. Call a root blocked by a point $x$ if their inner product is greater than one. A blocked root is absent unless it equals $x$. We will count the nonroots against the absent roots, keeping the two orientations separate.

## Every nonroot blocks a star or triangle

Write the absolute coordinates of a nonroot $x$ as $a\ge b\ge c\ge d\ge e\ge0$. If $a>1$, then each of the four coordinate pairs incident to the largest coordinate has sum of magnitudes greater than one. Choose the signs of both coordinates to agree with $x$, either sign at a zero. The four resulting roots are blocked. We call this a star with the largest coordinate as center. The same conclusion holds when $(a,b,c,d,e)=(1,1/2,1/2,1/2,1/2)$.

Otherwise $a\le1$ and $b+c>1$. Indeed, if $b+c\le1$ then $b\le1/2$ gives $2\le1+4(1/2)^2$ with equality only at the displayed star. For $b\ge1/2$ we have $2\le1+b^2+3(1-b)^2\le2$, with equality only at $b=1/2$ or $1$. The latter is a root. Thus in the remaining case the three largest coordinates give a triangle of blocked roots using the signs of $x$. Fix any one such choice at ties.

For every triangle point,
$$
 a+b+c>2. \tag{1}
$$
Otherwise $d+e\le1$ since a larger sum would block ten distinct root lines. If $c\le1/2$, then $a+b\le2-c$ and $a,b\le1$ imply $a^2+b^2\le1+(1-c)^2$. Hence the full squared norm is at most $1+(1-c)^2+3c^2\le2$. Equality requires a root or the displayed star. If $1/2<c\le2/3$, then $a^2+b^2\le(2-2c)^2+c^2$ and $d^2+e^2\le c^2+(1-c)^2$. The squared norm is at most $5-10c+8c^2<2$. Both two-term bounds follow by moving mass to the largest permitted coordinate. This proves (1).

An oriented triangle specifies its three signed coordinate axes. At most two points can choose it. Otherwise the sum of three such points projects by more than $6/\sqrt3$ onto the unit diagonal of these axes by (1), yet its squared norm is at most $3(2)+6=12$. A star specifying all five signs can be chosen at most once. Two points choosing it have center product at least one and all other products nonnegative. Equality at the center forces both to be the displayed star, giving a strictly larger total product.

## A sharper test for one oriented triangle

Often at most one point can choose a given oriented triangle. Keep the three core coordinates ordered by decreasing magnitude but label the other two coordinates in fixed order, now called $d,e$ without requiring $d\ge e$. For each choice of sign at the fourth coordinate count the available incident lines to the three fixed signed axes. A line is available if it belongs to $S$ and its relative sign agrees with the two signs in question. Denote the count by $k$. Define $l$ at the fifth coordinate in the same way. If a point has these signs, then
$$
 d\le\begin{cases}1-a&k=0,\\1-b&k=1,\\1-c&k=2,\\c&k=3.\end{cases}
$$
Indeed a larger value in the first three cases would block at least $k+1$ lines of that sign. In every case $d\le c$. Apply the same bounds to $e$ using $l$.

Use the following two additional linear bounds with $d,e$ exchanged as needed. Put $r=a+b+c-2$.
$$
\begin{aligned}
 e\le1-a,\ d\le1-c &\implies r\ge1-a,\\
 e\le1-a,\ d\le1-b &\implies r\ge1-b.
\end{aligned}
$$
Here is a finite proof. Start with $1\ge a\ge b\ge c$, $0\le d,e\le c$, $b+c\ge1$. Impose the two indicated upper bounds on $d,e$ and the reverse weak inequality on $r$. In each case the polytope has 13 vertices. At every vertex the squared norm is at most two, and all vertices attaining two have equality in the bound on $r$. The check in [roots.py](roots.py) uses [vertex.py](vertex.py) to solve every choice of five independent active equations over the rationals and test the remaining inequalities. Convexity of squared norm proves the bounds throughout the norm-two slice.

For each possible pair of sign choices of the two points, form their separate polytopes using the original constraints, $a+b+c\ge2$, the available-line bounds, and the two additional inequalities. For a second point with magnitudes $a',b',c',d',e'$ the inner product is at least
$$
 ac'+bb'+ca'+\sigma dd'+\tau ee',
$$
where $\sigma,\tau$ are the products of the corresponding outside signs. Opposite ordering minimizes the core contribution by rearrangement. [cap.py](cap.py) certifies capacity one only when this expression is at least one at every pair of vertices, and strictly greater than one whenever both top-three sums exceed two. The expression is bilinear, so averaging over two independent vertex representations proves the strict inequality for actual points by (1). If this test fails we retain capacity two.

## Counting the missing roots

The [exact enumeration](roots.py) checks every subset $S$ of size zero through eight. Each line on axes $i<j$ is labeled by the relative sign $\epsilon$ of $e_i+\epsilon e_j$. An unoriented triangle or star specifies a consistent choice of these relative signs. It admits two opposite orientations.

First, give each possible triangle one or two demands according to the bound above, and give each possible fully specified star one demand. Match these demands to distinct incident lines in $S$. A match pays for points of either orientation. For one orientation assign the points to distinct demands and use the blocked root of that orientation on each matched line. The opposite orientation uses the opposite root on the same lines. Different demands use different lines, so no root is charged twice.

For 525 exceptional subsets we instead check every choice of absent orientations on the lines of $S$, with three choices per line. Count each orientation of a triangle only if all three of its roots are absent. For a fixed signed star center, all four leaves must have at least one absent choice each. If $j$ leaves allow both signs, the upper bounds for $j=0,1,2,3,4$ are respectively
$$
 1,\ 2,\ 3,\ 4,\ 8.
$$
To see this, project the star points onto just the $j$ ambiguous coordinates. The center contribution was at least one and the dropped leaf contributions nonnegative. Thus projected inner products are nonpositive. If any center magnitude exceeds one, that projection has strictly negative inner product with every other projection. There can then be at most $j+1$ points. Indeed an affine dependence would equate two convex combinations on disjoint supports. Their common squared norm is nonpositive, so both sums vanish. The vector with strict negative products rules this out on the support omitting it. If all center magnitudes are one, the other coordinates have magnitude one half and their sign strings must differ in at least two places. Deleting one ambiguous coordinate leaves all strings distinct, giving at most $2^{j-1}$ for $j>0$ and one for $j=0$.

In each exceptional case the total capacities are at most the number of missing oriented roots. Thus the nonroots always number at most the missing roots, proving the claim. Run `python3 roots.py` here to reproduce [the checks](roots.log). This is a paper argument with finite rational checks. It makes no assumption that an arbitrary large code contains a rotated copy of twelve root pairs.

## Strengthening to 31 individual roots

**Claim.** In fact any 41-point kissing code has at most **30 individual roots** of a single orthogonal copy of $D_5$. If there are 31 roots, at least eleven lines are paired. Twelve or more pairs were handled above. In the remaining case exactly nine lines each lack one orientation, and each of the other eleven lines has both.

The geometric bounds above still apply because (1) used only $|S|<10$. For nine missing lines, [overlap.py](overlap.py) enumerates the 167,960 choices up to axis permutation and sign changes. A simultaneous reversal fixes every line, so the sign on the first axis can be fixed. There are 181 orbits. On 169 of these, the previous matching or direct check already suffices. In the other twelve, try each of the $2^9$ orientations of the nine missing roots. For each signed triangle the incident counts $k,l$ can now count only missing roots with the required signs, which gives the same valid upper bounds on coordinate magnitudes. The capacities total at most nine in 6,138 of the 6,144 cases. The following two arguments handle the others.

**Four full stars.** In each instance, eight of the missing roots have one signed axis in common, the center. The ninth joins two leaves of that star. Every nonroot must choose the star or the sole oriented triangle using that ninth root. There are at most two triangle points. To exceed nine nonroots would require eight star points. A strict center magnitude above one allows at most five star points as proved earlier. Thus all eight would have center magnitude one and leaves of magnitude one half, forming eight length-four sign strings at mutual Hamming distance at least two.

Projection onto any three bits is bijective. For a triangle point, fix the signs on its two leaves. Exactly two strings agree on these signs, and they must be opposite on both remaining bits. Their two inner products with the triangle point average to its positive center magnitude plus half the two triangle leaf magnitudes. This exceeds one by (1), a contradiction.

**Two coherent sign patterns.** After sign changes all nine missing roots have the form $e_i+e_j$. Every difference root $e_i-e_j$ remains, and so does one positive sum root. Every nonroot has coordinate sum at least two. To see this, a point classified as a star has positive largest coordinate $a$ with all others at least $p=a-1$ by the difference constraints. If $p=0$ this is the displayed star with all leaves positive. If $p>0$ and the coordinate sum were below two, the four remaining coordinates would sum to less than $1-p$, forcing $p<1/5$. Moving their excess to a single coordinate bounds the norm squared by
$$
 (1+p)^2+3p^2+(1-4p)^2=2-6p+20p^2<2.
$$
For a triangle point the three largest coordinates in magnitude are positive. Every negative tail has magnitude at most $q=1-a$. If the tail sum is negative both tail magnitudes are at most $q$, so the top three sum to at least $(2-2q^2)/a=2+2q$. Otherwise use (1) directly.

Now any two points with coordinate sum at least two have inner product at least $4/5-(2-4/5)=-2/5$ by projection onto the all-ones direction. They are therefore mutually compatible in absolute value. Ten nonroots and the remaining positive sum root, together with one representative of each of the ten difference-root lines, would give 21 mutually compatible directions, contradicting the [21-vector theorem](../../obstructions/strong-bound.md) after rescaling.

The [second replay log](overlap.log) records these counts. Run `python3 overlap.py` after `python3 roots.py`.
