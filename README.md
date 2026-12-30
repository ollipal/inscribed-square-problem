# Inscribed squares

In 1911 Otto Toeplitz asked whether every closed curve in the plane that does not cross itself, a
*Jordan curve*, passes through the four corners of some square. The answer is yes for smooth curves,
for polygons and for many rougher curves. For arbitrary continuous curves the question is open.

**The problem is not solved here, in either direction.** This repository holds papers on questions
around it, each with one main theorem, and the programs and formal proofs that belong to them. A square is
*inscribed* in a curve if its four corners lie on the curve; its sides may cross the curve.

## Existence and size of inscribed squares

<table>
<tr>
<td width="50%" valign="top">
<a href="papers/small/small.pdf"><img src="papers/small/readme-figure.svg" alt="A closed curve around a large disc, with a small inscribed square" width="100%"></a>

**[Inscribed squares can be small](papers/small/small.pdf)**<br>
There are polygons around a disc of radius 1 all of whose inscribed squares are as small as one likes.

*Before:* polygons whose largest inscribed square is smaller than that of the circle around the same disc, by Szabó and Schwartz and by Pochuev.

*Since:* other constructions by D. Bernier, by the repository Master-Big-Peg and by Z. Yu, all of December 2026; the paper describes them.

<details><summary>More about the theorem</summary>

If a disc of radius 1 fits inside a polygon, must the polygon have an inscribed square of at least a certain size? This was known as the big peg conjecture, and it would have solved Toeplitz' problem. **Theorem.** The answer is no: for every ε > 0 there is a polygon around a disc of radius 1 all of whose inscribed squares have side less than ε. The proof is by hand. The paper also shows that the constant 1 + √2 in a theorem of Matschke on curves in an annulus cannot be increased; this proof uses exact computer arithmetic. A bound by the diameter: a closed curve whose diameter is at most 2 + √2 times the radius of the largest disc inside has an inscribed square of side at least √2 times this radius. Z. Yu asked for the ratio Λ* of diameter and radius beyond which there is no such bound; so 2 + √2 ≤ Λ* ≤ 2√2(11 + √61)/11, about 4.84, where the upper bound is due to Yu.

</details>

<sub>[PDF](papers/small/small.pdf) · doi: [10.5281/zenodo.24784937](https://doi.org/10.5281/zenodo.24784937) · [program](code/rust/src/bin/ringnice.rs) and [data](code/results/ringnice) for the annulus, [program](code/rust/src/bin/wideannulus.rs) and [data](code/results/wideannulus) for a family of 17-gons · Lean: [the polygons with small squares](code/lean/Gap/CloverQ.lean), [the annulus](code/lean/Gap/Annulus.lean), [equality](code/lean/Gap/AnnulusEq.lean), [a curve in the integer grid](code/lean/Gap/GridJ214.lean)</sub>

</td>
<td width="50%" valign="top">
<a href="papers/gap/gap.pdf"><img src="papers/gap/readme-figure.svg" alt="A closed curve with a neck, and the two points that define its midpoint gap" width="100%"></a>

**[The midpoint gap and the size of inscribed squares](papers/gap/gap.pdf)**<br>
If a curve does not come close to itself, measured by its midpoint gap g ≥ (2/√5)ρ, it has an inscribed square of side at least min(√2 ρ, g).

*Before:* the idea of a bound by the inradius is in Matschke's survey and in Pettersson, Tverberg and Östergård; a similar quantity was proposed by F. Devigili. The polygon that shows that the bound g is attained was found by Z. Yu.

<details><summary>More about the theorem</summary>

Polygons have inscribed squares, and every closed curve is a limit of polygons; so a lower bound for the size of the square would solve the problem. Let ρ be the radius of the largest disc inside the curve. The midpoint gap g is the least distance of two points of the curve such that both arcs between them leave the disc of radius ρ about their midpoint. **Theorem.** If g ≥ (2/√5)ρ, then the curve has an inscribed square of side at least min(√2 ρ, g). We conjecture this bound for all polygons. The conjecture is open; it would give an inscribed square on every Jordan curve.

</details>

<sub>[PDF](papers/gap/gap.pdf) · doi: [10.5281/zenodo.24784965](https://doi.org/10.5281/zenodo.24784965) · programs: [ρ, g and squares of a polygon](code/rust/src/bin/gapmid.rs), [largest square](code/rust/src/bin/maxsq.rs), [the 41-gon](code/rust/src/bin/sharp41.rs) · Lean: [the midpoint gap](code/lean/Gap/Mid.lean), part of the preliminaries only, not the theorem</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/variation/variation.pdf"><img src="papers/variation/readme-figure.svg" alt="A rough closed curve with inscribed rectangles of several shapes" width="100%"></a>

**[Jordan curves of finite 2-variation are Liouville regular](papers/variation/variation.pdf)**<br>
Every Jordan curve of finite 2-variation is Liouville regular, so it has an inscribed rectangle of every shape.

*Before:* for exponents below 2 this was known, by Asano and Ike and, independently, by Li and Pan.

*Since:* the first version of this paper has been public since 3 December 2026. For closed curves the theorem was also proved by V. Jandhyala (first version 13 December 2026, doi: [10.5281/zenodo.25151837](https://doi.org/10.5281/zenodo.25151837)), under a weaker hypothesis.

<details><summary>More about the theorem</summary>

A curve has finite 2-variation if the sums of the squared distances between consecutive points along it stay bounded; every curve with a Hölder-1/2 parametrisation has this property, and such a curve may have infinite length. **Theorem.** Every Jordan curve of finite 2-variation is Liouville regular; by a theorem of Asano and Ike it therefore has an inscribed rectangle of every shape, in particular an inscribed square. The exponent 2 is sharp for Liouville regularity.

</details>

<sub>[PDF](papers/variation/variation.pdf) · doi: [10.5281/zenodo.24784981](https://doi.org/10.5281/zenodo.24784981) · no computation, no formal proof</sub>

</td>
<td width="50%" valign="top">
<a href="papers/hull/hull.pdf"><img src="papers/hull/readme-figure.svg" alt="A rough closed curve whose convex hull, drawn dashed, has three sharp corners, and an inscribed square" width="100%"></a>

**[Inscribed squares of curves with sharp hull corners](papers/hull/hull.pdf)**<br>
A Jordan curve whose convex hull has three corners of at most 90° has an inscribed square; nothing else is assumed.

*Before:* that there is at least one square also follows from a theorem of Matschke, as the paper explains.

<details><summary>More about the theorem</summary>

**Theorem.** If the convex hull of a Jordan curve has three corners with angles of at most 90°, then the curve has an inscribed square, and inscribed rectangles of every shape. If the angles are less than 90°, there are at least three inscribed squares, as in an acute triangle. Nothing else is assumed about the curve.

</details>

<sub>[PDF](papers/hull/hull.pdf) · doi: [10.5281/zenodo.25757736](https://doi.org/10.5281/zenodo.25757736) · Lean: [some of the lemmas](code/lean/Gap/Round85.lean), not the theorem</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/strands/strands.pdf"><img src="papers/strands/readme-figure.svg" alt="A closed curve made of two graphs with five inscribed squares, and below it a function with three maxima and two minima under the centres of the squares" width="100%"></a>

**[The sharp size of a square inscribed between two Lipschitz graphs](papers/strands/strands.pdf)**<br>
Between two graphs with Lipschitz constants of mean λ ≤ 1 there is an inscribed square of side at least the greatest distance of the graphs divided by 1 + λ; this is sharp.

*Before:* the existence of a square is due to Tao; L. Rifford gave the first bound, with a small constant, and expected the value 1/2.

<details><summary>More about the theorem</summary>

Two graphs that meet at both ends form a closed curve. Tao proved that it has an inscribed square if both Lipschitz constants are less than 1. **Theorem.** Let λ ≤ 1 be the mean of the two Lipschitz constants and W the greatest vertical distance of the graphs. Then there is an inscribed square of side at least W/(1 + λ), and no larger bound of this form is true. For Lipschitz constant 1 the bound is W/2. The centres of the squares are the critical points of a function of one variable, so a curve with k sufficiently narrow places has at least 2k + 1 squares.

</details>

<sub>[PDF](papers/strands/strands.pdf) · doi: [10.5281/zenodo.25761220](https://doi.org/10.5281/zenodo.25761220) · no computation, no Lean</sub>

</td>
<td width="50%" valign="top">
<a href="papers/folds/folds.pdf"><img src="papers/folds/readme-figure.svg" alt="An S-shaped arc in a horizontal strip with an inscribed square" width="100%"></a>

**[Folded arcs in thin strips contain small squares](papers/folds/folds.pdf)**<br>
An S-shaped arc in a thin strip has an inscribed square if the two regions between its branches are not too small.

<details><summary>More about the theorem</summary>

An arc in a horizontal strip of height H runs to the right, turns, comes back, turns again and runs to the right, like the letter S. **Theorem.** There is a constant κ such that the arc contains the four corners of a square of side less than H if each of the two regions between its three branches has area more than κH² and its ends go on a little beyond the turns. The branches are graphs of continuous functions, and the turns may be arbitrary arcs.

</details>

<sub>[PDF](papers/folds/folds.pdf) · doi: [10.5281/zenodo.25757831](https://doi.org/10.5281/zenodo.25757831) · Lean: [the theorem with κ = 6](code/lean/Gap/ParW372.lean), [all files](code/lean/README.md#folds)</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/foldedspirals/foldedspirals.pdf"><img src="papers/foldedspirals/readme-figure.svg" alt="Left: an arc that winds outwards in a ring next to itself, with the strip between its two legs shaded. Right: such an arc with 28 turns and no inscribed square" width="100%"></a>

**[Folded spirals without inscribed squares](papers/foldedspirals/foldedspirals.pdf)**<br>
An arc winds around a thin ring, turns back and winds back next to itself. If it has no inscribed square, the strip between its two legs cannot become thin again once it is thick enough.

*Before:* the area identity for moving squares is due to R. Karasev and T. Tao. The case of two facing folds in a straight strip, with a weaker bound, is in "Folded arcs in thin strips contain small squares".

<details><summary>More about the theorem</summary>

Take an arc in the ring 1 ≤ |z| ≤ 1 + w, w ≤ 1/200, that winds many times around the ring, turns back at a tip and winds back next to itself. In polar coordinates its two legs are graphs with Lipschitz constant 1/80. **Theorem.** Suppose that the arc contains no four corners of a square of side at most 2w. Suppose also that the strip between the legs, from the tip up to some angle b, has at least the area of the square of the distance between consecutive turns, for the distance at the tip and for that at b. Then this distance never grows by more than the factor 9/8 as one moves away from the tip, and beyond b the mean area of the strip per unit of angle is at least 4/5 of its mean up to b, apart from small explicit terms. So the area grows at least linearly with the number of turns. There are such arcs with 90 and 285 turns and no inscribed square, and one with 28 turns in a wider ring; in them the area grows almost quadratically. Whether linear growth is possible is open.

</details>

<sub>[PDF](papers/foldedspirals/foldedspirals.pdf) · doi: [10.5281/zenodo.25795810](https://doi.org/10.5281/zenodo.25795810) · [first](code/rust/src/bin/ribbon33.rs) and [second program](code/rust/src/bin/ribchk.rs) for the arcs with 28, 90 and 285 turns, [results](code/results/ribchk) · Lean: [the theorem in a straight strip](code/lean/Gap/ParW654.lean), [the main inequality in the ring](code/lean/Gap/ParW655.lean), [two facing folds in a straight strip](code/lean/Gap/ParW647.lean), [all files](code/lean/README.md#folded-spirals-without-inscribed-squares)</sub>

</td>
<td width="50%"></td>
</tr>
</table>

## Winding and spirals

<table>
<tr>
<td width="50%" valign="top">
<a href="papers/winding/winding.pdf"><img src="papers/winding/readme-figure.svg" alt="A rough arc that winds inside a thin ring, and a square with its corners on the arc" width="100%"></a>

**[How winding forces an inscribed square](papers/winding/winding.pdf)**<br>
An arc of any shape contains the corners of a square if it winds around the centre of a thin ring often enough on its way through the ring, and enters and leaves the ring with few turns; turns that are undone do not count.

*Before:* the method is that of K. Fabian and of zzstoatzz. C. Lin and Z. Yu found, at the same time, other conditions under which an arc near a thin ring contains a square; none of these theorems contains another.

<details><summary>More about the theorem</summary>

An arc without any regularity can wind around a point again and again. **Theorem.** There is a constant K such that an arc contains the four corners of a square if its angle changes, on balance, by at least K(1 + τ) turns inside a round ring that is not too wide, and by at most τ turns on its way in and out of the ring; K = 8 is enough. The arc may turn back and may cross itself, but turns that are undone do not count.

</details>

<sub>[PDF](papers/winding/winding.pdf) · doi: [10.5281/zenodo.25757699](https://doi.org/10.5281/zenodo.25757699) · Lean: [the theorem](code/lean/Gap/ParW640.lean), [two rings](code/lean/Gap/ParW303.lean), [four arcs](code/lean/Gap/ParW306.lean)</sub>

</td>
<td width="50%" valign="top">
<a href="papers/onearm/onearm.pdf"><img src="papers/onearm/readme-figure.svg" alt="An arc that winds many times around a point and turns back again and again, with two squares whose corners lie on it" width="100%"></a>

**[Inscribed squares near a spiral point](papers/onearm/onearm.pdf)**<br>
A path that winds into a point has squares near that point if its squared distance follows a slowly decreasing function, up to a fixed factor; infinite swept area alone is not enough.

*Before:* for monotone spirals and small deviations from them, zzstoatzz; for monotone spirals and rectangles of every shape, V. Jandhyala. C. Lin and C. Davis (with an AI system) have other conditions for rough paths, both of December 2026.

<details><summary>More about the theorem</summary>

Let a path wind infinitely often around a point p and end there. **Theorem.** There is a constant κ > 1 with the following property. Suppose that the squared distance from p stays between φ(θ) and κφ(θ), where θ is the angle along the path and φ is a non-increasing function with infinite integral. Then there are squares with all four corners on the path arbitrarily close to p. The path may turn back and cross itself as often as it likes. Infinite area alone is not enough: a second theorem gives an arc that sweeps out infinite area around its end point and contains no square.

</details>

<sub>[PDF](papers/onearm/onearm.pdf) · doi: [10.5281/zenodo.25761221](https://doi.org/10.5281/zenodo.25761221) · no computation, no Lean</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/limits/limits.pdf"><img src="papers/limits/readme-figure.svg" alt="Three spirals with the same number of turns: a curve on which the squared distance falls evenly, a logarithmic spiral, and a spiral that approaches a dashed circle, with two inscribed squares on the last one" width="100%"></a>

**[Limit shapes of spirals without inscribed squares](papers/limits/limits.pdf)**<br>
A spiral arc with many turns in a fixed ring and without inscribed squares looks like a curve r² = α − βθ or like a logarithmic spiral about the same centre.

*Before:* the list of possible limits is due to zzstoatzz and, for rectangles of every shape, to V. Jandhyala. Squares on spirals close to a circle that they approach by an exact exponential law were found by zzstoatzz; C. Davis (with an AI system, 27 December 2026) has a related result on such spirals and determined which logarithmic spirals contain squares.

<details><summary>More about the theorem</summary>

Some spirals contain no square, however often they wind. Which ones? **Theorem.** Take spiral arcs in a fixed ring on which the angle is a monotone function of the distance from the centre, and let the number of turns grow without bound. If none of them contains four corners of a square, then, up to an error that is small compared with the number of turns, a subsequence approaches one of two shapes: a curve r² = α − βθ, or a logarithmic spiral about the same centre. Both occur. So a spiral that approaches a circle around the centre by the same share on each turn contains squares, if it makes enough turns. An arc that turns back once contains a square if it makes many turns in a ring at a fixed distance from the circle on which it turns back.

</details>

<sub>[PDF](papers/limits/limits.pdf) · doi: [10.5281/zenodo.25771765](https://doi.org/10.5281/zenodo.25771765) · program: [figures and examples](papers/limits/figures.rs) · Lean: [spirals that approach another circle](code/lean/Gap/ParW641.lean), [the two shapes](code/lean/Gap/ParW642.lean), [arcs that turn back once](code/lean/Gap/ParW643.lean)</sub>

</td>
<td width="50%" valign="top">
<a href="papers/nosquare/nosquare.pdf"><img src="papers/nosquare/readme-figure.svg" alt="An arc that passes through smaller and smaller double spirals on its way to its end point" width="100%"></a>

**[Arcs and spirals without inscribed squares](papers/nosquare/nosquare.pdf)**<br>
There is a Jordan arc with no inscribed square that is not Liouville regular at an end point; steep logarithmic spirals and Fermat's spiral have no inscribed squares.

*Before:* for one logarithmic spiral, B. J. Schulz; for one arm of a spiral whose squared radius is linear in the angle, zzstoatzz. C. Davis (with an AI system, 27 December 2026) classified the logarithmic spirals that contain a square and answered two further questions of the earlier versions of this paper.

<details><summary>More about the theorem</summary>

Every closed curve without an inscribed square must have a point near which it is not Liouville regular (Asano and Ike). One could hope that there is always a square close to such a point. **Theorem.** There is a Jordan arc that is not Liouville regular at one end point, continuously differentiable elsewhere, and contains no four corners of a square; and it can be closed to a Jordan curve whose inscribed squares all stay away from that point. The proof uses a computation in interval arithmetic, done with two independent programs. Steep logarithmic spirals and Fermat's spiral have no inscribed squares either; this is proved by hand.

</details>

<sub>[PDF](papers/nosquare/nosquare.pdf) · doi: [10.5281/zenodo.24785004](https://doi.org/10.5281/zenodo.24785004) · programs: [first](code/rust/src/bin/beads_cert.rs) and [second](code/rust/src/bin/refbeads.rs) for Theorem A, [steep spirals](code/rust/src/bin/steepcert.rs) · Lean: [Fermat's spiral](code/lean/Gap/FermatW8.lean), [two steps of Theorem A](code/lean/Gap/BeadsCore.lean)</sub>

</td>
</tr>
</table>

## Methods and structure

<table>
<tr>
<td width="50%" valign="top">
<a href="papers/index/index.pdf"><img src="papers/index/readme-figure.svg" alt="A closed curve that contains two spirals running into each other, and its inscribed squares" width="100%"></a>

**[A local degree for arcs of Jordan curves, and an odd number of inscribed squares](papers/index/index.pdf)**<br>
A Jordan curve has an inscribed square if it can be cut into arcs that are locally monotone, symmetric, or similar in pairs.

*Before:* the count of the trapezoids is due to Matschke; for curves that are symmetric near a point, B. J. Schulz.

<details><summary>More about the theorem</summary>

A generic closed curve has an odd number of inscribed squares whose corners follow one another along the curve. We give each arc of a curve an index, 0 or 1, that says how much of this parity is lost in the arc. **Theorem.** A Jordan curve has an inscribed square if it can be cut into finitely many arcs that are locally monotone, or symmetric, or similar in pairs; the cuts must be at points where no small trapezoid of a certain kind lies across. Nothing else is assumed about the symmetric and the similar arcs.

</details>

<sub>[PDF](papers/index/index.pdf) · doi: [10.5281/zenodo.24784976](https://doi.org/10.5281/zenodo.24784976) · program: [an arc of index 1, and the pictures](code/rust/src/bin/index_figs.rs), [output](code/results/index_figs.out)</sub>

</td>
<td width="50%" valign="top">
<a href="papers/spectral/spectral.pdf"><img src="papers/spectral/readme-figure.svg" alt="The same convex curve twice, with its inscribed rectangles of smallest and of largest action for the angle of 60 degrees" width="100%"></a>

**[The spectral invariants of Greene and Lobb: construction and bounds](papers/spectral/spectral.pdf)**<br>
A complete construction of two area numbers of Greene and Lobb, for every Jordan curve; they lie strictly between 0 and the area of the curve.

*Before:* the numbers, their definition and most of their properties are due to Greene and Lobb; new are the strict bounds for all Jordan curves, the limit for small angles, and the results on images of a circle and on convex curves. For curves of measure zero, strict bounds were first published, as far as we know, by C. Davis (with an AI system) on 27 December 2026.

<details><summary>More about the theorem</summary>

Greene and Lobb attach to a smooth Jordan curve and an angle θ two numbers ℓ₁ and ℓ₂, areas swept out by the corners of inscribed rectangles whose diagonals cross at the angle θ. We give a construction with complete proofs, which quotes only standard facts, and extend the numbers to every Jordan curve. **Theorem.** For every Jordan curve of area A and every θ between 0 and π, both numbers lie strictly between 0 and A. For convex curves they are the smallest and the largest area that belongs to an inscribed rectangle.

</details>

<sub>[PDF](papers/spectral/spectral.pdf) · doi: [10.5281/zenodo.25757777](https://doi.org/10.5281/zenodo.25757777) · no computation, no Lean</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/rhombi/rhombi.pdf"><img src="papers/rhombi/readme-figure.svg" alt="A closed curve and a family of inscribed rhombi that together cover its interior; one rhombus is drawn thick, and the square of the family is red" width="100%"></a>

**[Inscribed rhombi of a Jordan curve](papers/rhombi/rhombi.pdf)**<br>
Every Jordan curve carries a connected family of inscribed rhombi that covers its interior.

*Before:* families of rhombi go back to Emch and Schnirelman; connected families that reach every point of the curve are in a manuscript of Hakimi (December 2026). New are the interior points, the sizes, and the integer degree of each circle.

<details><summary>More about the theorem</summary>

Rhombi are easier to inscribe than squares, and they come in families. **Theorem.** Every Jordan curve carries a connected compact family of inscribed rhombi and points of the curve whose closed regions cover the whole interior. The family contains an inscribed square or a point of the curve; if it contains no square, every interior point lies on a side of one of its rhombi. On polygons the rhombi form circles with an integer degree, and the degrees add up to one.

</details>

<sub>[PDF](papers/rhombi/rhombi.pdf) · doi: [10.5281/zenodo.25757799](https://doi.org/10.5281/zenodo.25757799) · [program of the figures](code/rust/src/bin/rhombi_figs.rs), no Lean</sub>

</td>
<td width="50%" valign="top">
<a href="papers/rigidity/rigidity.pdf"><img src="papers/rigidity/readme-figure.svg" alt="Left: concentric circles and a square that can be turned; right: scaled copies of a wavy curve and a stable square" width="100%"></a>

**[Homothets and translates of a Hölder curve without stable squares](papers/rigidity/rigidity.pdf)**<br>
Scaled copies of a closed Hölder curve carry a square that survives small changes, unless the curve is a circle.

*Before:* for curves with continuous tangents, a note of October 2026 by zzstoatzz and a manuscript of Salikhzyanov; for Lipschitz curves and all scales, V. Jandhyala.

<details><summary>More about the theorem</summary>

Look for a square with one corner on each of four given curves. The square is stable if it survives every small change of the curves. **Theorem.** Let K be a closed curve that meets each ray from the origin once and is Hölder continuous there, with any positive exponent. Four scaled copies of K carry a stable square, for scales in any short interval, unless K is a circle about the origin. In the same way, vertical translates of a graph carry one unless the graph is a line.

</details>

<sub>[PDF](papers/rigidity/rigidity.pdf) · doi: [10.5281/zenodo.25757652](https://doi.org/10.5281/zenodo.25757652) · Lean: [scaled copies](code/lean/Gap/ParW506.lean), [translates](code/lean/Gap/ParW478.lean)</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/foliations/foliations.pdf"><img src="papers/foliations/readme-figure.svg" alt="Four families of curves, parallel lines, circles, rays from a point and logarithmic spirals; in each a square is moved along four of the curves" width="100%"></a>

**[Foliations of the plane without stable squares](papers/foliations/foliations.pdf)**<br>
A foliation of the plane without stable squares consists of parallel lines, if near one point the slopes of the leaves are bounded on one side.

*Before:* for continuous fields of tangent lines, a note of October 2026 by zzstoatzz; for smoother foliations and rectangles of any fixed shape, a manuscript of Salikhzyanov.

<details><summary>More about the theorem</summary>

Look again for a square with one corner on each of four given curves, now for curves that fill a region without crossing. If they are the paths of a flow of similarities (parallel lines, circles about a point, rays from a point, or logarithmic spirals), the flow moves every such square along, and no square is stable. **Theorem.** There are no other foliations without stable squares, if near one point the leaves are graphs whose chord slopes are bounded on one side. In the whole plane only the parallel lines remain. No tangents are assumed.

</details>

<sub>[PDF](papers/foliations/foliations.pdf) · doi: [10.5281/zenodo.25761267](https://doi.org/10.5281/zenodo.25761267) · Lean: two theorems close to results of the paper, [the whole plane](code/lean/Gap/ParW602.lean) and [no condition on the leaves](code/lean/Gap/ParW639.lean)</sub>

</td>
<td width="50%" valign="top">
<a href="papers/turns/turns.pdf"><img src="papers/turns/readme-figure.svg" alt="A square whose corners run along four curves, with the four tangents" width="100%"></a>

**[The turning of a curve along a moving square](papers/turns/turns.pdf)**<br>
If a square moves with its corners on four smooth curves, the four tangents turn alike, up to less than 180°, unless three of them, suitably rotated, become parallel.

<details><summary>More about the theorem</summary>

A square moves in the plane, and each of its corners runs along a smooth curve. Turn the tangent at the k-th corner back by (k − 1)·45°. **Theorem.** If at no time three of these four lines are parallel, then the tangents at the four corners turn by the same angle, up to less than 180°, however long the motion lasts and however often the curves wind; the bound 180° is sharp.

</details>

<sub>[PDF](papers/turns/turns.pdf) · doi: [10.5281/zenodo.25757861](https://doi.org/10.5281/zenodo.25757861) · Lean: [the theorem](code/lean/Gap/ParW341.lean), [all files](code/lean/README.md#turns)</sub>

</td>
</tr>
</table>

## Curves with singular points

<table>
<tr>
<td width="50%" valign="top">
<a href="papers/singular/singular.pdf"><img src="papers/singular/readme-figure.svg" alt="A closed curve with a row of smaller and smaller double spirals that shrink to one point, and an inscribed square" width="100%"></a>

**[Inscribed squares on Jordan curves with singular points](papers/singular/singular.pdf)**<br>
If short pieces of a Jordan curve sweep out little area, compared with the area of the curve, it has an inscribed square.

*Before:* the case ω = 0 is the theorem of Asano and Ike on Liouville regular curves; for curves of finite length, Greene and Lobb. C. Davis (with an AI system, 27 December 2026) has a different condition, on the number of points in which small circles meet the curve; neither theorem contains the other.

<details><summary>More about the theorem</summary>

On a rough curve the squares of smooth approximations may shrink to a point p. We measure this danger by the area ω(p) that arbitrarily short pieces of the curve near p sweep out. **Theorem.** Let A be the area of a Jordan curve and R half of its diameter. If ω(p) < (2/3)(A − πR²/2) at every point p, then the curve has an inscribed square. A second theorem has no condition on areas: finitely many singular points are allowed, if the curve has a tangent line there and crosses certain thin rings around them only twice.

</details>

<sub>[PDF](papers/singular/singular.pdf) · doi: [10.5281/zenodo.24785010](https://doi.org/10.5281/zenodo.24785010) · no computation, no Lean</sub>

</td>
<td width="50%" valign="top">
<a href="papers/spirals/spirals.pdf"><img src="papers/spirals/readme-figure.svg" alt="A closed curve that spirals into two of its points, at one of them with an angle that turns back, at the other with a distance that goes up and down, and an inscribed square" width="100%"></a>

**[Inscribed rectangles on Jordan curves that are regular off finitely many spiral points](papers/spirals/spirals.pdf)**<br>
A Jordan curve that is Liouville regular except at finitely many points has inscribed rectangles of every shape if near each of them the angle or the distance is monotone.

*Before:* for squares and monotone distance this is contained in a result of C. Davis (with an AI system, 27 December 2026). Under further conditions there are results of zzstoatzz for squares, and of V. Jandhyala, C. Davis and Z. Yu for rectangles of every shape.

<details><summary>More about the theorem</summary>

Where a curve winds around one of its points infinitely often, the squares of smooth approximations might shrink to that point. **Theorem.** Let a Jordan curve be Liouville regular except at finitely many points, and suppose that at each of these points either the angle is monotone along both arcs that end there, or the distance is; the other of the two may vary in any way. Then the curve has inscribed rectangles of every shape, in particular an inscribed square. The proof uses the Floer homology of Greene and Lobb.

</details>

<sub>[PDF](papers/spirals/spirals.pdf) · doi: [10.5281/zenodo.25761255](https://doi.org/10.5281/zenodo.25761255) · no computation, no Lean</sub>

</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="papers/rough/rough.pdf"><img src="papers/rough/readme-figure.svg" alt="An oval with many small double spirals inserted, one of them magnified, and one large inscribed square" width="100%"></a>

**[Very rough Jordan curves without small inscribed squares](papers/rough/rough.pdf)**<br>
Near every Jordan curve there is one that is as rough as possible at every point, in the sense of swept areas, and has no small inscribed square.

*Before:* curves without small squares near one singular point are in the paper on arcs and spirals above. The sets behind the third theorem are built as in work of T. Keleti, D. T. Nagy and P. Shmerkin.

<details><summary>More about the theorem</summary>

Smooth curves have no small inscribed squares. Do very rough curves have them? **Theorem.** Arbitrarily near every Jordan curve there is one of dimension 1 in which arbitrarily short pieces near every point sweep arbitrarily large areas, and which has no inscribed square below a fixed size. It does have inscribed squares, so it is no counter-example to the problem of Toeplitz. A typical Jordan curve is equally rough but has small squares near every point. A third theorem gives curves of dimension 1 whose small squares cannot be removed by any change in a small disc.

</details>

<sub>[PDF](papers/rough/rough.pdf) · doi: [10.5281/zenodo.25761252](https://doi.org/10.5281/zenodo.25761252) · no computation, no Lean</sub>

</td>
<td width="50%" valign="top">
<a href="papers/profile/profile.pdf"><img src="papers/profile/readme-figure.svg" alt="A closed curve with a sequence of shrinking double spirals that end at one of its points, and an inscribed square" width="100%"></a>

**[What a Jordan curve without inscribed squares must look like](papers/profile/profile.pdf)**<br>
A Jordan curve without inscribed squares, if there is one, has a point near which it winds more and more often in both senses, and it comes close to itself at every small scale.

*Before:* most of these properties come from the other papers here and from the work of Asano and Ike, Greene and Lobb, Matschke, Nielsen and Wright. New are the winding in both senses, and that several properties occur at the same point. A bound for the winding of arcs that we had only conjectured was proved by C. Davis (with an AI system, 27 December 2026); with it, one of our theorems holds without a condition on the dimension. The properties do not exclude squares: a curve of the paper has the local ones at every point, and every point is a corner of an inscribed square.

<details><summary>More about the theorem</summary>

Nobody knows whether there is a Jordan curve without an inscribed square. If there is one, much can be said about it. **Theorem.** Such a curve has measure zero and a singular point near which short pieces of diameter d wind at least c/d² times about some point, in both senses; at every small scale it comes close to itself; every point inside it lies on a side of an inscribed rhombus; and it has no centre and no axis of symmetry.

</details>

<sub>[PDF](papers/profile/profile.pdf) · doi: [10.5281/zenodo.24785018](https://doi.org/10.5281/zenodo.24785018) · no computation, no Lean</sub>

</td>
</tr>
</table>

## How to check

* **Lean.** `code/lean` contains the formal proofs, with Lean 4 and Mathlib. [`code/lean/README.md`](code/lean/README.md)
  says which formal theorem belongs to which statement of the papers, and where the two differ.
* **Programs.** [`code/REPRODUCE.md`](code/REPRODUCE.md) gives the command, the expected output and the running time of
  every computation that a theorem depends on. They use rational arithmetic, or interval arithmetic with outward rounding.

The papers were written with AI assistance; each paper says at its end how it was produced and checked. Corrections are
welcome: please open an issue.

## Earlier versions

The papers here replace part of an earlier collection of December 2026. That collection, with all of its documents, programs and
result files, is unchanged under the tag
[`revision-2`](https://github.com/ollipal/inscribed-square-problem/tree/revision-2); the first manuscript is at the commit
[`1850c980a`](https://github.com/ollipal/inscribed-square-problem/tree/1850c980ac60f8f108b08517f4d08f6e90dc125c). A file that a paper of that collection names "in the repository" is under the
tag `revision-2`, not here. All published versions stay available on Zenodo.

## Licence and citation

Papers and figures: [CC BY-NC 4.0](papers/LICENSE). Programs and Lean files: [MIT](LICENSE). To cite a paper, please use its DOI.

The Lean files use the work of others, included here under its own licence; only the names of the modules are changed:

* `code/lean/BrouwerExt`: Brouwer's fixed point theorem, by Lyu and Li ([arXiv:2607.05987](https://arxiv.org/abs/2607.05987), [source](https://github.com/math-xmum/Brouwer)); [MIT licence](code/lean/BrouwerExt/LICENSE).
* `code/lean/JordanExt`: the Jordan curve theorem and Brouwer's theorem in the plane, by the GitHub user rkirov ([source](https://github.com/rkirov/jordan_pick)); [Apache licence 2.0](code/lean/JordanExt/LICENSE).
