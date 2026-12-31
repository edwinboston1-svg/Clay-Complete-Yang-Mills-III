# The exchange across a clean layer, through all levels

2026-12-27. It takes up point 3 of section 11.8 of `DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md` (REC
below) as that section stood at 04:36: the last drawing, where the potential of a finer level joins the two sides of a surface of agreement.
It then sets the same question, "is the law beyond a surface the same in both copies", against the separators of root 2908.

## 0. What is held here, and how

| | statement | kind |
|---|---|---|
| T1 | Section 2. The influence of held values across a clean layer falls exponentially, with constants free of the number of levels, of the lattice and of the values beyond | PROVED BY HAND from two statements on one ball, (A1) and (A2), asked at every level |
| T2 | Section 3. The exchange (b) of REC 11.3 for the potential of every level, with one rate; no floor, no use of the running | PROVED BY HAND from (A1) and from uniform convexity at clean fields |
| T3 | Section 4. Where the two copies have a common kernel beyond the surface, and what is left where they have not | exact statements, a table |
| T4 | Section 5. The cold box and the overlap of two opposite slices are one statement, up to a factor 2 in the exponent | PROVED, exact for the periodic Wilson law |
| T5 | Section 6. H6 of root 2908: the exact factorization, its normalizers, and a necessary condition that no cancellation can remove | PROVED, exact |
| | Section 7. Programs: the geometry of the proof of T1 attacked, and exact influences in a solvable model | computation |
| | Section 8. The inputs that stay open, each with its place | |

Everything is at a finite cutoff and in a finite volume. No limit is taken and no gap of a continuum theory is claimed.

## 1. The setting of T1

LEVELS `1` (coarsest) to `T` (finest), spacings `ℓ_i = b ℓ_(i+1)` with a whole number `b ≥ 22`. Every level has finitely many cells, with places in a metric
space; a cell of the level `i + 1` lies in a cell of the level `i`, at a distance at most `ℓ_i`; a cell holds at most `b⁴` cells of the next level.
`N(t)` is the largest number of cells of a level `i` within `t ℓ_i` of a point. Every cell `c` carries a value `x_c` in a probability space.
The weight `W > 0` is a product of factors. A factor reads cells of the levels `i` and `i − 1` that lie within `r₀ ℓ_i` of each other. THE LEVEL `0` IS HELD: it is the coarse field `V`.
For the block steps of REC a cell of the level `i` is a block with the links of a FIXED number of consecutive steps, `b` a power of 2, the factors are the kernels of these steps, and
Wilson's plaquettes at the finest level. So the range is finite: it is the joint law of ALL finer fields given `V` that has it, not the law of one of them.

HELD VALUES. `B` is a set of places. Two configurations `ζ, ζ'` of held values are compared: the level `0`, and any values of cells of ANY level with places in `B`. They agree off `B`.
`μ_ζ` is the law of the other cells. `A` is another set of places, `w = dist(A, B)/ℓ_1`.

CLEAN. Every cell has a set of clean values; for a cell `c` of the level `i ≥ 1` the set may read the cells of the level `i − 1` within `r₀ ℓ_i` of `c`. The level `0` is clean off `A ∪ B`. On `A` and on `B` it is arbitrary.

THE TWO INPUTS, for every cell `c` of every level `i`, with numbers `1 ≤ s ≤ S`, if `c` is farther than `S ℓ_i` from `B`:

(A1) ROUGH PLACES ARE RARE AT EVERY OUTSIDE. Hold any values of all cells except those of the levels `≥ i` within `S ℓ_i` of `c`, the cells of the level `i − 1` within `(S + r₀) ℓ_i` of `c` being clean.
The chance that some cell of the level `i` within `s ℓ_i` of `c` is not clean is at most `q`.

(A2) THE FAR FIELD IS FORGOTTEN IN ONE BALL. Hold all cells except those of the level `i` within `s ℓ_i` of `c` and those of finer levels within `S ℓ_i` of `c`, in two ways that agree, and are clean, at the level `i − 1`
within `(S + r₀) ℓ_i` of `c`. Hold clean values, the same in both, on any set of the cells of the level `i` within `s ℓ_i` of `c`, not on `c`. Under the two laws restricted to clean values on this ball of the level `i` the laws of `x_c` are within `p` in
total variation.

Both speak of one ball. In both the finer fields inside the ball are integrated and those outside are arbitrary.

NUMBERS. `h = 8 (S + r₀)`, `r* = h + 2S + 2r₀ + 2`, `g = r* + h + 1`, `N₁ = N(g)`, `Θ = max(p^(1/2), 2^(1/2) q^(1/4))`.

THEOREM 1. If `8 b⁴ N₁ Θ ≤ 1`, then for every `f` with values in `[0, 1]` that reads cells of the levels `≥ 1` within `r₀ ℓ_1` of `A`

    |μ_ζ(f) − μ_ζ'(f)|  ≤  2 |A| N(2g) (4 N₁ Θ)^n ,        n = w/g − 2 ,

`|A|` the number of cells of the level 1 that meet `A`. The bound does not read `T`, the number of cells, the values on `A` or `B`, or the number of rough places.

## 2. Proof of Theorem 1

Two copies, one with each law, are revealed together. The difference from Lemma A of REC 11.6 is the order: a surface of agreement is made in EVERY level, the coarser one first and thicker, the finer one inside it.

### 2.1 Marks and surfaces

A MARK `m` has a level `i_m` and a place, and the radius `r_m = r* ℓ_(i_m)`. `B` is the first mark, of the level 1. For a level `i`

    In_i    :  d(x, m) < r_m − h ℓ_i   for a mark m of a level ≤ i ;
    Σ_i     :  not in In_i, and d(x, m) ≤ r_m + h ℓ_i  for a mark m of a level ≤ i ;
    Out_i   :  the rest.

So the surface at the level `i` round a mark is a shell of the half width `h ℓ_i` about the radius `r_m`, and the shells of the finer levels lie in the middle of those of the coarser ones.
A mark `m` of a level `l ≥ 2` is COVERED if `d(m, m') ≤ r_(m') + (h/2) ℓ_(l−1)` for a mark `m'` of a level `≤ l − 1`; else it is EXPOSED.

THE DRAWING. Take the coarsest level `i` with a cell `c` in `Σ_i` that is not revealed. First draw for each copy whether it is clean on the ball: the cells of the level `i` within `s ℓ_i` of `c`.
(i) Both are. Note this for the ball, and draw the two values `x_c` with the largest chance to be equal, each with its own law given all that is known. If they differ, `c` becomes a mark of type N.
(ii) One is not. Reveal the ball in both copies; `c` becomes a mark of type F.
(iii) A new mark of a level `l ≥ 2` that is exposed makes the cell of the level `l − 1` that holds it a mark of type P; this may be repeated.
STOP when all cells of all `Σ_i` are revealed, or when a mark of the level 1 comes within `(g + S + r₀ + 1) ℓ_1` of `A` (FAILURE). Then draw what is left.

New marks only enlarge `In_i` and only shrink `Out_i`. After every step all marks of levels `≥ 2` are covered. Each copy has at the end its own law, `μ_ζ` or `μ_ζ'`.

### 2.2 The geometry

Used: `s ≤ S`, `1 ≤ r₀`, `b ≥ 22`, so `r* ≤ 1.375 h`, `r* + h + s ≤ 2.5 h ≤ (h/8) b`.

(a) FOR EVERY MARK `m` AND EVERY `i < i_m` THERE IS A MARK `m'` OF A LEVEL `≤ i` WITH `d(m, m') ≤ r_(m') + (3/4) h ℓ_i`. Follow the covers down to the first one of a level `≤ i`. The last step costs at most `r_(m') + (h/2) ℓ_i`, the steps before it at most
`Σ_(k > i) (r* + h/2) ℓ_k ≤ (r* + h/2) ℓ_i/(b − 1) ≤ (h/4) ℓ_i`.

(b) A CELL WITHIN `s ℓ_j` OF A CELL OF `Σ_j`, `j > i`, IS WITHIN `r_(m') + (7/8) h ℓ_i` OF A MARK `m'` OF A LEVEL `≤ i`: by the definition of `Σ_j` and (a), since `(r* + h + s)/b ≤ h/8`.

(c) WHEN `c` IN `Σ_i` IS DRAWN, NOTHING IS KNOWN OF THE FINER CELLS WITHIN `(S + r₀) ℓ_i` OF `c`. Let `x` be a finer cell that was revealed, or noted as clean, at an earlier time. At that time all of `Σ_i` was revealed, because the coarser level goes first.
`c` was not. It was not in `In_i`, which only grows. So it was in `Out_i`: `d(c, m') > r_(m') + h ℓ_i` for the mark `m'` of (b), and `d(x, c) > (h/8) ℓ_i = (S + r₀) ℓ_i`.

(d) THE CELLS OF THE LEVEL `i − 1` WITHIN `(S + r₀) ℓ_i` OF `c` ARE REVEALED, EQUAL AND CLEAN. They lie in `Σ_(i−1)`: not in `Out_(i−1)`, by the mark next to `c`, or by its cover if it has the level `i`, since `(r* + h + S + r₀)/b ≤ h/2`; not in `In_(i−1)`, since
`d(c, m) ≥ r_m − h ℓ_i` for all marks of levels `≤ i` and `(h + S + r₀) ℓ_i ≤ h ℓ_(i−1)`. For `i = 1` they are cells of the level 0 off `A ∪ B`, as long as there is no failure.

(e) THE REVEALED CELLS OF THE LEVEL `i` WITHIN `s ℓ_i` OF `c` ARE EQUAL AND CLEAN: `c` is at least `(r* − h) ℓ_i > 2 s ℓ_i` away from every mark of its level, and the cells that differ or are not clean lie within `s ℓ_i` of a mark.

(f) TWO MARKS OF ONE LEVEL `i` ARE AT LEAST `(r* − h) ℓ_i = (2S + 2r₀ + 2) ℓ_i` APART. For N and F because a new mark is not in `In_i`. A mark P of the level `l` is reached from a new mark `c'` of a finer level by going up one level at a time, so it lies within `ℓ_l + ℓ_(l+1) + … ≤ ℓ_l b/(b − 1)` of `c'`, and `c'` is not in its `In`: the distance is at least `r* ℓ_l − h ℓ_(l+1) − ℓ_l b/(b − 1)`, and `h − h/b ≥ b/(b − 1)`.

(g) PARENTS. Every mark `m` of a level `l`, except `B`, has an older mark `m'` of a level `≤ l` with `d(m, m') ≤ r_(m') + (h + 1) ℓ_l`. For N and F by the definition of `Σ_l`. For P by (a) at the level `l`, applied to the mark next to `c'`.
IF `m` IS EXPOSED ITS PARENT HAS THE SAME LEVEL `l`: a parent of a level `≤ l − 1` would cover it, since `h + 1 ≤ (h/2) b`. So every mark P of the level `l − 1` comes with TWO marks of the level `l`: the exposed one, which lies in its cell, and the parent of this one, at a distance at most `g ℓ_l`.

(h) THE PAIRS OF DIFFERENT MARKS P OF ONE LEVEL ARE DISJOINT: both members lie within `ℓ_l + g ℓ_(l+1)` of their mark of the level `l`, and `2 + 2g/b < 2S + 2r₀ + 2`.

(i) AT THE END NO FACTOR JOINS A CELL OF `Out` TO A CELL THAT IS IN `In` OR DIFFERS. Cells that differ lie in `In`, by (e). Two cells of one level in `Out_i` and `In_i` are more than `2 h ℓ_i` apart. A cell of `Out_(i−1)` and one of `In_i` are more than `(h/2) ℓ_(i−1) − r* ℓ_i > r₀ ℓ_i` apart, by the cover of the mark if this has the level `i`.
A cell of `Out_i` and one of `In_(i−1)` are more than `h ℓ_(i−1)` apart. A cell of the level 0 in `B` is farther than `r₀ ℓ_1` from `Out_1`.

### 2.3 Without failure the two copies are equal near `A`

At the end every cell of every `Σ_i` is revealed, and it is equal in the two copies. By (i) every factor that reads a free cell of `Out` reads otherwise free cells of `Out`, revealed cells that are equal, and cells of the level 0 that are equal. The notes "clean on this ball" are the same in both copies.
So the law of all free outer cells, given what is known, is THE SAME in the two copies. They are drawn equal. All cells of the levels `≥ 1` within `r₀ ℓ_1` of `A` are outer cells: they are farther than `r_m + h ℓ_1` from the marks of the level 1, and by (a) also outside the shells of all other marks.
Here nothing is left over. With a surface in ONE level the finer fields, integrated, join its two sides (section 4, row 5).

### 2.4 Failure is rare

TYPE N. When `c` is drawn, condition on all cells but those that (A2) leaves free. By (c) nothing is known of the finer ones among these; by (d) and (e) the hypotheses of (A2) hold. The law of `x_c` given what is known is a mean of the laws in (A2), so the values differ with a conditional chance at most `p`, whatever happened before.
Hence for every set `𝒩` of cells: all of them become marks N with a chance at most `p^|𝒩|`.

TYPE F. If `c` is a mark F, one of the two copies has at the end a cell of the level `i` within `s ℓ_i` of `c` that is not clean, while the level `i − 1` is clean within `(S + r₀) ℓ_i` of `c`, by (d). Call this event `E(c)`. For a set `ℱ'` of marks and ONE copy, `μ(E(c) for all c in ℱ') ≤ q^|ℱ'|`:
take a `c` of the finest level `i` in `ℱ'` and hold all cells but those of the levels `≥ i` within `S ℓ_i` of `c`. The other events read only held cells: at the same level by (f), else because they read levels `< i`. Use (A1), and go on.
Splitting `ℱ` between the copies, all cells of `ℱ` become marks F with a chance at most `2^|ℱ| q^(|ℱ|/2)`.

BOTH. A chance that is at most `X` and at most `Y` is at most `(XY)^(1/2)`: the cells of `𝒩` and `ℱ` become marks of these types with a chance at most `Θ^(|𝒩| + |ℱ|)`.

STRUCTURES. To a mark belongs a structure: itself, if it is of type N or F; its pair and the structures of the two members, if it is of type P. By (f) and (h) all members of one structure are different marks, so are those of the structures of different marks of one level. Let `z_i` be the largest value, over the cells `y` of the level `i`, of the sum of `Θ^(number of leaves)` over all structures that
can belong to `y`. The exposed member lies in the cell `y`: at most `b⁴` places. The other lies within `g ℓ_(i+1)` of it: at most `N₁` places. So

    z_T ≤ 2 Θ ,      z_i ≤ 2 Θ + b⁴ N₁ z_(i+1)² ,      hence  z_i ≤ 4 Θ  AT EVERY LEVEL, if 8 b⁴ N₁ Θ ≤ 1 .

THE NUMBER OF LEVELS IS GONE HERE. A coarse mark has very many fine cells on its surface, and most coarse marks have fine marks there. They cost nothing: a structure is counted from its LAST mark. Fine marks matter only where a chain of them crosses half the thickness of a coarser shell, and then there are two of them.

CHAINS. A failure gives, by (g), a chain `y_1, …, y_k` of marks of the level 1, `y_1` within `g ℓ_1` of `B`, steps at most `g ℓ_1`, the last one within `(g + S + r₀ + 1) ℓ_1 ≤ 2 g ℓ_1` of `A`. So `k ≥ w/g − 2`. There are at most `|A| N(2g) N₁^(k−1)` chains, each with the weight at most `(4Θ)^k`. Sum over `k`. ∎

## 3. The exchange of every level, with one rate

`F_i(U_i) = −log ∫ (weight of all finer levels) d(finer fields)`, with any values of the finer fields held beyond a ball.

T2. Let `U` be the field `V` of Theorem 1 for the levels below it. For two values `x, x'` of it on `A` and two values `y, y'` on `B`, all four arbitrary, clean off `A ∪ B`,

    |F(x, y) − F(x', y) − F(x, y') + F(x', y')|  ≤  C κ |A|² N(2g) (4 N₁ Θ)^(w/g − 2) .

PROOF. The derivative of `F` at a link `ℓ` is the mean, under the law of the finer fields given the coarse one, of a function `g_ℓ` of the finer cells near `ℓ`, `|g_ℓ| ≤ C κ` (REC 11.5 (1)). The group is connected: the left side is an integral, over a path from `x` to `x'`, of differences of such means with `y` and `y'`. Theorem 1 for each of the links `ℓ` that meet `A`, with the whole `A` in it, because `x` and `x'` are arbitrary on `A`: this is the second factor `|A|`. ∎

THE INDUCTION FROM THE FINEST LEVEL UPWARDS. Suppose the bound for all levels finer than `i`. (A2) at the level `i` then follows from

(N) UNIFORM CONVEXITY AT CLEAN FIELDS: on the product of the clean sets in a ball, in the coordinates of the tree gauge, `F_i +` the noise has a second derivative at least `c₂ κ`, for every clean coarse field.

In the ball of radius `s = M log κ` split off the outer quarter. (1) The held values beyond, at all levels, reach the derivative of `F_i` at a link in the inner part only across the outer quarter, on which `U_i` is clean: by the exchange of the next level at most `κ^C (4 N₁ Θ)^(b s/(4g) − 2)`, because a distance of `s/4` is `b s/4` spacings of the next level.
(2) The mixed second derivatives of `F_i` fall in the same way. (3) With (N) the values on the shell between are forgotten with the rate `c₁` of a uniformly convex potential with such a second derivative (Helffer and Sjöstrand on a product of convex sets, as in REC 11.7): `p ≤ κ^C e^(−c₁ s/4) +` the error of (1).

THE ORDER OF THE CHOICES. First `b`, a number that depends on the ratio `g/s` alone, which is at most 40 for `S ≤ 2s`, `s ≥ 6`: the exponent `b s/(4g) − 2 ≥ b/160 − 2` is at least 8 at `b = 2^11`, so the error of (1) is at most `κ^C Θ^7`, small against `Θ²`. Then `c₁ = c₁(b)`, then `M` with `c₁ M/4 ≥ 2C +` what `Θ` is to pay, then `κ ≥ κ*`.
The rate that comes out, per spacing of the level 1, is `log(1/(4 N₁ Θ))/g ≥ c₁/2000`: IT READS THE CONVEXITY OF THE LEVEL ITSELF AND NOT THE RATE OF THE FINER LEVELS. So nothing is lost from level to level, at any distance `w`. No tail of the finer potential is used at the surface, and no growth of `κ` from level to level.

THE OTHER ROAD. REC 11.8 (Theorem B) and 11.9, written at 05:11, prove the exchange up to the distance `κ²` with the tail of the finer potential and the running, and ask nothing of the field on the layer. The two proofs share (A1), (A2) in one ball and (N); they differ at the surface.
Theorem B was read against its text on 2026-12-27: it stands; the split of the sum for a normal cell belongs at `S + L/2`, because in (B3) the set `Q` is all free cells of `B(a, S)`.

## 4. Where the kernel beyond the separator is common, and what is left where it is not

For two laws `P, Q` of (seam, hidden) `D(P‖Q) = D(P_seam‖Q_seam) + E_P D(P(hidden | seam)‖Q(hidden | seam))`. The second term is zero exactly if the conditional kernels are the same.

| | the two laws | separator | kernels beyond it |
|---|---|---|---|
| 1 | the torus of the period `t` and two independent slices of the vacuum joined by the same bridges | the slices at `0` and `t/2` | COMMON. Full and seam divergences are equal (section 5) |
| 2 | the swap comparison of H1: one long torus, two short ones | the contact, both slices at each cut | COMMON; the divergence of the contact from two short tori to the long one is the mean change of the contact action less `A`: it grows with the number of cut plaquettes, while `A` may be small |
| 3 | the same | the slices on one side of the cuts only | NOT common: what is left is the ratio of the bridge kernels, (13g) to (13l) of `DOCS/WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md` |
| 4 | H6: Wilson's law with sources in the boxes | the links outside all balls of radius `R + j` | COMMON given the separator; the slots are independent (section 6) |
| 5 | two copies after the revealing of Lemma A, ONE level, the finer ones integrated | the surface of agreement in this level | NOT common: the logarithm of the ratio is the mixed difference of `F` across the surface, up to `κ^C e^(−c b ω)` for each cell of the surface, `ω` its width; it adds up along the surface, so no fixed width makes it small for every surface |
| 6 | the same, surfaces in ALL levels (section 2) | all `Σ_i` | COMMON, exactly |
| 7 | the field after a flat refill (roots 2907, 2911) and Wilson's field | the links off the box | the seam is untouched, `D_seam = 0`; the hidden part is a point mass, `D = ∞` |
| 8 | the field after a resampling of the box (root 2912) and Wilson's field | the links off the box | COMMON: the law is unchanged |

ROWS 7 AND 8 KEEP THREE THINGS APART. A refill of small energy EXISTS (roots 2907, 2911, kernel, for SU(2)). Its CHANCE under Wilson's law is exponentially small in the volume of the box, and its law is far from Wilson's: total variation at least `1 − e^(−c v)`, divergence of one scalar at least `(9/2)(−θ − log(1 − θ)) v`, `θ = 8^(−4)`
(section 6.2 of the page named in row 3). Its SEAM LAW is exactly Wilson's, if the seam is read off the box. So the rarity of the refilled field says nothing about the seam, in either direction. The refill enters a proof only as the point where the weight is compared (roots 2912, 1222qm: the chance of an event all of whose fields can save energy),
at every value of the outside, and never as a law.
THE CHOICE OF THE REFILL DECIDES WHAT A SEAM INSIDE THE BOX SEES (the page named in row 3): section 6.5 there gives a RANDOMIZED refill with the conclusions of root 2911 for which the likelihood ratio on the links of a seam that runs through the box is within `1 ± exp(−c R^(7/2))`; section 6.9 there gives the opposite, a repair that is flat on the paths of coarse squares of the seam and is seen by them with total variation at least `1 − 2 e^(−c J)` for `J` squares, though all kernels are positive. So `D_seam` of a refill is a property of the kernel that is chosen, not of the existence statement.

## 5. The cold box is the overlap of two opposite slices

`T ≥ 0` the transfer operator of Wilson's action on a slice with the three sides `2L`, gauge invariant functions, eigenvalues `λ₀ > λ₁ ≥ …`, `ψ₀ > 0` the first eigenfunction, `π = ψ₀²`. `Z(t × (2L)³) = Tr T^t`. `A(β, L) = 2 log Tr T^L − log Tr T^(2L)`.
Let `J_t` be the joint law of the slices at the times `0` and `t/2` on the periodic torus, `t` even, and `p₀(t) = λ₀^t/Tr T^t`.

T4. (i) The affinity of `J_t` with `π ⊗ π` is EXACTLY `p₀(t)^(1/2)`.  (ii) `A = log p₀(2L) − 2 log p₀(L)`, so `A/2 ≤ −log p₀(L) ≤ A`.  (iii) `1/p₀(L) − 1 ≤ e^A − 1` and `1/p₀(2L) − 1 ≤ (e^A − 1)²`.
PROOF. (i) `J_t` has the density `T^(t/2)(u, v)²/Tr T^t`, so the affinity is `∫ T^(t/2)(u, v) ψ₀(u) ψ₀(v)/(Tr T^t)^(1/2) = λ₀^(t/2)/(Tr T^t)^(1/2)`. (ii) `Tr T^t = λ₀^t/p₀(t)` and `p₀(L) ≤ p₀(2L) ≤ 1`.
(iii) `x = Σ_(k ≥ 1) (λ_k/λ₀)^L`, `y` the same with `2L`: `y ≤ min(x, x²)`, `e^A = (1 + x)²/(1 + y) ≥ 1 + x`. ∎

IN THE KERNEL, for SU(2) and with the product of the two marginals in the place of `π ⊗ π`: `AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D` has, with `V` the integral of the absolute difference of the two densities (twice the total variation) at the two faces of the slab of half the length, `1 − e^(−A) ≤ 2V` and `V² ≤ 8 (1 − e^(−A))` (`variation_to_defect`, `defect_to_variation`),
and the equivalence of the first premise with `V ≤ 1/100` at one coupling of each late interval (`low_iff_variation`, `wall1_of_variation`). T4 adds the exact affinity, the two-sided form with the factor 2 in the exponent, and the reading of the flux sectors.

AT `A ≤ 1/80`: the slices at the distance `L` of the long torus are within `.0126` of two independent draws of the vacuum in total variation, those at the distance `L/2` of the short one within `.1115`. CONVERSELY, if on the short torus the two opposite slices are within `τ` of `π ⊗ π`, then `A ≤ −4 log(1 − τ)`; `τ ≤ .0031` gives `A ≤ 1/80`.
So H1 asks, at EVERY rung `m`, on the torus of the fixed physical side `2 ℓ_conf` with `β_m → ∞`, that opposite slices forget each other. The boundary is periodic in all four directions. The sources are none. The order of the limits is fixed: volume and cutoff move along one sequence.

THE SECTORS OF THE TORUS ARE IN IT. `T` acts on all gauge invariant functions of the slice, those that are odd under the centre of SU(2) in one of the three directions too. The three lowest levels with one unit of electric flux are equal by symmetry, so by (iii) the energy `E₁` of one unit of flux on the slice of side `2 ℓ_conf` obeys
`E₁ ℓ_conf ≥ log(3/(e^(1/80) − 1)) > 5.47`. A weight without confinement at this length fails H1, whatever is known at clean fields.

WHAT A STEP OF BLOCKING DOES TO `A`. The kernels integrate to one, so the two partition functions are unchanged: `A(β_m, 2^m M)` is the swap defect of the weights of ANY coarser level `j` on the tori of the sides `2^j M`, `2^(j+1) M`. So with the class at every level from a coupling `κ*` on, H1 for all `m` becomes ONE statement without `m`: the weights of the class at the coupling `κ*` are cold on a box of a fixed side.
The exchange of sections 2 and 3 lives at couplings above `κ*`. It gives the class. It does not give this statement, which is the crossover.

## 6. The separators of H6 and the signed covariance

THE FACTORIZATION. Fix `j < R` and let `S` be the links outside the balls of the radius `R + j` about the `n` places. Under Wilson's law with the source `r Σ a_i X_i`, `X_i` the sum of the field over the box in the ball `i`,

    law = ρ(dS) Π_i K_i^S(du_i) ,    K_i^S = exp(β Σ_(p that reads the ball i) s(U_p) + r a_i X_i(u_i)) du_i / Z_i(S) ,

`du_i` Haar measure: one reference for all `S`. No plaquette reads two balls. The sources read the balls alone. With `V_i(S)`, `m_i(S)` the variance and the mean of `X_i` under `K_i^S`,

    jointExcessVar(S)  =  Σ_i a_i² (V_i(S) − E V_i)  −  Var( Σ_i a_i m_i ) ,        Cov(X_i, X_k) = Cov(m_i, m_k)  for i ≠ k .

SEPARATOR FORMULA. If the law is `ρ(ds) K_s(du) L_s(dv)` and the event `E` is read off `s`,

    Cov(F(s, u), G(s, v) | E)  =  ½ E[(m_F(S) − m_F(S')) (m_G(S) − m_G(S'))] ,   m_F(s) = ∫ F(s, u) K_s(du) ,

`S, S'` independent with the law `ρ(· | E)`. For `K_s = e^(A_s) ν/Z_s` the difference `m_F(s) − m_F(s')` is `∫₀¹ ( Cov_(K_t)(F_t, A_s − A_s') + E_(K_t)[F(s, ·) − F(s', ·)] ) dt`, `F_t = t F(s, ·) + (1 − t) F(s', ·)`: the second term is what a function that reads the shell adds.

| what | is the factorization exact? | what is left |
|---|---|---|
| separator, sources, reference measure | yes, for every `j` | nothing |
| an event read off the links outside radius `R + j` | yes | nothing |
| a charge cut that reads the shells `R + 1, …, 2R − 1`, at `j = 0` | yes | nothing |
| the same cut at `j > 0` | the cut of the slot `i` reads its ball and the separator. The law still factorizes: `K_i^S(· ∣ E_i)` in the place of `K_i^S`, and `ρ` gets the factors `K_i^S(E_i)` | the support of `K_i^S(· ∣ E_i)` moves with `S`: along the interpolation the edge of the cut gives a term that is no covariance |
| a cut that couples two slots | no | the ratio of the joint chance of the cut to the product |
| an observed history that reads a ball | only if its likelihood is a product over the slots | the likelihood, as an extra factor of `K_i^S` |
| the change `A_s − A_s'` | it is `−β` times the change of the plaquettes that read ball and separator | of the size `β R³`: each factor alone, bounded by Cauchy and Schwarz, is extensive |

NO CANCELLATION FOR MIRROR PAIRS. Let the separator be two opposite hyperplanes of sites of the torus and `θ` the reflection. Given the planes the two halves are independent and mirror images. So `m_(θF) = m_F` and

    Cov(F, θF)  =  Var m_F(S)  ≥  0 ,        |Cov(F, G)|²  ≤  Cov(F, θF) Cov(θG, G) :

the signed product is a square there. What the separator can predict of `F` IS the two-point function of `F` with its mirror image, at twice the distance.

T5, A NECESSARY CONDITION FOR H6. Let H6 hold, one place, `a = 32 c⁻¹ R^p/R⁴`. For every two opposite hyperplanes of sites that miss the ball of the radius `R + j`, `θ` the reflection in them,

    a² Cov(X, θX)  ≤  a² Var( E[X | links outside the ball] )  ≤  C_v + a² Var(X) C_lf e^(−γ R) .

PROOF. At `r = 0`, on `E`, `a² (Var X − V(S)) ≤ C_v`. The mean of `Var X − V(S)` is `Var m`; off `E` it is at most `Var X`. The half torus beyond the hyperplanes lies outside the ball, so its prediction has a smaller variance, and this is `Cov(X, θX)`. ∎
So H6 contains the upper bound of the two-point function of the renormalized field at the distance of the order `R`, at the rate `R^(−2p)` for the mean over the box, at every rung, with one constant. The signs `a_i` and any cancellation between slots cannot replace it. Any proof of H6 proves this first; the exchange across clean layers is one half of a road to it, the class below the length `R` the other.

UNDER H1 THE SEPARATOR PREDICTS LITTLE AT THE LENGTH `ℓ_conf`. Let `F`, `|F| ≤ 1`, read a slab of the thickness at most `L/2` of the long torus, `n₁, n₂` steps from its mirror image on the two sides, so `n₁ + n₂ ≥ L`. With `x` of section 5: `Var m_F ≤ x^(n₁/L) + x^(n₂/L) + 4x + x²`.
PROOF. In the basis of `T` with `f_kl` the elements of the slab operator divided by the power of `λ₀`, a matrix of norm at most one, `E[F θF] − (E F)² ≤ Σ_(l ≥ 1) |f_0l|² ρ_l^(n₁) + Σ_(k ≥ 1) |f_k0|² ρ_k^(n₂) + Σ_(k, l ≥ 1) |f_kl|² ρ_l^(n₁) ρ_k^(n₂) + y + 2 Σ_(k ≥ 1) ρ_k^(2L − thickness)`, `ρ_k = λ_k/λ₀ ≤ x^(1/L)`; the third sum is at most `2 Σ ρ_k^(n₁ + n₂) ≤ 2x`. ∎
This is a bound of a projected quantity on Wilson's law that needs the cold box alone. It is a statement at the length `ℓ_conf`; H6 speaks of the length `δ ≪ ℓ_conf`.

THE PROJECTED SCORE. For `T = X_i` the score of the interpolation, projected to `T`, is `E_t[ΔA | T] − E_t ΔA`; its mean square is at most that of the whole score. Its integral along the path is the symmetric divergence of the ends for the whole kernel, where the path is an exponential family; for the law of `T` it is not, since the path of these laws is no exponential family in `T`.
It bounds the change of `m_i` by `sup_t (Var_t X_i)^(1/2) (∫ E_t[(projected score)²] dt)^(1/2)`. The projected score is what `ΔA` can say about the box: the exchange of the class makes it fall with the width of the layer between the box and the separator wherever that layer is clean.

## 7. Programs

They test the geometry of the proof and a solvable model. None of them is a computation in SU(2).

`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/ro/mg/xs_fuzz.cjs` plays the drawing of section 2 with marks PLANNED to break it: chains that always run to the outer end of the shells, in one level or in all, in one dimension with 2 to 4 levels; in two dimensions with two levels there is one short run, without marks P. The proof uses the triangle inequality alone, no dimension. At every draw it checks (c), (d), (e), and at the end (f) to (i).

| `b` | levels | draws | marks | marks P (deepest) | violations |
|---|---|---|---|---|---|
| 22 (`S = 2`) | 3 | 1183237 | 34761 | 2760 (2) | none |
| 24 (`S = 2`) | 3 | 1037278 | 30730 | 2343 (2) | none |
| 22 (`S = 1`) | 4 | 315472 | 14001 | 1138 (3) | none |
| 4, below the bound of the proof | 4 | 742793 | 21166 | 3554 (3) | (d) 10 times, (g) 3 times |
| 3, below the bound of the proof | 3 | 958495 | 26339 | 5310 (2) | (d) 69914 times, (g) 5306 times |

The least distance of a finer revealed cell from a drawn cell was `10.63 ℓ_i` at `b = 24`, `S = 2`; (c) asks `3 ℓ_i`. The least distance of two marks of a level was `8 ℓ_i`, the value of (f).

`xs_chain.cjs` (same folder) computes, by elimination of the variables and without sampling, a model of block steps in one dimension with the values `±1`: the kernel `e^(a v m)`, `m` a mean of three finer values, the finest level with the weight `e^(K Σ U U)`.
The influence of the held coarse value at `0` across a layer of width `w` on which the coarse field is clean, on the level 1 beyond (`a = 4`, `K = 0.6`; evidence only, it is not SU(2)):

| levels | `w = 1` | `w = 3` | `w = 5` | `w = 8` | rate per spacing of the coarse field |
|---|---|---|---|---|---|
| 1 | 2.5e-2 | 7.3e-5 | 2.1e-7 | 3.3e-11 | 2.920 |
| 2 | 5.8e-2 | 7.0e-4 | 6.7e-6 | 6.1e-9 | 2.332 |
| 3 | 8.2e-2 | 1.6e-3 | 2.1e-5 | 3.1e-8 | 2.175 |
| 4 | 9.0e-2 | 1.8e-3 | 2.5e-5 | 3.9e-8 | 2.154 |
| 5 | 9.1e-2 | 1.8e-3 | 2.5e-5 | 4.1e-8 | 2.145 |
| 6 | 9.1e-2 | 1.8e-3 | 2.6e-5 | 4.1e-8 | 2.143 |

The rate settles as the levels are added; so it does at `a = 2.5`, `K = 1` (4.20, 3.45, 2.52, 2.24, 2.23, 2.24).
ROWS 5 AND 6 OF SECTION 4 in the same model: the level 1 held equal on a surface of 2 cells and different before it. The influence on the level 1 behind the surface is `0`, `1.7e-3`, `3.8e-3`, `4.2e-3`, `4.0e-3` for 1 to 5 levels if the finer levels are integrated, and below `1e-14` if they are held equal over the surface too.

## 8. What stays open, each at its place

1. (A1), WITH THE OUTSIDE HELD AT ALL FINER LEVELS. The chance of a rough place given a clean coarse field, one constant for all levels: REC 11.4 (by hand, one road), from the recursion of REC 5 and the coherent flux. Lemmas 1 and 2 of REC hold for joint outsides as they stand: hold more, so that at every finer level the free part is smaller by the range; the kernels of the free coarse links integrate to one.
2. (N), uniform convexity at every clean field, with one constant for all levels: the last arrow of REC 11.10.
3. With 1 and 2 the exchange is no open point any more, on either road. Before 1 and 2 are proved with constants free of the level, T2 is a conditional statement; for a fixed number of steps above Wilson's law both hold by hand (REC 11.7).
4. H1 at the rungs `m ≥ 2`. By section 5 it is one statement at a fixed coupling once the class is there: a box of a fixed side is cold for the weights of the class at `κ*`. No clean-layer argument reaches it: it is about the coupling at which clean fields stop being typical.
5. H6: the bound of T5 (the two-point function at one scale, one constant for all rungs), and the lower deviation of the conditional variance `V_i(S)` from its mean on one event `E`.
