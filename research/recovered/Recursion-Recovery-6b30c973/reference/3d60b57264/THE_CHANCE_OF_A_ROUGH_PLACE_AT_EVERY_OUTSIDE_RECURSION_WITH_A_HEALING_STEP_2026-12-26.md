# The chance of a rough place at every outside: a recursion with a healing step

2026-12-26, 23:50 EST; sections 11.6 to 11.10 of 2026-12-27, 04:05 to 05:20 EST; section 11.11 and the states of sections 4, 8, 10 of 2026-12-27, 06:25 to 06:35 EST; corrected 2026-12-27, 01:58 EST: statement H (section 4), the coarse field in section 6, statement E (section 7, now proved for SU(2)), section 8; sections 3 and 5 corrected 2026-12-27, 07:51 EST (lemma 2 needs a buffer between the event and the held links); sections 10, 11.10, 11.11 (K) and 11.12 brought up to date 2026-12-27, 09:45 and 10:26 EST ((G_L) has a proof); section 11 added 2026-12-27, 03:45 EST: the hole is resampled first, statement Q follows from the class by a moving mirror, and the step of the class is written out. Desk page: a proof on it is by hand unless a root is named. Each statement carries one of these words:
PROVED (the proof is written here and was checked by hand), TO BE PROVED (stated exactly, no proof here), COMPUTED (numbers, evidence only).

It answers one question that stands in four places (`hσ`, `regionFar`, `RareRuns.run`, `RareRuns.dirty`: table 2 of
`hand_20261210b/proofplan_1219/rp/plan_1224/AUDIT_ONE_STEP_1226.md`): how rare is a rough field at a level, given ANY field outside a ball?
It follows `DOCS/MULTISCALE_ESTIMATE_IN_THE_PLACE_OF_THE_FLOOR_2026-12-26.md` (its section 6 (a), (b), (c)) and the block step that carries
no isolated rough place (`rp/plan_1224/ANSWERS_AND_ROUTE.md`, 23:35 EST; found on two roads the same evening).

## 0. What failed, and what takes its place

| failed statement | why | in its place |
|---|---|---|
| every rough coarse cell pays a fixed cost at every level (the floor) | the turn of one block moves eight coarse links at the price `16 |a| B`: root 2893 | no floor; the chance `q_j(d)` below |
| a rough place is carried to the next level with a factor `λ < 1/4`, for every shape, by a path average | the corner `g₁+g₂+g₃+g₄ = 0` is reproduced exactly; every shape needs its own volume bound | a step that does not carry an isolated rough place: `λ = 0` |
| one healing step at a time closes at every outside | the distance `d` becomes `2d − R` with `R` the range of the kernel, so `d > R`, and one step heals only less than `R` | `m` steps at once: sections 3 to 5 |
| a large rough cluster shrinks from its boundary | a closed rough surface has no inside: section 4 | it is halved in each step |
| the coarse field is paid by a small ratio `a/κ` | the noise of the step itself has the exponent `c a r₁²`: both sides are linear in `a` | the coarse field is paid once, by `K` rough places far down: section 6 |

## 1. Letters

Levels `0` (coarsest) to `T` (finest). `W_T` is Wilson's weight, `W_j(V) = ∫ W_(j+1)(U) Π_ℓ k_ℓ(U, V_ℓ) dU`. Every link kernel is positive,
gauge covariant, measurable in `U` and continuous near clean `U`, `∫ k_ℓ(U, v) dv = 1`, and reads the links of `U` within the sup distance `R` of the doubled base point of `ℓ`. The law of the finest level is
Wilson's for every such choice. So the kernels are free to choose, and only their values at clean fields enter the class of a level.
`κ_j` the coupling of the level, `a_j ≤ a₊ κ_j` the sharpness of the step below it.

`f(P) = |ρ(V(∂P)) − 1|`. A plaquette is ROUGH if `f ≥ r₁`, a field is clean on a set if no plaquette there is rough. `r₁` is the radius of the class of the
levels up to a fixed factor. `B(P, d)`: the links within the sup distance `d` of `P`. An OUTSIDE is any value of all links off a ball.

    q_j(d) = sup over P and over all outsides of B(P, d) of the chance under the law of the level j that P is rough.

`q_j(d)` falls when `d` grows (the chance given less is a mean of the chances given more).

## 2. Rough places far apart multiply, at every outside (PROVED)

LEMMA 1. Let `P_1, ..., P_K` have mutual distances above `d + 1`, and let a set `S` of links contain all `B(P_i, d)`. Then at every value off `S`
the chance that all `P_i` are rough is at most `q_j(d)^K`.
PROOF. Condition on all links off `B(P_K, d)`. They hold the links of the other `P_i`. So the chance is at most `q_j(d)` times the chance that the first
`K − 1` are rough. Induction. ∎

## 3. Reading `m` levels down with a buffer

LEMMA 2 (buffered). Use link bases. Let `A` read only `B(P,a)`, let `d ≥ a + 2R` and observe any values `v` off `B(P,d)`. Use a product of normalized local link kernels, optionally mixed by the isolated repairs of `cubesOf` as in [the proof and range calculation](III-Healing-Locality.md). Then for m ≥ 1

    P_j(A | v off B(P,d)) ≤ sup_y E_(j+m)[ K^m_u(A) | u off B(2^m P,d_m) = y ],
    d_i = 2^i d − (2^i − 1) R,     a_i = 2^i a + (2^i − 1) R.

At a fixed fine field, integrating all but a set of observed links gives the mean over one common mark draw of the product on those links. Bits outside their read sets sum to one. The joint marginal splits across two disjoint sets with disjoint mark reads. At depth i the two supports are within a_i and beyond d_i, respectively. Since d_i − a_i ≥ 2R, their next mark reads are disjoint. Integrating the intervening fields preserves the separated product by induction. The composed exterior likelihood depends only on y. It weights both numerator and denominator of the conditional mean, proving the bound. The exterior likelihood identity alone still holds without a test buffer. For a test touching the rim use the conditional forward kernel given the pins, as shown in the linked note.

For a central plaquette take a=1. For the corner average with s=24, isolation distance 74, use R=128. Section 6 of the linked note gives the enlarged energy region for applying root 2920 when the hole has to be recentered.

THE CONE of `P` at the level `j + m`: the plaquettes within `(2^m − 1) R + 2^m` of `2^m P`, all that `V(∂P)` reads there. THE INNER BALL `B' = B(2^m P, d_m − d)`: for `p` in it the ball `B(p, d)` is free of the
outside. It holds the cone as soon as `d ≥ 2R + 2`. `N` is the number of plaquettes of the inner ball; it depends on `m`, `d` and `R` alone.

## 4. The healing step

THE KERNEL (roots 2914 and 2920; `rp/plan_1224/ANSWERS_AND_ROUTE.md`, 23:47 EST, items 1 to 3). A length `s`. Rough plaquettes at distances of at most `4s` are joined to clusters. A cluster of diameter below `s/2` is BYPASSED: a coarse site within `s` of it takes a base point at the distance `2s`, reached by one fixed path,
the same for all links at the site, and the links are means over paths between base points that stay `s − 3` away from the cluster. Every other link is the usual average, of range 3, also near a large cluster. The range is `R` about `6s`. Near clean fields the kernel is the old one. It is measurable in the fine field and
continuous near clean fields: no average that is continuous at every field can do this for SU(2) (item 1 there, by degrees).

LEMMA 3 (by hand, item 3 there). (a) A bypassed cluster leaves no rough place: a coarse plaquette near it is, up to conjugation, a loop of length `C s` that bounds a disc in the clean part. (b) The trace of any other cluster has at most half its diameter, plus 6.
So a cluster of diameter at most `d + 1` is gone after `log₂(d/s) + 2` steps; with `d = 2R + 2` and `s = 100` these are six.
WHY A LARGE CLUSTER IS ONLY HALVED. Put `−1` on the links in the direction 4 at the height 0 over the 3-box `|x_i| ≤ L`. The rough plaquettes are a closed surface, the boundary of the box. Its inside is clean, and a loop round the surface reads `−1` at every distance. A first version of this page let a rough cube lose a fixed length at its boundary
in each step; this field refutes that (computed: `s20a/bypass/sheet.cjs`). The halving is enough for all that follows.

STATEMENT H (deterministic; corrected). There are `c₃, c₄ > 0`, free of `m` and `D`, such that for `2^m ≥ C D`: let `u` be a field of the level `j + m` whose rough plaquettes in the
cone of `P` lie in one cube, let its energy `Σ f²` in the cone off the concentric cube of radius `D` be at most `c₃ r₁²`, and let THE SUM OF THE SQUARES of the distances of the coarse links that the `m` steps make in the
clean part of the cone from their means be at most `c₄ r₁²`. Then `P` is not rough.
THE FIRST FORM ASKED A BOUND `c₄ r₁` FOR EACH NOISE AND WAS FALSE. Take `U(1)` and the unit field at the finest level; let the first of the `m` steps give the links of the direction 1 the noise `+c₄ r₁` at the heights `0 ≤ x₂ < 2^(m−1)` and `−c₄ r₁` at the
next `2^(m−1)` heights. The flux at the top is `2^m c₄ r₁` (read: 0.16, 1.28 and 9.80 `r₁` at `c₄ = 0.01`, `m = 4, 7, 10`). With the sum of the squares the chain inequality of root 2904 gives constants free of `m`.
IN THE KERNEL since 2026-12-27, 06:02: root 2920 (`healed`), for a kernel that first repairs the fine field in a cube with a clean surface and then takes the usual average; with roots 2910, 2914, 2917, 2919 and 2921 to 2925. It allows any field in one ball of the cone.
Its numbers are free of the level and small: with the chance of the noise in section 5 the sharpness has to be of the order `10^188 · 16^(n₀)/r₁²` or more. THE NOISE IS MEASURED FROM THE GROUP ELEMENT NEAREST TO THE MEAN, not from the mean: the mean of group elements has a norm `t < 1`, `1 − t` at most the square of the spread, and at the threshold these squares add up to more than `c₄ r₁²`; root 2904 allows the square of the spread in every step, so the proof is the same. The chance of the noise for the kernel that repairs first is not written in Lean; it needs the three laws of `AverageLaws` for the mean of `cornerAverage` (root 2904), then root 2869.
What it rests on: the frames at the base points cancel in every closed loop (one frame for all links at a site), so `V(∂P)` is a mean of holonomies of loops of the size `2^m`
in the clean part, up to squares of small numbers; a loop bounds a surface off the cube (four dimensions); and the mean over the positions turns the flux of a surface into the energy without
a factor of the scale, as in section 3 of the multiscale page: `16^-m Σ_y (Σ_(p in square at y) f_p)² ≤ Σ_p f_p²`.

## 5. The recursion (PROVED from H and F)

Let `d ≥ 2R + 2`. For a field of the level `j + m` look at the rough plaquettes in the inner ball. Either two of them have a distance above `d + 1`, or all lie in one cube of radius `ρ₀ = d/2 + 2`.
With Lemmas 1 and 2 and Statement H

    q_j(d)  ≤  ν_j + φ_j + N² q_(j+m)(d)² ,

`ν_j` the chance that the sum of the squares of the noises in the clean part of the cone is above `c₄ r₁²`, at most `(2√2)^(N') exp(−a t c₄ r₁² / 4)` for every fine field of SU(2), `N'` the number of those links, `t ≥ 1/2` the norm of the means (for the repaired mixture condition on the finer field AND its marks, then the links are independent, with `k = a t` the mean of `exp(k n²/4)` is `Z(k/2)/Z(k)`, and `k^(3/2) Z(k)` rises with `k`);
`φ_j` the largest chance, over the outsides of `B(2^m P, d_m)`, of the event of Statement F.

STATEMENT F (COHERENT FLUX WITH ONE HOLE). The field is clean on the inner ball off one cube of radius `ρ₀`, and its energy in the cone off the concentric cube of radius
`D = ρ₀ e^(s*)` is at least `c₃ r₁²`. Its chance is at most `κ^C exp(−c κ r₁²)`. (Section 7.)

If `ν_j + φ_j ≤ g(κ_j)`, `g(κ) = κ^C exp(−c κ)`, `κ_(j+m) ≥ κ_j`, `4 N² g(κ_j) ≤ 1` and `q_(j+m) ≤ 2 g(κ_(j+m))`, then `q_j ≤ 2 g(κ_j)`. So from the finest level down

    q_j(d) ≤ 2 κ_j^C exp(−c κ_j)      at every level with κ_j ≥ κ* ,

with `c, C, d, κ*` free of the level, of the box and of the cut-off. No bound of the weight of a level at a rough field is used.

## 6. The coarse field is paid once (PROVED from H and F with fewer than `K` holes)

What the step of the class asks is the chance of a rough place of the fine field `U` of the level `j + 1` GIVEN a coarse field `V`, clean near `P`, any values elsewhere, and any values of `U` off a ball.
LEMMA 4. Let `N_V` be the number of coarse links that read the free links of `U`. For every event `A` on `U` and on all deeper levels

    P(A | V, outside)  ≤  e^(8 a N_V) P_(j+1)(A | outside).

PROOF. For SU(2) `k_ℓ(U, v) = exp(a Re tr(M* v))/norm` has its largest value at most `e^(4a)` times its least one, and its mean is one, so it lies between `e^(−4a)` and `e^(4a)`. ∎
Take for `A` that `K` plaquettes of the inner ball at the level `j + 1 + m` with mutual distances above `d + 1` are rough. By Lemmas 1, 2 and 4 its chance is at most `e^(8 a N_V) (N q_(j+1+m)(d))^K`.
`N_V` IS FREE OF `m`. So one fixed `K > 16 a₊ N_V / c` makes it at most `exp(−c κ K / 4)`, and then `m` is taken so large that fewer than `K` rough cubes are healed. What stays is
the noise and the coherent flux, with fewer than `K` holes and `V` clean near `P`.
CORRECTION. Given `V` the event of statement F is not rare: a `V` whose fluxes are just below `r₁` forces an energy of the order `R⁴ r₁²` in the cone, and the factor `e^(8 a N_V)` is not paid by `exp(−c κ r₁²)`. Statement F given `V` has two parts, both open:
(i) off the holes the energy is at most `C_V r₁²` outside a small chance; the field to compare with is the patch between the layer of `u` and a small field whose averages are `V`; the patch costs `a · O(1)`, so a first bound is `O(1)`, and then the energy falls by a factor in each of `C log(1/r₁)` layers where `V` is clean;
(ii) in that regime the quadratic form at clean fields decides what the flux of `V` forces at `P`. COMPUTED (`s20a/forced_flux`), evidence only: the largest response at one plaquette of the finer level over all `V` with fluxes at most one is 0.257 at `a = κ/16`, 0.273 at `a = κ`, 0.354 at `10 κ`, 0.661 at `30 κ`, 1.061 at `100 κ`.
So `a₊` has to stay below about 30, and for `a ≤ κ` a coarse field with plaquettes up to `2 r₁` forces at most `0.55 r₁` at `P`.

## 7. The coherent flux: reduction to three statements (PROVED from Q, E and the growth lemma)

Q (THE CLASS AT CLEAN FIELDS; TO BE PROVED FROM THE CLASS). `F = −log W`. There are `0 < c₂ ≤ C₂`, `C₀`, `c₅` free of the level: if `U = U'` off a region `G`, and both are `C₀ r₁`-clean within the distance `w` of `G`, then
`F(U) − F(U') ≥ κ (c₂ E_G(U) − C₂ E_G(U')) − C κ |G| e^(−c₅ w)`, `E_G` the energy of the plaquettes that touch `G`. For Wilson's weight it holds at ALL fields with `c₂ = C₂`, `w = 0`.
A remark on its proof. `LevelBounds.mixed` (root 2727) fixes the derivative of `F` at a link by the field near the link; along a path of clean fields this gives Q. Two clean fields with one boundary may differ by an
instanton and are then joined by no path of clean fields. The local terms have to be carried in the class (the tree form), or the reflection of an axis has to be used: a term proportional to the charge is odd under it.

E (FILLING). IN THE KERNEL FOR SU(2), 2026-12-27: roots 2907 (one cube) and 2911 (`exists_filling_of_box`). `B(R) = [−R, R]⁴`, `S(U; B)` the sum of `f²` over the plaquettes in `B`.
STATEMENT. There is `C` such that for every `k` and every field `U` of SU(2) on the links of `Z⁴` there is `U'` with `U' = U` on every link that is outside `B(2^(k+3))` or in one of its faces, and
`S(U'; B(2^(k+3))) ≤ S(U; B(2^(k+3))) − S(U; B(2^k)) + C min(D, D^(4/5))`, `D = S(U; B(2^(k+3))) − S(U; B(2^k))`.
PART 1, ONE BOX. A box of side `M` with two, three or four axes carries a field on its boundary with all plaquettes there at most `e/M²`, `e ≤ E` (for two axes: the product round the square is within `e` of the unit). Then the field extends to the box with all plaquettes at most `C(E) e/M²`, `C(E)` free of `M`. The links are not asked to be small.
Two axes: the product round the square is `exp H`; in a gauge on the boundary each of its links is `exp(±H/4M)`, and the linear interpolation has the constant curl `H/M²`. Three and four axes: a comb gauge on all faces but one makes their links at most `3e/M`, a second one the links of the last face. On the
boundary of the last face the two gauges differ by a map `g` from a surface of dimension at most two to `SU(2) = S³` whose steps are at most `C e/M`. Such a map misses a ball of a radius that depends on `E` alone (count: at most `6 (n+1)²` small balls cover its image, against `n³` disjoint ones). Stereographic projection from the centre of that ball
turns `g` into a map to `R³`, which is extended by linear interpolation. So ONE gauge makes all links of the whole boundary at most `C e/M`. In it the transfinite linear interpolation of the links, brought back to norm one, has the plaquettes asked for.
PART 2, MESH AND MEAN. In the shell between the two boxes take cubes of side `2^n` at the distance about `2^n` from the outer box, at a random position. Keep `U` on the edges, and fill squares, cubes and four-boxes by part 1. The product round a square of side `2^n` is at most the sum of `f` over it, so the filled layer costs at most `C 4^n Σ f²` over the
squares; a plaquette lies in a square of the mesh for a share of about `4^(−n) 2^n/A` of the positions, `A` the range of the position. The mean cost of the layers up to `2^n = M` is at most `C (M/2^k) D`. The core is one box if `D` is small. If `D` is large, stop at the side `M` and put the unit field in the core at the cost `C (2^k/M)³`. The best `M` gives `D^(3/4)`; the sum over the layers is simplest with `D^(4/5)`, and every power
below one serves lemma 5. WHERE THE GROUP ENTERS: a circle and a sphere in `SU(2)` can be filled.
FOR `U(1)` THE STATEMENT IS FALSE (a constant flux is conserved), so any proof has to use the group.
COMPUTED (`vf/desk_1226/filling_ratio.cjs`, 2026-12-27 00:07 EST), evidence only: on the 25 fields of least energy of section 8, `E(r)` the energy in the box of half side `r`, the ratio `E(r) / θ(r (E(r) − E(r−1)))` is at most 4.61 at every `r`,
and at most 3.16 for `r` below the half side of the box. For a field of least energy statement E gives this bound with `C_F`.

LEMMA 5, GROWTH (PROVED). Let `Φ(s) ≥ 0` be the energy of the field between the cube of radius `ρ₀ e^s` round the hole and the ball of radius `ℓ e^(−s)`. (`θ(t) = min(t, t^(3/4))`.) If `Φ(s) ≤ Λ θ(−Φ'(s))` for all `s ≤ s*`, `s* = 3Λ + Λ log(Λ/ε)`, `ε ≤ Λ`, then `Φ(s*) ≤ ε`, WHATEVER `Φ(0)` IS.
PROOF. `−Φ' ≥ (Φ/Λ)^(4/3)` and `−Φ' ≥ Φ/Λ`. The first brings `Φ` below `Λ` after the time at most `∫_Λ^∞ (Λ/x)^(4/3) dx = 3Λ`, the second below `ε` after `Λ log(Λ/ε)` more. ∎ On the lattice the radii are `8^i` and the derivative is the gap `D_i` between two of them: a sequence that stays below `K 4096^i` cannot have `a_i ≤ C D_i` and `a_i⁵ ≤ C⁵ D_i⁴` at every step (Lean text written, set 1222qm).

F FOLLOWS. With `Λ = 8 C₂ C_F / c₂` and `ε = c₃ r₁²`: at a field of the event Lemma 5 gives a pair of radii at which `c₂ Φ > 2 C₂ E_G(U')`, `U'` the extension from both boundary layers. By Q the weight is at most `W(U') exp(−κ c₂ ε / 2 + C κ |G| e^(−c₅ w))`. `U'` depends on the frozen links alone, and the
weight is at least `W(U')/C` on a set of the volume `κ^(−C|G|)`. Divide, and add over the radii. ∎ The distances: `d` so large that `(d − R) ≥ e^(s*) (R + 2)`, and then `m` with `2^m ≥ C ρ₀ e^(s*)`. All of them depend on `r₁`, `Λ`, `R` alone.

## 8. The base case: Wilson's law with no coarse field

Root 2860 does not give it: there a coarse field near the unit is given and acts as a mass. The base case asks `q_T(d) ≤ 2 g(κ_T)` for Wilson's law on a ball with ANY boundary.
IN THE KERNEL FOR SU(2) since 2026-12-27, 06:32: root 2927 (`su2_rough_chance_le`), on root 2926 (an event whose fields can all save energy is rare at every outside). For every `r > 0` there are `R` and `C` such that for every torus with sides above `2R`, every plaquette `p`, every set of links that holds the ball of radius `R` round `p`, every value of all other links and every `β ≥ 0`

    P( |U_p − 1| ≥ r | the other links )  ≤  C exp(−β r²/4) .

PROOF. (1) Let `δ = r²/2` and let `f(p) ≥ r`. If no change inside `B(8^(i+1))` round `p` lowers the energy by `δ` for any `i < n`, then `a_i = S(U; B(8^i)) − δ` starts at `δ` or above and satisfies both inequalities of lemma 5 at every `i < n`, by statement E; and `a_i ≤ C 4096^i` because `f ≤ 2`. For one `n = n(r)` this is
impossible. So every such field can save `δ` by a change inside one fixed ball. (2) Hold the other links and let `Y` be a field of least energy `S_min` over the ball. Every field with `f(p) ≥ r` has the energy `S_min + δ` or more. The fields whose links in the ball are within `c δ/R⁴` of those of `Y` have at most `S_min + δ/2`, and their Haar mass is a number that depends on `r` alone.
Divide. A larger set of free links: mean of means. ∎ The constant does not read `β`, the volume or the outside. The same holds for `exp(−λ S) h` with any positive factor `h` that moves by at most `e^A` over the links of the ball, with `C exp(A − λ r²/4)`.
IN ONE SENTENCE: a field of least energy on every ball of `Z⁴`, for its own boundary values, is flat.
SIMPLE CONNECTION IS NEEDED. For SO(3) an outside can force a line of `Z₂` monopoles through the ball. Its core is rough, and with its ends at opposite faces the chance that it passes near the centre does not fall with `κ`.
So for groups that are not simply connected `q_j(d)` is not small at every outside, at any level. (The end theorem for general groups, root 2374, asks `[SimplyConnectedSpace G]`.)

COMPUTED (`vf/desk_1226/relax_ball.c`, link by link descent of Wilson's action of SU(2) in the box `[−s, s]^4`, boundary links held; local minima, so evidence only). `D` the largest deficit at the centre, times `(s+1)^4`:

| boundary | s = 3 | s = 4 | s = 5 | s = 6 | s = 7 | s = 8 |
|---|---|---|---|---|---|---|
| Haar random | 11.7 to 15.2 | 2.5 to 3.4 | 1.1 to 1.3 | | 0.41 | |
| constant flux 0.1 | | | | 6.0 | | 10.8 |
| constant flux 0.2 to 0.3 | | 6.1 | 8.6 | 3.9 | | 0.81 |
| constant flux 0.4 | | | 5.0 | 1.1 | | |
| constant flux 0.6 to 1.5 | | 7.0 to 3.2 | 1.5 to 1.1 | 0.32 | | 0.22 |

Bounded over all runs from `s = 3` on by 15.2, and falling where the boundary flux times `s²` is large. That is the content of Lemma 5: the size at the centre does not grow with the energy at the boundary.

## 9. The stencil of the first layer probes

`SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md` shows that the laws of the centre given two fields on an ADJACENT layer can be far apart in total variation, and that copies of the stencil saturate it. No statement here is a contraction of laws in total variation. `q_j(d)` is the chance
of one event at a distance `d` that is a fixed large number, and the four statements left (H, Q, E, the step of the class) do not read the heads. So the stencil does not touch this recursion. It also gives nothing for the size of the heads: that is the page
`DOCS/THE_CENTRAL_FIELD_OF_THE_TWO_ELECTRIC_MAGNETIC_HEADS_2026-12-26.md`.

## 10. What is left, exactly

1. H, deterministic: IN THE KERNEL, root 2920 (`healed`), with roots 2919 and 2921 to 2925 beside it (section 4); the chance of its noise: by hand (section 5).
2. E, deterministic: in the kernel for SU(2) (roots 2907, 2911), its mirror image too (root 2913), and the resampling of a rough hole (root 2912); with E the first step of the recursion (section 8), which is in the kernel too (roots 2926, 2927).
3. Q: BY HAND FROM THE CLASS, section 11.3; the comparison of F with a hole needs no filled hole any more, section 11.1.
4. F GIVEN `V`: by hand from Q, the class at clean fields and the chance at every outside, section 11.4; not checked on a second road.
5. THE STEP OF THE CLASS from the level `j + m` to the level `j`, given that rough places are rare (sections 5 and 6), with the exchange across a clean layer: PROVED BY HAND for any fixed number of steps above Wilson's law (sections 11.6, 11.7), and with constants free of the number of steps from the class of the finer level at clean fields and the running of the coupling (sections 11.8, 11.9). The exchange has a second proof that needs neither a floor nor the running (`DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md`, read line by line by a second reader). The class at clean fields: BY HAND, one road, sections 11.11 and 11.12, with a threshold that falls with the coupling, conditional on the rest of one deterministic statement, (K_L) of section 11.12 on the least field over a clean coarse field. The other one, (G_L), a field that is far from the least one can save, is PROVED BY HAND, together with the uniqueness, the convexity and the fall in the energy norm of (K_L) (`DOCS/A_FIELD_THAT_CANNOT_SAVE_IS_THE_LEAST_FIELD_ONE_BLOCK_STEP_OF_SIDE_L_2026-12-27.md`, read line by line by a second reader). THE FIRST MISSING ESTIMATE of this road is now the same at the finer levels, where the action is the least energy `S_n` of a chain of `n` steps: the properties (P1), (P2) of that page for `S_n`, and finest plaquettes at most a negative power of `L` times the root of the coarse energy, all with constants free of `n`. The statement (G_m) of section 11.11 on rough places over many steps is not needed any more. In the kernel are the third order (root 2879), the form at the unit field (roots 2881, 2883, 2892), the passage of a mixed difference across a ring (root 2880), the chain energy (root 2904).
The recursion for `q` and the step of the class are ONE induction over the levels: F at the level `j + m` reads Q there, and the step of the class to the level `j` reads `q_(j+m)`. Neither reads the level `j`. So there is no circle.
WHAT WOULD REFUTE IT: chains of bounded energy with rough places at arbitrarily many levels under the healing step; a clean field with one hole whose energy away from the hole is kept by the class (a failure of Q or E); a base case that fails for SU(2), that is, a nonflat field of least energy on all of `Z^4`.

It serves the first clause of the statement on annulus orders (root 2371), through the rings of a ladder (root 2894, where the chance that a ring is not clean enters as `eta_j`), and the four-point clause (root 2718) through `hσ`, `run` and `dirty`.

## 11. Additions of 2026-12-27

### 11.1 The hole is resampled first (PROVED)

Statement F held a hole: a cube with any field in it. An outside field on the two sides of a hole can have shells of different degree, and then every field between them costs about `8π²` whatever is done off the hole. So no field with a hole is held any more.
Let `B'` be the inner ball, `N` the number of its plaquettes, `q = q_(j+m)(d)`, `ε = c₃ r₁²`, `F₀` the event that the field is clean on ALL of `B'` with energy at least `ε` in the cone, `φ₀` its largest chance over the outsides. For `p` in `B'` let `E₁(p)` be the event that the field is clean on `B'` off `B(p, d)` and has the energy `ε` there: it reads links off `B(p, d)` alone.
1. `P(p rough and E₁(p)) ≤ q P(E₁(p))`, by the chance at every outside of `B(p, d)`.
2. `P(E₁(p)) ≤ φ₀ + N q`: either the field is clean on all of `B'`, and then it is in `F₀`, or some plaquette of `B'` is rough.
So the event of statement F has a chance at most `φ₀ + N q (φ₀ + N q)`, and with section 5

    q_j(d)  ≤  ν_j + (1 + N q_(j+m)(d)) φ₀ + 2 N² q_(j+m)(d)² .

The comparison needed for `φ₀` is between two CLEAN fields that agree at the outside. IN THE KERNEL: root 2912 (`chanceOn_le_of_resampled`; `recursion_closes` with `10 N² g ≤ 1`). Its hypotheses are the chances `q` and `φ₀`.

### 11.2 The clean cut-off (IN THE KERNEL FOR SU(2), root 2913)

STATEMENT M (`exists_cut_off`, root 2913, entered on 2026-12-27 with probe and forged claim). There is `C` such that for every field `b` of SU(2) on `Z⁴`, every `k` and every `s ≥ 0`: if the plaquettes of `b` in the box `2^(k+1)` and not in the box `2^k` are at most `s`, there is a field `u` with `u = b` on every link of the box `2^k`,
`u = 1` on every link that is not an inner link of the box `2^(k+2)`, and every plaquette not in the box `2^k` at most `C s`. `s` may have any size and nothing is asked of `b` inside.
A gauge function on a lattice is any function and may jump, so a field with a charge is allowed, and off the large box it is the unit field itself.

### 11.3 Statement Q from the class, by a moving mirror (PROVED BY HAND FROM (a), (b), (c))

`F = −log W` of a level with the coupling `κ`, on a torus with even sides. `S(U)` the least energy of a chain of finer fields that ends at `U`: Wilson's energy of its finest field plus `α` times the squares of its noises.
(a) `F` does not change under gauge transformations and under the reflections in planes of sites (the symmetric averages of root 2799 have this).
(b) EXCHANGE. Let `A` be a set of links, and let the field be clean on the layer of width `w` round `A`. For two values `x, x'` on `A` that are clean with the layer and ANY two values `y, y'` beyond the layer
`|F(x, y) − F(x', y) − F(x, y') + F(x', y')| ≤ C κ |A| e^(−c w)`.
(c) SLOPE. At a field that is `9 C r₁`-clean within the distance `w` of a link the derivative of `F − κ S` at that link is at most `η κ`.

STATEMENT Q1. Let `Y` be `s`-clean, `s = C r₁`, and the unit field off a box of side `ℓ`. Then `|F(Y) − F(1) − κ S(Y)| ≤ C κ (η ℓ⁵ s + ℓ⁴ e^(−c w))` on every torus with sides above `C (ℓ + w)`.
PROOF. For an integer `t` let `R_t Y` be `Y` at `x₁ ≤ t` and the mirror image of this half at `x₁ ≥ t`. The mirror is a plane of sites, so every plaquette of `R_t Y` is one of `Y` or its image: `R_t Y` is `s`-clean.
Left of the box `R_t Y` is flat. Right of the box, at the distance `w`, it is `Y` and its image, with a flat layer of width `2w` between them.
One step: at `x₁ > t` the field `R_(t+1) Y` is `R_t Y` moved by `2 e₁`. After the gauge transformation by the transporters from `z − 2 e₁` to `z` the two fields have the same links in the direction 1, and the other links differ by two plaquettes, so by at most `2s`. The straight path between them is `9s`-clean. By (c) the change of `F − κ S` is at most `2 s η κ`
times the number of links that differ, at most `C ℓ⁴`. There are at most `C ℓ` steps on which the field changes. So `F(Y Y*) − F(1) = κ S(Y Y*) + O(κ η ℓ⁵ s)`, `Y*` the image.
By (b) with `A` the box of `Y` and the values `Y, 1` on it, `Y*, 1` beyond: `F(Y Y*) − F(1) = (F(Y) − F(1)) + (F(Y*) − F(1)) + O(κ ℓ⁴ e^(−c w))`, and by (a) the two brackets are equal. `S` has (a) and (b) as well. Divide by two. ∎
WHAT EACH HYPOTHESIS DOES. A number `κ E + μ · charge` has (b), (c) and not (a). A number `κ E + g |charge|` has (a), (c) and not (b). So neither can be left out, and no path of clean fields between two clean fields is used.

STATEMENT Q FOLLOWS. Let `U, U'` be clean on the layer of width `w` round `G` and equal off `G`, whatever they are beyond. By (b) the outside may be changed to the clean cut-off of statement M: `F(U) − F(U') = F(Y) − F(Y') + O(κ |A| e^(−c w))`, and by Q1 this is `κ (S(Y) − S(Y'))` with the errors of Q1.
`S(Y) − S(Y') ≥ c₂ E_G(U) − C₂ E_(G⁺)(U')`, `G⁺` the region `G` with a collar: take the least chain of `Y`, keep it off the cone of `G⁺` and fill the cone (root 2907); the energy of a chain pays for its coarse field (root 2904), and the least chain has in a region at most `C` times the energy of its coarse field near the region.
The recursion uses Q only with `κ ε / 2` against the errors, so an `η` that is small against `ε` and terms `C |G| log κ` do no harm.

### 11.4 The chance of a rough place given a clean coarse field (BY HAND; read line by line by a second reader, steps 1 and 2 completed)

`V` clean near `P`; `Tot(U) = F(U) − log K(V | U)`; fewer than `K` rough cubes (section 6).
1. A rough field cannot be nearly of least `F`: for every outside of a ball of radius `d` every field with a rough centre has `F ≥ min + c κ r₁² / 2`. If not, the fields within `c' r₁²` of it, which are rough at `r₁/2`, have a share of the weight of at least `κ^(−C) exp(−(c/2 + C c') κ r₁²)`, because `|∂F| ≤ C κ` at every field. This is more than `q(d) ≤ 2 κ^C exp(−c_q κ r₁²)` (section 5, read at `r₁/2`), if `c/2 + C c' < c_q`.
2. Let `Y` be of least `F` in the balls round the rough cubes of `U`, at the values of `U` off them. If `Y` is rough at a place within `d` of the rim of this region, step 1 for the ball round the place gives a field that differs from `Y` in the ball only and has `F` lower by `c κ r₁² / 2`: add the ball to the region and take the least field again. Every added ball is paid, so this ends. The last field `Y` is clean on the whole region and equal to `U` off it, and `F(U) ≥ F(Y) + n c κ r₁² / 2` after `n` balls. The noises over the links of `V` near the region cost `U` nothing less than zero.
3. Let `U*` be a clean fine field near `P` whose averages are `V` up to the noise (the set 1224jt gives it with plaquettes below any fraction of those of `V`). Q at the clean fields `Y` and `U*` joined over the layer gives `Tot(U) − Tot(U*) ≥ κ (c₂ E_G(Y) − C₂ E_(G⁺)(U*)) − α m(U*, V) − errors`.
Part (i) of section 6 follows with `C_V` free of `r₁`. For part (ii) the field is then near the background of `V`, and the second derivative at clean fields decides.

### 11.5 The step of the class, written out

STATEMENT C. Let the levels finer than `j` have the class (a), (b), (c), the bounds of the second and third derivative at clean fields, and rare rough places at every outside, also given a clean coarse field (sections 5, 6, 11.4). Then the level `j` has the class with THE SAME constants `C, c, η`.
The near part has its roots: 2879, 2881, 2883, 2892 (third order, form, sharpness). What has no proof is (b).

(1) IN TERMS OF A LAW. `∂F_j(V)/∂V_ℓ = E_V[g_ℓ(U)]`, `g_ℓ` the derivative of the noise at `ℓ`: it reads the fine links near `ℓ` and is at most `C κ`. The group is connected, so the mixed difference in (b) is an integral of `E_(V)[g_ℓ] − E_(V')[g_ℓ]` over `ℓ` in one of the two sets,
`V, V'` equal on the layer. So (b) follows from the decay, across a layer where `V` is clean, of the influence in total variation on the fine field near one link, with the factor `C κ` alone. A comparison of ratios would lose `e^(C κ)` and is not needed.
(2) FOR A FIXED NUMBER OF BLOCK STEPS ABOVE WILSON'S LAW it is proved by hand: sections 11.6 and 11.7. The constants depend on the number of steps.
(3) FOR THE GENERAL STEP the exchange with constants free of the level follows by hand from the class of the finer level at clean fields and the running of the coupling: sections 11.8 and 11.9. What stays open is the class at clean fields itself: section 11.10.
WHAT WOULD REFUTE IT: an influence across a clean layer that does not fall with its width at large `κ`, at one level above a potential that has the class.

### 11.6 Lemma A, surfaces of agreement (PROVED BY HAND)

SETTING. Finitely many cells with a metric; `N(t)` the largest number of cells in a ball of radius `t`. The cells are split into `A`, a layer `Λ` and `B`, with `dist(A, B) ≥ w`. `x = (x_c)`, each `x_c` in a probability space. A positive weight `W` is a product of factors, each reading cells of a set of diameter at most `r₀`.
`μ(· | x_B)` is the law of the other cells with the density `W`, `x_B` held. In `Λ` every cell has a set of CLEAN values. Numbers `s > r₀`, `d₀`, `S = s + d₀`.
(A1) For every `x_B` and every set `Z` of cells of `Λ` with mutual distances at least `4 S` and with balls of radius `S` in `Λ`: `μ(x is not clean on the ball B(z, s), for every z in Z | x_B) ≤ q₁^(|Z|)`.
(A2) Let `B(c, s) ⊂ Λ`. Hold clean values `u` on any set of cells of `B(c, s)` other than `c`, and clean values `ζ` or `ζ'` on the remaining cells at a distance at least `s − r₀` from `c`. The two laws of `x_c` under `W` restricted to clean values are within `p` in total variation.
`b` is the largest number of cells with mutual distances at least `S` in a ball of radius `4 S` (at most `9⁴` in four dimensions). `Θ = max(p^(1/2), (2 q₁^(1/(2b)))^(1/2))`, `Q = 2 N(2S + r₀) Θ`.
LEMMA A. If `Q ≤ 1/2`, then for every two `x_B, x'_B` and every `f` with values in `[0, 1]` that reads `x_A`:

    |μ(f | x_B) − μ(f | x'_B)|  ≤  2 |A| N(3S + r₀) Q^n,   n = w/(2S + r₀) − 2 .

PROOF. Two copies `x, x'` are revealed together, cell after cell, each with its own law. `R` the cells revealed so far, `D ⊂ R` a set with `x = x'` on `R ∖ D`, `K` a set on which both copies are known to be clean. At the start `R = D = B`, `K` empty.
STEP. Take a cell `c` that is not revealed with `S ≤ dist(c, D) ≤ S + r₀`. First draw for each copy whether it is clean on `B(c, s)`.
(i) Both are: add the ball to `K` and draw `x_c, x'_c` with the largest chance to be equal. The laws are those of `x_c` given the revealed values and clean on `K`. No cell of `D` is in the ball, so the revealed values there are equal and clean, and by (A2) the two values differ with a chance at most `p`, whatever has been revealed. If they differ, put `c` into `D` (type N).
(ii) One is not: reveal the whole ball in both copies and put it into `D` (type F).
STOP when no such cell is left, or when `D` comes within `2S + r₀` of `A` (failure).
WITHOUT FAILURE `x = x'` on `A` can be had: all cells at a distance between `S` and `S + r₀` from `D` are revealed and equal. A factor of `W` that reads a cell farther away than `S + r₀` reads only cells farther away than `S`. So the laws of the cells beyond this surface are the same in both copies, and they are drawn equal.
FAILURE. Call the cells of type N and the centres of type F marks. Two marks are at least `S` apart. Every mark is within `2S + r₀` of an earlier one or within `S + r₀` of `B`. So a failure gives a chain of `k ≥ n` marks from `B` to within `3S + r₀` of `A` with steps at most `2S + r₀`.
For a given chain and given types: the marks of type N have together a chance at most `p^(#N)`, step by step. At a mark of type F one of the two copies is not clean on its ball at the end of the drawing, and each copy has at the end its own law `μ`; among the marks of one copy a share `1/b` has mutual distances at least `4S`; so by (A1) and Cauchy–Schwarz for the two copies the chance is at most `(2 q₁^(1/(2b)))^(#F)`. Cauchy–Schwarz for the two types gives `Θ^k`.
The number of chains with types that end near `A` is at most `|A| N(3S + r₀) · 2^k N(2S + r₀)^(k−1)`. Sum over `k ≥ n`. ∎
The step (i) draws from laws restricted to clean values, the balls that are not clean are paid by the law of the whole field: no bound of a rough place given ALL revealed values is used, and there is none.

### 11.7 The exchange at a fixed number of block steps above Wilson's law (PROVED BY HAND, one road)

THE WEIGHT. One block step; for `m` steps the cells are blocks of side `2^m` that hold the fields of all levels between, and nothing changes but the constants. `V` the coarse field, `U` the fine one, the weight `exp(−κ E(U)) ∏_ℓ k(V_ℓ; M_ℓ(U))`, `M_ℓ` the mean of the paths over `ℓ`, `k` the normalised kernel with the sharpness `a = α κ`. For SU(2)
`−log k = a (2|M| − Re tr(V† M)) + O(log κ)`. Put `T(U) = E(U) + α ∑_ℓ (2|M_ℓ| − Re tr(V_ℓ† M_ℓ))`, a sum of terms that are not negative and read bounded sets. The tree gauge in every block, which is the unit at the coarse sites, changes neither `T` nor `V`.
`U⁰(V)`: the unit on the links inside a block, `V_ℓ` on the links from a block to the next one over `ℓ`.
COERCIVITY. If the plaquettes of `V` near a cell `c` are at most `r_V`, then in the tree gauge `∑_(e in c) |U_e − U⁰_e(V)|² ≤ C₀ (T_(c⁺)(U) + r_V²)` for EVERY `U`, `c⁺` the cell with its neighbours. For `V` a pure gauge `T_(c⁺) = 0` makes the field flat with averages `V`, so `U = U⁰(V)` in the tree gauge; there the second derivative of `T` is positive; the rest is compactness.
LEMMA G (the coarse field makes the fine one massive). For every `r > 0` there are `R = C log(1/r)`, `r_V` and `δ > 0` such that, `V` being `r_V`-clean within `R` of a cell `c`, every `U` with `T_(c⁺)(U) ≥ r²` can be changed within `R` of `c` so that `T` falls by `δ`.
PROOF. `a(ρ)` the part of `T(U)` within `ρ` of `c`. Put `U⁰(V)` within `ρ` and keep `U` beyond. Inside, `T` becomes at most `C r_V² R⁴`. The terms that read both parts are at most `C ∑ |U_e − U⁰_e|²` over the links near the cut, by coercivity at most `C₁ (a(ρ + C₂) − a(ρ − C₂)) + C r_V² R⁴`. If no such change saves `δ`, then `a(ρ − C₂) ≤ C₁ (a(ρ + C₂) − a(ρ − C₂)) + δ + C r_V² R⁴`,
so `a` grows by a fixed factor with every `2 C₂` from `r²` on, once `δ + C r_V² R⁴` is small against `r²`; but `a(R) ≤ C R⁴`. ∎ The outside is any field, and the group any compact connected one: without a coarse field the cut costs `C min(D, D^(4/5))` and needs root 2911 and a simply connected group.
(A1). By Lemma G and the chance of an event whose fields can all save (`setMean_le_of_saving`, root 2926, with `b = C R⁴ log κ` for the logarithms): the chance of `T_(c⁺) ≥ r²` is at most `C(r) κ^(C(r)) e^(−κ δ/2)` at every value of `U` beyond `R`. Clean at `c`: `|U_e − U⁰_e(V)| ≤ ρ₁` on its links, `ρ₁` a small number. By coercivity a cell that is not clean has `T_(c⁺) ≥ ρ₁²/(2 C₀)`.
Places far apart multiply (section 2). So (A1) holds with `d₀ = R` and `q₁ ≤ κ^(−M₁)` for every `M₁`, `κ` large.
(A2). In the coordinates `y_e = log(U_e U⁰_e(V)^(−1))`, `|y_e| ≤ ρ₁`, the potential has range `r₀` and a second derivative at least `c κ`, also when any of the coordinates are held. The set of clean values is a product of balls. For a measure of this kind the covariance of two functions falls like `e^(−c₁ dist)` (the operator of Helffer and Sjöstrand with an exponential weight; the walls of a product of balls have the good sign and act on one coordinate).
Move `ζ` to `ζ'` along a segment, and pass from Lipschitz to bounded functions by the conditional law of `x_c`, whose logarithmic derivative is at most `C κ`: `p ≤ κ^C e^(−c₁ s)`.
THE EXCHANGE. Take `s = M log κ`, `M = 20 C/c₁`. Then `Q` is a negative power of `κ` and `Q^n ≤ κ^C e^(−c w)` with `c ≥ c₁/5`, a number free of `κ`. A change of `V` beyond the layer changes only factors of `W` near `B`. `∂F/∂V_ℓ` is the mean of a function that is at most `C κ` and reads cells near `ℓ`. The group is connected, so for ALL values `x, x'` of `V` on `A` and ALL values `y, y'` beyond the layer

    |F(x, y) − F(x', y) − F(x, y') + F(x', y')|  ≤  κ^C |A|² e^(−c w) ,

for every `κ ≥ κ₀`, every volume, and every layer on which `V` is `r_V`-clean. This is (b), with `|A|²` in the place of `|A|`: it is used for sets `A` whose size is a power of `log κ`.
Outside theorems used: the representation of a covariance by Helffer and Sjöstrand for a uniformly convex potential on a product of convex sets. The library has the finite-range decay of the inverse of a coercive form (roots 1362, 2760).

### 11.8 Theorem B, the influence of held values with rough places allowed (PROVED BY HAND from (B1), (B2), (B3); read line by line by two other readers, one split and the choice of `S, L` corrected)

SETTING. `𝔹` a set of at most `κ^(C₀)` cells of `Z⁴` with the sup distance; all cells off `𝔹` are held. For a set `Λ ⊂ 𝔹` of free cells and a value `ζ` of all held cells there is a law `μ_Λ^ζ` of `x_Λ`, and holding a drawn value gives the law with this value held. A held configuration has a set `Bad(ζ)` of bad cells.
`S, L, D` are multiples of `log κ`, `D = S + L/2 + 1`. `φ_ζ(A, B)` is the least number of steps of a path from `A` to `B`, steps inside the balls `B(z, D)`, `z ∈ Bad(ζ)`, not counted. `φ¹_ζ` is the same with the smaller radius `S + D_F`, `D_F ≤ L/8`.
(B1) NEW BAD CELLS ARE RARE. Draw some free cells under `μ_Λ^ζ` and hold them. New bad cells lie within `S/2` of the drawn ones. Let `z₁, …, z_i` have mutual distances above `3S`. If only cells farther than `S/2` from `Bad(ζ)` are drawn, all `z`s become bad with a chance at most `q̂^i`; if any cells are drawn, the same for `z`s farther than `S` from `Bad(ζ)`. `q̂` is smaller than every power of `κ`.
(B2) THE FAR FIELD IS FORGOTTEN. Let no bad cell be within `S/2` of the free cell `a` (this is read off the held values in `B(a, S)`). Two held configurations that agree on `B(a, S)`, and are anything beyond, give laws of `x_a` within `p̂` in total variation.
(B3) TAIL. Let `Q` be a set of free cells, and let all other cells within the `φ¹`-distance `g` of `Q` be held, with equal values in two configurations that arise from `ζ` by holding drawn values. Then the two laws of `x_Q` are within `κ^(C_F) |Q| exp(−c_F min(g − 6S·i, w_F))`, `i` the largest number of new bad cells with mutual distances above `3S` and distances above `S` from `Bad(ζ)`. (For a weight of range `r₀` the bound is zero from `g = r₀` on.)
THEOREM B. Let `ζ, ζ'` agree off a set `𝔇` that holds all cells off `𝔹`. For every free cell `a`, with `φ(a) = φ_ζ(a, 𝔇)`,

    ‖ μ_Λ^ζ(x_a ∈ ·) − μ_Λ^ζ'(x_a ∈ ·) ‖  ≤  2 κ^(C₁) exp(−c min(φ(a), w₁)) ,

if `16 c ≤ c_F`, `16 c ≤ c₁`, `p̂ ≤ κ^C e^(−c₁ S)`, `c_F w_F ≥ c w₁ + C₂ log κ`, and `S, L` are chosen as below. `C₁ = A₀ + A₁ (c/c_F) C_F`, `A₀, A₁` free of `κ` and of `C_F`.
PROOF. UNITS. Join bad cells at distances at most `2S + L` to clusters. A POCKET is the set of the free cells within `S/2` of one cluster. The other free cells are NORMAL. Two pockets have a `φ¹`-distance at least `L/2`; on one pocket `φ` is constant. Units: the normal cells and the pockets. `ψ = 1` at a normal cell, `ψ = Ψ = 8 |𝔹| e^(c(L + 2D))` at a pocket.
Let `R` be the largest value of `‖law of x_u under ζ − under ζ'‖ e^(c min(φ(u), w₁))/ψ(u)` over all `Λ, ζ, ζ', 𝔇` and units `u`. It is finite, because `𝔹` is finite.
ONE STEP. Let `u` be a unit. List the other units `b₁, b₂, …` by their `φ¹`-distance `g_k` from `u` (for a normal `u = a` only their cells off `B(a, S)`; what is in this ball stays free), and draw them in this order in two copies, each with the largest chance to be equal given the equal values before. The first difference comes at `b_k` with a chance at most the mean, under `μ_Λ^ζ`, of the distance of the two laws of `x_(b_k)` with the values before it held in both.
Then `x_u` differs with a further chance `t_k`: at most `p̂` for a normal `u` by (B2), whatever the two values at `b_k` are, because nothing was held in `B(u, S)`; at most one for a pocket. It is also at most the tail (B3): for a pocket with `Q = u` and `g = g_k`; for a normal `u = a` with `Q` ALL the free cells of `B(a, S)`, because they stay free, and so with `g = g_k − S`. So with `v` the values before `b_k`

    ‖law of x_u‖  ≤  Σ_k E_v[ t_k R ψ(b_k) exp(−c min(φ_(ζ,v)(b_k), w₁)) ]  +  (the tail (B3) at the distance of 𝔇) .

THE DISTANCE LOSES AT MOST `g_k + 2D`: `φ_(ζ,v)(b_k) ≥ φ_ζ(u) − g_k − 2D` for ANY `v`. The drawn cells lie within the `φ¹`-distance `g_k` of `u` or in pockets that begin there, new bad cells within `S/2` of them, new free balls within `S/2 + D`. From the last point where a path to `𝔇` leaves this set on, its cost is the old one; and this point has a `φ_ζ`-distance at most `g_k + S/2 + D + 2` from `u`.
RARE PLACES. By (B1) the mean of `e^(6 c_F S i)` is at most `∑ (|𝔹| q̂ e^(6 c_F S))^i ≤ 2`. As long as no pocket was drawn, a normal cell lies in a pocket of `(ζ, v)` with a chance at most `|𝔹| q̂`.
SUMS. For a normal `u`: the terms with `g_k ≤ S + L/2` are paid by `p̂` and give at most `|𝔹| p̂ Ψ e^(c(S + L/2 + 2D))`; the others are paid by the tail and give at most `2 |𝔹|² κ^(C_F) Ψ e^(c(S + 2D)) e^(−(c_F − c) L/2)` and the floor `2 |𝔹|² κ^(C_F) Ψ e^(−c_F w_F)` against `e^(−c w₁)`. (A split at `L/2` leaves the terms between `L/2` and `S + L/2` unpaid: the tail starts at `g_k − S`.) For a pocket: normal cells with `g_k ≤ L/2` give at most `2 |𝔹| e^(c(L/2 + 2D)) ≤ Ψ/4`; everything else, other pockets too, has `g_k ≥ L/2` and carries the tail.
THE CHOICE OF `S` AND `L`. The exponents of the first two sums are `5cS + 3.5cL` up to a constant against `c₁ S` and `c_F L/2`. So let `S, L` solve `(c₁ − 5c) S = (C + 3 C₀) log κ + 3.5 c L + 8` and `(c_F/2 − 3.5c) L = (4 C₀ + C_F) log κ + 5 c S + 8`. With `16c ≤ c₁`, `16c ≤ c_F` the product of the two cross coefficients is at most `.36`, so there is one solution, and it is of the order `log κ`.
(Two rougher conditions, one for each sum, asked `L ≥ 2S` and `S ≥ .625 L` at `16c = c₁ = c_F` and had no solution; they are replaced.) Then each sum is at most a quarter of `ψ(u) e^(−c min(φ(u), w₁)) R`. The last term, the tail at the distance of `𝔇`, is at most `min(1, X) ≤ X^(c/c_F)` with `X` the bound of (B3); this costs `e^(cS)`, not `e^(c_F S)`.
If `φ(u) ≤ 2D + L + S` the claim holds with `κ^(C₁) = e^(c(2D + L + S))`. So `R ≤ R/2 + κ^(C₁)`. ∎
THE CHECK OF THE SUMS: `node theorem_b_sums.cjs` in `H/proofplan_1219/vf/desk_1226` (one second): 200000 random choices of the constants, no sum above its share; the split at `L/2` and the rates `9c`, `5c` in the place of `16c` fail there, as they have to; the slope of `C₁` in `C_F` is between 6 and 17 times `c/c_F`.
No bound reads the size of the lattice, the number of rough places or the values beyond. For a weight of finite range (B3) is empty, and the theorem holds with any `w₁`.

### 11.9 The exchange reproduces itself (BY HAND FROM THE CLASS AT CLEAN FIELDS AND THE RUNNING; read by a second reader, two details added)

HYPOTHESIS (b') AT THE LEVEL `j + m`, coupling `κ' = κ_(j+m)`: for a cell `a` and two fields `U, U'` of this level the change of `F` by a change at `a` alone differs between `U` and `U'` by at most `κ'^(C*) exp(−c min(φ_U(a, {U ≠ U'}), κ'²))`, `φ_U` with free balls of the radius `D* log κ'` round the rough cells of `U`. Nothing is asked of `U` or `U'`. For Wilson's action it holds because the range is one.
STATEMENT. Let the level `j + m` have (b'), the class at clean fields (N) and rare rough places, and let `κ_(j+m) ≥ κ_j + b` with a fixed `b > 0`. If `2^m ≥ A` and `κ_j ≥ κ*`, the level `j` has (b') WITH THE SAME `c`, `C*`, `D*`.
PROOF. As in section 11.5 (1) the change of `F_j` by a change of `V` at `a` is an integral of means of functions of `U` near `a`, at most `C κ`. So (b') at the level `j` is Theorem B for the law of `U` given `V`, `𝔹 = B(a, 2 κ_j²)`, `w₁ = κ_j²`, `𝔇` the cells near `{V ≠ V'}` and all cells off `𝔹`.
(B3) is (b') of the finer level: a cell of the level `j` is `2^m` cells wide there. The values on `Q` run through rough ones too, so the free balls at the rim of `Q` and at the rim of the far part cost `2 D_F`; the factor `1/2` in `c_F` pays for them. So `c_F = 2^m c/2`, `w_F = κ_(j+m)²/2^(m−1)`, `C_F = C* + C`. The floor: `c κ_(j+m)² ≥ c κ_j² + 2 c b κ_j`, and `2 c b κ_j ≥ C₂ log κ_j`. THIS IS WHERE THE RUNNING IS USED, and the only place.
The prefactor: `C_new = A₀' + A₁' 2^(−m) C*`, so `C* = 2 A₀'` is kept. The radius: `D` is `O(log κ)` with the same recursion. The rate: `c` is any number with `16 c ≤ c₁`, `c₁` the rate of the forms at clean fields; `16 c ≤ c_F = 2^m c/2` reads `2^m ≥ 32`, which is part of `2^m ≥ A`.
BAD CELLS. In the tree gauge let `T` be `F + the noise` near a cell, divided by `κ`, and `U⁰(V)` the field of section 11.7. A held configuration `ζ` on a set `H` is good at a cell `c` if `V` is clean within `S` of `c` and the field `Y` of least `T` on `B(c, S/2)` with the held values, `U⁰(V)` beyond, is on `B(c, 1)` within `τ₀ + C' κ^(−2/5) ∑_(b ∈ H) e^(−c'|b − c|)` of `U⁰(V)`. The bound grows with `H` and stays below `2 τ₀`: every cell is held once.
If the drawn values are within `κ^(−2/5)` of `Y`, the least field moves by at most `C' κ^(−2/5) ∑ e^(−c'|b − c|)` over the new cells, so no cell becomes bad. A single threshold for the values would not be kept: held values at the threshold can push the next one above it.
TWO DETAILS. The one field with the held values that Lemma G needs inside its cut is the patch `c ↦ Y_c(c)`, `Y_c` the least field of the cell `c`: it is within `2 τ₀` of `U⁰(V)` and has `T ≤ C τ₀²` per cell. And the sum in the definition of a good cell is read with half the rate, `e^(−c' |b − c|/2)`: a drawn value is compared with `Y_b(b)`, the change of `Y_c` with `Y_c(b)`; near the rim the two differ by up to `C τ₀`, which reaches `c` with the factor `e^(−c' |b − c|)`, `|b − c| ≥ S/4`, so `c' S/8 ≥ (2/5) log κ` is asked of `S`.
(B1), (B2). First, all cells of `B(a, S/2)` are within a fixed `ρ₂ ≫ τ₀` of `U⁰(V)` outside a chance `κ^C e^(−c κ)`, at every value beyond: Lemma G with `Y` in the place of `U⁰(V)` inside the cut, whose `T` is at most `C τ₀²` per cell; at the general level with the comparison Q of section 11.3 in the place of the energies, as in section 11.4. Then `T` is uniformly convex on what is left, by (N), and the far values act on `x_a` by at most `κ^C e^(−c₁ S)`, across the layer by (b') of the finer level.
So a drawn normal value is farther than `κ^(−2/5)` from `Y` with a chance `q̂ ≤ e^(−κ^(1/6))` (the far values move the mean by less than `κ^(−1/2)`), and `p̂ ≤ κ^C e^(−c₁ S) + e^(−κ^(1/6))`. Places far apart multiply (section 2). ∎
FOR A FIXED NUMBER OF STEPS ABOVE WILSON'S LAW all hypotheses hold (section 11.7), `w₁` is any power of `κ`, and no running is needed.

### 11.10 What stays open after this

(N) THE CLASS AT CLEAN FIELDS, as ONE theorem with constants free of the level: at every clean field, not at the unit field alone, the second derivative of `F_j` is near `κ_j` times that of the least chain energy, the third is at most `C κ_j`, both with a fall.
BY HAND, one road, CONDITIONAL: sections 11.11 and 11.12, with "clean" read at a threshold that is a negative power of `log κ`, from (K_L) and (G_L) of section 11.12. (G_L) has a proof by hand. What is left of it: the rest of (K_L) at the finer levels (section 11.12, WHAT IS LEFT), with constants that carry no power of `L` and do not see the number of levels, and the Lean text beyond what section 11.12 names under IN LEAN.
The order of one step of the induction: (q), (b), (N) at the finer levels, then (q) at the level `j` (sections 3 to 7, 11.1 to 11.4), then (b) (the page on the exchange through all levels, or 11.9), then (N) (11.11). No arrow reads the level `j` before it is proved there.
THE RUNNING `κ_(j+m) − κ_j ≥ b > 0` is read by 11.9 alone, for its floor. The second proof of the exchange and section 11.11 read only that all couplings are at least `κ*`. The sign of the running is still needed where a statement counts levels: the first clause of root 2908.
IN THE KERNEL of these: the third order of one group of steps (root 2879), the form at the unit field (roots 2881, 2883), the sharpness (root 2892), healing (root 2920).
WHAT WOULD REFUTE 11.9: a finer potential with (b') and (N) for which the law of `U` given a clean `V` keeps the influence of a far value; that is, a failure of (B2), a finite computation on a ball of radius `S`.

### 11.11 The class at clean fields, at a threshold that falls with the coupling (BY HAND, CONDITIONAL ON (K) AND (G_m), one road, written on 2026-12-27 at 06:25; steps 1 and 3 read by a second reader at 07:05, one term added; section 11.12 has the form without (G_m))

LETTERS. `x = log κ`; "polylog" is a power of `x` that may depend on `C₅`. `w₀ = x²`: wider than every multiple of `log κ` that the exchange asks, with room for powers of the number of steps.
A field is `t`-CLEAN in a region if its plaquettes there are at most `t`. `T_c = x^(−P_c)` is the domain of the class. A place is ROUGH if a plaquette there is above `T_r = x^(−P_r)`. A GROUP is `m` steps with `2^m = x^(C₅)`.
The numbers are chosen in this order: absolute constants, `P_c`, `P_r > P_c`, `C₅`, `κ*`. Why the threshold falls: in a ball of the radius `w₀` a `T_c`-clean field is near the unit in one gauge only if `w₀ T_c` is small.
`G_j = F_j − κ_j S_j`, `S_j` the least chain energy, `κ_j` fixed by the form at the unit field. `g_j(t)` is the least number with `|D²G_j(V)[ℓ, ℓ']| ≤ κ_j g_j(t) (1 + |ℓ − ℓ'|)^(−20)` for all links at a distance at most `w₀` from each other and all `V` that are `t`-clean within `w₀` of them. Links farther apart are the business of (b).

THEOREM N (conditional on (K) and (G_m)). There is `κ*` such that on every torus, for every number of levels and every ladder whose couplings are all at least `κ*`, every level `j` has, with constants free of the level:
(q) at every outside farther than a polylog from a place, the place is rough with a chance at most `exp(polylog − c κ T_r²)`;
(b) the exchange of section 11.3 across a `T_c`-clean layer of a width at least `w₀`;
(N) `g_j(T_c) ≤ κ^(−1/4)`, and `|D³F_j(V)| ≤ C κ` at `T_c`-clean `V`.

THE TWO INPUTS WITHOUT A WRITTEN PROOF. Their constants have to be at most POWERS OF `m`, none of them a power of `2^m`.
(K) THE CLASSICAL TOWER over `T_c`-clean coarse fields, a deterministic statement. The least chain over `V` is unique up to gauge; over a `t`-clean `V` its finest plaquettes are at most `λ_m t`, `λ_m ≤ C 4^(−m)`, `C` at most a power of `m`; its change with one coarse link, THE LIFT, has at the finest level a curl at most `C 4^(−m) e^(−c dist)`; a chain near it with an energy at most `S_j(V) + δ` is within `(C δ)^(1/2)` of it in the energy norm, and the third derivative of the energy is bounded in this norm; `S_j` has the exchange (b).
THE RATE IS FALSE FOR THE STAPLED AVERAGE (found 2026-12-27, 07:51): already at the unit field a jump of the coarsest current at a coarse corner is passed on with the factor exactly `7/24` for each level, so some finest curl is at least `c (7/24)^m`, more than `C 4^(−m)`. `λ_m ≤ C 4^(−m)` can hold only for averages with one frame for each coarse site, as in root 2904 and in section 11.12. This is a second reason for the step of section 11.12.
In the kernel: a fraction `ε` from a depth `m₁(ε)` on, without a rate (root 2958), the energy of a chain pays for its coarsest field (root 2904), lifts with sizes free of the depth (root 2828), the tower at the unit field (roots 2486, 2499, 2503, 2516).
(G_m) OVER A CLEAN COARSE FIELD A CHAIN THAT IS ROUGH OR FAR CAN SAVE. Let the level `j + m` have (q), (b), (N). Let `V` be `T_c`-clean within `R` of a cell, `R` a power of `m` times `log x`, and let anything be held farther away, at all levels of the group. Then every chain over `V` whose finest field is rough near the cell, or which is farther than `T_c/C` from the least chain near the cell, can be changed within `R` of the cell, at a polylog of links, so that `F_(j+m)` plus the noises falls by `c κ T_r²`.
For a fixed number of steps above Wilson's law this is Lemma G of section 11.7. THE PLAN OF A PROOF FOR A GROUP; it is a plan, the proof is not written:
(1) The energy within `ρ` grows by a factor with `ρ`, as in 11.7. The energy is `c₂` times that of the finest field after it is made clean (steps 1 and 2 of section 11.4), plus the squares of the noises, plus `c T_r²` for every rough place. A rough place may move the averages near it by a number of the order one while it pays only `c T_r²`, so the cut must not pass near many of them. It has `2^m` positions in one coarse layer; with `d` the radius of (q) there is one where the rough places within `d` of the cut cost a small part of the energy of the layer, if `2^m ≥ C d⁵/T_r²`. The field is refilled at the cut by root 2911, once for each level.
(2) So a chain that cannot save has a small energy near the cell. If it is rough at `p`, put the clean field there, which gains `c κ T_r²`, put the noises above it to zero, level after level, and return to the old field at a height `h`. A change in a ball of radius `d` moves the averages at the height `h` by `C (d/2^h)³`. So the return costs `C κ (d/2^h)²` for each rough place, also when there are many of them, and twice the product with the old noise at this height. If at every height this were more than half of what is gained at `p` and by the noises put to zero, the sum of the squares of these noises would grow by a fixed factor every few levels and pass its bound within `C P_r log x` levels. This asks `C₅ ≥ C P_r`.
(3) In (2) the averages above a rough place have to stay away from zero: for the old chain by healing (root 2920), for the new one by the repair.

STEP 1. LEMMA D, DENSITIES BY FOUR MIRRORS (PROVED from (a) and (b)). Let `G` be a function of the fields on a torus with even sides, `G(1) = 0`, invariant as in (a) and under translations, with the exchange (b) at `t`-clean fields. For `n` in `Z⁴` let `R_n U` be the field `U` at `x_a ≤ n_a`, `a = 1, …, 4`, continued by its mirror images, and

    Γ_n(U)  =  ∑_(e in {0,1}⁴) (−1)^(|e|) G(R_(n+e) U) .

If `U` is `t`-clean, and flat off a box that is small against the torus, then `16 G(U) = ∑_n Γ_n(U)`; and a change of `U` farther than `2 w₀` from `n` that leaves it `t`-clean leaves `Γ_n(U)` as it is. Both hold up to `κ^C e^(−c w₀)`.
PROOF. Every plaquette of `R_n U` is one of `U` or its image, so all fields here are `t`-clean. In one direction the sum over `n_a` telescopes, from the flat field to `U` with its image far away, and by (b) and the mirror symmetry the last one has twice the value `G(U)`. Four directions give 16. Now let the field change farther than `w₀` from the mirror. `R_(n+e₁) U` and `R_n U` have the same field left of the mirror and the same image right of it, moved by `2 e₁`.
By (b) the effect of the change is read off the field near the change, so it is the same in both and drops out of the difference; so does the effect of the image. The difference has (a) and (b) again in the other directions. ∎
So `G` is a sum of gauge invariant functions, each of which reads the field near one place. In the radial gauge at `n` this gives, with an absolute number `a₀`:
(i) `|F(Y) − F(1) − κ S(Y)| ≤ κ ℓ⁴ (x^(a₀) g(2s) s² + κ^C e^(−c w₀))` for an `s`-clean `Y`, `w₀² s` small, that is flat off a box of side `ℓ`. This is Q1 with `ℓ⁴` for `ℓ⁵` and with `g` in the place of the slope (c).
(ii) Along two lifts through a group `|D²G_(j+m)(U)[Y₁, Y₂]| ≤ κ x^(a₀) g_(j+m)(t) (1 + 4^m t)` at `t`-clean `U`: at each of `16^m` places the two curls give `(4^(−m))²`, and the commutator of the two lifts, of the size `(2^(−m))²`, meets the slope, of the size `t`. (The second term was found in a second reading; the page had left it out.) In step 3 the finer field is `(2 λ_m t + s)`-clean, so the factor is bounded because `λ_m ≤ C 4^(−m)`; with `2^(−θm)`, `θ < 2`, it would be a power of `2^m`.
Along three lifts the third derivative gets the factor `x^(a₀) (g + 4^(−m))`.
WHAT THE MIRRORS PAY FOR. A second derivative that is zero on gradients and has small entries that fall does not have (ii) for these reasons alone: the symmetrized form `∑ b ∪ y ∪ dy'` with a constant `b` has them all, and along lifts it grows like `2^m`. It changes its sign in a mirror.
CHECK: `node four_mirrors.cjs` in `H/proofplan_1219/vf/desk_1226` (a few seconds), an abelian field in two and three dimensions: the identity holds to all digits, a change at one link moves only the `Γ_n` at distance one, and for the control, the form `y ∪ dy` in three dimensions, the sum of the `Γ_n` is zero while `G` is not.

STEP 2. OVER A CLEAN COARSE FIELD THE CHAIN STAYS AT ITS LEAST CHAIN (from (G_m)). Let `V` be `T_c`-clean within `2 R` of a cell, anything beyond, and let the level `j + m` have (q), (b), (N). Outside a chance `κ^(−M)` the finest field of the group is `T_r`-clean near this cell, and the chain is within `κ^(−1/2) polylog + x^(a₀) T_c g` of the least one.
An event all of whose fields can save is rare at every outside (root 2926 for Wilson's law; the same proof for `F_(j+m)` plus the noises, because their derivative is at most `C κ` at every field). So by (G_m) the finest field is `T_r`-clean and the chain within `T_c/C` of the least one, outside a chance `exp(polylog − c κ T_r²)`. At such chains `F = const + κ S` up to `κ^(3/4) polylog`, by 1 (i) and the cut-off of section 11.2.
So a chain with an energy `κ^(−1/5)` above the least one is rare, by (K) the others are within `κ^(−1/11)` of the least chain, and there the potential is uniformly convex, by (N) and (K). Its least point is moved from the least chain by the slope of `G`, at most `x^(a₀) T_c g` in the energy norm, and the law stays within `κ^(−1/2) polylog` of it.

STEP 3. THE CLOSENESS COMES BACK. Let `V` be `t`-clean within `w₀` of `ℓ, ℓ'`, `t ≤ T_c`; by (b) and the cut-off of section 11.2 it may be flat farther away. `Φ = κ Ψ + G_(j+m)`, `Ψ` the energy of a chain over `V`. Move `V` at one link by `X_a`, the chain by the lift `Y_a` at the least chain, `Z_a = (X_a, Y_a)`. Translations leave Haar measure as it is, so

    D²F_j(V)[X₁, X₂]  =  E_V[ D²Φ[Z₁, Z₂] ]  −  Cov_V( DΦ[Z₁], DΦ[Z₂] ) .

The part of `κ Ψ` in the mean is `κ D²S_j(V)[X₁, X₂]` at the least chain; by step 2 it moves by at most `κ^(1/2) polylog + κ x^(a₀) T_c g`. The part of `G` is at most `κ x^(a₀) g` by 1 (ii). `DΨ[Z_a]` has no first derivative in the chain at the least chain, that is what a lift is, so `κ DΨ[Z_a]` fluctuates by a polylog; `DG[Y_a]` fluctuates by at most `κ^(1/2) g polylog`. With `g_(j+m) ≤ κ^(−1/4)` in the square:

    g_j(t)  ≤  2 x^(a₀) g_(j+m)(2 λ_m t + s)  +  s ,        s = κ^(−1/2) polylog .

After `k` groups the argument is at most `(2 λ_m)^k T_c + 2 s`, so `log κ/(2 log(1/(2 λ_m))) + 1` groups bring it to `3 s`. There `g ≤ s`: the form at the unit field has this rate (roots 2881, 2883, 2892; the rate is in the proof of 2883), and the third derivative carries it over the distance `3 s`. If the finest level comes first, `G = 0` there. So

    g_j(T_c)  ≤  κ^(−1/2 + ω) polylog ,        ω ≤ (a₀ + 1)/(4 C₅) ≤ 1/8   for `C₅ ≥ 2 (a₀ + 1)` .

The third derivative comes from the same formula differentiated once more: the finer level enters with the factor `x^(a₀) (g + 4^(−m)) ≤ 1/2`, so `C` is twice the number of the energy `Ψ`.

STEP 4. ROUGH PLACES AT EVERY OUTSIDE. Sections 3 to 7 and 11.1 with `r₁ = T_r`: the radius of the growth lemma is a power of `1/T_r`, healing asks `C log(1/T_r)` levels, at most `m`, and the cone has a polylog of plaquettes. The errors of Q are at most `κ^(3/4) polylog`, against `κ c₃ T_r²`. So `ν_j` and `φ₀` are at most `exp(polylog − c κ T_r²)`, and the recursion of section 11.1 closes.

STEP 5. THE EXCHANGE is Theorem 1 of `DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md` with cells of one group, `b = 2^m`. Clean at a cell is: within `T_c/C` of the least chain over the coarse field cut off round the cell at a fixed distance. So a cell that is clean over a `T_c`-clean field holds `T_c`-clean fields again. Its (A1) is step 2; its (A2) is the uniform convexity on a product of balls, from (N) and (K); `8 b⁴ N₁ Θ ≤ 1` holds because `Θ` is a negative power of `κ`. The layer of (b) can have the width `w₀`, no power of `1/T_r`: over a clean coarse field a rough place is rare within a distance counted in coarse cells, and the ball of the radius of (q) fits into one coarse cell, because `2^m` is chosen after that radius.

STEP 6. THE ORDER. At the finest level `G = 0`, the range is one, and (q) is section 8 with `r = T_r`, where `R` is a power of `1/T_r` and `C(r) = exp(polylog)`. Let all levels finer than `j` have (q), (b), (N). Then `j` has (q) by step 4, (b) by step 5, (N) by steps 2 and 3. Fewer than `m` levels above the finest one the steps hold with `G_(j+m) = 0` and a shorter group. ∎
CHECK of the order of the choices: `node falling_threshold.cjs` in the same folder. For sample constants (`a₀ = 12`, `C₅ = 26`, the rate `4^(−m)`) the recursion ends below `κ^(−1/4)` from `log κ` of the order `6·10³` on; the control, a group with too few steps, does not close. So `κ*` is a very large number, and nothing here speaks of couplings below it.

WHAT IT REPLACES. With a threshold `x^(−p)` and the slope bound that follows from it alone, Q1 asks `p > 2 + 5a` for boxes of the side `x^a`. The side is the radius of the growth lemma, a power of `1/T_r` with an exponent above 16, so this condition cannot be met. Step 3 is what takes its place: the curvature of the background contracts, and `G` is small at every clean field, not in proportion to the threshold.
A SHORTER ROAD: section 11.12 replaces the group by one step, and with it (G_m) on rough places by one line.
WHERE A READER SHOULD START: section 11.12, then (K). A constant that is a power of `2^m` is a power of `x` with the exponent `C₅`, which is chosen after `P_c`: it would break the order of the choices.
WHAT WOULD REFUTE IT: at large `κ` a `T_c`-clean field where `D²F_j` and `κ D²S_j` differ by a fixed fraction of `κ` while the finer field stays near its least chain. For one group above Wilson's law this is a finite computation.

### 11.12 One step of side `L` in the place of a group (2026-12-27, 07:20; lemmas 6 to 9 and the recursion PROVED BY HAND; the classical statements by hand on two further pages)

WHY. In (G_m) the rough places are hard because all `m` steps of the group read them. The kernels are free to choose (section 1). ONE step of side `L = 2^m` whose frames are drawn at random reads a small ball so weakly that (q) alone pays for a rough place over ANY coarse field. No statement (G_m) on rough places is needed then.

THE STEP. `U` is the field of the finer level with the weight `exp(−F)` and the coupling `κ`, `x = log κ`; the coarse sites are `LZ⁴`, `L = x^(C₅)` a power of two. `B_y` is the cube `|z − y| ≤ 3L/2` round a coarse site, `b_y` the cube `|z − y| ≤ L/2` with product weights `w_y` (half at the ends, sum one). Fields are unit quaternions, `f(p) = |U(∂p) − 1|`.
1. FRAMES. For every `y` a field `s_y` on the sites of `B_y` is drawn with the density `exp(−μ Q_y(U, s_y))/Z_y(U)`, where `Q_y(U, s) = ∑ |s(z)^(−1) U_e s(z') − 1|²` over the links `e = (z, z')` of `B_y`.
2. THE FIELD. For `ℓ = (y, y')`, `y' = y + L e_ν`, let `M_ℓ = ∑_z w_y(z) s_y(z)^(−1) U(z → z + L e_ν) s_(y')(z + L e_ν)`, straight lines, not projected. `V_ℓ` is drawn with the density `exp(2a Re(M_ℓ* V_ℓ))/z(a |M_ℓ|)`.
The law of `U` stays as it is. `Q_y` does not see a constant rotation of `s_y`, so the law of `V` is gauge invariant although no base point is chosen. The range is `3L`, and a mirror of the coarse lattice maps the step to itself. `𝒦(U; s, V)` is the product of all these densities, and `F_j(V) = −log ∫ exp(−F(U)) 𝒦(U; s, V) ds dU`.

LEMMA 6 (THE STEP HARDLY SEES A SMALL BALL). Let `U = U'` off the links within `d` of a place, `1 ≤ d ≤ L`. For ALL `s` and `V`: `|log 𝒦(U; s, V) − log 𝒦(U'; s, V)| ≤ C (μ d⁴ + a (d/L)³)`.
PROOF. Each of the links concerned lies in at most `4⁴` cubes `B_y` and moves `Q_y` by at most 4, so `log Z_y` by at most `4μ`. A straight line from `z` with the weight `w_y(z)` meets the ball with a weight at most `C (d/L)³`, so `M_ℓ` moves by at most `C (d/L)³`, for a bounded number of `ℓ`; `2a Re(M* V) − log z(a |M|)` is Lipschitz in `M` with the constant `4a`, at every `M`. ∎

COROLLARY 7 (ROUGH PLACES OVER ANY COARSE FIELD). For every `V`, every `s` and every `U` off `B(p, d)`: `P(p rough | V, s, U off B(p, d)) ≤ e^(2C(μ d⁴ + a (d/L)³)) q(d)`, `q(d)` the chance at every outside under the law of the finer level alone. Places farther apart than `d + 1` multiply.
PROOF. Given all this the links in the ball have the density `exp(−F) 𝒦`; the second factor moves by at most the exponential of twice Lemma 6. ∎
A SECOND READER checked lemma 6 and this corollary line by line (2026-12-27, 07:25): no fault found.
NO BUFFER IS NEEDED HERE. The coarse field is held as a whole, so lemma 2 of section 3 is not used; what the held links of `V` read of the frames stands inside `𝒦`.
THE CHOICE. `d = d(T_r)` the radius of (q), a power of `1/T_r`; `a = κ`; `μ = κ T_r³/d⁴`; `L ≥ C d⁴/T_r³`. Then the factor is at most `e^(C κ T_r³)`, and the chance is at most `exp(polylog − c κ T_r²/2)`. In section 6 this factor was `e^(8 a N_V)` and had to be paid by many rough places at once; here one place pays it.

LEMMA 8 (FRAMES OF ANY FIELD). Let `B` be a cube with `n` sites a side, `𝓝` any set of its plaquettes. For EVERY field `U`: `min_s Q(U, s) ≤ 3 n² ∑_(p ∉ 𝓝) f(p)² + 4 n |𝓝|`.
PROOF. For a site `w` let `s_w(z)` be the product along the path from `w` to `z` that runs along the axes 1, 2, 3, 4 in this order. For a link `e = (z, z + e_i)` the product `s_w(z)^(−1) U_e s_w(z')` goes round a loop that bounds a strip of at most `3n` plaquettes in the planes `(i, k)`, `k > i`: at `z_1 … z_(k−1)`, between `w_k` and `z_k`, at `w_(k+1) … w_4`. So it is within the sum of `f` over the strip of the unit.
A plaquette in the plane `(i, k)` lies in the strips of at most `n · n^(4−k)` links, and only if `w` has its last `4 − k` coordinates, a share `n^(−(4−k))` of all `w`. In the mean over `w` it is used at most `n` times. A loop whose strip meets `𝓝` costs at most 4, any other at most `3n` times the sum of `f²` over its strip. ∎

LEMMA 9 (HEALING IN ONE STEP). Let `P` be a coarse plaquette with the corners `y_1 … y_4`. For EVERY `U`, `s`, `V`: `f_V(P) ≤ ∑_(ℓ ⊂ P) (2 N_ℓ)^(1/2) + (C/L) ∑_i Q_(y_i)(U, s_(y_i))^(1/2)`, `N_ℓ = |M_ℓ| − Re(M_ℓ* V_ℓ) ≥ 0`.
PROOF. Let `D` be the common part of the four cubes; it contains the four `b_(y_i)`. On it put `r_(ik)(z) = s_(y_i)(z)^(−1) s_(y_k)(z)`; then `r_12 r_23 r_34 r_41 = 1` at every `z`. In `M_ℓ` the product along the line, read in the frame of `y`, is within the sum of `δ_e = |s(z)^(−1) U_e s(z') − 1|` over the line of the unit; every link lies on at most `L` lines, so in the mean this is at most `C L^(−3) ∑ δ_e ≤ (C/L) Q^(1/2)`.
`r_(ik)` moves along a link by at most the two `δ_e`, so by the inequality of Poincaré on `D` it is in the mean within `C L · L^(−4) ∑ δ_e ≤ (C/L) (Q_i + Q_k)^(1/2)` of its own mean. So the product of the four `M_ℓ` is within `(C/L) ∑ Q_i^(1/2)` of 1. At last `|V − M|² = (1 − |M|)² + 2N`, and `1 − |M_ℓ|` is at most the distance of `M_ℓ` from a unit quaternion. ∎

THE RECURSION FOR (q). Let `V(∂P)` be rough, `f_V(P) ≥ T_r`. By lemmas 8 and 9, with `𝓝` the rough plaquettes of `U` in the four cubes, one of these holds, `c₃` a small absolute number:
(i) `N_ℓ ≥ c₃ T_r²` for a side: a chance at most `C κ^(3/2) e^(−2 a c₃ T_r²)` for every `U, s`;
(ii) `Q_(y_i) ≥ min Q_(y_i) + c₃ T_r² L²` for a corner: at most `exp(C L⁴ log κ − μ c₃ T_r² L²/2)` for every `U`, and `μ L² ≥ κ`;
(iii) `|𝓝| ≥ c₃ T_r² L`, more than one cube of radius `d` holds, so two rough places are farther apart than `d + 1`: at most `N² q²`;
(iv) the energy off `𝓝` is at least `c₃ T_r²`: section 11.1.

    q_j(d)  ≤  exp(polylog − c κ T_r²)  +  (1 + N q(d)) φ₀  +  2 N² q(d)² ,        N ≤ C (L d)⁴ .

So statement H with its noises through many levels (section 4) is not used on this road; `φ₀` is section 7 as before. The constant `c` comes from `c₃` and from Q, not from the `c` of the finer level.
THE DISTANCE. Let `d ≥ 6` and let the links of `V` off `B(P, d)` be held at any values. No held link ends at a corner of `P`, so (i) and (ii) are read in the free laws of the noises and of the frames, for every `U`. The densities of the held links read `U` within `5L/2` of their ends only, so off the cubes `|z − y_i| ≤ 5L/2`. Given `U` off these cubes, the field in them has the law of the finer level with its outside held, and (iii), (iv) are read there.

WHAT CHANGES IN 11.11. `2^m` is `L`, the chain between is gone, and `S_j(V)` is the least of `S(U) + ∑_ℓ 2 (|M_ℓ| − Re(M_ℓ* V_ℓ)) + (μ/κ) ∑_y (Q_y(U, s_y) − min Q_y)` over `U` AND OVER ALL FRAMES (corrected on 2026-12-27, 12:00; before, least frames stood here: the law draws the frames, so they are variables, and at its likeliest point they differ from least frames by a term of the second order). For clean fields with a large energy as a whole `S_j` is the sum of local energies (5.1) of the page on the tower. Step 1 stays. The lifts of step 3 move the frames with the field, because the rotations of the frames answer `V` as the field does; what is left of their fluctuation adds a polylog to `F_j` and to its derivatives, against `κ`. Step 4 is the recursion above.
THE WEIGHTS `w_y` (a remark of the second reader, 07:51): hats on `|z − y| < L` in the place of the cube `b_y` make the curl of the part of the straight lines small at EVERY plaquette and remove the logarithm of (K_L). The cubes are then `B_y : |z − y| ≤ 2L`, and the common part `D` of lemma 9 is `y + [−L, 2L]⁴`. Lemmas 6 to 9 stay as they are with other absolute constants.
Every level of the lattice is reached: one step of a side between `L` and `L²` instead of `L`.
AT THE UNIT FIELD the closeness needs no smaller threshold. `D²G(1)` is a form with the symmetries of the lattice, zero on gradients, with a fall; its part of the second order in the momentum is one multiple of `∑ |dy|²`, and `κ` is chosen so that it is zero. So it reads one more difference of the curl, along a lift `L^(−3) log L` in the place of `L^(−2)`: `g_j(0) ≤ x^(a₀) L^(−2) (log L)² g(0) + s`, below `2s` at every level if `L ≥ x^(a₀)`.
WHERE A POWER OF `L` WOULD HURT: in front of `g` in step 3, and in front of `κ T_r²` in an exponent. An error that is multiplied by `κ^(−1/2)` may cost any power of `L`.

THE TWO DETERMINISTIC STATEMENTS on clean fields, uniform in `L`, and where they are proved (state of 2026-12-27, 12:00 EST). `S_n` is the least energy of a chain of `n` steps over Wilson's energy `S_0`; the action of the finer level is `κ S_n` up to the class.
(K_L) THE LEAST FIELD OF ONE STEP. Over a `t`-clean `V`, `t ≤ T_c`, that is flat off a box of a side `x^C`, `x^C t` small: (1) the least `U` is unique up to gauge, the second derivative of the functional is at least `c` in the energy norm near it, and its change with one coarse link falls like `e^(−c dist)` in this norm; (2) its plaquettes, and the curl of its change with one coarse link, are at most `C L^(−θ)` times the root of the energy of `V`, with one `θ > 0`.
(1) IS PROVED BY HAND over Wilson's energy, and over `S_n` from (P1), (P2) (section 5 of the page on (G_L)). (2) over Wilson's energy is written as Lean text, with `θ = 2` up to a term of the second order, for a step whose frames are lowest covariant modes and whose weights are hats (`hand_20261210b/proofplan_1219/rp/plan_1224/kq`, sets 1224qa to 1224qf, not compiled); for the frames of this section only the change of a frame with the field has to be proved again. OVER `S_n`, WITH CONSTANTS FREE OF `n`, (1), (2), (P1) AND (P2) ARE PROVED BY HAND, one road, a second reading asked: `DOCS/THE_CLASSICAL_TOWER_OF_FRAMED_BLOCK_STEPS_OVER_WILSONS_ENERGY_2026-12-27.md`, theorems 2 and 3, corollaries 3 and 4, proposition 5; there `θ` is a small absolute number.
What step 3 of 11.11 reads of (2) is that `λ` is a negative power of `x`; two lifts enter 1 (ii) through `‖dY‖₂`, `‖Y‖₄` and the root of the energy of the background, and three lifts ask one negative power of `L` at every plaquette. In the abelian case the frames move `M_ℓ` by a coarse gauge transformation only, and the current of the least field is the smooth spread of the coarse noise: this is where `L^(−2)` at EVERY plaquette comes from. `V` is within `C T_c w₀` of the unit in one gauge, so the group enters as a perturbation.
(G_L) A CLEAN FIELD THAT IS FAR CAN SAVE: PROVED BY HAND (`DOCS/A_FIELD_THAT_CANNOT_SAVE_IS_THE_LEAST_FIELD_ONE_BLOCK_STEP_OF_SIDE_L_2026-12-27.md`, theorems 1 and 2; second reading at 10:00, five remarks worked in), over Wilson's energy with no premise, over `S_n` from (P1), (P2), with every negative power of `x` in the place of `T_r/C`. Let `V` be `T_c`-clean within `2R` of a cell, `R = C log x`, let `U` be `T_r`-clean under it, with any values beyond. If `U` is not within `T_r/C` of the least field at the cell, a change within `R` lowers the functional by a negative power of `x`. It does not use (K_L).
THE WAY TO `S_n` (carried out on the page on the tower): the average `Q` of a step contracts the square norm of a link field by `1/L` and keeps `‖∇a‖₂` and `‖a‖₄`; in the least frames, turned so that their weighted mean is zero, one level is `a_k = Q a_(k−1) + τ_k + q_k` with `‖q_k‖₂ ≤ C ‖a_(k−1)‖²`. So the noises `τ_i` and the errors `q_i` of the finer levels form a geometric series, and the chain is one step of side `L^n` up to small terms, for which the constants of the page on (G_L) do not see the side.
With them `(q)`, `(b)`, `(N)` hold at every level with a coupling above `κ*` by steps 1 to 6 of 11.11, as written out in the changes above. This is an argument by hand on five pages; what each of them has been read by is on the ledger.
CHECKS (`H/proofplan_1219/vf/desk_1226`): `comb_frame.cjs`, the mean over `w` in lemma 8 for all starts on cubes with 3 to 6 sites, six kinds of fields: at most `.223 n² E` (proved: 3); `one_step_healing.cjs`, lemma 9 for `L = 2, 4` with comb frames and with least frames: the ratio of the two sides is at most `.05`. `least_field_one_step.cjs`, `.c`, (K_L) in the abelian case on a coarse torus of side 4: the largest `|du| L²/|dV|` over all plaquettes is `.064, .099, .122, .135` at `L = 2, 4, 8, 16` for a coarse field at one link, and `.062, .106, .134, .148` for a wave; near the coarse sites it is smaller, not larger, from `L = 8` on; the next difference times `L³` grows like `log L`.
IN LEAN, on real fields of SU(2) (states: section 13 of `DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md`): the kernel with random frames, lemma 6 and corollary 7 (set 1222qo); lemma 8 with the constants `3 n²` and `4 n` (1222qp); lemma 9 with `16 W/n`, for the blocks `128/L` (1222qr); the step at every outside, over ANY continuous positive weight of the fine field and EVERY value of the coarse field off a set that holds the links at the corners (1222qs); after any fixed number `J` of steps over Wilson's weight a chance at most `C e^(−cβ)` at every outside of a ball, `C` and `c > 0` functions of `J`, `L` and the threshold (1222qt). In the kernel: the exchange across a clean layer through all levels, for densities of finite range (roots 2947 to 2950).
WHAT WOULD REFUTE IT: a field `U` and a ball for which lemma 6 fails; or a constant of (K_L), (G_L) that grows like a power of `L` or with the number of levels.
