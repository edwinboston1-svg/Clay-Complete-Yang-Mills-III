# The central field of the two electric-magnetic heads

2026-12-26, 23:53 EST. Desk page: every proof on it is by hand, the Lean texts are to follow. Marks: PROVED (by hand, here), COMPUTED (numbers, with program), ARGUED (one-loop order, no error bound), CONJECTURE.
Programs and outputs: `hand_20261210b/proofplan_1219/vf/desk_1226/`.

## 1. The object

`icnrCurvQuadCovDerivRem R j k l x U` (`IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean`, 162 to 178): for `(j, k, l) = (1, 1, 2)` and `(1, 2, 3)`

    E_h(x) = 8 (A · D − A · B),   A = Im P_(0j)(x),   B = Im P_(kl)(x),   D = Im( U_0(x) P_(kl)(x + 0̂) U_0(x)^-1 ).

In the wired tower the heads `emCovDerivHead j k l` have the exponent 5 and the multiplier `a^-5`. The reason for 5 was that `E_h` is a time difference of the magnetic field times the electric one, of dimension five.

## 2. The failed statement, exactly

`JointExcessVarianceHyp` (`SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean`, 766) is the fourth premise of the end theorem of SU(2) (root 2769), on the wired tower. Read at `n = 1` and at one of the two heads it gives, through `jointMomentClause_of_jointExcessVariance` and the
bound `|ψ| ≤ 32` on the exceptional event of weight `C exp(−γ R)`:

    (F)    sup over m of   R_m^10 · Var( annulusCondCentred_(R_m) E_h )   is finite,      R_m = ⌊δ / (16 a_m)⌋ .

(F) is what fails, for two separate reasons.

REASON 1, AN OPERATOR OF DIMENSION FOUR (ARGUED). Let a constant abelian field of small strength `f` stand in the plane `p`. Then

    β ( ⟨E_h⟩_f − ⟨E_h⟩_0 ) = K_p f² + higher order .

COMPUTED at one loop, on two roads (the head itself; the four spatial staples through the Schwinger and Dyson identity of the link `(x, 1)`), equal within 0.002 in every plane:

| head | K_01 | K_02 | K_03 | K_12 | K_13 | K_23 |
|---|---|---|---|---|---|---|
| 112 | −1.613 | −0.548 | 0.017 | −1.612 | 0.526 | 0.017 |
| 123 | 0 | 0.1437 | −0.1437 | −0.1437 | 0.1437 | 0 |

(`oneloop.c`, `sd112.c`, `sd123.c`; the mean at `f = 0`: `β⟨E_112⟩ = 2.586752` on both roads.) So the mean of the head answers to `F²` of the field near it, with the size `1/β`. The time difference makes the classical part small; it does not protect the first quantum correction.
The conditional mean at the centre of a ball of radius `R` then holds two parts, in lattice units:

| part | head 112 | head 123 |
|---|---|---|
| classical, COMPUTED at Gaussian order | `0.50 R^-5 / β` | `0.50 R^-5 / β` |
| one loop, ARGUED | `0.134 R^-4 / β²` | `0.016 R^-4 / β²` |

The second is larger from `R = 3.7 β` (head 112) and `R = 31 β` (head 123) on. Along the schedule `β` grows like `log R`. So `R^5` times the standard deviation is of the order `0.134 R / β²`, which has no bound.
WHAT SEPARATES THIS FROM A THEOREM: an error bound of the one-loop term that is uniform up to `R` of the order of the physical scale. The paper bounds on file on both sides (`SKYDIVE_WILSON_PROJECTED_VARIANCE_AND_READABLE_FLOORS_20261227_C76E8D.md`: at most `C β^(-5/4)`, at least `c_η β^-1 exp(−η R)` for each fixed `η`) agree with both columns and decide nothing at `R ~ 1/a`.

REASON 2, THE TILT IS LARGER THAN THE ACTION (PROVED for the unit field). `boxTilt c p R = 32 R^(p−4)/c`, so for `p = 5` the tilt per site is `u = 32 R/c`, and it passes every multiple of `β`. Turn the links by the angles `v_1 = λ(−1)^(x_0 + x_k)`, `v_l = ∓ v_1` along one generator. Then
`E_h = ± 16 sin²(2λ)`, a gain of `64 u λ²` for each site, against the cost `16 β λ²` (head 123, four planes) or `12 β λ²` (head 112, three planes). So the unit field is unstable under the tilt as soon as `u > β/4` or `u > 3β/16`. (The same direction with the safe number `48 β` is (30) of the paper named above.)
Every channel with an exponent above 4 has this defect in the tilted form.

## 3. What does not fail

THE TARGET. `hPin_curvQuad` (`ClayCompleteJaffeWittenTarget4D.lean`, 1047 to 1053) asks a row `Z · head + Σ mix · curvature + c_curvQuad_trace · scalar − subtraction`, with `c_curvQuad_trace` FREE. The wired base sets it to zero (`OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean`, 894; `IdentityCover…`, 5018).
So the defect is in one premise on one tower, not in the statement of the problem. For the same reason a corner row whose stress multiplier grows like `β` keeps a finite scalar part in the limit; a nonzero `c_curvQuad_trace` takes it out (ARGUED).

EXACT FACTS (PROVED). (a) With the Haar measure on the link `(x, 1)`: `E_112(x)` equals `8 ∇_0^- (A·D)(x)` plus `8 { (3/2β) ½ tr P_12 − |Im P_12|² − Im P_(1,−2)·Im P_12 − (Im P_13 + Im P_(1,−3))·Im P_12 }`, tested against every function that reads no link of the star of `(x, 1)`.
(b) `½(E_h − E_h∘ι)`, `ι` the inversion of the site, is odd: its conditional mean on an `ι`-invariant region is odd in the exterior, and it has no part of dimension four at any order. `½(E_h + E_h∘ι)` holds all of `K`.
(c) `½ (A·B + A·D)` is odd under the reflection of the time.

## 4. The replacement

ROWS (R1'). The two heads with the exponent 4: the multiplier `λ_m a^-4`, a scalar subtraction `κ_(h,m)` in their mix, and the matching `c_curvQuad_trace` in the rows they feed. `λ_m → ∞` slowly replaces the missing power of `a`: the reflection theorem
(`hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth`, `ReflectionAsymptoticsFromShiftDifferencesWithGrowingCoefficients4D.lean`, 620) uses the smallness of a difference and not its power. TO BE PROVED IN LEAN: that theorem with a damping sequence `ε_m` in the place of `a_m`; the package; the end theorem with the moments of these two rows asked directly,
because for `λ_m` above a multiple of `β` the tilted form of section 2 is unstable again.

THE ESTIMATE IT ASKS (CONJECTURE R2). There is `C` free of the cut-off and of `β ≥ β_0` such that for the subtracted head `ψ_h` and all `d ≥ 1`

    ‖ E[ψ_h(0) | links at distance ≥ d] ‖_2  ≤  C ( d^-5 / β + d^-4 / β² ) .

At `d` of order one it is `C/β`, which is the right size: at the site `(0, −b, −b, −b)` next to the boundary of the box `[−b, b]^4` the standard deviation is `0.187/β` (112) and `0.175/β` (123), COMPUTED at Gaussian order, the same for `b = 4` to `10`.

A FIRST ESTIMATE FOR ALL COUPLINGS (T, PROVED). Time extent infinite, spatial torus of any size, any compact group, any `β > 0`. `T` the one-step transfer operator with top value one. For `O` bounded on a time slab, `f_1`, `f_2` functions of the links at times `≤ −R` and beyond the slab by `R`:

    | E[ f_1 (∇_0^k O) f_2 ] |  ≤  ( 2k / (R + k) )^k  ‖O‖_∞ ‖f_1‖_2 ‖f_2‖_2 .

PROOF. The left side is `Σ_t (−1)^(k−t) C(k,t) ⟨F_1, T^(R+t) Ô T^(R+k−t) F_2⟩`, that is `(L − ℛ)^k` applied to `T^R Ô T^R`, `L` and `ℛ` the products by `T` on the left and on the right. `L − ℛ = (1 − ℛ) − (1 − L)`, and `sup_λ λ^R (1 − λ)^j ≤ (j/(R+j))^j`. Also `|⟨g, Ô h⟩| ≤ ‖O‖_∞ ‖g‖ ‖h‖`, because the kernel of `T` is positive. ∎
In the same way `0 ≤ T^R (−log T) T^R ≤ 1/(2eR)`: THE GENERATOR DIVIDED BY THE VOLUME OF A SPATIAL TORUS OF SIDE `R` IS AT MOST `R^-4/(2e)` BETWEEN STATES AT THE TIME DISTANCE `R`, for every `β` and every cut-off. This is the natural size of a field of dimension four, with no expansion. Its reach: the mean over all of space, in `L²`,
for data ordered in time; R2 asks one site, and the target asks all configurations of points at mutual distances.

## 5. Two routes, compared

| | exceptional boundaries paid by an exponential moment | transfer operator, `L²` |
|---|---|---|
| what is bounded | the excess variance at each boundary field off a rare event, for each tilt `u ~ R^(p−4)` | the operator `T^R ψ T^R` |
| quantifiers | every boundary in the event; every sign; every radius `R ≤ r < 2R`; onset after `n` and `δ` | every pair of `L²` states; uniform in `β` and the cut-off |
| scale | tilt times second derivative of the head against `β`: balanced at `p = 4`, lost at `p = 5` | `R^-1` for each time difference, `R^-4` for the generator per volume |
| the stencil 604324 | many copies of it on one adjacent layer saturate the distance of two boundary laws, so a chain of contractions from layer to layer is closed; the exponential moment itself is not refuted | not touched: a boundary state enters with its own norm, and the stencils do not grow in `L²` |
| what is open | the tail of the log likelihood under both signs with a fixed exponent (`05D1FF`, (3)) | R2 for one site; points at equal times |

So at `p = 5` no form of the first route can be repaired by a better event: section 2, reason 1 is a variance under the ordinary law. At `p = 4` both routes ask for the same number, the variance of the conditional mean of a field of dimension four.

## 6. What is left, exactly

1. The Lean module for R1' (reflection theorem with `ε_m`, package, end theorem).
2. R2, or (F) refuted as a theorem: a lower bound of the one-loop part up to `R ~ 1/a`.
3. For the other heads (exponent at most 4) reason 2 has no force, and reason 1 has not been computed for them.
