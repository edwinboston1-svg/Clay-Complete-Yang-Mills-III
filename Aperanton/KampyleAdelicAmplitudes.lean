/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.BirchKampyleMoments
import Aperanton.RamanujanCongruence

/-!
# KAMPYLE's Adelic Amplitudes: Local Tate Reflection, All-Place Common Zeros, Denef Tree Splits,
# Six-Leg Nine-Gamma Triangle Opening (`Theorem G`), and Genus-One `691` Divided-Difference Law

Namespace `Aperanton.KampyleAdelicAmplitudes`.

Complete, zero-`sorry`, zero-custom-axiom, pure-Mathlib Lean 4 formalization of `ΚΑΜΠΥΛΗ`
(`DOCS/III-KAMPYLE-THE-CURVE-PREREGISTRATION.md`, Stages K1, K2, K5 and Addenda I–VI):

## Section 1. Local Tate Gamma Factors at Every Place (`p`, `∞`, `1`)
* `gammaFinite`, `gammaFiniteC`, `gammaReal`, `gammaOne`, `gammaOneR`: Tate local gamma factors
  at every finite prime `p`, the real place `ℝ`, and the `𝔽₁` limit `p → 1`.
* `gammaFinite_reflection`, `gammaFiniteC_reflection`, `gammaReal_reflection`,
  `gammaOne_reflection`, `gammaOneR_reflection`: universal reflection `Γ_v(s) · Γ_v(1 - s) = 1`.
* `gammaFinite_one`, `gammaFiniteC_one`, `gammaOne_one`, `gammaOneR_one`, `gammaReal_one`:
  `Γ_v(1) = 0` at every place.

## Section 2. Theorem C4 — Four-Leg Denef Formula, Exact `p → 1` Limit, and Place Intersections
* `amp4Finite`, `amp4One`: four-leg Denef tree amplitude at finite `q` and at `p → 1`.
* `amp4Finite_pointCount`: `q * amp4Finite q 1 1 1 = q + 1 = |M̄_{0,4}(𝔽_q)|`.
* `amp4Finite_eq_gamma_prod`, `amp4One_eq_gamma_prod`: exact three-gamma identity
  `A_4^{(v)}(a, b, c) = Γ_v(a) Γ_v(b) Γ_v(c)` whenever `a + b + c = 1`.
* `tendsto_amp4Finite_placeOne`: exact `Filter.Tendsto` limit `q * A_4^{(q)} → A_4^{(1)}` as
  `q → 1⁺`.
* `AdelicPlace`, `poleSet`, `zeroSet`, `poleSetPrime_inter_poleSetPrime`,
  `poleSetPrime_inter_poleSetReal`, `theorem_C4_common_poles_and_zeros`: across any two distinct
  places `v₁ ≠ v₂`, the common poles are strictly `{0}` and the common zeros are strictly `{1}`
  (the exact field-theory divisor of `𝔽₁`), and for real `(a, b, c)` the zeros of `A_4^{(p)}` are
  strictly `{a = 1 ∨ b = 1 ∨ c = 1}`.

## Section 3. Five-Leg Denef Tree Amplitude (`1 + 10 + 15 = 26` Strata), Theorem S, and Theorem Z
* `amp5Finite`, `amp5One`: full 26-stratum Denef tree sum over the 10 pairs and 15 trivalent
  trees of five legs; `amp5Finite_pointCount`: `q² * amp5Finite q (fun _ ↦ 1) = q² + 5 q + 1`.
* `theorem_S_five_finite`, `theorem_S_five_one`: exact algebraic 26-stratum factorization
  `A_5^{(v)} = A_4^{(v)}(a, b, c) · A_4^{(v)}(d, e, f)` on the slice `X̃_{13} = 1` for every `q`
  and at `p → 1`.
* `theorem_Z_five_finite`, `theorem_Z_five_one`: all-place five-leg hidden zero `A_5^{(v)} = 0`
  whenever one leg decouples from two others.
* `ka1_four_leg_p2`, `ka2_four_leg_p3`, `ka3_five_leg_hidden_zero_p2`, `ka4_five_leg_placeOne`,
  `ka5_five_leg_slice_p2`: certified known-answer benchmarks (`-31/105`, `-5/26`, `0`, `0`,
  `108375/790321`).

## Section 4. Six-Leg Stable-Tree Combinatorics (`1 + 25 + 105 + 105 = 236` Strata)
* `chan6List`, `strata6_2`, `strata6_3`: exact enumeration of the 25 normalized channels (`15`
  pairs + `10` triples) and `1 + 25 + 105 + 105 = 236` compatible stable trees on six leaves,
  certified by `card_chan6`, `card_strata6_2`, `card_strata6_3`, and `amp6Finite_pointCount`
  (`q³ + 16 q² + 16 q + 1 = |M̄_{0,6}(𝔽_q)|`).
* `amp6FiniteR6Q`, `amp6OneQ`: exact 236-stratum rational evaluators at finite `q` and at `p → 1`,
  verifying `ka8_ka9_star_point` (`-1023/25039`, `-10/81`), `ka10_symmetric_point_nonzero`
  (`-1694/135`), `kg2_kg3_kg4_P1_matches_236_trees` (`-77841/1715`, `-7496192/76895`, `-400/27`),
  `kg7_P2_matches_236_trees` (`-33/64`), `kf1_F1_nonsplit_classO_zero` (`0`), and the sighted
  negative control `koff_OFF1_disagrees`.

## Section 5. Lemma ST (Star–Triangle Uniqueness) & Theorem G (Four-Move Nine-Gamma Factorization)
* `LocalPlaceGamma`, `mobius_star_triangle_jacobian`: Möbius-covariant star–triangle exponent
  and weight law across every local field.
* `edgeG`, `edgeG_mobius_and_family`: exact 5-dimensional family `G = {e_13 = e_26 = e_45 = 0,
  X̃_124 = 1}` with all 6 Möbius conditions.
* `theorem_G_four_move_gamma_identity`, `theorem_G_all_five_stars_mobius`: exact four-move
  star–triangle proof (opening triangle `124`, integrating `z_1`, `z_2`, `z_5`, and evaluating the
  residual 4-leg amplitude `(w, 3, 4, 6)`) cancelling all 3 opening constants to yield the exact
  9-gamma product across every place.
* `theoremG_convergence_witness`: unconditional verification that at
  `(A, B, C, D, δ) = (-1/2, -1/5, -1/2, -3/5, -1/2)` all 25 channel variables are strictly
  positive and all 5 star integrals have every exponent strictly greater than `-1`.
* `theoremG_vanishes_on_family_F`, `planeC1_embeds_in_F`, `theoremG_slice_A_zero`,
  `theoremG_S3_invariance`: exact 4-dimensional non-split class-`O` zero family
  `F = G ∩ {X̃_156 = 1}`, embedding of the 2-parameter plane `C-1`, split-slice consistency at
  `A = 0`, and `S_3` symmetry of the nine channels.

## Section 6. Genus-One `M_{1,11}` Polynomial-vs.-Cusp Jump & Ramanujan `691` Divided-Difference Law
* `clearedDivDiff`, `clearedDivDiff_polynomial_eq_zero`, `clearedDivDiff_dvd_of_modEq_poly`:
  universal determinant proof that the cleared `(d + 1)`-th divided difference annihilates every
  integer polynomial of degree `≤ d` and is divisible by `m` whenever `f ≡ P (mod m)`.
* `ramanujan_691_divides_clearedDivDiff_11`: proves `691 ∣ clearedDivDiff 11 τ x` and
  `691 ∣ clearedDivDiff 11 c₁₁ x` on every 13-point window under Ramanujan's congruence
  `τ(p) ≡ 1 + p¹¹ (mod 691)`.
* `genus1Count`, `genus1Count_explicit_1_to_4`, `genus1Count_indep_le_10_and_cusp_at_11`,
  `genus1Count_11_at_5_and_7`: exact `M_{1,n}(𝔽_p)` polynomiality through `n ≤ 10`, first
  automorphic cusp shift `−τ(p)` at `n = 11`, and hand anchors `c₁₁(5) = 0`, `c₁₁(7) = 68342400`.

## Section 7. Every Prime `p ≥ 5`: the Count of the Curves, and the Law of 691 with No Hypothesis
Section 6 takes the moments of Addendum V as a definition (`birchMoment`, with `τ` a parameter) and
Ramanujan's congruence as a hypothesis. Section 7 discharges both on the tree's own theorems
(`BirchKampyleMoments`: Deuring's count at every trace, Hasse's bound and the trace formula of
Eichler and Selberg at level one; `RamanujanCongruence`).
* `evalCoeffs_genus1Coeffs`: `genus1Coeffs p r` is the coefficient list of
  `∏_{k < r} ((p - k) - T)`.
* `curvePoints`, `genus1PairSum`: the sum over the models `y² = x³ + a x + b`, `4a³ + 27b² ≠ 0`, of
  the number of the ordered `(n - 1)`-tuples of distinct points other than the origin.
* `momentSum_eq_birchMoment`, `genus1PairSum_eq`: at every prime `p ≥ 5` and `n ≤ 11` the sum is
  `(p - 1) * genus1Count p τ(p) n`, `τ(p) = tauZ p` the coefficient of the cusp form of weight 12.
* `genus1Count_explicit_5_to_11`, `genus1Count_polynomial_le_ten`, `genus1Count_eleven`: the closed
  forms; a polynomial of degree at most `n` for `n ≤ 10`, and `genus1ElevenPoly` less `τ` at `11`.
* `ramanujan_691_window_of_primes`, `genus1Eleven_modEq_polynomial`: on every window of thirteen
  primes `691` divides the cleared twelfth divided difference of `τ`, and on every window of
  thirteen primes `≥ 5` that of the count `genus1Eleven` itself; modulo `691` the count is the
  polynomial `genus1ElevenPoly - 1 - X ^ 11`.
* `abs_tauZ_le`: from the tenth moment and the bound of Hasse, `|τ(p)| ≤ 1024 p⁶` at every prime
  `p ≥ 5`. `tauZ_five`, …, `tauZ_twentynine`: the eight values of `τ` at the primes from `5` to
  `29`, decided by the kernel. `tauWeights`, `tauWeights_moments`, `tauWeights_tau`,
  `tauWeights_annihilate`: the weights of the seventh divided difference on those primes
  annihilate every polynomial of degree at most six, and not `τ`.
  `natDegree_le_six_of_abs_le`: a real polynomial bounded by `1024 p⁶` at the primes has degree at
  most six. `tauZ_not_polynomial_on_primes`, `genus1Eleven_not_polynomial`,
  `genus1Eleven_not_polynomial_rat` (page `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`,
  G6-a): NO polynomial with real coefficients, of any degree, is `τ(p)` at every prime `p ≥ 5`,
  and none is the count of the curves of genus one with eleven marked points; at ten marked points
  and fewer the count is a polynomial.

## Section 8. The Sums over the Stable Trees in Every Commutative Ring; Theorem S at 5, 6, 7 Legs
* `tree4`, `tree5`, `tree6`, `tree7`: the sums over the `4`, `26`, `236`, `2752` strata of the
  spaces of four, five, six, seven points, at free channel weights in a commutative ring;
  `chan7List`, `strata7_2a`, `strata7_2b`, `strata7_3`, `strata7_4`, `card_strata7`: the
  `1 + 56 + 490 + 1260 + 945 = 2752` strata of seven legs.
* `tree5_split`, `tree6_split`, `tree7_splitA`, `tree7_splitB` (page
  `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, G6-b): THEOREM S IN EVERY COMMUTATIVE RING.
  A leg with three exponents that are not zero splits off the sum over four strata; the only
  input is the law `t(x + y) * (q - 1 + t(x) + t(y)) = t(x) * t(y)` of the composite channels.
  The certificate is one linear combination of those laws: the cofactor of the law of a channel
  is the sum, over the strata of the other legs that hold it, of the weights of their other
  channels (composite between the channel and the centre of the three partners).
* `relG`, `unitG`, `tree6_triangle_star`: the chain of Theorem G in every commutative ring. On the
  seven legs that open the triangle `(1, 2, 4)` into a star, the two splits at seven legs, the
  split at six and the split at five give: the sum over four strata of the star times the sum
  over the 236 strata of six legs is a product of four sums over four strata.

## Section 9. Theorem S and Theorem Z at Six Legs, and Theorem G as the Identity of the 236 Trees
* `TreePlace`, `finitePlace`, `placeOne`: a place of the tree sums is its `q`, the weight of a
  channel, its gamma factor and the normalisation of the four-leg sum; the finite place of a real
  `q > 0`, `q ≠ 1` has the weight `(q - 1) / (q ^ x - 1)`, the place one has `q = 1` and `1 / x`.
* `chan6OfEdge`, `amp6Finite`, `amp6One`: the 25 channel variables from the exponents of the
  edges, and the six-leg amplitudes at real exponents; `amp6FiniteR6Q_eq_tree6`,
  `amp6OneQ_eq_tree6`, `amp5Finite_eq_tree5`, `amp4Finite_eq_tree4`: the evaluators of Sections 2
  to 4 are the tree sums of Section 8 at the weights of the place.
* `theorem_S_six`, `theorem_S_six_finite`, `theorem_S_six_one` (G6-b): THEOREM S AT SIX LEGS AT
  EVERY `q` AND AT THE PLACE ONE. `theorem_Z_six`, `theorem_Z_six_finite`, `theorem_Z_six_one`:
  the hidden zero at six legs.
* `form7List`, `triangle_star_at_place`, `theoremG_trees_generic`, `theoremG_trees_forms`: the
  56 channels of the seven-leg opening of the family `G` as affine forms; the identity where the
  opening has no pole, and its extension to every point where the six legs have none, by
  continuity along a line on which no channel is constant but those of exponent one and two.
* `theorem_G_trees`, `theorem_G_finite`, `theorem_G_one`, `theorem_G_236_trees`,
  `theorem_G_236_trees_one` (G6-c): THEOREM G FOR THE SUM OVER THE 236 STRATA, ON THE WHOLE
  FAMILY `G`, AT EVERY FINITE PLACE AND AT THE PLACE ONE: the sum over the trees is the product of
  the nine gamma factors, for every real `(A, B, C, D, δ)` at which no channel of the six legs is
  zero, and on the rational evaluators of Section 4 for every rational `q > 0`, `q ≠ 1` and all
  integers. `theorem_F_finite`, `theorem_F_one`, `theorem_F_236_trees`: THE ZERO FAMILY `F` FOR
  THE SUM OVER THE TREES.

## Section 10. The Sum over the Stable Graphs of Genus at Most One (the Compactified Spaces)
* `serOf`, `serMul`, `serPow`, `serComp`: series cut after `x ^ 11`, as lists of twelve rationals.
  `PolyLE`, `Graded`: a series is graded when its coefficient of `x ^ n` is a polynomial in `p` of
  degree at most `n`; the product, the composition and the inversion keep the grading.
* `uSer`, `mbarZero`, `mbarZero_eq`, `mbarZero_eq_tree`, `tree7_pointCount` (page, G6-d1): GENUS
  ZERO. The sum over the stable trees with `3 ≤ k ≤ 13` leaves is the palindrome of the record
  (`1 42 127 42 1` at seven points), for every rational `p`; at five, six, seven points it is the
  sum over the 26, 236, 2752 strata of Section 8 at unit weights.
* `mbarOne`, `stableGraphSum`, `mbarOne_g1Poly`, `mbarOne_sub`, `stableGraphSum_of_prime` (G6-d2,
  G6-d3): GENUS ONE. The sum over the stable graphs with one handle, whose vertices of genus one
  carry the counts of the curves of Section 7, is at every prime `p ≥ 5` the palindrome of the
  record for `n ≤ 10` legs, and at eleven legs the palindrome with second coefficient `2037` less
  `τ(p)`: the cusp form enters once, with the coefficient minus one.
* `genus1BarEleven`, `genus1BarEleven_of_prime`, `ramanujan_691_window_bar`,
  `genus1BarEleven_not_polynomial` (G6-d4): THE LAW OF 691 FOR THE COMPACTIFIED SPACE OF
  ELEVEN-POINTED CURVES OF GENUS ONE, on every window of thirteen primes `≥ 5`; and no polynomial
  is its number of points.

## What Sections 8, 9 and 10 do not prove
The amplitude at a finite place is taken as the sum over the strata (Denef's formula); the
integral over the `p`-adic points is not constructed and is not compared with the sum. The real
place enters through its gamma factor only: no sum over trees is its amplitude. Theorem G is
proved where the 25 channel variables are not zero; `q` is real, positive and not one. In
Section 10 the two series of the stable graphs are the definition of the compactified counts; the
moduli spaces are not constructed.
-/

set_option autoImplicit false

namespace Aperanton.KampyleAdelicAmplitudes

open Filter Topology Finset Matrix Polynomial
open scoped BigOperators

/-! ## Section 1. Local Tate Gamma Factors at Every Place (`p`, `∞`, `1`) -/

section LocalTateGamma

/-- Computable integer power of a rational number for kernel `decide` evaluations. -/
def ratZpow (q : ℚ) (n : ℤ) : ℚ :=
  if 0 ≤ n then q ^ n.toNat else (q ^ (-n).toNat)⁻¹

/-- Finite-place Tate local gamma factor `Γ_q(s) = (1 - q^(s - 1)) / (1 - q^(-s))` over `ℝ`. -/
noncomputable def gammaFinite (q s : ℝ) : ℝ :=
  (1 - q ^ (s - 1)) / (1 - q ^ (-s))

/-- Finite-place Tate local gamma factor over `ℂ`. -/
noncomputable def gammaFiniteC (q : ℝ) (s : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ (s - 1)) / (1 - (q : ℂ) ^ (-s))

/-- Real-place Tate local gamma factor `Γ_∞(s) = π^(1/2 - s) Γ(s/2) / Γ((1 - s)/2)`. -/
noncomputable def gammaReal (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)

/-- Place-one (`𝔽₁`, `p → 1`) local gamma factor `Γ_1(s) = (1 - s) / s` over `ℂ`. -/
noncomputable def gammaOne (s : ℂ) : ℂ :=
  (1 - s) / s

/-- Place-one (`𝔽₁`, `p → 1`) local gamma factor over `ℝ`. -/
noncomputable def gammaOneR (s : ℝ) : ℝ :=
  (1 - s) / s

/-- Computable rational finite-place local gamma factor at integer exponents `s : ℤ`. -/
def gammaFiniteQ (q : ℚ) (s : ℤ) : ℚ :=
  (1 - ratZpow q (s - 1)) / (1 - ratZpow q (-s))

/-- Computable rational place-one local gamma factor. -/
def gammaOneQ (s : ℚ) : ℚ :=
  (1 - s) / s

/-- Universal Tate reflection at every finite place over `ℝ`: `Γ_q(s) · Γ_q(1 - s) = 1`. -/
theorem gammaFinite_reflection {q s : ℝ} (h1 : q ^ (-s) ≠ 1) (h2 : q ^ (s - 1) ≠ 1) :
    gammaFinite q s * gammaFinite q (1 - s) = 1 := by
  unfold gammaFinite
  have h1' : 1 - q ^ (-s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h2' : 1 - q ^ (s - 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have he1 : (1 - s) - 1 = -s := by ring
  have he2 : -(1 - s) = s - 1 := by ring
  rw [he1, he2]
  field_simp [h1', h2']

/-- Universal Tate reflection at every finite place over `ℂ`. -/
theorem gammaFiniteC_reflection {q : ℝ} {s : ℂ}
    (h1 : (q : ℂ) ^ (-s) ≠ 1) (h2 : (q : ℂ) ^ (s - 1) ≠ 1) :
    gammaFiniteC q s * gammaFiniteC q (1 - s) = 1 := by
  unfold gammaFiniteC
  have h1' : 1 - (q : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h2' : 1 - (q : ℂ) ^ (s - 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have he1 : (1 - s) - 1 = -s := by ring
  have he2 : -(1 - s) = s - 1 := by ring
  rw [he1, he2]
  field_simp [h1', h2']

/-- Universal Tate reflection at the real place `ℝ`: `Γ_∞(s) · Γ_∞(1 - s) = 1`. -/
theorem gammaReal_reflection {s : ℂ}
    (h1 : Complex.Gamma (s / 2) ≠ 0) (h2 : Complex.Gamma ((1 - s) / 2) ≠ 0) :
    gammaReal s * gammaReal (1 - s) = 1 := by
  unfold gammaReal
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub : 1 - (1 - s) = s := by ring
  rw [hsub]
  have hpow :
      (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)) = 1 := by
    rw [← Complex.cpow_add _ _ hpi]
    have hzero : ((1 / 2 : ℂ) - s) + ((1 / 2 : ℂ) - (1 - s)) = 0 := by ring
    rw [hzero, Complex.cpow_zero]
  calc
    (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2) *
        ((Real.pi : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)) * Complex.Gamma ((1 - s) / 2) /
          Complex.Gamma (s / 2))
      = ((Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - (1 - s))) *
          ((Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) *
            (Complex.Gamma ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2))) := by ring
    _ = 1 * (1 * 1) := by rw [hpow, div_self h1, div_self h2]
    _ = 1 := by ring

/-- Universal Tate reflection at the place one (`𝔽₁`) over `ℂ`. -/
theorem gammaOne_reflection {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    gammaOne s * gammaOne (1 - s) = 1 := by
  unfold gammaOne
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsub : 1 - (1 - s) = s := by ring
  rw [hsub]
  field_simp [hs0, h1s]

/-- Universal Tate reflection at the place one (`𝔽₁`) over `ℝ`. -/
theorem gammaOneR_reflection {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    gammaOneR s * gammaOneR (1 - s) = 1 := by
  unfold gammaOneR
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsub : 1 - (1 - s) = s := by ring
  rw [hsub]
  field_simp [hs0, h1s]

theorem gammaFinite_one (q : ℝ) : gammaFinite q 1 = 0 := by
  simp [gammaFinite]

theorem gammaFiniteC_one (q : ℝ) : gammaFiniteC q 1 = 0 := by
  simp [gammaFiniteC]

theorem gammaOne_one : gammaOne 1 = 0 := by
  simp [gammaOne]

theorem gammaOneR_one : gammaOneR 1 = 0 := by
  simp [gammaOneR]

theorem gammaReal_one : gammaReal 1 = 0 := by
  simp [gammaReal, Complex.Gamma_zero]

theorem gammaFiniteQ_one (q : ℚ) : gammaFiniteQ q 1 = 0 := by
  simp [gammaFiniteQ, ratZpow]

theorem gammaOneQ_one : gammaOneQ 1 = 0 := by
  simp [gammaOneQ]

end LocalTateGamma

/-! ## Section 2. Theorem C4 — Four-Leg Denef Formula, `p → 1` Limit, and Place Intersections -/

section TheoremC4

/-- Four-leg Denef tree amplitude at finite place `q` (`1 + 3 = 4` strata of `M̄_{0,4}`). -/
noncomputable def amp4Finite (q a b c : ℝ) : ℝ :=
  q⁻¹ * ((q - 2) + (q - 1) * (1 / (q ^ a - 1) + 1 / (q ^ b - 1) + 1 / (q ^ c - 1)))

/-- Four-leg amplitude at the place one (`𝔽₁`). -/
noncomputable def amp4One (a b c : ℝ) : ℝ :=
  1 / a + 1 / b + 1 / c - 1

/-- Rational four-leg Denef amplitude at integer exponents. -/
def amp4FiniteQ (q : ℚ) (a b c : ℤ) : ℚ :=
  q⁻¹ * ((q - 2) + (q - 1) *
    (1 / (ratZpow q a - 1) + 1 / (ratZpow q b - 1) + 1 / (ratZpow q c - 1)))

/-- Anchor K-1 at `n = 4`: `q * A_4^{(q)}(1, 1, 1) = q + 1 = |M̄_{0,4}(𝔽_q)|`. -/
theorem amp4Finite_pointCount {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    q * amp4Finite q 1 1 1 = q + 1 := by
  unfold amp4Finite
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [Real.rpow_one]
  field_simp [hq0, hsub]
  ring

/-- Four-leg Denef tree formula equals the three-gamma product `Γ_q(a) Γ_q(b) Γ_q(c)` whenever
    `a + b + c = 1` (K-1 / K-4). -/
theorem amp4Finite_eq_gamma_prod {q a b c : ℝ} (hq : 0 < q)
    (ha : q ^ a ≠ 1) (hb : q ^ b ≠ 1) (hc : q ^ c ≠ 1) (hsum : a + b + c = 1) :
    amp4Finite q a b c = gammaFinite q a * gammaFinite q b * gammaFinite q c := by
  set A : ℝ := q ^ a
  set B : ℝ := q ^ b
  set C : ℝ := q ^ c
  have hABC : A * B * C = q := by
    dsimp [A, B, C]
    rw [← Real.rpow_add hq, ← Real.rpow_add hq, hsum, Real.rpow_one]
  have hgamma : ∀ x : ℝ, q ^ x ≠ 1 →
      gammaFinite q x = (q ^ x * (q - q ^ x)) / (q * (q ^ x - 1)) := by
    intro x hx
    unfold gammaFinite
    have hxpos : 0 < q ^ x := Real.rpow_pos_of_pos hq x
    rw [Real.rpow_sub hq, Real.rpow_one, Real.rpow_neg hq.le]
    have h1 : 1 - (q ^ x)⁻¹ ≠ 0 := by
      intro h0
      have : (q ^ x)⁻¹ = 1 := by linarith
      exact hx (inv_eq_one.mp this)
    have h2 : q ^ x - 1 ≠ 0 := sub_ne_zero.mpr hx
    field_simp [hq.ne', hxpos.ne', h1, h2]
  rw [hgamma a ha, hgamma b hb, hgamma c hc]
  unfold amp4Finite
  change q⁻¹ * ((q - 2) + (q - 1) * (1 / (A - 1) + 1 / (B - 1) + 1 / (C - 1))) =
    (A * (q - A)) / (q * (A - 1)) * ((B * (q - B)) / (q * (B - 1))) *
      ((C * (q - C)) / (q * (C - 1)))
  have hA1 : A - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hB1 : B - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hC1 : C - 1 ≠ 0 := sub_ne_zero.mpr hc
  field_simp [hq.ne', hA1, hB1, hC1]
  linear_combination
    (A * B * C + q - q * (A * B + B * C + C * A) + q ^ 2 * (A + B + C) - 2 * q ^ 2) * hABC

/-- Four-leg place-one identity: `A_4^{(1)}(a, b, c) = Γ_1(a) Γ_1(b) Γ_1(c)` when
    `a + b + c = 1`. -/
theorem amp4One_eq_gamma_prod {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c = 1) :
    amp4One a b c = gammaOneR a * gammaOneR b * gammaOneR c := by
  unfold amp4One gammaOneR
  field_simp [ha, hb, hc]
  linarith

/-- Helper: `(q - 1) / (q ^ a - 1) → 1 / a` as `q → 1⁺`. -/
lemma tendsto_sub_one_div_rpow_sub_one {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun q : ℝ ↦ (q - 1) / (q ^ a - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 / a)) := by
  have hd : HasDerivAt (fun q : ℝ ↦ q ^ a) a 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := a) (x := (1 : ℝ)) (Or.inl one_ne_zero)
  have hshift : Tendsto (fun q : ℝ ↦ q - 1) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun q : ℝ ↦ q - 1) := continuous_id.sub continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_pos.mpr (Set.mem_Ioi.mp hq)
  have hslope : Tendsto (fun q : ℝ ↦ (q ^ a - 1) / (q - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds a) := by
    have h1 := hd.tendsto_slope_zero_right.comp hshift
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q _
    simp [div_eq_inv_mul, add_sub_cancel]
  have hinv := hslope.inv₀ ha
  rw [one_div]
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q _
  rw [inv_div]

/-- Exact `p → 1` limit for the four-leg amplitude:
    `q · A_4^{(q)}(a, b, c) → A_4^{(1)}(a, b, c)`. -/
theorem tendsto_amp4Finite_placeOne {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Tendsto (fun q : ℝ ↦ q * amp4Finite q a b c) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (amp4One a b c)) := by
  have hrew : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Ioi 1),
      q * amp4Finite q a b c =
        (q - 2) + ((q - 1) / (q ^ a - 1) + (q - 1) / (q ^ b - 1) + (q - 1) / (q ^ c - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := (lt_trans zero_lt_one (Set.mem_Ioi.mp hq)).ne'
    unfold amp4Finite
    field_simp [hq0]
  rw [tendsto_congr' hrew]
  have hq2 : Tendsto (fun q : ℝ ↦ q - 2) (nhdsWithin 1 (Set.Ioi 1)) (nhds (-1 : ℝ)) := by
    have hc : Continuous (fun q : ℝ ↦ q - 2) := continuous_id.sub continuous_const
    convert (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ))) using 1
    norm_num
  have hsum := hq2.add
    (((tendsto_sub_one_div_rpow_sub_one ha).add (tendsto_sub_one_div_rpow_sub_one hb)).add
      (tendsto_sub_one_div_rpow_sub_one hc))
  simpa [amp4One, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using hsum

/-- The places of `ℚ` augmented by the Euler-characteristic place `𝔽₁` (`p → 1`). -/
inductive AdelicPlace : Type where
  | one : AdelicPlace
  | real : AdelicPlace
  | finite (p : ℕ) (hp : p.Prime) : AdelicPlace
  deriving DecidableEq

/-- Exact pole set of the local gamma factor `Γ_v(s)` in `ℂ`. -/
def poleSet : AdelicPlace → Set ℂ
  | .one => {0}
  | .real => {s : ℂ | ∃ k : ℕ, s = -(2 * (k : ℂ))}
  | .finite p _ => {s : ℂ | (p : ℂ) ^ s = 1}

/-- Exact zero set of the local gamma factor `Γ_v(s)` in `ℂ` via Tate reflection `1 - s`. -/
def zeroSet (v : AdelicPlace) : Set ℂ :=
  {s : ℂ | 1 - s ∈ poleSet v}

lemma zero_mem_poleSet (v : AdelicPlace) : (0 : ℂ) ∈ poleSet v := by
  cases v with
  | one => rfl
  | real => exact ⟨0, by simp⟩
  | finite p _ => simp [poleSet]

lemma one_mem_zeroSet (v : AdelicPlace) : (1 : ℂ) ∈ zeroSet v := by
  simp [zeroSet, zero_mem_poleSet]

/-- At a prime `p`, `(p : ℂ) ^ s = 1` iff `s = (2π i / log p) · k` for some integer `k`. -/
theorem poleSet_finite_iff {p : ℕ} (hp : p.Prime) (s : ℂ) :
    s ∈ poleSet (.finite p hp) ↔
      ∃ k : ℤ, s = ((2 * Real.pi * (k : ℝ) / Real.log p : ℝ) : ℂ) * Complex.I := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hlogC : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_log hp_pos.le).symm
  have hlogC_ne : ((Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  change (p : ℂ) ^ s = 1 ↔ _
  rw [Complex.cpow_def_of_ne_zero hp_ne, hlogC, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hs : s = (k : ℂ) * (2 * ↑Real.pi * Complex.I) / ((Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [eq_div_iff hlogC_ne]
      simpa [mul_comm] using hk
    rw [hs]
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hmulR : Real.log (p : ℝ) * (2 * Real.pi * (k : ℝ) / Real.log (p : ℝ)) =
        (k : ℝ) * (2 * Real.pi) := by
      field_simp [hlog_pos.ne']
    have hmul : ((Real.log (p : ℝ) : ℝ) : ℂ) *
        ((2 * Real.pi * (k : ℝ) / Real.log (p : ℝ) : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ)) := by
      exact_mod_cast hmulR
    calc
      ((Real.log (p : ℝ) : ℝ) : ℂ) *
          (((2 * Real.pi * (k : ℝ) / Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((Real.log (p : ℝ) : ℝ) : ℂ) *
            ((2 * Real.pi * (k : ℝ) / Real.log (p : ℝ) : ℝ) : ℂ)) * Complex.I := by
          ring
      _ = ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by rw [hmul]
      _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring

/-- Distinct prime pole sets meet strictly at `{0}` (by unique prime factorization). -/
theorem poleSetPrime_inter_poleSetPrime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    poleSet (.finite p hp) ∩ poleSet (.finite q hq) = {0} := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsp, hsq⟩
    rw [poleSet_finite_iff hp] at hsp
    rw [poleSet_finite_iff hq] at hsq
    rcases hsp with ⟨k, rfl⟩
    rcases hsq with ⟨l, hl⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hre : 2 * Real.pi * (k : ℝ) / Real.log p = 2 * Real.pi * (l : ℝ) / Real.log q :=
      Complex.ofReal_injective (mul_right_cancel₀ hI hl)
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hq.one_lt)
    have hkl_log : (k : ℝ) * Real.log q = (l : ℝ) * Real.log p := by
      have h1 : 2 * Real.pi * (k : ℝ) * Real.log q = 2 * Real.pi * (l : ℝ) * Real.log p := by
        have h := (div_eq_div_iff hlp.ne' hlq.ne').mp hre
        linarith
      nlinarith [Real.pi_pos]
    have hnat_pow : (q : ℝ) ^ k.natAbs = (p : ℝ) ^ l.natAbs := by
      have habs : (k.natAbs : ℝ) * Real.log q = (l.natAbs : ℝ) * Real.log p := by
        have h := congrArg abs hkl_log
        rw [abs_mul, abs_mul, abs_of_pos hlq, abs_of_pos hlp] at h
        have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hla : |(l : ℝ)| = (l.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rwa [hka, hla] at h
      have hexp := congrArg Real.exp habs
      rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hq.pos),
          Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)] at hexp
      exact hexp
    have hnat : q ^ k.natAbs = p ^ l.natAbs := by exact_mod_cast hnat_pow
    have hk0 : k.natAbs = 0 := by
      by_contra hk_ne
      have hqdvd : q ∣ p ^ l.natAbs := by
        rw [← hnat]
        exact dvd_pow_self q hk_ne
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqdvd
      exact hne ((hp.dvd_iff_eq hq.ne_one).mp hqp)
    have hk_zero : k = 0 := Int.natAbs_eq_zero.mp hk0
    simp [hk_zero]
  · rintro rfl
    exact ⟨zero_mem_poleSet _, zero_mem_poleSet _⟩

/-- Prime pole sets and the real pole set meet strictly at `{0}` (purely imaginary vs. real). -/
theorem poleSetPrime_inter_poleSetReal {p : ℕ} (hp : p.Prime) :
    poleSet (.finite p hp) ∩ poleSet .real = {0} := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsp, ⟨k, rfl⟩⟩
    rw [poleSet_finite_iff hp] at hsp
    rcases hsp with ⟨m, hm⟩
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    have hk_r : (k : ℝ) = 0 := by linarith
    have hk0 : k = 0 := by exact_mod_cast hk_r
    simp [hk0]
  · rintro rfl
    exact ⟨zero_mem_poleSet _, zero_mem_poleSet _⟩

/-- **Theorem C4 (All-Place Common Poles and Zeros).** Across ANY two distinct places `v₁ ≠ v₂`,
    the common poles of `Γ_v` are strictly `{0}` (the `𝔽₁` pole) and the common zeros are strictly
    `{1}` (the `𝔽₁` hidden zero, reflected from the massless pole by Tate reflection). -/
theorem theorem_C4_common_poles_and_zeros {v₁ v₂ : AdelicPlace} (hne : v₁ ≠ v₂) :
    poleSet v₁ ∩ poleSet v₂ = {0} ∧ zeroSet v₁ ∩ zeroSet v₂ = {1} := by
  have hpoles : poleSet v₁ ∩ poleSet v₂ = {0} := by
    cases v₁ with
    | one =>
      ext s
      simp only [Set.mem_inter_iff, poleSet, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rw [h]; exact zero_mem_poleSet v₂
    | real =>
      cases v₂ with
      | one =>
        ext s
        simp only [Set.mem_inter_iff, poleSet, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [h]; exact zero_mem_poleSet .real
      | real => exact absurd rfl hne
      | finite p hp =>
        rw [Set.inter_comm]
        exact poleSetPrime_inter_poleSetReal hp
    | finite p hp =>
      cases v₂ with
      | one =>
        ext s
        simp only [Set.mem_inter_iff, poleSet, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [h]; exact zero_mem_poleSet (.finite p hp)
      | real => exact poleSetPrime_inter_poleSetReal hp
      | finite q hq =>
        have hpq : p ≠ q := fun h ↦ hne (by subst h; rfl)
        exact poleSetPrime_inter_poleSetPrime hp hq hpq
  refine ⟨hpoles, ?_⟩
  ext s
  simp only [Set.mem_inter_iff, zeroSet, Set.mem_singleton_iff]
  change (1 - s ∈ poleSet v₁ ∧ 1 - s ∈ poleSet v₂) ↔ s = 1
  have hmem : (1 - s ∈ poleSet v₁ ∧ 1 - s ∈ poleSet v₂) ↔ 1 - s = 0 := by
    have := Set.ext_iff.mp hpoles (1 - s)
    simpa using this
  rw [hmem, sub_eq_zero, eq_comm]

/-- On real kinematics, the finite-place gamma factor vanishes iff `s = 1` (`q > 1`). -/
theorem gammaFinite_eq_zero_iff_real {q s : ℝ} (hq : 1 < q) (hs : s ≠ 0) :
    gammaFinite q s = 0 ↔ s = 1 := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hden : 1 - q ^ (-s) ≠ 0 := by
    intro h0
    have h1 : q ^ (-s) = 1 := by linarith
    have h2 : (-s) * Real.log q = 0 := by
      have := congrArg Real.log h1
      rw [Real.log_rpow hqpos, Real.log_one] at this
      exact this
    have : -s = 0 := (mul_eq_zero.mp h2).resolve_right hlog.ne'
    exact hs (neg_eq_zero.mp this)
  unfold gammaFinite
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hden0)
    · have h1 : q ^ (s - 1) = 1 := by linarith
      have h2 : (s - 1) * Real.log q = 0 := by
        have := congrArg Real.log h1
        rw [Real.log_rpow hqpos, Real.log_one] at this
        exact this
      have : s - 1 = 0 := (mul_eq_zero.mp h2).resolve_right hlog.ne'
      linarith
    · exact absurd hden0 hden
  · rintro rfl
    exact Or.inl (by simp)

end TheoremC4

/-! ## Section 3. Five-Leg Denef Amplitude (`1 + 10 + 15 = 26` Strata), Theorem S, and Theorem Z -/

section FiveLegDenef

/-- The 10 channels of five legs, indexed as unordered pairs `{i, j}` (`i < j`). -/
inductive Chan5 : Type where
  | c12 | c13 | c14 | c15 | c23 | c24 | c25 | c34 | c35 | c45
  deriving DecidableEq, Repr

/-- Exact list of the 10 five-leg channels. -/
def allChan5 : List Chan5 :=
  [.c12, .c13, .c14, .c15, .c23, .c24, .c25, .c34, .c35, .c45]

/-- Exact list of the 15 five-leg trivalent trees (pairs of disjoint 2-element channels). -/
def trees5 : List (Chan5 × Chan5) :=
  [ (.c12, .c34), (.c12, .c35), (.c12, .c45),
    (.c13, .c24), (.c13, .c25), (.c13, .c45),
    (.c14, .c23), (.c14, .c25), (.c14, .c35),
    (.c15, .c23), (.c15, .c24), (.c15, .c34),
    (.c23, .c45), (.c24, .c35), (.c25, .c34) ]

theorem card_allChan5 : allChan5.length = 10 := rfl
theorem card_trees5 : trees5.length = 15 := rfl

/-- Full 26-stratum (`1 + 10 + 15`) five-leg Denef tree amplitude at finite place `q`. -/
noncomputable def amp5Finite (q : ℝ) (X : Chan5 → ℝ) : ℝ :=
  (q ^ 2)⁻¹ *
    ((q - 2) * (q - 3) +
     (q - 2) * (q - 1) * (allChan5.map fun c ↦ 1 / (q ^ (X c) - 1)).sum +
     (q - 1) ^ 2 * (trees5.map fun p ↦ 1 / ((q ^ (X p.1) - 1) * (q ^ (X p.2) - 1))).sum)

/-- Full 26-stratum five-leg amplitude at the place one (`𝔽₁`). -/
noncomputable def amp5One (X : Chan5 → ℝ) : ℝ :=
  2 - (allChan5.map fun c ↦ 1 / X c).sum +
    (trees5.map fun p ↦ 1 / (X p.1 * X p.2)).sum

/-- Computable rational five-leg Denef amplitude at integer exponents. -/
def amp5FiniteQ (q : ℚ) (X : Chan5 → ℤ) : ℚ :=
  q⁻¹ ^ 2 *
    ((q - 2) * (q - 3) +
     (q - 2) * (q - 1) * (allChan5.map fun c ↦ 1 / (ratZpow q (X c) - 1)).sum +
     (q - 1) ^ 2 *
       (trees5.map fun p ↦ 1 / ((ratZpow q (X p.1) - 1) * (ratZpow q (X p.2) - 1))).sum)

/-- Computable rational five-leg place-one amplitude. -/
def amp5OneQ (X : Chan5 → ℚ) : ℚ :=
  2 - (allChan5.map fun c ↦ 1 / X c).sum +
    (trees5.map fun p ↦ 1 / (X p.1 * X p.2)).sum

/-- Anchor K-1 at `n = 5`: `q² * A_5^{(q)}(1, …, 1) = q² + 5 q + 1 = |M̄_{0,5}(𝔽_q)|`. -/
theorem amp5Finite_pointCount {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    q ^ 2 * amp5Finite q (fun _ ↦ 1) = q ^ 2 + 5 * q + 1 := by
  unfold amp5Finite allChan5 trees5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Real.rpow_one]
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  field_simp [hq0, hsub]
  ring

/-- Five-leg slice kinematics on `{X̃_{13} = 1}` (`e_{13} = 0`), with `a + b + c = 1` and
    `d + e + f = 1`. Every remaining pair variable is determined by Lemma 0:
    `X̃_{45} = a + d`, `X̃_{25} = b + e`, `X̃_{24} = c + f`. -/
def slice5Kin (a b c d e f : ℝ) : Chan5 → ℝ
  | .c12 => a
  | .c14 => b
  | .c15 => c
  | .c23 => d
  | .c34 => e
  | .c35 => f
  | .c13 => 1
  | .c45 => a + d
  | .c25 => b + e
  | .c24 => c + f

/-- Elementary algebraic cancellation identity behind the five-leg Denef split:
    the four strata containing a composite channel with exponent `x + y` cancel `u v - 1`
    identically and supply the missing diagonal product. -/
private lemma denef_composite_cancel {q u v : ℝ} (hq1 : q ≠ 1) (hu : u ≠ 1) (hv : v ≠ 1)
    (huv : u * v ≠ 1) :
    (q - 2) * (q - 1) * (1 / (u * v - 1)) +
      (q - 1) ^ 2 * (1 / ((q - 1) * (u * v - 1)) +
        1 / ((u - 1) * (u * v - 1)) + 1 / ((v - 1) * (u * v - 1))) =
      (q - 1) ^ 2 * (1 / ((u - 1) * (v - 1))) := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h2 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have h3 : v - 1 ≠ 0 := sub_ne_zero.mpr hv
  have h4 : u * v - 1 ≠ 0 := sub_ne_zero.mpr huv
  field_simp [h1, h2, h3, h4]
  ring

/-- **Theorem S at Five Legs (Every Finite Place `q`).** On the slice `X̃_{13} = 1`, the full
    26-stratum Denef tree sum factors algebraically and identically into the product of two
    four-leg amplitudes `A_4^{(q)}(a, b, c) · A_4^{(q)}(d, e, f)`. -/
theorem theorem_S_five_finite {q a b c d e f : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (ha : q ^ a ≠ 1) (hb : q ^ b ≠ 1) (hc : q ^ c ≠ 1)
    (hd : q ^ d ≠ 1) (he : q ^ e ≠ 1) (hf : q ^ f ≠ 1)
    (had : q ^ (a + d) ≠ 1) (hbe : q ^ (b + e) ≠ 1) (hcf : q ^ (c + f) ≠ 1) :
    amp5Finite q (slice5Kin a b c d e f) = amp4Finite q a b c * amp4Finite q d e f := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  set ua := q ^ a; set ub := q ^ b; set uc := q ^ c
  set ud := q ^ d; set ue := q ^ e; set uf := q ^ f
  have hadd1 : q ^ (a + d) = ua * ud := Real.rpow_add hq a d
  have hadd2 : q ^ (b + e) = ub * ue := Real.rpow_add hq b e
  have hadd3 : q ^ (c + f) = uc * uf := Real.rpow_add hq c f
  have hc1 := denef_composite_cancel hq1 ha hd (hadd1 ▸ had)
  have hc2 := denef_composite_cancel hq1 hb he (hadd2 ▸ hbe)
  have hc3 := denef_composite_cancel hq1 hc hf (hadd3 ▸ hcf)
  have hconst : (q - 2) * (q - 3) + (q - 2) * (q - 1) * (1 / (q - 1)) = (q - 2) ^ 2 := by
    field_simp [hq1']; ring
  unfold amp5Finite amp4Finite allChan5 trees5 slice5Kin
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Real.rpow_one,
    hadd1, hadd2, hadd3]
  have hcomm1 : (uc * uf - 1) * (uf - 1) = (uf - 1) * (uc * uf - 1) := mul_comm _ _
  have hcomm2 : (ub * ue - 1) * (ue - 1) = (ue - 1) * (ub * ue - 1) := mul_comm _ _
  change (q ^ 2)⁻¹ *
      ((q - 2) * (q - 3) +
       (q - 2) * (q - 1) *
         (1 / (ua - 1) + (1 / (q - 1) + (1 / (ub - 1) + (1 / (uc - 1) +
          (1 / (ud - 1) + (1 / (uc * uf - 1) + (1 / (ub * ue - 1) +
          (1 / (ue - 1) + (1 / (uf - 1) + 1 / (ua * ud - 1)))))))))) +
       (q - 1) ^ 2 *
         (1 / ((ua - 1) * (ue - 1)) + (1 / ((ua - 1) * (uf - 1)) +
          (1 / ((ua - 1) * (ua * ud - 1)) + (1 / ((q - 1) * (uc * uf - 1)) +
          (1 / ((q - 1) * (ub * ue - 1)) + (1 / ((q - 1) * (ua * ud - 1)) +
          (1 / ((ub - 1) * (ud - 1)) + (1 / ((ub - 1) * (ub * ue - 1)) +
          (1 / ((ub - 1) * (uf - 1)) + (1 / ((uc - 1) * (ud - 1)) +
          (1 / ((uc - 1) * (uc * uf - 1)) + (1 / ((uc - 1) * (ue - 1)) +
          (1 / ((ud - 1) * (ua * ud - 1)) + (1 / ((uc * uf - 1) * (uf - 1)) +
           1 / ((ub * ue - 1) * (ue - 1))))))))))))))))) =
    q⁻¹ * ((q - 2) + (q - 1) * (1 / (ua - 1) + 1 / (ub - 1) + 1 / (uc - 1))) *
      (q⁻¹ * ((q - 2) + (q - 1) * (1 / (ud - 1) + 1 / (ue - 1) + 1 / (uf - 1))))
  rw [hcomm1, hcomm2]
  have hs : ∀ x y : ℝ, 1 / (x * y) = (1 / x) * (1 / y) := fun x y ↦ by rw [one_div_mul_one_div]
  have hinner :
      (q - 2) * (q - 3) +
       (q - 2) * (q - 1) *
         (1 / (ua - 1) + (1 / (q - 1) + (1 / (ub - 1) + (1 / (uc - 1) +
          (1 / (ud - 1) + (1 / (uc * uf - 1) + (1 / (ub * ue - 1) +
          (1 / (ue - 1) + (1 / (uf - 1) + 1 / (ua * ud - 1)))))))))) +
       (q - 1) ^ 2 *
         (1 / ((ua - 1) * (ue - 1)) + (1 / ((ua - 1) * (uf - 1)) +
          (1 / ((ua - 1) * (ua * ud - 1)) + (1 / ((q - 1) * (uc * uf - 1)) +
          (1 / ((q - 1) * (ub * ue - 1)) + (1 / ((q - 1) * (ua * ud - 1)) +
          (1 / ((ub - 1) * (ud - 1)) + (1 / ((ub - 1) * (ub * ue - 1)) +
          (1 / ((ub - 1) * (uf - 1)) + (1 / ((uc - 1) * (ud - 1)) +
          (1 / ((uc - 1) * (uc * uf - 1)) + (1 / ((uc - 1) * (ue - 1)) +
          (1 / ((ud - 1) * (ua * ud - 1)) + (1 / ((uf - 1) * (uc * uf - 1)) +
           1 / ((ue - 1) * (ub * ue - 1)))))))))))))))) =
      ((q - 2) + (q - 1) * (1 / (ua - 1) + 1 / (ub - 1) + 1 / (uc - 1))) *
        ((q - 2) + (q - 1) * (1 / (ud - 1) + 1 / (ue - 1) + 1 / (uf - 1))) := by
    linear_combination hconst + hc1 + hc2 + hc3 +
      (q - 1) ^ 2 *
        (hs (ua - 1) (ud - 1) + hs (ua - 1) (ue - 1) + hs (ua - 1) (uf - 1) +
         hs (ub - 1) (ud - 1) + hs (ub - 1) (ue - 1) + hs (ub - 1) (uf - 1) +
         hs (uc - 1) (ud - 1) + hs (uc - 1) (ue - 1) + hs (uc - 1) (uf - 1))
  rw [hinner]
  ring

/-- **Theorem S at Five Legs (Place One `𝔽₁`).** Exact 26-stratum factorization at `p → 1`. -/
theorem theorem_S_five_one {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (had : a + d ≠ 0) (hbe : b + e ≠ 0) (hcf : c + f ≠ 0) :
    amp5One (slice5Kin a b c d e f) = amp4One a b c * amp4One d e f := by
  have h1 : -(1 / (a + d)) + (1 / (1 * (a + d)) + 1 / (a * (a + d)) + 1 / (d * (a + d))) =
      1 / (a * d) := by field_simp [ha, hd, had]; ring
  have h2 : -(1 / (b + e)) + (1 / (1 * (b + e)) + 1 / (b * (b + e)) + 1 / (e * (b + e))) =
      1 / (b * e) := by field_simp [hb, he, hbe]; ring
  have h3 : -(1 / (c + f)) + (1 / (1 * (c + f)) + 1 / (c * (c + f)) + 1 / (f * (c + f))) =
      1 / (c * f) := by field_simp [hc, hf, hcf]; ring
  unfold amp5One amp4One allChan5 trees5 slice5Kin
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, div_one]
  have hcomm1 : (c + f) * f = f * (c + f) := mul_comm _ _
  have hcomm2 : (b + e) * e = e * (b + e) := mul_comm _ _
  rw [hcomm1, hcomm2]
  have hs : ∀ x y : ℝ, 1 / (x * y) = (1 / x) * (1 / y) := fun x y ↦ by rw [one_div_mul_one_div]
  linear_combination h1 + h2 + h3 +
    (hs a d + hs a e + hs a f + hs b d + hs b e + hs b f + hs c d + hs c e + hs c f)

/-- **Theorem Z at Five Legs (Every Finite Place `q`).** When leg `1` decouples from legs `3` and
    `4` (`X̃_{13} = X̃_{14} = 1`), the 26-stratum five-leg amplitude vanishes identically at every
    finite place `q > 0` (`Γ_q(1) = 0`). -/
theorem theorem_Z_five_finite {q a c d e f : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (ha : q ^ a ≠ 1) (hc : q ^ c ≠ 1)
    (hd : q ^ d ≠ 1) (he : q ^ e ≠ 1) (hf : q ^ f ≠ 1)
    (had : q ^ (a + d) ≠ 1) (hbe : q ^ (1 + e) ≠ 1) (hcf : q ^ (c + f) ≠ 1)
    (hsum1 : a + 1 + c = 1) :
    amp5Finite q (slice5Kin a 1 c d e f) = 0 := by
  have hb : q ^ (1 : ℝ) ≠ 1 := by simpa using hq1
  rw [theorem_S_five_finite hq hq1 ha hb hc hd he hf had hbe hcf,
    amp4Finite_eq_gamma_prod hq ha hb hc hsum1, gammaFinite_one]
  ring

/-- **Theorem Z at Five Legs (Place One `𝔽₁`).** -/
theorem theorem_Z_five_one {a c d e f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (had : a + d ≠ 0) (hbe : 1 + e ≠ 0) (hcf : c + f ≠ 0)
    (hsum1 : a + 1 + c = 1) :
    amp5One (slice5Kin a 1 c d e f) = 0 := by
  rw [theorem_S_five_one ha one_ne_zero hc hd he hf had hbe hcf,
    amp4One_eq_gamma_prod ha one_ne_zero hc hsum1, gammaOneR_one]
  ring

/-- Certified hand known answers KA1–KA5 (`DOCS/III-KAMPYLE-THE-CURVE-PREREGISTRATION.md` §4). -/
theorem ka1_four_leg_p2 :
    amp4FiniteQ 2 2 3 (-4) = -31 / 105 ∧
      gammaFiniteQ 2 2 * gammaFiniteQ 2 3 * gammaFiniteQ 2 (-4) = -31 / 105 := by
  constructor <;> norm_num [amp4FiniteQ, gammaFiniteQ, ratZpow]

theorem ka2_four_leg_p3 :
    amp4FiniteQ 3 2 2 (-3) = -5 / 26 ∧
      gammaFiniteQ 3 2 * gammaFiniteQ 3 2 * gammaFiniteQ 3 (-3) = -5 / 26 := by
  constructor <;> norm_num [amp4FiniteQ, gammaFiniteQ, ratZpow]

def ka3KinQ : Chan5 → ℤ
  | .c12 => 2 | .c23 => 3 | .c34 => 5 | .c45 => 5 | .c15 => -2
  | .c13 => 1 | .c14 => 1 | .c24 => -9 | .c25 => 6 | .c35 => -7

theorem ka3_five_leg_hidden_zero_p2 : amp5FiniteQ 2 ka3KinQ = 0 := by
  norm_num [amp5FiniteQ, ratZpow, allChan5, trees5, ka3KinQ]

theorem ka4_five_leg_placeOne : amp5OneQ (fun c ↦ (ka3KinQ c : ℚ)) = 0 := by
  norm_num [amp5OneQ, allChan5, trees5, ka3KinQ]

def ka5KinQ : Chan5 → ℤ
  | .c12 => 2 | .c23 => 3 | .c34 => 5 | .c45 => 5 | .c15 => 6
  | .c13 => 1 | .c14 => -7 | .c24 => -1 | .c25 => -2 | .c35 => -7

theorem ka5_five_leg_slice_p2 :
    amp5FiniteQ 2 ka5KinQ = 108375 / 790321 ∧
      gammaFiniteQ 2 2 * gammaFiniteQ 2 6 * gammaFiniteQ 2 (-7) *
        (gammaFiniteQ 2 3 * gammaFiniteQ 2 (-7) * gammaFiniteQ 2 5) = 108375 / 790321 := by
  constructor <;> norm_num [amp5FiniteQ, gammaFiniteQ, ratZpow, allChan5, trees5, ka5KinQ]

end FiveLegDenef

/-! ## Section 4. Six-Leg Stable-Tree Combinatorics (`1 + 25 + 105 + 105 = 236` Strata) -/

section SixLegDenef

/-- Normalized six-leg channels represented as bitmasks in `0..63` (bits `0..5` represent legs
    `1..6`): the 15 pairs and the 10 triples containing leg `1` (bit `0`). -/
def chan6List : List ℕ :=
  [ 3, 5, 9, 17, 33, 6, 10, 18, 34, 12, 20, 36, 24, 40, 48,
    7, 11, 19, 35, 13, 21, 37, 25, 41, 49 ]

/-- Two distinct normalized channels `a, b` (masks in `63 = 2^6 - 1`) are compatible iff one side
    is contained in or disjoint from the other (`a ⊆ b`, `b ⊆ a`, `a ∩ b = ∅`, or `a ∪ b = 63`). -/
def compat6 (a b : ℕ) : Bool :=
  a ≠ b &&
    (((a &&& b) == a) || ((a &&& b) == b) || ((a &&& b) == 0) || ((a ||| b) == 63))

/-- Indexed bitmask lookup on `0..24`. -/
def chan6Mask (i : ℕ) : ℕ :=
  chan6List.getD i 0

/-- Exact list of all 2-channel compatible strata (`105` codimension-2 strata of `M̄_{0,6}`). -/
def strata6_2 : List (ℕ × ℕ) :=
  (List.range 25).flatMap fun i ↦
    ((List.range 25).filter fun j ↦ i < j && compat6 (chan6Mask i) (chan6Mask j)).map
      fun j ↦ (i, j)

/-- Exact list of all 3-channel compatible strata (`105` trivalent trees of `M̄_{0,6}`). -/
def strata6_3 : List (ℕ × ℕ × ℕ) :=
  strata6_2.flatMap fun ⟨i, j⟩ ↦
    ((List.range 25).filter fun k ↦
      j < k &&
      compat6 (chan6Mask i) (chan6Mask k) &&
      compat6 (chan6Mask j) (chan6Mask k)).map fun k ↦ (i, j, k)

theorem card_chan6 : chan6List.length = 25 := by decide
theorem card_strata6_2 : strata6_2.length = 105 := by decide

set_option maxRecDepth 200000 in
theorem card_strata6_3 : strata6_3.length = 105 := by decide

/-- Total number of stable-tree strata of `M̄_{0,6}` is `1 + 25 + 105 + 105 = 236`. -/
theorem card_total_strata6 : 1 + chan6List.length + strata6_2.length + strata6_3.length = 236 := by
  rw [card_chan6, card_strata6_2, card_strata6_3]

/-- Vertex-weight product `∏_v N_{val v}(q)` for a 1-channel stratum (pair splits `6 → 3 + 5`,
    giving `N_5(q) = (q - 2)(q - 3)`; triple splits `6 → 4 + 4`, giving `N_4(q)² = (q - 2)²`). -/
def wt6_1 (q : ℚ) (i : ℕ) : ℚ :=
  if i < 15 then (q - 2) * (q - 3) else (q - 2) ^ 2

/-- Vertex-weight product `∏_v χ_{val v}` at `p → 1` for a 1-channel stratum (`χ_5 = 2`,
    `χ_4² = 1`). -/
def chi6_1 (i : ℕ) : ℚ :=
  if i < 15 then 2 else 1

/-- Full 236-stratum computable rational Denef evaluator `R_6(q) = q³ A_6^{(q)}` on a 25-entry
    channel list `Xs`. -/
def amp6FiniteR6Q (q : ℚ) (Xs : List ℤ) : ℚ :=
  let f : ℕ → ℚ := fun i ↦ 1 / (ratZpow q (Xs.getD i 1) - 1)
  (q - 2) * (q - 3) * (q - 4) +
  (q - 1) * ((List.range 25).map fun i ↦ wt6_1 q i * f i).sum +
  (q - 2) * (q - 1) ^ 2 * (strata6_2.map fun ⟨i, j⟩ ↦ f i * f j).sum +
  (q - 1) ^ 3 * (strata6_3.map fun ⟨i, j, k⟩ ↦ f i * f j * f k).sum

/-- Full 236-stratum computable rational six-leg amplitude at the place one (`𝔽₁`, `p → 1`). -/
def amp6OneQ (Xs : List ℤ) : ℚ :=
  let g : ℕ → ℚ := fun i ↦ 1 / (Xs.getD i 1 : ℚ)
  (-6 : ℚ) +
  ((List.range 25).map fun i ↦ chi6_1 i * g i).sum -
  (strata6_2.map fun ⟨i, j⟩ ↦ g i * g j).sum +
  (strata6_3.map fun ⟨i, j, k⟩ ↦ g i * g j * g k).sum

lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_mul]

/-- Anchor K-1 at `n = 6`: at `X ≡ 1`, the 236-stratum sum equals
    `q³ + 16 q² + 16 q + 1 = |M̄_{0,6}(𝔽_q)|`. -/
theorem amp6Finite_pointCount (q : ℚ) (hq1 : q ≠ 1) :
    amp6FiniteR6Q q (List.replicate 25 1) = q ^ 3 + 16 * q ^ 2 + 16 * q + 1 := by
  have hget : ∀ i : ℕ, (List.replicate 25 (1 : ℤ)).getD i 1 = 1 := fun i ↦ by
    by_cases h : i < 25
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  have h1 : ((List.range 25).map fun i ↦ wt6_1 q i).sum =
      15 * ((q - 2) * (q - 3)) + 10 * (q - 2) ^ 2 := by
    simp only [List.range_succ, List.range_zero, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt6_1]
    norm_num
    ring
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  unfold amp6FiniteR6Q
  simp only [hget, ratZpow, show (0 : ℤ) ≤ 1 by decide, ↓reduceIte, Int.toNat_one, pow_one]
  rw [list_sum_map_mul_right (List.range 25) (wt6_1 q) (1 / (q - 1)), h1]
  have hs2 : (strata6_2.map fun _ ↦ (1 : ℚ) / (q - 1) * (1 / (q - 1))).sum =
      105 * (1 / (q - 1) * (1 / (q - 1))) := by
    rw [List.map_const', List.sum_replicate, card_strata6_2, nsmul_eq_mul]
    norm_num
  have hs3 : (strata6_3.map fun _ ↦ (1 : ℚ) / (q - 1) * (1 / (q - 1)) * (1 / (q - 1))).sum =
      105 * (1 / (q - 1) * (1 / (q - 1)) * (1 / (q - 1))) := by
    rw [List.map_const', List.sum_replicate, card_strata6_3, nsmul_eq_mul]
    norm_num
  rw [hs2, hs3]
  field_simp [hsub]
  ring

/-- Build the 25-entry integer channel list from the 9 planar variables
    `(X13, X24, X35, X46, X15, X26, X14, X25, X36)`. -/
def chan6OfPlanar (X13 X24 X35 X46 X15 X26 X14 X25 X36 : ℤ) : List ℤ :=
  let e12 := X13 - 1
  let e23 := X24 - 1
  let e34 := X35 - 1
  let e45 := X46 - 1
  let e56 := X15 - 1
  let e16 := X26 - 1
  let e13 := X14 - X13 - X24
  let e24 := X25 - X24 - X35
  let e35 := X36 - X35 - X46
  let e46 := X14 - X46 - X15
  let e15 := X25 - X15 - X26
  let e26 := X36 - X26 - X13
  let e14 := X15 + X24 - X14 - X25
  let e25 := X26 + X35 - X25 - X36
  let e36 := X13 + X46 - X36 - X14
  [ e12 + 1, e13 + 1, e14 + 1, e15 + 1, e16 + 1,
    e23 + 1, e24 + 1, e25 + 1, e26 + 1,
    e34 + 1, e35 + 1, e36 + 1,
    e45 + 1, e46 + 1,
    e56 + 1,
    e12 + e13 + e23 + 2,
    e12 + e14 + e24 + 2,
    e12 + e15 + e25 + 2,
    e12 + e16 + e26 + 2,
    e13 + e14 + e34 + 2,
    e13 + e15 + e35 + 2,
    e13 + e16 + e36 + 2,
    e14 + e15 + e45 + 2,
    e14 + e16 + e46 + 2,
    e15 + e16 + e56 + 2 ]

/-- Exact 25-channel list on the 5-dimensional Theorem-G family `G(A, B, C, D, δ)`. -/
def chan6OfGInt (A B C D δ : ℤ) : List ℤ :=
  chan6OfPlanar (A + 1) (D + 1) (A + B - D + δ + 1) 1 (2 + A + B + δ)
    (-1 - A - B - C) (A + D + 2) (1 + δ) (-B - C)

/-- Exact 9-gamma Theorem-G product at finite `q` (`q³ ∏_{nine} Γ_q`). -/
def theoremGProdR6Q (q : ℚ) (A B C D δ : ℤ) : ℚ :=
  q ^ 3 *
    gammaFiniteQ q (1 + C) * gammaFiniteQ q (-1 - A - B - C) * gammaFiniteQ q (1 + D) *
    gammaFiniteQ q (B - D) * gammaFiniteQ q (1 + A + B - D + δ) * gammaFiniteQ q (D - B - δ) *
    gammaFiniteQ q (1 + A + B + C - D) * gammaFiniteQ q (-1 - A - B - C + D - δ) *
    gammaFiniteQ q (1 + δ)

/-- Exact 9-gamma Theorem-G product at the place one (`𝔽₁`). -/
def theoremGProdOneQ (A B C D δ : ℚ) : ℚ :=
  gammaOneQ (1 + C) * gammaOneQ (-1 - A - B - C) * gammaOneQ (1 + D) *
  gammaOneQ (B - D) * gammaOneQ (1 + A + B - D + δ) * gammaOneQ (D - B - δ) *
  gammaOneQ (1 + A + B + C - D) * gammaOneQ (-1 - A - B - C + D - δ) * gammaOneQ (1 + δ)

set_option maxRecDepth 400000 in
/-- Certified 236-tree benchmarks from `KAMPYLE` Addenda I, II, IV:
    star point (`KA8`, `KA9`), symmetric point (`KA10`), Theorem-G point `P1` (`KG2`, `KG3`, `KG4`),
    9-distinct-argument point `P2` (`KG7`), non-split zero `F1` (`KF1`), and sighted negative
    control `OFF1` (`KOFF`). -/
theorem ka8_ka9_star_point :
    amp6FiniteR6Q 2 (chan6OfPlanar 2 2 5 3 7 3 4 10 8) / 8 = -1023 / 25039 ∧
      amp6OneQ (chan6OfPlanar 2 2 5 3 7 3 4 10 8) = -10 / 81 := by
  decide +kernel

set_option maxRecDepth 400000 in
theorem ka10_symmetric_point_nonzero :
    amp6FiniteR6Q 2 (chan6OfPlanar 2 2 2 2 2 2 2 2 2) = -1694 / 135 := by
  decide +kernel

set_option maxRecDepth 400000 in
theorem kg2_kg3_kg4_P1_matches_236_trees :
    amp6FiniteR6Q 2 (chan6OfGInt 4 (-2) (-2) 2 (-2)) = -77841 / 1715 ∧
      theoremGProdR6Q 2 4 (-2) (-2) 2 (-2) = -77841 / 1715 ∧
      amp6FiniteR6Q 3 (chan6OfGInt 4 (-2) (-2) 2 (-2)) = -7496192 / 76895 ∧
      theoremGProdR6Q 3 4 (-2) (-2) 2 (-2) = -7496192 / 76895 ∧
      amp6OneQ (chan6OfGInt 4 (-2) (-2) 2 (-2)) = -400 / 27 ∧
      theoremGProdOneQ 4 (-2) (-2) 2 (-2) = -400 / 27 := by
  decide +kernel

set_option maxRecDepth 400000 in
theorem kg7_P2_matches_236_trees :
    amp6OneQ (chan6OfGInt (-4) 5 1 (-3) 2) = -33 / 64 ∧
      theoremGProdOneQ (-4) 5 1 (-3) 2 = -33 / 64 := by
  decide +kernel

set_option maxRecDepth 400000 in
theorem kf1_F1_nonsplit_classO_zero :
    amp6FiniteR6Q 2 (chan6OfGInt 1 1 1 (-4) 0) = 0 ∧
      amp6FiniteR6Q 3 (chan6OfGInt 1 1 1 (-4) 0) = 0 ∧
      amp6OneQ (chan6OfGInt 1 1 1 (-4) 0) = 0 ∧
      theoremGProdR6Q 2 1 1 1 (-4) 0 = 0 := by
  decide +kernel

set_option maxRecDepth 400000 in
/-- Sighted negative control (`KOFF`): moving one step off `G` breaks the 9-gamma product. -/
theorem koff_OFF1_disagrees :
    amp6FiniteR6Q 2 (chan6OfPlanar 5 3 (-1) 1 2 (-1) 8 (-1) 5) ≠
      theoremGProdR6Q 2 4 (-2) (-2) 2 (-2) := by
  decide +kernel

end SixLegDenef

/-! ## Section 5. Lemma ST (Star–Triangle Uniqueness) & Theorem G (Four-Move Proof) -/

section TheoremGStarTriangle

/-- An abstract place-universal local gamma factor obeying Tate reflection and `Γ(1) = 0`. -/
structure LocalPlaceGamma (R : Type*) [Field R] where
  G : R → R
  G_one : G 1 = 0
  G_refl : ∀ s : R, G s ≠ 0 → G s * G (1 - s) = 1

/-- **Lemma ST (Möbius Covariance of the Star–Triangle Kernel).**
    For any three positive scale factors `d₁, d₂, d₃ > 0` (`d_k = |g'(z_k)|`) and `dw > 0`
    (`|g'(w)|`) and real exponents `a₁ + a₂ + a₃ = -2`, the Möbius Jacobian of the star integrand
    `∏ |g(w) - g(z_k)|^{a_k} d(g(w))` cancels the `w`-weight identically and matches the triangle
    factor `∏ |g(z_i) - g(z_j)|^{-1 - a_k}` exactly. -/
theorem mobius_star_triangle_jacobian {dw d1 d2 d3 a1 a2 a3 : ℝ}
    (hdw : 0 < dw) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hsum : a1 + a2 + a3 = -2) :
    ((dw ^ (1 / 2 : ℝ) * d1 ^ (1 / 2 : ℝ)) ^ a1 *
      (dw ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ)) ^ a2 *
      (dw ^ (1 / 2 : ℝ) * d3 ^ (1 / 2 : ℝ)) ^ a3) * dw =
    (d1 ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ)) ^ (-1 - a3) *
      (d1 ^ (1 / 2 : ℝ) * d3 ^ (1 / 2 : ℝ)) ^ (-1 - a2) *
      (d2 ^ (1 / 2 : ℝ) * d3 ^ (1 / 2 : ℝ)) ^ (-1 - a1) := by
  have hhalf : ∀ {x a : ℝ}, 0 < x → (x ^ (1 / 2 : ℝ)) ^ a = x ^ (a / 2) := fun hx ↦ by
    rw [← Real.rpow_mul hx.le]; ring_nf
  rw [Real.mul_rpow (Real.rpow_nonneg hdw.le _) (Real.rpow_nonneg hd1.le _),
    Real.mul_rpow (Real.rpow_nonneg hdw.le _) (Real.rpow_nonneg hd2.le _),
    Real.mul_rpow (Real.rpow_nonneg hdw.le _) (Real.rpow_nonneg hd3.le _),
    Real.mul_rpow (Real.rpow_nonneg hd1.le _) (Real.rpow_nonneg hd2.le _),
    Real.mul_rpow (Real.rpow_nonneg hd1.le _) (Real.rpow_nonneg hd3.le _),
    Real.mul_rpow (Real.rpow_nonneg hd2.le _) (Real.rpow_nonneg hd3.le _)]
  simp only [hhalf hdw, hhalf hd1, hhalf hd2, hhalf hd3]
  have hdw_cancel : dw ^ (a1 / 2) * dw ^ (a2 / 2) * dw ^ (a3 / 2) * dw = 1 := by
    rw [← Real.rpow_add hdw, ← Real.rpow_add hdw, ← Real.rpow_add_one hdw.ne']
    have hz : a1 / 2 + a2 / 2 + a3 / 2 + 1 = 0 := by linarith
    rw [hz, Real.rpow_zero]
  have hd1_eq : d1 ^ ((-1 - a3) / 2) * d1 ^ ((-1 - a2) / 2) = d1 ^ (a1 / 2) := by
    rw [← Real.rpow_add hd1]; congr 1; linarith
  have hd2_eq : d2 ^ ((-1 - a3) / 2) * d2 ^ ((-1 - a1) / 2) = d2 ^ (a2 / 2) := by
    rw [← Real.rpow_add hd2]; congr 1; linarith
  have hd3_eq : d3 ^ ((-1 - a2) / 2) * d3 ^ ((-1 - a1) / 2) = d3 ^ (a3 / 2) := by
    rw [← Real.rpow_add hd3]; congr 1; linarith
  calc
    dw ^ (a1 / 2) * d1 ^ (a1 / 2) * (dw ^ (a2 / 2) * d2 ^ (a2 / 2)) *
        (dw ^ (a3 / 2) * d3 ^ (a3 / 2)) * dw
      = (dw ^ (a1 / 2) * dw ^ (a2 / 2) * dw ^ (a3 / 2) * dw) *
          (d1 ^ (a1 / 2) * d2 ^ (a2 / 2) * d3 ^ (a3 / 2)) := by ring
    _ = 1 * (d1 ^ (a1 / 2) * d2 ^ (a2 / 2) * d3 ^ (a3 / 2)) := by rw [hdw_cancel]
    _ = (d1 ^ ((-1 - a3) / 2) * d1 ^ ((-1 - a2) / 2)) *
          (d2 ^ ((-1 - a3) / 2) * d2 ^ ((-1 - a1) / 2)) *
          (d3 ^ ((-1 - a2) / 2) * d3 ^ ((-1 - a1) / 2)) := by rw [one_mul, hd1_eq, hd2_eq, hd3_eq]
    _ = d1 ^ ((-1 - a3) / 2) * d2 ^ ((-1 - a3) / 2) *
          (d1 ^ ((-1 - a2) / 2) * d3 ^ ((-1 - a2) / 2)) *
          (d2 ^ ((-1 - a1) / 2) * d3 ^ ((-1 - a1) / 2)) := by ring

/-- Symmetric edge-exponent matrix on the 5-dimensional Theorem-G family
    `G = {e_13 = e_26 = e_45 = 0, X̃_124 = 1}` (indices `0..5` represent legs `1..6`). -/
def edgeG (A B C D δ : ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![ ![0, A, 0, B, C, -2 - A - B - C],
     ![A, 0, D, -1 - A - B, -1 + B - D, 0],
     ![0, D, 0, A + B - D + δ, -2 - A - 2 * B - C + D - δ, B + C - D],
     ![B, -1 - A - B, A + B - D + δ, 0, 0, -1 - B + D - δ],
     ![C, -1 + B - D, -2 - A - 2 * B - C + D - δ, 0, 0, 1 + A + B + δ],
     ![-2 - A - B - C, 0, B + C - D, -1 - B + D - δ, 1 + A + B + δ, 0] ]

/-- `edgeG` is symmetric, zero on the diagonal, and obeys all six Möbius conditions
    `∑_j e_{ij} = -2`, along with `e_13 = e_26 = e_45 = 0` and `X̃_124 = 1`. -/
theorem edgeG_mobius_and_family (A B C D δ : ℝ) :
    (∀ i j : Fin 6, edgeG A B C D δ i j = edgeG A B C D δ j i) ∧
    (∀ i : Fin 6, ∑ j : Fin 6, edgeG A B C D δ i j = -2) ∧
    edgeG A B C D δ 0 2 = 0 ∧
    edgeG A B C D δ 1 5 = 0 ∧
    edgeG A B C D δ 3 4 = 0 ∧
    (edgeG A B C D δ 0 1 + edgeG A B C D δ 0 3 + edgeG A B C D δ 1 3 + 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [edgeG]
  · intro i; fin_cases i <;> simp [edgeG, Fin.sum_univ_six] <;> ring
  · simp [edgeG]
  · simp [edgeG]
  · simp [edgeG]
  · simp [edgeG]; ring

/-- **Theorem G (Exact Four-Move Star–Triangle Gamma Factorization at Every Place).**
    Executing Move 1 (open triangle `124` into star `w`), Move 2 (integrate star `z_1`),
    Move 3 (integrate star `z_2`), Move 4 (integrate star `z_5`), and evaluating the residual
    4-leg amplitude `(w, 3, 4, 6)` cancels all three opening constants identically and yields
    the exact 9-gamma product whose 9 arguments are `(X̃_15, X̃_16, X̃_23, X̃_25, X̃_34, X̃_46,
    X̃_125, X̃_146, X̃_156)` summing to `3`. -/
theorem theorem_G_four_move_gamma_identity {R : Type*} [Field R] (Γ : LocalPlaceGamma R)
    (A B C D δ : R)
    (h1 : Γ.G (1 + A + B) ≠ 0) (h2 : Γ.G (-B) ≠ 0) (h3 : Γ.G (-A) ≠ 0) :
    let openConst := (Γ.G (1 + A + B) * Γ.G (-B) * Γ.G (-A))⁻¹
    let move2 := Γ.G (1 + A + B) * Γ.G (1 + C) * Γ.G (-1 - A - B - C)
    let move3 := Γ.G (-B) * Γ.G (1 + D) * Γ.G (B - D)
    let move4 := Γ.G (1 + A + B + C - D) * Γ.G (-1 - A - B - C + D - δ) * Γ.G (1 + δ)
    let move5 := Γ.G (D - B - δ) * Γ.G (-A) * Γ.G (1 + A + B - D + δ)
    openConst * move2 * move3 * move4 * move5 =
      Γ.G (1 + C) * Γ.G (-1 - A - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
      Γ.G (1 + A + B - D + δ) * Γ.G (D - B - δ) *
      Γ.G (1 + A + B + C - D) * Γ.G (-1 - A - B - C + D - δ) * Γ.G (1 + δ) ∧
    (1 + C) + (-1 - A - B - C) + (1 + D) + (B - D) + (1 + A + B - D + δ) + (D - B - δ) +
      (1 + A + B + C - D) + (-1 - A - B - C + D - δ) + (1 + δ) = 3 := by
  dsimp only
  refine ⟨?_, by ring⟩
  field_simp [h1, h2, h3]

/-- Verify that every one of the 5 star integrals in the four-move proof satisfies the exact
    Möbius weight condition `a₁ + a₂ + a₃ = -2`. -/
theorem theorem_G_all_five_stars_mobius (A B C D δ : ℝ) :
    ((A + B) + (-1 - B) + (-1 - A) = -2) ∧
    ((A + B) + C + (-2 - A - B - C) = -2) ∧
    ((-1 - B) + D + (-1 + B - D) = -2) ∧
    ((A + B + C - D) + (-2 - A - 2 * B - C + D - δ) + (B + δ) = -2) ∧
    ((D - B - 1 - δ) + (-1 - A) + (A + B - D + δ) = -2) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Unconditional Convergence & Tonelli Lawfulness Witness (`KAMPYLE` Addendum IV D-2 + P3).**
    At `(A, B, C, D, δ) = (-1/2, -1/5, -1/2, -3/5, -1/2)`, all 25 channel variables of the 6-leg
    integral are strictly positive AND all 15 exponents across all 5 star integrals are strictly
    greater than `-1`. -/
theorem theoremG_convergence_witness :
    let A : ℝ := -1 / 2
    let B : ℝ := -1 / 5
    let C : ℝ := -1 / 2
    let D : ℝ := -3 / 5
    let δ : ℝ := -1 / 2
    (0 < 1 + C ∧ 0 < -1 - A - B - C ∧ 0 < 1 + D ∧ 0 < B - D ∧
     0 < 1 + A + B - D + δ ∧ 0 < D - B - δ ∧
     0 < 1 + A + B + C - D ∧ 0 < -1 - A - B - C + D - δ ∧ 0 < 1 + δ) ∧
    (0 < 1 + A ∧ 0 < 1 + B ∧ 0 < -A - B ∧ 0 < -1 - A - 2 * B - C + D - δ ∧
     0 < 1 + B + C - D ∧ 0 < 2 + A + B + δ ∧ 0 < 2 + A + D ∧ 0 < -B - C ∧
     0 < 2 + A + 2 * B - D + δ ∧ 0 < -A - 2 * B + D - δ ∧ 0 < -A - D ∧ 0 < 2 + B + C) ∧
    (-1 < A + B ∧ -1 < -1 - B ∧ -1 < -1 - A ∧
     -1 < C ∧ -1 < -2 - A - B - C ∧
     -1 < D ∧ -1 < -1 + B - D ∧
     -1 < A + B + C - D ∧ -1 < -2 - A - 2 * B - C + D - δ ∧ -1 < δ ∧
     -1 < D - B - 1 - δ ∧ -1 < A + B - D + δ) := by
  norm_num

/-- **Corollary D-3(i) (Four-Dimensional Non-Split Class-`O` Zero Family `F`).**
    On `F = G ∩ {X̃_156 = 1}` (`δ = 0`), the 9-gamma product of Theorem G vanishes identically at
    EVERY place (`Γ_v(1) = 0`), even though no leg is decoupled from two others. -/
theorem theoremG_vanishes_on_family_F {R : Type*} [Field R] (Γ : LocalPlaceGamma R)
    (A B C D : R) :
    Γ.G (1 + C) * Γ.G (-1 - A - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
      Γ.G (1 + A + B - D + 0) * Γ.G (D - B - 0) *
      Γ.G (1 + A + B + C - D) * Γ.G (-1 - A - B - C + D - 0) * Γ.G (1 + 0) = 0 := by
  simp [Γ.G_one]

/-- Embedding of Addendum III's 2-parameter non-split zero plane `C-1(t, u)` into `F`,
    reproducing all 9 factor arguments `1+t+u, -t, -t, -u, u, 1+t-u, 1+2t, -1-2t, 1`. -/
theorem planeC1_embeds_in_F {R : Type*} [Field R] (Γ : LocalPlaceGamma R) (t u : R) :
    let A := t
    let B := -1 - t - u
    let C := t + u
    let D := -1 - t
    let δ : R := 0
    (1 + C = 1 + t + u ∧ -1 - A - B - C = -t ∧ 1 + D = -t ∧ B - D = -u ∧
     1 + A + B - D + δ = 1 + t - u ∧ D - B - δ = u ∧
     1 + A + B + C - D = 1 + 2 * t ∧ -1 - A - B - C + D - δ = -1 - 2 * t ∧
     1 + δ = 1) ∧
    Γ.G (1 + C) * Γ.G (-1 - A - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
      Γ.G (1 + A + B - D + δ) * Γ.G (D - B - δ) *
      Γ.G (1 + A + B + C - D) * Γ.G (-1 - A - B - C + D - δ) * Γ.G (1 + δ) = 0 := by
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩, ?_⟩
  exact theoremG_vanishes_on_family_F Γ t (-1 - t - u) (t + u) (-1 - t)

/-- **Split-Slice Consistency (`A = 0`):** When `e_12 = A = 0`, two of the nine gamma factors
    cancel via Tate reflection `Γ_v(D - B - δ) Γ_v(1 + B - D + δ) = 1`, collapsing Theorem G to
    the exact 7-gamma double-split product of Addendum I. -/
theorem theoremG_slice_A_zero {R : Type*} [Field R] (Γ : LocalPlaceGamma R) (B C D δ : R)
    (hcancel : Γ.G (D - B - δ) ≠ 0) :
    Γ.G (1 + C) * Γ.G (-1 - 0 - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
      Γ.G (1 + 0 + B - D + δ) * Γ.G (D - B - δ) *
      Γ.G (1 + 0 + B + C - D) * Γ.G (-1 - 0 - B - C + D - δ) * Γ.G (1 + δ) =
    Γ.G (1 + C) * Γ.G (-1 - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
      Γ.G (1 + B + C - D) * Γ.G (-1 - B - C + D - δ) * Γ.G (1 + δ) := by
  have hrefl : Γ.G (D - B - δ) * Γ.G (1 + 0 + B - D + δ) = 1 := by
    have h1 : 1 + 0 + B - D + δ = 1 - (D - B - δ) := by ring
    rw [h1]
    exact Γ.G_refl (D - B - δ) hcancel
  have heq : -1 - 0 - B - C = -1 - B - C := by ring
  have heq2 : 1 + 0 + B + C - D = 1 + B + C - D := by ring
  rw [heq, heq2]
  calc
    Γ.G (1 + C) * Γ.G (-1 - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
        Γ.G (1 + 0 + B - D + δ) * Γ.G (D - B - δ) *
        Γ.G (1 + B + C - D) * Γ.G (-1 - B - C + D - δ) * Γ.G (1 + δ)
      = (Γ.G (D - B - δ) * Γ.G (1 + 0 + B - D + δ)) *
          (Γ.G (1 + C) * Γ.G (-1 - B - C) * Γ.G (1 + D) * Γ.G (B - D) *
            Γ.G (1 + B + C - D) * Γ.G (-1 - B - C + D - δ) * Γ.G (1 + δ)) := by ring
    _ = 1 * _ := by rw [hrefl]
    _ = _ := one_mul _

/-- **Exact `S_3` Symmetry of the Nine Theorem-G Channels:** The generators `(1 2)(3 6)` and
    `(1 2 4)(3 6 5)` fixing the decoupled matching `{(1,3), (2,6), (4,5)}` and transversal `{1,2,4}`
    preserve the 9-channel set identically. -/
theorem theoremG_S3_invariance :
    let nine : Finset (Finset (Fin 6)) :=
      { {0, 4}, {0, 5}, {1, 2}, {1, 4}, {2, 3}, {3, 5},
        {0, 1, 4}, {0, 3, 5}, {0, 4, 5} }
    let norm : Finset (Fin 6) → Finset (Fin 6) := fun s ↦
      if s.card = 3 ∧ (0 : Fin 6) ∉ s then sᶜ else s
    let g1 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 5
    let g2 : Equiv.Perm (Fin 6) :=
      Equiv.swap 0 1 * Equiv.swap 1 3 * (Equiv.swap 2 5 * Equiv.swap 5 4)
    nine.image (fun s ↦ norm (s.map g1.toEmbedding)) = nine ∧
    nine.image (fun s ↦ norm (s.map g2.toEmbedding)) = nine := by
  decide

end TheoremGStarTriangle

/-! ## Section 6. Genus-One `M_{1,11}` Cusp Jump & Ramanujan `691` Divided-Difference Law -/

section GenusOneAnd691

/-- Vandermonde matrix `V_{i, j} = x_i ^ j` with the last column replaced by `f (x_i)`. -/
def divDiffMatrix (d : ℕ) (f : ℤ → ℤ) (x : Fin (d + 2) → ℤ) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
  Matrix.of fun i j ↦
    if j.val ≤ d then (x i) ^ j.val else f (x i)

/-- Cleared `(d + 1)`-th divided difference of `f` on `d + 2` nodes `x`, defined directly as
    `det (divDiffMatrix d f x)` (matching the signed Vandermonde sum). -/
def clearedDivDiff (d : ℕ) (f : ℤ → ℤ) (x : Fin (d + 2) → ℤ) : ℤ :=
  (divDiffMatrix d f x).det

/-- **Universal Polynomial Annihilation Theorem.** For EVERY `d : ℕ`, EVERY integer polynomial
    `P : ℤ[X]` of degree `≤ d`, and EVERY `(d + 2)`-point window `x`, the cleared `(d + 1)`-th
    divided difference vanishes identically: `clearedDivDiff d (fun z ↦ P.eval z) x = 0`. -/
theorem clearedDivDiff_polynomial_eq_zero (d : ℕ) (P : ℤ[X]) (hdeg : P.natDegree ≤ d)
    (x : Fin (d + 2) → ℤ) :
    clearedDivDiff d (fun z ↦ P.eval z) x = 0 := by
  unfold clearedDivDiff
  let last : Fin (d + 2) := Fin.last (d + 1)
  let c : Fin (d + 2) → ℤ := fun j ↦
    if j.val ≤ d then P.coeff j.val else -1
  have hzero : (divDiffMatrix d (fun z ↦ P.eval z) x).mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, divDiffMatrix, Matrix.of_apply, c]
    rw [Fin.sum_univ_castSucc]
    have hlast_term :
        (if (Fin.last (d + 1)).val ≤ d then x i ^ (Fin.last (d + 1)).val else P.eval (x i)) *
          (if (Fin.last (d + 1)).val ≤ d then P.coeff (Fin.last (d + 1)).val else -1) =
        -P.eval (x i) := by
      simp
    rw [hlast_term]
    have hfront :
        (∑ j : Fin (d + 1),
          (if j.castSucc.val ≤ d then x i ^ j.castSucc.val else P.eval (x i)) *
            (if j.castSucc.val ≤ d then P.coeff j.castSucc.val else -1)) =
        P.eval (x i) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        ← Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * (x i) ^ k) (d + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
      simp only [Fin.val_castSucc, hj, ↓reduceIte]
      ring
    rw [hfront]
    ring
  have hadj := congrArg (divDiffMatrix d (fun z ↦ P.eval z) x).adjugate.mulVec hzero
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  have hcomp := congrFun hadj last
  simpa [c, last] using hcomp

/-- **Universal Congruence-to-Divisibility Theorem.** If `f(x_i) ≡ P(x_i) (mod m)` for an integer
    polynomial `P` of degree `≤ d` at every point `x_i` of the window, then
    `m ∣ clearedDivDiff d f x`. -/
theorem clearedDivDiff_dvd_of_modEq_poly (d : ℕ) (m : ℤ) (P : ℤ[X]) (hdeg : P.natDegree ≤ d)
    (f : ℤ → ℤ) (x : Fin (d + 2) → ℤ)
    (hmod : ∀ i : Fin (d + 2), m ∣ (f (x i) - P.eval (x i))) :
    m ∣ clearedDivDiff d f x := by
  have hzero : clearedDivDiff d (fun z ↦ P.eval z) x = 0 :=
    clearedDivDiff_polynomial_eq_zero d P hdeg x
  have hdiff : m ∣ (clearedDivDiff d f x - clearedDivDiff d (fun z ↦ P.eval z) x) := by
    unfold clearedDivDiff
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    let last : Fin (d + 2) := Fin.last (d + 1)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hrest :
        ∏ j ∈ Finset.univ.erase last, divDiffMatrix d f x (σ j) j =
        ∏ j ∈ Finset.univ.erase last, divDiffMatrix d (fun z ↦ P.eval z) x (σ j) j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ last := (Finset.mem_erase.mp hj).1
      have hj_le : j.val ≤ d := by
        have hlt := j.isLt
        have hne : j.val ≠ d + 1 := fun h ↦ hj_ne (Fin.ext h)
        omega
      simp [divDiffMatrix, hj_le]
    rw [hrest, ← sub_mul]
    refine dvd_mul_of_dvd_left ?_ _
    have hlast_not : ¬ last.val ≤ d := by simp [last]
    simpa [divDiffMatrix, hlast_not] using hmod (σ last)
  rwa [hzero, sub_zero] at hdiff

/-- **Ramanujan `691` Divided-Difference Theorem (`KAMPYLE` Stage K2 / Results 6 & 7).**
    For any 13-point window `x` on which `τ(x_i) ≡ 1 + x_i¹¹ (mod 691)` (Ramanujan's congruence
    at primes), `691` divides the cleared 12th divided difference of `τ`, and for any genus-one
    11-pointed count `c₁₁(z) = Q(z) - τ(z)` (`deg Q ≤ 11`), `691 ∣ clearedDivDiff 11 c₁₁ x`. -/
theorem ramanujan_691_divides_clearedDivDiff_11 (τ : ℤ → ℤ) (Q : ℤ[X]) (hQ : Q.natDegree ≤ 11)
    (x : Fin 13 → ℤ)
    (hram : ∀ i : Fin 13, (691 : ℤ) ∣ (τ (x i) - (1 + (x i) ^ 11))) :
    (691 : ℤ) ∣ clearedDivDiff 11 τ x ∧
      (691 : ℤ) ∣ clearedDivDiff 11 (fun z ↦ Q.eval z - τ z) x := by
  let P_ram : ℤ[X] := 1 + Polynomial.X ^ 11
  have hP_deg : P_ram.natDegree ≤ 11 := by
    dsimp [P_ram]
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have h1 : (691 : ℤ) ∣ clearedDivDiff 11 τ x := by
    refine clearedDivDiff_dvd_of_modEq_poly 11 691 P_ram hP_deg τ x fun i ↦ ?_
    simpa [P_ram] using hram i
  have h2 : (691 : ℤ) ∣ clearedDivDiff 11 (fun z ↦ Q.eval z - τ z) x := by
    refine clearedDivDiff_dvd_of_modEq_poly 11 691 (Q - P_ram)
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hQ hP_deg))
      (fun z ↦ Q.eval z - τ z) x fun i ↦ ?_
    have heq : (Q.eval (x i) - τ (x i)) - (Q - P_ram).eval (x i) =
        -(τ (x i) - (1 + (x i) ^ 11)) := by
      simp [P_ram]
    rw [heq]
    exact dvd_neg.mpr (hram i)
  exact ⟨h1, h2⟩

/-- Explicit Eichler–Selberg / Birch even Frobenius trace moments `M_0, M_2, M_4, M_6, M_8, M_10`
    (`KAMPYLE` Addendum V E-2): pure integer polynomials in `p` through `m = 8`, with `−τ(p)`
    entering at `m = 10`. -/
def birchMoment (p tau_p : ℤ) : ℕ → ℤ
  | 0 => p
  | 2 => p ^ 2 - 1
  | 4 => 2 * p ^ 3 - 3 * p - 1
  | 6 => 5 * p ^ 4 - 9 * p ^ 2 - 5 * p - 1
  | 8 => 14 * p ^ 5 - 28 * p ^ 3 - 20 * p ^ 2 - 7 * p - 1
  | 10 => 42 * p ^ 6 - 90 * p ^ 4 - 75 * p ^ 3 - 35 * p ^ 2 - 9 * p - 1 - tau_p
  | _ => 0

/-- Multiply a coefficient list `cs` (representing `∑ c_m T^m`) by the linear factor `(a - T)`. -/
def mulSubX (a : ℤ) (cs : List ℤ) : List ℤ :=
  (List.range (cs.length + 1)).map fun m ↦
    a * cs.getD m 0 - (if m = 0 then 0 else cs.getD (m - 1) 0)

/-- Computable coefficient list of `∏_{k=0}^{r-1} ((p - k) - T)`. -/
def genus1Coeffs (p : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | r + 1 => mulSubX (p - (r : ℤ)) (genus1Coeffs p r)

/-- Computable genus-one `n`-pointed curve count `c_n(p) = |M_{1,n}(𝔽_p)|` for `1 ≤ n ≤ 11`. -/
def genus1Count (p tau_p : ℤ) (n : ℕ) : ℤ :=
  let cs := genus1Coeffs p (n - 1)
  ((List.range n).map fun m ↦ cs.getD m 0 * birchMoment p tau_p m).sum

/-- Length and leading coefficient `(-1)^r` of `genus1Coeffs p r`. -/
theorem genus1Coeffs_length_and_lead (p : ℤ) (r : ℕ) :
    (genus1Coeffs p r).length = r + 1 ∧ (genus1Coeffs p r).getD r 0 = (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp [genus1Coeffs]
  | succ r ih =>
    obtain ⟨hlen, hlead⟩ := ih
    refine ⟨by simp [genus1Coeffs, mulSubX, hlen], ?_⟩
    simp only [genus1Coeffs, mulSubX, hlen]
    have hlt : r + 1 < r + 1 + 1 := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hlt])]
    simp only [List.getElem_map, List.getElem_range, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    have hge : (genus1Coeffs p r).getD (r + 1) 0 = 0 := by
      rw [List.getD_eq_default _ _ (by omega)]
    rw [hge, hlead, pow_succ]
    ring

/-- Hand known answers `KH5` (`c_1..c_4`). -/
theorem genus1Count_explicit_1_to_4 (p tau_p : ℤ) :
    genus1Count p tau_p 1 = p ∧
    genus1Count p tau_p 2 = p ^ 2 ∧
    genus1Count p tau_p 3 = p ^ 3 - 1 ∧
    genus1Count p tau_p 4 = p ^ 4 - p ^ 2 - 3 * p + 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [genus1Count, genus1Coeffs, birchMoment]
  · simp [genus1Count, genus1Coeffs, mulSubX, birchMoment, List.range_succ]; ring
  · simp [genus1Count, genus1Coeffs, mulSubX, birchMoment, List.range_succ]; ring
  · simp [genus1Count, genus1Coeffs, mulSubX, birchMoment, List.range_succ]; ring

/-- For `n ≤ 10`, `genus1Count p tau_p n` is completely independent of the cusp form `τ(p)`
    (pure polynomial in `p`), while at `n = 11` the cusp form enters with exact coefficient `-1`. -/
theorem genus1Count_indep_le_10_and_cusp_at_11 (p tau_p : ℤ) :
    (∀ n : ℕ, n ≤ 10 → genus1Count p tau_p n = genus1Count p 0 n) ∧
    genus1Count p tau_p 11 + tau_p = genus1Count p 0 11 := by
  have hbm_lt : ∀ m : ℕ, m < 10 → birchMoment p tau_p m = birchMoment p 0 m := by
    intro m hm
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  refine ⟨?_, ?_⟩
  · intro n hn
    unfold genus1Count
    dsimp only
    congr 1
    refine List.map_congr_left fun m hm ↦ ?_
    have hmlt : m < 10 := lt_of_lt_of_le (List.mem_range.mp hm) hn
    rw [hbm_lt m hmlt]
  · unfold genus1Count
    dsimp only
    have hlead10 : (genus1Coeffs p 10).getD 10 0 = 1 := by
      have h := (genus1Coeffs_length_and_lead p 10).2
      norm_num at h
      exact h
    rw [show (11 - 1 : ℕ) = 10 by rfl, List.range_succ (n := 10)]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hfront :
        ((List.range 10).map fun m ↦ (genus1Coeffs p 10).getD m 0 * birchMoment p tau_p m) =
        (List.range 10).map fun m ↦ (genus1Coeffs p 10).getD m 0 * birchMoment p 0 m :=
      List.map_congr_left fun m hm ↦ by rw [hbm_lt m (List.mem_range.mp hm)]
    rw [hfront, hlead10]
    simp [birchMoment]
    ring

/-- Certified hand benchmarks `KH6` (`c_11(5) = 0` with `τ(5) = 4830`) and `KH7`
    (`c_11(7) = 68342400` with `τ(7) = -16744`). -/
theorem genus1Count_11_at_5_and_7 :
    genus1Count 5 4830 11 = 0 ∧ genus1Count 7 (-16744) 11 = 68342400 := by
  decide

end GenusOneAnd691

/-! ## Section 7. Every Prime `p ≥ 5`: the Count of the Curves, and the Law of 691 -/

section GenusOneEveryPrime

open Aperanton.DeltaLaw Aperanton.BirchKampyleMoments

/-- A sum over a mapped range list is the sum over the range. -/
lemma list_range_map_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The value at `t` of the polynomial with the coefficient list `cs`. -/
def evalCoeffs (cs : List ℤ) (t : ℤ) : ℤ :=
  ∑ m ∈ Finset.range cs.length, cs.getD m 0 * t ^ m

lemma mulSubX_length (a : ℤ) (cs : List ℤ) : (mulSubX a cs).length = cs.length + 1 := by
  simp [mulSubX]

lemma mulSubX_getD (a : ℤ) (cs : List ℤ) (m : ℕ) :
    (mulSubX a cs).getD m 0 = a * cs.getD m 0 - (if m = 0 then 0 else cs.getD (m - 1) 0) := by
  by_cases h : m < cs.length + 1
  · unfold mulSubX
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · have h1 : cs.getD m 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h2 : cs.getD (m - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h3 : m ≠ 0 := by omega
    rw [List.getD_eq_default _ _ (by rw [mulSubX_length]; omega), h1, h2]
    simp [h3]

/-- Multiplying a coefficient list by `a - T` multiplies its value at `t` by `a - t`. -/
theorem evalCoeffs_mulSubX (a : ℤ) (cs : List ℤ) (t : ℤ) :
    evalCoeffs (mulSubX a cs) t = (a - t) * evalCoeffs cs t := by
  unfold evalCoeffs
  rw [mulSubX_length, Finset.sum_range_succ']
  simp only [mulSubX_getD, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, pow_zero, mul_one,
    sub_zero]
  have hlast : cs.getD cs.length 0 = 0 := List.getD_eq_default _ _ le_rfl
  have hshift : ∑ m ∈ Finset.range cs.length, cs.getD (m + 1) 0 * t ^ (m + 1) + cs.getD 0 0 =
      ∑ m ∈ Finset.range cs.length, cs.getD m 0 * t ^ m := by
    have h := Finset.sum_range_succ' (fun m => cs.getD m 0 * t ^ m) cs.length
    rw [Finset.sum_range_succ, hlast] at h
    simp only [zero_mul, add_zero, pow_zero, mul_one] at h
    exact h.symm
  have hexp : ∑ m ∈ Finset.range cs.length, (a * cs.getD (m + 1) 0 - cs.getD m 0) * t ^ (m + 1) =
      a * ∑ m ∈ Finset.range cs.length, cs.getD (m + 1) 0 * t ^ (m + 1) -
        t * ∑ m ∈ Finset.range cs.length, cs.getD m 0 * t ^ m := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hexp]
  linear_combination a * hshift

/-- The coefficient list `genus1Coeffs p r` is that of `∏_{k < r} ((p - k) - T)`. -/
theorem evalCoeffs_genus1Coeffs (p : ℤ) (r : ℕ) (t : ℤ) :
    evalCoeffs (genus1Coeffs p r) t = ∏ k ∈ Finset.range r, (p - (k : ℤ) - t) := by
  induction r with
  | zero => simp [genus1Coeffs, evalCoeffs]
  | succ r ih =>
    rw [genus1Coeffs, evalCoeffs_mulSubX, ih, Finset.prod_range_succ]
    ring

/-- The number of the points of the curve `y² = x³ + a x + b` over `ℤ/p`, the point at infinity
counted. -/
def curvePoints (p : ℕ) [NeZero p] (a b : ZMod p) : ℤ := (affinePoints p a b : ℤ) + 1

/-- The sum over the models `(a, b)` of the number of the ordered `(n - 1)`-tuples of distinct
points other than the origin: `(p - 1)` times the number `c_n(p)` of the curves of genus one with
`n` marked points over `ℤ/p` (KAMPYLE Addendum V, E-1). -/
def genus1PairSum (p : ℕ) [NeZero p] (n : ℕ) : ℤ :=
  ∑ ab ∈ nonsingPairs p, ∏ k ∈ Finset.range (n - 1), (curvePoints p ab.1 ab.2 - ((k : ℤ) + 1))

/-- **The moments of the trace of Frobenius are the moments of Addendum V at every prime
`p ≥ 5`.** -/
theorem momentSum_eq_birchMoment (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : m ≤ 11) :
    momentSum p m = ((p : ℤ) - 1) * birchMoment (p : ℤ) (tauZ p) m := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨h0, h2, h4, h6, h8, h10⟩ := momentSum_even_of_prime p hp5
  interval_cases m
  · rw [h0]; rfl
  · rw [momentSum_odd p hp2 (by decide)]; simp [birchMoment]
  · rw [h2]; rfl
  · rw [momentSum_odd p hp2 (by decide)]; simp [birchMoment]
  · rw [h4]; rfl
  · rw [momentSum_odd p hp2 (by decide)]; simp [birchMoment]
  · rw [h6]; rfl
  · rw [momentSum_odd p hp2 (by decide)]; simp [birchMoment]
  · rw [h8]; rfl
  · rw [momentSum_odd p hp2 (by decide)]; simp [birchMoment]
  · rw [h10]; rfl
  · rw [momentSum_odd p hp2 (by decide)]; simp [birchMoment]

/-- **The count of the curves of genus one with `n ≤ 11` marked points at every prime `p ≥ 5`.**
The sum over the models is `(p - 1)` times `genus1Count p τ(p) n`, with `τ(p)` the coefficient of
the cusp form of weight twelve. -/
theorem genus1PairSum_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : n ≤ 11) :
    genus1PairSum p n = ((p : ℤ) - 1) * genus1Count (p : ℤ) (tauZ p) n := by
  have hlen : (genus1Coeffs (p : ℤ) (n - 1)).length = n := by
    rw [(genus1Coeffs_length_and_lead _ _).1]; omega
  have hpt : ∀ ab : ZMod p × ZMod p,
      ∏ k ∈ Finset.range (n - 1), (curvePoints p ab.1 ab.2 - ((k : ℤ) + 1)) =
        ∑ m ∈ Finset.range n,
          (genus1Coeffs (p : ℤ) (n - 1)).getD m 0 * (frobTrace p ab.1 ab.2) ^ m := by
    intro ab
    have h := evalCoeffs_genus1Coeffs (p : ℤ) (n - 1) (frobTrace p ab.1 ab.2)
    unfold evalCoeffs at h
    rw [hlen] at h
    rw [h]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold curvePoints frobTrace
    ring
  unfold genus1PairSum
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hcount : genus1Count (p : ℤ) (tauZ p) n =
      ∑ m ∈ Finset.range n,
        (genus1Coeffs (p : ℤ) (n - 1)).getD m 0 * birchMoment (p : ℤ) (tauZ p) m := by
    unfold genus1Count
    exact list_range_map_sum _ n
  rw [hcount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum]
  have hm' : m ≤ 11 := by have := Finset.mem_range.mp hm; omega
  have hmom := momentSum_eq_birchMoment p hp5 m hm'
  unfold momentSum at hmom
  rw [hmom]
  ring

/-- The closed forms of the counts `c_5, …, c_11` (KAMPYLE RESULTS 6, the unguessed column, here as
polynomial identities): at `n ≤ 10` a polynomial in `p` of degree `n`, at `n = 11` a polynomial of
degree `11` less `τ(p)`. -/
theorem genus1Count_explicit_5_to_11 (p tau_p : ℤ) :
    genus1Count p tau_p 5 = p ^ 5 - 5 * p ^ 3 - p ^ 2 + 15 * p - 12 ∧
    genus1Count p tau_p 6 = p ^ 6 - 15 * p ^ 4 + 25 * p ^ 3 + 19 * p ^ 2 - 80 * p + 60 ∧
    genus1Count p tau_p 7 =
      p ^ 7 - 35 * p ^ 5 + 125 * p ^ 4 - 126 * p ^ 3 - 155 * p ^ 2 + 490 * p - 360 ∧
    genus1Count p tau_p 8 =
      p ^ 8 - 70 * p ^ 6 + 399 * p ^ 5 - 931 * p ^ 4 + 735 * p ^ 3 + 1210 * p ^ 2 - 3444 * p
        + 2520 ∧
    genus1Count p tau_p 9 =
      p ^ 9 - 126 * p ^ 7 + 1022 * p ^ 6 - 3759 * p ^ 5 + 7280 * p ^ 4 - 5104 * p ^ 3
        - 9982 * p ^ 2 + 27468 * p - 20160 ∧
    genus1Count p tau_p 10 =
      p ^ 10 - 210 * p ^ 8 + 2274 * p ^ 7 - 11655 * p ^ 6 + 34944 * p ^ 5 - 62140 * p ^ 4
        + 42126 * p ^ 3 + 89124 * p ^ 2 - 245664 * p + 181440 ∧
    genus1Count p tau_p 11 =
      p ^ 11 - 330 * p ^ 9 + 4575 * p ^ 8 - 30657 * p ^ 7 + 124992 * p ^ 6 - 336820 * p ^ 5
        + 584550 * p ^ 4 - 406769 * p ^ 3 - 865316 * p ^ 2 + 2437776 * p - 1814400 - tau_p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [genus1Count, genus1Coeffs, mulSubX, birchMoment, List.range_succ]; ring)

/-- **For `n ≤ 10` the count is a polynomial in `p` of degree at most `n`** (no cusp form
enters). -/
theorem genus1Count_polynomial_le_ten (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 10) :
    ∃ P : ℤ[X], P.natDegree ≤ n ∧ ∀ p tau_p : ℤ, genus1Count p tau_p n = P.eval p := by
  obtain ⟨h1, h2, h3, h4⟩ := fun p t => genus1Count_explicit_1_to_4 p t |>.1,
    fun p t => (genus1Count_explicit_1_to_4 p t).2.1,
    fun p t => (genus1Count_explicit_1_to_4 p t).2.2.1,
    fun p t => (genus1Count_explicit_1_to_4 p t).2.2.2
  have h5 := fun p t => (genus1Count_explicit_5_to_11 p t).1
  have h6 := fun p t => (genus1Count_explicit_5_to_11 p t).2.1
  have h7 := fun p t => (genus1Count_explicit_5_to_11 p t).2.2.1
  have h8 := fun p t => (genus1Count_explicit_5_to_11 p t).2.2.2.1
  have h9 := fun p t => (genus1Count_explicit_5_to_11 p t).2.2.2.2.1
  have h10 := fun p t => (genus1Count_explicit_5_to_11 p t).2.2.2.2.2.1
  interval_cases n
  · exact ⟨X, by compute_degree, fun p t => by rw [h1]; simp⟩
  · exact ⟨X ^ 2, by compute_degree, fun p t => by rw [h2]; simp⟩
  · exact ⟨X ^ 3 - 1, by compute_degree, fun p t => by rw [h3]; simp⟩
  · exact ⟨X ^ 4 - X ^ 2 - 3 * X + 3, by compute_degree, fun p t => by rw [h4]; simp⟩
  · exact ⟨X ^ 5 - 5 * X ^ 3 - X ^ 2 + 15 * X - 12, by compute_degree,
      fun p t => by rw [h5]; simp⟩
  · exact ⟨X ^ 6 - 15 * X ^ 4 + 25 * X ^ 3 + 19 * X ^ 2 - 80 * X + 60, by compute_degree,
      fun p t => by rw [h6]; simp⟩
  · exact ⟨X ^ 7 - 35 * X ^ 5 + 125 * X ^ 4 - 126 * X ^ 3 - 155 * X ^ 2 + 490 * X - 360,
      by compute_degree, fun p t => by rw [h7]; simp⟩
  · exact ⟨X ^ 8 - 70 * X ^ 6 + 399 * X ^ 5 - 931 * X ^ 4 + 735 * X ^ 3 + 1210 * X ^ 2
        - 3444 * X + 2520, by compute_degree, fun p t => by rw [h8]; simp⟩
  · exact ⟨X ^ 9 - 126 * X ^ 7 + 1022 * X ^ 6 - 3759 * X ^ 5 + 7280 * X ^ 4 - 5104 * X ^ 3
        - 9982 * X ^ 2 + 27468 * X - 20160, by compute_degree, fun p t => by rw [h9]; simp⟩
  · exact ⟨X ^ 10 - 210 * X ^ 8 + 2274 * X ^ 7 - 11655 * X ^ 6 + 34944 * X ^ 5 - 62140 * X ^ 4
        + 42126 * X ^ 3 + 89124 * X ^ 2 - 245664 * X + 181440, by compute_degree,
      fun p t => by rw [h10]; simp⟩

/-- The polynomial part of the count at eleven marked points. -/
noncomputable def genus1ElevenPoly : ℤ[X] :=
  X ^ 11 - 330 * X ^ 9 + 4575 * X ^ 8 - 30657 * X ^ 7 + 124992 * X ^ 6 - 336820 * X ^ 5
    + 584550 * X ^ 4 - 406769 * X ^ 3 - 865316 * X ^ 2 + 2437776 * X - 1814400

theorem genus1ElevenPoly_natDegree_le : genus1ElevenPoly.natDegree ≤ 11 := by
  unfold genus1ElevenPoly
  compute_degree

/-- **At eleven marked points the count is a polynomial of degree `11` less `τ`.** -/
theorem genus1Count_eleven (p tau_p : ℤ) :
    genus1Count p tau_p 11 = genus1ElevenPoly.eval p - tau_p := by
  rw [(genus1Count_explicit_5_to_11 p tau_p).2.2.2.2.2.2]
  simp [genus1ElevenPoly]

/-- Ramanujan's congruence at a prime, as a divisibility in `ℤ` (from `RamanujanCongruence`). -/
theorem ramanujan_dvd_of_prime {p : ℕ} (hp : p.Prime) :
    (691 : ℤ) ∣ tauZ p - (1 + (p : ℤ) ^ 11) := by
  have h := Aperanton.RamanujanCongruence.ramanujan_prime hp
  have h' : ((tauZ p - (1 + (p : ℤ) ^ 11) : ℤ) : ZMod 691) = 0 := by
    push_cast
    rw [h]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 691).mp h'

/-- The cleared divided difference reads the function at the nodes only. -/
theorem clearedDivDiff_congr (d : ℕ) (f g : ℤ → ℤ) (x : Fin (d + 2) → ℤ)
    (h : ∀ i, f (x i) = g (x i)) : clearedDivDiff d f x = clearedDivDiff d g x := by
  unfold clearedDivDiff divDiffMatrix
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs
  · rfl
  · exact h i

/-- The number of the curves of genus one with eleven marked points over `ℤ/z`, for a prime `z`
(and `0` otherwise): the sum over the models divided by `z - 1`. -/
def genus1Eleven (z : ℤ) : ℤ :=
  if h : z.toNat.Prime then
    haveI : NeZero z.toNat := ⟨h.ne_zero⟩
    genus1PairSum z.toNat 11 / ((z.toNat : ℤ) - 1)
  else 0

/-- At a prime `p ≥ 5` the count at eleven marked points is the polynomial less `τ(p)`. -/
theorem genus1Eleven_of_prime (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    genus1Eleven (p : ℤ) = genus1ElevenPoly.eval (p : ℤ) - tauZ p := by
  have hp1 : ((p : ℤ) - 1) ≠ 0 := by
    have : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    omega
  simp only [genus1Eleven, Int.toNat_natCast, hp.out, ↓reduceDIte]
  rw [genus1PairSum_eq p hp5 11 (by norm_num) le_rfl, Int.mul_ediv_cancel_left _ hp1,
    genus1Count_eleven]

/-- **The law of 691 at the surface with one handle and eleven legs, with no hypothesis.** On every
window of thirteen primes: `691` divides the cleared twelfth divided difference of `τ`, and of the
polynomial less `τ`; on every window of thirteen primes `≥ 5` it divides that of the count of the
curves of genus one with eleven marked points. -/
theorem ramanujan_691_window_of_primes (x : Fin 13 → ℕ) (hx : ∀ i, (x i).Prime) :
    (691 : ℤ) ∣ clearedDivDiff 11 (fun z : ℤ => tauZ z.toNat) (fun i => (x i : ℤ)) ∧
    (691 : ℤ) ∣ clearedDivDiff 11 (fun z : ℤ => genus1ElevenPoly.eval z - tauZ z.toNat)
      (fun i => (x i : ℤ)) ∧
    ((∀ i, 5 ≤ x i) → (691 : ℤ) ∣ clearedDivDiff 11 genus1Eleven (fun i => (x i : ℤ))) := by
  have h := ramanujan_691_divides_clearedDivDiff_11 (fun z : ℤ => tauZ z.toNat) genus1ElevenPoly
    genus1ElevenPoly_natDegree_le (fun i => (x i : ℤ))
    (fun i => by simpa using ramanujan_dvd_of_prime (hx i))
  refine ⟨h.1, h.2, fun h5 => ?_⟩
  rw [clearedDivDiff_congr 11 genus1Eleven
    (fun z : ℤ => genus1ElevenPoly.eval z - tauZ z.toNat) (fun i => (x i : ℤ)) (fun i => by
      have : Fact (x i).Prime := ⟨hx i⟩
      simpa using genus1Eleven_of_prime (x i) (h5 i))]
  exact h.2

/-- Modulo `691` the count at eleven marked points is a polynomial in `p`: the cusp form is
congruent to the Eisenstein series there. -/
theorem genus1Eleven_modEq_polynomial (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (691 : ℤ) ∣ genus1Eleven (p : ℤ) - (genus1ElevenPoly - 1 - X ^ 11).eval (p : ℤ) := by
  rw [genus1Eleven_of_prime p hp5]
  have h := ramanujan_dvd_of_prime (Fact.out : p.Prime)
  have he : genus1ElevenPoly.eval (p : ℤ) - tauZ p - (genus1ElevenPoly - 1 - X ^ 11).eval (p : ℤ) =
      -(tauZ p - (1 + (p : ℤ) ^ 11)) := by
    simp
    ring
  rw [he]
  exact dvd_neg.mpr h

/-! ### No polynomial is the count at eleven marked points -/

/-- **The growth of `τ` at the primes.** From the tenth moment of the trace of Frobenius and the
bound of Hasse: `|τ(p)| ≤ 1024 p⁶` at every prime `p ≥ 5`. -/
theorem abs_tauZ_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : |tauZ p| ≤ 1024 * (p : ℤ) ^ 6 := by
  have hH : Aperanton.EichlerSelbergTwelve.HasseAt p :=
    Aperanton.HasseBound.hasseAt_of_prime p hp5
  have hterm : ∀ ab ∈ nonsingPairs p,
      0 ≤ (frobTrace p ab.1 ab.2) ^ 10 ∧ (frobTrace p ab.1 ab.2) ^ 10 ≤ 1024 * (p : ℤ) ^ 5 := by
    intro ab hab
    have hne : 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 := (Finset.mem_filter.mp hab).2
    have h2 := hH ab hne
    have h0 : 0 ≤ (frobTrace p ab.1 ab.2) ^ 2 := sq_nonneg _
    have e : (frobTrace p ab.1 ab.2) ^ 10 = ((frobTrace p ab.1 ab.2) ^ 2) ^ 5 := by ring
    rw [e]
    refine ⟨pow_nonneg h0 5, ?_⟩
    calc ((frobTrace p ab.1 ab.2) ^ 2) ^ 5 ≤ (4 * (p : ℤ)) ^ 5 := pow_le_pow_left₀ h0 h2.le 5
      _ = 1024 * (p : ℤ) ^ 5 := by ring
  have hcard : ((nonsingPairs p).card : ℤ) = (p : ℤ) ^ 2 - p := by
    unfold nonsingPairs
    rw [Aperanton.EichlerSelbergTwelve.nonsingular_weierstrass_card_eq p hp5]
    have hle : p ≤ p ^ 2 := by nlinarith
    push_cast [Nat.cast_sub hle]
    ring
  have hlo : 0 ≤ momentSum p 10 := Finset.sum_nonneg fun ab hab => (hterm ab hab).1
  have hhi : momentSum p 10 ≤ ((p : ℤ) ^ 2 - p) * (1024 * (p : ℤ) ^ 5) := by
    have h := Finset.sum_le_card_nsmul (nonsingPairs p)
      (fun ab => (frobTrace p ab.1 ab.2) ^ 10) (1024 * (p : ℤ) ^ 5)
      (fun ab hab => (hterm ab hab).2)
    rw [nsmul_eq_mul, hcard] at h
    exact h
  have h10 := (momentSum_even_of_prime p hp5).2.2.2.2.2
  have hp : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hp1 : 0 < (p : ℤ) - 1 := by omega
  rw [h10] at hlo hhi
  have hX0 : 0 ≤ 42 * (p : ℤ) ^ 6 - 90 * (p : ℤ) ^ 4 - 75 * (p : ℤ) ^ 3 - 35 * (p : ℤ) ^ 2 -
      9 * (p : ℤ) - 1 - tauZ p := nonneg_of_mul_nonneg_right hlo hp1
  have hX1 : 42 * (p : ℤ) ^ 6 - 90 * (p : ℤ) ^ 4 - 75 * (p : ℤ) ^ 3 - 35 * (p : ℤ) ^ 2 -
      9 * (p : ℤ) - 1 - tauZ p ≤ 1024 * (p : ℤ) ^ 6 := by
    refine le_of_mul_le_mul_left ?_ hp1
    calc ((p : ℤ) - 1) * (42 * (p : ℤ) ^ 6 - 90 * (p : ℤ) ^ 4 - 75 * (p : ℤ) ^ 3 -
          35 * (p : ℤ) ^ 2 - 9 * (p : ℤ) - 1 - tauZ p)
        ≤ ((p : ℤ) ^ 2 - p) * (1024 * (p : ℤ) ^ 5) := hhi
      _ = ((p : ℤ) - 1) * (1024 * (p : ℤ) ^ 6) := by ring
  have h1p : (1 : ℤ) ≤ (p : ℤ) := by omega
  have hp4 : (1 : ℤ) ≤ (p : ℤ) ^ 4 := one_le_pow₀ h1p
  have hp14 : (p : ℤ) ≤ (p : ℤ) ^ 4 := by
    calc (p : ℤ) = (p : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℤ) ^ 4 := pow_le_pow_right₀ h1p (by norm_num)
  have hp24 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 4 := pow_le_pow_right₀ h1p (by norm_num)
  have hp34 : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 4 := pow_le_pow_right₀ h1p (by norm_num)
  have hp46 : 5 * (p : ℤ) ^ 4 ≤ (p : ℤ) ^ 6 := by
    have h25 : (5 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
    calc 5 * (p : ℤ) ^ 4 ≤ (p : ℤ) ^ 2 * (p : ℤ) ^ 4 :=
          mul_le_mul_of_nonneg_right h25 (by positivity)
      _ = (p : ℤ) ^ 6 := by ring
  have n6 : (0 : ℤ) ≤ (p : ℤ) ^ 6 := by positivity
  have n4 : (0 : ℤ) ≤ (p : ℤ) ^ 4 := by positivity
  have n3 : (0 : ℤ) ≤ (p : ℤ) ^ 3 := by positivity
  have n2 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem tauZ_five : tauZ 5 = 4830 := by decide +kernel

theorem tauZ_seven : tauZ 7 = -16744 := by decide +kernel

theorem tauZ_eleven : tauZ 11 = 534612 := by decide +kernel

theorem tauZ_thirteen : tauZ 13 = -577738 := by decide +kernel

theorem tauZ_seventeen : tauZ 17 = -6905934 := by decide +kernel

theorem tauZ_nineteen : tauZ 19 = 10661420 := by decide +kernel

theorem tauZ_twentythree : tauZ 23 = 18643272 := by decide +kernel

theorem tauZ_twentynine : tauZ 29 = 128406630 := by decide +kernel

/-- The eight primes from `5` to `29`. -/
def tauNodes : Fin 8 → ℕ := ![5, 7, 11, 13, 17, 19, 23, 29]

/-- The weights of the seventh divided difference on the eight primes, cleared of their
denominators. -/
def tauWeights : Fin 8 → ℤ := ![-110, 378, -1540, 2079, -1848, 1188, -154, 7]

theorem tauNodes_prime (i : Fin 8) : (tauNodes i).Prime ∧ 5 ≤ tauNodes i := by
  fin_cases i <;> exact ⟨by norm_num [tauNodes], by simp [tauNodes]⟩

/-- The weights annihilate the powers up to the sixth. -/
theorem tauWeights_moments (k : ℕ) (hk : k ≤ 6) :
    ∑ i, tauWeights i * (tauNodes i : ℤ) ^ k = 0 := by
  interval_cases k <;> simp [Fin.sum_univ_eight, tauWeights, tauNodes]

/-- The weights do not annihilate `τ`. -/
theorem tauWeights_tau : ∑ i, tauWeights i * tauZ (tauNodes i) = 21424435200 := by
  simp [Fin.sum_univ_eight, tauWeights, tauNodes, tauZ_five, tauZ_seven, tauZ_eleven,
    tauZ_thirteen, tauZ_seventeen, tauZ_nineteen, tauZ_twentythree, tauZ_twentynine]

/-- The weights annihilate the values of every real polynomial of degree at most six. -/
theorem tauWeights_annihilate (T : ℝ[X]) (hT : T.natDegree ≤ 6) :
    ∑ i, (tauWeights i : ℝ) * T.eval ((tauNodes i : ℕ) : ℝ) = 0 := by
  have h : ∀ x : ℝ, T.eval x = ∑ k ∈ Finset.range 7, T.coeff k * x ^ k :=
    fun x => Polynomial.eval_eq_sum_range' (by omega) x
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk6 : k ≤ 6 := by
    have := Finset.mem_range.mp hk
    omega
  have hm := tauWeights_moments k hk6
  have hcast : ∑ i, (tauWeights i : ℝ) * (T.coeff k * ((tauNodes i : ℕ) : ℝ) ^ k) =
      T.coeff k * ((∑ i, tauWeights i * (tauNodes i : ℤ) ^ k : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcast, hm, Int.cast_zero, mul_zero]

/-- A real polynomial of nonnegative leading coefficient that is at most `1024 p⁶` at every prime
`p ≥ 5` has degree at most six. -/
theorem natDegree_le_six_of_le (T : ℝ[X]) (hlc : 0 ≤ T.leadingCoeff)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → T.eval (p : ℝ) ≤ 1024 * (p : ℝ) ^ 6) :
    T.natDegree ≤ 6 := by
  by_contra hdeg
  have hdeg' : 6 < T.natDegree := not_le.mp hdeg
  have hQ : (X ^ 6 : ℝ[X]) ≠ 0 := pow_ne_zero 6 Polynomial.X_ne_zero
  have hdegQ : (X ^ 6 : ℝ[X]).degree < T.degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.coe_lt_degree.mpr hdeg'
  have ht := Polynomial.div_tendsto_atTop_of_degree_gt T (X ^ 6) hdegQ hQ (by
    rw [Polynomial.leadingCoeff_X_pow, div_one]
    exact hlc)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht 1025)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max 5 (Nat.ceil B))
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hpB
  have hpB' : B ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil B) (by exact_mod_cast le_trans (le_max_right _ _) hpB)
  have h1 := hB (p : ℝ) hpB'
  have h2 := hb p hp hp5
  rw [Polynomial.eval_pow, Polynomial.eval_X] at h1
  have hp6 : 0 < (p : ℝ) ^ 6 := by positivity
  rw [le_div_iff₀ hp6] at h1
  linarith

/-- A real polynomial bounded by `1024 p⁶` in absolute value at every prime `p ≥ 5` has degree at
most six. -/
theorem natDegree_le_six_of_abs_le (T : ℝ[X])
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → |T.eval (p : ℝ)| ≤ 1024 * (p : ℝ) ^ 6) :
    T.natDegree ≤ 6 := by
  rcases le_total 0 T.leadingCoeff with hlc | hlc
  · exact natDegree_le_six_of_le T hlc fun p hp hp5 => (abs_le.mp (hb p hp hp5)).2
  · have h := natDegree_le_six_of_le (-T) (by rw [Polynomial.leadingCoeff_neg]; linarith)
      fun p hp hp5 => by
        rw [Polynomial.eval_neg]
        linarith [(abs_le.mp (hb p hp hp5)).1]
    rwa [Polynomial.natDegree_neg] at h

/-- **`τ` IS NOT A POLYNOMIAL ON THE PRIMES.** No polynomial with real coefficients, of any
degree, takes the value `τ(p)` at every prime `p ≥ 5`. -/
theorem tauZ_not_polynomial_on_primes :
    ¬ ∃ T : ℝ[X], ∀ p : ℕ, p.Prime → 5 ≤ p → T.eval (p : ℝ) = (tauZ p : ℝ) := by
  rintro ⟨T, hT⟩
  have hdeg : T.natDegree ≤ 6 := natDegree_le_six_of_abs_le T fun p hp hp5 => by
    have : Fact p.Prime := ⟨hp⟩
    rw [hT p hp hp5]
    have h := abs_tauZ_le p hp5
    exact_mod_cast h
  have h0 := tauWeights_annihilate T hdeg
  have h1 : ∑ i, (tauWeights i : ℝ) * T.eval ((tauNodes i : ℕ) : ℝ) =
      ((∑ i, tauWeights i * tauZ (tauNodes i) : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT (tauNodes i) (tauNodes_prime i).1 (tauNodes_prime i).2]
  rw [h1, tauWeights_tau] at h0
  norm_num at h0

/-- **NO POLYNOMIAL IS THE NUMBER OF THE CURVES OF GENUS ONE WITH ELEVEN MARKED POINTS.** No
polynomial with real coefficients, of any degree, takes the value of the count at every prime
`p ≥ 5`: at ten marked points and fewer the count is a polynomial in `p`
(`genus1Count_polynomial_le_ten`), and at eleven it is not. -/
theorem genus1Eleven_not_polynomial :
    ¬ ∃ R : ℝ[X], ∀ p : ℕ, p.Prime → 5 ≤ p → R.eval (p : ℝ) = (genus1Eleven (p : ℤ) : ℝ) := by
  rintro ⟨R, hR⟩
  apply tauZ_not_polynomial_on_primes
  refine ⟨genus1ElevenPoly.map (Int.castRingHom ℝ) - R, fun p hp hp5 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.eval_sub, hR p hp hp5, genus1Eleven_of_prime p hp5,
    Polynomial.eval_natCast_map, eq_intCast]
  push_cast
  ring

/-- The same with rational coefficients. -/
theorem genus1Eleven_not_polynomial_rat :
    ¬ ∃ R : ℚ[X], ∀ p : ℕ, p.Prime → 5 ≤ p → R.eval (p : ℚ) = (genus1Eleven (p : ℤ) : ℚ) := by
  rintro ⟨R, hR⟩
  apply genus1Eleven_not_polynomial
  refine ⟨R.map (algebraMap ℚ ℝ), fun p hp hp5 => ?_⟩
  rw [Polynomial.eval_natCast_map, hR p hp hp5]
  simp

end GenusOneEveryPrime

/-! ## Section 8. The Sums over the Stable Trees in Every Commutative Ring, and Theorem S at Five,
Six and Seven Legs

A stratum of the space of `n` points is a set of channels that are compatible two by two, and its
term is the product of the weights of its channels and of the numbers `N_k(q) = (q - 2) ⋯
(q - k + 2)` of its vertices. The sums below take the weights as free elements of a commutative
ring. At a finite place the weight of a channel is `(q - 1) / (q ^ X - 1)`, at the place one it is
`1 / X` and `q = 1`; in both the weight of a sum of two exponents obeys
`t(x + y) * (q - 1 + t(x) + t(y)) = t(x) * t(y)`, and that law is all the splits use. -/

section TreeSums

variable {K : Type*} [CommRing K]

/-- The sum over the four strata of four legs at the channel weights `a`, `b`, `c`. -/
def tree4 (q a b c : K) : K := (q - 2) + a + b + c

/-- The sum over the 26 strata of five legs at the channel weights `T`. -/
def tree5 (q : K) (T : Chan5 → K) : K :=
  (q - 2) * (q - 3) + (q - 2) * (allChan5.map T).sum + (trees5.map fun p ↦ T p.1 * T p.2).sum

/-- The indices of the fifteen pairs among the 25 channels of six legs. -/
def pairs6 : List ℕ := List.range 15

/-- The indices of the ten triples among the 25 channels of six legs. -/
def triples6 : List ℕ := List.range' 15 10

/-- The sum over the 236 strata of six legs at the channel weights `t`. -/
def tree6 (q : K) (t : ℕ → K) : K :=
  (q - 2) * (q - 3) * (q - 4) + (q - 2) * (q - 3) * (pairs6.map t).sum +
    (q - 2) ^ 2 * (triples6.map t).sum +
    (q - 2) * (strata6_2.map fun p ↦ t p.1 * t p.2).sum +
    (strata6_3.map fun p ↦ t p.1 * t p.2.1 * t p.2.2).sum

/-- The 56 channels of seven legs as masks in `0..127` (bit `i` is leg `i + 1`): the 21 pairs,
    then the 35 triples. -/
def chan7List : List ℕ :=
  [ 3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96, 7, 11, 19,
    35, 67, 13, 21, 37, 69, 25, 41, 73, 49, 81, 97, 14, 22, 38, 70, 26, 42, 74, 50, 82, 98,
    28, 44, 76, 52, 84, 100, 56, 88, 104, 112 ]

/-- Indexed mask lookup on `0..55`. -/
def chan7Mask (i : ℕ) : ℕ := chan7List.getD i 0

/-- Two channels of seven legs are compatible when one side of the one holds a side of the
    other. -/
def compat7 (a b : ℕ) : Bool :=
  a ≠ b &&
    (((a &&& b) == a) || ((a &&& b) == b) || ((a &&& b) == 0) || ((a ||| b) == 127))

/-- The indices of the 21 pairs among the 56 channels of seven legs. -/
def pairs7 : List ℕ := List.range 21

/-- The indices of the 35 triples among the 56 channels of seven legs. -/
def triples7 : List ℕ := List.range' 21 35

/-- The 490 strata of codimension two of the space of seven points. -/
def strata7_2 : List (ℕ × ℕ) :=
  (List.range 56).flatMap fun i ↦
    ((List.range 56).filter fun j ↦ i < j && compat7 (chan7Mask i) (chan7Mask j)).map
      fun j ↦ (i, j)

/-- Two pairs, or a pair inside a triple: the vertices have valences `3, 3, 5`. -/
def strata7_2a : List (ℕ × ℕ) :=
  strata7_2.filter fun p ↦
    p.2 < 21 || (p.1 < 21 && (chan7Mask p.1 &&& chan7Mask p.2) == chan7Mask p.1)

/-- A pair and a triple apart, or two triples: the vertices have valences `3, 4, 4`. -/
def strata7_2b : List (ℕ × ℕ) :=
  strata7_2.filter fun p ↦
    !(p.2 < 21 || (p.1 < 21 && (chan7Mask p.1 &&& chan7Mask p.2) == chan7Mask p.1))

/-- The 1260 strata of codimension three of the space of seven points. -/
def strata7_3 : List (ℕ × ℕ × ℕ) :=
  strata7_2.flatMap fun ⟨i, j⟩ ↦
    ((List.range 56).filter fun k ↦
      j < k && compat7 (chan7Mask i) (chan7Mask k) && compat7 (chan7Mask j) (chan7Mask k)).map
      fun k ↦ (i, j, k)

/-- The 945 trivalent trees of seven legs. -/
def strata7_4 : List (ℕ × ℕ × ℕ × ℕ) :=
  strata7_3.flatMap fun ⟨i, j, k⟩ ↦
    ((List.range 56).filter fun l ↦
      k < l && compat7 (chan7Mask i) (chan7Mask l) && compat7 (chan7Mask j) (chan7Mask l) &&
        compat7 (chan7Mask k) (chan7Mask l)).map fun l ↦ (i, j, k, l)

/-- The sum over the `1 + 56 + 490 + 1260 + 945 = 2752` strata of seven legs at the channel
    weights `t`. -/
def tree7 (q : K) (t : ℕ → K) : K :=
  (q - 2) * (q - 3) * (q - 4) * (q - 5) + (q - 2) * (q - 3) * (q - 4) * (pairs7.map t).sum +
    (q - 2) ^ 2 * (q - 3) * (triples7.map t).sum +
    (q - 2) * (q - 3) * (strata7_2a.map fun p ↦ t p.1 * t p.2).sum +
    (q - 2) ^ 2 * (strata7_2b.map fun p ↦ t p.1 * t p.2).sum +
    (q - 2) * (strata7_3.map fun p ↦ t p.1 * t p.2.1 * t p.2.2).sum +
    (strata7_4.map fun p ↦ t p.1 * t p.2.1 * t p.2.2.1 * t p.2.2.2).sum

theorem pairs6_eq : pairs6 = eval% pairs6 := by decide +kernel
theorem triples6_eq : triples6 = eval% triples6 := by decide +kernel
theorem strata6_2_eq : strata6_2 = eval% strata6_2 := by decide +kernel
theorem strata6_3_eq : strata6_3 = eval% strata6_3 := by decide +kernel
theorem pairs7_eq : pairs7 = eval% pairs7 := by decide +kernel
theorem triples7_eq : triples7 = eval% triples7 := by decide +kernel
theorem strata7_2a_eq : strata7_2a = eval% strata7_2a := by decide +kernel
theorem strata7_2b_eq : strata7_2b = eval% strata7_2b := by decide +kernel
theorem strata7_3_eq : strata7_3 = eval% strata7_3 := by decide +kernel
theorem strata7_4_eq : strata7_4 = eval% strata7_4 := by decide +kernel

/-- The space of seven points has `1 + 56 + 490 + 1260 + 945 = 2752` strata. -/
theorem card_strata7 : chan7List.length = 56 ∧ strata7_2a.length = 210 ∧
    strata7_2b.length = 280 ∧ strata7_3.length = 1260 ∧ strata7_4.length = 945 := by
  decide +kernel


/-- **Theorem S at five legs in every commutative ring.** Leg `5` has exponent zero to leg `1`
    (`T c15 = 1`); each channel of the four legs `1, 2, 3, 4` has its composite, with the law of the
    sum of two exponents. The sum over the 26 strata is the product of two sums over four. -/
theorem tree5_split (q : K) (T : Chan5 → K) (hu : T .c15 = 1)
    (h1 : T .c34 * (q - 1 + T .c12 + T .c25) = T .c12 * T .c25)
    (h2 : T .c24 * (q - 1 + T .c13 + T .c35) = T .c13 * T .c35)
    (h3 : T .c23 * (q - 1 + T .c14 + T .c45) = T .c14 * T .c45) :
    tree5 q T = tree4 q (T .c25) (T .c35) (T .c45) * tree4 q (T .c12) (T .c13) (T .c14) := by
  simp only [tree5, tree4, allChan5, trees5, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hu]
  linear_combination h1 + h2 + h3


/-- The six-leg channel that carries the weight of a channel of the five legs `2, 3, 4, 5, 6`
    when leg `1` has exponent zero to the legs `2` and `3`. -/
def five6 : Chan5 → ℕ
  | .c12 => 5 | .c13 => 6 | .c14 => 7 | .c15 => 8 | .c23 => 9 | .c24 => 10 | .c25 => 11
  | .c34 => 22 | .c35 => 23 | .c45 => 24

/-- The relations of the split at six legs, as triples (composite, channel, shift) of indices. -/
def relS6 : List (ℕ × ℕ × ℕ) :=
  [ (15, 5, 0), (16, 6, 2), (17, 7, 3), (18, 8, 4), (19, 9, 2), (20, 10, 3), (21, 11, 4),
    (12, 22, 4), (13, 23, 3), (14, 24, 2) ]

/-- **Theorem S at six legs in every commutative ring.** Leg `1` has exponent zero to the legs
    `2` and `3` (the weights `0` and `1` are one); each of the ten channels of the five other legs
    has its composite. The sum over the 236 strata is the sum over the four strata of
    `(1; 4, 5, 6)` times the sum over the 26 strata of the five other legs. -/
theorem tree6_split (q : K) (U : ℕ → K) (hu0 : U 0 = 1) (hu1 : U 1 = 1)
    (hr : ∀ r ∈ relS6, U r.1 * (q - 1 + U r.2.1 + U r.2.2) = U r.2.1 * U r.2.2) :
    tree6 q U = tree4 q (U 2) (U 3) (U 4) * tree5 q (fun c ↦ U (five6 c)) := by
  have r0 : U 15 * (q - 1 + U 5 + U 0) = U 5 * U 0 :=
    hr (15, 5, 0) (by decide)
  rw [hu0] at r0
  have r1 : U 16 * (q - 1 + U 6 + U 2) = U 6 * U 2 :=
    hr (16, 6, 2) (by decide)
  have r2 : U 17 * (q - 1 + U 7 + U 3) = U 7 * U 3 :=
    hr (17, 7, 3) (by decide)
  have r3 : U 18 * (q - 1 + U 8 + U 4) = U 8 * U 4 :=
    hr (18, 8, 4) (by decide)
  have r4 : U 19 * (q - 1 + U 9 + U 2) = U 9 * U 2 :=
    hr (19, 9, 2) (by decide)
  have r5 : U 20 * (q - 1 + U 10 + U 3) = U 10 * U 3 :=
    hr (20, 10, 3) (by decide)
  have r6 : U 21 * (q - 1 + U 11 + U 4) = U 11 * U 4 :=
    hr (21, 11, 4) (by decide)
  have r7 : U 12 * (q - 1 + U 22 + U 4) = U 22 * U 4 :=
    hr (12, 22, 4) (by decide)
  have r8 : U 13 * (q - 1 + U 23 + U 3) = U 23 * U 3 :=
    hr (13, 23, 3) (by decide)
  have r9 : U 14 * (q - 1 + U 24 + U 2) = U 24 * U 2 :=
    hr (14, 24, 2) (by decide)
  simp only [tree6, tree5, tree4, pairs6_eq, triples6_eq, strata6_2_eq, strata6_3_eq, allChan5,
    trees5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, five6, hu0, hu1]
  linear_combination
    ((q - 2) + U 12 + U 13 + U 14) * r0 + ((q - 2) + U 10 + U 11 + U 14) * r1 + ((q - 2) + U 9 +
    U 11 + U 13) * r2 + ((q - 2) + U 9 + U 10 + U 12) * r3 + ((q - 2) + U 7 + U 8 + U 14) * r4 +
    ((q - 2) + U 6 + U 8 + U 13) * r5 + ((q - 2) + U 6 + U 7 + U 12) * r6 + ((q - 2) + U 5 +
    U 8 + U 11) * r7 + ((q - 2) + U 5 + U 7 + U 10) * r8 + ((q - 2) + U 5 + U 6 + U 9) * r9


/-- The seven-leg channel that carries the weight of each channel of the six-leg factor of the
    split `A`. -/
def gA : ℕ → ℕ
  | 0 => 25 | 1 => 1 | 2 => 32 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 42 | 7 => 8 | 8 => 9 | 9 => 11
  | 10 => 12 | 11 => 13 | 12 => 15 | 13 => 16 | 14 => 18 | 15 => 52 | 16 => 49 | 17 => 47
  | 18 => 46 | 19 => 43 | 20 => 27 | 21 => 28 | 22 => 38 | 23 => 37 | 24 => 33 | _ => 0

/-- The relations of the split `A` at seven legs, as triples (composite, channel, shift). -/
def relA : List (ℕ × ℕ × ℕ) :=
  [ (0, 25, 17), (29, 1, 5), (2, 32, 10), (34, 3, 5), (35, 4, 5), (39, 6, 10), (7, 42, 5),
    (44, 8, 10), (45, 9, 10), (48, 11, 17), (50, 12, 14), (51, 13, 14), (53, 15, 17),
    (54, 16, 17), (55, 18, 14), (21, 52, 17), (22, 49, 14), (23, 47, 17), (24, 46, 17),
    (26, 43, 10), (41, 27, 5), (40, 28, 5), (30, 38, 10), (31, 37, 10), (36, 33, 5) ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
-- the certificate runs over the 2752 strata of seven legs
/-- **Theorem S at seven legs in every commutative ring, split `A`.**
    Leg `7` has exponent zero to the legs `3`, `5`, `6`; its partners are
    `1`, `2`, `4`.
    Each of the 25 channels of the six other legs has its composite. The sum over the 2752
    strata is the sum over four strata times the sum over the 236 strata of the six other
    legs. -/
theorem tree7_splitA (q : K) (W : ℕ → K) (hu0 : W 14 = 1) (hu1 : W 19 = 1) (hu2 : W 20 = 1)
    (hr : ∀ r ∈ relA, W r.1 * (q - 1 + W r.2.1 + W r.2.2) = W r.2.1 * W r.2.2) :
    tree7 q W = tree4 q (W 5) (W 10) (W 17) *
      tree6 q (fun k ↦ W (gA k)) := by
  have r0 : W 0 * (q - 1 + W 25 + W 17) = W 25 * W 17 :=
    hr (0, 25, 17) (by decide)
  have r1 : W 29 * (q - 1 + W 1 + W 5) = W 1 * W 5 :=
    hr (29, 1, 5) (by decide)
  have r2 : W 2 * (q - 1 + W 32 + W 10) = W 32 * W 10 :=
    hr (2, 32, 10) (by decide)
  have r3 : W 34 * (q - 1 + W 3 + W 5) = W 3 * W 5 :=
    hr (34, 3, 5) (by decide)
  have r4 : W 35 * (q - 1 + W 4 + W 5) = W 4 * W 5 :=
    hr (35, 4, 5) (by decide)
  have r5 : W 39 * (q - 1 + W 6 + W 10) = W 6 * W 10 :=
    hr (39, 6, 10) (by decide)
  have r6 : W 7 * (q - 1 + W 42 + W 5) = W 42 * W 5 :=
    hr (7, 42, 5) (by decide)
  have r7 : W 44 * (q - 1 + W 8 + W 10) = W 8 * W 10 :=
    hr (44, 8, 10) (by decide)
  have r8 : W 45 * (q - 1 + W 9 + W 10) = W 9 * W 10 :=
    hr (45, 9, 10) (by decide)
  have r9 : W 48 * (q - 1 + W 11 + W 17) = W 11 * W 17 :=
    hr (48, 11, 17) (by decide)
  have r10 : W 50 * (q - 1 + W 12 + W 14) = W 12 * W 14 :=
    hr (50, 12, 14) (by decide)
  rw [hu0] at r10
  have r11 : W 51 * (q - 1 + W 13 + W 14) = W 13 * W 14 :=
    hr (51, 13, 14) (by decide)
  rw [hu0] at r11
  have r12 : W 53 * (q - 1 + W 15 + W 17) = W 15 * W 17 :=
    hr (53, 15, 17) (by decide)
  have r13 : W 54 * (q - 1 + W 16 + W 17) = W 16 * W 17 :=
    hr (54, 16, 17) (by decide)
  have r14 : W 55 * (q - 1 + W 18 + W 14) = W 18 * W 14 :=
    hr (55, 18, 14) (by decide)
  rw [hu0] at r14
  have r15 : W 21 * (q - 1 + W 52 + W 17) = W 52 * W 17 :=
    hr (21, 52, 17) (by decide)
  have r16 : W 22 * (q - 1 + W 49 + W 14) = W 49 * W 14 :=
    hr (22, 49, 14) (by decide)
  rw [hu0] at r16
  have r17 : W 23 * (q - 1 + W 47 + W 17) = W 47 * W 17 :=
    hr (23, 47, 17) (by decide)
  have r18 : W 24 * (q - 1 + W 46 + W 17) = W 46 * W 17 :=
    hr (24, 46, 17) (by decide)
  have r19 : W 26 * (q - 1 + W 43 + W 10) = W 43 * W 10 :=
    hr (26, 43, 10) (by decide)
  have r20 : W 41 * (q - 1 + W 27 + W 5) = W 27 * W 5 :=
    hr (41, 27, 5) (by decide)
  have r21 : W 40 * (q - 1 + W 28 + W 5) = W 28 * W 5 :=
    hr (40, 28, 5) (by decide)
  have r22 : W 30 * (q - 1 + W 38 + W 10) = W 38 * W 10 :=
    hr (30, 38, 10) (by decide)
  have r23 : W 31 * (q - 1 + W 37 + W 10) = W 37 * W 10 :=
    hr (31, 37, 10) (by decide)
  have r24 : W 36 * (q - 1 + W 33 + W 5) = W 33 * W 5 :=
    hr (36, 33, 5) (by decide)
  simp only [tree7, tree6, tree4, pairs7_eq, triples7_eq, strata7_2a_eq, strata7_2b_eq,
    strata7_3_eq, strata7_4_eq, pairs6_eq, triples6_eq, strata6_2_eq, strata6_3_eq,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gA, hu0, hu1, hu2]
  linear_combination
    ((q - 2) * (q - 3) + (q - 2) * W 11 + (q - 2) * W 12 + (q - 2) * W 13 + (q - 2) * W 15 +
    (q - 2) * W 16 + (q - 2) * W 18 + (q - 2) * W 52 + (q - 2) * W 49 + (q - 2) * W 47 +
    (q - 2) * W 46 + W 11 * W 18 + W 11 * W 47 + W 11 * W 46 + W 12 * W 16 + W 12 * W 49 +
    W 12 * W 46 + W 13 * W 15 + W 13 * W 49 + W 13 * W 47 + W 15 * W 52 + W 15 * W 46 +
    W 16 * W 52 + W 16 * W 47 + W 18 * W 52 + W 18 * W 49) * r0 + ((q - 2) * (q - 3) +
    (q - 2) * W 7 + (q - 2) * W 8 + (q - 2) * W 9 + (q - 2) * W 15 + (q - 2) * W 16 +
    (q - 2) * W 18 + (q - 2) * W 52 + (q - 2) * W 43 + (q - 2) * W 41 + (q - 2) * W 40 +
    W 7 * W 18 + W 7 * W 41 + W 7 * W 40 + W 8 * W 16 + W 8 * W 43 + W 8 * W 40 + W 9 * W 15 +
    W 9 * W 43 + W 9 * W 41 + W 15 * W 52 + W 15 * W 40 + W 16 * W 52 + W 16 * W 41 +
    W 18 * W 52 + W 18 * W 43) * r1 + ((q - 2) * (q - 3) + (q - 2) * W 6 + (q - 2) * W 8 +
    (q - 2) * W 9 + (q - 2) * W 12 + (q - 2) * W 13 + (q - 2) * W 18 + (q - 2) * W 49 +
    (q - 2) * W 43 + (q - 2) * W 38 + (q - 2) * W 37 + W 6 * W 18 + W 6 * W 38 + W 6 * W 37 +
    W 8 * W 13 + W 8 * W 43 + W 8 * W 37 + W 9 * W 12 + W 9 * W 43 + W 9 * W 38 + W 12 * W 49 +
    W 12 * W 37 + W 13 * W 49 + W 13 * W 38 + W 18 * W 49 + W 18 * W 43) * r2 +
    ((q - 2) * (q - 3) + (q - 2) * W 6 + (q - 2) * W 7 + (q - 2) * W 9 + (q - 2) * W 11 +
    (q - 2) * W 13 + (q - 2) * W 16 + (q - 2) * W 47 + (q - 2) * W 41 + (q - 2) * W 38 +
    (q - 2) * W 36 + W 6 * W 16 + W 6 * W 38 + W 6 * W 36 + W 7 * W 13 + W 7 * W 41 +
    W 7 * W 36 + W 9 * W 11 + W 9 * W 41 + W 9 * W 38 + W 11 * W 47 + W 11 * W 36 + W 13 * W 47 +
    W 13 * W 38 + W 16 * W 47 + W 16 * W 41) * r3 + ((q - 2) * (q - 3) + (q - 2) * W 6 +
    (q - 2) * W 7 + (q - 2) * W 8 + (q - 2) * W 11 + (q - 2) * W 12 + (q - 2) * W 15 +
    (q - 2) * W 46 + (q - 2) * W 40 + (q - 2) * W 37 + (q - 2) * W 36 + W 6 * W 15 + W 6 * W 37 +
    W 6 * W 36 + W 7 * W 12 + W 7 * W 40 + W 7 * W 36 + W 8 * W 11 + W 8 * W 40 + W 8 * W 37 +
    W 11 * W 46 + W 11 * W 36 + W 12 * W 46 + W 12 * W 37 + W 15 * W 46 + W 15 * W 40) * r4 +
    ((q - 2) * (q - 3) + (q - 2) * W 2 + (q - 2) * W 3 + (q - 2) * W 4 + (q - 2) * W 15 +
    (q - 2) * W 16 + (q - 2) * W 18 + (q - 2) * W 52 + (q - 2) * W 30 + (q - 2) * W 31 +
    (q - 2) * W 33 + W 2 * W 18 + W 2 * W 30 + W 2 * W 31 + W 3 * W 16 + W 3 * W 30 +
    W 3 * W 33 + W 4 * W 15 + W 4 * W 31 + W 4 * W 33 + W 15 * W 52 + W 15 * W 30 + W 16 * W 52 +
    W 16 * W 31 + W 18 * W 52 + W 18 * W 33) * r5 + ((q - 2) * (q - 3) + (q - 2) * W 1 +
    (q - 2) * W 3 + (q - 2) * W 4 + (q - 2) * W 12 + (q - 2) * W 13 + (q - 2) * W 18 +
    (q - 2) * W 49 + (q - 2) * W 27 + (q - 2) * W 28 + (q - 2) * W 33 + W 1 * W 18 + W 1 * W 27 +
    W 1 * W 28 + W 3 * W 13 + W 3 * W 27 + W 3 * W 33 + W 4 * W 12 + W 4 * W 28 + W 4 * W 33 +
    W 12 * W 49 + W 12 * W 27 + W 13 * W 49 + W 13 * W 28 + W 18 * W 49 + W 18 * W 33) * r6 +
    ((q - 2) * (q - 3) + (q - 2) * W 1 + (q - 2) * W 2 + (q - 2) * W 4 + (q - 2) * W 11 +
    (q - 2) * W 13 + (q - 2) * W 16 + (q - 2) * W 47 + (q - 2) * W 26 + (q - 2) * W 28 +
    (q - 2) * W 31 + W 1 * W 16 + W 1 * W 26 + W 1 * W 28 + W 2 * W 13 + W 2 * W 26 +
    W 2 * W 31 + W 4 * W 11 + W 4 * W 28 + W 4 * W 31 + W 11 * W 47 + W 11 * W 26 + W 13 * W 47 +
    W 13 * W 28 + W 16 * W 47 + W 16 * W 31) * r7 + ((q - 2) * (q - 3) + (q - 2) * W 1 +
    (q - 2) * W 2 + (q - 2) * W 3 + (q - 2) * W 11 + (q - 2) * W 12 + (q - 2) * W 15 +
    (q - 2) * W 46 + (q - 2) * W 26 + (q - 2) * W 27 + (q - 2) * W 30 + W 1 * W 15 + W 1 * W 26 +
    W 1 * W 27 + W 2 * W 12 + W 2 * W 26 + W 2 * W 30 + W 3 * W 11 + W 3 * W 27 + W 3 * W 30 +
    W 11 * W 46 + W 11 * W 26 + W 12 * W 46 + W 12 * W 27 + W 15 * W 46 + W 15 * W 30) * r8 +
    ((q - 2) * (q - 3) + (q - 2) * W 0 + (q - 2) * W 3 + (q - 2) * W 4 + (q - 2) * W 8 +
    (q - 2) * W 9 + (q - 2) * W 18 + (q - 2) * W 23 + (q - 2) * W 24 + (q - 2) * W 43 +
    (q - 2) * W 33 + W 0 * W 18 + W 0 * W 23 + W 0 * W 24 + W 3 * W 9 + W 3 * W 23 + W 3 * W 33 +
    W 4 * W 8 + W 4 * W 24 + W 4 * W 33 + W 8 * W 23 + W 8 * W 43 + W 9 * W 24 + W 9 * W 43 +
    W 18 * W 43 + W 18 * W 33) * r9 + ((q - 2) * (q - 3) + (q - 2) * W 0 + (q - 2) * W 2 +
    (q - 2) * W 4 + (q - 2) * W 7 + (q - 2) * W 9 + (q - 2) * W 16 + (q - 2) * W 22 +
    (q - 2) * W 24 + (q - 2) * W 41 + (q - 2) * W 31 + W 0 * W 16 + W 0 * W 22 + W 0 * W 24 +
    W 2 * W 9 + W 2 * W 22 + W 2 * W 31 + W 4 * W 7 + W 4 * W 24 + W 4 * W 31 + W 7 * W 22 +
    W 7 * W 41 + W 9 * W 24 + W 9 * W 41 + W 16 * W 41 + W 16 * W 31) * r10 +
    ((q - 2) * (q - 3) + (q - 2) * W 0 + (q - 2) * W 2 + (q - 2) * W 3 + (q - 2) * W 7 +
    (q - 2) * W 8 + (q - 2) * W 15 + (q - 2) * W 22 + (q - 2) * W 23 + (q - 2) * W 40 +
    (q - 2) * W 30 + W 0 * W 15 + W 0 * W 22 + W 0 * W 23 + W 2 * W 8 + W 2 * W 22 + W 2 * W 30 +
    W 3 * W 7 + W 3 * W 23 + W 3 * W 30 + W 7 * W 22 + W 7 * W 40 + W 8 * W 23 + W 8 * W 40 +
    W 15 * W 40 + W 15 * W 30) * r11 + ((q - 2) * (q - 3) + (q - 2) * W 0 + (q - 2) * W 1 +
    (q - 2) * W 4 + (q - 2) * W 6 + (q - 2) * W 9 + (q - 2) * W 13 + (q - 2) * W 21 +
    (q - 2) * W 24 + (q - 2) * W 28 + (q - 2) * W 38 + W 0 * W 13 + W 0 * W 21 + W 0 * W 24 +
    W 1 * W 9 + W 1 * W 21 + W 1 * W 28 + W 4 * W 6 + W 4 * W 24 + W 4 * W 28 + W 6 * W 21 +
    W 6 * W 38 + W 9 * W 24 + W 9 * W 38 + W 13 * W 28 + W 13 * W 38) * r12 +
    ((q - 2) * (q - 3) + (q - 2) * W 0 + (q - 2) * W 1 + (q - 2) * W 3 + (q - 2) * W 6 +
    (q - 2) * W 8 + (q - 2) * W 12 + (q - 2) * W 21 + (q - 2) * W 23 + (q - 2) * W 27 +
    (q - 2) * W 37 + W 0 * W 12 + W 0 * W 21 + W 0 * W 23 + W 1 * W 8 + W 1 * W 21 + W 1 * W 27 +
    W 3 * W 6 + W 3 * W 23 + W 3 * W 27 + W 6 * W 21 + W 6 * W 37 + W 8 * W 23 + W 8 * W 37 +
    W 12 * W 27 + W 12 * W 37) * r13 + ((q - 2) * (q - 3) + (q - 2) * W 0 + (q - 2) * W 1 +
    (q - 2) * W 2 + (q - 2) * W 6 + (q - 2) * W 7 + (q - 2) * W 11 + (q - 2) * W 21 +
    (q - 2) * W 22 + (q - 2) * W 26 + (q - 2) * W 36 + W 0 * W 11 + W 0 * W 21 + W 0 * W 22 +
    W 1 * W 7 + W 1 * W 21 + W 1 * W 26 + W 2 * W 6 + W 2 * W 22 + W 2 * W 26 + W 6 * W 21 +
    W 6 * W 36 + W 7 * W 22 + W 7 * W 36 + W 11 * W 26 + W 11 * W 36) * r14 + ((q - 2) ^ 2 +
    (q - 2) * W 0 + (q - 2) * W 1 + (q - 2) * W 6 + (q - 2) * W 15 + (q - 2) * W 16 +
    (q - 2) * W 18 + W 0 * W 15 + W 0 * W 16 + W 0 * W 18 + W 1 * W 15 + W 1 * W 16 +
    W 1 * W 18 + W 6 * W 15 + W 6 * W 16 + W 6 * W 18) * r15 + ((q - 2) ^ 2 + (q - 2) * W 0 +
    (q - 2) * W 2 + (q - 2) * W 7 + (q - 2) * W 12 + (q - 2) * W 13 + (q - 2) * W 18 +
    W 0 * W 12 + W 0 * W 13 + W 0 * W 18 + W 2 * W 12 + W 2 * W 13 + W 2 * W 18 + W 7 * W 12 +
    W 7 * W 13 + W 7 * W 18) * r16 + ((q - 2) ^ 2 + (q - 2) * W 0 + (q - 2) * W 3 +
    (q - 2) * W 8 + (q - 2) * W 11 + (q - 2) * W 13 + (q - 2) * W 16 + W 0 * W 11 + W 0 * W 13 +
    W 0 * W 16 + W 3 * W 11 + W 3 * W 13 + W 3 * W 16 + W 8 * W 11 + W 8 * W 13 +
    W 8 * W 16) * r17 + ((q - 2) ^ 2 + (q - 2) * W 0 + (q - 2) * W 4 + (q - 2) * W 9 +
    (q - 2) * W 11 + (q - 2) * W 12 + (q - 2) * W 15 + W 0 * W 11 + W 0 * W 12 + W 0 * W 15 +
    W 4 * W 11 + W 4 * W 12 + W 4 * W 15 + W 9 * W 11 + W 9 * W 12 + W 9 * W 15) * r18 +
    ((q - 2) ^ 2 + (q - 2) * W 1 + (q - 2) * W 2 + (q - 2) * W 8 + (q - 2) * W 9 +
    (q - 2) * W 11 + (q - 2) * W 18 + W 1 * W 8 + W 1 * W 9 + W 1 * W 18 + W 2 * W 8 +
    W 2 * W 9 + W 2 * W 18 + W 8 * W 11 + W 9 * W 11 + W 11 * W 18) * r19 + ((q - 2) ^ 2 +
    (q - 2) * W 1 + (q - 2) * W 3 + (q - 2) * W 7 + (q - 2) * W 9 + (q - 2) * W 12 +
    (q - 2) * W 16 + W 1 * W 7 + W 1 * W 9 + W 1 * W 16 + W 3 * W 7 + W 3 * W 9 + W 3 * W 16 +
    W 7 * W 12 + W 9 * W 12 + W 12 * W 16) * r20 + ((q - 2) ^ 2 + (q - 2) * W 1 + (q - 2) * W 4 +
    (q - 2) * W 7 + (q - 2) * W 8 + (q - 2) * W 13 + (q - 2) * W 15 + W 1 * W 7 + W 1 * W 8 +
    W 1 * W 15 + W 4 * W 7 + W 4 * W 8 + W 4 * W 15 + W 7 * W 13 + W 8 * W 13 +
    W 13 * W 15) * r21 + ((q - 2) ^ 2 + (q - 2) * W 2 + (q - 2) * W 3 + (q - 2) * W 6 +
    (q - 2) * W 9 + (q - 2) * W 13 + (q - 2) * W 15 + W 2 * W 6 + W 2 * W 9 + W 2 * W 13 +
    W 3 * W 6 + W 3 * W 9 + W 3 * W 13 + W 6 * W 15 + W 9 * W 15 + W 13 * W 15) * r22 +
    ((q - 2) ^ 2 + (q - 2) * W 2 + (q - 2) * W 4 + (q - 2) * W 6 + (q - 2) * W 8 +
    (q - 2) * W 12 + (q - 2) * W 16 + W 2 * W 6 + W 2 * W 8 + W 2 * W 12 + W 4 * W 6 +
    W 4 * W 8 + W 4 * W 12 + W 6 * W 16 + W 8 * W 16 + W 12 * W 16) * r23 + ((q - 2) ^ 2 +
    (q - 2) * W 3 + (q - 2) * W 4 + (q - 2) * W 6 + (q - 2) * W 7 + (q - 2) * W 11 +
    (q - 2) * W 18 + W 3 * W 6 + W 3 * W 7 + W 3 * W 11 + W 4 * W 6 + W 4 * W 7 + W 4 * W 11 +
    W 6 * W 18 + W 7 * W 18 + W 11 * W 18) * r24


/-- The seven-leg channel that carries the weight of each channel of the six-leg factor of the
    split `B`. -/
def gB : ℕ → ℕ
  | 0 => 7 | 1 => 9 | 2 => 10 | 3 => 6 | 4 => 8 | 5 => 16 | 6 => 17 | 7 => 11 | 8 => 15 | 9 => 35
  | 10 => 13 | 11 => 33 | 12 => 14 | 13 => 34 | 14 => 12 | 15 => 41 | 16 => 42 | 17 => 36
  | 18 => 40 | 19 => 46 | 20 => 38 | 21 => 48 | 22 => 39 | 23 => 47 | 24 => 37 | _ => 0

/-- The relations of the split `B` at seven legs, as triples (composite, channel, shift). -/
def relB : List (ℕ × ℕ × ℕ) :=
  [ (22, 7, 0), (24, 9, 4), (25, 10, 5), (21, 6, 0), (23, 8, 3), (31, 16, 4), (32, 17, 5),
    (26, 11, 0), (30, 15, 3), (20, 35, 3), (28, 13, 4), (18, 33, 5), (29, 14, 5), (19, 34, 4),
    (27, 12, 3), (50, 41, 4), (49, 42, 5), (55, 36, 0), (51, 40, 3), (45, 46, 3), (53, 38, 4),
    (43, 48, 5), (52, 39, 5), (44, 47, 4), (54, 37, 3) ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
-- the certificate runs over the 2752 strata of seven legs
/-- **Theorem S at seven legs in every commutative ring, split `B`.**
    Leg `1` has exponent zero to the legs `2`, `3`, `4`; its partners are
    `7`, `5`, `6`, and the six other legs are taken in the order `2, 4, 6, 7, 3, 5`.
    Each of the 25 channels of the six other legs has its composite. The sum over the 2752
    strata is the sum over four strata times the sum over the 236 strata of the six other
    legs. -/
theorem tree7_splitB (q : K) (W : ℕ → K) (hu0 : W 0 = 1) (hu1 : W 2 = 1) (hu2 : W 1 = 1)
    (hr : ∀ r ∈ relB, W r.1 * (q - 1 + W r.2.1 + W r.2.2) = W r.2.1 * W r.2.2) :
    tree7 q W = tree4 q (W 5) (W 3) (W 4) *
      tree6 q (fun k ↦ W (gB k)) := by
  have r0 : W 22 * (q - 1 + W 7 + W 0) = W 7 * W 0 :=
    hr (22, 7, 0) (by decide)
  rw [hu0] at r0
  have r1 : W 24 * (q - 1 + W 9 + W 4) = W 9 * W 4 :=
    hr (24, 9, 4) (by decide)
  have r2 : W 25 * (q - 1 + W 10 + W 5) = W 10 * W 5 :=
    hr (25, 10, 5) (by decide)
  have r3 : W 21 * (q - 1 + W 6 + W 0) = W 6 * W 0 :=
    hr (21, 6, 0) (by decide)
  rw [hu0] at r3
  have r4 : W 23 * (q - 1 + W 8 + W 3) = W 8 * W 3 :=
    hr (23, 8, 3) (by decide)
  have r5 : W 31 * (q - 1 + W 16 + W 4) = W 16 * W 4 :=
    hr (31, 16, 4) (by decide)
  have r6 : W 32 * (q - 1 + W 17 + W 5) = W 17 * W 5 :=
    hr (32, 17, 5) (by decide)
  have r7 : W 26 * (q - 1 + W 11 + W 0) = W 11 * W 0 :=
    hr (26, 11, 0) (by decide)
  rw [hu0] at r7
  have r8 : W 30 * (q - 1 + W 15 + W 3) = W 15 * W 3 :=
    hr (30, 15, 3) (by decide)
  have r9 : W 20 * (q - 1 + W 35 + W 3) = W 35 * W 3 :=
    hr (20, 35, 3) (by decide)
  have r10 : W 28 * (q - 1 + W 13 + W 4) = W 13 * W 4 :=
    hr (28, 13, 4) (by decide)
  have r11 : W 18 * (q - 1 + W 33 + W 5) = W 33 * W 5 :=
    hr (18, 33, 5) (by decide)
  have r12 : W 29 * (q - 1 + W 14 + W 5) = W 14 * W 5 :=
    hr (29, 14, 5) (by decide)
  have r13 : W 19 * (q - 1 + W 34 + W 4) = W 34 * W 4 :=
    hr (19, 34, 4) (by decide)
  have r14 : W 27 * (q - 1 + W 12 + W 3) = W 12 * W 3 :=
    hr (27, 12, 3) (by decide)
  have r15 : W 50 * (q - 1 + W 41 + W 4) = W 41 * W 4 :=
    hr (50, 41, 4) (by decide)
  have r16 : W 49 * (q - 1 + W 42 + W 5) = W 42 * W 5 :=
    hr (49, 42, 5) (by decide)
  have r17 : W 55 * (q - 1 + W 36 + W 0) = W 36 * W 0 :=
    hr (55, 36, 0) (by decide)
  rw [hu0] at r17
  have r18 : W 51 * (q - 1 + W 40 + W 3) = W 40 * W 3 :=
    hr (51, 40, 3) (by decide)
  have r19 : W 45 * (q - 1 + W 46 + W 3) = W 46 * W 3 :=
    hr (45, 46, 3) (by decide)
  have r20 : W 53 * (q - 1 + W 38 + W 4) = W 38 * W 4 :=
    hr (53, 38, 4) (by decide)
  have r21 : W 43 * (q - 1 + W 48 + W 5) = W 48 * W 5 :=
    hr (43, 48, 5) (by decide)
  have r22 : W 52 * (q - 1 + W 39 + W 5) = W 39 * W 5 :=
    hr (52, 39, 5) (by decide)
  have r23 : W 44 * (q - 1 + W 47 + W 4) = W 47 * W 4 :=
    hr (44, 47, 4) (by decide)
  have r24 : W 54 * (q - 1 + W 37 + W 3) = W 37 * W 3 :=
    hr (54, 37, 3) (by decide)
  simp only [tree7, tree6, tree4, pairs7_eq, triples7_eq, strata7_2a_eq, strata7_2b_eq,
    strata7_3_eq, strata7_4_eq, pairs6_eq, triples6_eq, strata6_2_eq, strata6_3_eq,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gB, hu0, hu1, hu2]
  linear_combination
    ((q - 2) * (q - 3) + (q - 2) * W 20 + (q - 2) * W 13 + (q - 2) * W 18 + (q - 2) * W 14 +
    (q - 2) * W 19 + (q - 2) * W 12 + (q - 2) * W 50 + (q - 2) * W 49 + (q - 2) * W 55 +
    (q - 2) * W 51 + W 12 * W 20 + W 20 * W 55 + W 20 * W 51 + W 13 * W 19 + W 13 * W 49 +
    W 13 * W 51 + W 14 * W 18 + W 18 * W 49 + W 18 * W 55 + W 14 * W 50 + W 14 * W 51 +
    W 19 * W 50 + W 19 * W 55 + W 12 * W 50 + W 12 * W 49) * r0 + ((q - 2) * (q - 3) +
    (q - 2) * W 17 + (q - 2) * W 11 + (q - 2) * W 15 + (q - 2) * W 14 + (q - 2) * W 19 +
    (q - 2) * W 12 + (q - 2) * W 50 + (q - 2) * W 46 + (q - 2) * W 53 + (q - 2) * W 48 +
    W 12 * W 17 + W 17 * W 53 + W 17 * W 48 + W 11 * W 19 + W 11 * W 46 + W 11 * W 48 +
    W 14 * W 15 + W 15 * W 46 + W 15 * W 53 + W 14 * W 50 + W 14 * W 48 + W 19 * W 50 +
    W 19 * W 53 + W 12 * W 50 + W 12 * W 46) * r1 + ((q - 2) * (q - 3) + (q - 2) * W 16 +
    (q - 2) * W 11 + (q - 2) * W 15 + (q - 2) * W 13 + (q - 2) * W 18 + (q - 2) * W 12 +
    (q - 2) * W 49 + (q - 2) * W 46 + (q - 2) * W 52 + (q - 2) * W 47 + W 12 * W 16 +
    W 16 * W 52 + W 16 * W 47 + W 11 * W 18 + W 11 * W 46 + W 11 * W 47 + W 13 * W 15 +
    W 15 * W 46 + W 15 * W 52 + W 13 * W 49 + W 13 * W 47 + W 18 * W 49 + W 18 * W 52 +
    W 12 * W 49 + W 12 * W 46) * r2 + ((q - 2) * (q - 3) + (q - 2) * W 16 + (q - 2) * W 17 +
    (q - 2) * W 15 + (q - 2) * W 20 + (q - 2) * W 18 + (q - 2) * W 19 + (q - 2) * W 55 +
    (q - 2) * W 53 + (q - 2) * W 52 + (q - 2) * W 54 + W 16 * W 19 + W 16 * W 52 + W 16 * W 54 +
    W 17 * W 18 + W 17 * W 53 + W 17 * W 54 + W 15 * W 20 + W 15 * W 53 + W 15 * W 52 +
    W 20 * W 55 + W 20 * W 54 + W 18 * W 55 + W 18 * W 52 + W 19 * W 55 + W 19 * W 53) * r3 +
    ((q - 2) * (q - 3) + (q - 2) * W 16 + (q - 2) * W 17 + (q - 2) * W 11 + (q - 2) * W 20 +
    (q - 2) * W 13 + (q - 2) * W 14 + (q - 2) * W 51 + (q - 2) * W 48 + (q - 2) * W 47 +
    (q - 2) * W 54 + W 14 * W 16 + W 16 * W 47 + W 16 * W 54 + W 13 * W 17 + W 17 * W 48 +
    W 17 * W 54 + W 11 * W 20 + W 11 * W 48 + W 11 * W 47 + W 20 * W 51 + W 20 * W 54 +
    W 13 * W 51 + W 13 * W 47 + W 14 * W 51 + W 14 * W 48) * r4 + ((q - 2) * (q - 3) +
    (q - 2) * W 10 + (q - 2) * W 6 + (q - 2) * W 8 + (q - 2) * W 14 + (q - 2) * W 19 +
    (q - 2) * W 12 + (q - 2) * W 50 + (q - 2) * W 39 + (q - 2) * W 44 + (q - 2) * W 37 +
    W 10 * W 12 + W 10 * W 39 + W 10 * W 44 + W 6 * W 19 + W 6 * W 39 + W 6 * W 37 + W 8 * W 14 +
    W 8 * W 44 + W 8 * W 37 + W 14 * W 50 + W 14 * W 39 + W 19 * W 50 + W 19 * W 44 +
    W 12 * W 50 + W 12 * W 37) * r5 + ((q - 2) * (q - 3) + (q - 2) * W 9 + (q - 2) * W 6 +
    (q - 2) * W 8 + (q - 2) * W 13 + (q - 2) * W 18 + (q - 2) * W 12 + (q - 2) * W 49 +
    (q - 2) * W 38 + (q - 2) * W 43 + (q - 2) * W 37 + W 9 * W 12 + W 9 * W 38 + W 9 * W 43 +
    W 6 * W 18 + W 6 * W 38 + W 6 * W 37 + W 8 * W 13 + W 8 * W 43 + W 8 * W 37 + W 13 * W 49 +
    W 13 * W 38 + W 18 * W 49 + W 18 * W 43 + W 12 * W 49 + W 12 * W 37) * r6 +
    ((q - 2) * (q - 3) + (q - 2) * W 9 + (q - 2) * W 10 + (q - 2) * W 8 + (q - 2) * W 20 +
    (q - 2) * W 18 + (q - 2) * W 19 + (q - 2) * W 55 + (q - 2) * W 45 + (q - 2) * W 43 +
    (q - 2) * W 44 + W 9 * W 19 + W 9 * W 45 + W 9 * W 43 + W 10 * W 18 + W 10 * W 45 +
    W 10 * W 44 + W 8 * W 20 + W 8 * W 43 + W 8 * W 44 + W 20 * W 55 + W 20 * W 45 +
    W 18 * W 55 + W 18 * W 43 + W 19 * W 55 + W 19 * W 44) * r7 + ((q - 2) * (q - 3) +
    (q - 2) * W 9 + (q - 2) * W 10 + (q - 2) * W 6 + (q - 2) * W 20 + (q - 2) * W 13 +
    (q - 2) * W 14 + (q - 2) * W 51 + (q - 2) * W 45 + (q - 2) * W 38 + (q - 2) * W 39 +
    W 9 * W 14 + W 9 * W 45 + W 9 * W 38 + W 10 * W 13 + W 10 * W 45 + W 10 * W 39 + W 6 * W 20 +
    W 6 * W 38 + W 6 * W 39 + W 20 * W 51 + W 20 * W 45 + W 13 * W 51 + W 13 * W 38 +
    W 14 * W 51 + W 14 * W 39) * r8 + ((q - 2) * (q - 3) + (q - 2) * W 7 + (q - 2) * W 6 +
    (q - 2) * W 8 + (q - 2) * W 11 + (q - 2) * W 15 + (q - 2) * W 12 + (q - 2) * W 36 +
    (q - 2) * W 40 + (q - 2) * W 46 + (q - 2) * W 37 + W 7 * W 12 + W 7 * W 36 + W 7 * W 40 +
    W 6 * W 15 + W 6 * W 36 + W 6 * W 37 + W 8 * W 11 + W 8 * W 40 + W 8 * W 37 + W 11 * W 36 +
    W 11 * W 46 + W 15 * W 40 + W 15 * W 46 + W 12 * W 46 + W 12 * W 37) * r9 +
    ((q - 2) * (q - 3) + (q - 2) * W 7 + (q - 2) * W 10 + (q - 2) * W 8 + (q - 2) * W 17 +
    (q - 2) * W 15 + (q - 2) * W 19 + (q - 2) * W 42 + (q - 2) * W 40 + (q - 2) * W 53 +
    (q - 2) * W 44 + W 7 * W 19 + W 7 * W 42 + W 7 * W 40 + W 10 * W 15 + W 10 * W 42 +
    W 10 * W 44 + W 8 * W 17 + W 8 * W 40 + W 8 * W 44 + W 17 * W 42 + W 17 * W 53 +
    W 15 * W 40 + W 15 * W 53 + W 19 * W 53 + W 19 * W 44) * r10 + ((q - 2) * (q - 3) +
    (q - 2) * W 7 + (q - 2) * W 10 + (q - 2) * W 6 + (q - 2) * W 17 + (q - 2) * W 11 +
    (q - 2) * W 14 + (q - 2) * W 42 + (q - 2) * W 36 + (q - 2) * W 48 + (q - 2) * W 39 +
    W 7 * W 14 + W 7 * W 42 + W 7 * W 36 + W 10 * W 11 + W 10 * W 42 + W 10 * W 39 + W 6 * W 17 +
    W 6 * W 36 + W 6 * W 39 + W 17 * W 42 + W 17 * W 48 + W 11 * W 36 + W 11 * W 48 +
    W 14 * W 48 + W 14 * W 39) * r11 + ((q - 2) * (q - 3) + (q - 2) * W 7 + (q - 2) * W 9 +
    (q - 2) * W 8 + (q - 2) * W 16 + (q - 2) * W 15 + (q - 2) * W 18 + (q - 2) * W 41 +
    (q - 2) * W 40 + (q - 2) * W 43 + (q - 2) * W 52 + W 7 * W 18 + W 7 * W 41 + W 7 * W 40 +
    W 9 * W 15 + W 9 * W 41 + W 9 * W 43 + W 8 * W 16 + W 8 * W 40 + W 8 * W 43 + W 16 * W 41 +
    W 16 * W 52 + W 15 * W 40 + W 15 * W 52 + W 18 * W 43 + W 18 * W 52) * r12 +
    ((q - 2) * (q - 3) + (q - 2) * W 7 + (q - 2) * W 9 + (q - 2) * W 6 + (q - 2) * W 16 +
    (q - 2) * W 11 + (q - 2) * W 13 + (q - 2) * W 41 + (q - 2) * W 36 + (q - 2) * W 38 +
    (q - 2) * W 47 + W 7 * W 13 + W 7 * W 41 + W 7 * W 36 + W 9 * W 11 + W 9 * W 41 +
    W 9 * W 38 + W 6 * W 16 + W 6 * W 36 + W 6 * W 38 + W 16 * W 41 + W 16 * W 47 + W 11 * W 36 +
    W 11 * W 47 + W 13 * W 38 + W 13 * W 47) * r13 + ((q - 2) * (q - 3) + (q - 2) * W 7 +
    (q - 2) * W 9 + (q - 2) * W 10 + (q - 2) * W 16 + (q - 2) * W 17 + (q - 2) * W 20 +
    (q - 2) * W 41 + (q - 2) * W 42 + (q - 2) * W 45 + (q - 2) * W 54 + W 7 * W 20 + W 7 * W 41 +
    W 7 * W 42 + W 9 * W 17 + W 9 * W 41 + W 9 * W 45 + W 10 * W 16 + W 10 * W 42 + W 10 * W 45 +
    W 16 * W 41 + W 16 * W 54 + W 17 * W 42 + W 17 * W 54 + W 20 * W 45 + W 20 * W 54) * r14 +
    ((q - 2) ^ 2 + (q - 2) * W 7 + (q - 2) * W 9 + (q - 2) * W 16 + (q - 2) * W 14 +
    (q - 2) * W 19 + (q - 2) * W 12 + W 7 * W 14 + W 7 * W 19 + W 7 * W 12 + W 9 * W 14 +
    W 9 * W 19 + W 9 * W 12 + W 14 * W 16 + W 16 * W 19 + W 12 * W 16) * r15 + ((q - 2) ^ 2 +
    (q - 2) * W 7 + (q - 2) * W 10 + (q - 2) * W 17 + (q - 2) * W 13 + (q - 2) * W 18 +
    (q - 2) * W 12 + W 7 * W 13 + W 7 * W 18 + W 7 * W 12 + W 10 * W 13 + W 10 * W 18 +
    W 10 * W 12 + W 13 * W 17 + W 17 * W 18 + W 12 * W 17) * r16 + ((q - 2) ^ 2 + (q - 2) * W 7 +
    (q - 2) * W 6 + (q - 2) * W 11 + (q - 2) * W 20 + (q - 2) * W 18 + (q - 2) * W 19 +
    W 7 * W 20 + W 7 * W 18 + W 7 * W 19 + W 6 * W 20 + W 6 * W 18 + W 6 * W 19 + W 11 * W 20 +
    W 11 * W 18 + W 11 * W 19) * r17 + ((q - 2) ^ 2 + (q - 2) * W 7 + (q - 2) * W 8 +
    (q - 2) * W 15 + (q - 2) * W 20 + (q - 2) * W 13 + (q - 2) * W 14 + W 7 * W 20 + W 7 * W 13 +
    W 7 * W 14 + W 8 * W 20 + W 8 * W 13 + W 8 * W 14 + W 15 * W 20 + W 13 * W 15 +
    W 14 * W 15) * r18 + ((q - 2) ^ 2 + (q - 2) * W 9 + (q - 2) * W 10 + (q - 2) * W 11 +
    (q - 2) * W 15 + (q - 2) * W 20 + (q - 2) * W 12 + W 9 * W 11 + W 9 * W 15 + W 9 * W 12 +
    W 10 * W 11 + W 10 * W 15 + W 10 * W 12 + W 11 * W 20 + W 15 * W 20 + W 12 * W 20) * r19 +
    ((q - 2) ^ 2 + (q - 2) * W 9 + (q - 2) * W 6 + (q - 2) * W 17 + (q - 2) * W 15 +
    (q - 2) * W 13 + (q - 2) * W 19 + W 9 * W 17 + W 9 * W 15 + W 9 * W 19 + W 6 * W 17 +
    W 6 * W 15 + W 6 * W 19 + W 13 * W 17 + W 13 * W 15 + W 13 * W 19) * r20 + ((q - 2) ^ 2 +
    (q - 2) * W 9 + (q - 2) * W 8 + (q - 2) * W 17 + (q - 2) * W 11 + (q - 2) * W 18 +
    (q - 2) * W 14 + W 9 * W 17 + W 9 * W 11 + W 9 * W 14 + W 8 * W 17 + W 8 * W 11 +
    W 8 * W 14 + W 17 * W 18 + W 11 * W 18 + W 14 * W 18) * r21 + ((q - 2) ^ 2 + (q - 2) * W 10 +
    (q - 2) * W 6 + (q - 2) * W 16 + (q - 2) * W 15 + (q - 2) * W 18 + (q - 2) * W 14 +
    W 10 * W 16 + W 10 * W 15 + W 10 * W 18 + W 6 * W 16 + W 6 * W 15 + W 6 * W 18 +
    W 14 * W 16 + W 14 * W 15 + W 14 * W 18) * r22 + ((q - 2) ^ 2 + (q - 2) * W 10 +
    (q - 2) * W 8 + (q - 2) * W 16 + (q - 2) * W 11 + (q - 2) * W 13 + (q - 2) * W 19 +
    W 10 * W 16 + W 10 * W 11 + W 10 * W 13 + W 8 * W 16 + W 8 * W 11 + W 8 * W 13 +
    W 16 * W 19 + W 11 * W 19 + W 13 * W 19) * r23 + ((q - 2) ^ 2 + (q - 2) * W 6 +
    (q - 2) * W 8 + (q - 2) * W 16 + (q - 2) * W 17 + (q - 2) * W 20 + (q - 2) * W 12 +
    W 6 * W 16 + W 6 * W 17 + W 6 * W 20 + W 8 * W 16 + W 8 * W 17 + W 8 * W 20 + W 12 * W 16 +
    W 12 * W 17 + W 12 * W 20) * r24


/-- The relations of the chain of Theorem G: those of the two splits at seven legs, those of the
    split at six legs carried by `gB`, and the three of the split at five legs. -/
def relG : List (ℕ × ℕ × ℕ) :=
  relA ++ relB ++ relS6.map (fun r ↦ (gB r.1, gB r.2.1, gB r.2.2)) ++
    [(39, 16, 33), (13, 17, 47), (35, 11, 37)]

/-- The channels of the seven-leg opening whose exponent is zero. -/
def unitG : List ℕ := [0, 1, 2, 7, 9, 14, 15, 19, 20]

/-- **The triangle and the star, in every commutative ring.** For weights on the 56 channels of
    seven legs that are one on the nine channels of `unitG` and obey the 63 relations of `relG`:
    the sum over the four strata of the star `(7; 1, 2, 4)` times the sum over the 236 strata of
    the six legs `1, …, 6` is the product of four sums over four strata, those of the stars
    `(1; 7, 5, 6)`, `(2; 7, 3, 5)`, `(5; 7, 3, 6)` and of the four legs `(4, 6, 7, 3)`. -/
theorem tree6_triangle_star (q : K) (W : ℕ → K) (hu : ∀ i ∈ unitG, W i = 1)
    (hr : ∀ r ∈ relG, W r.1 * (q - 1 + W r.2.1 + W r.2.2) = W r.2.1 * W r.2.2) :
    tree4 q (W 5) (W 10) (W 17) * tree6 q (fun k ↦ W (gA k)) =
      tree4 q (W 5) (W 3) (W 4) * tree4 q (W 10) (W 6) (W 8) * tree4 q (W 33) (W 47) (W 37) *
        tree4 q (W 16) (W 17) (W 11) := by
  have hA := tree7_splitA q W (hu 14 (by decide)) (hu 19 (by decide)) (hu 20 (by decide))
    fun r h ↦ hr r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have hB := tree7_splitB q W (hu 0 (by decide)) (hu 2 (by decide)) (hu 1 (by decide))
    fun r h ↦ hr r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have h6 := tree6_split q (fun k ↦ W (gB k)) (hu 7 (by decide)) (hu 9 (by decide))
    fun r h ↦ hr (gB r.1, gB r.2.1, gB r.2.2)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
  have h5 := tree5_split q (fun c ↦ W (gB (five6 c))) (hu 15 (by decide))
    (hr (39, 16, 33) (by decide)) (hr (13, 17, 47) (by decide)) (hr (35, 11, 37) (by decide))
  rw [← hA, hB, h6, h5]
  simp only [gB, five6]
  ring

end TreeSums

/-! ## Section 9. Theorem S and Theorem Z at Six Legs and Theorem G as the Identity of the 236
Trees, at Every Place -/

section TreesAtEveryPlace

/-- For `q > 0`, `q ≠ 1`, a real power of `q` with exponent not zero is not one. -/
theorem rpow_ne_one_of_ne_zero {q x : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hx : x ≠ 0) : q ^ x ≠ 1 := by
  intro h
  have h2 := congrArg Real.log h
  rw [Real.log_rpow hq, Real.log_one] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hx h3
  · exact Real.log_ne_zero_of_pos_of_ne_one hq hq1 h3

/-- A place of the tree sums: its number `q`, the weight `w x` of a channel of exponent `x`, its
    local gamma factor `Γ`, and the normalisation `cn` of the sum over four strata (`q` at a finite
    place, `1` at the place one). -/
structure TreePlace where
  /-- The number of the place: `q` at a finite place, `1` at the place one. -/
  q : ℝ
  /-- The normalisation: the sum over four strata is `cn` times the product of three gammas. -/
  cn : ℝ
  /-- The weight of a channel of exponent `x`. -/
  w : ℝ → ℝ
  /-- The local gamma factor. -/
  Γ : ℝ → ℝ
  /-- The normalisation is not zero. -/
  cn_ne : cn ≠ 0
  /-- A channel of exponent one has weight one. -/
  w_one : w 1 = 1
  /-- The law of the composite channel. -/
  w_add : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → w (x + y) * (q - 1 + w x + w y) = w x * w y
  /-- The weight is continuous away from the pole. -/
  w_cont : ∀ x : ℝ, x ≠ 0 → ContinuousAt w x
  /-- The gamma factor vanishes at one. -/
  Γ_one : Γ 1 = 0
  /-- The gamma factor vanishes at one only. -/
  Γ_ne : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → Γ x ≠ 0
  /-- The gamma factor is continuous away from the pole. -/
  Γ_cont : ∀ x : ℝ, x ≠ 0 → ContinuousAt Γ x
  /-- The sum over the four strata of four legs is three gammas (Theorem C4). -/
  tree4_eq : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 1 →
    tree4 q (w a) (w b) (w c) = cn * (Γ a * Γ b * Γ c)

/-- The finite place of a real `q > 0`, `q ≠ 1`: the weight `(q - 1) / (q ^ x - 1)` and the
    gamma factor `gammaFinite q`. -/
noncomputable def finitePlace (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1) : TreePlace where
  q := q
  cn := q
  w := fun x ↦ (q - 1) / (q ^ x - 1)
  Γ := gammaFinite q
  cn_ne := hq.ne'
  w_one := by
    simp only [Real.rpow_one]
    exact div_self (sub_ne_zero.mpr hq1)
  w_add := by
    intro x y hx hy hxy
    have h1 : q ^ x - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero hq hq1 hx)
    have h2 : q ^ y - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero hq hq1 hy)
    have h3 : q ^ x * q ^ y - 1 ≠ 0 := by
      rw [← Real.rpow_add hq]
      exact sub_ne_zero.mpr (rpow_ne_one_of_ne_zero hq hq1 hxy)
    simp only [Real.rpow_add hq]
    field_simp
    ring
  w_cont := by
    intro x hx
    have h1 : q ^ x - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero hq hq1 hx)
    exact continuousAt_const.div
      ((Real.continuous_const_rpow hq.ne').continuousAt.sub continuousAt_const) h1
  Γ_one := gammaFinite_one q
  Γ_ne := by
    intro x hx hx1
    unfold gammaFinite
    refine div_ne_zero (sub_ne_zero.mpr (Ne.symm ?_)) (sub_ne_zero.mpr (Ne.symm ?_))
    · exact rpow_ne_one_of_ne_zero hq hq1 (sub_ne_zero.mpr hx1)
    · exact rpow_ne_one_of_ne_zero hq hq1 (neg_ne_zero.mpr hx)
  Γ_cont := by
    intro x hx
    have h1 : 1 - q ^ (-x) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (rpow_ne_one_of_ne_zero hq hq1 (neg_ne_zero.mpr hx)))
    have c1 : Continuous fun s : ℝ ↦ q ^ (s - 1) :=
      (Real.continuous_const_rpow hq.ne').comp (continuous_id.sub continuous_const)
    have c2 : Continuous fun s : ℝ ↦ q ^ (-s) :=
      (Real.continuous_const_rpow hq.ne').comp continuous_neg
    exact (continuousAt_const.sub c1.continuousAt).div (continuousAt_const.sub c2.continuousAt) h1
  tree4_eq := by
    intro a b c ha hb hc hsum
    have h := amp4Finite_eq_gamma_prod hq (rpow_ne_one_of_ne_zero hq hq1 ha)
      (rpow_ne_one_of_ne_zero hq hq1 hb) (rpow_ne_one_of_ne_zero hq hq1 hc) hsum
    rw [← h]
    unfold amp4Finite tree4
    field_simp [hq.ne']
    ring

/-- The place one: `q = 1`, the weight `1 / x` and the gamma factor `(1 - x) / x`. -/
noncomputable def placeOne : TreePlace where
  q := 1
  cn := 1
  w := fun x ↦ 1 / x
  Γ := gammaOneR
  cn_ne := one_ne_zero
  w_one := by norm_num
  w_add := by
    intro x y hx hy hxy
    field_simp
    ring
  w_cont := by
    intro x hx
    exact continuousAt_const.div continuousAt_id hx
  Γ_one := gammaOneR_one
  Γ_ne := by
    intro x hx hx1
    unfold gammaOneR
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) hx
  Γ_cont := by
    intro x hx
    exact (continuousAt_const.sub continuousAt_id).div continuousAt_id hx
  tree4_eq := by
    intro a b c ha hb hc hsum
    have h := amp4One_eq_gamma_prod ha hb hc hsum
    rw [one_mul, ← h]
    unfold amp4One tree4
    ring

/-! ### The six-leg sum: bounds of its indices, congruence, continuity, ring homomorphisms -/

theorem pairs6_lt : ∀ i ∈ pairs6, i < 25 := by decide
theorem triples6_lt : ∀ i ∈ triples6, i < 25 := by decide
theorem strata6_2_lt : ∀ p ∈ strata6_2, p.1 < 25 ∧ p.2 < 25 := by decide +kernel
theorem strata6_3_lt : ∀ p ∈ strata6_3, p.1 < 25 ∧ p.2.1 < 25 ∧ p.2.2 < 25 := by decide +kernel

/-- The six-leg sum reads the weights of the 25 channels only. -/
theorem tree6_congr {K : Type*} [CommRing K] (q : K) {t t' : ℕ → K}
    (h : ∀ k < 25, t k = t' k) : tree6 q t = tree6 q t' := by
  have e1 : pairs6.map t = pairs6.map t' :=
    List.map_congr_left fun i hi ↦ h i (pairs6_lt i hi)
  have e2 : triples6.map t = triples6.map t' :=
    List.map_congr_left fun i hi ↦ h i (triples6_lt i hi)
  have e3 : (strata6_2.map fun p ↦ t p.1 * t p.2) = strata6_2.map fun p ↦ t' p.1 * t' p.2 :=
    List.map_congr_left fun p hp ↦ by
      rw [h _ (strata6_2_lt p hp).1, h _ (strata6_2_lt p hp).2]
  have e4 : (strata6_3.map fun p ↦ t p.1 * t p.2.1 * t p.2.2) =
      strata6_3.map fun p ↦ t' p.1 * t' p.2.1 * t' p.2.2 :=
    List.map_congr_left fun p hp ↦ by
      rw [h _ (strata6_3_lt p hp).1, h _ (strata6_3_lt p hp).2.1, h _ (strata6_3_lt p hp).2.2]
  unfold tree6
  rw [e1, e2, e3, e4]

/-- The six-leg sum is continuous in its 25 weights. -/
theorem tendsto_tree6 {α : Type*} {l : Filter α} (q : ℝ) (f : ℕ → α → ℝ) (a : ℕ → ℝ)
    (h : ∀ k < 25, Tendsto (f k) l (𝓝 (a k))) :
    Tendsto (fun s ↦ tree6 q (fun k ↦ f k s)) l (𝓝 (tree6 q a)) := by
  have h1 := tendsto_list_sum pairs6 fun i hi ↦ h i (pairs6_lt i hi)
  have h2 := tendsto_list_sum triples6 fun i hi ↦ h i (triples6_lt i hi)
  have h3 := tendsto_list_sum (f := fun (p : ℕ × ℕ) s ↦ f p.1 s * f p.2 s)
    (a := fun p ↦ a p.1 * a p.2) strata6_2
    fun p hp ↦ (h _ (strata6_2_lt p hp).1).mul (h _ (strata6_2_lt p hp).2)
  have h4 := tendsto_list_sum (f := fun (p : ℕ × ℕ × ℕ) s ↦ f p.1 s * f p.2.1 s * f p.2.2 s)
    (a := fun p ↦ a p.1 * a p.2.1 * a p.2.2) strata6_3
    fun p hp ↦ ((h _ (strata6_3_lt p hp).1).mul (h _ (strata6_3_lt p hp).2.1)).mul
      (h _ (strata6_3_lt p hp).2.2)
  unfold tree6
  exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul h1)).add
    (tendsto_const_nhds.mul h2)).add (tendsto_const_nhds.mul h3)).add h4

/-- A ring homomorphism carries the six-leg sum to the six-leg sum. -/
theorem map_tree6 {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (q : K) (t : ℕ → K) :
    φ (tree6 q t) = tree6 (φ q) (fun i ↦ φ (t i)) := by
  simp only [tree6, map_add, map_mul, map_sub, map_pow, map_ofNat, map_list_sum, List.map_map,
    Function.comp_def]

/-- The six-leg sum at weights with a common factor. -/
theorem tree6_smul {K : Type*} [CommRing K] (q c : K) (f : ℕ → K) :
    tree6 q (fun i ↦ c * f i) = (q - 2) * (q - 3) * (q - 4) +
      c * ((q - 2) * (q - 3) * (pairs6.map f).sum + (q - 2) ^ 2 * (triples6.map f).sum) +
      (q - 2) * c ^ 2 * (strata6_2.map fun p ↦ f p.1 * f p.2).sum +
      c ^ 3 * (strata6_3.map fun p ↦ f p.1 * f p.2.1 * f p.2.2).sum := by
  have e3 : (strata6_2.map fun p ↦ c * f p.1 * (c * f p.2)) =
      strata6_2.map fun p ↦ c ^ 2 * (f p.1 * f p.2) :=
    List.map_congr_left fun p _ ↦ by ring
  have e4 : (strata6_3.map fun p ↦ c * f p.1 * (c * f p.2.1) * (c * f p.2.2)) =
      strata6_3.map fun p ↦ c ^ 3 * (f p.1 * f p.2.1 * f p.2.2) :=
    List.map_congr_left fun p _ ↦ by ring
  unfold tree6
  rw [e3, e4, List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_mul_left,
    List.sum_map_mul_left]
  ring

/-! ### The 56 channels of the seven-leg opening of the family `G`, as affine forms -/

/-- An affine form `c + a A + b B + c' C + d D + e δ` with integer coefficients, as the tuple
    `(c, a, b, c', d, e)`. -/
abbrev GForm : Type := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- The value of an affine form at real parameters. -/
def formEval (f : GForm) (A B C D δ : ℝ) : ℝ :=
  f.1 + f.2.1 * A + f.2.2.1 * B + f.2.2.2.1 * C + f.2.2.2.2.1 * D + f.2.2.2.2.2 * δ

/-- The derivative of an affine form along the direction `(1, 1, 1, 4, 4)`. -/
def formLin (f : GForm) : ℤ :=
  f.2.1 + f.2.2.1 + f.2.2.2.1 + 4 * f.2.2.2.2.1 + 4 * f.2.2.2.2.2

/-- The exponents of the 56 channels of the seven legs `1, …, 6, w` on the opening of the
    triangle `(1, 2, 4)` of the family `G` into the star at `w`: the edges `e_12`, `e_14`, `e_24`
    are zero and `e_w1 = A + B`, `e_w2 = -1 - B`, `e_w4 = -1 - A`. -/
def form7List : List GForm :=
  [ (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 1, 0, 0),
    (-1, -1, -1, -1, 0, 0), (1, 1, 1, 0, 0, 0), (1, 0, 0, 0, 1, 0), (1, 0, 0, 0, 0, 0),
    (0, 0, 1, 0, -1, 0), (1, 0, 0, 0, 0, 0), (0, 0, -1, 0, 0, 0), (1, 1, 1, 0, -1, 1),
    (-1, -1, -2, -1, 1, -1), (1, 0, 1, 1, -1, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0),
    (0, 0, -1, 0, 1, -1), (0, -1, 0, 0, 0, 0), (2, 1, 1, 0, 0, 1), (1, 0, 0, 0, 0, 0),
    (1, 0, 0, 0, 0, 0), (2, 0, 0, 0, 1, 0), (2, 0, 0, 0, 0, 0), (1, 0, 1, 1, -1, 0),
    (0, -1, -1, -1, 0, 0), (1, 1, 0, 0, 0, 0), (2, 1, 1, 0, -1, 1), (0, -1, -2, 0, 1, -1),
    (0, -1, 0, 0, -1, 0), (2, 1, 1, 0, 0, 0), (2, 0, 0, 1, 0, 0), (-1, -1, -2, -1, 1, -1),
    (1, 0, 1, 0, 0, 0), (1, 0, 0, 0, 0, 1), (2, 1, 1, 1, 0, 0), (0, 0, 0, -1, 0, 0),
    (2, 1, 1, 0, 0, 1), (-1, -1, -1, -1, 1, -1), (2, 0, 1, 1, 0, 0), (1, 0, -1, 0, 1, 0),
    (1, 0, 1, 0, -1, 0), (1, 0, -1, 0, 1, -1), (0, -1, -1, 0, 0, 0), (2, 1, 2, 0, -1, 1),
    (0, 0, 0, 0, -1, 0), (1, 0, -1, 0, 0, 0), (0, 0, -1, -1, 0, 0), (1, 1, 1, 1, -1, 0),
    (1, 0, 1, 0, -1, 1), (1, 0, 0, 0, 0, 0), (0, -1, -2, -1, 1, -1), (2, 0, 1, 1, -1, 0),
    (2, 1, 0, 0, 1, 0), (1, -1, 0, 0, 0, 0), (0, -1, -1, 0, 1, -1), (3, 1, 1, 0, 0, 1) ]

/-- Indexed lookup of the form of a channel of seven legs. -/
def form7 (i : ℕ) : GForm := form7List.getD i 0

theorem formEval_add (f g : GForm) (A B C D δ : ℝ) :
    formEval (f + g) A B C D δ = formEval f A B C D δ + formEval g A B C D δ := by
  simp only [formEval, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem formEval_one (A B C D δ : ℝ) : formEval (1, 0, 0, 0, 0, 0) A B C D δ = 1 := by
  simp [formEval]

theorem formEval_two (A B C D δ : ℝ) : formEval (2, 0, 0, 0, 0, 0) A B C D δ = 2 := by
  simp [formEval]

theorem formEval_shift (f : GForm) (A B C D δ s : ℝ) :
    formEval f (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s) =
      formEval f A B C D δ + s * formLin f := by
  simp only [formEval, formLin]
  push_cast
  ring

theorem form7_unit : ∀ i ∈ unitG, form7 i = (1, 0, 0, 0, 0, 0) := by decide +kernel

theorem form7_rel : ∀ r ∈ relG, form7 r.1 = form7 r.2.1 + form7 r.2.2 := by decide +kernel

theorem relG_lt : ∀ r ∈ relG, r.1 < 56 ∧ r.2.1 < 56 ∧ r.2.2 < 56 := by decide +kernel

theorem form7_lin : ∀ i ∈ List.range 56,
    formLin (form7 i) ≠ 0 ∨ form7 i = (1, 0, 0, 0, 0, 0) ∨ form7 i = (2, 0, 0, 0, 0, 0) := by
  decide +kernel

theorem form7_sum3 : ∀ t ∈ [(5, 10, 17), (5, 3, 4), (10, 6, 8), (33, 47, 37), (16, 17, 11)],
    form7 t.1 + form7 t.2.1 + form7 t.2.2 = (1, 0, 0, 0, 0, 0) := by
  decide +kernel

theorem form7_sum2 : ∀ t ∈ [(5, 42), (10, 32), (17, 25)],
    form7 t.1 + form7 t.2 = (1, 0, 0, 0, 0, 0) := by
  decide +kernel

/-- The weight, at a place, of the `i`-th channel of the seven-leg opening. -/
def weight7 (𝔭 : TreePlace) (A B C D δ : ℝ) (i : ℕ) : ℝ := 𝔭.w (formEval (form7 i) A B C D δ)

/-- **The triangle and the star at a place.** Where none of the 56 channels of the seven-leg
    opening has exponent zero, the weights of the place obey the hypotheses of
    `tree6_triangle_star`. -/
theorem triangle_star_at_place (𝔭 : TreePlace) (A B C D δ : ℝ)
    (hne : ∀ i < 56, formEval (form7 i) A B C D δ ≠ 0) :
    tree4 𝔭.q (weight7 𝔭 A B C D δ 5) (weight7 𝔭 A B C D δ 10) (weight7 𝔭 A B C D δ 17) *
        tree6 𝔭.q (fun k ↦ weight7 𝔭 A B C D δ (gA k)) =
      tree4 𝔭.q (weight7 𝔭 A B C D δ 5) (weight7 𝔭 A B C D δ 3) (weight7 𝔭 A B C D δ 4) *
        tree4 𝔭.q (weight7 𝔭 A B C D δ 10) (weight7 𝔭 A B C D δ 6) (weight7 𝔭 A B C D δ 8) *
        tree4 𝔭.q (weight7 𝔭 A B C D δ 33) (weight7 𝔭 A B C D δ 47) (weight7 𝔭 A B C D δ 37) *
        tree4 𝔭.q (weight7 𝔭 A B C D δ 16) (weight7 𝔭 A B C D δ 17) (weight7 𝔭 A B C D δ 11) := by
  refine tree6_triangle_star 𝔭.q (weight7 𝔭 A B C D δ) ?_ ?_
  · intro i hi
    rw [weight7, form7_unit i hi, formEval_one, 𝔭.w_one]
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := relG_lt r hr
    have hadd : formEval (form7 r.1) A B C D δ =
        formEval (form7 r.2.1) A B C D δ + formEval (form7 r.2.2) A B C D δ := by
      rw [form7_rel r hr, formEval_add]
    simp only [weight7]
    rw [hadd]
    exact 𝔭.w_add _ _ (hne _ h2) (hne _ h3) (by rw [← hadd]; exact hne _ h1)

/-- The product of the nine gamma factors of Theorem G at a place, in the forms of the
    channels `15`, `16`, `23`, `25`, `34`, `46`, `125`, `146`, `156`. -/
def nineGamma (𝔭 : TreePlace) (A B C D δ : ℝ) : ℝ :=
  𝔭.Γ (formEval (form7 3) A B C D δ) * 𝔭.Γ (formEval (form7 4) A B C D δ) *
    𝔭.Γ (formEval (form7 6) A B C D δ) * 𝔭.Γ (formEval (form7 8) A B C D δ) *
    𝔭.Γ (formEval (form7 11) A B C D δ) * 𝔭.Γ (formEval (form7 16) A B C D δ) *
    𝔭.Γ (formEval (form7 47) A B C D δ) * 𝔭.Γ (formEval (form7 37) A B C D δ) *
    𝔭.Γ (formEval (form7 33) A B C D δ)

/-- **Theorem G for the 236 trees where the seven-leg opening has no pole.** -/
theorem theoremG_trees_generic (𝔭 : TreePlace) (A B C D δ : ℝ)
    (hne : ∀ i < 56, formEval (form7 i) A B C D δ ≠ 0) :
    tree6 𝔭.q (fun k ↦ weight7 𝔭 A B C D δ (gA k)) = 𝔭.cn ^ 3 * nineGamma 𝔭 A B C D δ := by
  have s0 := form7_sum3 (5, 10, 17) (by decide)
  have s2 := form7_sum3 (5, 3, 4) (by decide)
  have s3 := form7_sum3 (10, 6, 8) (by decide)
  have s4 := form7_sum3 (33, 47, 37) (by decide)
  have s5 := form7_sum3 (16, 17, 11) (by decide)
  have n5 := form7_sum2 (5, 42) (by decide)
  have n10 := form7_sum2 (10, 32) (by decide)
  have n17 := form7_sum2 (17, 25) (by decide)
  have ev : ∀ {f g h : GForm}, f + g + h = (1, 0, 0, 0, 0, 0) →
      formEval f A B C D δ + formEval g A B C D δ + formEval h A B C D δ = 1 := by
    intro f g h hs
    rw [← formEval_add, ← formEval_add, hs, formEval_one]
  have ev2 : ∀ {f g : GForm}, f + g = (1, 0, 0, 0, 0, 0) → formEval g A B C D δ ≠ 0 →
      formEval f A B C D δ ≠ 1 := by
    intro f g hs hg h1
    have h2 : formEval f A B C D δ + formEval g A B C D δ = 1 := by
      rw [← formEval_add, hs, formEval_one]
    exact hg (by linarith)
  have t0 := 𝔭.tree4_eq _ _ _ (hne 5 (by norm_num)) (hne 10 (by norm_num)) (hne 17 (by norm_num))
    (ev s0)
  have t2 := 𝔭.tree4_eq _ _ _ (hne 5 (by norm_num)) (hne 3 (by norm_num)) (hne 4 (by norm_num))
    (ev s2)
  have t3 := 𝔭.tree4_eq _ _ _ (hne 10 (by norm_num)) (hne 6 (by norm_num)) (hne 8 (by norm_num))
    (ev s3)
  have t4 := 𝔭.tree4_eq _ _ _ (hne 33 (by norm_num)) (hne 47 (by norm_num))
    (hne 37 (by norm_num)) (ev s4)
  have t5 := 𝔭.tree4_eq _ _ _ (hne 16 (by norm_num)) (hne 17 (by norm_num))
    (hne 11 (by norm_num)) (ev s5)
  have g5 := 𝔭.Γ_ne _ (hne 5 (by norm_num)) (ev2 n5 (hne 42 (by norm_num)))
  have g10 := 𝔭.Γ_ne _ (hne 10 (by norm_num)) (ev2 n10 (hne 32 (by norm_num)))
  have g17 := 𝔭.Γ_ne _ (hne 17 (by norm_num)) (ev2 n17 (hne 25 (by norm_num)))
  have key := triangle_star_at_place 𝔭 A B C D δ hne
  simp only [weight7] at key ⊢
  rw [t0, t2, t3, t4, t5] at key
  have hne0 : 𝔭.cn * (𝔭.Γ (formEval (form7 5) A B C D δ) * 𝔭.Γ (formEval (form7 10) A B C D δ) *
      𝔭.Γ (formEval (form7 17) A B C D δ)) ≠ 0 :=
    mul_ne_zero 𝔭.cn_ne (mul_ne_zero (mul_ne_zero g5 g10) g17)
  refine mul_left_cancel₀ hne0 ?_
  rw [key, nineGamma]
  ring

/-- Away from one point an affine function of one variable is not zero near the origin. -/
theorem eventually_affine_ne (e l : ℝ) (h : l ≠ 0 ∨ e ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), e + s * l ≠ 0 := by
  by_cases he : e = 0
  · have hl : l ≠ 0 := h.resolve_right (not_not.mpr he)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he, zero_add]
    exact mul_ne_zero hs hl
  · have hc : ContinuousAt (fun s : ℝ ↦ e + s * l) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have h0 : (fun s : ℝ ↦ e + s * l) 0 ≠ 0 := by simpa using he
    exact (hc.eventually_ne h0).filter_mono nhdsWithin_le_nhds

/-- **Theorem G for the 236 trees, in the forms of the channels.** Where none of the 25 channels
    of the six legs has exponent zero, the sum over the 236 strata on the family `G` is the cube
    of the normalisation times the nine gammas. The poles of the seven-leg opening are passed by
    continuity along the line of direction `(1, 1, 1, 4, 4)`, on which no channel is constant
    but those of exponent one and two. -/
theorem theoremG_trees_forms (𝔭 : TreePlace) (A B C D δ : ℝ)
    (h : ∀ k < 25, formEval (form7 (gA k)) A B C D δ ≠ 0) :
    tree6 𝔭.q (fun k ↦ weight7 𝔭 A B C D δ (gA k)) = 𝔭.cn ^ 3 * nineGamma 𝔭 A B C D δ := by
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      tree6 𝔭.q (fun k ↦ weight7 𝔭 (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s) (gA k)) =
        𝔭.cn ^ 3 * nineGamma 𝔭 (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s) := by
    have hall : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ i ∈ Finset.range 56,
        formEval (form7 i) (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s) ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro i hi
      simp only [formEval_shift]
      apply eventually_affine_ne
      rcases form7_lin i (List.mem_range.mpr (Finset.mem_range.mp hi)) with h1 | h1 | h1
      · left
        exact_mod_cast h1
      · right
        rw [h1, formEval_one]
        norm_num
      · right
        rw [h1, formEval_two]
        norm_num
    filter_upwards [hall] with s hs
    exact theoremG_trees_generic 𝔭 _ _ _ _ _ fun i hi ↦ hs i (Finset.mem_range.mpr hi)
  have cshift : ∀ f : GForm, ContinuousAt
      (fun s : ℝ ↦ formEval f (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s)) 0 := by
    intro f
    simp only [formEval_shift]
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have val0 : ∀ f : GForm,
      formEval f (A + 0) (B + 0) (C + 0) (D + 4 * 0) (δ + 4 * 0) = formEval f A B C D δ := by
    intro f
    simp
  have cw : ∀ i : ℕ, formEval (form7 i) A B C D δ ≠ 0 → ContinuousAt
      (fun s : ℝ ↦ weight7 𝔭 (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s) i) 0 := by
    intro i hi
    refine ContinuousAt.comp (g := 𝔭.w) ?_ (cshift (form7 i))
    exact 𝔭.w_cont _ (by rw [val0]; exact hi)
  have cΓ : ∀ i : ℕ, formEval (form7 i) A B C D δ ≠ 0 → ContinuousAt
      (fun s : ℝ ↦ 𝔭.Γ (formEval (form7 i) (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s))) 0 := by
    intro i hi
    refine ContinuousAt.comp (g := 𝔭.Γ) ?_ (cshift (form7 i))
    exact 𝔭.Γ_cont _ (by rw [val0]; exact hi)
  have hL : Tendsto
      (fun s : ℝ ↦ tree6 𝔭.q
        (fun k ↦ weight7 𝔭 (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s) (gA k)))
      (𝓝 0) (𝓝 (tree6 𝔭.q (fun k ↦ weight7 𝔭 A B C D δ (gA k)))) := by
    refine tendsto_tree6 𝔭.q _ _ fun k hk ↦ ?_
    have := (cw (gA k) (h k hk)).tendsto
    simpa [weight7] using this
  have hR : Tendsto
      (fun s : ℝ ↦ 𝔭.cn ^ 3 * nineGamma 𝔭 (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s))
      (𝓝 0) (𝓝 (𝔭.cn ^ 3 * nineGamma 𝔭 A B C D δ)) := by
    have c9 : ContinuousAt
        (fun s : ℝ ↦ nineGamma 𝔭 (A + s) (B + s) (C + s) (D + 4 * s) (δ + 4 * s)) 0 := by
      unfold nineGamma
      exact ((((((((cΓ 3 (h 3 (by norm_num))).mul (cΓ 4 (h 4 (by norm_num)))).mul
        (cΓ 6 (h 5 (by norm_num)))).mul (cΓ 8 (h 7 (by norm_num)))).mul
        (cΓ 11 (h 9 (by norm_num)))).mul (cΓ 16 (h 13 (by norm_num)))).mul
        (cΓ 47 (h 17 (by norm_num)))).mul (cΓ 37 (h 23 (by norm_num)))).mul
        (cΓ 33 (h 24 (by norm_num)))
    have := (tendsto_const_nhds (x := 𝔭.cn ^ 3) (f := 𝓝 (0 : ℝ))).mul c9.tendsto
    simpa using this
  exact tendsto_nhds_unique (hL.mono_left nhdsWithin_le_nhds)
    ((hR.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun s hs ↦ hs.symm))

/-! ### The 25 channel variables of six legs from the exponents of the edges -/

/-- The 25 channel variables of six legs from the exponents `e i j` (`i < j`) of the edges:
    the sum of the exponents inside the channel, plus its number of legs less one. -/
def chan6OfEdge (e : Fin 6 → Fin 6 → ℝ) : ℕ → ℝ
  | 0 => e 0 1 + 1 | 1 => e 0 2 + 1 | 2 => e 0 3 + 1 | 3 => e 0 4 + 1 | 4 => e 0 5 + 1
  | 5 => e 1 2 + 1 | 6 => e 1 3 + 1 | 7 => e 1 4 + 1 | 8 => e 1 5 + 1 | 9 => e 2 3 + 1
  | 10 => e 2 4 + 1 | 11 => e 2 5 + 1 | 12 => e 3 4 + 1 | 13 => e 3 5 + 1 | 14 => e 4 5 + 1
  | 15 => e 0 1 + e 0 2 + e 1 2 + 2 | 16 => e 0 1 + e 0 3 + e 1 3 + 2
  | 17 => e 0 1 + e 0 4 + e 1 4 + 2 | 18 => e 0 1 + e 0 5 + e 1 5 + 2
  | 19 => e 0 2 + e 0 3 + e 2 3 + 2 | 20 => e 0 2 + e 0 4 + e 2 4 + 2
  | 21 => e 0 2 + e 0 5 + e 2 5 + 2 | 22 => e 0 3 + e 0 4 + e 3 4 + 2
  | 23 => e 0 3 + e 0 5 + e 3 5 + 2 | 24 => e 0 4 + e 0 5 + e 4 5 + 2
  | _ => 1

/-- On the family `G` the 25 channel variables are the forms of the six-leg factor of the
    seven-leg opening. -/
theorem chan6OfEdge_edgeG (A B C D δ : ℝ) (k : ℕ) (hk : k < 25) :
    chan6OfEdge (edgeG A B C D δ) k = formEval (form7 (gA k)) A B C D δ := by
  interval_cases k <;> simp [chan6OfEdge, edgeG, formEval, form7, form7List, gA] <;> ring

/-- The six-leg amplitude at a finite place `q`, at real exponents: `q⁻³` times the sum over the
    236 strata at the weights `(q - 1) / (q ^ X - 1)`. -/
noncomputable def amp6Finite (q : ℝ) (X : ℕ → ℝ) : ℝ :=
  (q ^ 3)⁻¹ * tree6 q (fun i ↦ (q - 1) / (q ^ X i - 1))

/-- The six-leg amplitude at the place one, at real exponents. -/
noncomputable def amp6One (X : ℕ → ℝ) : ℝ := tree6 1 (fun i ↦ 1 / X i)

/-- **THEOREM G FOR THE SUM OVER THE 236 TREES, AT EVERY PLACE, ON THE WHOLE FAMILY `G`.** For
    every real `(A, B, C, D, δ)` at which none of the 25 channel variables of the family is zero,
    the sum over the 236 strata of six legs is the cube of the normalisation times the nine
    gammas of the channels `15`, `16`, `23`, `25`, `34`, `46`, `125`, `146`, `156`. -/
theorem theorem_G_trees (𝔭 : TreePlace) (A B C D δ : ℝ)
    (h : ∀ k < 25, chan6OfEdge (edgeG A B C D δ) k ≠ 0) :
    tree6 𝔭.q (fun k ↦ 𝔭.w (chan6OfEdge (edgeG A B C D δ) k)) =
      𝔭.cn ^ 3 * (𝔭.Γ (1 + C) * 𝔭.Γ (-1 - A - B - C) * 𝔭.Γ (1 + D) * 𝔭.Γ (B - D) *
        𝔭.Γ (1 + A + B - D + δ) * 𝔭.Γ (D - B - δ) * 𝔭.Γ (1 + A + B + C - D) *
        𝔭.Γ (-1 - A - B - C + D - δ) * 𝔭.Γ (1 + δ)) := by
  have h' : ∀ k < 25, formEval (form7 (gA k)) A B C D δ ≠ 0 := fun k hk ↦ by
    rw [← chan6OfEdge_edgeG A B C D δ k hk]
    exact h k hk
  have key := theoremG_trees_forms 𝔭 A B C D δ h'
  rw [tree6_congr 𝔭.q (t' := fun k ↦ weight7 𝔭 A B C D δ (gA k)) fun k hk ↦ by
    rw [weight7, chan6OfEdge_edgeG A B C D δ k hk], key, nineGamma]
  have e3 : formEval (form7 3) A B C D δ = 1 + C := by
    simp [formEval, form7, form7List]
  have e4 : formEval (form7 4) A B C D δ = -1 - A - B - C := by
    simp [formEval, form7, form7List]; ring
  have e6 : formEval (form7 6) A B C D δ = 1 + D := by
    simp [formEval, form7, form7List]
  have e8 : formEval (form7 8) A B C D δ = B - D := by
    simp [formEval, form7, form7List]; ring
  have e11 : formEval (form7 11) A B C D δ = 1 + A + B - D + δ := by
    simp [formEval, form7, form7List]; ring
  have e16 : formEval (form7 16) A B C D δ = D - B - δ := by
    simp [formEval, form7, form7List]; ring
  have e47 : formEval (form7 47) A B C D δ = 1 + A + B + C - D := by
    simp [formEval, form7, form7List]; ring
  have e37 : formEval (form7 37) A B C D δ = -1 - A - B - C + D - δ := by
    simp [formEval, form7, form7List]; ring
  have e33 : formEval (form7 33) A B C D δ = 1 + δ := by
    simp [formEval, form7, form7List]
  rw [e3, e4, e6, e8, e11, e16, e47, e37, e33]

/-- **Theorem G for the 236 trees at every finite place.** For real `q > 0`, `q ≠ 1`, on the
    whole family `G`: the six-leg amplitude is the product of nine gamma factors. -/
theorem theorem_G_finite {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (A B C D δ : ℝ)
    (h : ∀ k < 25, chan6OfEdge (edgeG A B C D δ) k ≠ 0) :
    amp6Finite q (chan6OfEdge (edgeG A B C D δ)) =
      gammaFinite q (1 + C) * gammaFinite q (-1 - A - B - C) * gammaFinite q (1 + D) *
        gammaFinite q (B - D) * gammaFinite q (1 + A + B - D + δ) * gammaFinite q (D - B - δ) *
        gammaFinite q (1 + A + B + C - D) * gammaFinite q (-1 - A - B - C + D - δ) *
        gammaFinite q (1 + δ) := by
  have key := theorem_G_trees (finitePlace q hq hq1) A B C D δ h
  simp only [finitePlace] at key
  rw [amp6Finite, key]
  field_simp [hq.ne']

/-- **Theorem G for the 236 trees at the place one.** -/
theorem theorem_G_one (A B C D δ : ℝ) (h : ∀ k < 25, chan6OfEdge (edgeG A B C D δ) k ≠ 0) :
    amp6One (chan6OfEdge (edgeG A B C D δ)) =
      gammaOneR (1 + C) * gammaOneR (-1 - A - B - C) * gammaOneR (1 + D) *
        gammaOneR (B - D) * gammaOneR (1 + A + B - D + δ) * gammaOneR (D - B - δ) *
        gammaOneR (1 + A + B + C - D) * gammaOneR (-1 - A - B - C + D - δ) *
        gammaOneR (1 + δ) := by
  have key := theorem_G_trees placeOne A B C D δ h
  simp only [placeOne] at key
  rw [amp6One, key]
  ring

/-- **THE ZERO FAMILY `F` FOR THE SUM OVER THE 236 TREES, AT EVERY FINITE PLACE.** On
    `F = G ∩ {δ = 0}` no leg is decoupled from two others, and the amplitude is zero. -/
theorem theorem_F_finite {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (A B C D : ℝ)
    (h : ∀ k < 25, chan6OfEdge (edgeG A B C D 0) k ≠ 0) :
    amp6Finite q (chan6OfEdge (edgeG A B C D 0)) = 0 := by
  rw [theorem_G_finite hq hq1 A B C D 0 h, show (1 : ℝ) + 0 = 1 from add_zero 1, gammaFinite_one,
    mul_zero]

/-- **The zero family `F` for the sum over the 236 trees at the place one.** -/
theorem theorem_F_one (A B C D : ℝ) (h : ∀ k < 25, chan6OfEdge (edgeG A B C D 0) k ≠ 0) :
    amp6One (chan6OfEdge (edgeG A B C D 0)) = 0 := by
  rw [theorem_G_one A B C D 0 h, show (1 : ℝ) + 0 = 1 from add_zero 1, gammaOneR_one, mul_zero]

/-! ### Theorem S and Theorem Z at six legs, at every place -/

theorem relS6_lt : ∀ r ∈ relS6, r.1 < 25 ∧ r.2.1 < 25 ∧ r.2.2 < 25 := by decide

/-- **Theorem S at six legs at a place, on channel variables.** The channels `12` and `13` have
    exponent one, the ten composites are the sums that the list `relS6` names, and no channel
    has exponent zero. -/
theorem tree6_split_at_place (𝔭 : TreePlace) (X : ℕ → ℝ) (h0 : X 0 = 1) (h1 : X 1 = 1)
    (hadd : ∀ r ∈ relS6, X r.1 = X r.2.1 + X r.2.2) (hne : ∀ i < 25, X i ≠ 0) :
    tree6 𝔭.q (fun i ↦ 𝔭.w (X i)) =
      tree4 𝔭.q (𝔭.w (X 2)) (𝔭.w (X 3)) (𝔭.w (X 4)) * tree5 𝔭.q (fun c ↦ 𝔭.w (X (five6 c))) := by
  refine tree6_split 𝔭.q (fun i ↦ 𝔭.w (X i)) ?_ ?_ ?_
  · rw [h0, 𝔭.w_one]
  · rw [h1, 𝔭.w_one]
  · intro r hr
    obtain ⟨b1, b2, b3⟩ := relS6_lt r hr
    have ha := hadd r hr
    rw [ha]
    exact 𝔭.w_add _ _ (hne _ b2) (hne _ b3) (by rw [← ha]; exact hne _ b1)

/-- The composites of the six-leg split are sums, from the exponents of the edges: leg `1` has
    exponent zero to the legs `2` and `3`, and its three other exponents add up to `-2`. -/
theorem relS6_chan6OfEdge (e : Fin 6 → Fin 6 → ℝ) (h12 : e 0 1 = 0) (h13 : e 0 2 = 0)
    (hmob : e 0 3 + e 0 4 + e 0 5 = -2) :
    ∀ r ∈ relS6, chan6OfEdge e r.1 = chan6OfEdge e r.2.1 + chan6OfEdge e r.2.2 := by
  intro r hr
  simp only [relS6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [chan6OfEdge] <;> linarith

/-- **THEOREM S AT SIX LEGS, AT EVERY PLACE.** A leg with three exponents that are not zero
    splits off the sum over four strata: if leg `1` has exponent zero to the legs `2` and `3`
    and no channel has exponent zero, the sum over the 236 strata is the sum over the four
    strata of `(1; 4, 5, 6)` times the sum over the 26 strata of the legs `2, 3, 4, 5, 6`. -/
theorem theorem_S_six (𝔭 : TreePlace) (e : Fin 6 → Fin 6 → ℝ) (h12 : e 0 1 = 0)
    (h13 : e 0 2 = 0) (hmob : e 0 3 + e 0 4 + e 0 5 = -2)
    (hne : ∀ i < 25, chan6OfEdge e i ≠ 0) :
    tree6 𝔭.q (fun i ↦ 𝔭.w (chan6OfEdge e i)) =
      tree4 𝔭.q (𝔭.w (e 0 3 + 1)) (𝔭.w (e 0 4 + 1)) (𝔭.w (e 0 5 + 1)) *
        tree5 𝔭.q (fun c ↦ 𝔭.w (chan6OfEdge e (five6 c))) :=
  tree6_split_at_place 𝔭 (chan6OfEdge e) (by simp [chan6OfEdge, h12]) (by simp [chan6OfEdge, h13])
    (relS6_chan6OfEdge e h12 h13 hmob) hne

/-- **THEOREM Z AT SIX LEGS, AT EVERY PLACE.** If leg `1` has exponent zero to the legs `2`,
    `3` and `6`, the sum over the 236 strata is zero. -/
theorem theorem_Z_six (𝔭 : TreePlace) (e : Fin 6 → Fin 6 → ℝ) (h12 : e 0 1 = 0)
    (h13 : e 0 2 = 0) (h16 : e 0 5 = 0) (hmob : e 0 3 + e 0 4 = -2)
    (hne : ∀ i < 25, chan6OfEdge e i ≠ 0) :
    tree6 𝔭.q (fun i ↦ 𝔭.w (chan6OfEdge e i)) = 0 := by
  have n2 : e 0 3 + 1 ≠ 0 := hne 2 (by norm_num)
  have n3 : e 0 4 + 1 ≠ 0 := hne 3 (by norm_num)
  have h4 := 𝔭.tree4_eq (e 0 3 + 1) (e 0 4 + 1) 1 n2 n3 one_ne_zero (by linarith)
  rw [theorem_S_six 𝔭 e h12 h13 (by linarith) hne, h16, zero_add, h4, 𝔭.Γ_one]
  ring

/-- The four-leg amplitude at a finite place is `q⁻¹` times the sum over four strata. -/
theorem amp4Finite_eq_tree4 (q a b c : ℝ) :
    amp4Finite q a b c =
      q⁻¹ * tree4 q ((q - 1) / (q ^ a - 1)) ((q - 1) / (q ^ b - 1)) ((q - 1) / (q ^ c - 1)) := by
  unfold amp4Finite tree4
  ring

/-- The four-leg amplitude at the place one is the sum over four strata at `q = 1`. -/
theorem amp4One_eq_tree4 (a b c : ℝ) : amp4One a b c = tree4 1 (1 / a) (1 / b) (1 / c) := by
  unfold amp4One tree4
  ring

/-- The five-leg amplitude at a finite place is `q⁻²` times the sum over the 26 strata. -/
theorem amp5Finite_eq_tree5 (q : ℝ) (X : Chan5 → ℝ) :
    amp5Finite q X = (q ^ 2)⁻¹ * tree5 q (fun c ↦ (q - 1) / (q ^ X c - 1)) := by
  simp only [amp5Finite, tree5, allChan5, trees5, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mul_inv, div_eq_mul_inv]
  ring

/-- The five-leg amplitude at the place one is the sum over the 26 strata at `q = 1`. -/
theorem amp5One_eq_tree5 (X : Chan5 → ℝ) : amp5One X = tree5 1 (fun c ↦ 1 / X c) := by
  simp only [amp5One, tree5, allChan5, trees5, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_div, mul_inv]
  ring

/-- **Theorem S at six legs at every finite place**, on the amplitudes. -/
theorem theorem_S_six_finite {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (e : Fin 6 → Fin 6 → ℝ)
    (h12 : e 0 1 = 0) (h13 : e 0 2 = 0) (hmob : e 0 3 + e 0 4 + e 0 5 = -2)
    (hne : ∀ i < 25, chan6OfEdge e i ≠ 0) :
    amp6Finite q (chan6OfEdge e) =
      amp4Finite q (e 0 3 + 1) (e 0 4 + 1) (e 0 5 + 1) *
        amp5Finite q (fun c ↦ chan6OfEdge e (five6 c)) := by
  have key := theorem_S_six (finitePlace q hq hq1) e h12 h13 hmob hne
  simp only [finitePlace] at key
  rw [amp6Finite, key, amp4Finite_eq_tree4, amp5Finite_eq_tree5]
  field_simp [hq.ne']

/-- **Theorem S at six legs at the place one**, on the amplitudes. -/
theorem theorem_S_six_one (e : Fin 6 → Fin 6 → ℝ) (h12 : e 0 1 = 0) (h13 : e 0 2 = 0)
    (hmob : e 0 3 + e 0 4 + e 0 5 = -2) (hne : ∀ i < 25, chan6OfEdge e i ≠ 0) :
    amp6One (chan6OfEdge e) =
      amp4One (e 0 3 + 1) (e 0 4 + 1) (e 0 5 + 1) * amp5One (fun c ↦ chan6OfEdge e (five6 c)) := by
  have key := theorem_S_six placeOne e h12 h13 hmob hne
  simp only [placeOne] at key
  rw [amp6One, key, amp4One_eq_tree4, amp5One_eq_tree5]

/-- **Theorem Z at six legs at every finite place**: the hidden zero of the six-leg amplitude. -/
theorem theorem_Z_six_finite {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (e : Fin 6 → Fin 6 → ℝ)
    (h12 : e 0 1 = 0) (h13 : e 0 2 = 0) (h16 : e 0 5 = 0) (hmob : e 0 3 + e 0 4 = -2)
    (hne : ∀ i < 25, chan6OfEdge e i ≠ 0) : amp6Finite q (chan6OfEdge e) = 0 := by
  have key := theorem_Z_six (finitePlace q hq hq1) e h12 h13 h16 hmob hne
  simp only [finitePlace] at key
  rw [amp6Finite, key, mul_zero]

/-- **Theorem Z at six legs at the place one.** -/
theorem theorem_Z_six_one (e : Fin 6 → Fin 6 → ℝ) (h12 : e 0 1 = 0) (h13 : e 0 2 = 0)
    (h16 : e 0 5 = 0) (hmob : e 0 3 + e 0 4 = -2) (hne : ∀ i < 25, chan6OfEdge e i ≠ 0) :
    amp6One (chan6OfEdge e) = 0 := by
  have key := theorem_Z_six placeOne e h12 h13 h16 hmob hne
  simp only [placeOne] at key
  rw [amp6One, key]

/-! ### The rational evaluators of Section 4 are the six-leg sum, and Theorem G on them -/

theorem ratZpow_eq_zpow (q : ℚ) (n : ℤ) : ratZpow q n = q ^ n := by
  unfold ratZpow
  split_ifs with h
  · lift n to ℕ using h
    simp
  · have h2 : n = -((-n).toNat : ℤ) := by omega
    conv_rhs => rw [h2, _root_.zpow_neg, zpow_natCast]

theorem ratZpow_cast (q : ℚ) (n : ℤ) : ((ratZpow q n : ℚ) : ℝ) = (q : ℝ) ^ (n : ℝ) := by
  rw [ratZpow_eq_zpow, Rat.cast_zpow, Real.rpow_intCast]

theorem gammaFiniteQ_cast (q : ℚ) (s : ℤ) :
    ((gammaFiniteQ q s : ℚ) : ℝ) = gammaFinite (q : ℝ) (s : ℝ) := by
  unfold gammaFiniteQ gammaFinite
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_sub, Rat.cast_one, ratZpow_cast, ratZpow_cast,
    Int.cast_sub, Int.cast_one, Int.cast_neg]

theorem gammaOneQ_cast (s : ℚ) : ((gammaOneQ s : ℚ) : ℝ) = gammaOneR (s : ℝ) := by
  unfold gammaOneQ gammaOneR
  push_cast
  rfl

theorem range25_eq : List.range 25 = pairs6 ++ triples6 := by decide

/-- The rational evaluator `amp6FiniteR6Q` is the sum over the 236 strata at the weights
    `(q - 1) / (q ^ X - 1)`. -/
theorem amp6FiniteR6Q_eq_tree6 (q : ℚ) (Xs : List ℤ) :
    amp6FiniteR6Q q Xs = tree6 q (fun i ↦ (q - 1) / (ratZpow q (Xs.getD i 1) - 1)) := by
  have hw : ((List.range 25).map fun i ↦ wt6_1 q i * (1 / (ratZpow q (Xs.getD i 1) - 1))).sum =
      (q - 2) * (q - 3) * (pairs6.map fun i ↦ 1 / (ratZpow q (Xs.getD i 1) - 1)).sum +
        (q - 2) ^ 2 * (triples6.map fun i ↦ 1 / (ratZpow q (Xs.getD i 1) - 1)).sum := by
    rw [range25_eq, List.map_append, List.sum_append, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    rfl
  have ht : (fun i ↦ (q - 1) / (ratZpow q (Xs.getD i 1) - 1)) =
      fun i ↦ (q - 1) * (1 / (ratZpow q (Xs.getD i 1) - 1)) := by
    funext i
    rw [mul_one_div]
  rw [ht, tree6_smul]
  change (q - 2) * (q - 3) * (q - 4) +
      (q - 1) * ((List.range 25).map fun i ↦
        wt6_1 q i * (1 / (ratZpow q (Xs.getD i 1) - 1))).sum +
      (q - 2) * (q - 1) ^ 2 * (strata6_2.map fun p ↦
        1 / (ratZpow q (Xs.getD p.1 1) - 1) * (1 / (ratZpow q (Xs.getD p.2 1) - 1))).sum +
      (q - 1) ^ 3 * (strata6_3.map fun p ↦
        1 / (ratZpow q (Xs.getD p.1 1) - 1) * (1 / (ratZpow q (Xs.getD p.2.1 1) - 1)) *
          (1 / (ratZpow q (Xs.getD p.2.2 1) - 1))).sum = _
  rw [hw]

/-- The rational evaluator `amp6OneQ` is the sum over the 236 strata at `q = 1` and the weights
    `1 / X`. -/
theorem amp6OneQ_eq_tree6 (Xs : List ℤ) :
    amp6OneQ Xs = tree6 1 (fun i ↦ 1 / (Xs.getD i 1 : ℚ)) := by
  have hw : ((List.range 25).map fun i ↦ chi6_1 i * (1 / (Xs.getD i 1 : ℚ))).sum =
      2 * (pairs6.map fun i ↦ 1 / (Xs.getD i 1 : ℚ)).sum +
        1 * (triples6.map fun i ↦ 1 / (Xs.getD i 1 : ℚ)).sum := by
    rw [range25_eq, List.map_append, List.sum_append, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    rfl
  change (-6 : ℚ) + ((List.range 25).map fun i ↦ chi6_1 i * (1 / (Xs.getD i 1 : ℚ))).sum -
      (strata6_2.map fun p ↦ 1 / (Xs.getD p.1 1 : ℚ) * (1 / (Xs.getD p.2 1 : ℚ))).sum +
      (strata6_3.map fun p ↦ 1 / (Xs.getD p.1 1 : ℚ) * (1 / (Xs.getD p.2.1 1 : ℚ)) *
        (1 / (Xs.getD p.2.2 1 : ℚ))).sum = _
  rw [hw]
  unfold tree6
  ring

theorem tree6_ratCast (q : ℚ) (t : ℕ → ℚ) :
    ((tree6 q t : ℚ) : ℝ) = tree6 (q : ℝ) (fun i ↦ (t i : ℝ)) :=
  map_tree6 (Rat.castHom ℝ) q t

/-- The integer channel list of the family `G` is the channel variables of `edgeG`. -/
theorem chan6OfGInt_cast (A B C D δ : ℤ) (k : ℕ) (hk : k < 25) :
    (((chan6OfGInt A B C D δ).getD k 1 : ℤ) : ℝ) = chan6OfEdge (edgeG A B C D δ) k := by
  interval_cases k <;> simp [chan6OfGInt, chan6OfPlanar, chan6OfEdge, edgeG] <;> ring

/-- **THEOREM G AS THE IDENTITY OF THE 236 TREES, ON THE RATIONAL EVALUATORS, AT EVERY FINITE
    PLACE.** For rational `q > 0`, `q ≠ 1` and integers `(A, B, C, D, δ)` at which no channel
    of the family `G` is zero, the sum over the 236 strata is `q³` times the nine gammas. The
    known answers `kg2_kg3_kg4_P1_matches_236_trees` are its values at one point. -/
theorem theorem_G_236_trees {q : ℚ} (hq : 0 < q) (hq1 : q ≠ 1) (A B C D δ : ℤ)
    (h : ∀ k < 25, (chan6OfGInt A B C D δ).getD k 1 ≠ 0) :
    amp6FiniteR6Q q (chan6OfGInt A B C D δ) = theoremGProdR6Q q A B C D δ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1R : (q : ℝ) ≠ 1 := by exact_mod_cast hq1
  have hne : ∀ k < 25, chan6OfEdge (edgeG A B C D δ) k ≠ 0 := fun k hk ↦ by
    rw [← chan6OfGInt_cast A B C D δ k hk]
    exact_mod_cast h k hk
  have key := theorem_G_trees (finitePlace q hqR hq1R) A B C D δ hne
  simp only [finitePlace] at key
  apply Rat.cast_injective (α := ℝ)
  rw [amp6FiniteR6Q_eq_tree6, tree6_ratCast,
    tree6_congr (q : ℝ)
      (t' := fun k ↦ ((q : ℝ) - 1) / ((q : ℝ) ^ chan6OfEdge (edgeG A B C D δ) k - 1))
      (fun k hk ↦ by
        rw [Rat.cast_div, Rat.cast_sub, Rat.cast_sub, Rat.cast_one, ratZpow_cast,
          chan6OfGInt_cast A B C D δ k hk]), key]
  unfold theoremGProdR6Q
  push_cast [gammaFiniteQ_cast]
  ring

/-- **Theorem G as the identity of the 236 trees on the rational evaluator of the place one.** -/
theorem theorem_G_236_trees_one (A B C D δ : ℤ)
    (h : ∀ k < 25, (chan6OfGInt A B C D δ).getD k 1 ≠ 0) :
    amp6OneQ (chan6OfGInt A B C D δ) = theoremGProdOneQ A B C D δ := by
  have hne : ∀ k < 25, chan6OfEdge (edgeG A B C D δ) k ≠ 0 := fun k hk ↦ by
    rw [← chan6OfGInt_cast A B C D δ k hk]
    exact_mod_cast h k hk
  have key := theorem_G_trees placeOne A B C D δ hne
  simp only [placeOne] at key
  apply Rat.cast_injective (α := ℝ)
  rw [amp6OneQ_eq_tree6, tree6_ratCast, Rat.cast_one,
    tree6_congr (1 : ℝ) (t' := fun k ↦ 1 / chan6OfEdge (edgeG A B C D δ) k)
      (fun k hk ↦ by
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_intCast, chan6OfGInt_cast A B C D δ k hk]), key]
  unfold theoremGProdOneQ
  push_cast [gammaOneQ_cast]
  ring

/-- **The zero family `F` on the rational evaluators**: at every rational `q > 0`, `q ≠ 1` and
    at the place one the sum over the 236 strata vanishes on `G ∩ {δ = 0}`. The known answer
    `kf1_F1_nonsplit_classO_zero` is its value at one point. -/
theorem theorem_F_236_trees {q : ℚ} (hq : 0 < q) (hq1 : q ≠ 1) (A B C D : ℤ)
    (h : ∀ k < 25, (chan6OfGInt A B C D 0).getD k 1 ≠ 0) :
    amp6FiniteR6Q q (chan6OfGInt A B C D 0) = 0 ∧ amp6OneQ (chan6OfGInt A B C D 0) = 0 := by
  constructor
  · rw [theorem_G_236_trees hq hq1 A B C D 0 h]
    simp [theoremGProdR6Q, gammaFiniteQ_one]
  · rw [theorem_G_236_trees_one A B C D 0 h]
    simp [theoremGProdOneQ, gammaOneQ_one]

end TreesAtEveryPlace

/-! ## Section 10. The Sum over the Stable Graphs of Genus at Most One -/

section StableGraphSums

open Aperanton.DeltaLaw Aperanton.BirchKampyleMoments

/-! ### Series cut after `x ^ 11`, as lists of twelve rational coefficients -/

/-- The list of the twelve coefficients `f 0, …, f 11`. -/
def serOf (f : ℕ → ℚ) : List ℚ := (List.range 12).map f

theorem getD_serOf (f : ℕ → ℚ) (n : ℕ) : (serOf f).getD n 0 = if n < 12 then f n else 0 := by
  unfold serOf
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-- The series `1`. -/
def serOne : List ℚ := serOf fun n ↦ if n = 0 then 1 else 0

/-- The series `0`. -/
def serZero : List ℚ := serOf fun _ ↦ 0

/-- The sum of two series. -/
def serAdd (a b : List ℚ) : List ℚ := serOf fun n ↦ a.getD n 0 + b.getD n 0

/-- A rational multiple of a series. -/
def serSmul (c : ℚ) (a : List ℚ) : List ℚ := serOf fun n ↦ c * a.getD n 0

/-- The product of two series, cut after `x ^ 11`. -/
def serMul (a b : List ℚ) : List ℚ :=
  serOf fun n ↦ ((List.range (n + 1)).map fun i ↦ a.getD i 0 * b.getD (n - i) 0).sum

/-- The product of a series with `x ^ m`, cut after `x ^ 11`. -/
def serShift (m : ℕ) (a : List ℚ) : List ℚ :=
  serOf fun n ↦ if m ≤ n then a.getD (n - m) 0 else 0

/-- The powers of a series. -/
def serPow (a : List ℚ) : ℕ → List ℚ
  | 0 => serOne
  | j + 1 => serMul (serPow a j) a

/-! ### Functions of `p` that are polynomials of bounded degree -/

/-- A function of a rational `p` that is a polynomial of degree at most `d`. -/
def PolyLE (f : ℚ → ℚ) (d : ℕ) : Prop := ∃ P : ℚ[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x

theorem PolyLE.const (c : ℚ) (d : ℕ) : PolyLE (fun _ ↦ c) d :=
  ⟨Polynomial.C c, by simp, by simp⟩

theorem PolyLE.mono {f : ℚ → ℚ} {d e : ℕ} (h : PolyLE f d) (hde : d ≤ e) : PolyLE f e := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP.trans hde, hf⟩

theorem PolyLE.add {f g : ℚ → ℚ} {d : ℕ} (hf : PolyLE f d) (hg : PolyLE g d) :
    PolyLE (fun x ↦ f x + g x) d := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ), fun x ↦ by
    simp only [hf, hg, Polynomial.eval_add]⟩

theorem PolyLE.mul {f g : ℚ → ℚ} {d e : ℕ} (hf : PolyLE f d) (hg : PolyLE g e) :
    PolyLE (fun x ↦ f x * g x) (d + e) := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P * Q, Polynomial.natDegree_mul_le.trans (add_le_add hP hQ), fun x ↦ by
    simp only [hf, hg, Polynomial.eval_mul]⟩

theorem PolyLE.const_mul {f : ℚ → ℚ} {d : ℕ} (c : ℚ) (hf : PolyLE f d) :
    PolyLE (fun x ↦ c * f x) d := by
  have h := (PolyLE.const c 0).mul hf
  rwa [zero_add] at h

theorem PolyLE.sub_const (c : ℚ) : PolyLE (fun x ↦ x - c) 1 :=
  ⟨X - Polynomial.C c, Polynomial.natDegree_X_sub_C_le c, by simp⟩

theorem PolyLE.list_sum {ι : Type*} (l : List ι) (F : ι → ℚ → ℚ) (d : ℕ)
    (h : ∀ i ∈ l, PolyLE (F i) d) : PolyLE (fun x ↦ (l.map fun i ↦ F i x).sum) d := by
  induction l with
  | nil => simpa using PolyLE.const 0 d
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))

/-- A polynomial function of degree at most `d` is known by its values at `0, 1, …, d`. -/
theorem PolyLE.eq_of_eval {f : ℚ → ℚ} {d : ℕ} (hf : PolyLE f d) (Q : ℚ[X])
    (hQ : Q.natDegree ≤ d) (h : ∀ k ∈ Finset.range (d + 1), f k = Q.eval (k : ℚ)) (x : ℚ) :
    f x = Q.eval x := by
  obtain ⟨P, hP, hfP⟩ := hf
  have hdeg : (P - Q).degree < ((Finset.range (d + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le P Q) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hQ)
  have hz : P - Q = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun k : ℕ ↦ (k : ℚ))
      (s := Finset.range (d + 1)) (fun a _ b _ hab ↦ Nat.cast_injective hab) hdeg
      (fun k hk ↦ by rw [Polynomial.eval_sub, ← hfP, h k hk, sub_self])
  rw [hfP, sub_eq_zero.mp hz]

/-- The value at `x` of the polynomial with the coefficients `cs`, the leading one first. -/
def evalList (cs : List ℚ) (x : ℚ) : ℚ := cs.foldl (fun acc c ↦ acc * x + c) 0

/-- The polynomial with the coefficients `cs`, the leading one first. -/
noncomputable def polyOfList (cs : List ℚ) : ℚ[X] :=
  cs.foldl (fun acc c ↦ acc * X + Polynomial.C c) 0

theorem eval_foldl_polyOfList (cs : List ℚ) (acc : ℚ[X]) (x : ℚ) :
    (cs.foldl (fun acc c ↦ acc * X + Polynomial.C c) acc).eval x =
      cs.foldl (fun acc c ↦ acc * x + c) (acc.eval x) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c t ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp

theorem eval_polyOfList (cs : List ℚ) (x : ℚ) : (polyOfList cs).eval x = evalList cs x := by
  unfold polyOfList evalList
  rw [eval_foldl_polyOfList]
  simp

theorem natDegree_foldl_polyOfList (cs : List ℚ) (acc : ℚ[X]) :
    (cs.foldl (fun acc c ↦ acc * X + Polynomial.C c) acc).natDegree ≤
      acc.natDegree + cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    have h1 : (acc * X + Polynomial.C c).natDegree ≤ acc.natDegree + 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by simp)
      · simp
    omega

theorem natDegree_polyOfList (cs : List ℚ) : (polyOfList cs).natDegree ≤ cs.length - 1 := by
  cases cs with
  | nil => simp [polyOfList]
  | cons c t =>
    unfold polyOfList
    simp only [List.foldl_cons, List.length_cons, Nat.add_sub_cancel]
    refine (natDegree_foldl_polyOfList t _).trans ?_
    simp

theorem polyLE_evalList (cs : List ℚ) : PolyLE (evalList cs) (cs.length - 1) :=
  ⟨polyOfList cs, natDegree_polyOfList cs, fun x ↦ (eval_polyOfList cs x).symm⟩

/-! ### Series whose coefficient of `x ^ n` is a polynomial in `p` of degree at most `n` -/

/-- A series depending on `p` is graded when its coefficient of `x ^ n` is a polynomial in `p` of
    degree at most `n`. -/
def Graded (S : ℚ → List ℚ) : Prop := ∀ n, PolyLE (fun p ↦ (S p).getD n 0) n

theorem Graded.const (a : List ℚ) : Graded fun _ ↦ a := fun n ↦ PolyLE.const _ n

theorem graded_serOf (f : ℚ → ℕ → ℚ) (h : ∀ n < 12, PolyLE (fun p ↦ f p n) n) :
    Graded fun p ↦ serOf (f p) := by
  intro n
  simp only [getD_serOf]
  by_cases hn : n < 12
  · simpa only [hn, ↓reduceIte] using h n hn
  · simpa only [hn, ↓reduceIte] using PolyLE.const 0 n

theorem Graded.add {S T : ℚ → List ℚ} (hS : Graded S) (hT : Graded T) :
    Graded fun p ↦ serAdd (S p) (T p) :=
  graded_serOf _ fun n _ ↦ (hS n).add (hT n)

theorem Graded.smul {S : ℚ → List ℚ} (c : ℚ) (hS : Graded S) : Graded fun p ↦ serSmul c (S p) :=
  graded_serOf _ fun n _ ↦ (hS n).const_mul c

theorem Graded.mul {S T : ℚ → List ℚ} (hS : Graded S) (hT : Graded T) :
    Graded fun p ↦ serMul (S p) (T p) :=
  graded_serOf _ fun n _ ↦ PolyLE.list_sum _ _ n fun i hi ↦
    ((hS i).mul (hT (n - i))).mono (by have := List.mem_range.mp hi; omega)

theorem Graded.pow {S : ℚ → List ℚ} (hS : Graded S) (j : ℕ) : Graded fun p ↦ serPow (S p) j := by
  induction j with
  | zero => exact Graded.const serOne
  | succ j ih => exact ih.mul hS

/-- A graded series times `x ^ m` times a polynomial in `p` of degree at most `m` is graded. -/
theorem Graded.smul_shift {S : ℚ → List ℚ} {c : ℚ → ℚ} {m : ℕ} (hc : PolyLE c m)
    (hS : Graded S) : Graded fun p ↦ serSmul (c p) (serShift m (S p)) := by
  refine graded_serOf _ fun n _ ↦ ?_
  simp only [serShift, getD_serOf]
  by_cases hmn : m ≤ n
  · have hn : n < 12 ∨ ¬ n < 12 := lt_or_ge n 12 |>.imp id not_lt.mpr
    rcases hn with hn | hn
    · simp only [hn, hmn, ↓reduceIte]
      exact (hc.mul (hS (n - m))).mono (by omega)
    · simp only [hn, ↓reduceIte, mul_zero]
      exact PolyLE.const 0 n
  · by_cases hn : n < 12
    · simp only [hn, hmn, ↓reduceIte, mul_zero]
      exact PolyLE.const 0 n
    · simp only [hn, ↓reduceIte, mul_zero]
      exact PolyLE.const 0 n

/-- A sum of graded series over a list, added to a graded series, is graded. -/
theorem Graded.foldl {ι : Type*} (l : List ι) (G : ℚ → ι → List ℚ) {S : ℚ → List ℚ}
    (hS : Graded S) (hG : ∀ j ∈ l, Graded fun p ↦ G p j) :
    Graded fun p ↦ l.foldl (fun acc j ↦ serAdd acc (G p j)) (S p) := by
  induction l generalizing S with
  | nil => exact hS
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (hS.add (hG a List.mem_cons_self)) fun j hj ↦ hG j (List.mem_cons_of_mem _ hj)

/-! ### Genus zero: the sum over the stable trees -/

/-- `(p - 2)(p - 3) ⋯ (p - 1 - j)`: the number of the points of the space of `j + 3` points on the
    line (`N_k` at `k = j + 3`). -/
def vertexN (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => vertexN p j * (p - 2 - j)

theorem polyLE_vertexN (j : ℕ) : PolyLE (fun p ↦ vertexN p j) j := by
  induction j with
  | zero => exact PolyLE.const 1 0
  | succ j ih =>
    have h := ih.mul (PolyLE.sub_const (2 + (j : ℚ)))
    simpa only [vertexN, sub_sub] using h

/-- The coefficient of `y ^ j` in the derivative of the series of the vertices of genus zero:
    `N_{j+1} / j!`. -/
def treeCoeff (p : ℚ) (j : ℕ) : ℚ := vertexN p (j - 2) / j.factorial

theorem polyLE_treeCoeff (j : ℕ) : PolyLE (fun p ↦ treeCoeff p j) (j - 1) := by
  have h := (polyLE_vertexN (j - 2)).const_mul ((j.factorial : ℚ)⁻¹)
  have h2 : PolyLE (fun p ↦ treeCoeff p j) (j - 2) := by
    simpa only [treeCoeff, div_eq_inv_mul] using h
  exact h2.mono (by omega)

/-- One step of the inversion of `y - a_0'(y)`: with `y = x u`, the series `u` is the fixed point
    of `u ↦ 1 + Σ_{j ≥ 2} (N_{j+1} / j!) x ^ (j - 1) u ^ j`. -/
def uStep (p : ℚ) (u : List ℚ) : List ℚ :=
  (List.range' 2 11).foldl
    (fun acc j ↦ serAdd acc (serSmul (treeCoeff p j) (serShift (j - 1) (serPow u j)))) serOne

/-- The series `u = y / x` of the stable trees, to the order `x ^ 11`. -/
def uSer (p : ℚ) : List ℚ := (uStep p)^[11] serOne

theorem graded_uStep {U : ℚ → List ℚ} (hU : Graded U) : Graded fun p ↦ uStep p (U p) :=
  Graded.foldl _ (fun p j ↦ serSmul (treeCoeff p j) (serShift (j - 1) (serPow (U p) j)))
    (Graded.const serOne) fun j _ ↦ Graded.smul_shift (polyLE_treeCoeff j) (hU.pow j)

theorem graded_uSer : Graded uSer := by
  have h : ∀ t : ℕ, Graded fun p ↦ (uStep p)^[t] serOne := by
    intro t
    induction t with
    | zero => exact Graded.const serOne
    | succ t ih => simpa only [Function.iterate_succ_apply'] using graded_uStep ih
  exact h 11

/-- The sum over the stable trees with `k` leaves: `(k - 1)!` times the coefficient of
    `x ^ (k - 1)` of `y`. -/
def mbarZero (p : ℚ) (k : ℕ) : ℚ := (k - 1).factorial * (uSer p).getD (k - 2) 0

/-- The palindromes of genus zero, the leading coefficient first, at `k = 2, …, 13` points (the
    rows `4` to `12` are those of the ΚΑΜΠΥΛΗ record; the row `13` was not staked). -/
def palZeroRows : List (List ℚ) :=
  [ [], [], [1], [1], [1, 1], [1, 5, 1], [1, 16, 16, 1], [1, 42, 127, 42, 1],
    [1, 99, 715, 715, 99, 1], [1, 219, 3292, 7723, 3292, 219, 1],
    [1, 466, 13333, 63173, 63173, 13333, 466, 1],
    [1, 968, 49556, 429594, 861235, 429594, 49556, 968, 1],
    [1, 1981, 173570, 2567940, 9300303, 9300303, 2567940, 173570, 1981, 1],
    [1, 4017, 582947, 13985842, 84981261, 152971975, 84981261, 13985842, 582947, 4017, 1] ]

/-- The palindrome of genus zero at `k` points. -/
def palZero (k : ℕ) : List ℚ := palZeroRows.getD k []

/-- The series of the stable trees at the thirteen points `p = 0, …, 12`, by the kernel. -/
theorem uSer_eval : ∀ k ∈ List.range 13,
    uSer (k : ℚ) = serOf fun m ↦ evalList (palZero (m + 2)) k / (m + 1).factorial := by
  decide +kernel

theorem palZero_length (k : ℕ) : (palZero k).length - 1 ≤ k - 2 := by
  unfold palZero
  by_cases hk : k < 14
  · interval_cases k <;> decide
  · rw [List.getD_eq_default _ _ (by simpa [palZeroRows] using hk)]
    simp

/-- **GENUS ZERO: THE SUM OVER THE STABLE TREES IS THE PALINDROME.** For `3 ≤ k ≤ 13` leaves and
    every rational `p`. -/
theorem mbarZero_eq (k : ℕ) (hk3 : 3 ≤ k) (hk : k ≤ 13) (p : ℚ) :
    mbarZero p k = evalList (palZero k) p := by
  have hP : PolyLE (fun p ↦ mbarZero p k) (k - 2) := (graded_uSer (k - 2)).const_mul _
  rw [← eval_polyOfList]
  refine hP.eq_of_eval (polyOfList (palZero k))
    ((natDegree_polyOfList _).trans (palZero_length k)) (fun j hj ↦ ?_) p
  have hj13 : j ∈ List.range 13 := by
    have := Finset.mem_range.mp hj
    exact List.mem_range.mpr (by omega)
  rw [eval_polyOfList, mbarZero, uSer_eval j hj13, getD_serOf]
  have h1 : k - 2 < 12 := by omega
  have h2 : k - 2 + 2 = k := by omega
  have h3 : k - 2 + 1 = k - 1 := by omega
  simp only [h1, ↓reduceIte, h2, h3]
  have hf : ((k - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-! ### Genus one: the sum over the stable graphs with one handle -/

/-- `p (p - 1) ⋯ (p - j + 1)`: the vertex with a conjugate pair (`N^σ_{k+2}` at `k = j + 1`). -/
def vertexS (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => vertexS p j * (p - j)

theorem polyLE_vertexS (j : ℕ) : PolyLE (fun p ↦ vertexS p j) j := by
  induction j with
  | zero => exact PolyLE.const 1 0
  | succ j ih =>
    have h := ih.mul (PolyLE.sub_const (j : ℚ))
    simpa only [vertexS] using h

/-- The series `a_1 = Σ c_n y ^ n / n!` of the vertices of genus one. -/
def serA1 (c : ℕ → ℚ) : List ℚ := serOf fun n ↦ if n = 0 then 0 else c n / n.factorial

/-- The series `a_0'' = Σ_{m ≥ 1} N_{m+2} y ^ m / m!`. -/
def serA0pp (p : ℚ) : List ℚ := serOf fun m ↦ if m = 0 then 0 else vertexN p (m - 1) / m.factorial

/-- The series `ã = Σ_{k ≥ 1} N^σ_{k+2} y ^ k / k!` of the vertices with a conjugate pair. -/
def serAt (p : ℚ) : List ℚ := serOf fun k ↦ if k = 0 then 0 else vertexS p (k - 1) / k.factorial

/-- The series `Σ_{ℓ ≥ 1} (a_0'') ^ ℓ / (2 ℓ)` of the loops. -/
def serLoop (p : ℚ) : List ℚ :=
  (List.range' 1 11).foldl
    (fun acc (l : ℕ) ↦ serAdd acc (serSmul (1 / (2 * (l : ℚ))) (serPow (serA0pp p) l))) serZero

/-- The bracket `a_1 + Σ (a_0'') ^ ℓ / (2 ℓ) + ã / 2 + ã² / 4`. -/
def serF (c : ℕ → ℚ) (p : ℚ) : List ℚ :=
  serAdd (serAdd (serAdd (serA1 c) (serLoop p)) (serSmul (1 / 2) (serAt p)))
    (serSmul (1 / 4) (serMul (serAt p) (serAt p)))

/-- The composition `F (x u)` of a series with `y = x u`. -/
def serComp (F u : List ℚ) : List ℚ :=
  serOf fun n ↦ ((List.range (n + 1)).map fun j ↦ F.getD j 0 * (serPow u j).getD (n - j) 0).sum

/-- **The sum over the stable graphs of genus one with `n` legs**, from the numbers `c m` of the
    curves of genus one with `m` marked points: `n!` times the coefficient of `x ^ n` of the bracket
    at `y (x)`. -/
def mbarOne (c : ℕ → ℚ) (p : ℚ) (n : ℕ) : ℚ := n.factorial * (serComp (serF c p) (uSer p)).getD n 0

theorem graded_serA1 (c : ℚ → ℕ → ℚ) (hc : ∀ n < 12, PolyLE (fun p ↦ c p n) n) :
    Graded fun p ↦ serA1 (c p) := by
  refine graded_serOf _ fun n hn ↦ ?_
  by_cases h0 : n = 0
  · simpa only [h0, ↓reduceIte] using PolyLE.const 0 0
  · have h := (hc n hn).const_mul ((n.factorial : ℚ)⁻¹)
    simpa only [h0, ↓reduceIte, div_eq_inv_mul] using h

theorem graded_serA0pp : Graded serA0pp := by
  refine graded_serOf _ fun m _ ↦ ?_
  by_cases h0 : m = 0
  · simpa only [h0, ↓reduceIte] using PolyLE.const 0 0
  · have h := ((polyLE_vertexN (m - 1)).const_mul ((m.factorial : ℚ)⁻¹)).mono (Nat.sub_le m 1)
    simpa only [h0, ↓reduceIte, div_eq_inv_mul] using h

theorem graded_serAt : Graded serAt := by
  refine graded_serOf _ fun m _ ↦ ?_
  by_cases h0 : m = 0
  · simpa only [h0, ↓reduceIte] using PolyLE.const 0 0
  · have h := ((polyLE_vertexS (m - 1)).const_mul ((m.factorial : ℚ)⁻¹)).mono (Nat.sub_le m 1)
    simpa only [h0, ↓reduceIte, div_eq_inv_mul] using h

theorem graded_serLoop : Graded serLoop :=
  Graded.foldl _ (fun p (l : ℕ) ↦ serSmul (1 / (2 * (l : ℚ))) (serPow (serA0pp p) l))
    (Graded.const serZero) fun l _ ↦ (graded_serA0pp.pow l).smul _

theorem graded_serF (c : ℚ → ℕ → ℚ) (hc : ∀ n < 12, PolyLE (fun p ↦ c p n) n) :
    Graded fun p ↦ serF (c p) p :=
  (((graded_serA1 c hc).add graded_serLoop).add (graded_serAt.smul _)).add
    ((graded_serAt.mul graded_serAt).smul _)

theorem Graded.comp {F U : ℚ → List ℚ} (hF : Graded F) (hU : Graded U) :
    Graded fun p ↦ serComp (F p) (U p) :=
  graded_serOf _ fun n _ ↦ PolyLE.list_sum _ _ n fun j hj ↦
    ((hF j).mul ((hU.pow j) (n - j))).mono (by have := List.mem_range.mp hj; omega)

/-- With counts that are polynomials in `p` of degree at most the number of the marked points,
    the sum over the stable graphs with `n` legs is a polynomial in `p` of degree at most `n`. -/
theorem polyLE_mbarOne (c : ℚ → ℕ → ℚ) (hc : ∀ n < 12, PolyLE (fun p ↦ c p n) n) (n : ℕ) :
    PolyLE (fun p ↦ mbarOne (c p) p n) n :=
  (((graded_serF c hc).comp graded_uSer) n).const_mul _

/-- The polynomials `c_n (p)` of Section 7 (`genus1Count_explicit_1_to_4`,
    `genus1Count_explicit_5_to_11`, the term `- τ` left out at eleven), the leading coefficient
    first, at `n = 0, …, 11`. -/
def g1Rows : List (List ℚ) :=
  [ [], [1, 0], [1, 0, 0], [1, 0, 0, -1], [1, 0, -1, -3, 3], [1, 0, -5, -1, 15, -12],
    [1, 0, -15, 25, 19, -80, 60], [1, 0, -35, 125, -126, -155, 490, -360],
    [1, 0, -70, 399, -931, 735, 1210, -3444, 2520],
    [1, 0, -126, 1022, -3759, 7280, -5104, -9982, 27468, -20160],
    [1, 0, -210, 2274, -11655, 34944, -62140, 42126, 89124, -245664, 181440],
    [1, 0, -330, 4575, -30657, 124992, -336820, 584550, -406769, -865316, 2437776, -1814400] ]

/-- The polynomial part of the number of the curves of genus one with `n` marked points. -/
def g1Poly (p : ℚ) (n : ℕ) : ℚ := evalList (g1Rows.getD n []) p

theorem polyLE_g1Poly (n : ℕ) : PolyLE (fun p ↦ g1Poly p n) n := by
  refine (polyLE_evalList (g1Rows.getD n [])).mono ?_
  by_cases hn : n < 12
  · interval_cases n <;> decide
  · rw [List.getD_eq_default _ _ (by simpa [g1Rows] using hn)]
    simp

/-- The palindromes of genus one of the ΚΑΜΠΥΛΗ record, the leading coefficient first, at
    `n = 0, …, 11` legs (at eleven legs: the count plus `τ`). -/
def palOneRows : List (List ℚ) :=
  [ [], [1, 1], [1, 2, 1], [1, 5, 5, 1], [1, 12, 23, 12, 1], [1, 27, 102, 102, 27, 1],
    [1, 58, 421, 756, 421, 58, 1], [1, 121, 1612, 5077, 5077, 1612, 121, 1],
    [1, 248, 5802, 31072, 52402, 31072, 5802, 248, 1],
    [1, 503, 19925, 175036, 480097, 480097, 175036, 19925, 503, 1],
    [1, 1014, 66090, 920263, 3975949, 6349238, 3975949, 920263, 66090, 1014, 1],
    [1, 2037, 213677, 4577630, 30215924, 74269967, 74269967, 30215924, 4577630, 213677, 2037, 1] ]

/-- The palindrome of genus one at `n` legs. -/
def palOne (n : ℕ) : List ℚ := palOneRows.getD n []

theorem palOne_length (n : ℕ) : (palOne n).length - 1 ≤ n := by
  unfold palOne
  by_cases hn : n < 12
  · interval_cases n <;> decide
  · rw [List.getD_eq_default _ _ (by simpa [palOneRows] using hn)]
    simp

/-- The series of the stable graphs of genus one at the thirteen points `p = 0, …, 12`, with the
    polynomial parts of the counts, by the kernel. -/
theorem serComp_eval : ∀ k ∈ List.range 13,
    serComp (serF (g1Poly (k : ℚ)) (k : ℚ)) (uSer (k : ℚ)) =
      serOf fun n ↦ evalList (palOne n) k / n.factorial := by
  decide +kernel

/-- **GENUS ONE, THE POLYNOMIAL PART: THE SUM OVER THE STABLE GRAPHS IS THE PALINDROME.** With the
    polynomial parts of the counts of the curves, for `n ≤ 11` legs and every rational `p`. -/
theorem mbarOne_g1Poly (n : ℕ) (hn : n ≤ 11) (p : ℚ) :
    mbarOne (g1Poly p) p n = evalList (palOne n) p := by
  have hP : PolyLE (fun p ↦ mbarOne (g1Poly p) p n) n :=
    polyLE_mbarOne g1Poly (fun m _ ↦ polyLE_g1Poly m) n
  rw [← eval_polyOfList]
  refine hP.eq_of_eval (polyOfList (palOne n))
    ((natDegree_polyOfList _).trans (palOne_length n)) (fun j hj ↦ ?_) p
  have hj13 : j ∈ List.range 13 := by
    have := Finset.mem_range.mp hj
    exact List.mem_range.mpr (by omega)
  have hn12 : n < 12 := by omega
  rw [eval_polyOfList, mbarOne, serComp_eval j hj13, getD_serOf]
  simp only [hn12, ↓reduceIte]
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-! ### The cusp form enters once, with the coefficient minus one -/

theorem getD_serMul_zero (a b : List ℚ) : (serMul a b).getD 0 0 = a.getD 0 0 * b.getD 0 0 := by
  rw [serMul, getD_serOf]
  simp [List.range_succ]

theorem getD_serOne_zero : serOne.getD 0 0 = 1 := by
  rw [serOne, getD_serOf]
  simp

theorem list_sum_map_sub {ι : Type*} (l : List ι) (f g : ι → ℚ) :
    (l.map fun i ↦ f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem getD_serPow_zero (u : List ℚ) (h : u.getD 0 0 = 1) (j : ℕ) :
    (serPow u j).getD 0 0 = 1 := by
  induction j with
  | zero => exact getD_serOne_zero
  | succ j ih => rw [serPow, getD_serMul_zero, ih, h, one_mul]

theorem getD_zero_foldl_shift (l : List ℕ) (hl : ∀ j ∈ l, 2 ≤ j) (c : ℕ → ℚ)
    (S : ℕ → List ℚ) (acc : List ℚ) :
    (l.foldl (fun acc j ↦ serAdd acc (serSmul (c j) (serShift (j - 1) (S j)))) acc).getD 0 0 =
      acc.getD 0 0 := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))]
    have ha : 2 ≤ a := hl a List.mem_cons_self
    have h0 : ¬ (a - 1 ≤ 0) := by omega
    have h12 : (0 : ℕ) < 12 := by norm_num
    simp only [serAdd, serSmul, serShift, getD_serOf, h12, h0, ↓reduceIte, mul_zero, add_zero]

theorem uStep_getD_zero (p : ℚ) (u : List ℚ) : (uStep p u).getD 0 0 = 1 := by
  unfold uStep
  rw [getD_zero_foldl_shift _ (fun j hj ↦ (List.mem_range'_1.mp hj).1)]
  exact getD_serOne_zero

theorem uSer_getD_zero (p : ℚ) : (uSer p).getD 0 0 = 1 := by
  unfold uSer
  rw [show (11 : ℕ) = 10 + 1 from rfl, Function.iterate_succ_apply']
  exact uStep_getD_zero p _

theorem getD_serF_sub (c : ℕ → ℚ) (t p : ℚ) (j : ℕ) :
    (serF (fun m ↦ c m - if m = 11 then t else 0) p).getD j 0 =
      (serF c p).getD j 0 - if j = 11 then t / (Nat.factorial 11 : ℚ) else 0 := by
  by_cases hj : j < 12
  · simp only [serF, serAdd, serA1, getD_serOf, hj, ↓reduceIte]
    by_cases h0 : j = 0
    · subst h0
      simp
    · by_cases h11 : j = 11
      · subst h11
        simp only [h0, ↓reduceIte]
        ring
      · simp only [h0, h11, ↓reduceIte]
        ring
  · have h11 : j ≠ 11 := by omega
    simp only [serF, serAdd, getD_serOf, hj, ↓reduceIte, h11, sub_zero]

theorem sum_range_single_eleven (n : ℕ) (hn : n ≤ 11) (a : ℚ) (g : ℕ → ℚ) :
    ((List.range (n + 1)).map fun j ↦ (if j = 11 then a else 0) * g j).sum =
      if n = 11 then a * g 11 else 0 := by
  interval_cases n <;> simp [List.range_succ]

/-- **THE CUSP FORM ENTERS THE SUM OVER THE STABLE GRAPHS ONCE.** Lowering the count at eleven
    marked points by `t` lowers the sum at eleven legs by `t` and leaves the sums at fewer legs. -/
theorem mbarOne_sub (c : ℕ → ℚ) (t p : ℚ) (n : ℕ) (hn : n ≤ 11) :
    mbarOne (fun m ↦ c m - if m = 11 then t else 0) p n =
      mbarOne c p n - if n = 11 then t else 0 := by
  have hn12 : n < 12 := by omega
  have hsplit : ((List.range (n + 1)).map fun j ↦
      ((serF c p).getD j 0 - if j = 11 then t / (Nat.factorial 11 : ℚ) else 0) *
        (serPow (uSer p) j).getD (n - j) 0).sum =
      ((List.range (n + 1)).map fun j ↦
        (serF c p).getD j 0 * (serPow (uSer p) j).getD (n - j) 0).sum -
      ((List.range (n + 1)).map fun j ↦
        (if j = 11 then t / (Nat.factorial 11 : ℚ) else 0) *
          (serPow (uSer p) j).getD (n - j) 0).sum := by
    rw [← list_sum_map_sub]
    exact congrArg List.sum (List.map_congr_left fun j _ ↦ by ring)
  unfold mbarOne serComp
  simp only [getD_serOf, hn12, ↓reduceIte, getD_serF_sub]
  rw [hsplit, sum_range_single_eleven n hn]
  by_cases h11 : n = 11
  · subst h11
    simp only [↓reduceIte, Nat.sub_self]
    rw [getD_serPow_zero _ (uSer_getD_zero p)]
    have hf : (Nat.factorial 11 : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 11).ne'
    field_simp
  · simp only [h11, ↓reduceIte, sub_zero]

/-- The sum over the stable graphs reads the counts at one to eleven marked points only. -/
theorem mbarOne_congr {c c' : ℕ → ℚ} (h : ∀ m, 1 ≤ m → m ≤ 11 → c m = c' m) (p : ℚ) (n : ℕ) :
    mbarOne c p n = mbarOne c' p n := by
  have hA : serA1 c = serA1 c' := by
    unfold serA1 serOf
    refine List.map_congr_left fun m hm ↦ ?_
    have hm12 := List.mem_range.mp hm
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      rw [h m (by omega) (by omega)]
  unfold mbarOne serF
  rw [hA]

/-- The counts of Section 7 are their polynomial parts, less `τ` at eleven marked points. -/
theorem genus1Count_cast (p τ : ℤ) (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 11) :
    (genus1Count p τ n : ℚ) = g1Poly p n - if n = 11 then (τ : ℚ) else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := genus1Count_explicit_1_to_4 p τ
  obtain ⟨h5, h6, h7, h8, h9, h10, h11⟩ := genus1Count_explicit_5_to_11 p τ
  interval_cases n
  · rw [h1]
    norm_num [g1Poly, g1Rows, evalList]
  · rw [h2]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h3]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h4]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h5]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h6]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h7]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h8]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h9]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h10]
    norm_num [g1Poly, g1Rows, evalList]
    ring
  · rw [h11]
    norm_num [g1Poly, g1Rows, evalList]
    ring

/-- **THE SUM OVER THE STABLE GRAPHS OF GENUS ONE, FROM THE COUNTS OF SECTION 7.** For `n ≤ 11`
    legs it is the palindrome, less `τ` at eleven legs. -/
theorem mbarOne_genus1Count (p τ : ℤ) (n : ℕ) (hn : n ≤ 11) :
    mbarOne (fun m ↦ (genus1Count p τ m : ℚ)) p n =
      evalList (palOne n) p - if n = 11 then (τ : ℚ) else 0 := by
  rw [mbarOne_congr (c' := fun m ↦ g1Poly p m - if m = 11 then (τ : ℚ) else 0)
    (fun m h1 h11 ↦ genus1Count_cast p τ m h1 h11), mbarOne_sub _ _ _ n hn, mbarOne_g1Poly n hn]

/-- **The sum over the stable graphs of genus one with `n` legs over `ℤ/p`**: the vertices of
    genus one carry the numbers `genus1PairSum p m / (p - 1)` of the curves with `m` marked
    points, counted on the models of Section 7. -/
noncomputable def stableGraphSum (p : ℕ) [NeZero p] (n : ℕ) : ℚ :=
  mbarOne (fun m ↦ (genus1PairSum p m : ℚ) / ((p : ℚ) - 1)) p n

/-- **G6-d2, G6-d3: THE COMPACTIFIED COUNT AT EVERY PRIME `p ≥ 5`.** For `n ≤ 10` legs the sum over
    the stable graphs of genus one is the palindrome of the record; at eleven legs it is the
    palindrome less `τ(p)`. -/
theorem stableGraphSum_of_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : n ≤ 11) :
    stableGraphSum p n = evalList (palOne n) p - if n = 11 then (tauZ p : ℚ) else 0 := by
  have hp1 : ((p : ℚ) - 1) ≠ 0 := by
    have h : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
    linarith
  unfold stableGraphSum
  rw [mbarOne_congr (c' := fun m ↦ (genus1Count (p : ℤ) (tauZ p) m : ℚ)) (fun m h1 h11 ↦ by
    rw [genus1PairSum_eq p hp5 m h1 h11]
    push_cast
    field_simp)]
  exact_mod_cast mbarOne_genus1Count (p : ℤ) (tauZ p) n hn

/-- The polynomial of the compactified count at eleven legs: the palindrome with second
    coefficient `2037`. -/
noncomputable def genus1BarElevenPoly : ℤ[X] :=
  X ^ 11 + 2037 * X ^ 10 + 213677 * X ^ 9 + 4577630 * X ^ 8 + 30215924 * X ^ 7
    + 74269967 * X ^ 6 + 74269967 * X ^ 5 + 30215924 * X ^ 4 + 4577630 * X ^ 3
    + 213677 * X ^ 2 + 2037 * X + 1

theorem genus1BarElevenPoly_natDegree_le : genus1BarElevenPoly.natDegree ≤ 11 := by
  unfold genus1BarElevenPoly
  compute_degree

theorem evalList_palOne_eleven (z : ℤ) :
    evalList (palOne 11) z = ((genus1BarElevenPoly.eval z : ℤ) : ℚ) := by
  simp [palOne, palOneRows, evalList, genus1BarElevenPoly]
  ring

/-- **The number of the points of the compactified space of eleven-pointed curves of genus one
    over `ℤ/p`**, as a function of an integer: the sum over the stable graphs at a prime, zero
    elsewhere. -/
noncomputable def genus1BarEleven (z : ℤ) : ℤ :=
  if h : z.toNat.Prime then
    haveI : NeZero z.toNat := ⟨h.ne_zero⟩
    ⌊stableGraphSum z.toNat 11⌋
  else 0

/-- At a prime `p ≥ 5` the compactified count at eleven legs is the palindrome less `τ(p)`. -/
theorem genus1BarEleven_of_prime (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    genus1BarEleven (p : ℤ) = genus1BarElevenPoly.eval (p : ℤ) - tauZ p := by
  simp only [genus1BarEleven, Int.toNat_natCast, hp.out, ↓reduceDIte]
  rw [stableGraphSum_of_prime p hp5 11 le_rfl]
  simp only [↓reduceIte]
  rw [show ((p : ℚ)) = (((p : ℤ) : ℚ)) from (Int.cast_natCast p).symm, evalList_palOne_eleven,
    ← Int.cast_sub, Int.floor_intCast]

/-- **G6-d4: THE LAW OF 691 FOR THE COMPACTIFIED COUNT.** On every window of thirteen primes
    `≥ 5`, `691` divides the cleared twelfth divided difference of the number of the points of the
    compactified space of eleven-pointed curves of genus one. -/
theorem ramanujan_691_window_bar (x : Fin 13 → ℕ) (hx : ∀ i, (x i).Prime) (h5 : ∀ i, 5 ≤ x i) :
    (691 : ℤ) ∣ clearedDivDiff 11 genus1BarEleven (fun i ↦ (x i : ℤ)) := by
  have h := ramanujan_691_divides_clearedDivDiff_11 (fun z : ℤ ↦ tauZ z.toNat)
    genus1BarElevenPoly genus1BarElevenPoly_natDegree_le (fun i ↦ (x i : ℤ))
    (fun i ↦ by simpa using ramanujan_dvd_of_prime (hx i))
  rw [clearedDivDiff_congr 11 genus1BarEleven
    (fun z : ℤ ↦ genus1BarElevenPoly.eval z - tauZ z.toNat) (fun i ↦ (x i : ℤ)) (fun i ↦ by
      have : Fact (x i).Prime := ⟨hx i⟩
      simpa using genus1BarEleven_of_prime (x i) (h5 i))]
  exact h.2

/-- **G6-d4: NO POLYNOMIAL IS THE COMPACTIFIED COUNT AT ELEVEN LEGS.** -/
theorem genus1BarEleven_not_polynomial :
    ¬ ∃ R : ℝ[X], ∀ p : ℕ, p.Prime → 5 ≤ p → R.eval (p : ℝ) = (genus1BarEleven (p : ℤ) : ℝ) := by
  rintro ⟨R, hR⟩
  apply tauZ_not_polynomial_on_primes
  refine ⟨genus1BarElevenPoly.map (Int.castRingHom ℝ) - R, fun p hp hp5 ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.eval_sub, hR p hp hp5, genus1BarEleven_of_prime p hp5,
    Polynomial.eval_natCast_map, eq_intCast]
  push_cast
  ring

/-! ### The trees of Section 8 at unit weights are the sums of genus zero -/

theorem tree5_pointCount {K : Type*} [CommRing K] (q : K) :
    tree5 q (fun _ ↦ 1) = q ^ 2 + 5 * q + 1 := by
  simp only [tree5, allChan5, trees5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem tree6_pointCount {K : Type*} [CommRing K] (q : K) :
    tree6 q (fun _ ↦ 1) = q ^ 3 + 16 * q ^ 2 + 16 * q + 1 := by
  have l1 : pairs6.length = 15 := by decide
  have l2 : triples6.length = 10 := by decide
  simp only [tree6, mul_one, List.map_const', List.sum_replicate, nsmul_eq_mul, l1, l2,
    card_strata6_2, card_strata6_3]
  push_cast
  ring

theorem tree7_pointCount {K : Type*} [CommRing K] (q : K) :
    tree7 q (fun _ ↦ 1) = q ^ 4 + 42 * q ^ 3 + 127 * q ^ 2 + 42 * q + 1 := by
  have l1 : pairs7.length = 21 := by decide
  have l2 : triples7.length = 35 := by decide
  obtain ⟨-, l3, l4, l5, l6⟩ := card_strata7
  simp only [tree7, mul_one, List.map_const', List.sum_replicate, nsmul_eq_mul, l1, l2, l3, l4,
    l5, l6]
  push_cast
  ring

/-- **G6-d1: at five, six and seven points the series of the stable trees is the sum over the
    26, 236, 2752 strata of Section 8 at unit weights.** -/
theorem mbarZero_eq_tree (p : ℚ) :
    mbarZero p 5 = tree5 p (fun _ ↦ 1) ∧ mbarZero p 6 = tree6 p (fun _ ↦ 1) ∧
      mbarZero p 7 = tree7 p (fun _ ↦ 1) := by
  rw [mbarZero_eq 5 (by norm_num) (by norm_num), mbarZero_eq 6 (by norm_num) (by norm_num),
    mbarZero_eq 7 (by norm_num) (by norm_num), tree5_pointCount, tree6_pointCount,
    tree7_pointCount]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [palZero, palZeroRows, evalList] <;> ring

end StableGraphSums

end Aperanton.KampyleAdelicAmplitudes
