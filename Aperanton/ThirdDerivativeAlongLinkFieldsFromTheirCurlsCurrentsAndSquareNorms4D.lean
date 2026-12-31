/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
/-!
# The third derivative along link fields from their curls, their currents and their square norms

Namespace `Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `GroupField`, `covGrad`, `BoundTwo`, `BoundThree` (root 2688): a gauge-invariant
smooth function of the matrix fields on the links, a field of the group with its inverse
field, the covariant gradient of a site function, the local bounds of the orders two and three
at a link; `rightDers_append_tgt_sub_eq_brkDers`, `rightDers_cons_eq`, `brkDers` (root 2684):
the identity of the gauge invariance at every order and the change of the order of the
derivatives; `powNorm`, `siteTotal`, `gradPow`, `defectSum`, `belowWeight`,
`abs_rightDers_three_sum_le` (root 2697): the third derivative in the norms of the powers two
and four of the directions and of their increments; `exists_isLandau_sub`,
`norms_of_isLandau`, `linkNormSq_add_latticeGrad` (root 2764): the Landau gauge of a link
field and its norms.

## What it proves

1. `powNorm_le_of_sum_eq_zero`: A SITE FUNCTION OF MEAN ZERO on a torus is at most half of the
   sum of the sides times the sum of the norms of its four differences, in the norm of every
   power; `powNorm_four_le_of_sum_eq_zero`: with the sides between `n` and `Λ n` its
   fourth-power norm is at most `2 Λ + 3` times the sum of the square norms of the four
   differences.
2. `rightDers_append_eq_cons`, `rightDers_three_cycle_eq`: THE THIRD DERIVATIVE OF A
   GAUGE-INVARIANT FUNCTION WITH EACH OF THE THREE DIRECTIONS IN A GAUGE OF ITS OWN, at every
   field of the group: the third derivative along the directions less their covariant
   gradients, plus six second derivatives in which one direction is replaced by a bracket.
3. `abs_rightDers_two_sum_le`, `abs_brkDers_pair_le`: the second derivatives, with and without a
   bracket, in the norms of the powers two and four.
4. `exists_gauge_norms`: at a field near the unit a direction has a gauge in which its norms are
   those of the Landau gauge up to `δ c`, `c` its square norm, `δ` a multiple of the distance of the
   field from the unit in the sup norm and in the fourth-power norm.
5. `abs_rightDers_three_le_curl_current`: THE THIRD DERIVATIVE ALONG THREE LINK FIELDS FROM THREE
   SIZES OF EACH FIELD, `a` for its curls, `b` for its Maxwell current, `c` for its square norm
   (`FieldSizes`). The constant `B₃` of the third order multiplies the product of the three factors
   `8 c₃/n + 12 a₃ + δ c₃`,
   `W (4 a₁/n + 24 b₁ + 32 δ c₁) + d (8 c₁/n + 12 a₁ + δ c₁)` and
   `W (4 a₂ + 32 δ c₂) + 3 d c₂`; the constant `B₂` of the second order multiplies `c₁ c₂ c₃`.
6. `abs_rightDers_three_le_contract`: THE CONTRACTION OF THE THIRD ORDER: three directions with the
   curls of the size `A`, the Maxwell currents of the size `A q` and the square norms of the size
   `A / q` on a torus with sides at least `1 / q`: the third derivative is at most
   `3045 (W + 1)² A³ q B₃ + K (A / q)³ B₂`, `W` the first moment of the weight, `K` a number of the
   weight and of the ratio `Λ` of the sides.

## The row

Root 2697 bounds the third derivative by the increments of the directions, in the norms of the
powers two and four; a direction that is a gradient has large increments, and the third derivative
along it is given back by the second order (roots 2684, 2688). This module takes the gradient off
each direction first, so that its increments are read from its curls and its Maxwell current, the
two quantities that contract along a chain of block steps.

## The constants at the values the hypotheses force

For the lifts of `m` block steps `q = 2^(-m)` and the finest torus has sides at least `2^m`.
For the weight `w z = (1 + |z|)^(-6)` the first moment `W` is a number of the order ten and
the sum of `belowWeight` is finite, for tori of every size. IT IS COMPARED WITH one half:
`3045 (W + 1)² A³ q` is below one half for `m` above a number of `A` and `W`, chosen once for
every level; the hypotheses then ask `r (4 Λ + 6) ≤ q²/256` and `r₄ (4 Λ + 6) ≤ q²/64` of the
field, and `d ≤ q` of its defect: a radius about the unit that is free of the sharpness.

## The controls

Three gradients at the unit field: `a = b = 0`, `δ = 0`, and the first product is `8 c₃/n` times two
factors with `d`, the far side of the torus alone: the third derivative is of the second order, as
`rightDers_append_latticeGrad4D` of root 2684 states it. A constant link field: the same, with the
norm over the side. `B₂ = B₃ = 0`: the third derivative is zero.

## The field it works towards

The member of the order three of the class of a level at the next level: with the lifts of `m`
block steps of the exact tower of three coarse directions it is the inequality
`C₃' ≤ C 2^(-m) C₃ + C(m) C₂` (the plan page of the wall, section 24.82, point 2), for the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`centredNorm_le_half_sides`; `powNorm_le_of_sum_eq_zero`; `powNorm_four_le_of_sum_eq_zero`;
`sum_shiftDiffNorm_two_le`; `powNorm_four_le_two`; `powNorm_siteTotal_add_le`; `gradPow_add_le`;
`gradPow_le_siteTotal`; `powNorm_four_tgtField_le`; `rightDers_append_eq_cons`; `brkDers_pair`;
`rightDers_three_cycle_eq`; `abs_rightDers_two_sum_le`; `powNorm_two_brk_le`; `abs_brkDers_pair_le`;
`carriedDefect`; `sub_covGrad_eq`; `siteTotal_carriedDefect_le`; `powNorm_carriedDefect_le`;
`FieldSizes`; `exists_landau_gauge_norms`; `siteTotal_isometry`; `gradPow_isometry`;
`exists_gauge_norms`; `prod_three_le_prod_three`; `abs_rightDers_three_le_curl_current`;
`abs_rightDers_three_le_contract`.

## The domain of the statements

Every four-dimensional torus with sides between `n > 0` and `Λ n`; every complete real normed
algebra for the values, every gauge-invariant smooth function, every field of the group in the
sense of `GroupField`; directions with values in the space `T₀` through an isometry from a
finite-dimensional inner product space; every weight `w ≥ 0` of the displacements.
-/

set_option autoImplicit false

namespace Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
  (abs_centredCoord_le_half)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (coordStep)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D

open scoped BigOperators

/-! ## Section 1. A site function of mean zero from its gradient -/

section MeanZero

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]

/-- The centred norm of a displacement is at most half of the sum of the sides. -/
theorem centredNorm_le_half_sides (z : Site4D N) : centredNorm z ≤ (∑ μ, (N μ : ℝ)) / 2 := by
  unfold centredNorm
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun μ _ ↦ abs_centredCoord_le_half (z μ)

/-- **A SITE FUNCTION OF MEAN ZERO FROM ITS DIFFERENCES**, in the norm of every power: at most half
    of the sum of the sides times the sum of the norms of the four differences. -/
theorem powNorm_le_of_sum_eq_zero [NormedSpace ℝ E] {p : ℕ} (hp : 1 ≤ p) {φ : Site4D N → E}
    (h0 : ∑ x, φ x = 0) :
    powNorm p (fun x ↦ ‖φ x‖) ≤
      (∑ μ, (N μ : ℝ)) / 2 * ∑ μ, shiftDiffNorm p φ (coordStep μ) := by
  have hV0 : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS0 : 0 ≤ ∑ μ, shiftDiffNorm p φ (coordStep μ) :=
    Finset.sum_nonneg fun μ _ ↦ shiftDiffNorm_nonneg p φ _
  have h1 : ∀ x, (Fintype.card (Site4D N) : ℝ) * ‖φ x‖ ≤ ∑ z, ‖φ (x + z) - φ x‖ := by
    intro x
    have h2 : ∑ z, φ (x + z) = 0 := (Equiv.sum_comp (Equiv.addLeft x) φ).trans h0
    have h3 : ∑ z : Site4D N, (φ (x + z) - φ x) =
        -((Fintype.card (Site4D N) : ℝ) • φ x) := by
      rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ, zero_sub,
        Nat.cast_smul_eq_nsmul]
    have h4 : ‖∑ z : Site4D N, (φ (x + z) - φ x)‖ =
        (Fintype.card (Site4D N) : ℝ) * ‖φ x‖ := by
      rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg hV0.le]
    rw [← h4]
    exact norm_sum_le _ _
  have h6 : ∀ z : Site4D N, powNorm p (fun x ↦ ‖φ (x + z) - φ x‖) ≤
      (∑ μ, (N μ : ℝ)) / 2 * ∑ μ, shiftDiffNorm p φ (coordStep μ) := fun z ↦
    (shiftDiffNorm_le hp φ z).trans
      (mul_le_mul_of_nonneg_right (centredNorm_le_half_sides z) hS0)
  have h5 : (Fintype.card (Site4D N) : ℝ) * powNorm p (fun x ↦ ‖φ x‖) ≤
      (Fintype.card (Site4D N) : ℝ) *
        ((∑ μ, (N μ : ℝ)) / 2 * ∑ μ, shiftDiffNorm p φ (coordStep μ)) := by
    rw [← powNorm_const_mul hp hV0.le]
    refine (powNorm_le_of_le p (fun x ↦ mul_nonneg hV0.le (norm_nonneg _)) h1).trans ?_
    refine (powNorm_sum_le hp Finset.univ fun z x ↦ ‖φ (x + z) - φ x‖).trans ?_
    refine (Finset.sum_le_sum fun z _ ↦ h6 z).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left h5 hV0

/-- **THE FOURTH-POWER NORM OF A SITE FUNCTION OF MEAN ZERO** on a torus with the sides between `n`
    and `Λ n`: at most `2 Λ + 3` times the sum of the square norms of its four differences. -/
theorem powNorm_four_le_of_sum_eq_zero [NormedSpace ℝ E] {n Λ : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) {φ : Site4D N → E}
    (h0 : ∑ x, φ x = 0) :
    powNorm 4 (fun x ↦ ‖φ x‖) ≤ (2 * Λ + 3) * ∑ μ, shiftDiffNorm 2 φ (coordStep μ) := by
  have h1 := powNorm_four_norm_le hn hN φ
  have h2 := powNorm_le_of_sum_eq_zero (p := 2) (by norm_num) h0
  have hS0 : 0 ≤ ∑ μ, shiftDiffNorm 2 φ (coordStep μ) :=
    Finset.sum_nonneg fun μ _ ↦ shiftDiffNorm_nonneg 2 φ _
  have h3 : (∑ μ, (N μ : ℝ)) / 2 ≤ 2 * Λ * n := by
    have h4 : ∑ μ, (N μ : ℝ) ≤ ∑ _μ : Fin 4, Λ * n := Finset.sum_le_sum fun μ _ ↦ hΛ μ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  have h5 : powNorm 2 (fun x ↦ ‖φ x‖) / n ≤
      2 * Λ * ∑ μ, shiftDiffNorm 2 φ (coordStep μ) := by
    rw [div_le_iff₀ hn]
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 hS0).trans (le_of_eq ?_))
    ring
  refine h1.trans ?_
  linarith

/-- The square norms of the four differences of a site function add up to at most twice the norm
    of its gradient. -/
theorem sum_shiftDiffNorm_two_le (φ : Site4D N → E) :
    ∑ μ, shiftDiffNorm 2 φ (coordStep μ) ≤ 2 * √(linkNormSq (latticeGrad4D φ)) := by
  have h1 : ∀ μ : Fin 4, shiftDiffNorm 2 φ (coordStep μ) =
      √(∑ x : Site4D N, ‖latticeGrad4D φ (x, μ)‖ ^ 2) := by
    intro μ
    unfold shiftDiffNorm
    rw [powNorm_two, coordStep_eq_unitSite]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [← shiftSite4D_eq_add_unitSite]
    rfl
  have h2 : linkNormSq (latticeGrad4D φ) =
      ∑ μ : Fin 4, ∑ x : Site4D N, ‖latticeGrad4D φ (x, μ)‖ ^ 2 := by
    unfold linkNormSq
    exact Fintype.sum_prod_type_right _
  rw [h2]
  simp only [h1]
  refine sum_sqrt_le_sqrt (by norm_num) (le_of_eq ?_) fun μ ↦
    Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  rw [Fintype.card_fin]
  norm_num

end MeanZero

/-! ## Section 2. The norms of a sum, of a field without its differences, of the power four -/

section Norms

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]

/-- The norm of the power four is at most the norm of the power two. -/
theorem powNorm_four_le_two {X : Type*} [Fintype X] (f : X → ℝ) :
    powNorm 4 f ≤ powNorm 2 f := by
  rw [powNorm_two, powNorm_four]
  have h0 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have h1 : ∑ x, f x ^ 4 ≤ (∑ x, f x ^ 2) ^ 2 := by
    have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset X))
      (f := fun x ↦ f x ^ 2) fun x _ ↦ sq_nonneg _
    have e : ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 := fun x ↦ by ring
    simp only [e] at h2
    exact h2
  have h3 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq h0] at h3
  exact Real.sqrt_le_sqrt h3

theorem powNorm_siteTotal_add_le {p : ℕ} (hp : 1 ≤ p) (Y Z : Link4D N → E) :
    powNorm p (siteTotal (Y + Z)) ≤ powNorm p (siteTotal Y) + powNorm p (siteTotal Z) := by
  refine (powNorm_le_of_le p (siteTotal_nonneg _) fun x ↦ ?_).trans
    (powNorm_add_le hp (siteTotal Y) (siteTotal Z))
  unfold siteTotal
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ ↦ norm_add_le _ _

theorem gradPow_add_le {p : ℕ} (hp : 1 ≤ p) (Y Z : Link4D N → E) :
    gradPow p (Y + Z) ≤ gradPow p Y + gradPow p Z := by
  unfold gradPow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  refine (powNorm_le_of_le p (fun x ↦ norm_nonneg _) fun x ↦ ?_).trans
    (powNorm_add_le hp (fun x ↦ ‖Y (x + coordStep μ, ν) - Y (x, ν)‖)
      fun x ↦ ‖Z (x + coordStep μ, ν) - Z (x, ν)‖)
  change ‖Y (x + coordStep μ, ν) + Z (x + coordStep μ, ν) - (Y (x, ν) + Z (x, ν))‖ ≤ _
  rw [add_sub_add_comm]
  exact norm_add_le _ _

/-- The norm of the increments is at most `32` times the norm of the sizes at the sites. -/
theorem gradPow_le_siteTotal {p : ℕ} (hp : 1 ≤ p) (Y : Link4D N → E) :
    gradPow p Y ≤ 32 * powNorm p (siteTotal Y) := by
  have h1 : ∀ ν μ : Fin 4, shiftDiffNorm p (fun x ↦ Y (x, ν)) (coordStep μ) ≤
      2 * powNorm p (siteTotal Y) := by
    intro ν μ
    refine (powNorm_le_of_le p (fun x ↦ norm_nonneg _) fun x ↦ ?_).trans
      ((powNorm_add_le hp (fun x ↦ siteTotal Y (x + coordStep μ)) (siteTotal Y)).trans
        (le_of_eq ?_))
    · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact norm_le_siteTotal Y (x + coordStep μ) ν
      · exact norm_le_siteTotal Y x ν
    · rw [powNorm_shift, two_mul]
  unfold gradPow
  refine (Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun μ _ ↦ h1 ν μ).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The values of a site function at the targets, in the norm of the power four. -/
theorem powNorm_four_tgtField_le {M : Type*} [NormedRing M] (φ : Site4D N → M) :
    powNorm 4 (siteTotal (tgtField φ)) ≤ 4 * powNorm 4 fun x ↦ ‖φ x‖ := by
  refine (powNorm_sum_le (by norm_num) Finset.univ
    fun (ν : Fin 4) x ↦ ‖tgtField φ (x, ν)‖).trans ?_
  have h1 : ∀ ν : Fin 4, powNorm 4 (fun x ↦ ‖tgtField φ (x, ν)‖) =
      powNorm 4 fun x ↦ ‖φ x‖ := by
    intro ν
    have h2 : (fun x : Site4D N ↦ ‖tgtField φ (x, ν)‖) = fun x ↦ ‖φ (x + unitSite ν)‖ := by
      funext x
      change ‖φ (shiftSite4D x ν)‖ = _
      rw [shiftSite4D_eq_add_unitSite]
    rw [h2]
    exact powNorm_shift 4 (fun x ↦ ‖φ x‖) (unitSite ν)
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_refl _

end Norms

/-! ## Section 3. The gauge of the three directions of a third derivative -/

section Identity

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [CompleteSpace M]

/-- **THE LAST DIRECTION OF A LIST CARRIED TO THE FRONT IN A GAUGE**, for a gauge-invariant
    function at a field `U` of the group: the iterated derivative with `Y` applied first is the
    one with `Y` less the covariant gradient of `φ` applied last, plus the sum over the other
    directions of the derivatives in which the direction is replaced by its bracket with
    `φ (target) - Y`. -/
theorem rightDers_append_eq_cons {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ : Site4D N → M} (hφ : ∀ x, φ x ∈ T₀) (l : List (Link4D N → M))
    (hl : ∀ W ∈ l, ∀ e, W e ∈ T₀) (Y : Link4D N → M) :
    rightDers (l ++ [Y]) F U =
      rightDers ((Y - covGrad U U' φ) :: l) F U + brkDers (tgtField φ - Y) l F U := by
  have h1 : rightDers (l ++ [covGrad U U' φ]) F U = brkDers (carriedField U U' φ) l F U :=
    rightDers_append_tgt_sub_eq_brkDers hF.smooth hF.move hF.inv hφ hU.mem
      (srcField_mul_eq hU φ) l hl
  have h2 : rightDers ((Y - covGrad U U' φ) :: l) F U =
      rightDers (l ++ [Y - covGrad U U' φ]) F U + brkDers (Y - covGrad U U' φ) l F U :=
    congrFun (rightDers_cons_eq hF.smooth (Y - covGrad U U' φ) l) U
  have h3 : rightDers (l ++ [Y - covGrad U U' φ]) F U =
      rightDers (l ++ [Y]) F U - rightDers (l ++ [covGrad U U' φ]) F U := by
    have e : rightDer (Y - covGrad U U' φ) F =
        fun V ↦ rightDer Y F V - rightDer (covGrad U U' φ) F V :=
      funext fun V ↦ rightDer_sub_dir Y (covGrad U U' φ) F V
    have h := congrFun (rightDers_sub_fun (contDiff_rightDer hF.smooth Y)
      (contDiff_rightDer hF.smooth (covGrad U U' φ)) l) U
    rw [← e] at h
    have a1 : ∀ W : Link4D N → M, rightDers (l ++ [W]) F U = rightDers l (rightDer W F) U :=
      fun W ↦ congrFun (rightDers_append l [W] F) U
    rw [a1, a1, a1]
    exact h
  have h4 : brkDers (tgtField φ - Y) l F U =
      brkDers (carriedField U U' φ) l F U - brkDers (Y - covGrad U U' φ) l F U := by
    have e : tgtField φ - Y = carriedField U U' φ - (Y - covGrad U U' φ) := by
      unfold covGrad
      abel
    rw [e, brkDers_sub_dir hF.smooth]
  rw [h2, h4]
  linarith

omit [CompleteSpace M] in
theorem brkDers_pair (c A B : Link4D N → M) (F : (Link4D N → M) → ℝ) (U : Link4D N → M) :
    brkDers c [A, B] F U = rightDers [brk c A, B] F U + rightDers [A, brk c B] F U := by
  rw [brkDers_cons, brkDers_singleton]
  rfl

/-- **THE THIRD DERIVATIVE WITH THE THREE DIRECTIONS IN GAUGES**: the third derivative along the
    three directions less their covariant gradients, plus six second derivatives in which one
    direction is replaced by a bracket. -/
theorem rightDers_three_cycle_eq {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U')
    {φ₁ φ₂ φ₃ : Site4D N → M} (hφ₁ : ∀ x, φ₁ x ∈ T₀) (hφ₂ : ∀ x, φ₂ x ∈ T₀)
    (hφ₃ : ∀ x, φ₃ x ∈ T₀) {Y₁ Y₂ Y₃ : Link4D N → M} (hY₁ : ∀ e, Y₁ e ∈ T₀)
    (hY₂ : ∀ e, Y₂ e ∈ T₀) (hY₃ : ∀ e, Y₃ e ∈ T₀) :
    rightDers [Y₃, Y₁, Y₂] F U =
      rightDers [Y₃ - covGrad U U' φ₃, Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂] F U +
        (brkDers (tgtField φ₃ - Y₃) [Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂] F U +
          brkDers (tgtField φ₁ - Y₁) [Y₂ - covGrad U U' φ₂, Y₃] F U +
          brkDers (tgtField φ₂ - Y₂) [Y₃, Y₁] F U) := by
  have m : ∀ {P Q : Link4D N → M}, (∀ e, P e ∈ T₀) → (∀ e, Q e ∈ T₀) →
      ∀ W ∈ [P, Q], ∀ e, W e ∈ T₀ := fun {P Q} hP hQ W hW ↦ by
    rcases List.mem_cons.mp hW with h | h
    · rw [h]
      exact hP
    · rw [List.mem_singleton.mp h]
      exact hQ
  have hZ₁ := sub_covGrad_mem hU hφ₁ hY₁
  have hZ₂ := sub_covGrad_mem hU hφ₂ hY₂
  have c1 : rightDers [Y₃, Y₁, Y₂] F U = rightDers [Y₂ - covGrad U U' φ₂, Y₃, Y₁] F U +
      brkDers (tgtField φ₂ - Y₂) [Y₃, Y₁] F U :=
    rightDers_append_eq_cons hF hU hφ₂ [Y₃, Y₁] (m hY₃ hY₁) Y₂
  have c2 : rightDers [Y₂ - covGrad U U' φ₂, Y₃, Y₁] F U =
      rightDers [Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂, Y₃] F U +
        brkDers (tgtField φ₁ - Y₁) [Y₂ - covGrad U U' φ₂, Y₃] F U :=
    rightDers_append_eq_cons hF hU hφ₁ [Y₂ - covGrad U U' φ₂, Y₃] (m hZ₂ hY₃) Y₁
  have c3 : rightDers [Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂, Y₃] F U =
      rightDers [Y₃ - covGrad U U' φ₃, Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂] F U +
        brkDers (tgtField φ₃ - Y₃) [Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂] F U :=
    rightDers_append_eq_cons hF hU hφ₃ [Y₁ - covGrad U U' φ₁, Y₂ - covGrad U U' φ₂]
      (m hZ₁ hZ₂) Y₃
  linarith

end Identity

/-! ## Section 4. The second derivatives in the square norms -/

section Second

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **THE SECOND DERIVATIVE ALONG TWO LINK FIELDS IN THE SQUARE NORMS**, from the local bound with
    the weight `B₂ w` at the links: at most `B₂` times the sum of the weight times the square
    norms of the two directions. -/
theorem abs_rightDers_two_sum_le {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {U : Link4D N → M} {T₀ : Submodule ℝ M} {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {B₂ : ℝ}
    (hB₂ : 0 ≤ B₂) (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    {A B : Link4D N → M} (hA : ∀ e, A e ∈ T₀) (hB : ∀ e, B e ∈ T₀) :
    |rightDers [A, B] F U| ≤
      B₂ * (∑ z, w z) * (powNorm 2 (siteTotal A) * powNorm 2 (siteTotal B)) := by
  have h1 : ∀ e₀ : Link4D N, |rightDers [atLink e₀ (A e₀), B] F U| ≤
      ‖A e₀‖ * (B₂ * ∑ z, w z * siteTotal B (e₀.1 + z)) := by
    intro e₀
    refine (hb2 e₀ (A e₀) (hA e₀) B hB).trans
      (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
    unfold sumTwo
    refine (sum_links_from e₀.1 fun e ↦ B₂ * w (e.1 - e₀.1) * ‖B e‖).trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h2 : ∀ ν : Fin 4, B₂ * w (e₀.1 + z - e₀.1) * ‖B (e₀.1 + z, ν)‖ =
        B₂ * w z * ‖B (e₀.1 + z, ν)‖ := fun ν ↦ by rw [add_sub_cancel_left]
    refine (Finset.sum_congr rfl fun ν _ ↦ h2 ν).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    rfl
  have h3 : rightDers [A, B] F U = ∑ e₀, rightDers [atLink e₀ (A e₀), B] F U :=
    congrFun (rightDers_expand hF [] [B] A) U
  have h4 : |rightDers [A, B] F U| ≤
      ∑ x, siteTotal A x * (B₂ * ∑ z, w z * siteTotal B (x + z)) := by
    rw [h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun e₀ _ ↦ h1 e₀).trans (le_of_eq ?_))
    exact sum_links_norm_mul A fun x ↦ B₂ * ∑ z, w z * siteTotal B (x + z)
  have h5 : powNorm 2 (fun x ↦ ∑ z, w z * siteTotal B (x + z)) ≤
      (∑ z, w z) * powNorm 2 (siteTotal B) := by
    refine (powNorm_sum_le (by norm_num) Finset.univ
      fun z x ↦ w z * siteTotal B (x + z)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ ↦ le_of_eq ?_
    rw [powNorm_const_mul (by norm_num) (hw z) fun x ↦ siteTotal B (x + z), powNorm_shift]
  refine h4.trans ((sum_two_le_powNorm _ _).trans ?_)
  rw [powNorm_const_mul (by norm_num) hB₂ fun x ↦ ∑ z, w z * siteTotal B (x + z)]
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hB₂ (powNorm_nonneg 2 (siteTotal A)))
  linarith

omit [NormedAlgebra ℝ M] in
/-- **The bracket of two link fields in the square norm.** -/
theorem powNorm_two_brk_le (c A : Link4D N → M) :
    powNorm 2 (siteTotal (brk c A)) ≤
      2 * (powNorm 4 (siteTotal c) * powNorm 4 (siteTotal A)) := by
  have h1 : ∀ x, siteTotal (brk c A) x ≤ 2 * (siteTotal c x * siteTotal A x) := by
    intro x
    have h2 : ∀ μ : Fin 4, ‖brk c A (x, μ)‖ ≤ 2 * (‖c (x, μ)‖ * siteTotal A x) := fun μ ↦
      (norm_brk_link_le c A (x, μ)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_le_siteTotal A x μ) (norm_nonneg _)) zero_le_two)
    refine (Finset.sum_le_sum fun μ _ ↦ h2 μ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  refine (powNorm_le_of_le 2 (siteTotal_nonneg _) h1).trans ?_
  rw [powNorm_const_mul (by norm_num) zero_le_two fun x ↦ siteTotal c x * siteTotal A x]
  exact mul_le_mul_of_nonneg_left (powNorm_two_mul_le _ _) zero_le_two

/-- **The two second derivatives with a bracket**, in the norms of the powers two and four. -/
theorem abs_brkDers_pair_le {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hF : GaugeFun F S₀ T₀) {U : Link4D N → M} {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {B₂ : ℝ}
    (hB₂ : 0 ≤ B₂) (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    {c A B : Link4D N → M} (hc : ∀ e, c e ∈ T₀) (hA : ∀ e, A e ∈ T₀) (hB : ∀ e, B e ∈ T₀) :
    |brkDers c [A, B] F U| ≤ 4 * (B₂ * (∑ z, w z)) *
      (powNorm 4 (siteTotal c) * (powNorm 2 (siteTotal A) * powNorm 2 (siteTotal B))) := by
  have hW : 0 ≤ B₂ * ∑ z, w z := mul_nonneg hB₂ (Finset.sum_nonneg fun z _ ↦ hw z)
  have hcA : ∀ e, brk c A e ∈ T₀ := fun e ↦ hF.brk_mem _ (hc e) _ (hA e)
  have hcB : ∀ e, brk c B e ∈ T₀ := fun e ↦ hF.brk_mem _ (hc e) _ (hB e)
  have h1 := abs_rightDers_two_sum_le hF.smooth hw hB₂ hb2 hcA hB
  have h2 := abs_rightDers_two_sum_le hF.smooth hw hB₂ hb2 hA hcB
  have nc := powNorm_nonneg 4 (siteTotal c)
  have nA := powNorm_nonneg 2 (siteTotal A)
  have nB := powNorm_nonneg 2 (siteTotal B)
  have h3 : powNorm 2 (siteTotal (brk c A)) ≤
      2 * (powNorm 4 (siteTotal c) * powNorm 2 (siteTotal A)) :=
    (powNorm_two_brk_le c A).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (powNorm_four_le_two _) nc) zero_le_two)
  have h4 : powNorm 2 (siteTotal (brk c B)) ≤
      2 * (powNorm 4 (siteTotal c) * powNorm 2 (siteTotal B)) :=
    (powNorm_two_brk_le c B).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (powNorm_four_le_two _) nc) zero_le_two)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 nB) hW
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 nA) hW
  rw [brkDers_pair]
  refine (abs_add_le _ _).trans ?_
  linarith

end Second

/-! ## Section 5. The covariant gradient against the gradient -/

section Carried

variable {N : Fin 4 → ℕ} {M : Type*} [NormedRing M]

/-- What the transport through the links leaves of a site function at the sources. -/
def carriedDefect (U U' : Link4D N → M) (φ : Site4D N → M) : Link4D N → M :=
  fun e ↦ U' e * φ e.1 * U e - φ e.1

theorem sub_covGrad_eq (U U' : Link4D N → M) (φ : Site4D N → M) (Y : Link4D N → M) :
    Y - covGrad U U' φ = Y - latticeGrad4D φ + carriedDefect U U' φ := by
  funext e
  change Y e - (φ (shiftSite4D e.1 e.2) - U' e * φ e.1 * U e) =
    Y e - (φ (shiftSite4D e.1 e.2) - φ e.1) + (U' e * φ e.1 * U e - φ e.1)
  abel

theorem siteTotal_carriedDefect_le [NormedAlgebra ℝ M] {S₀ : Set M} {T₀ : Submodule ℝ M}
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') {ρ : Link4D N → ℝ}
    (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) (φ : Site4D N → M) (x : Site4D N) :
    siteTotal (carriedDefect U U' φ) x ≤ 2 * ((∑ ν, ρ (x, ν)) * ‖φ x‖) := by
  have h1 : ∀ ν : Fin 4, ‖carriedDefect U U' φ (x, ν)‖ ≤ 2 * (ρ (x, ν) * ‖φ x‖) := fun ν ↦ by
    have h2 := norm_sub_conj_le hU (x, ν) (φ x)
    have h3 := mul_le_mul_of_nonneg_right (hρ (x, ν)) (norm_nonneg (φ x))
    change ‖U' (x, ν) * φ x * U (x, ν) - φ x‖ ≤ _
    rw [norm_sub_rev]
    linarith
  refine (Finset.sum_le_sum fun ν _ ↦ h1 ν).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **THE TRANSPORT DEFECT OF A SITE FUNCTION** in the powers two and four: the fourth-power norm
    of the distances from the unit, and their largest value, times the fourth-power norm of the
    function. -/
theorem powNorm_carriedDefect_le [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] {S₀ : Set M}
    {T₀ : Submodule ℝ M} {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') {ρ : Link4D N → ℝ}
    (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) {r r₄ : ℝ} (hr : ∀ e, ρ e ≤ r)
    (hr₄ : powNorm 4 (fun x ↦ ∑ ν, ρ (x, ν)) ≤ r₄) (φ : Site4D N → M) :
    powNorm 2 (siteTotal (carriedDefect U U' φ)) ≤ 2 * (r₄ * powNorm 4 fun x ↦ ‖φ x‖) ∧
      powNorm 4 (siteTotal (carriedDefect U U' φ)) ≤ 8 * (r * powNorm 4 fun x ↦ ‖φ x‖) := by
  have hρ0 : ∀ e, 0 ≤ ρ e := fun e ↦ (norm_nonneg _).trans (hρ e)
  have hr0 : 0 ≤ r := (hρ0 (0, 0)).trans (hr (0, 0))
  have h1 := siteTotal_carriedDefect_le hU hρ φ
  refine ⟨?_, ?_⟩
  · refine (powNorm_le_of_le 2 (siteTotal_nonneg _) h1).trans ?_
    rw [powNorm_const_mul (by norm_num) zero_le_two fun x ↦ (∑ ν, ρ (x, ν)) * ‖φ x‖]
    refine mul_le_mul_of_nonneg_left ((powNorm_two_mul_le _ _).trans ?_) zero_le_two
    exact mul_le_mul_of_nonneg_right hr₄ (powNorm_nonneg 4 _)
  · have h2 : ∀ x, siteTotal (carriedDefect U U' φ) x ≤ 8 * r * ‖φ x‖ := by
      intro x
      have h3 : ∑ ν : Fin 4, ρ (x, ν) ≤ 4 * r := by
        refine (Finset.sum_le_sum fun ν _ ↦ hr (x, ν)).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (φ x))
      have h5 := h1 x
      linarith
    refine (powNorm_le_of_le 4 (siteTotal_nonneg _) h2).trans (le_of_eq ?_)
    rw [powNorm_const_mul (by norm_num) (mul_nonneg (by norm_num) hr0) fun x ↦ ‖φ x‖]
    ring

end Carried

/-! ## Section 6. The norms of a direction in its Landau gauge, and the third derivative -/

section Final

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- **The three sizes of a link field**: `a` for its curls, `b` for its Maxwell current, `c` for
    its square norm. -/
structure FieldSizes (Y : Link4D N → E) (a b c : ℝ) : Prop where
  curl_nonneg : 0 ≤ a
  cur_nonneg : 0 ≤ b
  size_nonneg : 0 ≤ c
  curl : coarseCurlForm Y ≤ a ^ 2
  cur : linkNormSq (maxwellCur Y) ≤ b ^ 2
  size : linkNormSq Y ≤ c ^ 2

/-- **A LINK FIELD IN THE LANDAU GAUGE WITH A GAUGE FUNCTION OF MEAN ZERO**: on a torus with the
    sides between `n` and `Λ n` the gauge function has the fourth-power norm at most `(4 Λ + 6) c`,
    and the four norms of the field in that gauge are read off its three sizes. -/
theorem exists_landau_gauge_norms [FiniteDimensional ℝ E] {n Λ : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) {Y : Link4D N → E} {a b c : ℝ}
    (hY : FieldSizes Y a b c) :
    ∃ φ : Site4D N → E, powNorm 4 (fun x ↦ ‖φ x‖) ≤ (4 * Λ + 6) * c ∧
      powNorm 2 (siteTotal (Y - latticeGrad4D φ)) ≤ 2 * c ∧
      powNorm 4 (siteTotal (Y - latticeGrad4D φ)) ≤ 8 * c / n + 12 * a ∧
      gradPow 2 (Y - latticeGrad4D φ) ≤ 4 * a ∧
      gradPow 4 (Y - latticeGrad4D φ) ≤ 4 * a / n + 24 * b := by
  obtain ⟨ψ, hψ⟩ := exists_isLandau_sub Y
  have hV0 : (Fintype.card (Site4D N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨φ, hgrad, h0⟩ : ∃ φ : Site4D N → E, latticeGrad4D φ = latticeGrad4D ψ ∧
      ∑ x, φ x = 0 := by
    refine ⟨fun x ↦ ψ x - (Fintype.card (Site4D N) : ℝ)⁻¹ • ∑ y, ψ y, ?_, ?_⟩
    · funext e
      change ψ (shiftSite4D e.1 e.2) - _ - (ψ e.1 - _) = ψ (shiftSite4D e.1 e.2) - ψ e.1
      abel
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hV0, one_smul, sub_self]
  rw [← hgrad] at hψ
  have hsum : linkNormSq Y =
      linkNormSq (Y - latticeGrad4D φ) + linkNormSq (latticeGrad4D φ) := by
    rw [← linkNormSq_add_latticeGrad hψ φ, sub_add_cancel]
  have n1 : 0 ≤ linkNormSq (Y - latticeGrad4D φ) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have n2 : 0 ≤ linkNormSq (latticeGrad4D φ) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsize := hY.size
  have r1 : √(linkNormSq (Y - latticeGrad4D φ)) ≤ c :=
    Real.sqrt_le_iff.mpr ⟨hY.size_nonneg, by linarith⟩
  have r2 : √(linkNormSq (latticeGrad4D φ)) ≤ c :=
    Real.sqrt_le_iff.mpr ⟨hY.size_nonneg, by linarith⟩
  have r3 : √(coarseCurlForm (Y - latticeGrad4D φ)) ≤ a := by
    rw [coarseCurlForm_sub_latticeGrad]
    exact Real.sqrt_le_iff.mpr ⟨hY.curl_nonneg, hY.curl⟩
  have r4 : √(linkNormSq (maxwellCur (Y - latticeGrad4D φ))) ≤ b := by
    rw [maxwellCur_sub_latticeGrad]
    exact Real.sqrt_le_iff.mpr ⟨hY.cur_nonneg, hY.cur⟩
  obtain ⟨g1, g2, g3⟩ := norms_of_isLandau hn hN hψ
  have hΛ0 : 0 ≤ Λ := by
    have h2 : (0 : ℝ) ≤ Λ * n := (Nat.cast_nonneg (N 0)).trans (hΛ 0)
    exact le_of_mul_le_mul_right ((zero_mul n).le.trans h2) hn
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := powNorm_four_le_of_sum_eq_zero hn hN hΛ h0
    have h2 := (sum_shiftDiffNorm_two_le φ).trans (mul_le_mul_of_nonneg_left r2 zero_le_two)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * Λ + 3)
    linarith
  · exact (powNorm_two_siteTotal_le _).trans (mul_le_mul_of_nonneg_left r1 zero_le_two)
  · have h1 : 8 * √(linkNormSq (Y - latticeGrad4D φ)) / n ≤ 8 * c / n :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    linarith
  · linarith
  · have h1 : 4 * √(coarseCurlForm (Y - latticeGrad4D φ)) / n ≤ 4 * a / n :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    linarith

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

omit [∀ μ, NeZero (N μ)] in
theorem siteTotal_isometry (j : E →ₗᵢ[ℝ] M) (W : Link4D N → E) :
    siteTotal (fun e ↦ j (W e)) = siteTotal W := by
  funext x
  exact Finset.sum_congr rfl fun μ _ ↦ j.norm_map _

theorem gradPow_isometry (p : ℕ) (j : E →ₗᵢ[ℝ] M) (W : Link4D N → E) :
    gradPow p (fun e ↦ j (W e)) = gradPow p W := by
  unfold gradPow shiftDiffNorm
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦
    congrArg (powNorm p) (funext fun x ↦ ?_)
  change ‖j (W (x + coordStep μ, ν)) - j (W (x, ν))‖ = ‖W (x + coordStep μ, ν) - W (x, ν)‖
  rw [← map_sub, j.norm_map]

/-- **THE NORMS OF A DIRECTION IN A GAUGE AT A FIELD NEAR THE UNIT.** The direction has its values
    in the space `T₀` through the isometry `j`; the field `U` of the group is within `ρ` of the
    unit, `ρ ≤ r`, with the fourth-power norm of `ρ` at most `r₄`; `δ` bounds the two products with
    `4 Λ + 6`. THEN a site function `φ` with values in `T₀` gives the direction less its covariant
    gradient the four norms of the Landau gauge, up to `δ c`. -/
theorem exists_gauge_norms [FiniteDimensional ℝ E] {S₀ : Set M} {T₀ : Submodule ℝ M}
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) {r r₄ : ℝ} (hr : ∀ e, ρ e ≤ r)
    (hr₄ : powNorm 4 (fun x ↦ ∑ ν, ρ (x, ν)) ≤ r₄) {n Λ δ : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) (hδ : 8 * (r * (4 * Λ + 6)) ≤ δ)
    (hδ' : 2 * (r₄ * (4 * Λ + 6)) ≤ δ) (hδ1 : δ ≤ 1) {Y : Link4D N → E} {a b c : ℝ}
    (hY : FieldSizes Y a b c) :
    ∃ φ : Site4D N → M, (∀ x, φ x ∈ T₀) ∧
      powNorm 4 (siteTotal (tgtField φ - fun e ↦ j (Y e))) ≤ (16 * Λ + 26) * c ∧
      powNorm 2 (siteTotal ((fun e ↦ j (Y e)) - covGrad U U' φ)) ≤ 3 * c ∧
      powNorm 4 (siteTotal ((fun e ↦ j (Y e)) - covGrad U U' φ)) ≤
        8 * c / n + 12 * a + δ * c ∧
      gradPow 2 ((fun e ↦ j (Y e)) - covGrad U U' φ) ≤ 4 * a + 32 * (δ * c) ∧
      gradPow 4 ((fun e ↦ j (Y e)) - covGrad U U' φ) ≤
        4 * a / n + 24 * b + 32 * (δ * c) := by
  obtain ⟨χ, k0, k1, k2, k3, k4⟩ := exists_landau_gauge_norms hn hN hΛ hY
  have hc0 := hY.size_nonneg
  have e1 : (fun e ↦ j (Y e)) - covGrad U U' (fun x ↦ j (χ x)) =
      (fun e ↦ j ((Y - latticeGrad4D χ) e)) + carriedDefect U U' fun x ↦ j (χ x) := by
    rw [sub_covGrad_eq]
    congr 1
    funext e
    change j (Y e) - (j (χ (shiftSite4D e.1 e.2)) - j (χ e.1)) =
      j (Y e - (χ (shiftSite4D e.1 e.2) - χ e.1))
    rw [map_sub, map_sub]
  have hP : powNorm 4 (fun x ↦ ‖j (χ x)‖) ≤ (4 * Λ + 6) * c := by
    have h1 : (fun x ↦ ‖j (χ x)‖) = fun x ↦ ‖χ x‖ := funext fun x ↦ j.norm_map _
    rw [h1]
    exact k0
  obtain ⟨t1, t2⟩ := powNorm_carriedDefect_le hU hρ hr hr₄ fun x ↦ j (χ x)
  have hr0 : 0 ≤ r := ((norm_nonneg _).trans (hρ (0, 0))).trans (hr (0, 0))
  have hr₄0 : 0 ≤ r₄ := (powNorm_nonneg 4 _).trans hr₄
  have s1 : powNorm 2 (siteTotal (carriedDefect U U' fun x ↦ j (χ x))) ≤ δ * c := by
    have h1 := mul_le_mul_of_nonneg_left hP hr₄0
    have h2 := mul_le_mul_of_nonneg_right hδ' hc0
    linarith
  have s2 : powNorm 4 (siteTotal (carriedDefect U U' fun x ↦ j (χ x))) ≤ δ * c := by
    have h1 := mul_le_mul_of_nonneg_left hP hr0
    have h2 := mul_le_mul_of_nonneg_right hδ hc0
    linarith
  have hδc : δ * c ≤ c := by
    have h1 := mul_le_mul_of_nonneg_right hδ1 hc0
    linarith
  refine ⟨fun x ↦ j (χ x), fun x ↦ hj _, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := powNorm_siteTotal_add_le (p := 4) (by norm_num) (tgtField fun x ↦ j (χ x))
      fun e ↦ j (-Y e)
    have h2 : (tgtField fun x ↦ j (χ x)) - (fun e ↦ j (Y e)) =
        (tgtField fun x ↦ j (χ x)) + fun e ↦ j (-Y e) := by
      funext e
      change _ - j (Y e) = _ + j (-Y e)
      rw [map_neg, sub_eq_add_neg]
    have h3 : siteTotal (fun e ↦ j (-Y e)) = siteTotal Y := by
      rw [siteTotal_isometry j fun e ↦ -Y e]
      funext x
      exact Finset.sum_congr rfl fun μ _ ↦ norm_neg _
    have h4 := powNorm_four_tgtField_le fun x ↦ j (χ x)
    have h5 := (powNorm_four_le_two (siteTotal Y)).trans (powNorm_two_siteTotal_le Y)
    have h6 : √(linkNormSq Y) ≤ c := Real.sqrt_le_iff.mpr ⟨hc0, hY.size⟩
    rw [h2]
    rw [h3] at h1
    linarith
  · have h1 := powNorm_siteTotal_add_le (p := 2) (by norm_num)
      (fun e ↦ j ((Y - latticeGrad4D χ) e)) (carriedDefect U U' fun x ↦ j (χ x))
    rw [siteTotal_isometry] at h1
    rw [e1]
    linarith
  · have h1 := powNorm_siteTotal_add_le (p := 4) (by norm_num)
      (fun e ↦ j ((Y - latticeGrad4D χ) e)) (carriedDefect U U' fun x ↦ j (χ x))
    rw [siteTotal_isometry] at h1
    rw [e1]
    linarith
  · have h1 := gradPow_add_le (p := 2) (by norm_num)
      (fun e ↦ j ((Y - latticeGrad4D χ) e)) (carriedDefect U U' fun x ↦ j (χ x))
    have h2 := gradPow_le_siteTotal (p := 2) (by norm_num)
      (carriedDefect U U' fun x ↦ j (χ x))
    rw [gradPow_isometry] at h1
    rw [e1]
    linarith
  · have h1 := gradPow_add_le (p := 4) (by norm_num)
      (fun e ↦ j ((Y - latticeGrad4D χ) e)) (carriedDefect U U' fun x ↦ j (χ x))
    have h2 := gradPow_le_siteTotal (p := 4) (by norm_num)
      (carriedDefect U U' fun x ↦ j (χ x))
    rw [gradPow_isometry] at h1
    rw [e1]
    linarith

theorem prod_three_le_prod_three {x y z X Y Z : ℝ} (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) : x * (y * z) ≤ X * (Y * Z) :=
  mul_le_mul hx (mul_le_mul hy hz z0 (y0.trans hy)) (mul_nonneg y0 z0) (x0.trans hx)

variable [CompleteSpace M]

/-- **THE THIRD DERIVATIVE OF A GAUGE-INVARIANT FUNCTION ALONG THREE LINK FIELDS FROM THEIR CURLS,
    THEIR MAXWELL CURRENTS AND THEIR SQUARE NORMS.** FROM the local bounds of the orders two and
    three with the weights `B₂ w`, `B₃ w ⊗ w`; a field `U` of the group near the unit as in
    `exists_gauge_norms`, with the defect at every site at most `d`; three directions with values
    in `T₀` through the isometry `j` and the sizes `a_i`, `b_i`, `c_i`; the sides of the torus
    between `n` and `Λ n`. THEN `B₃` multiplies a product of three factors in which the square
    norms `c_i` enter over `n` or with the small numbers `δ` and `d`, and `B₂` multiplies
    `c₁ c₂ c₃` times a number of the weight and of `Λ`. -/
theorem abs_rightDers_three_le_curl_current [FiniteDimensional ℝ E]
    {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀)
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) {r r₄ : ℝ} (hr : ∀ e, ρ e ≤ r)
    (hr₄ : powNorm 4 (fun x ↦ ∑ ν, ρ (x, ν)) ≤ r₄) {n Λ δ : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) (hδ : 8 * (r * (4 * Λ + 6)) ≤ δ)
    (hδ' : 2 * (r₄ * (4 * Λ + 6)) ≤ δ) (hδ1 : δ ≤ 1) {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z)
    {B₂ B₃ d : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hd : 0 ≤ d)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * (w (e.1 - e₀.1) * w (e'.1 - e₀.1)))
    (hdef : ∀ x, defectSum w ρ x ≤ d) {Y₁ Y₂ Y₃ : Link4D N → E}
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ} (h₁ : FieldSizes Y₁ a₁ b₁ c₁)
    (h₂ : FieldSizes Y₂ a₂ b₂ c₂) (h₃ : FieldSizes Y₃ a₃ b₃ c₃) :
    |rightDers [fun e ↦ j (Y₃ e), fun e ↦ j (Y₁ e), fun e ↦ j (Y₂ e)] F U| ≤
      B₃ * ((8 * c₃ / n + 12 * a₃ + δ * c₃) *
        ((∑ z, w z * centredNorm z) * (4 * a₁ / n + 24 * b₁ + 32 * (δ * c₁)) +
          d * (8 * c₁ / n + 12 * a₁ + δ * c₁)) *
        ((∑ z, w z * centredNorm z) * (4 * a₂ + 32 * (δ * c₂)) + d * (3 * c₂))) +
      B₂ * (432 * (∑ e, belowWeight w r e) + 108 * (16 * Λ + 26) * ∑ z, w z) *
        (c₃ * (c₁ * c₂)) := by
  obtain ⟨φ₁, m1, t1, p1, q1, _, g1⟩ :=
    exists_gauge_norms hU j hj hρ hr hr₄ hn hN hΛ hδ hδ' hδ1 h₁
  obtain ⟨φ₂, m2, t2, p2, _, f2, _⟩ :=
    exists_gauge_norms hU j hj hρ hr hr₄ hn hN hΛ hδ hδ' hδ1 h₂
  obtain ⟨φ₃, m3, t3, p3, q3, _, _⟩ :=
    exists_gauge_norms hU j hj hρ hr hr₄ hn hN hΛ hδ hδ' hδ1 h₃
  have hY : ∀ (Y : Link4D N → E) (e : Link4D N), (fun e ↦ j (Y e)) e ∈ T₀ := fun Y e ↦ hj _
  have z1 := sub_covGrad_mem hU m1 (hY Y₁)
  have z2 := sub_covGrad_mem hU m2 (hY Y₂)
  have z3 := sub_covGrad_mem hU m3 (hY Y₃)
  have hmain := abs_rightDers_three_sum_le hF hU hw hB₂ hB₃ hd hρ hr z1 z2 z3
    (fun e₀ _ ↦ hb2 e₀) (fun e₀ _ ↦ hb3 e₀) fun e₀ _ ↦ hdef e₀.1
  have hs3 := abs_brkDers_pair_le hF hw hB₂ hb2 (tgtField_sub_mem m3 (hY Y₃)) z1 z2
  have hs1 := abs_brkDers_pair_le hF hw hB₂ hb2 (tgtField_sub_mem m1 (hY Y₁)) z2 (hY Y₃)
  have hs2 := abs_brkDers_pair_le hF hw hB₂ hb2 (tgtField_sub_mem m2 (hY Y₂)) (hY Y₃) (hY Y₁)
  have hid := rightDers_three_cycle_eq hF hU m1 m2 m3 (hY Y₁) (hY Y₂) (hY Y₃)
  have hc1 := h₁.size_nonneg
  have hc2 := h₂.size_nonneg
  have hc3 := h₃.size_nonneg
  -- the square norms of the directions themselves
  have hown : ∀ {Y : Link4D N → E} {a b c : ℝ}, FieldSizes Y a b c →
      powNorm 2 (siteTotal fun e ↦ j (Y e)) ≤ 3 * c := by
    intro Y a b c h
    have h1 := powNorm_two_siteTotal_le Y
    have h2 : √(linkNormSq Y) ≤ c := Real.sqrt_le_iff.mpr ⟨h.size_nonneg, h.size⟩
    have h3 := h.size_nonneg
    rw [siteTotal_isometry]
    linarith
  have o1 := hown h₁
  have o3 := hown h₃
  have nn : ∀ (p : ℕ) (Y : Link4D N → M), 0 ≤ powNorm p (siteTotal Y) := fun p Y ↦
    powNorm_nonneg p _
  have hW0 : 0 ≤ ∑ z, w z * centredNorm z := Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hw z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hB0 : 0 ≤ ∑ e, belowWeight w r e := Finset.sum_nonneg fun e _ ↦ belowWeight_nonneg hw r e
  have hV0 : 0 ≤ ∑ z, w z := Finset.sum_nonneg fun z _ ↦ hw z
  -- the main term
  have k1 := mul_le_mul_of_nonneg_left g1 hW0
  have k2 := mul_le_mul_of_nonneg_left q1 hd
  have k3 := mul_le_mul_of_nonneg_left f2 hW0
  have k4 := mul_le_mul_of_nonneg_left p2 hd
  have u1 : B₃ * (powNorm 4 (siteTotal ((fun e ↦ j (Y₃ e)) - covGrad U U' φ₃)) *
      ((∑ z, w z * centredNorm z) * gradPow 4 ((fun e ↦ j (Y₁ e)) - covGrad U U' φ₁) +
        d * powNorm 4 (siteTotal ((fun e ↦ j (Y₁ e)) - covGrad U U' φ₁))) *
      ((∑ z, w z * centredNorm z) * gradPow 2 ((fun e ↦ j (Y₂ e)) - covGrad U U' φ₂) +
        d * powNorm 2 (siteTotal ((fun e ↦ j (Y₂ e)) - covGrad U U' φ₂)))) ≤
      B₃ * ((8 * c₃ / n + 12 * a₃ + δ * c₃) *
        ((∑ z, w z * centredNorm z) * (4 * a₁ / n + 24 * b₁ + 32 * (δ * c₁)) +
          d * (8 * c₁ / n + 12 * a₁ + δ * c₁)) *
        ((∑ z, w z * centredNorm z) * (4 * a₂ + 32 * (δ * c₂)) + d * (3 * c₂))) := by
    refine mul_le_mul_of_nonneg_left ?_ hB₃
    rw [mul_assoc, mul_assoc]
    exact prod_three_le_prod_three q3 (add_le_add k1 k2) (add_le_add k3 k4) (nn 4 _)
      (add_nonneg (mul_nonneg hW0 (gradPow_nonneg 4 _)) (mul_nonneg hd (nn 4 _)))
      (add_nonneg (mul_nonneg hW0 (gradPow_nonneg 2 _)) (mul_nonneg hd (nn 2 _)))
  have u2 : 16 * B₂ * (∑ e, belowWeight w r e) *
      (powNorm 2 (siteTotal ((fun e ↦ j (Y₃ e)) - covGrad U U' φ₃)) *
        (powNorm 4 (siteTotal ((fun e ↦ j (Y₁ e)) - covGrad U U' φ₁)) *
          powNorm 4 (siteTotal ((fun e ↦ j (Y₂ e)) - covGrad U U' φ₂)))) ≤
      16 * B₂ * (∑ e, belowWeight w r e) * (3 * c₃ * (3 * c₁ * (3 * c₂))) :=
    mul_le_mul_of_nonneg_left (prod_three_le_prod_three p3 ((powNorm_four_le_two _).trans p1)
      ((powNorm_four_le_two _).trans p2) (nn 2 _) (nn 4 _) (nn 4 _))
      (mul_nonneg (mul_nonneg (by norm_num) hB₂) hB0)
  -- the six second derivatives
  have hBW : 0 ≤ 4 * (B₂ * ∑ z, w z) := mul_nonneg (by norm_num) (mul_nonneg hB₂ hV0)
  have v3 := hs3.trans (mul_le_mul_of_nonneg_left
    (prod_three_le_prod_three t3 p1 p2 (nn 4 _) (nn 2 _) (nn 2 _)) hBW)
  have v1 := hs1.trans (mul_le_mul_of_nonneg_left
    (prod_three_le_prod_three t1 p2 o3 (nn 4 _) (nn 2 _) (nn 2 _)) hBW)
  have v2 := hs2.trans (mul_le_mul_of_nonneg_left
    (prod_three_le_prod_three t2 o3 o1 (nn 4 _) (nn 2 _) (nn 2 _)) hBW)
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  have x1 := abs_add_le
    (brkDers (tgtField φ₃ - fun e ↦ j (Y₃ e)) [(fun e ↦ j (Y₁ e)) - covGrad U U' φ₁,
        (fun e ↦ j (Y₂ e)) - covGrad U U' φ₂] F U +
      brkDers (tgtField φ₁ - fun e ↦ j (Y₁ e)) [(fun e ↦ j (Y₂ e)) - covGrad U U' φ₂,
        fun e ↦ j (Y₃ e)] F U)
    (brkDers (tgtField φ₂ - fun e ↦ j (Y₂ e)) [fun e ↦ j (Y₃ e), fun e ↦ j (Y₁ e)] F U)
  have x2 := abs_add_le
    (brkDers (tgtField φ₃ - fun e ↦ j (Y₃ e)) [(fun e ↦ j (Y₁ e)) - covGrad U U' φ₁,
        (fun e ↦ j (Y₂ e)) - covGrad U U' φ₂] F U)
    (brkDers (tgtField φ₁ - fun e ↦ j (Y₁ e)) [(fun e ↦ j (Y₂ e)) - covGrad U U' φ₂,
        fun e ↦ j (Y₃ e)] F U)
  have hfin := (add_le_add (hmain.trans (add_le_add u1 u2))
    (x1.trans (add_le_add (x2.trans (add_le_add v3 v1)) v2)))
  refine hfin.trans (le_of_eq ?_)
  ring

/-- **THE CONTRACTION OF THE THIRD ORDER.** Three directions with the curls of the size `A`, the
    Maxwell currents of the size `A q` and the square norms of the size `A / q`, `0 < q ≤ 1`, on a
    torus with sides at least `1 / q`: the third derivative along them is at most
    `3045 (W + 1)² A³ q` times the constant `B₃` of the third order, `W` the first moment of the
    weight, plus a number times the constant `B₂` of the second order. -/
theorem abs_rightDers_three_le_contract [FiniteDimensional ℝ E]
    {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀)
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) {r r₄ : ℝ} (hr : ∀ e, ρ e ≤ r)
    (hr₄ : powNorm 4 (fun x ↦ ∑ ν, ρ (x, ν)) ≤ r₄) {n Λ q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hn : 1 ≤ q * n) (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n)
    (hrq : 8 * (r * (4 * Λ + 6)) ≤ q ^ 2 / 32) (hrq' : 2 * (r₄ * (4 * Λ + 6)) ≤ q ^ 2 / 32)
    {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {B₂ B₃ d : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hd : 0 ≤ d) (hdq : d ≤ q)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * (w (e.1 - e₀.1) * w (e'.1 - e₀.1)))
    (hdef : ∀ x, defectSum w ρ x ≤ d) {Y₁ Y₂ Y₃ : Link4D N → E} {A : ℝ}
    (h₁ : FieldSizes Y₁ A (A * q) (A / q)) (h₂ : FieldSizes Y₂ A (A * q) (A / q))
    (h₃ : FieldSizes Y₃ A (A * q) (A / q)) :
    |rightDers [fun e ↦ j (Y₃ e), fun e ↦ j (Y₁ e), fun e ↦ j (Y₂ e)] F U| ≤
      3045 * ((∑ z, w z * centredNorm z) + 1) ^ 2 * A ^ 3 * q * B₃ +
      (432 * (∑ e, belowWeight w r e) + 108 * (16 * Λ + 26) * ∑ z, w z) * (A / q) ^ 3 * B₂ := by
  have hA : 0 ≤ A := h₁.curl_nonneg
  have hn0 : 0 < n := by
    by_contra h
    rw [not_lt] at h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hq.le h
    linarith
  have hδ1 : q ^ 2 / 32 ≤ 1 := by
    have h1 := mul_le_mul hq1 hq1 hq.le zero_le_one
    rw [← pow_two] at h1
    linarith
  have hmain := abs_rightDers_three_le_curl_current hF hU j hj hρ hr hr₄ hn0 hN hΛ hrq hrq'
    hδ1 hw hB₂ hB₃ hd hb2 hb3 hdef h₁ h₂ h₃
  set W : ℝ := ∑ z, w z * centredNorm z with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hw z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hAq : 0 ≤ A * q := mul_nonneg hA hq.le
  have hAq' : 0 ≤ A / q := div_nonneg hA hq.le
  -- one over the side
  have hinv : 1 / n ≤ q := by
    rw [div_le_iff₀ hn0]
    exact hn
  have e1 : 8 * (A / q) / n ≤ 8 * A := by
    have h1 : 8 * (A / q) / n = 8 * (A / q) * (1 / n) := by ring
    have h2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hAq')
    have h3 : 8 * (A / q) * q = 8 * A := by
      rw [mul_assoc, div_mul_cancel₀ A hq.ne']
    rw [h1]
    linarith
  have e2 : 4 * A / n ≤ 4 * (A * q) := by
    have h1 : 4 * A / n = 4 * A * (1 / n) := by ring
    have h2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA)
    rw [h1]
    linarith
  have e3 : q ^ 2 / 32 * (A / q) = A * q / 32 := by
    field_simp
  have e4 : A * q ≤ A := mul_le_of_le_one_right hA hq1
  have e5 : d * (3 * (A / q)) ≤ 3 * A := by
    have h1 := mul_le_mul_of_nonneg_right hdq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hAq')
    have h2 : q * (3 * (A / q)) = 3 * A := by
      field_simp
    linarith
  have f1 : 8 * (A / q) / n + 12 * A + q ^ 2 / 32 * (A / q) ≤ 21 * A := by
    rw [e3]
    linarith
  have f2 : W * (4 * A / n + 24 * (A * q) + 32 * (q ^ 2 / 32 * (A / q))) +
      d * (8 * (A / q) / n + 12 * A + q ^ 2 / 32 * (A / q)) ≤ 29 * (A * q) * (W + 1) := by
    have h1 : 4 * A / n + 24 * (A * q) + 32 * (q ^ 2 / 32 * (A / q)) ≤ 29 * (A * q) := by
      rw [e3]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hW0
    have h3 := mul_le_mul_of_nonneg_left f1 hd
    have h4 := mul_le_mul_of_nonneg_right hdq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 21) hA)
    linarith
  have f3 : W * (4 * A + 32 * (q ^ 2 / 32 * (A / q))) + d * (3 * (A / q)) ≤
      5 * A * (W + 1) := by
    have h1 : 4 * A + 32 * (q ^ 2 / 32 * (A / q)) ≤ 5 * A := by
      rw [e3]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hW0
    linarith
  have z1 : 0 ≤ 8 * (A / q) / n + 12 * A + q ^ 2 / 32 * (A / q) := by positivity
  have z2 : 0 ≤ W * (4 * A / n + 24 * (A * q) + 32 * (q ^ 2 / 32 * (A / q))) +
      d * (8 * (A / q) / n + 12 * A + q ^ 2 / 32 * (A / q)) := by positivity
  have z3 : 0 ≤ W * (4 * A + 32 * (q ^ 2 / 32 * (A / q))) + d * (3 * (A / q)) := by positivity
  have hprod := mul_le_mul_of_nonneg_left (prod_three_le_prod_three f1 f2 f3 z1 z2 z3) hB₃
  rw [mul_assoc (8 * (A / q) / n + 12 * A + q ^ 2 / 32 * (A / q))] at hmain
  refine hmain.trans ((add_le_add hprod (le_refl _)).trans (le_of_eq ?_))
  ring

end Final

end

end Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D
