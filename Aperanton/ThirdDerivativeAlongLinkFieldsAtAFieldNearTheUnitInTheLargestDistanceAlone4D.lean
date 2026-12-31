/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
/-!
# The third derivative along link fields at a field near the unit in the largest distance alone

Namespace `Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `GroupField`, `BoundTwo`, `BoundThree` (root 2688): a gauge-invariant smooth function of
the link fields, a field of the group with its inverse, the local bounds of the orders two and three
at a field; `covGrad`, `carriedDefect`: the covariant gradient of a site function and what the
transport leaves of it; `powNorm`, `gradPow`, `defectSum`, `belowWeight` and
`abs_rightDers_three_sum_le` (root 2697); `FieldSizes`, `rightDers_three_cycle_eq`,
`abs_brkDers_pair_le` (root 2766): the three sizes of a link field, the third derivative with its
three directions in gauges; `linkGradSq_eq`, `exists_isLandau_sub`, `norms_of_isLandau` (root 2764).

## What it proves

1. `powNorm_two_gauge_le`: THE SQUARE NORM OF THE GAUGE FUNCTION OF A FIELD: in the Landau
   gauge, with a gauge function `φ` of mean zero on a torus with the sides between `n` and
   `Λ n`: `|φ|₂ ≤ 4 (2 Λ + 3) √(|Y|₂ |Y|₁)`, with `|Y|₁` the sum of the norms of the field `Y`
   over the links. For a field with tails around one place the right side is a number of the
   size of the place, for every size of the torus.
2. `DirectionNorms`, `abs_rightDers_three_le_of_norms`: the third derivative at one field from the
   norms of the three directions in their gauges.
3. `exists_directionNorms`: these norms for a direction `Y + grad χ` at a field within `r` of
   the unit at every link: those of the Landau gauge of `Y` up to
   `8 r (4 (2 Λ + 3) √(|Y|₂ |Y|₁) + |χ|₂)`.
4. `abs_rightDers_three_le_contract_near`: THE CONTRACTION OF THE THIRD ORDER AT A FIELD NEAR
   THE UNIT IN THE LARGEST DISTANCE ALONE: for three directions with the curls of the size
   `A`, the Maxwell currents of the size `A q` and the square norms of the size `A / q`: at
   most `3045 (W + 1)² A³ q B₃ + lowOrderConst · B₂`, `W` the first moment of the weight.

## The row

Root 2766 has the contraction with a bound `r₄` of the fourth-power norm over the whole torus
of the distance of the field from the unit; at a field at the distance `r` everywhere that
norm grows with the side. Here the square norm of the gauge function takes its place, and the
distance enters through `r` alone: the field of a level at a fixed distance from the unit on
every box.

## The constants at the values the hypotheses force

`Λ` is the ratio of the sides of the box, `1` for a cube. With `q = 2 ^ (- m)`, `A` the number
of root 2775 for the lifts of one coarse link and `|Y|₁` at most a power of `2 ^ m`, the
condition on `r` is one number of `m`; it is chosen after `m`. IT IS COMPARED WITH the
closeness `r₀` of the class of a level, a number free of the sharpness of the coupling.

## The controls

`χ = 0` and the field equal to the unit: the statement of root 2766 at the distance zero. A
direction that is a gradient: the sizes `A`, `A q` are zero and the third derivative is read
from the second order alone.

## The field it works towards

The member `three` of the local bounds of a level (`LevelBounds`, root 2727) at the next level: the
main term of the third derivative along the lifts of three coarse links, near one another here and
far by the decay of root 2775 (the plan page of the wall, sections 24.82 and 24.83); for the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`aspect_nonneg`; `eq_mean_of_latticeGrad_eq_zero`; `exists_site_potential`;
`linkGradSq_site_potential`; `powNorm_four_grad_le`; `linkPair_le_powNorm_four`;
`powNorm_two_gauge_le`; `DirectionNorms`; `abs_rightDers_three_le_of_norms`;
`powNorm_carriedDefect_le_sup`; `exists_directionNorms`; `lowOrderConst`;
`abs_rightDers_three_le_contract_near`.

## The domain of the statements

Every four-dimensional torus with the sides between `n > 0` and `Λ n`; every complete real normed
algebra for the values, every gauge-invariant smooth function, every field of the group in the sense
of `GroupField`; directions with values in the space `T₀` through an isometry from a
finite-dimensional inner product space; every weight `w ≥ 0` of the displacements.
-/

set_option autoImplicit false

namespace Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (coordStep)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair linkPair_sub_right exists_normal_solution)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (linkPair_comm)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (coarseCurlForm_latticeGrad_eq_zero)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D

open scoped BigOperators
open scoped InnerProductSpace

/-! ## Section 1. The gauge function of a field from the sum and the square sum of its values -/

theorem aspect_nonneg {N : Fin 4 → ℕ} {n Λ : ℝ} (hn : 0 < n)
    (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) : 0 ≤ Λ := by
  have h2 : (0 : ℝ) ≤ Λ * n := (Nat.cast_nonneg (N 0)).trans (hΛ 0)
  exact le_of_mul_le_mul_right ((zero_mul n).le.trans h2) hn

section GaugeFunction

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- A site function whose gradient is zero is constant: it is its mean. -/
theorem eq_mean_of_latticeGrad_eq_zero {ξ : Site4D N → E} (h : latticeGrad4D ξ = 0)
    (x : Site4D N) : ξ x = (Fintype.card (Site4D N) : ℝ)⁻¹ • ∑ y, ξ y := by
  have hV0 : (Fintype.card (Site4D N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set v : E := (Fintype.card (Site4D N) : ℝ)⁻¹ • ∑ y, ξ y with hv
  have hsum : ∑ y, (ξ y - v) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      hv, smul_smul, mul_inv_cancel₀ hV0, one_smul, sub_self]
  have hgrad : latticeGrad4D (fun y ↦ ξ y - v) = 0 := by
    rw [← h]
    funext e
    change ξ (shiftSite4D e.1 e.2) - v - (ξ e.1 - v) = ξ (shiftSite4D e.1 e.2) - ξ e.1
    abel
  have h1 := powNorm_le_of_sum_eq_zero (p := 2) (by norm_num) hsum
  have h2 := sum_shiftDiffNorm_two_le (fun y ↦ ξ y - v)
  have h3 : linkNormSq (latticeGrad4D fun y ↦ ξ y - v) = 0 := by
    rw [hgrad]
    unfold linkNormSq
    exact Finset.sum_eq_zero fun e _ ↦ by
      change ‖(0 : E)‖ ^ 2 = 0
      rw [norm_zero, zero_pow two_ne_zero]
  rw [h3, Real.sqrt_zero, mul_zero] at h2
  have hN0 : 0 ≤ (∑ μ, (N μ : ℝ)) / 2 :=
    div_nonneg (Finset.sum_nonneg fun μ _ ↦ Nat.cast_nonneg _) zero_le_two
  have h4 : powNorm 2 (fun y ↦ ‖ξ y - v‖) ≤ 0 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hN0).trans (le_of_eq (mul_zero _)))
  rw [powNorm_two] at h4
  have h5 : ∑ y, ‖ξ y - v‖ ^ 2 = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg fun y _ ↦ sq_nonneg _)).mp
      (le_antisymm h4 (Real.sqrt_nonneg _))
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg ‖ξ y - v‖).mp h5 x
    (Finset.mem_univ x)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h6))

/-- **THE POTENTIAL OF A SITE FUNCTION OF MEAN ZERO**: a site function `ψ` whose gradient pairs with
    every gradient as `φ` pairs with the function. -/
theorem exists_site_potential [FiniteDimensional ℝ E] {φ : Site4D N → E} (h0 : ∑ x, φ x = 0) :
    ∃ ψ : Site4D N → E, ∀ ξ : Site4D N → E,
      ∑ x, ⟪φ x, ξ x⟫_ℝ = linkPair (latticeGrad4D ψ) (latticeGrad4D ξ) := by
  obtain ⟨ψ, hψ⟩ := exists_normal_solution (gradLin E N) φ (fun ξ hξ ↦ by
    have h2 := eq_mean_of_latticeGrad_eq_zero (ξ := ξ) hξ
    calc ∑ x, ⟪φ x, ξ x⟫_ℝ
        = ∑ x, ⟪φ x, (Fintype.card (Site4D N) : ℝ)⁻¹ • ∑ y, ξ y⟫_ℝ :=
          Finset.sum_congr rfl fun x _ ↦ congrArg (fun v ↦ ⟪φ x, v⟫_ℝ) (h2 x)
      _ = 0 := by rw [← sum_inner, h0, inner_zero_left])
  exact ⟨ψ, hψ⟩

/-- The squared second differences of the potential add up to the squared norm of the function. -/
theorem linkGradSq_site_potential {φ ψ : Site4D N → E}
    (hψ : ∀ ξ : Site4D N → E,
      ∑ x, ⟪φ x, ξ x⟫_ℝ = linkPair (latticeGrad4D ψ) (latticeGrad4D ξ)) :
    linkGradSq (latticeGrad4D ψ) = ∑ x, ‖φ x‖ ^ 2 := by
  have h1 : ∀ x, linkDiv (latticeGrad4D ψ) x = -φ x := by
    have h2 : ∀ ξ : Site4D N → E,
        ∑ x, ⟪φ x + linkDiv (latticeGrad4D ψ) x, ξ x⟫_ℝ = 0 := by
      intro ξ
      have h3 := hψ ξ
      rw [linkPair_latticeGrad] at h3
      simp only [inner_add_left, Finset.sum_add_distrib]
      linarith
    have h4 := h2 fun x ↦ φ x + linkDiv (latticeGrad4D ψ) x
    simp only [real_inner_self_eq_norm_sq] at h4
    intro x
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      sq_nonneg ‖φ x + linkDiv (latticeGrad4D ψ) x‖).mp h4 x (Finset.mem_univ x)
    exact (neg_eq_of_add_eq_zero_right
      (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5))).symm
  rw [linkGradSq_eq, coarseCurlForm_latticeGrad_eq_zero, zero_add]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [h1 x, norm_neg]

/-- **THE FOURTH-POWER NORM OF A GRADIENT FROM ITS SQUARED DIFFERENCES** on a torus with the sides
    between `n` and `Λ n`. -/
theorem powNorm_four_grad_le {n Λ : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) (ψ : Site4D N → E) :
    powNorm 4 (siteTotal (latticeGrad4D ψ)) ≤
      4 * (2 * Λ + 3) * √(linkGradSq (latticeGrad4D ψ)) := by
  have hΛ0 := aspect_nonneg hn hΛ
  have h1 : ∀ μ : Fin 4, powNorm 4 (fun x ↦ ‖latticeGrad4D ψ (x, μ)‖) ≤
      (2 * Λ + 3) * ∑ ν, shiftDiffNorm 2 (fun x ↦ latticeGrad4D ψ (x, μ)) (coordStep ν) :=
    fun μ ↦ powNorm_four_le_of_sum_eq_zero hn hN hΛ (by
      change ∑ x, (ψ (shiftSite4D x μ) - ψ x) = 0
      simp only [shiftSite4D_eq_add_unitSite]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight (unitSite μ)) ψ)
  have h2 : powNorm 4 (siteTotal (latticeGrad4D ψ)) ≤
      ∑ μ, powNorm 4 (fun x ↦ ‖latticeGrad4D ψ (x, μ)‖) :=
    powNorm_sum_le (by norm_num) Finset.univ fun (μ : Fin 4) x ↦ ‖latticeGrad4D ψ (x, μ)‖
  have h3 := gradPow_two_le_sqrt (latticeGrad4D ψ)
  calc powNorm 4 (siteTotal (latticeGrad4D ψ))
      ≤ ∑ μ, (2 * Λ + 3) *
          ∑ ν, shiftDiffNorm 2 (fun x ↦ latticeGrad4D ψ (x, μ)) (coordStep ν) :=
        h2.trans (Finset.sum_le_sum fun μ _ ↦ h1 μ)
    _ = (2 * Λ + 3) * gradPow 2 (latticeGrad4D ψ) := by
        rw [← Finset.mul_sum]
        rfl
    _ ≤ (2 * Λ + 3) * (4 * √(linkGradSq (latticeGrad4D ψ))) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = 4 * (2 * Λ + 3) * √(linkGradSq (latticeGrad4D ψ)) := by ring

/-- **A PAIRING FROM THE FOURTH-POWER NORM OF ONE FIELD AND THE SUM AND THE SQUARE SUM OF THE
    OTHER.** -/
theorem linkPair_le_powNorm_four (W Y : Link4D N → E) :
    linkPair W Y ≤ powNorm 4 (siteTotal W) * √(√(linkNormSq Y) * ∑ e, ‖Y e‖) := by
  have h1 : linkPair W Y ≤ ∑ e, ‖W e‖ * ‖Y e‖ := by
    unfold linkPair
    exact Finset.sum_le_sum fun e _ ↦ real_inner_le_norm _ _
  have hS1 : 0 ≤ ∑ e, ‖Y e‖ := Finset.sum_nonneg fun e _ ↦ norm_nonneg _
  have h2 : (∑ e, ‖W e‖ * ‖Y e‖) ^ 2 ≤ (∑ e, ‖W e‖ ^ 2 * ‖Y e‖) * ∑ e, ‖Y e‖ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Link4D N))
      (fun e ↦ ‖W e‖ * √‖Y e‖) fun e ↦ √‖Y e‖
    have e1 : ∀ e, ‖W e‖ * √‖Y e‖ * √‖Y e‖ = ‖W e‖ * ‖Y e‖ := fun e ↦ by
      rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have e2 : ∀ e, (‖W e‖ * √‖Y e‖) ^ 2 = ‖W e‖ ^ 2 * ‖Y e‖ := fun e ↦ by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have e3 : ∀ e, √‖Y e‖ ^ 2 = ‖Y e‖ := fun e ↦ Real.sq_sqrt (norm_nonneg _)
    simp only [e1, e2, e3] at h
    exact h
  have h3 : ∑ e, ‖W e‖ ^ 2 * ‖Y e‖ ≤ √(∑ x, siteTotal W x ^ 4) * √(linkNormSq Y) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Link4D N))
      (fun e ↦ ‖W e‖ ^ 2) fun e ↦ ‖Y e‖
    have h4 : ∑ e, (‖W e‖ ^ 2) ^ 2 ≤ ∑ x, siteTotal W x ^ 4 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h5 := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin 4)))
        (f := fun μ ↦ ‖W (x, μ)‖ ^ 2) fun μ _ ↦ sq_nonneg _
      have h6 := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin 4)))
        (f := fun μ ↦ ‖W (x, μ)‖) fun μ _ ↦ norm_nonneg _
      have h7 : 0 ≤ ∑ μ, ‖W (x, μ)‖ ^ 2 := Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
      calc ∑ μ, (‖W (x, μ)‖ ^ 2) ^ 2 ≤ (∑ μ, ‖W (x, μ)‖ ^ 2) ^ 2 := h5
        _ ≤ ((∑ μ, ‖W (x, μ)‖) ^ 2) ^ 2 := pow_le_pow_left₀ h7 h6 2
        _ = siteTotal W x ^ 4 := by
            unfold siteTotal
            ring
    have h8 : 0 ≤ ∑ x, siteTotal W x ^ 4 := Finset.sum_nonneg fun x _ ↦
      pow_nonneg (siteTotal_nonneg W x) 4
    have h9 : 0 ≤ linkNormSq Y := Finset.sum_nonneg fun e _ ↦ sq_nonneg _
    rw [← Real.sqrt_mul h8]
    refine Real.le_sqrt_of_sq_le (h.trans ?_)
    exact mul_le_mul_of_nonneg_right h4 h9
  have hP : 0 ≤ powNorm 4 (siteTotal W) := powNorm_nonneg 4 _
  have hT : 0 ≤ √(linkNormSq Y) * ∑ e, ‖Y e‖ := mul_nonneg (Real.sqrt_nonneg _) hS1
  refine h1.trans (abs_le_of_sq_le_sq' ?_ (mul_nonneg hP (Real.sqrt_nonneg _))).2
  have hP2 : powNorm 4 (siteTotal W) ^ 2 = √(∑ x, siteTotal W x ^ 4) := by
    rw [powNorm_four, Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [mul_pow, hP2, Real.sq_sqrt hT, ← mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 hS1)

/-- **THE SQUARE NORM OF THE GAUGE FUNCTION OF A FIELD**: for a field with the square sum at most
    `c²` and the sum of its norms at most `c₁`, in the Landau gauge with a gauge function of mean
    zero, at most `4 (2 Λ + 3) √(c c₁)`. -/
theorem powNorm_two_gauge_le [FiniteDimensional ℝ E] {n Λ : ℝ} (hn : 0 < n)
    (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) {Y : Link4D N → E} {φ : Site4D N → E}
    (hL : IsLandau (Y - latticeGrad4D φ)) (h0 : ∑ x, φ x = 0) {c c₁ : ℝ} (hc : 0 ≤ c)
    (h2 : linkNormSq Y ≤ c ^ 2) (h1 : ∑ e, ‖Y e‖ ≤ c₁) :
    powNorm 2 (fun x ↦ ‖φ x‖) ≤ 4 * (2 * Λ + 3) * √(c * c₁) := by
  have hΛ0 := aspect_nonneg hn hΛ
  obtain ⟨ψ, hψ⟩ := exists_site_potential h0
  set P := powNorm 2 (fun x ↦ ‖φ x‖) with hP
  have hP0 : 0 ≤ P := powNorm_nonneg 2 _
  have hS : 0 ≤ ∑ x, ‖φ x‖ ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hPS : P = √(∑ x, ‖φ x‖ ^ 2) := powNorm_two _
  have hP2 : P ^ 2 = ∑ x, ‖φ x‖ ^ 2 := by rw [hPS, Real.sq_sqrt hS]
  have k1 : P ^ 2 = linkPair (latticeGrad4D ψ) Y := by
    have a1 := hψ φ
    simp only [real_inner_self_eq_norm_sq] at a1
    have a2 := linkPair_latticeGrad_of_isLandau hL ψ
    rw [linkPair_comm, linkPair_sub_right] at a2
    rw [hP2, a1]
    linarith
  have k2 := linkPair_le_powNorm_four (latticeGrad4D ψ) Y
  have k3 := powNorm_four_grad_le hn hN hΛ ψ
  rw [linkGradSq_site_potential hψ, ← hPS] at k3
  have hS1 : 0 ≤ ∑ e, ‖Y e‖ := Finset.sum_nonneg fun e _ ↦ norm_nonneg _
  have k4 : √(√(linkNormSq Y) * ∑ e, ‖Y e‖) ≤ √(c * c₁) :=
    Real.sqrt_le_sqrt (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hc, h2⟩) h1 hS1 hc)
  have k5 : P ^ 2 ≤ 4 * (2 * Λ + 3) * P * √(c * c₁) := by
    rw [k1]
    exact k2.trans (mul_le_mul k3 k4 (Real.sqrt_nonneg _) (by positivity))
  rcases hP0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_left ?_ h
    calc P * P = P ^ 2 := by ring
      _ ≤ 4 * (2 * Λ + 3) * P * √(c * c₁) := k5
      _ = P * (4 * (2 * Λ + 3) * √(c * c₁)) := by ring

end GaugeFunction

/-! ## Section 2. The norms of a direction less its covariant gradient -/

section Norms

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **The norms of a direction `W` less the covariant gradient of a site function `φ`**: `τ` for
    `φ` at the targets less `W`, `s₂`, `s₄` for the sizes and `g₂`, `g₄` for the increments in the
    powers two and four, `o` for the square norm of `W` itself. -/
structure DirectionNorms (U U' : Link4D N → M) (T₀ : Submodule ℝ M) (W : Link4D N → M)
    (φ : Site4D N → M) (τ s₂ s₄ g₂ g₄ o : ℝ) : Prop where
  mem : ∀ x, φ x ∈ T₀
  tgt : powNorm 4 (siteTotal (tgtField φ - W)) ≤ τ
  two : powNorm 2 (siteTotal (W - covGrad U U' φ)) ≤ s₂
  four : powNorm 4 (siteTotal (W - covGrad U U' φ)) ≤ s₄
  grad_two : gradPow 2 (W - covGrad U U' φ) ≤ g₂
  grad_four : gradPow 4 (W - covGrad U U' φ) ≤ g₄
  own : powNorm 2 (siteTotal W) ≤ o

variable [CompleteSpace M]

/-- **THE THIRD DERIVATIVE FROM THE NORMS OF THE THREE DIRECTIONS IN THEIR GAUGES**, at one field of
    the group with the local bounds of the orders two and three. -/
theorem abs_rightDers_three_le_of_norms {F : (Link4D N → M) → ℝ} {S₀ : Set M}
    {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀) {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {ρ : Link4D N → ℝ} (hρ : ∀ e, ‖U e - 1‖ ≤ ρ e) {r : ℝ}
    (hr : ∀ e, ρ e ≤ r) {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z) {B₂ B₃ d : ℝ} (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hd : 0 ≤ d)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * (w (e.1 - e₀.1) * w (e'.1 - e₀.1)))
    (hdef : ∀ x, defectSum w ρ x ≤ d) {W₁ W₂ W₃ : Link4D N → M} (hW₁ : ∀ e, W₁ e ∈ T₀)
    (hW₂ : ∀ e, W₂ e ∈ T₀) (hW₃ : ∀ e, W₃ e ∈ T₀) {φ₁ φ₂ φ₃ : Site4D N → M}
    {τ₁ s₁ v₁ g₁ k₁ o₁ τ₂ s₂ v₂ g₂ k₂ o₂ τ₃ s₃ v₃ g₃ k₃ o₃ : ℝ}
    (h₁ : DirectionNorms U U' T₀ W₁ φ₁ τ₁ s₁ v₁ g₁ k₁ o₁)
    (h₂ : DirectionNorms U U' T₀ W₂ φ₂ τ₂ s₂ v₂ g₂ k₂ o₂)
    (h₃ : DirectionNorms U U' T₀ W₃ φ₃ τ₃ s₃ v₃ g₃ k₃ o₃) :
    |rightDers [W₃, W₁, W₂] F U| ≤
      B₃ * (v₃ * (((∑ z, w z * centredNorm z) * k₁ + d * v₁) *
        ((∑ z, w z * centredNorm z) * g₂ + d * s₂))) +
      16 * B₂ * (∑ e, belowWeight w r e) * (s₃ * (v₁ * v₂)) +
      4 * (B₂ * ∑ z, w z) * (τ₃ * (s₁ * s₂) + τ₁ * (s₂ * o₃) + τ₂ * (o₃ * o₁)) := by
  have z1 := sub_covGrad_mem hU h₁.mem hW₁
  have z2 := sub_covGrad_mem hU h₂.mem hW₂
  have z3 := sub_covGrad_mem hU h₃.mem hW₃
  have hmain := abs_rightDers_three_sum_le hF hU hw hB₂ hB₃ hd hρ hr z1 z2 z3
    (fun e₀ _ ↦ hb2 e₀) (fun e₀ _ ↦ hb3 e₀) fun e₀ _ ↦ hdef e₀.1
  have hs3 := abs_brkDers_pair_le hF hw hB₂ hb2 (tgtField_sub_mem h₃.mem hW₃) z1 z2
  have hs1 := abs_brkDers_pair_le hF hw hB₂ hb2 (tgtField_sub_mem h₁.mem hW₁) z2 hW₃
  have hs2 := abs_brkDers_pair_le hF hw hB₂ hb2 (tgtField_sub_mem h₂.mem hW₂) hW₃ hW₁
  have hid := rightDers_three_cycle_eq hF hU h₁.mem h₂.mem h₃.mem hW₁ hW₂ hW₃
  have nn : ∀ (p : ℕ) (Y : Link4D N → M), 0 ≤ powNorm p (siteTotal Y) := fun p Y ↦
    powNorm_nonneg p _
  have hM0 : 0 ≤ ∑ z, w z * centredNorm z := Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hw z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hB0 : 0 ≤ ∑ e, belowWeight w r e := Finset.sum_nonneg fun e _ ↦ belowWeight_nonneg hw r e
  have hV0 : 0 ≤ ∑ z, w z := Finset.sum_nonneg fun z _ ↦ hw z
  have u1 : B₃ * (powNorm 4 (siteTotal (W₃ - covGrad U U' φ₃)) *
      ((∑ z, w z * centredNorm z) * gradPow 4 (W₁ - covGrad U U' φ₁) +
        d * powNorm 4 (siteTotal (W₁ - covGrad U U' φ₁))) *
      ((∑ z, w z * centredNorm z) * gradPow 2 (W₂ - covGrad U U' φ₂) +
        d * powNorm 2 (siteTotal (W₂ - covGrad U U' φ₂)))) ≤
      B₃ * (v₃ * (((∑ z, w z * centredNorm z) * k₁ + d * v₁) *
        ((∑ z, w z * centredNorm z) * g₂ + d * s₂))) := by
    refine mul_le_mul_of_nonneg_left ?_ hB₃
    rw [mul_assoc]
    exact prod_three_le_prod_three h₃.four
      (add_le_add (mul_le_mul_of_nonneg_left h₁.grad_four hM0)
        (mul_le_mul_of_nonneg_left h₁.four hd))
      (add_le_add (mul_le_mul_of_nonneg_left h₂.grad_two hM0)
        (mul_le_mul_of_nonneg_left h₂.two hd)) (nn 4 _)
      (add_nonneg (mul_nonneg hM0 (gradPow_nonneg 4 _)) (mul_nonneg hd (nn 4 _)))
      (add_nonneg (mul_nonneg hM0 (gradPow_nonneg 2 _)) (mul_nonneg hd (nn 2 _)))
  have u2 : 16 * B₂ * (∑ e, belowWeight w r e) *
      (powNorm 2 (siteTotal (W₃ - covGrad U U' φ₃)) *
        (powNorm 4 (siteTotal (W₁ - covGrad U U' φ₁)) *
          powNorm 4 (siteTotal (W₂ - covGrad U U' φ₂)))) ≤
      16 * B₂ * (∑ e, belowWeight w r e) * (s₃ * (v₁ * v₂)) :=
    mul_le_mul_of_nonneg_left (prod_three_le_prod_three h₃.two h₁.four h₂.four (nn 2 _) (nn 4 _)
      (nn 4 _)) (mul_nonneg (mul_nonneg (by norm_num) hB₂) hB0)
  have hBW : 0 ≤ 4 * (B₂ * ∑ z, w z) := mul_nonneg (by norm_num) (mul_nonneg hB₂ hV0)
  have t3 := hs3.trans (mul_le_mul_of_nonneg_left
    (prod_three_le_prod_three h₃.tgt h₁.two h₂.two (nn 4 _) (nn 2 _) (nn 2 _)) hBW)
  have t1 := hs1.trans (mul_le_mul_of_nonneg_left
    (prod_three_le_prod_three h₁.tgt h₂.two h₃.own (nn 4 _) (nn 2 _) (nn 2 _)) hBW)
  have t2 := hs2.trans (mul_le_mul_of_nonneg_left
    (prod_three_le_prod_three h₂.tgt h₃.own h₁.own (nn 4 _) (nn 2 _) (nn 2 _)) hBW)
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  have x1 := abs_add_le
    (brkDers (tgtField φ₃ - W₃) [W₁ - covGrad U U' φ₁, W₂ - covGrad U U' φ₂] F U +
      brkDers (tgtField φ₁ - W₁) [W₂ - covGrad U U' φ₂, W₃] F U)
    (brkDers (tgtField φ₂ - W₂) [W₃, W₁] F U)
  have x2 := abs_add_le
    (brkDers (tgtField φ₃ - W₃) [W₁ - covGrad U U' φ₁, W₂ - covGrad U U' φ₂] F U)
    (brkDers (tgtField φ₁ - W₁) [W₂ - covGrad U U' φ₂, W₃] F U)
  refine (add_le_add (hmain.trans (add_le_add u1 u2))
    (x1.trans (add_le_add (x2.trans (add_le_add t3 t1)) t2))).trans (le_of_eq ?_)
  ring

end Norms

/-! ## Section 3. The norms at a field near the unit in the largest distance alone -/

section Near

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **THE TRANSPORT DEFECT OF A SITE FUNCTION FROM THE LARGEST DISTANCE OF THE FIELD FROM THE
    UNIT**, in the norm of every power. -/
theorem powNorm_carriedDefect_le_sup {S₀ : Set M} {T₀ : Submodule ℝ M} {U U' : Link4D N → M}
    (hU : GroupField S₀ T₀ U U') {r : ℝ} (hr : ∀ e, ‖U e - 1‖ ≤ r) (φ : Site4D N → M) {p : ℕ}
    (hp : 1 ≤ p) :
    powNorm p (siteTotal (carriedDefect U U' φ)) ≤ 8 * r * powNorm p fun x ↦ ‖φ x‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (0, 0))
  have h2 : ∀ x, siteTotal (carriedDefect U U' φ) x ≤ 8 * r * ‖φ x‖ := by
    intro x
    have h5 := siteTotal_carriedDefect_le hU (ρ := fun _ ↦ r) hr φ x
    have h3 : ∑ _ν : Fin 4, r = 4 * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [h3] at h5
    exact h5.trans (le_of_eq (by ring))
  refine (powNorm_le_of_le p (siteTotal_nonneg _) h2).trans (le_of_eq ?_)
  exact powNorm_const_mul hp (mul_nonneg (by norm_num) hr0) fun x ↦ ‖φ x‖

/-- **THE NORMS OF A DIRECTION AT A FIELD NEAR THE UNIT IN THE LARGEST DISTANCE ALONE.** The
    direction is `j (Y + grad χ)`: `Y` has the three sizes `a`, `b`, `c` and the sum of its
    norms at most `c₁`, the site function `χ` has the square norm at most `G`; the field `U` of
    the group is within `r` of the unit at every link. THEN in a gauge the direction has the norms
    of the Landau gauge of `Y`, up to `δ = 8 r (4 (2 Λ + 3) √(c c₁) + G)`. -/
theorem exists_directionNorms [FiniteDimensional ℝ E] {S₀ : Set M} {T₀ : Submodule ℝ M}
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    {r : ℝ} (hr : ∀ e, ‖U e - 1‖ ≤ r) {n Λ : ℝ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ)
    (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) {Y : Link4D N → E} {χ : Site4D N → E} {a b c c₁ G : ℝ}
    (hY : FieldSizes Y a b c) (h1 : ∑ e, ‖Y e‖ ≤ c₁) (hχ : powNorm 2 (fun x ↦ ‖χ x‖) ≤ G) :
    ∃ φ : Site4D N → M, DirectionNorms U U' T₀ (fun e ↦ j ((Y + latticeGrad4D χ) e)) φ
      ((16 * Λ + 26) * c + 12 * G)
      (2 * c + 8 * r * (4 * (2 * Λ + 3) * √(c * c₁) + G))
      (8 * c / n + 12 * a + 8 * r * (4 * (2 * Λ + 3) * √(c * c₁) + G))
      (4 * a + 32 * (8 * r * (4 * (2 * Λ + 3) * √(c * c₁) + G)))
      (4 * a / n + 24 * b + 32 * (8 * r * (4 * (2 * Λ + 3) * √(c * c₁) + G)))
      (2 * c + 8 * G) := by
  have hc0 := hY.size_nonneg
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (0, 0))
  have hG0 : 0 ≤ G := (powNorm_nonneg 2 _).trans hχ
  -- the Landau gauge of `Y` with a gauge function of mean zero
  obtain ⟨ψ, hψ⟩ := exists_isLandau_sub Y
  have hV0 : (Fintype.card (Site4D N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨θ, hgrad, h0⟩ : ∃ θ : Site4D N → E, latticeGrad4D θ = latticeGrad4D ψ ∧
      ∑ x, θ x = 0 := by
    refine ⟨fun x ↦ ψ x - (Fintype.card (Site4D N) : ℝ)⁻¹ • ∑ y, ψ y, ?_, ?_⟩
    · funext e
      change ψ (shiftSite4D e.1 e.2) - _ - (ψ e.1 - _) = ψ (shiftSite4D e.1 e.2) - ψ e.1
      abel
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hV0, one_smul, sub_self]
  rw [← hgrad] at hψ
  set Z := Y - latticeGrad4D θ with hZ
  have hsum : linkNormSq Y = linkNormSq Z + linkNormSq (latticeGrad4D θ) := by
    rw [← linkNormSq_add_latticeGrad hψ θ, hZ, sub_add_cancel]
  have n1 : 0 ≤ linkNormSq Z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have n2 : 0 ≤ linkNormSq (latticeGrad4D θ) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsize := hY.size
  have r1 : √(linkNormSq Z) ≤ c := Real.sqrt_le_iff.mpr ⟨hc0, by linarith⟩
  have r2 : √(linkNormSq (latticeGrad4D θ)) ≤ c := Real.sqrt_le_iff.mpr ⟨hc0, by linarith⟩
  have r3 : √(coarseCurlForm Z) ≤ a := by
    rw [hZ, coarseCurlForm_sub_latticeGrad]
    exact Real.sqrt_le_iff.mpr ⟨hY.curl_nonneg, hY.curl⟩
  have r4 : √(linkNormSq (maxwellCur Z)) ≤ b := by
    rw [hZ, maxwellCur_sub_latticeGrad]
    exact Real.sqrt_le_iff.mpr ⟨hY.cur_nonneg, hY.cur⟩
  obtain ⟨g1, g2, g3⟩ := norms_of_isLandau hn hN hψ
  have hΛ0 := aspect_nonneg hn hΛ
  -- the two norms of the gauge function
  have p4 : powNorm 4 (fun x ↦ ‖θ x‖) ≤ (4 * Λ + 6) * c := by
    have k1 := powNorm_four_le_of_sum_eq_zero hn hN hΛ h0
    have k2 := (sum_shiftDiffNorm_two_le θ).trans (mul_le_mul_of_nonneg_left r2 zero_le_two)
    have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ 2 * Λ + 3)
    linarith
  have p2 := powNorm_two_gauge_le hn hN hΛ hψ h0 hc0 hsize h1
  set H := 4 * (2 * Λ + 3) * √(c * c₁) with hH
  have hH0 : 0 ≤ H := (powNorm_nonneg 2 _).trans p2
  -- the site function of the direction
  have tri : ∀ x, ‖θ x + χ x‖ ≤ ‖θ x‖ + ‖χ x‖ := fun x ↦ norm_add_le _ _
  have q2 : powNorm 2 (fun x ↦ ‖j (θ x + χ x)‖) ≤ H + G := by
    refine (powNorm_le_of_le 2 (fun x ↦ norm_nonneg _) fun x ↦ ?_).trans
      ((powNorm_add_le (by norm_num) (fun x ↦ ‖θ x‖) fun x ↦ ‖χ x‖).trans (add_le_add p2 hχ))
    rw [j.norm_map]
    exact tri x
  have q4 : powNorm 4 (fun x ↦ ‖j (θ x + χ x)‖) ≤ (4 * Λ + 6) * c + G := by
    refine (powNorm_le_of_le 4 (fun x ↦ norm_nonneg _) fun x ↦ ?_).trans
      ((powNorm_add_le (by norm_num) (fun x ↦ ‖θ x‖) fun x ↦ ‖χ x‖).trans
        (add_le_add p4 ((powNorm_four_le_two _).trans hχ)))
    rw [j.norm_map]
    exact tri x
  have e1 : (fun e ↦ j ((Y + latticeGrad4D χ) e)) - covGrad U U' (fun x ↦ j (θ x + χ x)) =
      (fun e ↦ j (Z e)) + carriedDefect U U' fun x ↦ j (θ x + χ x) := by
    rw [sub_covGrad_eq]
    congr 1
    funext e
    change j (Y e + (χ (shiftSite4D e.1 e.2) - χ e.1)) -
        (j (θ (shiftSite4D e.1 e.2) + χ (shiftSite4D e.1 e.2)) - j (θ e.1 + χ e.1)) =
      j (Y e - (θ (shiftSite4D e.1 e.2) - θ e.1))
    rw [← map_sub, ← map_sub]
    congr 1
    abel
  have d2 : powNorm 2 (siteTotal (carriedDefect U U' fun x ↦ j (θ x + χ x))) ≤
      8 * r * (H + G) :=
    (powNorm_carriedDefect_le_sup hU hr _ (by norm_num)).trans
      (mul_le_mul_of_nonneg_left q2 (by positivity))
  have d4 : powNorm 4 (siteTotal (carriedDefect U U' fun x ↦ j (θ x + χ x))) ≤
      8 * r * (H + G) := (powNorm_four_le_two _).trans d2
  -- the square norm of the gradient of `χ`
  have o1 : powNorm 2 (siteTotal (latticeGrad4D χ)) ≤ 8 * G := by
    have k1 : ∀ μ : Fin 4, powNorm 2 (fun x ↦ ‖latticeGrad4D χ (x, μ)‖) ≤ 2 * G := by
      intro μ
      have k2 : powNorm 2 (fun x ↦ ‖χ (x + unitSite μ)‖) = powNorm 2 fun x ↦ ‖χ x‖ :=
        powNorm_shift 2 (fun x ↦ ‖χ x‖) (unitSite μ)
      refine (powNorm_le_of_le 2 (fun x ↦ norm_nonneg _) fun x ↦ ?_).trans
        ((powNorm_add_le (by norm_num) (fun x ↦ ‖χ (x + unitSite μ)‖) fun x ↦ ‖χ x‖).trans ?_)
      · change ‖χ (shiftSite4D x μ) - χ x‖ ≤ _
        rw [shiftSite4D_eq_add_unitSite]
        exact norm_sub_le _ _
      · rw [k2]
        linarith
    refine (powNorm_sum_le (by norm_num) Finset.univ
      fun (μ : Fin 4) x ↦ ‖latticeGrad4D χ (x, μ)‖).trans
      ((Finset.sum_le_sum fun μ _ ↦ k1 μ).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have o2 : powNorm 2 (siteTotal (Y + latticeGrad4D χ)) ≤ 2 * c + 8 * G := by
    have k1 := powNorm_siteTotal_add_le (p := 2) (by norm_num) Y (latticeGrad4D χ)
    have k2 := powNorm_two_siteTotal_le Y
    have k3 : √(linkNormSq Y) ≤ c := Real.sqrt_le_iff.mpr ⟨hc0, hsize⟩
    linarith
  refine ⟨fun x ↦ j (θ x + χ x), fun x ↦ hj _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have k1 := powNorm_siteTotal_add_le (p := 4) (by norm_num) (tgtField fun x ↦ j (θ x + χ x))
      fun e ↦ j (-(Y + latticeGrad4D χ) e)
    have k2 : (tgtField fun x ↦ j (θ x + χ x)) - (fun e ↦ j ((Y + latticeGrad4D χ) e)) =
        (tgtField fun x ↦ j (θ x + χ x)) + fun e ↦ j (-(Y + latticeGrad4D χ) e) := by
      funext e
      change _ - j _ = _ + j (-(Y + latticeGrad4D χ) e)
      rw [map_neg, sub_eq_add_neg]
    have k3 : siteTotal (fun e ↦ j (-(Y + latticeGrad4D χ) e)) =
        siteTotal (Y + latticeGrad4D χ) := by
      rw [siteTotal_isometry j fun e ↦ -(Y + latticeGrad4D χ) e]
      funext x
      exact Finset.sum_congr rfl fun μ _ ↦ norm_neg _
    have k4 := powNorm_four_tgtField_le fun x ↦ j (θ x + χ x)
    have k5 := (powNorm_four_le_two (siteTotal (Y + latticeGrad4D χ))).trans o2
    rw [k2]
    rw [k3] at k1
    linarith
  · have k1 := powNorm_siteTotal_add_le (p := 2) (by norm_num) (fun e ↦ j (Z e))
      (carriedDefect U U' fun x ↦ j (θ x + χ x))
    rw [siteTotal_isometry] at k1
    have k2 := powNorm_two_siteTotal_le Z
    rw [e1]
    linarith
  · have k1 := powNorm_siteTotal_add_le (p := 4) (by norm_num) (fun e ↦ j (Z e))
      (carriedDefect U U' fun x ↦ j (θ x + χ x))
    rw [siteTotal_isometry] at k1
    have k2 : 8 * √(linkNormSq Z) / n ≤ 8 * c / n :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    rw [e1]
    linarith
  · have k1 := gradPow_add_le (p := 2) (by norm_num) (fun e ↦ j (Z e))
      (carriedDefect U U' fun x ↦ j (θ x + χ x))
    have k2 := gradPow_le_siteTotal (p := 2) (by norm_num)
      (carriedDefect U U' fun x ↦ j (θ x + χ x))
    rw [gradPow_isometry] at k1
    rw [e1]
    linarith
  · have k1 := gradPow_add_le (p := 4) (by norm_num) (fun e ↦ j (Z e))
      (carriedDefect U U' fun x ↦ j (θ x + χ x))
    have k2 := gradPow_le_siteTotal (p := 4) (by norm_num)
      (carriedDefect U U' fun x ↦ j (θ x + χ x))
    have k3 : 4 * √(coarseCurlForm Z) / n ≤ 4 * a / n :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    rw [gradPow_isometry] at k1
    rw [e1]
    linarith
  · rw [siteTotal_isometry]
    exact o2

end Near

/-! ## Section 4. The contraction of the third order -/

section Contract

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]

/-- The number that multiplies the constant of the second order in the contraction of the third
    one: a number of the weight, of the ratio `Λ` of the sides, of the sizes `A`, `A / q` of the
    directions and of the size `G` of their gauges. -/
def lowOrderConst (w : Site4D N → ℝ) (r Λ A q G : ℝ) : ℝ :=
  21168 * (A ^ 2 * (A / q)) * (∑ e, belowWeight w r e) +
    12 * (∑ z, w z) * (((16 * Λ + 26) * (A / q) + 12 * G) * (3 * (A / q) + 8 * G) ^ 2)

/-- **THE CONTRACTION OF THE THIRD ORDER AT A FIELD NEAR THE UNIT IN THE LARGEST DISTANCE ALONE.**
    Three directions `Y_i + grad χ_i` with the curls of `Y_i` of the size `A`, the Maxwell currents
    of the size `A q`, the square norms of the size `A / q`, the sums of the norms at most `c₁` and
    the square norms of `χ_i` at most `G`, on a torus with the sides between `n ≥ 1 / q` and `Λ n`;
    a field of the group within `r` of the unit at every link, `r` small against `A q`. THEN the
    third derivative along them is at most `3045 (W + 1)² A³ q` times the constant `B₃` of the third
    order, `W` the first moment of the weight, plus `lowOrderConst` times the constant `B₂` of the
    second order. -/
theorem abs_rightDers_three_le_contract_near [FiniteDimensional ℝ E]
    {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀)
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    {r : ℝ} (hr : ∀ e, ‖U e - 1‖ ≤ r) {n Λ q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hn : 1 ≤ q * n)
    (hN : ∀ μ, n ≤ N μ) (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * n) {w : Site4D N → ℝ} (hw : ∀ z, 0 ≤ w z)
    {B₂ B₃ d : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * w (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * (w (e.1 - e₀.1) * w (e'.1 - e₀.1)))
    (hdef : ∀ x, defectSum w (fun _ ↦ r) x ≤ d) {Y₁ Y₂ Y₃ : Link4D N → E}
    {χ₁ χ₂ χ₃ : Site4D N → E} {A c₁ G : ℝ} (h₁ : FieldSizes Y₁ A (A * q) (A / q))
    (h₂ : FieldSizes Y₂ A (A * q) (A / q)) (h₃ : FieldSizes Y₃ A (A * q) (A / q))
    (l₁ : ∑ e, ‖Y₁ e‖ ≤ c₁) (l₂ : ∑ e, ‖Y₂ e‖ ≤ c₁) (l₃ : ∑ e, ‖Y₃ e‖ ≤ c₁)
    (x₁ : powNorm 2 (fun x ↦ ‖χ₁ x‖) ≤ G) (x₂ : powNorm 2 (fun x ↦ ‖χ₂ x‖) ≤ G)
    (x₃ : powNorm 2 (fun x ↦ ‖χ₃ x‖) ≤ G)
    (hrq : 8 * r * (4 * (2 * Λ + 3) * √(A / q * c₁) + G) ≤ A * q / 32) :
    |rightDers [fun e ↦ j ((Y₃ + latticeGrad4D χ₃) e), fun e ↦ j ((Y₁ + latticeGrad4D χ₁) e),
        fun e ↦ j ((Y₂ + latticeGrad4D χ₂) e)] F U| ≤
      3045 * ((∑ z, w z * centredNorm z) + 1) ^ 2 * A ^ 3 * q * B₃ +
        lowOrderConst w r Λ A q G * B₂ := by
  have hA : 0 ≤ A := h₁.curl_nonneg
  have hG0 : 0 ≤ G := (powNorm_nonneg 2 _).trans x₁
  have hn0 : 0 < n := by
    by_contra h
    rw [not_lt] at h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hq.le h
    linarith
  have hΛ0 := aspect_nonneg hn0 hΛ
  have hAq : 0 ≤ A * q := mul_nonneg hA hq.le
  have hAq' : 0 ≤ A / q := div_nonneg hA hq.le
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr (0, 0))
  obtain ⟨φ₁, n₁⟩ := exists_directionNorms hU j hj hr hn0 hN hΛ h₁ l₁ x₁
  obtain ⟨φ₂, n₂⟩ := exists_directionNorms hU j hj hr hn0 hN hΛ h₂ l₂ x₂
  obtain ⟨φ₃, n₃⟩ := exists_directionNorms hU j hj hr hn0 hN hΛ h₃ l₃ x₃
  set D := 8 * r * (4 * (2 * Λ + 3) * √(A / q * c₁) + G) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmain := abs_rightDers_three_le_of_norms hF hU (ρ := fun _ ↦ r) hr (fun _ ↦ le_rfl) hw hB₂
    hB₃ hd hb2 hb3 hdef (fun e ↦ hj _) (fun e ↦ hj _) (fun e ↦ hj _) n₁ n₂ n₃
  set W : ℝ := ∑ z, w z * centredNorm z with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hw z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hB0 : 0 ≤ ∑ e, belowWeight w r e := Finset.sum_nonneg fun e _ ↦ belowWeight_nonneg hw r e
  have hV0 : 0 ≤ ∑ z, w z := Finset.sum_nonneg fun z _ ↦ hw z
  -- one over the side
  have hinv : 1 / n ≤ q := by
    rw [div_le_iff₀ hn0]
    exact hn
  have e4 : A * q ≤ A := mul_le_of_le_one_right hA hq1
  have e5 : A ≤ A / q := by
    rw [le_div_iff₀ hq]
    exact e4
  have e1 : 8 * (A / q) / n ≤ 8 * A := by
    have h1 : 8 * (A / q) / n = 8 * (A / q) * (1 / n) := by ring
    have h2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hAq')
    have h3 : 8 * (A / q) * q = 8 * A := by rw [mul_assoc, div_mul_cancel₀ A hq.ne']
    rw [h1]
    linarith
  have e2 : 4 * A / n ≤ 4 * (A * q) := by
    have h1 : 4 * A / n = 4 * A * (1 / n) := by ring
    have h2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA)
    rw [h1]
    linarith
  -- the sizes of the directions
  have s0 : 0 ≤ 2 * (A / q) + D := by positivity
  have v0 : 0 ≤ 8 * (A / q) / n + 12 * A + D := by positivity
  have s1 : 2 * (A / q) + D ≤ 3 * (A / q) := by linarith
  have v1 : 8 * (A / q) / n + 12 * A + D ≤ 21 * A := by linarith
  have g1 : 4 * A + 32 * D ≤ 5 * A := by linarith
  have k1 : 4 * A / n + 24 * (A * q) + 32 * D ≤ 29 * (A * q) := by linarith
  have o1 : 2 * (A / q) + 8 * G ≤ 3 * (A / q) + 8 * G := by linarith
  have s2 : 2 * (A / q) + D ≤ 3 * (A / q) + 8 * G := by linarith
  have o0 : 0 ≤ 2 * (A / q) + 8 * G := by positivity
  have t0 : 0 ≤ (16 * Λ + 26) * (A / q) + 12 * G := by positivity
  -- the main term
  have f2 : W * (4 * A / n + 24 * (A * q) + 32 * D) +
      d * (8 * (A / q) / n + 12 * A + D) ≤ 29 * (A * q) * (W + 1) := by
    have h2 := mul_le_mul_of_nonneg_left k1 hW0
    have h3 := mul_le_mul_of_nonneg_left v1 hd
    have h4 := mul_le_mul_of_nonneg_right hdq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 21) hA)
    linarith
  have f3 : W * (4 * A + 32 * D) + d * (2 * (A / q) + D) ≤ 5 * A * (W + 1) := by
    have h2 := mul_le_mul_of_nonneg_left g1 hW0
    have h3 := mul_le_mul_of_nonneg_left s1 hd
    have h4 := mul_le_mul_of_nonneg_right hdq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hAq')
    have h5 : q * (3 * (A / q)) = 3 * A := by field_simp
    linarith
  have z2 : 0 ≤ W * (4 * A / n + 24 * (A * q) + 32 * D) +
      d * (8 * (A / q) / n + 12 * A + D) := by positivity
  have z3 : 0 ≤ W * (4 * A + 32 * D) + d * (2 * (A / q) + D) := by positivity
  have hprod := mul_le_mul_of_nonneg_left (prod_three_le_prod_three v1 f2 f3 v0 z2 z3) hB₃
  -- the terms of the second order
  have p2 := mul_le_mul_of_nonneg_left (prod_three_le_prod_three s1 v1 v1 s0 v0 v0)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hB₂) hB0)
  have o2 : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ 3 * (A / q) + 8 * G → y ≤ 3 * (A / q) + 8 * G →
      x * y ≤ (3 * (A / q) + 8 * G) ^ 2 := by
    intro x y hx0 hy0 hx hy
    rw [sq]
    exact mul_le_mul hx hy hy0 (hx0.trans hx)
  have p3 : ((16 * Λ + 26) * (A / q) + 12 * G) * ((2 * (A / q) + D) * (2 * (A / q) + D)) +
        ((16 * Λ + 26) * (A / q) + 12 * G) * ((2 * (A / q) + D) * (2 * (A / q) + 8 * G)) +
        ((16 * Λ + 26) * (A / q) + 12 * G) * ((2 * (A / q) + 8 * G) * (2 * (A / q) + 8 * G)) ≤
      3 * (((16 * Λ + 26) * (A / q) + 12 * G) * (3 * (A / q) + 8 * G) ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left (o2 s0 s0 s2 s2) t0
    have a2 := mul_le_mul_of_nonneg_left (o2 s0 o0 s2 o1) t0
    have a3 := mul_le_mul_of_nonneg_left (o2 o0 o0 o1 o1) t0
    linarith
  have p4 := mul_le_mul_of_nonneg_left p3
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hB₂ hV0))
  refine hmain.trans ((add_le_add (add_le_add hprod p2) p4).trans (le_of_eq ?_))
  unfold lowOrderConst
  ring

end Contract

end

end Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D
