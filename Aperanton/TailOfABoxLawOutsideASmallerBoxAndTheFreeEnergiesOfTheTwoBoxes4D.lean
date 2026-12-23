/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D
import Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D

/-!
# The tail of a box law outside a smaller box, and the free energies of the two boxes

Namespace `Aperanton.TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The box `boxSet`, the iterated integral `boxIterIntegral` as a set integral
(`boxIterIntegral_eq_setIntegral`), the free energy `boxFreeEnergy` of a box and the second
difference `freeSecondDiffFam` of the free energies of three families (root 2057).

## What it proves

For a continuous potential `W` on `ℝ ^ D` that on the box `[-r, r] ^ D` is strongly midpoint
convex with a modulus `κ ≥ 0` and has `W 0 - η ≤ W x` (the centre is a point of minimum up to
`η`), and `0 ≤ ρ ≤ r`:

1. `exp_neg_double_le`: at a point `y` with `2 y` in the box and one coordinate beyond
   `ρ / 2`: `exp (-W (2 y)) ≤ exp (η - κ ρ ^ 2 / 4) exp (-W y)`.
2. `setIntegral_diff_box_le`: THE TAIL. The integral of `exp (-W)` over the box less the box
   of the radius `ρ` is at most `2 ^ D exp (η - κ ρ ^ 2 / 4)` times its integral over the box.
   No derivative of `W` and no bound of `W` from above enter.
3. `boxFreeEnergy_small_sub_nonneg_le`: THE TWO FREE ENERGIES. If
   `2 ^ D exp (η - κ ρ ^ 2 / 4) ≤ δ < 1`, the free energy of the box of the radius `ρ` less
   that of the box of the radius `r` lies in `[0, -log (1 - δ)]`.
4. `abs_freeSecondDiffFam_small_sub_le`: for three families of such potentials at one dial,
   the second differences of the free energies on the two boxes differ by at most
   `2 (-log (1 - δ))`.

## The field it works towards

The join of the boxes of the radius `R / sqrt κ` of the law in the dial (roots 2223, 2226,
and the root after them) with the whole chart box: the first of the three statements that the
moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626) takes from the law.

## Domain of the theorems

Every dimension `D`, every continuous potential, every `0 ≤ ρ ≤ r` with `0 < r` (statement
3: `0 < ρ`), every modulus `κ ≥ 0` and every `η`.
-/

set_option autoImplicit false

namespace Aperanton.TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix Pointwise
open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
open Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open scoped Pointwise
open Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D

variable {D : ℕ}

/-! ## Section 1. The pointwise bound under the doubling of a point -/

/-- **The potential at the double of a point.** For a potential that on the box is strongly
    midpoint convex with the modulus `κ ≥ 0` and has `W 0 - η ≤ W x`: at a point `y` with
    `2 y` in the box and one coordinate beyond `ρ / 2` in absolute value, `0 ≤ ρ`:
    `exp (-W (2 y)) ≤ exp (η - κ ρ ^ 2 / 4) exp (-W y)`. -/
theorem exp_neg_double_le {W : (Fin D → ℝ) → ℝ} {r κ η ρ : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (hρ : 0 ≤ ρ)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hmin : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → W 0 - η ≤ W x)
    {y : Fin D → ℝ} (hy : ∀ i, 2 * y i ∈ Set.Icc (-r) r) (hout : ∃ i, ρ / 2 < |y i|) :
    Real.exp (-W ((2 : ℝ) • y)) ≤ Real.exp (η - κ * ρ ^ 2 / 4) * Real.exp (-W y) := by
  have e0 : (2 : ℝ) • y = fun i ↦ 2 * y i := by
    funext i
    simp
  have h0 : ∀ i : Fin D, (0 : Fin D → ℝ) i ∈ Set.Icc (-r) r := fun _ ↦
    ⟨by simpa using hr, by simpa using hr⟩
  have hyb : ∀ i, y i ∈ Set.Icc (-r) r := by
    intro i
    have h := hy i
    rw [Set.mem_Icc] at h ⊢
    constructor
    · linarith only [h.1, hr]
    · linarith only [h.2, hr]
  have hs := hsc (fun i ↦ 2 * y i) 0 hy h0
  have e1 : (fun i ↦ (2 * y i + (0 : Fin D → ℝ) i) / 2) = y := by
    funext i
    simp
  have e2 : ∑ i : Fin D, (2 * y i - (0 : Fin D → ℝ) i) ^ 2 = 4 * ∑ i : Fin D, y i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.zero_apply, sub_zero]
    ring
  rw [e1, e2] at hs
  have hm := hmin y hyb
  obtain ⟨i₀, hi₀⟩ := hout
  have hsq : (ρ / 2) ^ 2 ≤ y i₀ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ρ / 2) hi₀.le 2
    rwa [sq_abs] at h
  have hsum : y i₀ ^ 2 ≤ ∑ i : Fin D, y i ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ y i ^ 2) (fun i _ ↦ sq_nonneg (y i))
      (Finset.mem_univ i₀)
  have hκS : κ * (ρ / 2) ^ 2 ≤ κ * ∑ i : Fin D, y i ^ 2 :=
    mul_le_mul_of_nonneg_left (hsq.trans hsum) hκ
  rw [e0, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith only [hs, hm, hκS]

/-! ## Section 2. The tail of the box law outside a smaller box -/

/-- **THE TAIL OF A BOX LAW OUTSIDE A SMALLER BOX.** For a continuous potential that on the
    box `[-r, r] ^ D` is strongly midpoint convex with the modulus `κ ≥ 0` and has
    `W 0 - η ≤ W x`, and `0 ≤ ρ`: the integral of `exp (-W)` over the box less the box of the
    radius `ρ` is at most `2 ^ D exp (η - κ ρ ^ 2 / 4)` times its integral over the box. -/
theorem setIntegral_diff_box_le {W : (Fin D → ℝ) → ℝ} (hW : Continuous W) {r κ η ρ : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hmin : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → W 0 - η ≤ W x) :
    ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) ≤
      2 ^ D * (Real.exp (η - κ * ρ ^ 2 / 4) * ∫ x in boxSet D (-r) r, Real.exp (-W x)) := by
  have hf : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  have hBm : ∀ a b : ℝ, MeasurableSet (boxSet D a b) := fun a b ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hBc : IsCompact (boxSet D (-r) r) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint : IntegrableOn (fun x : Fin D → ℝ ↦ Real.exp (-W x)) (boxSet D (-r) r) :=
    hf.continuousOn.integrableOn_compact hBc
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hSm : MeasurableSet ((2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ)) :=
    ((hBm _ _).diff (hBm _ _)).const_smul₀ _
  have hmem : ∀ y ∈ (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ),
      (∀ i, 2 * y i ∈ Set.Icc (-r) r) ∧ ∃ i, ρ / 2 < |y i| := by
    intro y hy
    have hy2 : (2 : ℝ) • y ∈ boxSet D (-r) r \ boxSet D (-ρ) ρ :=
      (Set.mem_inv_smul_set_iff₀ h2 _ y).mp hy
    obtain ⟨hin, hnot⟩ := hy2
    have hin' : ∀ i, ((2 : ℝ) • y) i ∈ Set.Icc (-r) r := Set.mem_univ_pi.mp hin
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h := hin' i
      rwa [Pi.smul_apply, smul_eq_mul] at h
    · by_contra hcon
      have hcon' : ∀ i, |y i| ≤ ρ / 2 := fun i ↦ not_lt.mp fun h ↦ hcon ⟨i, h⟩
      apply hnot
      refine Set.mem_univ_pi.mpr fun i ↦ ?_
      have hi := abs_le.mp (hcon' i)
      rw [Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
      constructor
      · linarith only [hi.1]
      · linarith only [hi.2]
  have hsub : (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ) ⊆ boxSet D (-r) r := by
    intro y hy
    obtain ⟨h1, -⟩ := hmem y hy
    refine Set.mem_univ_pi.mpr fun i ↦ ?_
    have h := h1 i
    rw [Set.mem_Icc] at h ⊢
    constructor
    · linarith only [h.1, hr]
    · linarith only [h.2, hr]
  have hdil : ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) =
      2 ^ D * ∫ y in (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ),
        Real.exp (-W ((2 : ℝ) • y)) := by
    have h := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (MeasureTheory.volume : Measure (Fin D → ℝ)) (fun x ↦ Real.exp (-W x))
      ((2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ)) (two_pos : (0 : ℝ) < 2)
    rw [smul_inv_smul₀ h2, Module.finrank_fin_fun, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero D h2), one_mul]
  have hc2 : Continuous fun y : Fin D → ℝ ↦ Real.exp (-W ((2 : ℝ) • y)) :=
    hf.comp (continuous_const_smul (2 : ℝ))
  have hle : ∫ y in (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ),
        Real.exp (-W ((2 : ℝ) • y)) ≤
      ∫ y in (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ),
        Real.exp (η - κ * ρ ^ 2 / 4) * Real.exp (-W y) := by
    refine MeasureTheory.setIntegral_mono_on
      ((hc2.continuousOn.integrableOn_compact hBc).mono_set hsub)
      ((hint.mono_set hsub).const_mul _) hSm fun y hy ↦ ?_
    exact exp_neg_double_le hκ hr hρ hsc hmin (hmem y hy).1 (hmem y hy).2
  have hconst : ∫ y in (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ),
        Real.exp (η - κ * ρ ^ 2 / 4) * Real.exp (-W y) =
      Real.exp (η - κ * ρ ^ 2 / 4) *
        ∫ y in (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ), Real.exp (-W y) :=
    MeasureTheory.integral_const_mul _ _
  have hmono : ∫ y in (2 : ℝ)⁻¹ • (boxSet D (-r) r \ boxSet D (-ρ) ρ), Real.exp (-W y) ≤
      ∫ y in boxSet D (-r) r, Real.exp (-W y) :=
    MeasureTheory.setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos (-W y)).le) hsub.eventuallyLE
  have h2D : (0 : ℝ) ≤ 2 ^ D := by positivity
  have hE : 0 ≤ Real.exp (η - κ * ρ ^ 2 / 4) := (Real.exp_pos _).le
  rw [hdil]
  exact mul_le_mul_of_nonneg_left
    ((hle.trans (le_of_eq hconst)).trans (mul_le_mul_of_nonneg_left hmono hE)) h2D

/-! ## Section 3. The free energies of the two boxes -/

/-- **THE FREE ENERGIES OF A BOX AND OF A SMALLER BOX INSIDE IT.** For a continuous potential
    that on the box `[-r, r] ^ D` is strongly midpoint convex with the modulus `κ ≥ 0` and has
    `W 0 - η ≤ W x`, `0 < ρ ≤ r`, and `2 ^ D exp (η - κ ρ ^ 2 / 4) ≤ δ < 1`: the free energy of
    the box of the radius `ρ` less the free energy of the box of the radius `r` is at least
    zero and at most `-log (1 - δ)`. -/
theorem boxFreeEnergy_small_sub_nonneg_le {W : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    {r κ η ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hsc : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hmin : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → W 0 - η ≤ W x)
    (hδ : 2 ^ D * Real.exp (η - κ * ρ ^ 2 / 4) ≤ δ) (hδ1 : δ < 1) :
    0 ≤ boxFreeEnergy D (-ρ) ρ W - boxFreeEnergy D (-r) r W ∧
      boxFreeEnergy D (-ρ) ρ W - boxFreeEnergy D (-r) r W ≤ -Real.log (1 - δ) := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hlt_r : -r < r := by linarith only [hr]
  have hlt_ρ : -ρ < ρ := by linarith only [hρ]
  have hf : Continuous fun x : Fin D → ℝ ↦ Real.exp (-W x) := Real.continuous_exp.comp hW.neg
  have hZr : 0 < boxIterIntegral D (-r) r (fun x ↦ Real.exp (-W x)) :=
    boxPartition_pos hlt_r hW
  have hZρ : 0 < boxIterIntegral D (-ρ) ρ (fun x ↦ Real.exp (-W x)) :=
    boxPartition_pos hlt_ρ hW
  have zr_eq : boxIterIntegral D (-r) r (fun x ↦ Real.exp (-W x)) =
      ∫ x in boxSet D (-r) r, Real.exp (-W x) := boxIterIntegral_eq_setIntegral hlt_r.le D hf
  have zρ_eq : boxIterIntegral D (-ρ) ρ (fun x ↦ Real.exp (-W x)) =
      ∫ x in boxSet D (-ρ) ρ, Real.exp (-W x) := boxIterIntegral_eq_setIntegral hlt_ρ.le D hf
  have hBm : ∀ a b : ℝ, MeasurableSet (boxSet D a b) := fun a b ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hBc : IsCompact (boxSet D (-r) r) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint : IntegrableOn (fun x : Fin D → ℝ ↦ Real.exp (-W x)) (boxSet D (-r) r) :=
    hf.continuousOn.integrableOn_compact hBc
  have hsubB : boxSet D (-ρ) ρ ⊆ boxSet D (-r) r := by
    intro x hx
    have hx' : ∀ i, x i ∈ Set.Icc (-ρ) ρ := Set.mem_univ_pi.mp hx
    refine Set.mem_univ_pi.mpr fun i ↦ ?_
    have h := hx' i
    rw [Set.mem_Icc] at h ⊢
    constructor
    · linarith only [h.1, hρr]
    · linarith only [h.2, hρr]
  have hunion : ∫ x in boxSet D (-r) r, Real.exp (-W x) =
      (∫ x in boxSet D (-ρ) ρ, Real.exp (-W x)) +
        ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) := by
    have h := MeasureTheory.setIntegral_union
      (disjoint_sdiff_self_right (x := boxSet D (-ρ) ρ) (y := boxSet D (-r) r))
      ((hBm (-r) r).diff (hBm (-ρ) ρ)) (hint.mono_set hsubB)
      (hint.mono_set Set.sdiff_subset)
    rw [Set.union_sdiff_cancel hsubB] at h
    exact h
  have htail : ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) ≤
      2 ^ D * (Real.exp (η - κ * ρ ^ 2 / 4) * ∫ x in boxSet D (-r) r, Real.exp (-W x)) :=
    setIntegral_diff_box_le hW hκ hr.le hρ.le hsc hmin
  have hT0 : 0 ≤ ∫ x in boxSet D (-r) r \ boxSet D (-ρ) ρ, Real.exp (-W x) :=
    MeasureTheory.setIntegral_nonneg ((hBm _ _).diff (hBm _ _)) fun x _ ↦
      (Real.exp_pos (-W x)).le
  have hIr : 0 ≤ ∫ x in boxSet D (-r) r, Real.exp (-W x) := by
    rw [← zr_eq]
    exact hZr.le
  have hδZ : 2 ^ D * (Real.exp (η - κ * ρ ^ 2 / 4) *
        ∫ x in boxSet D (-r) r, Real.exp (-W x)) ≤
      δ * ∫ x in boxSet D (-r) r, Real.exp (-W x) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ hIr
  have hle : boxIterIntegral D (-ρ) ρ (fun x ↦ Real.exp (-W x)) ≤
      boxIterIntegral D (-r) r (fun x ↦ Real.exp (-W x)) := by
    rw [zr_eq, zρ_eq]
    linarith only [hunion, hT0]
  have hge : (1 - δ) * boxIterIntegral D (-r) r (fun x ↦ Real.exp (-W x)) ≤
      boxIterIntegral D (-ρ) ρ (fun x ↦ Real.exp (-W x)) := by
    rw [zr_eq, zρ_eq]
    linarith only [hunion, htail, hδZ]
  have h1δ : 0 < 1 - δ := by linarith only [hδ1]
  have hlog1 := Real.log_le_log hZρ hle
  have hlog2 := Real.log_le_log (mul_pos h1δ hZr) hge
  rw [Real.log_mul h1δ.ne' hZr.ne'] at hlog2
  unfold boxFreeEnergy
  constructor
  · linarith only [hlog1]
  · linarith only [hlog2]

/-- **THE SECOND DIFFERENCES OF THE FREE ENERGIES OF THREE FAMILIES ON THE TWO BOXES.** For
    three families of potentials that at the dial `β` are continuous, strongly midpoint convex
    on the box `[-r, r] ^ D` with the modulus `κ ≥ 0`, with the centre a point of minimum up
    to `η`, `0 < ρ ≤ r` and `2 ^ D exp (η - κ ρ ^ 2 / 4) ≤ δ < 1`: the second differences of
    the free energies on the box of the radius `ρ` and on the box of the radius `r` differ by
    at most `2 (-log (1 - δ))`. -/
theorem abs_freeSecondDiffFam_small_sub_le {Φm Φ₀ Φp : ℝ → (Fin D → ℝ) → ℝ} {β r κ η ρ δ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hcont : ∀ Φ : ℝ → (Fin D → ℝ) → ℝ, Φ = Φm ∨ Φ = Φ₀ ∨ Φ = Φp → Continuous (Φ β))
    (hsc : ∀ Φ : ℝ → (Fin D → ℝ) → ℝ, Φ = Φm ∨ Φ = Φ₀ ∨ Φ = Φp → ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → (∀ i, y i ∈ Set.Icc (-r) r) →
      Φ β (fun i ↦ (x i + y i) / 2) ≤
        (Φ β x + Φ β y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hmin : ∀ Φ : ℝ → (Fin D → ℝ) → ℝ, Φ = Φm ∨ Φ = Φ₀ ∨ Φ = Φp → ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r) r) → Φ β 0 - η ≤ Φ β x)
    (hδ : 2 ^ D * Real.exp (η - κ * ρ ^ 2 / 4) ≤ δ) (hδ1 : δ < 1) :
    |freeSecondDiffFam D (-ρ) ρ Φm Φ₀ Φp β - freeSecondDiffFam D (-r) r Φm Φ₀ Φp β| ≤
      2 * (-Real.log (1 - δ)) := by
  have hm := boxFreeEnergy_small_sub_nonneg_le (hcont Φm (Or.inl rfl)) hκ hρ hρr
    (hsc Φm (Or.inl rfl)) (hmin Φm (Or.inl rfl)) hδ hδ1
  have h0 := boxFreeEnergy_small_sub_nonneg_le (hcont Φ₀ (Or.inr (Or.inl rfl))) hκ hρ hρr
    (hsc Φ₀ (Or.inr (Or.inl rfl))) (hmin Φ₀ (Or.inr (Or.inl rfl))) hδ hδ1
  have hp := boxFreeEnergy_small_sub_nonneg_le (hcont Φp (Or.inr (Or.inr rfl))) hκ hρ hρr
    (hsc Φp (Or.inr (Or.inr rfl))) (hmin Φp (Or.inr (Or.inr rfl))) hδ hδ1
  unfold freeSecondDiffFam
  rw [abs_le]
  constructor
  · linarith only [hm.1, h0.2, hp.1]
  · linarith only [hm.2, h0.1, hp.2]

end

end Aperanton.TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D
