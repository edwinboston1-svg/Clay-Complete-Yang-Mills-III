/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
/-!
# The error of the share with changes of mean zero, and covariances of sums of local terms

Namespace
`Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D`.

## What it binds

The error of the share of a rung in a moving frame (root 2048,
`excess_energy_second_difference_moving_le`), the box mean `boxProbExpect` and the covariance
`boxCov` of the chart law of a box, and the virial defect and the face defect of root 1982.

## What it proves

1. `boxProbExpect_add_const_potential`, `virialDefect_add_const`, `faceDefect_add_const`: a
   constant added to the potential leaves the box mean; a constant added to an energy and to
   its level leaves the virial defect; a constant added to an energy leaves the face defect.
2. `excess_energy_second_difference_moving_centred_le`: THE ERROR OF THE SHARE, THE CHANGES OF
   MEAN ZERO. When the potentials `κ wp`, `κ wm` are `κ w₀ - t Up`, `κ w₀ - t Um` up to
   constants and `Up`, `Um` have the mean zero under the box mean of `κ w₀`: the second
   difference of the mean excess energy is at most the second difference of the face defects
   over `2 κ` plus half of `(c₂ + c₃ + m₂ + 2 c₄) t ^ 2 + (768 a b ^ 3 + 192 a₁ b ^ 2) t ^ 3`.
   The covariances of the virial defect with `Up`, `Um` themselves are not asked.
3. `boxProbExpect_zero`, `boxProbExpect_sum`, `boxCov_zero_right`, `boxCov_sum_right`,
   `boxCov_sum_left`, `abs_boxCov_sum_sum_le`, `abs_boxProbExpect_sum_le`: the box mean and the
   covariance are additive over finite sums; THE COVARIANCE OF TWO SUMS OF LOCAL TERMS is at
   most the sum over the pairs of bounds of the covariances of the pairs.

## Its place

A change of the potential under a move of the coarse field is a sum of local terms over the
region; its mean under the base law is removed by a constant, which changes no box mean, no
virial defect and no face defect. Statement 2 is root 2048 in that form. What it asks is then
`c₂`, `c₃`, `c₄` and `m₂`: covariances and a mean of sums of local terms, which statement 3
carries to the pairs of local terms. It works towards the dial share errors `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension and every box (`lo < hi` for statement 2); continuous functions; for
statement 2 energies that are differentiable at every point with continuous derivatives and
`κ > 0`; every finite family of local terms.
-/

set_option autoImplicit false

namespace Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D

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

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

/-! ## Section 1. A constant added to the potential or to the energy -/

/-- **A constant added to the potential leaves the box mean.** -/
theorem boxProbExpect_add_const_potential {Q φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hφ : Continuous φ) (k : ℝ) :
    boxProbExpect D lo hi (fun x ↦ Q x + k) φ = boxProbExpect D lo hi Q φ := by
  have hE : Continuous fun x ↦ Real.exp (-Q x) := Real.continuous_exp.comp hQ.neg
  have e1 : (fun x ↦ φ x * Real.exp (-(Q x + k))) =
      fun x ↦ Real.exp (-k) * (φ x * Real.exp (-Q x)) := by
    funext x
    rw [neg_add, Real.exp_add]
    ring
  have e2 : (fun x : Fin D → ℝ ↦ Real.exp (-(Q x + k))) =
      fun x ↦ Real.exp (-k) * Real.exp (-Q x) := by
    funext x
    rw [neg_add, Real.exp_add]
    ring
  unfold boxProbExpect
  rw [e1, e2, boxIterIntegral_const_mul_left D lo hi (Real.exp (-k))
      (f := fun x ↦ φ x * Real.exp (-Q x)) (hφ.mul hE),
    boxIterIntegral_const_mul_left D lo hi (Real.exp (-k)) (f := fun x ↦ Real.exp (-Q x)) hE]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- The virial defect of an energy and a level moved by one constant. -/
theorem virialDefect_add_const {n : ℕ} (w : (Fin (n + 1) → ℝ) → ℝ)
    (w' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : Fin (n + 1) → ℝ) (m k : ℝ) :
    virialDefect (fun x ↦ w x + k) w' c (m + k) = virialDefect w w' c m := by
  funext x
  unfold virialDefect
  ring

/-- The face defect of an energy moved by a constant. -/
theorem faceDefect_add_const {n : ℕ} (κ : ℝ) (w : (Fin (n + 1) → ℝ) → ℝ)
    (c : Fin (n + 1) → ℝ) (k : ℝ) :
    faceDefect lo hi κ (fun x ↦ w x + k) c = faceDefect lo hi κ w c := by
  have e : ∀ z : ℝ, Real.exp (-(κ * (z + k))) = Real.exp (-(κ * k)) * Real.exp (-(κ * z)) := by
    intro z
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac : ∀ p q A B E : ℝ, p * (E * A) - q * (E * B) = E * (p * A - q * B) := by
    intro p q A B E
    ring
  unfold faceDefect
  simp only [e, MeasureTheory.integral_const_mul, hfac]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-! ## Section 2. The error of the share with the changes of the potential of mean zero -/

/-- **The error of the share in a moving frame, the changes of the potential of mean zero.**
    The potentials `κ wp`, `κ wm` are `κ w₀ - t Up`, `κ w₀ - t Um` up to the constants `kp`,
    `km`, and `Up`, `Um` have the mean zero under the box mean of `κ w₀`. The second
    difference of the mean excess energy is at most the second difference of the face defects
    over `2 κ`, plus half of `(c₂ + c₃ + m₂ + 2 c₄) t ^ 2 + (768 a b ^ 3 + 192 a₁ b ^ 2) t ^ 3`:
    the covariances of the virial defect with `Up`, `Um` do not enter. -/
theorem excess_energy_second_difference_moving_centred_le {n : ℕ} {κ : ℝ} (h : lo < hi)
    (hκ : 0 < κ) {w₀ wp wm : (Fin (n + 1) → ℝ) → ℝ}
    {w₀' wp' wm' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (h₀ : ∀ x, HasFDerivAt w₀ (w₀' x) x) (h₀' : Continuous w₀')
    (hp : ∀ x, HasFDerivAt wp (wp' x) x) (hp' : Continuous wp')
    (hm : ∀ x, HasFDerivAt wm (wm' x) x) (hm' : Continuous wm')
    (c : Fin (n + 1) → ℝ) (m₀ mp mm kp km : ℝ)
    {δp δm φ₂ Up Um U₂ : (Fin (n + 1) → ℝ) → ℝ}
    (hδp : Continuous δp) (hδm : Continuous δm) (hφ₂ : Continuous φ₂)
    (hUp : Continuous Up) (hUm : Continuous Um) (hU₂ : Continuous U₂)
    {a a₁ b t c₂ c₃ c₄ m₂ : ℝ} (ht : 0 < t) (hb : 0 < b) (htb : t * b ≤ 1 / 8)
    (hwp : ∀ x, κ * wp x = κ * w₀ x - t * Up x + kp)
    (hwm : ∀ x, κ * wm x = κ * w₀ x - t * Um x + km)
    (hvp : ∀ x, virialDefect wp wp' c mp x = virialDefect w₀ w₀' c m₀ x + t * δp x)
    (hvm : ∀ x, virialDefect wm wm' c mm x = virialDefect w₀ w₀' c m₀ x + t * δm x)
    (ha : ∀ x ∈ boxSet (n + 1) lo hi, |virialDefect w₀ w₀' c m₀ x| ≤ a)
    (hap : ∀ x ∈ boxSet (n + 1) lo hi, |δp x| ≤ a₁)
    (ham : ∀ x ∈ boxSet (n + 1) lo hi, |δm x| ≤ a₁)
    (hbp : ∀ x ∈ boxSet (n + 1) lo hi, |Up x| ≤ b)
    (hbm : ∀ x ∈ boxSet (n + 1) lo hi, |Um x| ≤ b)
    (hsum : ∀ x, Up x + Um x = t * U₂ x) (hδsum : ∀ x, δp x + δm x = t * φ₂ x)
    (hep : boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) Up = 0)
    (hem : boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) Um = 0)
    (h₂ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) U₂| ≤ c₂)
    (hp₃ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀)
      (fun x ↦ Up x * Up x)| ≤ c₃)
    (hm₃ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀)
      (fun x ↦ Um x * Um x)| ≤ c₃)
    (hp₄ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) δp Up| ≤ c₄)
    (hm₄ : |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) δm Um| ≤ c₄)
    (hm₂ : |boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) φ₂| ≤ m₂) :
    |boxProbExpect (n + 1) lo hi (fun x ↦ κ * wp x) (fun x ↦ wp x - mp) +
        boxProbExpect (n + 1) lo hi (fun x ↦ κ * wm x) (fun x ↦ wm x - mm) -
        2 * boxProbExpect (n + 1) lo hi (fun x ↦ κ * w₀ x) (fun x ↦ w₀ x - m₀)| ≤
      |faceDefect lo hi κ wp c + faceDefect lo hi κ wm c - 2 * faceDefect lo hi κ w₀ c| /
          (2 * κ) +
        ((c₂ + c₃ + m₂ + 2 * c₄) * t ^ 2 + (768 * a * b ^ 3 + 192 * a₁ * b ^ 2) * t ^ 3) / 2 := by
  have hkp : κ * (kp / κ) = kp := by field_simp
  have hkm : κ * (km / κ) = km := by field_simp
  have hwpc : Continuous wp := continuous_iff_continuousAt.mpr fun x ↦ (hp x).continuousAt
  have hwmc : Continuous wm := continuous_iff_continuousAt.mpr fun x ↦ (hm x).continuousAt
  have hQpc : Continuous fun x ↦ κ * wp x := continuous_const.mul hwpc
  have hQmc : Continuous fun x ↦ κ * wm x := continuous_const.mul hwmc
  have hfpc : Continuous fun x ↦ wp x - mp := hwpc.sub continuous_const
  have hfmc : Continuous fun x ↦ wm x - mm := hwmc.sub continuous_const
  -- the two energies moved by constants
  have hp2 : ∀ x, HasFDerivAt (fun x ↦ wp x + -(kp / κ)) (wp' x) x :=
    fun x ↦ (hp x).add_const _
  have hm2 : ∀ x, HasFDerivAt (fun x ↦ wm x + -(km / κ)) (wm' x) x :=
    fun x ↦ (hm x).add_const _
  have hwp2 : ∀ x, κ * (wp x + -(kp / κ)) = κ * w₀ x - t * Up x := fun x ↦ by
    rw [mul_add, mul_neg, hkp, hwp x]
    ring
  have hwm2 : ∀ x, κ * (wm x + -(km / κ)) = κ * w₀ x - t * Um x := fun x ↦ by
    rw [mul_add, mul_neg, hkm, hwm x]
    ring
  have hvp2 : ∀ x, virialDefect (fun x ↦ wp x + -(kp / κ)) wp' c (mp + -(kp / κ)) x =
      virialDefect w₀ w₀' c m₀ x + t * δp x := fun x ↦ by
    rw [virialDefect_add_const]
    exact hvp x
  have hvm2 : ∀ x, virialDefect (fun x ↦ wm x + -(km / κ)) wm' c (mm + -(km / κ)) x =
      virialDefect w₀ w₀' c m₀ x + t * δm x := fun x ↦ by
    rw [virialDefect_add_const]
    exact hvm x
  have key := excess_energy_second_difference_moving_le h hκ h₀ h₀' hp2 hp' hm2 hm' c m₀
    (mp + -(kp / κ)) (mm + -(km / κ)) hδp hδm hφ₂ hUp hUm hU₂ ht hb htb hwp2 hwm2 hvp2 hvm2
    ha hap ham hbp hbm hsum hδsum (e := 0) (by rw [hep, abs_zero]) (by rw [hem, abs_zero]) h₂
    (le_max_left _ _) (le_max_right _ _) hp₃ hm₃ hp₄ hm₄ hm₂
  -- back to the energies themselves
  have f1p : (fun x ↦ κ * (wp x + -(kp / κ))) = fun x ↦ κ * wp x + -kp := by
    funext x
    rw [mul_add, mul_neg, hkp]
  have f1m : (fun x ↦ κ * (wm x + -(km / κ))) = fun x ↦ κ * wm x + -km := by
    funext x
    rw [mul_add, mul_neg, hkm]
  have f2p : (fun x ↦ wp x + -(kp / κ) - (mp + -(kp / κ))) = fun x ↦ wp x - mp := by
    funext x
    ring
  have f2m : (fun x ↦ wm x + -(km / κ) - (mm + -(km / κ))) = fun x ↦ wm x - mm := by
    funext x
    ring
  have e0 : c₂ + c₃ + 2 * 0 * max
      |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) Up|
      |boxCov (n + 1) lo hi (fun x ↦ κ * w₀ x) (virialDefect w₀ w₀' c m₀) Um| + m₂ + 2 * c₄ =
      c₂ + c₃ + m₂ + 2 * c₄ := by ring
  rw [f1p, f1m, f2p, f2m,
    boxProbExpect_add_const_potential hQpc hfpc (-kp),
    boxProbExpect_add_const_potential hQmc hfmc (-km),
    faceDefect_add_const κ wp c (-(kp / κ)), faceDefect_add_const κ wm c (-(km / κ)), e0] at key
  exact key

/-! ## Section 3. Covariances of sums of local terms -/

theorem boxProbExpect_zero {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) :
    boxProbExpect D lo hi Q (fun _ ↦ (0 : ℝ)) = 0 := by
  have h := boxProbExpect_const_mul (D := D) (a := lo) (b := hi) (φ := fun _ ↦ (0 : ℝ)) hQ
    continuous_const 0
  simpa using h

/-- The box mean of a finite sum. -/
theorem boxProbExpect_sum {ι : Type*} (s : Finset ι) {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (φ : ι → (Fin D → ℝ) → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i)) :
    boxProbExpect D lo hi Q (fun x ↦ ∑ i ∈ s, φ i x) =
      ∑ i ∈ s, boxProbExpect D lo hi Q (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boxProbExpect_zero (D := D) (lo := lo) (hi := hi) hQ
  | insert i s hnot ih =>
    have hc : Continuous fun x ↦ ∑ j ∈ s, φ j x :=
      continuous_finsetSum s fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have e : (fun x ↦ ∑ j ∈ insert i s, φ j x) = fun x ↦ φ i x + ∑ j ∈ s, φ j x := by
      funext x
      rw [Finset.sum_insert hnot]
    rw [e, boxProbExpect_add hQ (hφ i (Finset.mem_insert_self i s)) hc,
      Finset.sum_insert hnot, ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)]

theorem boxCov_zero_right {Q φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (hφ : Continuous φ) :
    boxCov D lo hi Q φ (fun _ ↦ (0 : ℝ)) = 0 := by
  have h := boxCov_const_mul_right (D := D) (lo := lo) (hi := hi) hQ hφ
    (continuous_const : Continuous fun _ : Fin D → ℝ ↦ (0 : ℝ)) 0
  simpa using h

/-- The covariance is additive over a finite sum in its second function. -/
theorem boxCov_sum_right {ι : Type*} (s : Finset ι) {Q φ : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hφ : Continuous φ) (V : ι → (Fin D → ℝ) → ℝ)
    (hV : ∀ i ∈ s, Continuous (V i)) :
    boxCov D lo hi Q φ (fun x ↦ ∑ i ∈ s, V i x) = ∑ i ∈ s, boxCov D lo hi Q φ (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boxCov_zero_right (D := D) (lo := lo) (hi := hi) hQ hφ
  | insert i s hnot ih =>
    have hc : Continuous fun x ↦ ∑ j ∈ s, V j x :=
      continuous_finsetSum s fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)
    have e : (fun x ↦ ∑ j ∈ insert i s, V j x) = fun x ↦ V i x + ∑ j ∈ s, V j x := by
      funext x
      rw [Finset.sum_insert hnot]
    rw [e, boxCov_add_right hQ hφ (hV i (Finset.mem_insert_self i s)) hc,
      Finset.sum_insert hnot, ih fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)]

/-- The covariance is additive over a finite sum in its first function. -/
theorem boxCov_sum_left {ι : Type*} (s : Finset ι) {Q V : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (φ : ι → (Fin D → ℝ) → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i))
    (hV : Continuous V) :
    boxCov D lo hi Q (fun x ↦ ∑ i ∈ s, φ i x) V = ∑ i ∈ s, boxCov D lo hi Q (φ i) V := by
  rw [boxCov_comm, boxCov_sum_right s hQ hV φ hφ]
  exact Finset.sum_congr rfl fun i _ ↦ boxCov_comm Q V (φ i)

/-- **The covariance of two sums of local terms from the covariances of the pairs.** -/
theorem abs_boxCov_sum_sum_le {ι ι' : Type*} (s : Finset ι) (r : Finset ι')
    {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (φ : ι → (Fin D → ℝ) → ℝ)
    (V : ι' → (Fin D → ℝ) → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i))
    (hV : ∀ j ∈ r, Continuous (V j)) (c : ι → ι' → ℝ)
    (hc : ∀ i ∈ s, ∀ j ∈ r, |boxCov D lo hi Q (φ i) (V j)| ≤ c i j) :
    |boxCov D lo hi Q (fun x ↦ ∑ i ∈ s, φ i x) (fun x ↦ ∑ j ∈ r, V j x)| ≤
      ∑ i ∈ s, ∑ j ∈ r, c i j := by
  have hVc : Continuous fun x ↦ ∑ j ∈ r, V j x := continuous_finsetSum r hV
  rw [boxCov_sum_left s hQ φ hφ hVc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i his ↦ ?_)
  rw [boxCov_sum_right r hQ (hφ i his) V hV]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hjr ↦ hc i his j hjr)

/-- The mean of a sum of local terms from the means of the terms. -/
theorem abs_boxProbExpect_sum_le {ι : Type*} (s : Finset ι) {Q : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (φ : ι → (Fin D → ℝ) → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i))
    (c : ι → ℝ) (hc : ∀ i ∈ s, |boxProbExpect D lo hi Q (φ i)| ≤ c i) :
    |boxProbExpect D lo hi Q (fun x ↦ ∑ i ∈ s, φ i x)| ≤ ∑ i ∈ s, c i := by
  rw [boxProbExpect_sum s hQ φ hφ]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hc)

end

end Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
