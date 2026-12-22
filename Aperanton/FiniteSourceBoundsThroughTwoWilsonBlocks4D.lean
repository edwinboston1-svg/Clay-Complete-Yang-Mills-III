/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D
import Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

/-!
# Finite source changes through two exact Wilson integrations

Apply the variance bound along the entire source interval. The two
logarithmic remainders have the same sign, so a difference pays only
the larger bound. For the annulus, choosing the inverse fourth power
as the source controls the error after the fourth-power rescaling.
-/
namespace Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.SignedSourcesOfTwoWilsonBlocks4D Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayYangMillsDefs Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

theorem log_window {S φ : Cfg N → ℝ} (hS : Continuous S) (hφ : Continuous φ)
    {c ρ : ℝ} (hρ : ∀ U, |φ U - c| ≤ ρ) {f : ℝ → ℝ}
    (he : ∀ u, f u = Real.log (expZ G (fun U ↦ S U + u * φ U))) (t : ℝ) :
    f t - f 0 - deriv f 0 * t ∈ Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  let m := fun u : ℝ ↦ expMean G (fun U ↦ S U + u * φ U) φ
  let v := fun u : ℝ ↦ expVar G (fun U ↦ S U + u * φ U) φ
  have hd (u : ℝ) : HasDerivAt f (m u) u := by
    rw [funext he]
    exact hasDerivAt_log_expZ_tilt G hS hφ u
  have hv (u : ℝ) : HasDerivAt m (v u) u := hasDerivAt_expMean_tilt G hS hφ hφ u
  have hc (u : ℝ) : Continuous (fun U ↦ S U + u * φ U) := hS.add (continuous_const.mul hφ)
  have hi := le_taylor_two_of_deriv2_le hd hv t (v := ρ ^ 2)
    (fun u _ ↦ expVar_le_sq_of_abs_sub_le G (hc u) hφ hρ)
  have lo := le_taylor_two_of_deriv2_le (g := fun u ↦ -f u) (g' := fun u ↦ -m u)
    (g'' := fun u ↦ -v u) (v := 0) (fun u ↦ (hd u).neg) (fun u ↦ (hv u).neg) t
    (fun u _ ↦ neg_nonpos.mpr (expVar_nonneg G (hc u) hφ))
  rw [(hd 0).deriv]
  constructor <;> linarith

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

theorem retained_window {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ) {c ρ : ℝ} (hρ : ∀ U, |φ U - c| ≤ ρ)
    (t : ℝ) (Z : Cfg L) :
    Real.log (retain M P s a b (fine s β φ t) Z) -
      Real.log (retain M P s a b (fine s β φ 0) Z) - readout M L P s β a b φ 0 φ Z * t ∈
        Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  rw [← (retain_log_derivative M L hP hs β a b hφ 0 Z).deriv]
  exact log_window (base_cont M L hP hs β a b Z) (hφ.comp hP) (c := c) (fun U ↦ hρ (P U))
    (f := fun u ↦ Real.log (retain M P s a b (fine s β φ u) Z))
    (fun u ↦ congrArg Real.log (retain_partition M L hP hs β a b hφ u Z)) t

theorem mass_window (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) {c ρ : ℝ} (hρ : ∀ U, |φ U - c| ≤ ρ) (t : ℝ) :
    logMass M L s β a b φ t - logMass M L s β a b φ 0 - twiceMean M L s β a b φ 0 φ * t ∈
      Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  rw [← (mass_response M L hs β a b hφ 0).deriv]
  exact log_window (continuous_wilsonAction4D_tilt G hs β) hφ hρ
    (f := logMass M L s β a b φ) (logMass_eq M L hs β a b hφ) t

theorem signed_mass_window (l : ℕ) [NeZero l] (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (a b : ℝ) {H : Cfg(boxHalf4D (4 * l)) → ℝ} {F : Cfg(boxFull4D (4 * l)) → ℝ}
    (hH : Continuous H) (hF : Continuous F) {ch cf x y : ℝ}
    (hh : ∀ U, |H U - ch| ≤ x) (hf : ∀ U, |F U - cf| ≤ y) (t : ℝ) :
    signedMass l s β a b H F t - swapDefect4D G s β (4 * l) -
      deriv (signedMass l s β a b H F) 0 * t ∈
        Set.Icc (-(y ^ 2 * t ^ 2 / 2)) (x ^ 2 * t ^ 2) := by
  rw [← signed_zero l hs hβ a b hH hF, (signed_response l hs β a b hH hF 0).deriv]
  unfold signedMass
  have h := mass_window (boxHalf4D (2 * l)) (boxHalf4D l) hs β a b hH hh t
  have f := mass_window (boxFull4D (2 * l)) (boxFull4D l) hs β a b hF hf t
  constructor <;> linarith only [h.1, h.2, f.1, f.2]

variable {n : ℕ} [NeZero n]

theorem ball_window (hs : Continuous s) (β a b : ℝ) (r : ℕ) (W : Cfg(cube4 n))
    {φ : Cfg(cube4 n) → ℝ} (hφ : Continuous φ) {c ρ : ℝ} (hρ : ∀ U, |φ U - c| ≤ ρ)
    (t : ℝ) :
    ballLog M L s β a b r W φ t - ballLog M L s β a b r W φ 0 -
      ballCondExpect G s β n r 0 φ W * t ∈ Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  have hp := freeze_cont r W
  rw [← (ball_response M L hs β a b r W hφ).deriv]
  exact log_window ((continuous_wilsonAction4D_tilt G hs β).comp hp) (hφ.comp hp)
    (c := c) (fun U ↦ hρ (freeze r W U)) (f := ballLog M L s β a b r W φ)
    (fun u ↦ congrArg Real.log (retain_mass M L hp hs a b (fine_cont hs β hφ u))) t

theorem annulus_window {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β a b : ℝ) {R : ℕ} (hR : 0 < R) (W : Cfg(cube4 n)) (t : ℝ) :
    |annulusLog M L F.wilsonPlaq β a b R W t - annulusLog M L F.wilsonPlaq β a b R W 0 -
      annulusCondCentred G F.wilsonPlaq β n R (plaqCubeCellField F.wilsonPlaq) 0 W * t| ≤
        t ^ 2 / 2 := by
  let s := F.wilsonPlaq
  let φ := plaqCubeCellField s (N := cube4 n) 0
  have hs : Continuous s := continuous_charPlaq G F.rep
  have hφ : Continuous φ := continuous_plaqCubeCellField hs 0
  have hb := abs_wilsonPlaq_le_and_one_pos F
  have hc : ∀ U, |φ U - 0| ≤ 1 := fun U ↦ by
    rw [sub_zero]
    exact abs_plaqCubeCellField_le _ hb.1 hb.2 0 U
  have hm := mass_window M L hs β a b hφ hc t
  rw [twiceMean_eq M L hs β a b hφ 0 hφ] at hm
  simp only [zero_mul, add_zero, one_pow] at hm
  have hd (r : ℕ) :
      |(ballLog M L s β a b r W φ t - logMass M L s β a b φ t) -
        (ballLog M L s β a b r W φ 0 - logMass M L s β a b φ 0) -
        (ballCondExpect G s β n r 0 φ W - ymExpect4D G s β (cube4 n) φ) * t| ≤ t ^ 2 / 2 := by
    have hw := ball_window M L hs β a b r W hφ hc t
    simp only [one_pow] at hw
    rw [expMean_wilsonAction4D] at hm
    exact abs_le.mpr ⟨by linarith only [hm.2, hw.1], by linarith only [hw.2, hm.1]⟩
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  unfold annulusLog annulusCondCentred fieldMean
  rw [← mul_sub, mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (R : ℝ))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦ hd (R + j.val)))
      (by positivity : 0 ≤ 1 / (R : ℝ))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem annulus_scaled_window {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β a b : ℝ) {R : ℕ} (hR : 0 < R) (W : Cfg(cube4 n)) :
    let q := (R : ℝ) ^ 4
    let g := annulusLog M L F.wilsonPlaq β a b R W
    |q ^ 2 * (g q⁻¹ - g 0) -
      q * annulusCondCentred G F.wilsonPlaq β n R (plaqCubeCellField F.wilsonPlaq) 0 W| ≤
        1 / 2 := by
  intro q g
  have hq : 0 < q := by unfold q; positivity
  let A := annulusCondCentred G F.wilsonPlaq β n R (plaqCubeCellField F.wilsonPlaq) 0 W
  have h := annulus_window M L F β a b hR W q⁻¹
  have he : q ^ 2 * (g q⁻¹ - g 0) - q * A = q ^ 2 * (g q⁻¹ - g 0 - A * q⁻¹) := by
    rw [mul_sub (q ^ 2) (g q⁻¹ - g 0)]
    congr 1
    field_simp
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg q)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg q)).trans (le_of_eq (by field_simp))

/-- The finite logarithmic difference and the annulus insertion control each
other pointwise. The comparison factor is independent of the radius. -/
theorem annulus_exponential_comparison {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β a b : ℝ) {R : ℕ} (hR : 0 < R) (W : Cfg(cube4 n)) {c : ℝ} (hc : 0 ≤ c) :
    let q := (R : ℝ) ^ 4
    let g := annulusLog M L F.wilsonPlaq β a b R W
    let D := Real.exp (c * |q ^ 2 * (g q⁻¹ - g 0)|)
    let I := SparseWilsonCubeCorrelators4D.annulusIntegrand F n β c R W
    I ≤ Real.exp (c / 2) * D ∧ D ≤ Real.exp (c / 2) * I := by
  intro q g D I
  let A := annulusCondCentred G F.wilsonPlaq β n R (plaqCubeCellField F.wilsonPlaq) 0 W
  let X := q ^ 2 * (g q⁻¹ - g 0)
  have h : |X - q * A| ≤ 1 / 2 := annulus_scaled_window M L F β a b hR W
  have hi : I = Real.exp (c * |q * A|) := by
    rw [abs_mul, abs_of_nonneg (by unfold q; positivity : 0 ≤ q), ← mul_assoc]
    rfl
  have hup := mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub X (q * A)).trans h) hc
  rw [abs_sub_comm] at h
  have hlo := mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub (q * A) X).trans h) hc
  rw [hi]
  change Real.exp (c * |q * A|) ≤ Real.exp (c / 2) * Real.exp (c * |X|) ∧
    Real.exp (c * |X|) ≤ Real.exp (c / 2) * Real.exp (c * |q * A|)
  simp only [← Real.exp_add, Real.exp_le_exp]
  constructor <;> linarith only [hlo, hup]

end
end Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D
