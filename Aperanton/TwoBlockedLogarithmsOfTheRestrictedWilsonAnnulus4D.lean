/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedWilsonTowerAtEveryExterior4D
import Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
import Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

/-!
# Two blocked logarithms of a restricted Wilson annulus

Every partition function carries the microscopic indicator through
the first and second integrations. The frozen exterior and the free
centering integral use the very same set. Derivatives and one-sided
Taylor windows are computed before taking their signed difference.
-/
namespace Aperanton.TwoBlockedLogarithmsOfTheRestrictedWilsonAnnulus4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D
open Aperanton.NestedBallTowerForBoundedMeasurableWilsonInsertions4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {n : ℕ} [NeZero n] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 n) → G)

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

def cutLog (P : Ω → Ω) (S : Set Ω) (s : G → ℝ) (β a b : ℝ) (f : Ω → ℝ) (t : ℝ) :=
  Real.log (∫ Z, retain M P s a b (S.indicator (fine s β f t)) Z ∂linkHaar4D G L)

def cutMean (P : Ω → Ω) (S : Set Ω) (s : G → ℝ) (β : ℝ) (f : Ω → ℝ) :=
  finiteMean ((linkHaar4D G (cube4 n)).restrict (P ⁻¹' S)) (wilsonAction4D s β ∘ P) (f ∘ P)

theorem cutLog_eq {P : Ω → Ω} (hP : Continuous P) {S : Set Ω} (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) {f : Ω → ℝ} (hf : Continuous f) (t : ℝ) :
    cutLog M L P S s β a b f t = Real.log
      (finiteMass ((linkHaar4D G (cube4 n)).restrict (P ⁻¹' S))
        (fun U ↦ wilsonAction4D s β (P U) + t * f (P U))) := by
  unfold cutLog
  rw [cut_mass M L hP hs a b hS (fine_cont hs β hf t)]
  rfl

theorem cutLog_deriv {P : Ω → Ω} (hP : Continuous P) {S : Set Ω} (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) {f : Ω → ℝ} (hf : Continuous f) :
    HasDerivAt (cutLog M L P S s β a b f) (cutMean P S s β f) 0 := by
  rw [funext (cutLog_eq M L hP hS hs β a b hf)]
  have h := finite_log_deriv ((linkHaar4D G (cube4 n)).restrict (P ⁻¹' S))
    ((continuous_wilsonAction4D_tilt G hs β).comp hP) (hf.comp hP) 0
  simpa only [cutMean, Function.comp_def, zero_mul, add_zero] using h

theorem cutLog_window {P : Ω → Ω} (hP : Continuous P) {S : Set Ω} (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) {f : Ω → ℝ} (hf : Continuous f)
    (hb : ∀ U, |f U| ≤ 1) (t : ℝ) :
    cutLog M L P S s β a b f t - cutLog M L P S s β a b f 0 - cutMean P S s β f * t ∈
      Set.Icc 0 (t ^ 2 / 2) := by
  simp only [cutLog_eq M L hP hS hs β a b hf, zero_mul, add_zero]
  have h := finite_log_window ((linkHaar4D G (cube4 n)).restrict (P ⁻¹' S))
    ((continuous_wilsonAction4D_tilt G hs β).comp hP) (hf.comp hP) (ρ := 1)
    (fun U ↦ hb (P U)) t
  simpa only [cutMean, Function.comp_def, one_pow, one_mul] using h

omit [T2Space G] in
theorem cutMean_formula {P : Ω → Ω} (hP : Continuous P) {S : Set Ω} (hS : MeasurableSet S)
    (s : G → ℝ) (β : ℝ) (f : Ω → ℝ) :
    cutMean P S s β f =
      (∫ U, wilsonBoltzmann4D s β (P U) * S.indicator f (P U) ∂linkHaar4D G (cube4 n)) /
      (∫ U, wilsonBoltzmann4D s β (P U) * S.indicator (fun _ ↦ 1) (P U)
        ∂linkHaar4D G (cube4 n)) := by
  unfold cutMean finiteMean finiteMass
  rw [← integral_indicator (hS.preimage hP.measurable),
    ← integral_indicator (hS.preimage hP.measurable)]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_) <;>
    by_cases h : P U ∈ S <;> simp [Set.indicator, h, wilsonBoltzmann4D]

theorem cutMean_free {S : Set Ω} (hS : MeasurableSet S) (hs : Continuous s)
    (β : ℝ) (f : Ω → ℝ) :
    cutMean id S s β f = restrictMean (ymExpect4D G s β (cube4 n)) S f := by
  rw [cutMean_formula continuous_id hS]
  unfold restrictMean ymExpect4D
  rw [div_div_div_cancel_right₀ (wilsonPartition4D_pos G hs β (cube4 n)).ne']
  rfl

theorem cutMean_ball {S : Set Ω} (hS : MeasurableSet S) (hs : Continuous s)
    (β : ℝ) (r : ℕ) (W : Ω) {f : Ω → ℝ} (hf : Continuous f) :
    cutMean (freeze r W) S s β f = restrictedProjection s β r S f W := by
  rw [cutMean_formula (freeze_cont r W) hS]
  let w := wilsonBoltzmann4D s β (N := cube4 n)
  have hw : Measurable w := (continuous_wilsonBoltzmann4D G hs β).measurable
  have he {g : Ω → ℝ} (hg : Measurable g) :=
    freeze_integral_measurable r W (f := fun U ↦ w U * S.indicator g U)
      (hw.mul (hg.indicator hS))
  simp only [restrictedProjection, restrictMean, ballCondExpect]
  rw [div_div_div_cancel_right₀ (ballCondPartition_pos G hs β n r 0 W).ne']
  exact congrArg₂ (· / ·) (he hf.measurable) (he measurable_const)

def cutAnnulus (s : G → ℝ) (β a b : ℝ) (R : ℕ) (W : Ω) (S : Set Ω) (f : Ω → ℝ)
    (t : ℝ) : ℝ :=
  1 / (R : ℝ) * ∑ j : Fin R,
    (cutLog M L (freeze (R + j.val) W) S s β a b f t -
      cutLog M L id S s β a b f t)

theorem cutAnnulus_deriv {S : Set Ω} (hS : MeasurableSet S) (hs : Continuous s)
    (β a b : ℝ) (R : ℕ) (W : Ω) {f : Ω → ℝ} (hf : Continuous f) :
    HasDerivAt (cutAnnulus M L s β a b R W S f)
      (NormalizedSparseWilsonAnnulus4D.retained s β R S f W) 0 := by
  have ho := cutLog_deriv M L continuous_id hS hs β a b hf
  rw [cutMean_free hS hs] at ho
  have hi (r : ℕ) := cutLog_deriv M L (freeze_cont r W) hS hs β a b hf
  simp_rw [cutMean_ball hS hs β _ W hf] at hi
  exact (HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦
    (hi (R + j.val)).sub ho)).const_mul (1 / (R : ℝ))

theorem cutAnnulus_window {S : Set Ω} (hS : MeasurableSet S) (hs : Continuous s)
    (β a b : ℝ) {R : ℕ} (hR : 1 ≤ R) (W : Ω) {f : Ω → ℝ} (hf : Continuous f)
    (hb : ∀ U, |f U| ≤ 1) (t : ℝ) :
    |cutAnnulus M L s β a b R W S f t - cutAnnulus M L s β a b R W S f 0 -
      NormalizedSparseWilsonAnnulus4D.retained s β R S f W * t| ≤ t ^ 2 / 2 := by
  have ho := cutLog_window M L continuous_id hS hs β a b hf hb t
  rw [cutMean_free hS hs] at ho
  have hd (r : ℕ) :
      |(cutLog M L (freeze r W) S s β a b f t - cutLog M L id S s β a b f t) -
        (cutLog M L (freeze r W) S s β a b f 0 - cutLog M L id S s β a b f 0) -
        (restrictedProjection s β r S f W - restrictMean (ymExpect4D G s β (cube4 n)) S f) * t| ≤
        t ^ 2 / 2 := by
    have hi := cutLog_window M L (freeze_cont r W) hS hs β a b hf hb t
    rw [cutMean_ball hS hs β _ W hf] at hi
    exact abs_le.mpr ⟨by linarith only [ho.2, hi.1], by linarith only [hi.2, ho.1]⟩
  have hRp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold cutAnnulus NormalizedSparseWilsonAnnulus4D.retained
  rw [← mul_sub, mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (R : ℝ))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦ hd (R + j.val)))
      (by positivity : 0 ≤ 1 / (R : ℝ))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end
end Aperanton.TwoBlockedLogarithmsOfTheRestrictedWilsonAnnulus4D
