/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
import Aperanton.SignedSourcesOfTwoWilsonBlocks4D

/-!
# Wilson blocking of integrable microscopic insertions

For the marked moments the microscopic test can be discontinuous.
One integration smooths any integrable signed weight. Both the
resulting field and the total signed mass use the original kernel.
-/
namespace Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.SignedSourcesOfTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)


theorem smooth_step (hs : Continuous s) (a : ℝ) {W : Cfg N → ℝ}
    (hW : Integrable W (linkHaar4D G N)) :
    Continuous (stepStapledWeight G (Nc := M) s a W) := by
  have hk := continuous_stapledBlockKer G (Nf := N) (Nc := M) hs a
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  unfold stepStapledWeight
  refine continuous_of_dominated (bound := fun U ↦ C * ‖W U‖)
    (fun V ↦ (continuous_stapledBlockKer_left G hs a V).aestronglyMeasurable.mul
      hW.aestronglyMeasurable)
    (fun V ↦ Filter.Eventually.of_forall fun U ↦ ?_)
    (hW.norm.const_mul C) (Filter.Eventually.of_forall fun U ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (U,V) (Set.mem_univ _)) (norm_nonneg _)
  · exact (hk.comp (continuous_const.prodMk continuous_id)).mul continuous_const

omit [T2Space G] in
theorem step_mass_of_integrable (hs : Continuous s) (a : ℝ) {W : Cfg N → ℝ}
    (hW : Integrable W (linkHaar4D G N)) :
    (∫ V : Cfg M, stepStapledWeight G s a W V ∂linkHaar4D G M) = ∫ U, W U ∂linkHaar4D G N := by
  have hk := continuous_stapledBlockKer G (Nf := N) (Nc := M) hs a
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hw := hW.comp_snd (linkHaar4D G M)
  have hi : Integrable (fun p : Cfg M × Cfg N ↦ stapledBlockKer G s a p.2 p.1 * W p.2)
      ((linkHaar4D G M).prod (linkHaar4D G N)) := by
    refine (hw.norm.const_mul C).mono'
      ((hk.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (p.2,p.1) (Set.mem_univ _)) (norm_nonneg _)
  unfold stepStapledWeight
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

theorem two_mass_of_integrable (hs : Continuous s) (a b : ℝ) {W : Cfg N → ℝ}
    (hW : Integrable W (linkHaar4D G N)) :
    (∫ Z, retain M id s a b W Z ∂linkHaar4D G L) = ∫ U, W U ∂linkHaar4D G N := by
  change (∫ Z, stepStapledWeight G s b (stepStapledWeight G (Nc := M) s a W) Z
    ∂linkHaar4D G L) = _
  rw [integral_stepStapledWeight G hs b (smooth_step hs a hW), step_mass_of_integrable hs a hW]

theorem ladder_mass_of_integrable (hs : Continuous s) (a : ℕ → ℝ) (r : ℕ)
    {W : Cfg(scaleBox4D r M) → ℝ} (hW : Integrable W (linkHaar4D G (scaleBox4D r M))) :
    (∫ Z, iterStapledWeight G s a M r W Z ∂linkHaar4D G M) =
      ∫ U, W U ∂linkHaar4D G (scaleBox4D r M) := by
  cases r with
  | zero => rfl
  | succ r =>
    unfold iterStapledWeight
    rw [integral_iterStapledWeight G hs a M r (smooth_step hs (a r) hW),
      step_mass_of_integrable hs (a r) hW]

end
end Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
