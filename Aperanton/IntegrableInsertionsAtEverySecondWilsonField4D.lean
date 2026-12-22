/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D
import Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D

/-!
# Integrable insertions at the second field

The integrability hypothesis lives on the actual fine fibre,
including the hard restriction. It permits a projected mark
to travel through both kernels, with any fixed exterior.
-/
namespace Aperanton.IntegrableInsertionsAtEverySecondWilsonField4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D
open Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D
open Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

omit [T2Space G] in
theorem test_transpose {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (a : ℝ) {S : Set (Cfg N)} (hS : MeasurableSet S) {W : Cfg N → ℝ}
    (hW : Integrable (W ∘ P) ((linkHaar4D G N).restrict (P ⁻¹' S)))
    {H : Cfg M → ℝ} (hH : Continuous H) :
    (∫ V, firstWith P s a (S.indicator W) V * H V ∂linkHaar4D G M) =
      ∫ U in P ⁻¹' S, W (P U) *
        (∫ V, stapledBlockKer G s a (P U) V * H V ∂linkHaar4D G M) ∂linkHaar4D G N := by
  let ν := (linkHaar4D G N).restrict (P ⁻¹' S)
  have hc : Continuous (fun x : Cfg M × Cfg N ↦
      stapledBlockKer G s a (P x.2) x.1 * H x.1) :=
    ((continuous_stapledBlockKer G hs a).comp
      ((hP.comp continuous_snd).prodMk continuous_fst)).mul (hH.comp continuous_fst)
  have hi : Integrable (fun x : Cfg M × Cfg N ↦
      stapledBlockKer G s a (P x.2) x.1 * W (P x.2) * H x.1)
      ((linkHaar4D G M).prod ν) := by
    simp_rw [mul_right_comm _ (W _) (H _)]
    exact integrable_left _ hc (hW.comp_snd (linkHaar4D G M))
  simp_rw [first_cut hP s a hS, ← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; ring)

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

omit [T2Space G] in
theorem test_chain {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (a b : ℝ) {S : Set (Cfg N)} (hS : MeasurableSet S)
    {W : Cfg N → ℝ} (hW : Integrable (W ∘ P) ((linkHaar4D G N).restrict (P ⁻¹' S)))
    (Z : Cfg L) :
    retain M P s a b (S.indicator W) Z =
      ∫ U in P ⁻¹' S, W (P U) *
        RetainedWilsonResponsesWithFixedLinks4D.chain M L s a b Z (P U) ∂linkHaar4D G N := by
  have h := test_transpose hP hs a hS hW
    (continuous_stapledBlockKer_left G (Nf := M) hs b Z)
  simpa only [retain, stepStapledWeight, RetainedWilsonResponsesWithFixedLinks4D.chain,
    mul_comm (stapledBlockKer G s b _ Z)] using h

theorem test_score_eq {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ)
    (hF : Integrable (F ∘ P) ((linkHaar4D G N).restrict (P ⁻¹' S)))
    (Z : Cfg L) (t : ℝ) :
    cutScore M L P S s β a b φ F Z t =
      finiteMean ((linkHaar4D G N).restrict (P ⁻¹' S))
        (fun U ↦ base M L P s β a b Z U + t * φ (P U)) (F ∘ P) := by
  unfold cutScore finiteMean
  rw [cut_endpoint_eq M L hP hS hs β a b hφ Z t,
    test_chain M L hP hs a b hS (W := fun U ↦ fine s β φ t U * F U)
      (integrable_left _ ((fine_cont hs β hφ t).comp hP) hF)]
  apply congrArg (· / _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [fine, base, Function.comp_apply]
  rw [add_right_comm, Real.exp_add (_ + _), Real.exp_log (chain_pos M L hs a b Z (P U))]
  ring

theorem test_score_derivative {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ)
    (hF : Integrable (F ∘ P) ((linkHaar4D G N).restrict (P ⁻¹' S)))
    (Z : Cfg L) (t : ℝ) :
    HasDerivAt (cutScore M L P S s β a b φ F Z)
      (finiteCov ((linkHaar4D G N).restrict (P ⁻¹' S))
        (fun U ↦ base M L P s β a b Z U + t * φ (P U)) (F ∘ P) (φ ∘ P)) t := by
  rw [funext (test_score_eq M L hP hS hs β a b hφ hF Z)]
  exact mean_test_deriv _ (base_cont M L hP hs β a b Z) (hφ.comp hP) hF t

theorem test_score_mass {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S) (hs : Continuous s)
    (β a b : ℝ) (hφ : Continuous φ)
    (hF : Integrable (F ∘ P) ((linkHaar4D G N).restrict (P ⁻¹' S))) (Z : Cfg L) (t : ℝ) :
    cutEndpoint M L P S s β a b φ Z t * cutScore M L P S s β a b φ F Z t =
      retain M P s a b (S.indicator fun U ↦ fine s β φ t U * F U) Z := by
  let μ := (linkHaar4D G N).restrict (P ⁻¹' S)
  unfold cutScore
  rw [cut_endpoint_eq M L hP hS hs β a b hφ Z t]
  by_cases he : μ = 0
  · rw [test_chain M L hP hs a b hS (W := fun U ↦ fine s β φ t U * F U)
      (integrable_left _ ((fine_cont hs β hφ t).comp hP) hF)]
    dsimp only [μ] at he
    rw [he, integral_zero_measure, zero_div, mul_zero]
  · let : NeZero μ := ⟨he⟩
    have hp : 0 < finiteMass μ (fun U ↦ base M L P s β a b Z U + t * φ (P U)) :=
      finite_mass_pos μ ((base_cont M L hP hs β a b Z).add
      (continuous_const (y := t) |>.mul (hφ.comp hP)))
    rw [mul_comm]
    exact div_mul_cancel₀ _ hp.ne'

end
end Aperanton.IntegrableInsertionsAtEverySecondWilsonField4D
