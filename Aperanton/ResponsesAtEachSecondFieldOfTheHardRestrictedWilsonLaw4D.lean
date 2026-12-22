/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
import Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

/-!
# Endpoint response after two Wilson steps with a hard cut

The weight at a final field integrates a source-tilted action on
the pullback of the microscopic restriction. The chain of both
kernels enters the action through its logarithm. The response
remains defined when the restricted fibre is empty.
-/
namespace Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

def cutEndpoint (P : Cfg N → Cfg N) (S : Set (Cfg N)) (s : G → ℝ) (β a b : ℝ)
    (φ : Cfg N → ℝ) (Z : Cfg L) (t : ℝ) :=
  retain M P s a b (S.indicator (fine s β φ t)) Z

def cutScore (P : Cfg N → Cfg N) (S : Set (Cfg N)) (s : G → ℝ) (β a b : ℝ)
    (φ F : Cfg N → ℝ) (Z : Cfg L) (t : ℝ) :=
  retain M P s a b (S.indicator fun U ↦ fine s β φ t U * F U) Z /
    cutEndpoint M L P S s β a b φ Z t

theorem cut_endpoint_eq {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) (Z : Cfg L) (t : ℝ) :
    cutEndpoint M L P S s β a b φ Z t =
      finiteMass ((linkHaar4D G N).restrict (P ⁻¹' S))
        (fun U ↦ base M L P s β a b Z U + t * φ (P U)) := by
  unfold cutEndpoint finiteMass
  rw [cut_chain M L hP hs a b hS (fine_cont hs β hφ t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [fine, base]
  rw [add_right_comm, Real.exp_add (_ + _), Real.exp_log (chain_pos M L hs a b Z (P U))]

theorem cut_score_eq {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) (hF : Continuous F)
    (Z : Cfg L) (t : ℝ) :
    cutScore M L P S s β a b φ F Z t =
      finiteMean ((linkHaar4D G N).restrict (P ⁻¹' S))
        (fun U ↦ base M L P s β a b Z U + t * φ (P U)) (F ∘ P) := by
  unfold cutScore finiteMean
  rw [cut_endpoint_eq M L hP hS hs β a b hφ Z t,
    cut_chain M L hP hs a b hS (W := fun U ↦ fine s β φ t U * F U) ((fine_cont hs β hφ t).mul hF)]
  apply congrArg (· / _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [fine, base, Function.comp_apply]
  rw [add_right_comm, Real.exp_add (_ + _), Real.exp_log (chain_pos M L hs a b Z (P U))]
  ring

theorem endpoint_derivative {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) (Z : Cfg L) (t : ℝ) :
    HasDerivAt (fun u ↦ Real.log (cutEndpoint M L P S s β a b φ Z u))
      (cutScore M L P S s β a b φ φ Z t) t := by
  simp_rw [cut_endpoint_eq M L hP hS hs β a b hφ, cut_score_eq M L hP hS hs β a b hφ hφ]
  exact finite_log_deriv _ (base_cont M L hP hs β a b Z) (hφ.comp hP) t

theorem score_derivative {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) (hF : Continuous F)
    (Z : Cfg L) (t : ℝ) :
    HasDerivAt (cutScore M L P S s β a b φ F Z)
      (finiteCov ((linkHaar4D G N).restrict (P ⁻¹' S))
        (fun U ↦ base M L P s β a b Z U + t * φ (P U)) (F ∘ P) (φ ∘ P)) t := by
  rw [funext (cut_score_eq M L hP hS hs β a b hφ hF Z)]
  exact finite_mean_deriv _ (base_cont M L hP hs β a b Z) (hφ.comp hP) (hF.comp hP) t

theorem score_slope {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) {ρ : ℝ}
    (hb : ∀ U, |φ U| ≤ ρ) (Z : Cfg L) (t : ℝ) :
    deriv (cutScore M L P S s β a b φ φ Z) t ∈ Set.Icc 0 (ρ ^ 2) := by
  rw [(score_derivative M L hP hS hs β a b hφ hφ Z t).deriv]
  exact finite_var_bound _ ((base_cont M L hP hs β a b Z).add
    (continuous_const.mul (hφ.comp hP))) (hφ.comp hP) fun U ↦ hb (P U)

theorem endpoint_window {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) {ρ : ℝ} (hb : ∀ U, |φ U| ≤ ρ)
    (Z : Cfg L) (t : ℝ) :
    Real.log (cutEndpoint M L P S s β a b φ Z t) -
      Real.log (cutEndpoint M L P S s β a b φ Z 0) - cutScore M L P S s β a b φ φ Z 0 * t ∈
        Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  simp only [cut_endpoint_eq M L hP hS hs β a b hφ, cut_score_eq M L hP hS hs β a b hφ hφ,
    zero_mul, add_zero]
  exact finite_log_window _ (base_cont M L hP hs β a b Z) (hφ.comp hP) (fun U ↦ hb (P U)) t

theorem score_mass {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S) (hs : Continuous s)
    (β a b : ℝ) (hφ : Continuous φ) (hF : Continuous F) (Z : Cfg L) (t : ℝ) :
    cutEndpoint M L P S s β a b φ Z t * cutScore M L P S s β a b φ F Z t =
      retain M P s a b (S.indicator fun U ↦ fine s β φ t U * F U) Z := by
  let μ := (linkHaar4D G N).restrict (P ⁻¹' S)
  unfold cutScore
  rw [cut_endpoint_eq M L hP hS hs β a b hφ Z t]
  by_cases he : μ = 0
  · rw [cut_chain M L hP hs a b hS (W := fun U ↦ fine s β φ t U * F U)
      ((fine_cont hs β hφ t).mul hF)]
    dsimp only [μ] at he
    rw [he, integral_zero_measure, zero_div, mul_zero]
  · let : NeZero μ := ⟨he⟩
    have hp : 0 < finiteMass μ (fun U ↦ base M L P s β a b Z U + t * φ (P U)) :=
      finite_mass_pos μ ((base_cont M L hP hs β a b Z).add
      (continuous_const (y := t) |>.mul (hφ.comp hP)))
    rw [mul_comm]
    exact div_mul_cancel₀ _ hp.ne'

theorem endpoint_reconstruction {P : Cfg N → Cfg N} {S : Set (Cfg N)} {φ F : Cfg N → ℝ}
    (hP : Continuous P) (hS : MeasurableSet S)
    (hs : Continuous s) (β a b : ℝ) (hφ : Continuous φ) (hF : Continuous F) (t : ℝ) :
    (∫ Z, cutEndpoint M L P S s β a b φ Z t * cutScore M L P S s β a b φ F Z t
      ∂linkHaar4D G L) / (∫ Z, cutEndpoint M L P S s β a b φ Z t ∂linkHaar4D G L) =
      finiteMean ((linkHaar4D G N).restrict (P ⁻¹' S))
        (fun U ↦ wilsonAction4D s β (P U) + t * φ (P U)) (F ∘ P) := by
  simp_rw [score_mass M L hP hS hs β a b hφ hF]
  unfold cutEndpoint
  rw [cut_mass M L hP hs a b hS (W := fun U ↦ fine s β φ t U * F U)
    ((fine_cont hs β hφ t).mul hF), cut_mass M L hP hs a b hS (fine_cont hs β hφ t)]
  rfl

end
end Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D
