/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AProjectedTestUnderTwoSourceDependentWilsonBlockings4D
import Aperanton.IntegrableInsertionsAtEverySecondWilsonField4D

/-!
# The two terms in the signed response

Condition on the second coarse field. A conditional covariance
and a product of conditional scores survive. Keep them inside
one integral with their signs until after the two terms meet.
-/
namespace Aperanton.ConditionalCovarianceAndEndpointProductOfTheBlockedWilsonResponse4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D
open Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D
open Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
open Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D
open Aperanton.AProjectedTestUnderTwoSourceDependentWilsonBlockings4D
open Aperanton.IntegrableInsertionsAtEverySecondWilsonField4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

theorem centred_product {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X)
    {A f g : X → ℝ} (hA : Continuous A) (hf : Continuous f) (hg : Integrable g μ) (m : ℝ) :
    finiteCov μ A g f + (finiteMean μ A f - m) * finiteMean μ A g =
      finiteMean μ A (fun x ↦ (f x - m) * g x) := by
  have hi : Integrable (fun x ↦ Real.exp (A x) * g x) μ :=
    integrable_left μ (Real.continuous_exp.comp hA) hg
  have hj : Integrable (fun x ↦ Real.exp (A x) * (f x * g x)) μ :=
    integrable_left μ (Real.continuous_exp.comp hA) (integrable_left μ hf hg)
  have he : (fun x ↦ Real.exp (A x) * ((f x - m) * g x)) =
      (fun x ↦ Real.exp (A x) * (f x * g x) - Real.exp (A x) * g x * m) :=
    funext fun _ ↦ by ring
  unfold finiteCov finiteMean
  simp_rw [mul_comm (g _) (f _)]
  rw [he, integral_sub hj (hi.mul_const m), integral_mul_const]
  ring

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

def scoreSplit (S : Set (Cfg N)) (s : G → ℝ) (β a b : ℝ)
    (f H : Cfg N → ℝ) (m t : ℝ) (Z : Cfg L) :=
  deriv (cutScore M L id S s β a b f H Z) t +
    (cutScore M L id S s β a b f f Z t - m) * cutScore M L id S s β a b f H Z t

theorem score_split_eq (hs : Continuous s) (β a b : ℝ) {S : Set (Cfg N)}
    (hS : MeasurableSet S) {f H : Cfg N → ℝ} (hf : Continuous f)
    (hH : Integrable H (linkHaar4D G N)) (m t : ℝ) (Z : Cfg L) :
    scoreSplit M L S s β a b f H m t Z =
      cutScore M L id S s β a b f (fun U ↦ (f U - m) * H U) Z t := by
  have hi := integrable_left _ (hf.sub (continuous_const (y := m))) hH
  unfold scoreSplit
  rw [(test_score_derivative M L continuous_id hS hs β a b hf
        (F := H) hH.restrict Z t).deriv,
    cut_score_eq M L continuous_id hS hs β a b hf hf Z t,
    test_score_eq M L continuous_id hS hs β a b hf (F := H) hH.restrict Z t,
    test_score_eq M L continuous_id hS hs β a b hf
      (F := fun U ↦ (f U - m) * H U) hi.restrict Z t]
  exact centred_product _ ((base_cont M L continuous_id hs β a b Z).add
    ((continuous_const (y := t)).mul hf)) hf hH.restrict m

def fineCentre (S : Set (Cfg N)) (s : G → ℝ) (β : ℝ) (f : Cfg N → ℝ) (t : ℝ) :=
  finiteMean ((linkHaar4D G N).restrict S)
    (fun U ↦ wilsonAction4D s β U + t * f U) f

def disintegratedResponse (S : Set (Cfg N)) (s : G → ℝ) (β a b : ℝ) (f H : Cfg N → ℝ)
    (t : ℝ) :=
  (∫ Z, cutEndpoint M L id S s β a b f Z t *
    scoreSplit M L S s β a b f H (fineCentre S s β f t) t Z ∂linkHaar4D G L) /
  (∫ Z, cutEndpoint M L id S s β a b f Z t ∂linkHaar4D G L)

theorem response_split (hs : Continuous s) (β a b : ℝ) {S : Set (Cfg N)}
    (hS : MeasurableSet S) {f H : Cfg N → ℝ} (hf : Continuous f)
    (hH : Integrable H (linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (blockedTest M L s β a b S f H)
      (disintegratedResponse M L S s β a b f H t) t := by
  let m := fineCentre S s β f t
  let K := fun U ↦ (f U - m) * H U
  have hi : Integrable K (linkHaar4D G N) :=
    integrable_left _ (hf.sub continuous_const) hH
  have he : disintegratedResponse M L S s β a b f H t = blockedTest M L s β a b S f K t := by
    unfold disintegratedResponse blockedTest
    apply congrArg (· / _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)
    dsimp only
    rw [score_split_eq M L hs β a b hS hf hH]
    exact test_score_mass M L continuous_id hS hs β a b hf (F := K) hi.restrict Z t
  rw [he, blocked_test_eq M L hs β a b hS hf hi t]
  exact (blocked_test_deriv M L hs β a b hS hf hH t).congr_deriv
    (covariance_centre _ ((continuous_wilsonAction4D_tilt G hs β).add
      ((continuous_const (y := t)).mul hf)) hf hH.restrict)

end
end Aperanton.ConditionalCovarianceAndEndpointProductOfTheBlockedWilsonResponse4D
