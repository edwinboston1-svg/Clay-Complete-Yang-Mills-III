/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D
import Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
import Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D

/-!
# A test transported by the tilted Wilson law through two integrations

The source and test have different roles. The source is continuous
and varies the density. The test is fixed and can contain the hard
restriction, a projected event or a marked power.
-/
namespace Aperanton.AProjectedTestUnderTwoSourceDependentWilsonBlockings4D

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

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)


variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

def blockedTest (s : G → ℝ) (β a b : ℝ) (S : Set (Cfg N)) (f H : Cfg N → ℝ) (t : ℝ) :=
  (∫ Z, retain M id s a b (S.indicator fun U ↦ fine s β f t U * H U) Z ∂linkHaar4D G L) /
    (∫ Z, cutEndpoint M L id S s β a b f Z t ∂linkHaar4D G L)

theorem blocked_test_eq (hs : Continuous s) (β a b : ℝ)
    {S : Set (Cfg N)} (hS : MeasurableSet S) {f H : Cfg N → ℝ} (hf : Continuous f)
    (hH : Integrable H (linkHaar4D G N)) (t : ℝ) :
    blockedTest M L s β a b S f H t =
      finiteMean ((linkHaar4D G N).restrict S)
        (fun U ↦ wilsonAction4D s β U + t * f U) H := by
  have hi := (integrable_left _ (fine_cont hs β hf t) hH).indicator hS
  unfold blockedTest cutEndpoint
  rw [two_mass_of_integrable M L hs a b hi, integral_indicator hS,
    cut_mass M L continuous_id hs a b hS (fine_cont hs β hf t)]
  rfl

theorem blocked_test_deriv (hs : Continuous s) (β a b : ℝ)
    {S : Set (Cfg N)} (hS : MeasurableSet S) {f H : Cfg N → ℝ} (hf : Continuous f)
    (hH : Integrable H (linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (blockedTest M L s β a b S f H)
      (finiteCov ((linkHaar4D G N).restrict S)
        (fun U ↦ wilsonAction4D s β U + t * f U) H f) t := by
  rw [funext (blocked_test_eq M L hs β a b hS hf hH)]
  exact mean_test_deriv _ (continuous_wilsonAction4D_tilt G hs β) hf hH.restrict t

theorem blocked_test_centre (hs : Continuous s) (β a b : ℝ)
    {S : Set (Cfg N)} (hS : MeasurableSet S) {f H : Cfg N → ℝ} (hf : Continuous f)
    (hH : Integrable H (linkHaar4D G N)) :
    let μ := (linkHaar4D G N).restrict S
    let A := fun U : Cfg N ↦ wilsonAction4D s β U
    HasDerivAt (blockedTest M L s β a b S f H)
      (finiteMean μ A (fun U ↦ (f U - finiteMean μ A f) * H U)) 0 := by
  intro μ A
  have ht := blocked_test_deriv M L hs β a b hS hf hH 0
  simp only [zero_mul, add_zero] at ht
  rw [← covariance_centre μ (continuous_wilsonAction4D_tilt G hs β) hf hH.restrict]
  exact ht

end
end Aperanton.AProjectedTestUnderTwoSourceDependentWilsonBlockings4D
