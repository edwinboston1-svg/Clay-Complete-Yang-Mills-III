/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D
import Aperanton.AProjectedTestUnderTwoSourceDependentWilsonBlockings4D
import Aperanton.TwoBlockedLogarithmsOfTheRestrictedWilsonAnnulus4D

/-!
# Signed two-block responses give all marked powers

Use one microscopic action and one event through both integrations.
For the moment of order p + 1 freeze the projected p-th power at
zero amplitude. Only the localized insertion varies with the
source. For every even order the derivative gives the absolute
moment, including the second and fourth.
-/
namespace Aperanton.SecondFourthAndGrowingAnnulusMomentsAfterTwoWilsonIntegrations4D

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
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D
open Aperanton.TwoBlockedLogarithmsOfTheRestrictedWilsonAnnulus4D
open Aperanton.ResponsesAtEachSecondFieldOfTheHardRestrictedWilsonLaw4D
open Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
open Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D
open Aperanton.AProjectedTestUnderTwoSourceDependentWilsonBlockings4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {n : ℕ} [NeZero n] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 n) → G)

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

def annulusResponse (s : G → ℝ) (β a b : ℝ) (R : ℕ) (S D : Set Ω) (f : Ω → ℝ) (p : ℕ) :=
  blockedTest M L s β a b S f (dualPower s β R S D f p)

theorem dual_integrable (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    Integrable (dualPower s β R S D f p) (linkHaar4D G (cube4 n)) := by
  obtain ⟨hm, hu⟩ := dual_power_bounds hs β hR hS hD hf hb p
  exact (integrable_const (2 ^ p : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun U ↦ (Real.norm_eq_abs _).le.trans (hu U))

theorem moment_response (hs : Continuous s) (β a b : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    HasDerivAt (annulusResponse M L s β a b R S D f p)
      (restrictMean (ymExpect4D G s β (cube4 n)) S
        (D.indicator fun U ↦
          NormalizedSparseWilsonAnnulus4D.retained s β R S f U ^ (p + 1))) 0 := by
  have hi := dual_integrable hs β hR hS.measurableSet hD hf.measurable hb p
  rw [annulus_moment_eq hs β hR hS hD hf hb p]
  unfold centredSource
  rw [← cutMean_free hS.measurableSet hs β f, ← cutMean_free hS.measurableSet hs β]
  exact blocked_test_centre M L hs β a b hS.measurableSet hf hi

theorem even_response (hs : Continuous s) (β a b : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) {p : ℕ} (hp : Even (p + 1)) :
    HasDerivAt (annulusResponse M L s β a b R S D f p)
      (restrictMean (ymExpect4D G s β (cube4 n)) S
        (D.indicator fun U ↦
          |NormalizedSparseWilsonAnnulus4D.retained s β R S f U| ^ (p + 1))) 0 := by
  simp_rw [hp.pow_abs]
  exact moment_response M L hs β a b hR hS hD hf hb p

theorem second_fourth_response (hs : Continuous s) (β a b : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) :
    let Y := NormalizedSparseWilsonAnnulus4D.retained s β R S f
    let E := restrictMean (ymExpect4D G s β (cube4 n)) S
    HasDerivAt (annulusResponse M L s β a b R S D f 1) (E (D.indicator fun U ↦ Y U ^ 2)) 0 ∧
    HasDerivAt (annulusResponse M L s β a b R S D f 3) (E (D.indicator fun U ↦ Y U ^ 4)) 0 :=
  ⟨moment_response M L hs β a b hR hS hD hf hb 1,
    moment_response M L hs β a b hR hS hD hf hb 3⟩

end
end Aperanton.SecondFourthAndGrowingAnnulusMomentsAfterTwoWilsonIntegrations4D
