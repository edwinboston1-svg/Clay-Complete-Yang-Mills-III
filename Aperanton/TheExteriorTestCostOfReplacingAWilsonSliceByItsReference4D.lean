/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheProjectedAnnulusTestIsExteriorToEveryInteriorWilsonSlice4D

/-!
# The dependence of a Wilson slice error on the test

At any fixed coarse field the reference error costs the
integral of the absolute projected test. A supremum over
the test would lose the probability of a rare mark.
-/
namespace Aperanton.TheExteriorTestCostOfReplacingAWilsonSliceByItsReference4D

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
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D
open Aperanton.TheProjectedAnnulusTestIsExteriorToEveryInteriorWilsonSlice4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

theorem weighted_error (hs : Continuous s) (a β : ℝ)
    (J : Link4D (cube4 M) → Prop) [DecidablePred J]
    {F T : Ω → ℝ} (hF : Measurable F) (hT : Measurable T)
    {A B : ℝ} (ha : ∀ U, |F U| ≤ A) (hb : ∀ U, |T U| ≤ B)
    (V : Link4D Nc → G) (U : Ω) {m ε : ℝ} (he : ∀ W, |F W - m| ≤ ε) :
    |stepSetIntegral G s a β J (fun W ↦ T W * F W) V U -
      m * stepSetIntegral G s a β J T V U| ≤
      ε * stepSetIntegral G s a β J (fun W ↦ |T W|) V U := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb U)
  have htf (W : Ω) : |T W * F W| ≤ B * A := by
    rw [abs_mul]
    exact mul_le_mul (hb W) (ha W) (abs_nonneg _) hB
  have ht := integrable_stepSet_of_measurable G hs a β J hT hb V U
  have hf := integrable_stepSet_of_measurable G hs a β J
    (h := fun W ↦ T W * F W) (hT.mul hF) htf V U
  have hp := integrable_stepSet_of_measurable G hs a β J
    (h := fun W ↦ |T W|) hT.abs (fun W ↦ (abs_abs _).le.trans (hb W)) V U
  unfold stepSetIntegral
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hf (ht.const_mul m)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hf.sub (ht.const_mul m)).abs (hp.const_mul ε) fun u ↦ ?_)
  let W := patchLinks J u U
  let w := stapledBlockKer G s a W V * wilsonBoltzmann4D s β W
  have hw : 0 ≤ w := (mul_pos (stapledBlockKer_pos G hs a W V)
    (wilsonBoltzmann4D_pos s β W)).le
  change |w * (T W * F W) - m * (w * T W)| ≤ ε * (w * |T W|)
  rw [show w * (T W * F W) - m * (w * T W) = (F W - m) * (w * T W) by ring,
    abs_mul, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (he W) (by positivity)

variable {R : ℕ} {I : Link4D (cube4 M) → Prop} [DecidablePred I]

theorem slice_error (hs : Continuous s) (a β : ℝ) (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f H : Ω → ℝ} (hf : Measurable f) (hH : Measurable H)
    {A B : ℝ} (ha : ∀ U, |f U| ≤ A) (hb : ∀ U, |H U| ≤ B)
    (hI : ∀ e, I e → ballLinkPred M R 0 e)
    (J : Link4D (cube4 M) → Prop) [DecidablePred J] (hIJ : ∀ e, I e → J e)
    (V : Link4D Nc → G) (U : Ω) {m ε : ℝ}
    (he : ∀ W, |stepSetCondExpect G s a β I f V W - m| ≤ ε) :
    let T := projectedTest s β R S D H
    |stepSetIntegral G s a β J (fun W ↦ f W * T W) V U -
      m * stepSetIntegral G s a β J T V U| ≤
      ε * stepSetIntegral G s a β J (fun W ↦ |T W|) V U := by
  intro T
  have h := projected_test_tower hs a β hR hS hD hf hH ha hb hI J hIJ V U
  simp only [stepSetCondExpect_eq_div G s a β J] at h
  have ht := (div_left_inj' (stepSetPartition_pos G hs a β J V U).ne').mp h
  rw [← ht]
  obtain ⟨hT, htb⟩ := projected_test_bounds hs β hR hS hD hH hb
  exact weighted_error hs a β J (measurable_stepSetCondExpect G hs a β I hf V) hT
    (abs_stepSetCondExpect_le G hs a β I hf ha V) htb V U he

def inserted (s : G → ℝ) (a β : ℝ) (f : Ω → ℝ) (V : Link4D Nc → G) :=
  stepStapledWeight G s a (fun U ↦ wilsonBoltzmann4D s β U * f U) V

theorem inserted_eq (s : G → ℝ) (a β : ℝ) (f : Ω → ℝ) (V : Link4D Nc → G) (U : Ω) :
    stepSetIntegral G s a β (fun _ ↦ True) f V U = inserted s a β f V := by
  rw [stepSetIntegral_true_eq]
  unfold inserted stepStapledWeight
  simp only [mul_assoc]

theorem inserted_error (hs : Continuous s) (a β : ℝ) (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f H : Ω → ℝ} (hf : Measurable f) (hH : Measurable H)
    {A B : ℝ} (ha : ∀ U, |f U| ≤ A) (hb : ∀ U, |H U| ≤ B)
    (hI : ∀ e, I e → ballLinkPred M R 0 e)
    (V : Link4D Nc → G) {m ε : ℝ}
    (he : ∀ W, |stepSetCondExpect G s a β I f V W - m| ≤ ε) :
    let T := projectedTest s β R S D H
    |inserted s a β (fun W ↦ f W * T W) V - m * inserted s a β T V| ≤
      ε * inserted s a β (fun W ↦ |T W|) V := by
  simpa only [inserted_eq] using
    (slice_error hs a β hR hS hD hf hH ha hb hI (fun _ ↦ True)
      (fun _ _ ↦ trivial) V (fun _ ↦ 1) he)

end
end Aperanton.TheExteriorTestCostOfReplacingAWilsonSliceByItsReference4D
