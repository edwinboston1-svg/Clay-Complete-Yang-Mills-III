/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D
import Aperanton.OneRungNestedSetsClassTower4D
import Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
import Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D

/-!
# A projected mark is exterior to the entire inner slice

The projection radii start at R. Consequently the dual test
does not depend on any of the replacement links of a slice
inside that ball. Apply the existing pull-out and tower laws
at a fixed coarse field.
-/
namespace Aperanton.TheProjectedAnnulusTestIsExteriorToEveryInteriorWilsonSlice4D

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
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.AllSignedMomentsOfTheWilsonAnnulusAsOneMicroscopicPairing4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

variable {R : ℕ} {I : Link4D (cube4 M) → Prop} [DecidablePred I]

omit [T2Space G] [SecondCountableTopology G] in
theorem test_patch (s : G → ℝ) (β : ℝ) (S D : Set Ω) (H : Ω → ℝ)
    (hI : ∀ e, I e → ballLinkPred M R 0 e) (U : Ω) (u : Subtype I → G) :
    projectedTest s β R S D H (patchLinks I u U) = projectedTest s β R S D H U := by
  unfold projectedTest
  apply congrArg (fun x : ℝ ↦ 1 / (R : ℝ) * x)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : ∀ e, ¬ ballLinkPred M (R + j.val) 0 e → patchLinks I u U e = U e := by
    intro e h
    exact patchLinks_of_neg I u U fun hi ↦
      h (ballLinkPred_mono (Nat.le_add_right R j.val) 0 (hI e hi))
  unfold restrictedProjection restrictMean
  exact congrArg₂ (fun x y : ℝ ↦ x / y)
    (ballCondExpect_congr_exterior G s β 0 (S.indicator (D.indicator H)) he)
    (ballCondExpect_congr_exterior G s β 0 (S.indicator (fun _ ↦ 1)) he)

omit [T2Space G] [SecondCountableTopology G] in
theorem test_pull (s : G → ℝ) (a β : ℝ) (S D : Set Ω) (f H : Ω → ℝ)
    (hI : ∀ e, I e → ballLinkPred M R 0 e) (V : Link4D Nc → G) (U : Ω) :
    stepSetCondExpect G s a β I (fun W ↦ f W * projectedTest s β R S D H W) V U =
      projectedTest s β R S D H U * stepSetCondExpect G s a β I f V U :=
  stepSetCondExpect_pull_out_off_set G s a β I f _ V U (test_patch s β S D H hI U)

theorem projected_test_tower (hs : Continuous s) (a β : ℝ) (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f H : Ω → ℝ} (hf : Measurable f) (hH : Measurable H)
    {A B : ℝ} (ha : ∀ U, |f U| ≤ A) (hb : ∀ U, |H U| ≤ B)
    (hI : ∀ e, I e → ballLinkPred M R 0 e)
    (J : Link4D (cube4 M) → Prop) [DecidablePred J] (hIJ : ∀ e, I e → J e)
    (V : Link4D Nc → G) (U : Ω) :
    stepSetCondExpect G s a β J (fun W ↦
      projectedTest s β R S D H W * stepSetCondExpect G s a β I f V W) V U =
    stepSetCondExpect G s a β J (fun W ↦ f W * projectedTest s β R S D H W) V U := by
  obtain ⟨hm, h⟩ := projected_test_bounds hs β hR hS hD hH hb
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha U)
  have hp (W : Ω) : |f W * projectedTest s β R S D H W| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (ha W) (h W) (abs_nonneg _) hA
  have ht := stepSetCondExpect_tower G hs a β I J hIJ
    (f := fun W ↦ f W * projectedTest s β R S D H W) (hf.mul hm) hp V U
  rw [funext (test_pull s a β S D f H hI V)] at ht
  exact ht

end
end Aperanton.TheProjectedAnnulusTestIsExteriorToEveryInteriorWilsonSlice4D
