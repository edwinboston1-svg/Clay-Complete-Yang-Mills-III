/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

/-!
# Consumer Probe for `GlobalConjugationSchurAdjointSofteningAndBandS24D`

THE LIBRARY'S FORM (2026-12-09, the hand entry): the staged probe with the library import; the
misalignment of the stapled paths is read as the ONE definition `stapledLinkDeficit L U ℓ₀ v` of
`IntegratedSliceSecondVariationAtEveryFineWeight4D` (the staged text had its own copy with the
arguments `L ℓ₀ V U`), in the first statement and in the first two axiom lines.

Instantiates `sum_canonicalLieBasis_stapledFibrePair_sq_zero`,
`simpleLie_exists_noncommuting_basis_generator`,
`fourDim_band_crossing_of_pos_decrement`, `abelian_zero_decrement_stalls_foil`,
`fiveDim_doubling_diverges_foil`,
`twoHundredFiftySix_mul_softAlpha_softTailSharpness_le`,
`baseCellsOsc_softTailTopWindow_unconditional`, and
`oneColdBox_S2_of_softTailTopWindow_pinnedMismatch` on `SU2Group`, and prints the kernel axioms
of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

namespace Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Probe

noncomputable section

/-- Concrete `SU(2)` check of `sum_canonicalLieBasis_stapledFibrePair_sq_zero` and
    `stapledLinkDeficit_nonneg` on `cube4 4 -> cube4 2`. -/
theorem probe_su2_basis_stapled_sum
    (ℓ₀ : Link4D (cube4 2))
    (V : Link4D (cube4 2) → carrierRange su2IsCompactConnectedSimpleLieGroup)
    (U : Link4D (cube4 4) → carrierRange su2IsCompactConnectedSimpleLieGroup) :
    0 ≤ stapledLinkDeficit su2IsCompactConnectedSimpleLieGroup U ℓ₀ (V ℓ₀) ∧
    (∑ i : Fin (lieDim su2IsCompactConnectedSimpleLieGroup),
      stapledFibrePair su2IsCompactConnectedSimpleLieGroup ℓ₀ V
        (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup i)
        ((canonicalLieBasis su2IsCompactConnectedSimpleLieGroup i).1 *
          ((canonicalLieBasis su2IsCompactConnectedSimpleLieGroup i).1 * 1)) 0 U) =
      -(lieDim su2IsCompactConnectedSimpleLieGroup : ℝ) +
        ((lieDim su2IsCompactConnectedSimpleLieGroup : ℝ) /
          (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ)) *
          stapledLinkDeficit su2IsCompactConnectedSimpleLieGroup U ℓ₀ (V ℓ₀) :=
  ⟨stapledLinkDeficit_nonneg su2IsCompactConnectedSimpleLieGroup U ℓ₀ (V ℓ₀),
    sum_canonicalLieBasis_stapledFibrePair_sq_zero su2IsCompactConnectedSimpleLieGroup ℓ₀ V U⟩

/-- Concrete `SU(2)` check of `simpleLie_exists_noncommuting_basis_generator` and the `4D` vs
    `4D` abelian vs `5D` band-crossing trichotomy. -/
theorem probe_su2_noncomm_and_band_trichotomy :
    (∃ i : Fin (Module.finrank ℝ (rangeTangent su2IsCompactConnectedSimpleLieGroup)),
      (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup i).1 *
        (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup
          ⟨0, lt_of_lt_of_le (by decide : 0 < 3)
            (three_le_finrank_lieTangent su2IsCompactConnectedSimpleLieGroup)⟩).1 -
      (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup
          ⟨0, lt_of_lt_of_le (by decide : 0 < 3)
            (three_le_finrank_lieTangent su2IsCompactConnectedSimpleLieGroup)⟩).1 *
        (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup i).1 ≠ 0) ∧
    iterBandStepDim 4 (1 / 10) 1 (Nat.ceil ((1 - (0 : ℝ)) / (1 / 10))) ≤ 0 ∧
    iterBandStepDim 4 0 3 50 = 3 ∧
    iterBandStepDim 5 (1 / 2) 2 4 = (2 : ℝ) ^ 4 * (2 - 1 / 2) + 1 / 2 := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let idx₀ : Fin (Module.finrank ℝ (rangeTangent L)) :=
    ⟨0, lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)⟩
  have hnorm : frobNorm (canonicalLieBasis L idx₀).1 = 1 :=
    (isFrobOrthonormal_canonicalLieBasis L).1 idx₀
  have hne : (canonicalLieBasis L idx₀).1 ≠ 0 := by
    intro h0
    rw [h0, frobNorm_zero] at hnorm
    norm_num at hnorm
  refine ⟨(simpleLie_exists_noncommuting_basis_generator L
      (canonicalLieBasis L idx₀).2 hne).2,
    fourDim_band_crossing_of_pos_decrement (by norm_num : (0 : ℝ) < 1 / 10) 1 0,
    abelian_zero_decrement_stalls_foil 3 50,
    fiveDim_doubling_diverges_foil (1 / 2) 2 4⟩

/-- Concrete `SU(2)` check of `twoHundredFiftySix_mul_softAlpha_softTailSharpness_le`,
    `baseCellsOsc_softTailTopWindow_unconditional`, and
    `oneColdBox_S2_of_softTailTopWindow_pinnedMismatch`. -/
theorem probe_su2_softTail_baseCells_and_S2 (r : ℕ) (β : ℝ)
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hmis : SoftTailTopWindowPinnedMismatchHyp SU2Group su2IsCompactConnectedSimpleLieGroup) :
    256 * softAlpha (softTailSharpness 2) 2 ≤ 1 / 2 ∧
    BaseCellsOscHyp su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (softTailTopWindowSeq 2 3 1 (fun _ ↦ 1) r) β (cube4 2) r
      (softTailUniformOscBound 2 3 1 (cube4 2)) 1 ∧
    (∃ N₁ : ℕ, 0 < N₁ ∧
      uvTwoLoopEntranceThreshold F_sc su2IsCompactConnectedSimpleLieGroup.repDim 1 ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N₁) :=
  ⟨(twoHundredFiftySix_mul_softAlpha_softTailSharpness_le (by norm_num : (0 : ℝ) ≤ 2)).2.2,
    baseCellsOsc_softTailTopWindow_unconditional
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
      (fun g ↦ abs_charPlaq_le_dim SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep g)
      3 1 (fun _ ↦ 1) β (cube4 2) r,
    (oneColdBox_S2_of_softTailTopWindow_pinnedMismatch SU2Group
      su2IsCompactConnectedSimpleLieGroup F_sc (by norm_num : 0 < 13728) 1 hmis).2.1⟩

end

end Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Probe

#print axioms Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D.stapledLinkDeficit
#print axioms Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D.stapledLinkDeficit_nonneg
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.sum_canonicalLieBasis_stapledFibrePair_sq_zero
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.sum_canonicalLieBasis_weighted_second_variation_zero
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.sum_canonicalLieBasis_freeEnergy_hessianTrace_le
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.stapledLinkAct_exitMove_commutator
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.simpleLie_exists_noncommuting_basis_generator
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.bandStepDim
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.iterBandStepDim
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.fourDim_band_crossing_of_pos_decrement
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.abelian_zero_decrement_stalls_foil
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.fiveDim_doubling_diverges_foil
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.softTailSharpness
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.softTailSharpness_pos
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.twoHundredFiftySix_mul_softAlpha_softTailSharpness_le
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.softTailTopWindowSeq
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.softTailPrefactor
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.softTailCutoffDepth
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.softTailUniformOscBound
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.baseCellsOsc_softTailTopWindow_unconditional
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.SoftTailTopWindowPinnedMismatchHyp
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.unboundedCold_of_softTailTopWindow_pinnedMismatch
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D.oneColdBox_S2_of_softTailTopWindow_pinnedMismatch
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Probe.probe_su2_basis_stapled_sum
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Probe.probe_su2_noncomm_and_band_trichotomy
#print axioms Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS2Probe.probe_su2_softTail_baseCells_and_S2
