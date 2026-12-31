/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D

/-!
# Probe for Central-Cover Free-Base-Tower Layer-3B Reduction and All-20-Family Wall-3A Welds

Exercises `probe_wall3A_ratios_and_slope`, `probe_primary18_so3_refl0SymPartner`, and
`probe_all20_su2_spin8_so5_e6ad`, and prints kernel axioms for all exported theorems.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesCentralCoverFreeTowerProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVOctaveScales4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D hiding covPullbackRawField
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D

/-- Known-answer check on coupling ratios, amplitude ratios, one-loop shift, variance-floor slope
    inequality, and chiral spin cover kernel cardinality. -/
theorem probe_wall3A_ratios_and_slope :
    killingCouplingRatio su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup = 4 ∧
    killingAmplitudeRatio su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    hasenfratzOneLoopShift su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    (44 : ℝ) / Real.pi ^ 2 < 8 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    Nat.card (semiSpin4kCover 2).ker = 2 := by
  have h := su2_so3_and_spin8_wall3A_ratios_and_slope
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Known-answer check that `primary18_covPullback_cellRefl0SymPartner_eq_self` holds along the
    double cover `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3` without matching cover and target
    characters (`d_sc = 2 ≠ 3 = L.repDim`). -/
theorem probe_primary18_so3_refl0SymPartner
    (b : CurvatureRenormTower4D) (m : ℕ) :
    have : NeZero (twoLoopTorusSide 2 id m) :=
      ⟨(twoLoopTorusSide_pos (by decide : 0 < 2) id m).ne'⟩
    let F_so3 := sonFaithfulGaugeCarrier 3 (by decide)
    let ψ_sc := covPullbackRawField so3IsCompactConnectedSimpleLieGroup F_so3 sun2ToSO3Group
      1 2 1 (fun _ ↦ 0) id b canonicalReflWiredPUV
    cellRefl0SymPartner (kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D (.stress2pp 0 1)))
      (centredShiftScale su2FaithfulCarrier.wilsonPlaq
        (1 * (twoLoopSpacing 1 2 m)⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        1 (cube4 (twoLoopTorusSide 2 id m)) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)) =
    centredShiftScale su2FaithfulCarrier.wilsonPlaq
      (1 * (twoLoopSpacing 1 2 m)⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
      1 (cube4 (twoLoopTorusSide 2 id m)) (ψ_sc (embedTag4D (.stress2pp 0 1)) m) := by
  have : NeZero (twoLoopTorusSide 2 id m) :=
    ⟨(twoLoopTorusSide_pos (by decide : 0 < 2) id m).ne'⟩
  have hp := primary18_covPullback_cellRefl0SymPartner_eq_self
    su2FaithfulCarrier so3IsCompactConnectedSimpleLieGroup (sonFaithfulGaugeCarrier 3 (by decide))
    sun2ToSO3Group sun2ToSO3Group_continuous_surjective_compat.1
    1 2 1 (fun _ ↦ 0) (fun _ ↦ 1) id b canonicalReflWiredPUV
    (kroneckerThetaSign nonTagBijectiveEmbed)
    (fun t ↦ rfl)
  exact hp.2.1 (.stress2pp 0 1) trivial m

/-- Known-answer check instantiating `all20_wall3A_and_freeTowerLayer3B_master_weld` across four
    representative constructors covering all three branches (`SU(2)`, `Spin(8)`, `SO(5)`, and
    adjoint `E₆`). -/
theorem probe_all20_su2_spin8_so5_e6ad :
    isCyclicSCTag20 (CompactSimpleGaugeFamily.suSC 1 le_rfl).tag = true ∧
    (∃ (k : ℕ) (hk : 2 ≤ k),
      CompactSimpleGaugeFamily.spinDeven 2 le_rfl = .spinDeven k hk ∧
      killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2) ∧
    2 ≤ (CompactSimpleGaugeFamily.soOdd 2 le_rfl).pi1Order ∧
    2 ≤ CompactSimpleGaugeFamily.e6Ad.pi1Order := by
  have h1 := all20_wall3A_and_freeTowerLayer3B_master_weld (.suSC 1 le_rfl)
  have h2 := all20_wall3A_and_freeTowerLayer3B_master_weld (.spinDeven 2 le_rfl)
  have h3 := all20_wall3A_and_freeTowerLayer3B_master_weld (.soOdd 2 le_rfl)
  have h4 := all20_wall3A_and_freeTowerLayer3B_master_weld .e6Ad
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1 with ⟨hc, _⟩ | ⟨k, _, h, _⟩ | ⟨hq, _⟩
    · exact hc
    · cases h
    · exact absurd hq (by decide)
  · rcases h2 with ⟨hc, _⟩ | ⟨k, hk, h, hr, _⟩ | ⟨hq, _⟩
    · exact absurd hc (by decide)
    · exact ⟨k, hk, h, hr⟩
    · exact absurd hq (by decide)
  · rcases h3 with ⟨hc, _⟩ | ⟨k, _, h, _⟩ | ⟨hq, _⟩
    · exact absurd hc (by decide)
    · cases h
    · exact hq
  · rcases h4 with ⟨hc, _⟩ | ⟨k, _, h, _⟩ | ⟨hq, _⟩
    · exact absurd hc (by decide)
    · cases h
    · exact hq

#print axioms probe_wall3A_ratios_and_slope
#print axioms probe_primary18_so3_refl0SymPartner
#print axioms probe_all20_su2_spin8_so5_e6ad

end Aperanton.All20FamiliesCentralCoverFreeTowerProbe
