/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

/-!
# Forged Control 2 for `Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D`

Tests that `schwartz_symSecondDiff_and_schwinger_o_a_sq` (`ICNR2b`) rejects weakening the
symmetric second-difference balance `c_plus = c_minus` to `c_plus + c_minus = 1` (which permits
the asymmetric one-sided shift `c_plus = 1, c_minus = 0`), alongside the compiled countermodel
proving that the one-sided `a_m⁻¹`-divided difference equals `1` and does not tend to `0`.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DForged2

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.EventuallyUnboundedColdSimplyConnected4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

/-- Compiled countermodel: for asymmetric one-sided weights `c_plus = 1, c_minus = 0`
    (satisfying `c_plus + c_minus = 1` but `c_plus ≠ c_minus`), the `a_m⁻¹`-rescaled
    difference on `x ↦ x` equals `1` for every `m : ℕ` and fails to tend to `0`. -/
theorem countermodel_oneSided_schwinger_not_o_a_sq :
    ¬ Tendsto (fun m : ℕ ↦
      (1 / ((m : ℝ) + 1))⁻¹ *
        |(1 : ℝ) * (0 + 1 / ((m : ℝ) + 1)) + 0 * (0 - 1 / ((m : ℝ) + 1)) - (1 + 0) * 0|)
      atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦
      (1 / ((m : ℝ) + 1))⁻¹ *
        |(1 : ℝ) * (0 + 1 / ((m : ℝ) + 1)) + 0 * (0 - 1 / ((m : ℝ) + 1)) - (1 + 0) * 0|) =
      fun _ : ℕ ↦ (1 : ℝ) := funext fun m ↦ by
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    simp only [one_mul, zero_add, zero_mul, add_zero, mul_zero, sub_zero, abs_of_pos hpos]
    exact inv_mul_cancel₀ hpos.ne'
  rw [heq]
  intro hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

/-- Deliberately forged invocation: weakens `hc_symm : c_plus = c_minus` to
    `hc_bent : c_plus + c_minus = 1` in `schwartz_symSecondDiff_and_schwinger_o_a_sq`.
    Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged2_oneSided_shift_refused
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → SU3Group) → ℝ)
    (hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ α m x))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (c_plus c_minus : ℝ) (hc_bent : c_plus + c_minus = 1)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (i₀ : Fin n) (v_dir : Fin 4 → ℤ)
    (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      (a_lat m)⁻¹ *
        ‖latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n
          (Function.update (fun i ↦ φ (αs i) m) i₀
            (siteSymSecondDiff c_plus c_minus
              (idxSite (cube4 (N_lat m)) v_dir) (φ (αs i₀) m))) F_s.1‖)
      atTop (𝓝 0) :=
  (schwartz_symSecondDiff_and_schwinger_o_a_sq N_lat a_lat β_lat ha_pos ha_zero hIR
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).continuous_wilsonPlaq
    φ hφ_cont M_shell hM_shell c_plus c_minus hc_bent).2 n αs i₀ v_dir F_s

end

end Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DForged2
