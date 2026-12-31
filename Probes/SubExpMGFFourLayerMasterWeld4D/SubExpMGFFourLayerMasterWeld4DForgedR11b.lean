import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Control (b) of the round on the clustering clause: no bound of the constants

The statement of `mcGapE_along_subsequence` (the weld's one use of the clustering clause) with a
clause that has LOST its middle part: the constants `κ_m` are not bounded by anything. The lemma
asks them bounded, up to the error, by the larger of `K_mesh x` and the variance of the member.

The Clay-synthesis page, section 9W.3. It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/r11/gen_probes_r11.mjs.
-/

set_option autoImplicit false

namespace Aperanton.SubExpMGFFourLayerMasterWeld4DForgedR11b

open Filter Topology MeasureTheory Finset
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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D

noncomputable section

theorem forged_clause_without_the_bound_of_its_constants {ι : Type*} {θ_sign : ι → ℝ}
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hconv : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq (ν k) n αs F) atTop (𝓝 (S_mix n αs F)))
    (K_mesh : (MCPChain ι →₀ ℝ) → ℝ) {Δ_full δ_mesh : ℝ}
    (hgapE_bad : ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) :
    ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_k e_k : ℕ → ℝ,
      Tendsto κ_k atTop (𝓝 (max (K_mesh x)
        (mcForm S_mix θ_sign x x -
          (mcForm S_mix θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2))) ∧
      Tendsto e_k atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
        |mcForm (S_seq (ν k)) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq (ν k)) θ_sign x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
          κ_k k * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_k k :=
  mcGapE_along_subsequence S_seq S_mix hν hconv K_mesh hgapE_bad

end

end Aperanton.SubExpMGFFourLayerMasterWeld4DForgedR11b
