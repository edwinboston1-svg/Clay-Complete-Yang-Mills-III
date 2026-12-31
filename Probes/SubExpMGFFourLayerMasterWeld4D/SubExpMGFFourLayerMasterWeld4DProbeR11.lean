import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Probe of the round on the clustering clause (the Clay-synthesis page, section 9W.3)

R1, R2: the two lemmas of the round at the channels of the route.

R3: THE FORMER CLAUSE STILL SERVES. The clause in the form it had until 2026-11-29 (constants
that converge to `K_mesh x`) gives, along a subsequence on which the families converge, what
the mesh-limit theorem asks, with the larger of `K_mesh x` and the variance of the limit as
its constant: `mcGapClause_of_former` and then `mcGapE_along_subsequence`.

No row proves a hypothesis of a route. 2026-11-29.
Written by the script s3/repair/r11/gen_probes_r11.mjs.
-/

set_option autoImplicit false

namespace Aperanton.SubExpMGFFourLayerMasterWeld4DProbeR11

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

/-- R1. The former clause gives the present one, at the channels of the route. -/
abbrev r1_former_clause_gives_present := @mcGapClause_of_former FullChannelIdx4D

/-- R2. The present clause along a subsequence, at the channels of the route. -/
abbrev r2_clause_along_subsequence := @mcGapE_along_subsequence FullChannelIdx4D

/-- R3. The former clause, along a subsequence on which the families converge. -/
theorem r3_former_clause_along_subsequence {ι : Type*} {θ_sign : ι → ℝ}
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hconv : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq (ν k) n αs F) atTop (𝓝 (S_mix n αs F)))
    (K_mesh : (MCPChain ι →₀ ℝ) → ℝ) {Δ_full δ_mesh : ℝ}
    (hformer : ∀ (x : MCPChain ι →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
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
  mcGapE_along_subsequence S_seq S_mix hν hconv K_mesh
    (mcGapClause_of_former S_seq K_mesh hformer)

end

end Aperanton.SubExpMGFFourLayerMasterWeld4DProbeR11
