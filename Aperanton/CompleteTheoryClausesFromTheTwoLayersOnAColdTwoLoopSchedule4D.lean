/-
  Aperanton.CompleteTheoryClausesFromTheTwoLayersOnAColdTwoLoopSchedule4D
  The clauses of the complete theory as one existence statement: from the short-distance layer
  and the forty-six clauses on a cold two-loop schedule, a grounded theory with its curvature
  field system, its asymptotic-freedom clause, its conserved stress tensor, its operator
  product expansion and its forward-tube holomorphy.
-/
import Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

set_option linter.style.header false

/-!
# The clauses of the complete theory from the two layers on a cold two-loop schedule

## What it binds
The weld `spanningCutSet_clayComplete4D_of_simplyConnected` of the three structures on a cold
two-loop schedule, the short-distance layer `CoverSpanningCutSetLayer2AHyp`, the forty-six
clauses at the lattice limit `Layer3BSubExpMGFAtLatticeLimitHyp`, and the fields of
`ClayCompleteYangMills4D`: `MultiChannelCurvatureFieldSystem4D`,
`ShortDistanceAsymptoticFreedomClause4D`, `ConservedContinuumStressTensorClause4D`,
`ShortDistanceWilsonOPEClause4D`, `ForwardTubeHolomorphyClause4D`.

## What it proves
* `CTC1` (`completeTheory_clauses_of_twoLayers_on_cold_twoLoop_schedule`). For a simply
  connected compact connected simple Lie group whose carrier is faithful: from a cold two-loop
  schedule, the short-distance layer on every cold two-loop schedule and the forty-six clauses
  at the lattice limit, THERE IS a grounded theory `T` with a curvature field system `c1` on
  its core, an asymptotic-freedom clause `c2`, and with them a conserved stress tensor, an
  operator product expansion and the forward-tube holomorphy of `c1`.
* `CTC2` (`completeTheory_of_twoLayers_on_cold_twoLoop_schedule`). The same as
  `Nonempty (ClayCompleteYangMills4D G L)`.

## How it meets the other roots
The weld named concludes the three structures at once. Here its second conclusion is stated
alone and with its clauses in the conclusion, so that the passage from the two layers to the
clauses of the complete theory is one declaration.

## Its strength
Both statements take the cold schedule and the two layers as hypotheses; none is derived here.

## The domain of the theorems
Simply connected compact connected simple Lie groups whose carrier is faithful, `ℓ_conf > 0`,
base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.CompleteTheoryClausesFromTheTwoLayersOnAColdTwoLoopSchedule4D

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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

noncomputable section

/-- **`CTC1` (`completeTheory_clauses_of_twoLayers_on_cold_twoLoop_schedule`).** THE CLAUSES OF
    THE COMPLETE THEORY FROM THE TWO LAYERS: a grounded theory with its curvature field system,
    its asymptotic-freedom clause, its conserved stress tensor, its operator product expansion
    and its forward-tube holomorphy. -/
theorem completeTheory_clauses_of_twoLayers_on_cold_twoLoop_schedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp
      (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0) :
    ∃ (T : GroundedYangMills4D G L)
      (c1 : MultiChannelCurvatureFieldSystem4D G L T.toGroundedYangMills4DCore)
      (c2 : ShortDistanceAsymptoticFreedomClause4D G L T.toGroundedYangMills4DCore),
      Nonempty (ConservedContinuumStressTensorClause4D G L T.toGroundedYangMills4DCore c1) ∧
      Nonempty (ShortDistanceWilsonOPEClause4D G L T c1 c2) ∧
      Nonempty (ForwardTubeHolomorphyClause4D G L T.toGroundedYangMills4DCore c1) := by
  obtain ⟨-, ⟨Q⟩, -⟩ := spanningCutSet_clayComplete4D_of_simplyConnected L F_sc hplaq hcR hℓ
    hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hlayer3B
  exact ⟨Q.toGroundedYangMills4D, Q.jw1_local_poly, Q.jw2_asymptotic_freedom,
    ⟨Q.jw3_stress_tensor⟩, ⟨Q.jw4_wilson_ope⟩, ⟨Q.cp10_tube_holo⟩⟩

/-- **`CTC2` (`completeTheory_of_twoLayers_on_cold_twoLoop_schedule`).** The complete theory
    from the two layers on a cold two-loop schedule. -/
theorem completeTheory_of_twoLayers_on_cold_twoLoop_schedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp
      (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0) :
    Nonempty (ClayCompleteYangMills4D G L) :=
  (spanningCutSet_clayComplete4D_of_simplyConnected L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span hlayer3B).2.1

end

end Aperanton.CompleteTheoryClausesFromTheTwoLayersOnAColdTwoLoopSchedule4D
