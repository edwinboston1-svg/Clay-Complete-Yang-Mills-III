import Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

/-! Control 3 of `CorrelatorClauseFromLatticeTwoLoopMatching4D`:
the two-loop law asked of a matching whose weight carries the square of the two-loop logarithm
and not its cube. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.L1Translates Aperanton.OffDiagL1
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.AnisotropyDim6Suppression4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RungSchwingerLimit
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {c_AF Λ : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ)
    {tp : ℝ → ℝ}
    (hbad : Tendsto (fun r : ℝ ↦ r ^ 8 * |twoLoopLog (twoLoopRatio4D G L) Λ r| ^ 2 *
        (tp r - twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    CorrTwoLoopAsymptotic4D G L c_AF Λ tp :=
  corrTwoLoopAsymptotic_of_weighted_twoLoop_match G L hc hΛ hbad
