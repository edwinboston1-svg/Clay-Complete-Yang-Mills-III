/-
  Known answers of root 1579,
  CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D.
  KA1: the empty set of kept links is a set that a gauge transformation sets to one.
  KA2: the decimated weight of SU(2) with its fundamental character is gauge invariant.
-/
import Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SwapDefectEnlargement Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.S3MeridianW1AndKeptDobrushinRow4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
open Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D

local notation "χ" => charPlaq SU2Group su2FundRep

namespace Aperanton.KantorovichRowProbe63

/-- KA1. -/
theorem ka1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] : Fixable (∅ : Finset (KeptLink N)) :=
  ⟨fun e ↦ kSrc e, fun _ ↦ 0, by simp, by simp⟩

/-- KA2. -/
theorem ka2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ℝ) (γ : Site4D N → SU2Group)
    (u : KeptLink N → SU2Group) :
    decimatedWeight χ t (act kSrc kTgt γ u) = decimatedWeight χ t u :=
  decimatedWeight_act continuous_chi (charPlaq_conj SU2Group su2FundRep) t γ u

end Aperanton.KantorovichRowProbe63

#print axioms Aperanton.KantorovichRowProbe63.ka1
#print axioms Aperanton.KantorovichRowProbe63.ka2
