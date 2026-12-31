/-
  A forged claim against root 1579,
  CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D. STAKED 2026-12-19
  BEFORE THE RUN: the claim below says that the cold window follows from a family of matrices
  whose rows over the free links are at most one. The module holds the hypothesis `α < 1`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the argument `hα1`.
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

theorem forged_su2ColdWindowUpTo_of_krInterdep_fixed {β_max α : ℝ}
    (hβ : 0 ≤ β_max) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hkr : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ β_max →
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∃ A : Finset (KeptLink N), Fixable A ∧
          ∀ x, x ∉ A → ∑ y, (if y ∈ A then 0 else C x y) ≤ α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    SU2ColdWindowUpTo β_max :=
  su2ColdWindowUpTo_of_krInterdep_fixed hβ hα0 hα1 hkr
