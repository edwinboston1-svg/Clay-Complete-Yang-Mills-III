import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

/- FORGED CONTROL. A false claim that must be rejected: a connected pocket with a cell `z` holds
   a connected pocket of exactly `k` cells through `z` for EVERY `k ≥ 1` (the module proves it
   for `1 ≤ k ≤ |P|`; the probe shows that a pocket of one cell holds no pocket of two). -/
example {Nc : Fin 4 → ℕ} {K : ℕ} {P : Finset (Site4D Nc)} (hP : IsStepConnected4D K P)
    {z : Site4D Nc} (hz : z ∈ P) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ P' : Finset (Site4D Nc), P' ⊆ P ∧ z ∈ P' ∧ IsStepConnected4D K P' ∧ P'.card = k :=
  exists_stepConnected_subset_card_eq hP hz
