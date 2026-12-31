import Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D

/- FORGED CONTROL. A false claim that must be rejected: a region of blocks has no active coarse
   link (the count is at most `0` times the number of blocks; the module proves `8` times, and
   the probe shows that a region with a block has at least one active coarse link). -/
example (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Λ : Finset (Site4D Nc)) :
    (regActiveCoarseLinks Nc Λ).card ≤ 0 * Λ.card :=
  card_regActiveCoarseLinks_le Nc Λ
