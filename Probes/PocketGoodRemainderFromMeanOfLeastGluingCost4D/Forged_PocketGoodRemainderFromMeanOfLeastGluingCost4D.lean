import Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D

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
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of the Markov step
   the set `{w₀ ≤ 2 c̄}` carries the WHOLE weight of the rest (the module proves the share
   `1/2`; the probe's two-value instance has the weight `2` of `3` on that set). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    {w₀ : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ} (hw₀_m : Measurable w₀)
    (hw₀_nn : ∀ y, 0 ≤ w₀ y) {Bw₀ : ℝ} (hw₀_b : ∀ y, w₀ y ≤ Bw₀)
    {cbar : ℝ} (hcbar : 0 < cbar)
    (hmean : ∫ y, restDensity G R hNf a β Λ S Vc U y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    (1 : ℝ) * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ∫ y, ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
          (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
  (goodRemainder_of_meanBound G R hNf a β Λ S Vc U hw₀_m hw₀_nn hw₀_b hcbar hmean).1
