import Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of `JBC2` the
   one-rung conditional weight that every group holds a bad cell is at most 0 (the probe shows
   the weight 1 when there is no group, on every region). -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) {ι : Type*} [Fintype ι]
    (Γ : ι → Finset (Site4D Nc)) (hΓ : ∀ i, Γ i ⊆ Θ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ)
        ((⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      0 :=
  simple_jointBadCells_stepSetCondExpect_le L hNf ha hβ Θ Γ hΓ hdisj hδf hgap hM hMε hθ hθτ
    hε' hT Vc U hV hflat
