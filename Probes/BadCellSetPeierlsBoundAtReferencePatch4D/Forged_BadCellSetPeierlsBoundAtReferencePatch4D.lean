import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of `RPP4` the
   one-rung conditional weight of the event is at most 0 (the probe meets the hypotheses with
   the empty set of cells for the sure event, whose conditional weight is 1). -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c : Subtype (regNonTreeLinkSet hNf Λ) → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β (regNonTreeLinkSet hNf Λ)
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤ 0 :=
  regional_badCellSet_stepSetCondExpect_le G R hd hNf ha hβ Λ B hB hδf hgap hM hMε hθ hθτ hA
    Vc U hAbad c
