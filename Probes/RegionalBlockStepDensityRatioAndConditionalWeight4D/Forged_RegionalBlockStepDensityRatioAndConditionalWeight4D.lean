import Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D

/- FORGED CONTROL. A false claim that must be rejected: under the hypotheses of `RDR2` the
   one-rung conditional weight of the event is at most 0 (the probe meets the hypotheses at the
   empty region for the sure event, whose conditional weight is 1). -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (Λ : Finset (Site4D Nc))
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : Subtype (regNonTreeLinkSet hNf Λ) → G) {Gain Cost : ℝ}
    (hgain : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      patchLinks (regNonTreeLinkSet hNf Λ) u U ∈ A →
      ∃ v₀ : Link4D Nc → G, Gain ≤
        β * ∑ p ∈ regCollarPlaquettes hNf Λ, ((d : ℝ) - charPlaq G R
          (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u U) p)) +
        a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (Vc ℓ) -
            stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u U) ℓ (v₀ ℓ)))
    (hcost : ∀ u' : Subtype (regNonTreeLinkSet hNf Λ) → G,
      (∀ i : Subtype (regNonTreeLinkSet hNf Λ),
        (d : ℝ) - charPlaq G R ((c i)⁻¹ * u' i) < ε) →
      β * ∑ p ∈ regCollarPlaquettes hNf Λ, ((d : ℝ) - charPlaq G R
          (plaquetteHolonomy4D (patchLinks (regNonTreeLinkSet hNf Λ) u' U) p)) +
        a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          stapledPathDeficit R (patchLinks (regNonTreeLinkSet hNf Λ) u' U) ℓ (Vc ℓ) ≤ Cost) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β (regNonTreeLinkSet hNf Λ)
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤ 0 :=
  regional_stepSetCondExpect_indicator_le G R hd hNf ha β Λ hM hMε hA Vc U c hgain hcost
