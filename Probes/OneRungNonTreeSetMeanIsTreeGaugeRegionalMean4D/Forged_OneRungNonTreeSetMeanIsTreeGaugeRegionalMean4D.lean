import Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

/- FORGED CONTROL. A false claim that must be rejected: the reduction is claimed with the RAW
   exterior non-tree links of `U` as exterior data, the tree gauge NOT fixed. (The claim is
   false when `U` has non-trivial tree links: the right side then reads a configuration whose
   exterior is not gauge equivalent to the exterior of `U`.) -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {F : (Link4D Nf → G) → ℝ}
    (hF_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, F (gaugeTransform4D g U) = F U)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc U =
      regTreeGaugeCondExpect G hNf Λ s a β F Vc (fun v ↦ U v.1.1) :=
  stepSetCondExpect_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β hF_inv Vc U
