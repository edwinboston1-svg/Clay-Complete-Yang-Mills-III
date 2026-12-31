import Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

/- PROBE (the known answer of the change of variables). At the trivial gauge function the
   change of variables is the reindexing alone. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (x : NonTreeIn4D Nc Nf hNf Λ) :
    regTreeGaugeInEquiv G hNf Λ (fun _ ↦ 1) u x = u (regNonTreeIdxEquiv hNf Λ x) := by
  rw [regTreeGaugeInEquiv_apply]
  simp

#print axioms integral_patchLinks_regNonTree_eq_treeGauge
#print axioms stepSetCondExpect_regNonTree_eq_treeGauge
