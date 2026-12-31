import Aperanton.RegionalFourPointInnerSideStep4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalFourPointInnerSideStep4D

/- PROBE (the known answer at the constant pickup). The regional integral of the constant 1 is
   the region's partition integral of root 898. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (s : G → ℝ) (a β : ℝ) (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeIntegral G hNf Λ s a β (fun _ ↦ (1 : ℝ)) Vc W_out =
      regTreeGaugePartition G hNf Λ s a β Vc W_out := by
  unfold regTreeGaugeIntegral regTreeGaugePartition
  refine integral_congr_ae (Eventually.of_forall fun W_in ↦ ?_)
  exact mul_one _

#print axioms regTreeGaugeIntegral_fourPoint_innerSide
#print axioms stepSetIntegral_fourPoint_regNonTree_of_treeGauge
