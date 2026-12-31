import Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D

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

/- PROBE 1 (the degenerate instance: the empty region). The term distance of the empty region is
   `0`: no plaquette touches it and no coarse link is active for it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf (∅ : Finset (Site4D Nc)) S e} → G) :
    termDistance R hNf a β (∅ : Finset (Site4D Nc)) S U W y = 0 := by
  unfold termDistance
  rw [plaqTouchesRegion_empty, regActiveCoarseLinks_empty, Finset.sum_empty, Finset.sum_empty]
  ring

/- PROBE 2 (the bound of one term is exact at equal fields). The sum of the pair deficits of a
   field and itself at the four links of a plaquette is `0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} (U : Link4D N → G) (p : Plaquette4D N) :
    ∑ e ∈ plaqFourLinks p, pairDeficit R (U e) (U e) = 0 :=
  Finset.sum_eq_zero fun e _ ↦ pairDeficit_self R (U e)

/- PROBE 3 (the deficit of a link from the reference is `0` where the patched field is the
   reference). -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G) (e : Link4D Nf)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G)
    (h : touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e = W e) :
    refLinkDeficit R hNf Λ S U W e y = 0 := by
  unfold refLinkDeficit
  rw [h, pairDeficit_self]

/- PROBE 4 (the degenerate instance of the named statement in per-link form: no seed). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (t₀ η : ℝ) :
    PocketPerLinkMeanDistanceHyp L hNf a β S Vc U K (∅ : Finset (Site4D Nc)) t₀ η := by
  unfold PocketPerLinkMeanDistanceHyp
  intro P _ hP
  rw [Finset.inter_empty] at hP
  exact absurd hP Finset.not_nonempty_empty

/- PROBE 5 (the two constants of the named statement are the counts times the constants of one
   term): `64 * 384 = 24576` and `14336 * 8 = 114688`, with `64 = 16 * 4` and
   `14336 = 112 * 128`. -/
example : (16 * 4 : ℕ) * 384 = 24576 ∧ (112 * 128 : ℕ) * 8 = 114688 := by
  constructor <;> norm_num
