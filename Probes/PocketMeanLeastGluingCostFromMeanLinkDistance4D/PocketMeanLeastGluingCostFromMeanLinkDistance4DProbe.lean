import Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D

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

/- PROBE 1 (the degenerate instance: the empty region). No fine link is read by the empty
   region: no plaquette touches it and no coarse link is active for it. -/
example {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ¬ readByRegion hNf (∅ : Finset (Site4D Nc)) e := by
  unfold readByRegion
  rw [plaqTouchesRegion_empty, regActiveCoarseLinks_empty]
  rintro (⟨p, hp, _⟩ | ⟨ℓ, hℓ, _⟩)
  · exact absurd hp (Finset.notMem_empty p)
  · exact absurd hℓ (Finset.notMem_empty ℓ)

/- PROBE 2 (the link distance over no link is `0`). -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    linkDistance R hNf Λ S U W (∅ : Finset (Link4D Nf)) y = 0 := by
  unfold linkDistance
  rw [Finset.sum_empty]

/- PROBE 3 (the bound is exact at distance `0`). When the patched field agrees with the
   reference on the links read by the region, the gluing cost of the reference filling IS the
   reference's own cost. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U W : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G)
    (hW : ∀ e : Link4D Nf, readByRegion hNf Λ e →
      touchPatch hNf Λ S U (holeRestriction hNf Λ S W, y) e = W e) :
    gluingCost R hNf a β Λ S Vc U (holeRestriction hNf Λ S W) y =
      touchCost R hNf a β Λ Vc W := by
  unfold gluingCost
  exact touchCost_congr_on_reads R hNf a β Λ Vc hW

/- PROBE 4 (the degenerate instance of the named statement in link form: no seed). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β θ τ : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (C₁ : ℝ) :
    PocketMeanLinkDistanceHyp L hNf a β θ τ S Vc U K (∅ : Finset (Site4D Nc)) C₁ := by
  unfold PocketMeanLinkDistanceHyp
  intro P _ hP
  rw [Finset.inter_empty] at hP
  exact absurd hP Finset.not_nonempty_empty

/- PROBE 5 (the claim of the control is false). The cost of the empty region is `0`, so it is
   not at least `1`. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    ¬ (1 ≤ touchCost R hNf a β (∅ : Finset (Site4D Nc)) Vc U) := by
  rw [touchCost_empty]
  norm_num
