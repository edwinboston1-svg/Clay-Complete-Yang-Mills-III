import Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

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
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D

/- PROBE 1 (the smallest size). A connected pocket with a cell `z` holds a connected pocket of
   exactly one cell that contains `z`. -/
example {Nc : Fin 4 → ℕ} {K : ℕ} {P : Finset (Site4D Nc)} (hP : IsStepConnected4D K P)
    {z : Site4D Nc} (hz : z ∈ P) :
    ∃ P' : Finset (Site4D Nc), P' ⊆ P ∧ z ∈ P' ∧ IsStepConnected4D K P' ∧ P'.card = 1 :=
  exists_stepConnected_subset_card_eq hP hz 1 le_rfl (Finset.card_pos.mpr ⟨z, hz⟩)

/- PROBE 2 (the degenerate instance: the empty pocket). The event that every cell of the empty
   pocket is bad is the whole space. -/
example {Ω : Type*} {Nc : Fin 4 → ℕ} (bad : Site4D Nc → Set Ω) :
    allBadEvent bad (∅ : Finset (Site4D Nc)) = Set.univ := by
  ext ω
  exact ⟨fun _ ↦ Set.mem_univ ω, fun _ z hz ↦ absurd hz (Finset.notMem_empty z)⟩

/- PROBE 3 (the claim of the control is false). A pocket of one cell holds no pocket of two
   cells: the bound `k ≤ |P|` of the statement cannot be dropped. -/
example {Nc : Fin 4 → ℕ} (z : Site4D Nc) :
    ¬ ∃ P' : Finset (Site4D Nc), P' ⊆ {z} ∧ P'.card = 2 := by
  rintro ⟨P', hsub, hcard⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_singleton, hcard] at h
  omega

/- PROBE 4 (the degenerate instance of the named statement at one size: no seed). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K k : ℕ) (t₀ η : ℝ) :
    PocketPerLinkMeanDistanceAtSizeHyp L hNf a β S Vc U K (∅ : Finset (Site4D Nc)) k t₀ η := by
  unfold PocketPerLinkMeanDistanceAtSizeHyp
  intro P _ _ hP
  rw [Finset.inter_empty] at hP
  exact absurd hP Finset.not_nonempty_empty

/- PROBE 5 (the statement at one size asks less than the statement for all sizes). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {t₀ η : ℝ}
    (h : PocketPerLinkMeanDistanceHyp L hNf a β S Vc U K Ω_seed t₀ η) :
    ∀ k : ℕ, PocketPerLinkMeanDistanceAtSizeHyp L hNf a β S Vc U K Ω_seed k t₀ η :=
  fun k ↦ pocketPerLinkMeanDistanceAtSizeHyp_of_allSizes L hNf a β S Vc U K Ω_seed k h
