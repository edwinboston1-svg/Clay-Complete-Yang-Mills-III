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

/- PROBE 1 (the degenerate instance of the mean form: no seed). With an empty seed set no pocket
   meets the seed and the statement holds with nothing asked. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (C₁ : ℝ) :
    PocketMeanLeastGluingCostHyp L hNf a β S Vc U K (∅ : Finset (Site4D Nc)) C₁ := by
  unfold PocketMeanLeastGluingCostHyp
  intro P _ hP
  rw [Finset.inter_empty] at hP
  exact absurd hP Finset.not_nonempty_empty

/- PROBE 2 (an instance of the mean form that asks something: no coupling). At `a = β = 0` the
   gluing cost of every filling is `0`, and the mean form holds for every seed set with the
   bound `w₀ = 0`, the number `c̄ = 1` and the constant `C₁ = 2`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) :
    PocketMeanLeastGluingCostHyp L hNf 0 0 S Vc U K Ω_seed 2 := by
  unfold PocketMeanLeastGluingCostHyp
  intro P _ hPm
  have h0 : ∀ (c : {e : Subtype S // touchHole hNf P S e} → G)
      (y : {e : Subtype S // ¬ touchHole hNf P S e} → G),
      gluingCost L.carrier.rep hNf (0 : ℝ) (0 : ℝ) P S Vc U c y = 0 := fun c y ↦ by
    unfold gluingCost touchCost
    rw [zero_mul, zero_mul, add_zero]
  have hc : 1 ≤ P.card := Finset.card_pos.mpr (hPm.mono Finset.inter_subset_left)
  have hc' : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hc
  refine ⟨fun _ ↦ 0, 0, 1, measurable_const, fun _ ↦ le_refl _, fun _ ↦ le_refl _, one_pos,
    fun y ↦ ⟨fun _ ↦ 1, le_of_eq (h0 _ y)⟩, by linarith, ?_⟩
  simp only [mul_zero, integral_zero, one_mul]
  exact integral_nonneg fun y ↦ (restDensity_pos G L.carrier.rep hNf 0 0 P S Vc U y).le

/- PROBE 3 (the arithmetic of the share). If twice `c` times the weight off the set is at most
   `c` times the whole weight and `c > 0`, the set carries half of the weight. -/
example (I J c : ℝ) (hc : 0 < c) (h : 2 * c * (I - J) ≤ c * I) : I ≤ 2 * J := by
  have e1 : 2 * c * (I - J) = 2 * (c * I) - 2 * (c * J) := by ring
  rw [e1] at h
  have h4 : c * I ≤ c * (2 * J) := by
    have e2 : c * (2 * J) = 2 * (c * J) := by ring
    rw [e2]
    linarith
  exact le_of_mul_le_mul_left h4 hc

/- PROBE 4 (the claim of the control is false). Two values of the rest with the weights `2`
   and `1` and the bounds `0` and `3`: the mean of the bound is `3 ≤ 1 * 3` (so `c̄ = 1`),
   and the set where the bound is at most `2 c̄` carries the weight `2`, less than the whole
   weight `3`. -/
example : (2 : ℝ) * 0 + 1 * 3 ≤ 1 * (2 + 1) ∧ ¬ ((1 : ℝ) * (2 + 1) ≤ 2) := by
  constructor <;> norm_num
