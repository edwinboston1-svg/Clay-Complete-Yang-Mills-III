import Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D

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

/- PROBE 1 (the degenerate instance: the empty region). The empty region has no active coarse
   link and no plaquette that touches it. -/
example (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (regActiveCoarseLinks Nc (∅ : Finset (Site4D Nc))).card = 0 := by
  have h := card_regActiveCoarseLinks_le Nc (∅ : Finset (Site4D Nc))
  rw [Finset.card_empty, Nat.mul_zero] at h
  exact Nat.le_zero.mp h

example {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (plaqTouchesRegion hNf (∅ : Finset (Site4D Nc))).card = 0 := by
  have h := card_plaqTouchesRegion_le hNf (∅ : Finset (Site4D Nc))
  rw [Finset.card_empty, Nat.mul_zero] at h
  exact Nat.le_zero.mp h

/- PROBE 2 (the claim of the control is false). A coarse link that leaves a block of the region
   is active for it, so a region with a block has at least one active coarse link. -/
example (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Λ : Finset (Site4D Nc)) (z : Site4D Nc)
    (μ : Fin 4) (hz : z ∈ Λ) : 1 ≤ (regActiveCoarseLinks Nc Λ).card :=
  Finset.card_pos.mpr ⟨(z, μ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hz⟩⟩

/- PROBE 3 (the factor of the rest does not read the filling of the hole). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (x x' : {e : Subtype S // touchHole hNf Λ S e} → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)) =
      restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x', y)) := by
  rw [restFactor_touchPatch_eq_restDensity, restFactor_touchPatch_eq_restDensity]

/- PROBE 4 (the degenerate instance of the named statement: no seed). With an empty seed set no
   pocket meets the seed and the statement holds with nothing asked. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (α C₁ : ℝ) :
    PocketGoodRemainderMeanGluingCostHyp L hNf a β S Vc U K (∅ : Finset (Site4D Nc)) α C₁ := by
  unfold PocketGoodRemainderMeanGluingCostHyp
  intro P _ hP
  rw [Finset.inter_empty] at hP
  exact absurd hP Finset.not_nonempty_empty

/- PROBE 5 (an instance of the named statement that asks something: no coupling). At
   `a = β = 0` the gluing cost of every filling is `0`, and the statement holds for every seed
   set with the share `α = 1` (the good set is everything), the bound `w₀ = 0`, the constant
   `C₁ = 0` and the filling by the identity. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) :
    PocketGoodRemainderMeanGluingCostHyp L hNf 0 0 S Vc U K Ω_seed 1 0 := by
  unfold PocketGoodRemainderMeanGluingCostHyp
  intro P _ _
  have h0 : ∀ (c : {e : Subtype S // touchHole hNf P S e} → G)
      (y : {e : Subtype S // ¬ touchHole hNf P S e} → G),
      gluingCost L.carrier.rep hNf (0 : ℝ) (0 : ℝ) P S Vc U c y = 0 := fun c y ↦ by
    unfold gluingCost touchCost
    rw [zero_mul, zero_mul, add_zero]
  refine ⟨Set.univ, fun _ ↦ 0, 0, 0, MeasurableSet.univ, measurable_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simp
  · intro y _
    exact ⟨fun _ ↦ 1, le_of_eq (h0 _ y)⟩
  · exact le_of_eq (by rw [one_mul, Set.indicator_univ])
  · exact le_of_eq (zero_mul _).symm
  · simp only [mul_zero, integral_zero, zero_mul, le_refl]

/- PROBE 6 (the constant with no cell). At `n = 0` the counts are `0`, and with a mean cost at
   most `0` the constant of the pocket weight is at most `q₀ ^ 0`. -/
example {d : ℕ} (hd : 1 ≤ d) {a β ε θ τ cbar C₁ mgain : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) {M : ℕ} (hM : 0 < M) (hc : cbar ≤ 0) :
    (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 0 *
        Real.exp ((1 + τ) * ((16 * β * ((0 : ℕ) : ℝ) + 112 * a * ((0 : ℕ) : ℝ)) * ε) +
          (1 + θ) * cbar - ((0 : ℕ) : ℝ) * mgain) *
        ((M : ℝ) ^ (d * (d * 2))) ^ 0 ≤
      ((Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ - mgain) *
        ((M : ℝ) ^ (d * (d * 2))) ^ 128) ^ 0 :=
  pocketConstant_le_pow hd ha hβ hε hθ hτ hM (n := 0) (nact := 0) (ntouch := 0) (nhole := 0)
    (le_refl _) (le_refl _) (le_refl _) (by rw [Nat.cast_zero, mul_zero]; exact hc)
