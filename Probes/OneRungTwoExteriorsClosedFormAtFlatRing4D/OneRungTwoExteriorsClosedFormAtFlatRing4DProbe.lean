import Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D

/- PROBE 1 (the claim of the control is false). Under the hypotheses of `roughGroupWeight_nonneg`
   the number `p` is nonnegative, so it is not at most `-1`. -/
example {d : ℕ} (hd : 1 ≤ d) {g a β θ τ ε ε' T : ℝ}
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (hT : 0 ≤ T) (δ_f δ_w : ℝ) {M : ℕ} (hM : 1 ≤ M) (nA nP nL : ℕ) :
    ¬ (roughGroupWeight d g a β θ τ ε ε' T δ_f δ_w M nA nP nL ≤ -1) := by
  have h := roughGroupWeight_nonneg hd hg ha hβ hθ hτ hε hε' hT δ_f δ_w hM nA nP nL
  intro hneg
  linarith

/- PROBE 2 (degenerate instances). A two-sided ratio weakened to its own constant; the product
   of the rough functions over an empty range is the constant 1. -/
example {δ μ x y : ℝ} (hμ : 0 ≤ μ) (hy : 0 ≤ y)
    (h : Real.exp (-δ) * μ * y ≤ x ∧ x ≤ Real.exp δ * μ * y) :
    Real.exp (-δ) * μ * y ≤ x ∧ x ≤ Real.exp δ * μ * y :=
  twoSided_weaken (le_refl δ) hμ hy h

example {Ω : Type*} (χ : ℕ → Ω → ℝ) (a : ℕ) (ω : Ω) : roughRangeProd χ a a ω = 1 := by
  unfold roughRangeProd
  rw [Finset.Ico_self, Finset.prod_empty]

example {Ω : Type*} [MeasurableSpace Ω] (χ : ℕ → Ω → ℝ) (a : ℕ) (ω : Ω) :
    0 ≤ roughRangeProd χ a a ω ∧ roughRangeProd χ a a ω ≤ 1 :=
  (roughRangeProd_measurable_and_range χ a a
    (fun _ h1 h2 ↦ absurd h2 (not_lt.mpr h1)) (fun _ h1 h2 ↦ absurd h2 (not_lt.mpr h1))).2 ω

/- PROBE 3 (the reading predicate). A constant function reads every region; a function that
   reads the empty region takes one value at all fine configurations. -/
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (c : ℝ) :
    ReadsTreeGaugeOn hNf Λ (fun _ : Link4D Nf → G ↦ c) :=
  fun _ _ _ ↦ rfl

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : (Link4D Nf → G) → ℝ)
    (hf : ReadsTreeGaugeOn hNf (∅ : Finset (Site4D Nc)) f) (U₁ U₂ : Link4D Nf → G) :
    f U₁ = f U₂ :=
  hf U₁ U₂ fun _ hw ↦ absurd hw (Finset.notMem_empty _)

/- PROBE 4 (the regions). The ball and its buffer lie in the first nested region; the 3-collar
   of the ball lies in the region of index `M' + 2` when `idx M' ≥ 1`, and that of the stride
   group `q` when `q + 1 ≤ idx M'`. -/
example {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ)
    (z : Site4D Nc) (hz : z ∈ concentricBlockAnnulus4D z₀ 0 (n + 1)) :
    z ∈ nestedBallAnnulusBlockRegion4D z₀ n idx 1 :=
  ball_subset_nestedRegion_one z₀ n idx hz

example {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
    (q M' : ℕ) (hq : q + 1 ≤ idx M') :
    regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (M' + 2) :=
  regCollar3_strideGroup_subset_nestedRegion z₀ n q M' hq

/- PROBE 5 (the main statement is available for every group of the class). The radius of the
   closed form is positive and below 1/100. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 100 := by
  obtain ⟨r_0, hpos, -, h100, -⟩ := nestedBallAnnulus_oneRung_twoExteriors_closedForm L
  exact ⟨r_0, hpos, h100⟩
