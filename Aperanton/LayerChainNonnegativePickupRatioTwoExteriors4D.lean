/-
  Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
  Behind a chain of layers that are convex jointly, the mean of a NONNEGATIVE function of the
  innermost layer, under any inner potential, moves between two exterior potentials by at most
  the FACTOR `exp (2 (ℓ lam / κ) sqrt (q^N) diam)`, in both directions.
-/
import Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D

/-!
# The ratio of the means of a nonnegative function for two exteriors

Layers `0, 1, 2, …` of dimensions `D 0, D 1, …`, the layer `0` outermost; `A k y x` couples the
layer `k + 1` (coordinates `y`) to the layer `k` (coordinates `x`). Root 881 bounds the
difference of the two means of a function bounded by `BG` by `2 BG (exp (2 ω) - 1)`, with
`ω = chainSlopeConst κ ℓ lam N (sqrt (D (N + 1)) (b - a))`. For a function that is small in the
mean and not in the supremum (the weight of a rare event), the bound that is needed is relative
to the mean. This module states it.

WHAT THE MODULE PROVES.

* `NPR0` (`layeredExteriorV_linPath_diff_bounds`). Under the hypotheses of root 881's coupling
  of the straight path through the chain, there is a number `Δ₀` with
  `Δ₀ - ω ≤ layeredExteriorV (N + 1) 1 y - layeredExteriorV (N + 1) 0 y ≤ Δ₀ + ω` for every
  `y` in the box of the layer `N + 1`.
* `NPR1` (`boxProbExpect_nonneg_pickup_ratio_behind_chain`). THE RATIO: for every continuous
  inner potential `J` and every continuous `G ≥ 0` on the box of the layer `N + 1`, the mean of
  `G` under `J + layeredExteriorV (N + 1)` at one end of the path is at most `exp (2 ω)` times
  its mean at the other end, in both directions.
* `NPR2` (`chainConvex_linPath_of_flat_ends`,
  `boxProbExpect_flatLayered_nonneg_pickup_ratio_of_flat_ends`). The hypothesis of the chain
  along the path from the joint convexity on the flat box at the two ends; the ratio on the
  flat box of all the layers, with no bound of `h` asked.
* `NPR3` (`boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors`). THE RATIO FOR TWO
  EXTERIOR POTENTIALS ON ONE FLAT BOX: if, for both exterior potentials `B₀`, `B₁` and every
  value `y` of the innermost layer `N + 1` in its box, the flat density of the layers
  `0, …, N` given `y` is midpoint convex with the modulus `κ`, the layers have the cross
  constant `ℓ`, and `B₁ - B₀` is `lam`-Lipschitz on the box of the layer `0`, then for EVERY
  continuous inner potential `J` and every continuous `G ≥ 0`, each of the two means of `G` is
  at most `exp (2 ω)` times the other.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; every number
of layers and every sequence of dimensions; a layer is coupled to the next layer only; one
modulus `κ > 0`; `G` continuous and nonnegative on the box of the innermost layer; no convexity
is asked of the inner potential `J`.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D

namespace Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D

noncomputable section

/-! ## Section 0 (`NPR0`). The difference of the exterior potentials at the two ends -/

/-- **`NPR0` (`layeredExteriorV_linPath_diff_bounds`).** The difference of the exterior
    potentials seen through the chain at the two ends of the path stays within
    `chainSlopeConst * diameter` of one number. -/
theorem layeredExteriorV_linPath_diff_bounds {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x)) :
    ∃ Δ₀ : ℝ, ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      Δ₀ - chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)) ≤
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y -
            layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y ∧
        layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y -
            layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y ≤
          Δ₀ + chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)) := by
  have hP := pathCrossLipOn_layeredExteriorV_linPath hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc
    hX hCC
  have hL0 := chainSlopeConst_nonneg (lam := lam) hκ hℓ hlam N
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy₀ : ∀ j : Fin (D (N + 1)), (fun _ : Fin (D (N + 1)) ↦ a) j ∈ Set.Icc a b :=
    fun _ ↦ ⟨le_rfl, hlt.le⟩
  refine ⟨layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 (fun _ ↦ a) -
    layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 (fun _ ↦ a), fun y hy ↦ ?_⟩
  have h2 : |(layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y -
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) -
        (layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 (fun _ ↦ a) -
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 (fun _ ↦ a))| ≤
      chainSlopeConst κ ℓ lam N * |(1 : ℝ) - 0| *
        Real.sqrt (∑ i : Fin (D (N + 1)), (y i - a) ^ 2) :=
    hP 0 h0 1 h1 y (fun _ ↦ a) hy hy₀
  have h3 : Real.sqrt (∑ i : Fin (D (N + 1)), (y i - a) ^ 2) ≤
      Real.sqrt (D (N + 1)) * (b - a) := sqrt_sum_sq_sub_le_diam hlt.le hy₀ hy
  have h4 : chainSlopeConst κ ℓ lam N * |(1 : ℝ) - 0| *
        Real.sqrt (∑ i : Fin (D (N + 1)), (y i - a) ^ 2) ≤
      chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)) := by
    rw [sub_zero, abs_one, mul_one]
    exact mul_le_mul_of_nonneg_left h3 hL0
  have h5 := abs_le.mp (h2.trans h4)
  constructor <;> linarith [h5.1, h5.2]

/-! ## Section 1 (`NPR1`). The ratio behind the chain -/

/-- **`NPR1` (`boxProbExpect_nonneg_pickup_ratio_behind_chain`).** THE RATIO OF THE MEANS OF A
    NONNEGATIVE FUNCTION OF THE INNERMOST LAYER AT THE TWO ENDS OF THE PATH. -/
theorem boxProbExpect_nonneg_pickup_ratio_behind_chain {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hCC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hG0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → 0 ≤ G y) :
    boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) G ≤
        Real.exp (2 * (chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)))) *
          boxProbExpect (D (N + 1)) a b
            (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) G ∧
      boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) G ≤
        Real.exp (2 * (chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)))) *
          boxProbExpect (D (N + 1)) a b
            (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) G := by
  obtain ⟨Δ₀, hΔ⟩ := layeredExteriorV_linPath_diff_bounds hlt hκ hℓ hlam hB₀ hh hhb hh_lip N
    hAc hX hCC
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = chainSlopeConst κ ℓ lam N *
      (Real.sqrt (D (N + 1)) * (b - a)) := ⟨_, rfl⟩
  rw [← hω] at hΔ ⊢
  have hLE : ∀ s : ℝ, Continuous (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s) :=
    fun s ↦ continuous_layeredExteriorV (B := linPath B₀ h) (t := s) hlt
      (continuous_linPath hB₀ hh s) (N + 1) hAc
  have hd : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      Δ₀ - ω ≤ (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) -
          (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) ∧
        (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) -
          (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) ≤ Δ₀ + ω := by
    intro y hy
    have h1 := hΔ y hy
    constructor <;> linarith [h1.1, h1.2]
  have hd' : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      -(Δ₀ + ω) ≤ (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) -
          (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) ∧
        (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) -
          (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) ≤ -(Δ₀ - ω) := by
    intro y hy
    have h1 := hΔ y hy
    constructor <;> linarith [h1.1, h1.2]
  have k1 := boxProbExpect_le_exp_mul_of_diff_bounds hlt (hJ.add (hLE 0)) (hJ.add (hLE 1))
    hG hG0 hd
  have k2 := boxProbExpect_le_exp_mul_of_diff_bounds hlt (hJ.add (hLE 1)) (hJ.add (hLE 0))
    hG hG0 hd'
  have e1 : Δ₀ + ω - (Δ₀ - ω) = 2 * ω := by ring
  have e2 : -(Δ₀ - ω) - -(Δ₀ + ω) = 2 * ω := by ring
  rw [e1] at k1
  rw [e2] at k2
  exact ⟨k1, k2⟩

/-! ## Section 2 (`NPR2`). The flat box, with the joint convexity at the two ends -/

/-- **`NPR2` (`chainConvex_linPath_of_flat_ends`).** The hypothesis of the chain at every point
    of the straight path, from the joint convexity on the flat box at the two ends. -/
theorem chainConvex_linPath_of_flat_ends {D : ℕ → ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h) (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 1 N (fun x ↦ A N y x)) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x) := by
  intro s hs y hy
  have hAy : Continuous fun x : Fin (D N) → ℝ ↦ A N y x :=
    (hAc N (Nat.lt_succ_self N)).comp ((continuous_const (y := y)).prodMk continuous_id)
  exact chainConvex_of_flatChainConvex (B := linPath B₀ h) (t := s) hlt hκ
    (continuous_linPath hB₀ hh s) N (fun x ↦ A N y x)
    (fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)) hAy
    (flatChainConvex_linPath_of_ends (hflat0 y hy) (hflat1 y hy) hs)

/-- **`NPR2` (`boxProbExpect_flatLayered_nonneg_pickup_ratio_of_flat_ends`).** The ratio on the
    flat box of all the layers, along the straight path, with the joint convexity asked at the
    two ends only. -/
theorem boxProbExpect_flatLayered_nonneg_pickup_ratio_of_flat_ends {D : ℕ → ℕ}
    {a b κ ℓ lam : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 1 N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hG0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → 0 ≤ G y) :
    boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 1 z)
          (fun z ↦ G (flatHead D (N + 1) z)) ≤
        Real.exp (2 * (chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)))) *
          boxProbExpect (flatDim D (N + 1)) a b
            (fun z ↦ J (flatHead D (N + 1) z) +
              flatLayeredDensity D A (linPath B₀ h) (N + 1) 0 z)
            (fun z ↦ G (flatHead D (N + 1) z)) ∧
      boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) ≤
        Real.exp (2 * (chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)))) *
          boxProbExpect (flatDim D (N + 1)) a b
            (fun z ↦ J (flatHead D (N + 1) z) +
              flatLayeredDensity D A (linPath B₀ h) (N + 1) 1 z)
            (fun z ↦ G (flatHead D (N + 1) z)) := by
  obtain ⟨Bh, hBh⟩ := (isCompact_univ_pi fun _ : Fin (D 0) ↦
    (isCompact_Icc : IsCompact (Set.Icc a b))).exists_bound_of_continuousOn hh.continuousOn
  have hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh := by
    intro x hx
    have h1 := hBh x (Set.mem_univ_pi.mpr hx)
    rwa [Real.norm_eq_abs] at h1
  have hCC := chainConvex_linPath_of_flat_ends hlt hκ.le hB₀ hh N hAc hflat0 hflat1
  rw [boxProbExpect_flatLayered_head_eq (B := linPath B₀ h) (t := 1) hlt
      (continuous_linPath hB₀ hh 1) (N + 1) hAc hJ hG,
    boxProbExpect_flatLayered_head_eq (B := linPath B₀ h) (t := 0) hlt
      (continuous_linPath hB₀ hh 0) (N + 1) hAc hJ hG]
  exact boxProbExpect_nonneg_pickup_ratio_behind_chain hlt hκ hℓ hlam hB₀ hh hhb hh_lip N
    hAc hX hCC hJ hG hG0

/-! ## Section 3 (`NPR3`). Two exterior potentials on one flat box -/

/-- **`NPR3` (`boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors`).** THE RATIO OF
    THE MEANS OF A NONNEGATIVE FUNCTION OF THE INNERMOST LAYER FOR TWO EXTERIOR POTENTIALS, ON
    ONE FLAT BOX, FROM THE JOINT MODULUS AND THE CROSS CONSTANT. -/
theorem boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors {D : ℕ → ℕ}
    {a b κ ℓ lam : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hG0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → 0 ≤ G y) :
    boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) ≤
        Real.exp (2 * (chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)))) *
          boxProbExpect (flatDim D (N + 1)) a b
            (fun z ↦ J (flatHead D (N + 1) z) +
              flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
            (fun z ↦ G (flatHead D (N + 1) z)) ∧
      boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) ≤
        Real.exp (2 * (chainSlopeConst κ ℓ lam N * (Real.sqrt (D (N + 1)) * (b - a)))) *
          boxProbExpect (flatDim D (N + 1)) a b
            (fun z ↦ J (flatHead D (N + 1) z) +
              flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
            (fun z ↦ G (flatHead D (N + 1) z)) := by
  obtain ⟨h, hhdef⟩ : ∃ h : (Fin (D 0) → ℝ) → ℝ, h = fun x ↦ B₁ x - B₀ x := ⟨_, rfl⟩
  have hh : Continuous h := by
    rw [hhdef]
    exact hB₁c.sub hB₀c
  have hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2) := by
    intro x y hx hy
    rw [hhdef]
    exact hdiff x y hx hy
  have hB1 : linPath B₀ h 1 = (fun _ : ℝ ↦ B₁) 0 := by
    funext x
    rw [hhdef]
    change B₀ x + 1 * (B₁ x - B₀ x) = B₁ x
    ring
  have hB0 : linPath B₀ h 0 = (fun _ : ℝ ↦ B₀) 0 := by
    funext x
    change B₀ x + 0 * h x = B₀ x
    ring
  have e1 : ∀ n : ℕ, flatLayeredDensity D A (linPath B₀ h) n 1 =
      flatLayeredDensity D A (fun _ ↦ B₁) n 0 :=
    flatLayeredDensity_congr D A (B := linPath B₀ h) (B' := fun _ ↦ B₁) (t := 1) (t' := 0)
      hB1
  have e0 : ∀ n : ℕ, flatLayeredDensity D A (linPath B₀ h) n 0 =
      flatLayeredDensity D A (fun _ ↦ B₀) n 0 :=
    flatLayeredDensity_congr D A (B := linPath B₀ h) (B' := fun _ ↦ B₀) (t := 0) (t' := 0)
      hB0
  have hf0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 0 N (fun x ↦ A N y x) := by
    intro y hy
    have h1 := hflat0 y hy
    unfold FlatChainConvex at h1 ⊢
    rw [e0 N]
    exact h1
  have hf1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 1 N (fun x ↦ A N y x) := by
    intro y hy
    have h1 := hflat1 y hy
    unfold FlatChainConvex at h1 ⊢
    rw [e1 N]
    exact h1
  have hres := boxProbExpect_flatLayered_nonneg_pickup_ratio_of_flat_ends hlt hκ hℓ hlam
    hB₀c hh hh_lip N hAc hX hf0 hf1 hJ hG hG0
  rw [e1 (N + 1), e0 (N + 1)] at hres
  exact hres

end

end Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
