/-
  Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
  Along the straight path between two exterior potentials, the exterior potential seen through
  a chain of layers that are convex jointly is coupled to the path with the constant
  `(ℓ lam / κ) sqrt (q^N)`; the mean of a bounded function of the innermost layer, under any
  inner potential, moves by the matching amount.
-/
import Aperanton.LayerChainConditionalMeanGlobalSlope4D

/-!
# The coupling of a straight path of exteriors through a chain of layers

Layers `0, 1, 2, …` of dimensions `D 0, D 1, …`, the layer `0` outermost; `A k y x` couples the
layer `k + 1` (coordinates `y`) to the layer `k` (coordinates `x`). Two exterior potentials on
the layer `0` are joined by the straight path `linPath B₀ h t = B₀ + t h`.

WHAT THE MODULE PROVES.

* `LPC0` (`sub_le_of_uniform_subdivision`). If `Φ s' - Φ s ≤ (s' - s) (c + G s - G s')` for
  `t ≤ s ≤ s' ≤ t'` with `G` bounded on `[t, t']`, then `Φ t' - Φ t ≤ (t' - t) c` (the interval
  is cut into `n` equal pieces; the terms of `G` telescope).
* `LPC1` (`linPath`, `continuous_linPath`, `layeredExteriorV_linPath_sandwich`). THE SANDWICH
  ALONG THE PATH: for `t ≤ t'`, every number of layers `n` and every `y`,
  `(t' - t) condMeanV_{t'} n y ≤ layeredExteriorV n t' y - layeredExteriorV n t y
  ≤ (t' - t) condMeanV_t n y` (root 866's sandwich of the free energy, layer by layer).
* `LPC2` (`layeredExteriorV_linPath_mixed_le`, `pathCrossLipOn_layeredExteriorV_linPath`).
  THE COUPLING THROUGH THE CHAIN: if for every `s` in `[0, 1]` and every value `y` of the
  layer `N + 1` in its box the chain of the layers `N, …, 0` with the inner potential
  `A N y ·` is convex with the modulus `κ`, the layers have the cross constant `ℓ`, and `h` is
  bounded and `lam`-Lipschitz, then `layeredExteriorV (N + 1)` along the path satisfies
  `PathCrossLipOn` with the constant `chainSlopeConst κ ℓ lam N = (ℓ lam / κ) sqrt (q^N)`.
* `LPC3` (`boxProbExpect_le_exp_mul_of_diff_bounds`,
  `boxProbExpect_abs_sub_le_of_diff_bounds`). For two continuous box densities whose
  difference stays between `c₁` and `c₂` on the box: the mean of a nonnegative function grows
  by at most the factor `exp (c₂ - c₁)`, and the mean of a function bounded by `BG` moves by
  at most `2 BG (exp (c₂ - c₁) - 1)`. No convexity is asked.
* `LPC4` (`boxProbExpect_bounded_pickup_behind_chain`,
  `boxProbExpect_flatLayered_bounded_pickup`). THE BOUNDED PICKUP: under the hypotheses of
  `LPC2`, for EVERY continuous inner potential `J` on the layer `N + 1` and every continuous
  `G` bounded by `BG` on its box, the mean of `G` under `J + layeredExteriorV (N + 1)` moves
  between the two ends of the path by at most
  `2 BG (exp (2 chainSlopeConst (sqrt (D (N + 1)) (b - a))) - 1)`; the same on the flat box
  of all the layers (root 871's marginal identity).

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; every number
of layers and every sequence of dimensions; a layer is coupled to the next layer only; the two
exteriors are joined by the straight path, and the chain is convex with one modulus `κ > 0` at
every point of the path; the inner potential `J` of `LPC4` is any continuous function.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D

namespace Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

noncomputable section

/-! ## Section 0 (`LPC0`). The subdivision of an interval -/

/-- **`LPC0` (`sub_le_of_uniform_subdivision`).** A one-sided bound of increments with a
    telescoping bounded term. -/
theorem sub_le_of_uniform_subdivision {Φ G : ℝ → ℝ} {t t' c M : ℝ} (htt : t ≤ t')
    (hG : ∀ s, t ≤ s → s ≤ t' → |G s| ≤ M)
    (hstep : ∀ s s', t ≤ s → s ≤ s' → s' ≤ t' →
      Φ s' - Φ s ≤ (s' - s) * (c + (G s - G s'))) :
    Φ t' - Φ t ≤ (t' - t) * c := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hG t le_rfl htt)
  refine le_of_forall_nat_le_add_div (K := (t' - t) * (2 * M))
    (mul_nonneg (sub_nonneg.mpr htt) (by linarith)) ?_
  intro n hnpos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (t' - t) / (n : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδdef]
    exact div_nonneg (sub_nonneg.mpr htt) hnr.le
  have hδn : δ * n = t' - t := (eq_div_iff hnr.ne').mp hδdef
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ k, τ k = t + (k : ℝ) * δ :=
    ⟨fun k ↦ t + (k : ℝ) * δ, fun _ ↦ rfl⟩
  have hτ0 : τ 0 = t := by
    rw [hτ]
    simp
  have hτn : τ n = t' := by
    rw [hτ]
    linarith
  have hτlo : ∀ k, t ≤ τ k := by
    intro k
    rw [hτ]
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ0
    linarith
  have hτhi : ∀ k ≤ n, τ k ≤ t' := by
    intro k hk
    rw [hτ]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h1 := mul_le_mul_of_nonneg_right hkn hδ0
    linarith
  have hτd : ∀ k, τ (k + 1) - τ k = δ := by
    intro k
    rw [hτ, hτ]
    push_cast
    ring
  have hsteps : ∀ k < n, Φ (τ (k + 1)) - Φ (τ k) ≤
      δ * c + δ * (G (τ k) - G (τ (k + 1))) := by
    intro k hk
    have hmono : τ k ≤ τ (k + 1) := by linarith [hτd k]
    have h1 := hstep (τ k) (τ (k + 1)) (hτlo k) hmono (hτhi (k + 1) hk)
    rw [hτd k] at h1
    linarith
  have htel : Φ (τ n) - Φ (τ 0) = ∑ k ∈ Finset.range n, (Φ (τ (k + 1)) - Φ (τ k)) :=
    (Finset.sum_range_sub (fun k ↦ Φ (τ k)) n).symm
  have hsum : Φ (τ n) - Φ (τ 0) ≤
      ∑ k ∈ Finset.range n, (δ * c + δ * (G (τ k) - G (τ (k + 1)))) := by
    rw [htel]
    exact Finset.sum_le_sum fun k hk ↦ hsteps k (Finset.mem_range.mp hk)
  have hsumeq : ∑ k ∈ Finset.range n, (δ * c + δ * (G (τ k) - G (τ (k + 1)))) =
      (n : ℝ) * (δ * c) + δ * (G (τ 0) - G (τ n)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ G (τ k)) n]
  rw [hsumeq, hτ0, hτn] at hsum
  have e1 : (n : ℝ) * (δ * c) = (t' - t) * c := by
    linear_combination c * hδn
  rw [e1] at hsum
  have hG1 := abs_le.mp (hG t le_rfl htt)
  have hG2 := abs_le.mp (hG t' htt le_rfl)
  have h3 : δ * (G t - G t') ≤ δ * (2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith [hG1.2, hG2.1]) hδ0
  have e2 : δ * (2 * M) = (t' - t) * (2 * M) / n := by
    rw [hδdef]
    ring
  linarith

/-! ## Section 1 (`LPC1`). The straight path and the sandwich along it -/

/-- The straight path of exterior potentials from `B₀` in the direction `h`. -/
def linPath {D₀ : ℕ} (B₀ h : (Fin D₀ → ℝ) → ℝ) : ℝ → (Fin D₀ → ℝ) → ℝ :=
  fun t x ↦ B₀ x + t * h x

/-- The potentials of the straight path are continuous. -/
theorem continuous_linPath {D₀ : ℕ} {B₀ h : (Fin D₀ → ℝ) → ℝ} (hB₀ : Continuous B₀)
    (hh : Continuous h) (t : ℝ) : Continuous (linPath B₀ h t) :=
  hB₀.add (continuous_const.mul hh)

/-- **`LPC1` (`layeredExteriorV_linPath_sandwich`).** THE SANDWICH ALONG THE STRAIGHT PATH. -/
theorem layeredExteriorV_linPath_sandwich {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    {t t' : ℝ} (htt : t ≤ t') :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      ∀ y : Fin (D n) → ℝ,
        (t' - t) * condMeanV D a b A (linPath B₀ h) t' h n y ≤
            layeredExteriorV D a b A (linPath B₀ h) n t' y -
              layeredExteriorV D a b A (linPath B₀ h) n t y ∧
          layeredExteriorV D a b A (linPath B₀ h) n t' y -
              layeredExteriorV D a b A (linPath B₀ h) n t y ≤
            (t' - t) * condMeanV D a b A (linPath B₀ h) t h n y
  | 0, _, y => by
      constructor
      · change (t' - t) * h y ≤ (B₀ y + t' * h y) - (B₀ y + t * h y)
        exact le_of_eq (by ring)
      · change (B₀ y + t' * h y) - (B₀ y + t * h y) ≤ (t' - t) * h y
        exact le_of_eq (by ring)
  | n + 1, hAc, y => by
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have ih := layeredExteriorV_linPath_sandwich hlt hB₀ hh htt n hAc'
      have hAy : Continuous fun x : Fin (D n) → ℝ ↦ A n y x :=
        (hAc n (Nat.lt_succ_self n)).comp ((continuous_const (y := y)).prodMk continuous_id)
      have hLE : ∀ s : ℝ, Continuous (layeredExteriorV D a b A (linPath B₀ h) n s) :=
        fun s ↦ continuous_layeredExteriorV (B := linPath B₀ h) (t := s) hlt
          (continuous_linPath hB₀ hh s) n hAc'
      have hW : ∀ s : ℝ, Continuous fun x : Fin (D n) → ℝ ↦
          A n y x + layeredExteriorV D a b A (linPath B₀ h) n s x :=
        fun s ↦ hAy.add (hLE s)
      have hH : ∀ s : ℝ, Continuous (condMeanV D a b A (linPath B₀ h) s h n) :=
        fun s ↦ continuous_condMeanV (B := linPath B₀ h) (t := s) hlt
          (continuous_linPath hB₀ hh s) hh n hAc'
      have hdc : Continuous fun x : Fin (D n) → ℝ ↦
          (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
            (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x) := (hW t').sub (hW t)
      constructor
      · have h1 : boxProbExpect (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x)
              (fun x ↦ (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
                (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)) ≤
            boxFreeEnergy (D n) a b
                (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
              boxFreeEnergy (D n) a b
                (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x) :=
          le_boxFreeEnergy_sub hlt (hW t) (hW t')
        have h2 : boxProbExpect (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x)
              (fun x ↦ (t' - t) * condMeanV D a b A (linPath B₀ h) t' h n x) ≤
            boxProbExpect (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x)
              (fun x ↦ (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
                (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)) :=
          boxProbExpect_mono hlt (hW t') (continuous_const.mul (hH t')) hdc
            (fun x _ ↦ by linarith [(ih x).1])
        rw [boxProbExpect_const_mul (hW t') (hH t') (t' - t)] at h2
        change (t' - t) * boxProbExpect (D n) a b
            (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x)
            (condMeanV D a b A (linPath B₀ h) t' h n) ≤
          boxFreeEnergy (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
            boxFreeEnergy (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)
        exact h2.trans h1
      · have h1 : boxFreeEnergy (D n) a b
                (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
              boxFreeEnergy (D n) a b
                (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x) ≤
            boxProbExpect (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)
              (fun x ↦ (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
                (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)) :=
          boxFreeEnergy_sub_le hlt (hW t) (hW t')
        have h2 : boxProbExpect (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)
              (fun x ↦ (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
                (A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)) ≤
            boxProbExpect (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)
              (fun x ↦ (t' - t) * condMeanV D a b A (linPath B₀ h) t h n x) :=
          boxProbExpect_mono hlt (hW t) hdc (continuous_const.mul (hH t))
            (fun x _ ↦ by linarith [(ih x).2])
        rw [boxProbExpect_const_mul (hW t) (hH t) (t' - t)] at h2
        change boxFreeEnergy (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t' x) -
            boxFreeEnergy (D n) a b
              (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x) ≤
          (t' - t) * boxProbExpect (D n) a b
            (fun x ↦ A n y x + layeredExteriorV D a b A (linPath B₀ h) n t x)
            (condMeanV D a b A (linPath B₀ h) t h n)
        exact h1.trans h2

/-! ## Section 2 (`LPC2`). The coupling of the path through the chain -/

/-- The one-sided mixed difference of the exterior potential along the path. -/
theorem layeredExteriorV_linPath_mixed_le {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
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
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (ht' : t' ≤ 1)
    (x y : Fin (D (N + 1)) → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b)
    (hy : ∀ i, y i ∈ Set.Icc a b) :
    (layeredExteriorV D a b A (linPath B₀ h) (N + 1) t' x -
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) t x) -
        (layeredExteriorV D a b A (linPath B₀ h) (N + 1) t' y -
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) t y) ≤
      chainSlopeConst κ ℓ lam N * (t' - t) *
        Real.sqrt (∑ i : Fin (D (N + 1)), (x i - y i) ^ 2) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (∑ i : Fin (D (N + 1)), (x i - y i) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hr]
  have hGb : ∀ s, t ≤ s → s ≤ t' →
      |condMeanV D a b A (linPath B₀ h) s h (N + 1) y| ≤ Bh :=
    fun s _ _ ↦ abs_condMeanV_le (B := linPath B₀ h) (t := s) hlt
      (continuous_linPath hB₀ hh s) hh hhb (N + 1) hAc y hy
  have hst : ∀ s s', t ≤ s → s ≤ s' → s' ≤ t' →
      (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' x -
            layeredExteriorV D a b A (linPath B₀ h) (N + 1) s' y) -
          (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s x -
            layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y) ≤
        (s' - s) * (chainSlopeConst κ ℓ lam N * r +
          (condMeanV D a b A (linPath B₀ h) s h (N + 1) y -
            condMeanV D a b A (linPath B₀ h) s' h (N + 1) y)) := by
    intro s s' hs hss hs'
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.trans hs, (hss.trans hs').trans ht'⟩
    have sx := layeredExteriorV_linPath_sandwich hlt hB₀ hh hss (N + 1) hAc x
    have sy := layeredExteriorV_linPath_sandwich hlt hB₀ hh hss (N + 1) hAc y
    have hl := condMeanV_succ_lipschitz (B := linPath B₀ h) (t := s) hlt hκ hℓ hlam
      (continuous_linPath hB₀ hh s) hh hhb hh_lip N hAc hX (hCC s hs01) x y hx hy
    rw [← hr] at hl
    have hl' := (abs_le.mp hl).2
    have h3 := mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hss)
    linarith [sx.2, sy.1, h3]
  have key : (layeredExteriorV D a b A (linPath B₀ h) (N + 1) t' x -
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) t' y) -
        (layeredExteriorV D a b A (linPath B₀ h) (N + 1) t x -
          layeredExteriorV D a b A (linPath B₀ h) (N + 1) t y) ≤
      (t' - t) * (chainSlopeConst κ ℓ lam N * r) :=
    sub_le_of_uniform_subdivision
      (Φ := fun s ↦ layeredExteriorV D a b A (linPath B₀ h) (N + 1) s x -
        layeredExteriorV D a b A (linPath B₀ h) (N + 1) s y)
      (G := fun s ↦ condMeanV D a b A (linPath B₀ h) s h (N + 1) y)
      (M := Bh) htt hGb hst
  linarith

/-- **`LPC2` (`pathCrossLipOn_layeredExteriorV_linPath`).** THE COUPLING OF THE STRAIGHT PATH
    THROUGH A CHAIN OF LAYERS THAT ARE CONVEX JOINTLY. -/
theorem pathCrossLipOn_layeredExteriorV_linPath {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ}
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
    PathCrossLipOn (D (N + 1)) a b (layeredExteriorV D a b A (linPath B₀ h) (N + 1))
      (chainSlopeConst κ ℓ lam N) := by
  intro t ht t' ht' x y hx hy
  have hsymm : Real.sqrt (∑ i : Fin (D (N + 1)), (y i - x i) ^ 2) =
      Real.sqrt (∑ i : Fin (D (N + 1)), (x i - y i) ^ 2) := by
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rcases le_total t t' with htt | htt
  · have h1 := layeredExteriorV_linPath_mixed_le hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX
      hCC ht.1 htt ht'.2 x y hx hy
    have h2 := layeredExteriorV_linPath_mixed_le hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX
      hCC ht.1 htt ht'.2 y x hy hx
    rw [hsymm] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr htt), abs_le]
    constructor <;> linarith
  · have h1 := layeredExteriorV_linPath_mixed_le hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX
      hCC ht'.1 htt ht.2 x y hx hy
    have h2 := layeredExteriorV_linPath_mixed_le hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX
      hCC ht'.1 htt ht.2 y x hy hx
    rw [hsymm] at h2
    rw [abs_of_nonpos (sub_nonpos.mpr htt), abs_le]
    constructor <;> linarith

/-! ## Section 3 (`LPC3`). Two densities whose difference stays between two constants -/

/-- **`LPC3` (`boxProbExpect_le_exp_mul_of_diff_bounds`).** The mean of a nonnegative function
    under two densities whose difference stays between `c₁` and `c₂`. -/
theorem boxProbExpect_le_exp_mul_of_diff_bounds {D : ℕ} {a b c₁ c₂ : ℝ} (hlt : a < b)
    {W W' g : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hW' : Continuous W')
    (hg : Continuous g)
    (hg0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ g x)
    (hd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      c₁ ≤ W' x - W x ∧ W' x - W x ≤ c₂) :
    boxProbExpect D a b W' g ≤ Real.exp (c₂ - c₁) * boxProbExpect D a b W g := by
  have hE0 : 0 ≤ boxProbExpect D a b W g := boxProbExpect_nonneg hlt hW hg hg0
  have hdc : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) :=
    Real.continuous_exp.comp (hW'.sub hW).neg
  have hN : boxProbExpect D a b W (fun x ↦ g x * Real.exp (-(W' x - W x))) ≤
      Real.exp (-c₁) * boxProbExpect D a b W g := by
    rw [← boxProbExpect_const_mul hW hg (Real.exp (-c₁))]
    refine boxProbExpect_mono hlt hW (hg.mul hdc) (continuous_const.mul hg) fun x hx ↦ ?_
    have h1 : Real.exp (-(W' x - W x)) ≤ Real.exp (-c₁) :=
      Real.exp_le_exp.mpr (by linarith [(hd x hx).1])
    have h2 := mul_le_mul_of_nonneg_left h1 (hg0 x hx)
    linarith
  have hDn : Real.exp (-c₂) ≤
      boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) := by
    have h1 := boxProbExpect_mono hlt hW (φ := fun _ ↦ Real.exp (-c₂))
      (ψ := fun x ↦ Real.exp (-(W' x - W x))) continuous_const hdc
      (fun x hx ↦ Real.exp_le_exp.mpr (by linarith [(hd x hx).2]))
    rwa [boxProbExpect_const hlt hW] at h1
  have hDpos : 0 < boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) :=
    lt_of_lt_of_le (Real.exp_pos _) hDn
  rw [boxProbExpect_tilt hlt (W' := W') (φ := g) hW, div_le_iff₀ hDpos]
  have e : Real.exp (c₂ - c₁) * Real.exp (-c₂) = Real.exp (-c₁) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (c₂ - c₁) * boxProbExpect D a b W g * Real.exp (-c₂) ≤
      Real.exp (c₂ - c₁) * boxProbExpect D a b W g *
        boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) :=
    mul_le_mul_of_nonneg_left hDn (mul_nonneg (Real.exp_pos _).le hE0)
  have e2 : Real.exp (c₂ - c₁) * boxProbExpect D a b W g * Real.exp (-c₂) =
      Real.exp (-c₁) * boxProbExpect D a b W g := by
    rw [← e]
    ring
  linarith

/-- **`LPC3` (`boxProbExpect_abs_sub_le_of_diff_bounds`).** The mean of a bounded function
    under two densities whose difference stays between `c₁` and `c₂`. -/
theorem boxProbExpect_abs_sub_le_of_diff_bounds {D : ℕ} {a b c₁ c₂ BG : ℝ} (hlt : a < b)
    {W W' G : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hW' : Continuous W')
    (hG : Continuous G)
    (hGb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |G x| ≤ BG)
    (hd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      c₁ ≤ W' x - W x ∧ W' x - W x ≤ c₂) :
    |boxProbExpect D a b W' G - boxProbExpect D a b W G| ≤
      2 * BG * (Real.exp (c₂ - c₁) - 1) := by
  have hbox : ∀ i : Fin D, (fun _ : Fin D ↦ a) i ∈ Set.Icc a b :=
    fun _ ↦ ⟨le_rfl, hlt.le⟩
  have hω : 0 ≤ c₂ - c₁ := by
    have h1 := hd (fun _ ↦ a) hbox
    linarith [h1.1, h1.2]
  have he : 0 ≤ Real.exp (c₂ - c₁) - 1 := by
    have h1 := Real.add_one_le_exp (c₂ - c₁)
    linarith
  have hgc : Continuous fun x : Fin D → ℝ ↦ G x + BG := hG.add continuous_const
  have hg0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ G x + BG := fun x hx ↦ by
    have h1 := (abs_le.mp (hGb x hx)).1
    linarith
  have hg2 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → G x + BG ≤ 2 * BG :=
    fun x hx ↦ by
      have h1 := (abs_le.mp (hGb x hx)).2
      linarith
  have hEW : boxProbExpect D a b W (fun x ↦ G x + BG) = boxProbExpect D a b W G + BG := by
    rw [boxProbExpect_add hW hG continuous_const, boxProbExpect_const hlt hW]
  have hEW' : boxProbExpect D a b W' (fun x ↦ G x + BG) =
      boxProbExpect D a b W' G + BG := by
    rw [boxProbExpect_add hW' hG continuous_const, boxProbExpect_const hlt hW']
  have hup := boxProbExpect_le_exp_mul_of_diff_bounds hlt hW hW' hgc hg0 hd
  have hd' : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      -c₂ ≤ W x - W' x ∧ W x - W' x ≤ -c₁ :=
    fun x hx ↦ ⟨by linarith [(hd x hx).2], by linarith [(hd x hx).1]⟩
  have hdn := boxProbExpect_le_exp_mul_of_diff_bounds hlt hW' hW hgc hg0 hd'
  have e : -c₁ - -c₂ = c₂ - c₁ := by ring
  rw [e] at hdn
  have hW2 : boxProbExpect D a b W (fun x ↦ G x + BG) ≤ 2 * BG := by
    have h1 := boxProbExpect_mono hlt hW (φ := fun x ↦ G x + BG) (ψ := fun _ ↦ 2 * BG)
      hgc continuous_const hg2
    rwa [boxProbExpect_const hlt hW] at h1
  have hW'2 : boxProbExpect D a b W' (fun x ↦ G x + BG) ≤ 2 * BG := by
    have h1 := boxProbExpect_mono hlt hW' (φ := fun x ↦ G x + BG) (ψ := fun _ ↦ 2 * BG)
      hgc continuous_const hg2
    rwa [boxProbExpect_const hlt hW'] at h1
  have h5 := mul_le_mul_of_nonneg_left hW2 he
  have h6 := mul_le_mul_of_nonneg_left hW'2 he
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-! ## Section 4 (`LPC4`). The bounded pickup behind the chain -/

/-- **`LPC4` (`boxProbExpect_bounded_pickup_behind_chain`).** THE MEAN OF A BOUNDED FUNCTION OF
    THE INNERMOST LAYER, UNDER ANY INNER POTENTIAL, BETWEEN THE TWO ENDS OF THE PATH. -/
theorem boxProbExpect_bounded_pickup_behind_chain {D : ℕ → ℕ} {a b κ ℓ lam Bh BG : ℝ}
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
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) G -
        boxProbExpect (D (N + 1)) a b
          (fun y ↦ J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) G| ≤
      2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ lam N *
        (Real.sqrt (D (N + 1)) * (b - a)))) - 1) := by
  have hP := pathCrossLipOn_layeredExteriorV_linPath hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc
    hX hCC
  have hL0 := chainSlopeConst_nonneg (lam := lam) hκ hℓ hlam N
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy₀ : ∀ j : Fin (D (N + 1)), (fun _ : Fin (D (N + 1)) ↦ a) j ∈ Set.Icc a b :=
    fun _ ↦ ⟨le_rfl, hlt.le⟩
  have hLE : ∀ s : ℝ, Continuous (layeredExteriorV D a b A (linPath B₀ h) (N + 1) s) :=
    fun s ↦ continuous_layeredExteriorV (B := linPath B₀ h) (t := s) hlt
      (continuous_linPath hB₀ hh s) (N + 1) hAc
  obtain ⟨Δ₀, hΔ₀⟩ : ∃ Δ₀ : ℝ, Δ₀ =
      layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 (fun _ ↦ a) -
        layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 (fun _ ↦ a) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = chainSlopeConst κ ℓ lam N *
      (Real.sqrt (D (N + 1)) * (b - a)) := ⟨_, rfl⟩
  have hd : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      Δ₀ - ω ≤ (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) -
          (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) ∧
        (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 1 y) -
          (J y + layeredExteriorV D a b A (linPath B₀ h) (N + 1) 0 y) ≤ Δ₀ + ω := by
    intro y hy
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
        Real.sqrt (∑ i : Fin (D (N + 1)), (y i - a) ^ 2) ≤ ω := by
      rw [hω, sub_zero, abs_one, mul_one]
      exact mul_le_mul_of_nonneg_left h3 hL0
    have h5 := abs_le.mp (h2.trans h4)
    rw [hΔ₀]
    constructor <;> linarith [h5.1, h5.2]
  have key := boxProbExpect_abs_sub_le_of_diff_bounds hlt (hJ.add (hLE 0)) (hJ.add (hLE 1))
    hG hGb hd
  have e : Δ₀ + ω - (Δ₀ - ω) = 2 * ω := by ring
  rw [e, hω] at key
  exact key

/-- **`LPC4` (`boxProbExpect_flatLayered_bounded_pickup`).** THE SAME ON THE FLAT BOX OF ALL
    THE LAYERS. -/
theorem boxProbExpect_flatLayered_bounded_pickup {D : ℕ → ℕ} {a b κ ℓ lam Bh BG : ℝ}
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
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 1 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ lam N *
        (Real.sqrt (D (N + 1)) * (b - a)))) - 1) := by
  rw [boxProbExpect_flatLayered_head_eq (B := linPath B₀ h) (t := 1) hlt
      (continuous_linPath hB₀ hh 1) (N + 1) hAc hJ hG,
    boxProbExpect_flatLayered_head_eq (B := linPath B₀ h) (t := 0) hlt
      (continuous_linPath hB₀ hh 0) (N + 1) hAc hJ hG]
  exact boxProbExpect_bounded_pickup_behind_chain hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX
    hCC hJ hG hGb

end

end Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
