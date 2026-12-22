/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
/-!
# The displacement of a minimiser decays, from the joint modulus, by weighted tail sums

Namespace
`Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D`.

## What it binds

The layers of a vector, `setLayer`, `hybrid`, `layerDist`, `LayerCrossOn`, `LayerForceOn` and
`abs_layerIncrement_sub_le` of root 2085
(`DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D`).

## What it proves

For layers numbered below `n`, an energy `F₀` whose mixed second difference in two layers of
a box is at most `ℓ k j` times the two layer distances, a change `g` with the layer forces
`Λ k`, a point `x` of the box from which `F₀ + g` grows at least like `κ / 4` times the square
of the distance and a point `y` from which `F₀` does, and `a k = layerDist k x y`:

1. `tail_displacement_inequality`: for every `m ≤ n`,
   `κ / 2 ∑_{k ≥ m} a k ^ 2 ≤ ∑_{k ≥ m} ∑_{j < m} a k (ℓ k j a j) + ∑_{k ≥ m} Λ k a k`.
   The layers from `m` on are exchanged between `x` and `y` at once: the two growths give
   the left side with the modulus of the whole energy, and the couplings that enter are
   those ACROSS the cut at `m` alone.
2. `weighted_sum_of_tail_system`, `weighted_sq_le_of_tail_system`,
   `le_of_weighted_tail_system`: a system of such tail inequalities, summed with the steps of
   weights `w k ^ 2` that do not fall, gives
   `(κ - δ) ^ 2 ∑ (w k a k) ^ 2 ≤ ∑ (w k Λ k) ^ 2` and
   `a k ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ - δ) w k)`, when on every row
   `∑_{j < k} ℓ k j s k j + ∑_{j > k} ℓ j k s j k ≤ 2 δ` with `δ < κ` and
   `w k ^ 2 - w j ^ 2 ≤ s k j (w k w j)` for `j < k`.
3. `layer_displacement_weighted`: THE DISPLACEMENT OF A MINIMISER DECAYS, FROM THE JOINT
   MODULUS: 1 in 2, with `κ / 2` in the place of `κ`.
4. `geom_weight_sq_sub`, `geom_weight_gap_nonneg`: for the weights `r ^ k`, `r ≥ 1`, the
   numbers `s k j = r ^ (k - j) - r⁻¹ ^ (k - j)` serve, and they tend to zero with `r → 1`.

## The field it works towards

The bounds of the first differences of the backgrounds: the fields `h1` of
`frobNorm_mixed22_stapledPath_le` (root 2046) and of the plaquette statements of roots 2028
and 2042, and through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). Root 2085 gives the decay of the
displacement when the rows of the couplings are below half of the modulus. Here the rows are
of any size: the condition is `δ < κ / 2` for the rows weighted with `s k j`, and for the
weights `r ^ k` these numbers are as small as wanted. An energy of a lattice has couplings of
the size of its modulus, and its points of minimum at three coarse fields are compared by 3.

## Domain of the theorems

Every finite index type with a map to the numbers of its layers below `n`, every box, all
functions `F₀`, `g` on it with the two properties, all couplings `ℓ k j ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D

noncomputable section

/-! ## Section 1. Sums over the numbers below a bound, with thresholds -/

/-- A sum over the numbers from `m` below `n`, as a sum over all the numbers below `n`. -/
theorem sum_Ico_eq_sum_range_ite (m n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico m n, f k = ∑ k ∈ Finset.range n, if m ≤ k then f k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  constructor <;> intro h <;> omega

/-- A sum over the numbers below `m`, as a sum over the numbers below `n`, for `m ≤ n`. -/
theorem sum_range_eq_sum_range_ite {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, f j = ∑ j ∈ Finset.range n, if j < m then f j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> intro h <;> omega

/-- The sum over `m` of `c m` times the tail sum of `q` from `m`: each `q k` is taken with the
    sum of the `c m` for `m ≤ k`. -/
theorem sum_mul_sum_ite_le (n : ℕ) (c q : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n, (if m ≤ k then q k else 0) =
      ∑ k ∈ Finset.range n, (∑ m ∈ Finset.range n, if m ≤ k then c m else 0) * q k := by
  calc ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n, (if m ≤ k then q k else 0)
      = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n, (if m ≤ k then c m else 0) * q k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : m ≤ k
        · rw [ite_eq_left hk, ite_eq_left hk]
        · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, zero_mul]
    _ = ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n, (if m ≤ k then c m else 0) * q k :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range n, (∑ m ∈ Finset.range n, if m ≤ k then c m else 0) * q k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]

/-- The same for the terms of a tail `k ≥ m` against a head `j < m`: each `t k j` is taken
    with the sum of the `c m` for `j < m ≤ k`. -/
theorem sum_mul_sum_ite_cross (n : ℕ) (c : ℕ → ℝ) (t : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then ∑ j ∈ Finset.range n, (if j < m then t k j else 0) else 0) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (∑ m ∈ Finset.range n, if m ≤ k ∧ j < m then c m else 0) * t k j := by
  calc ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then ∑ j ∈ Finset.range n, (if j < m then t k j else 0) else 0)
      = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (if m ≤ k ∧ j < m then c m else 0) * t k j := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : m ≤ k
        · rw [ite_eq_left hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j < m
          · rw [ite_eq_left hj, ite_eq_left (And.intro hk hj)]
          · rw [ite_eq_right hj, ite_eq_right (fun h : m ≤ k ∧ j < m ↦ hj h.2), mul_zero,
              zero_mul]
        · rw [ite_eq_right hk, mul_zero]
          refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
          rw [ite_eq_right (fun h : m ≤ k ∧ j < m ↦ hk h.1), zero_mul]
    _ = ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (if m ≤ k ∧ j < m then c m else 0) * t k j := Finset.sum_comm
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range n,
          (if m ≤ k ∧ j < m then c m else 0) * t k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (∑ m ∈ Finset.range n, if m ≤ k ∧ j < m then c m else 0) * t k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]

/-- No number `m` has `m ≤ k` and `j < m` when `k ≤ j`. -/
theorem sum_ite_between_eq_zero (n : ℕ) (c : ℕ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    ∑ m ∈ Finset.range n, (if m ≤ k ∧ j < m then c m else 0) = 0 :=
  Finset.sum_eq_zero fun m _ ↦
    ite_eq_right (fun h : m ≤ k ∧ j < m ↦ absurd (le_trans h.1 hkj) (not_le.mpr h.2))

/-! ## Section 2. The tail inequalities summed with weights -/

/-- **THE TAIL INEQUALITIES SUMMED WITH THE STEPS OF A WEIGHT.** For numbers `a k`, `Λ k`,
    `ℓ k j` and `c m ≥ 0` (`k, j, m < n`): if for every `m < n`
    `κ ∑_{k ≥ m} a k ^ 2 ≤ ∑_{k ≥ m} ∑_{j < m} a k (ℓ k j a j) + ∑_{k ≥ m} Λ k a k`, then with
    `W k` the sum of the `c m` for `m ≤ k`:
    `κ ∑ W k a k ^ 2 ≤ ∑_k ∑_j (the sum of the c m for j < m ≤ k) a k (ℓ k j a j) +
    ∑ W k (Λ k a k)`. -/
theorem weighted_sum_of_tail_system {n : ℕ} {a Λ c : ℕ → ℝ} {ℓ : ℕ → ℕ → ℝ} {κ : ℝ}
    (hc : ∀ m, 0 ≤ c m)
    (htail : ∀ m ∈ Finset.range n,
      κ * ∑ k ∈ Finset.range n, (if m ≤ k then a k ^ 2 else 0) ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0) else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * a k else 0)) :
    κ * ∑ k ∈ Finset.range n, (∑ m ∈ Finset.range n, if m ≤ k then c m else 0) * a k ^ 2 ≤
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (∑ m ∈ Finset.range n, if m ≤ k ∧ j < m then c m else 0) * (a k * (ℓ k j * a j)) +
        ∑ k ∈ Finset.range n,
          (∑ m ∈ Finset.range n, if m ≤ k then c m else 0) * (Λ k * a k) := by
  have k1 : ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n, (if m ≤ k then a k ^ 2 else 0) =
      ∑ k ∈ Finset.range n, (∑ m ∈ Finset.range n, if m ≤ k then c m else 0) * a k ^ 2 :=
    sum_mul_sum_ite_le n c fun k ↦ a k ^ 2
  have k2 : ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0)
          else 0) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (∑ m ∈ Finset.range n, if m ≤ k ∧ j < m then c m else 0) * (a k * (ℓ k j * a j)) :=
    sum_mul_sum_ite_cross n c fun k j ↦ a k * (ℓ k j * a j)
  have k3 : ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then Λ k * a k else 0) =
      ∑ k ∈ Finset.range n, (∑ m ∈ Finset.range n, if m ≤ k then c m else 0) * (Λ k * a k) :=
    sum_mul_sum_ite_le n c fun k ↦ Λ k * a k
  have h : ∑ m ∈ Finset.range n,
      c m * (κ * ∑ k ∈ Finset.range n, (if m ≤ k then a k ^ 2 else 0)) ≤
      ∑ m ∈ Finset.range n, c m *
        (∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0) else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * a k else 0)) :=
    Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (htail m hm) (hc m)
  have eL : ∑ m ∈ Finset.range n,
      c m * (κ * ∑ k ∈ Finset.range n, (if m ≤ k then a k ^ 2 else 0)) =
      κ * ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then a k ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have eR : ∑ m ∈ Finset.range n, c m *
        (∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0) else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * a k else 0)) =
      ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0)
          else 0) +
      ∑ m ∈ Finset.range n, c m * ∑ k ∈ Finset.range n,
        (if m ≤ k then Λ k * a k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_add]
  rw [eL, eR, k1, k2, k3] at h
  exact h

/-- The step of a sequence of weights at `m`: `W m` less the weight before it (`W 0` at
    `m = 0`). -/
def weightStep (W : ℕ → ℝ) (m : ℕ) : ℝ := W m - if m = 0 then 0 else W (m - 1)

theorem weightStep_nonneg {W : ℕ → ℝ} (h0 : 0 ≤ W 0) (hmono : ∀ k, W k ≤ W (k + 1)) (m : ℕ) :
    0 ≤ weightStep W m := by
  unfold weightStep
  rcases Nat.eq_zero_or_pos m with rfl | h
  · rw [ite_eq_left rfl, sub_zero]
    exact h0
  · rw [ite_eq_right (Nat.pos_iff_ne_zero.mp h)]
    have hm := hmono (m - 1)
    rw [Nat.sub_add_cancel h] at hm
    linarith

/-- The steps of a sequence of weights up to `k` sum to `W k`. -/
theorem sum_range_succ_weightStep (W : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), weightStep W m = W k := by
  induction k with
  | zero => simp [weightStep]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold weightStep
    rw [ite_eq_right (by omega : ¬ k + 1 = 0), Nat.add_sub_cancel]
    ring

theorem sum_ite_le_weightStep {n k : ℕ} (hk : k < n) (W : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, (if m ≤ k then weightStep W m else 0) = W k := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans (sum_range_succ_weightStep W k)
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> intro h <;> omega

theorem sum_ite_between_weightStep {n k j : ℕ} (hk : k < n) (hjk : j ≤ k) (W : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, (if m ≤ k ∧ j < m then weightStep W m else 0) = W k - W j := by
  have hj : j < n := lt_of_le_of_lt hjk hk
  have e : ∀ m ∈ Finset.range n, (if m ≤ k ∧ j < m then weightStep W m else 0) =
      (if m ≤ k then weightStep W m else 0) - (if m ≤ j then weightStep W m else 0) := by
    intro m _
    by_cases h1 : m ≤ j
    · have h2 : m ≤ k := le_trans h1 hjk
      rw [ite_eq_right (fun h : m ≤ k ∧ j < m ↦ absurd h1 (not_le.mpr h.2)), ite_eq_left h2,
        ite_eq_left h1, sub_self]
    · by_cases h2 : m ≤ k
      · rw [ite_eq_left (And.intro h2 (not_le.mp h1)), ite_eq_left h2, ite_eq_right h1,
          sub_zero]
      · rw [ite_eq_right (fun h : m ≤ k ∧ j < m ↦ h2 h.1), ite_eq_right h2, ite_eq_right h1,
          sub_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, sum_ite_le_weightStep hk W,
    sum_ite_le_weightStep hj W]

/-- **THE WEIGHTED SUM OF SQUARES FROM THE TAIL INEQUALITIES.** For numbers `a k ≥ 0`,
    couplings `ℓ k j ≥ 0`, positive weights `w` that do not fall, numbers `s k j ≥ 0` with
    `w k ^ 2 - w j ^ 2 ≤ s k j (w k w j)` for `j < k`, and `δ < κ` with
    `∑_{j < k} ℓ k j s k j + ∑_{j > k} ℓ j k s j k ≤ 2 δ` on every row: if for every `m < n`
    `κ ∑_{k ≥ m} a k ^ 2 ≤ ∑_{k ≥ m} ∑_{j < m} a k (ℓ k j a j) + ∑_{k ≥ m} Λ k a k`, then
    `(κ - δ) ^ 2 ∑ (w k a k) ^ 2 ≤ ∑ (w k Λ k) ^ 2`. -/
theorem weighted_sq_le_of_tail_system {n : ℕ} {a Λ w : ℕ → ℝ} {ℓ s : ℕ → ℕ → ℝ} {κ δ : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hw : ∀ k, 0 < w k) (hwmono : ∀ k, w k ≤ w (k + 1))
    (hs0 : ∀ k j, 0 ≤ s k j)
    (hs : ∀ k j, j < k → w k ^ 2 - w j ^ 2 ≤ s k j * (w k * w j))
    (hrow : ∀ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
        (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0) ≤ 2 * δ)
    (hδ : δ < κ)
    (htail : ∀ m ∈ Finset.range n,
      κ * ∑ k ∈ Finset.range n, (if m ≤ k then a k ^ 2 else 0) ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0) else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * a k else 0)) :
    (κ - δ) ^ 2 * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 ≤
      ∑ k ∈ Finset.range n, (w k * Λ k) ^ 2 := by
  have hW0 : (0 : ℝ) ≤ (fun k ↦ w k ^ 2) 0 := sq_nonneg _
  have hWmono : ∀ k, (fun k ↦ w k ^ 2) k ≤ (fun k ↦ w k ^ 2) (k + 1) := fun k ↦
    pow_le_pow_left₀ (hw k).le (hwmono k) 2
  have hA := weighted_sum_of_tail_system (c := weightStep fun k ↦ w k ^ 2)
    (weightStep_nonneg (W := fun k ↦ w k ^ 2) hW0 hWmono) htail
  -- the three sums of the weighted inequality in the weights
  have e1 : ∑ k ∈ Finset.range n,
      (∑ m ∈ Finset.range n, if m ≤ k then weightStep (fun k ↦ w k ^ 2) m else 0) * a k ^ 2 =
      ∑ k ∈ Finset.range n, (w k * a k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hWk : ∑ m ∈ Finset.range n,
        (if m ≤ k then weightStep (fun k ↦ w k ^ 2) m else 0) = w k ^ 2 :=
      sum_ite_le_weightStep (Finset.mem_range.mp hk) fun k ↦ w k ^ 2
    rw [hWk]
    ring
  have e3 : ∑ k ∈ Finset.range n,
      (∑ m ∈ Finset.range n, if m ≤ k then weightStep (fun k ↦ w k ^ 2) m else 0) *
        (Λ k * a k) =
      ∑ k ∈ Finset.range n, (w k * Λ k) * (w k * a k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hWk : ∑ m ∈ Finset.range n,
        (if m ≤ k then weightStep (fun k ↦ w k ^ 2) m else 0) = w k ^ 2 :=
      sum_ite_le_weightStep (Finset.mem_range.mp hk) fun k ↦ w k ^ 2
    rw [hWk]
    ring
  -- the cross terms, pair by pair
  have hpair : ∀ k ∈ Finset.range n, ∀ j ∈ Finset.range n,
      (∑ m ∈ Finset.range n, if m ≤ k ∧ j < m then weightStep (fun k ↦ w k ^ 2) m else 0) *
          (a k * (ℓ k j * a j)) ≤
        (if j < k then ℓ k j * s k j else 0) * ((w k * a k) ^ 2 / 2) +
          (if j < k then ℓ k j * s k j else 0) * ((w j * a j) ^ 2 / 2) := by
    intro k hk j _
    by_cases hjk : j < k
    · have hD : ∑ m ∈ Finset.range n,
          (if m ≤ k ∧ j < m then weightStep (fun k ↦ w k ^ 2) m else 0) =
          w k ^ 2 - w j ^ 2 :=
        sum_ite_between_weightStep (Finset.mem_range.mp hk) hjk.le fun k ↦ w k ^ 2
      rw [hD, ite_eq_left hjk]
      have h1 := hs k j hjk
      have hp : 0 ≤ a k * (ℓ k j * a j) := mul_nonneg (ha k) (mul_nonneg (hℓ k j) (ha j))
      have h2 : (w k ^ 2 - w j ^ 2) * (a k * (ℓ k j * a j)) ≤
          s k j * (w k * w j) * (a k * (ℓ k j * a j)) := mul_le_mul_of_nonneg_right h1 hp
      have h4 : (w k * a k) * (w j * a j) ≤ ((w k * a k) ^ 2 + (w j * a j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (w k * a k - w j * a j)]
      have h5 : 0 ≤ ℓ k j * s k j := mul_nonneg (hℓ k j) (hs0 k j)
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      have e : s k j * (w k * w j) * (a k * (ℓ k j * a j)) =
          ℓ k j * s k j * ((w k * a k) * (w j * a j)) := by ring
      have e' : ℓ k j * s k j * (((w k * a k) ^ 2 + (w j * a j) ^ 2) / 2) =
          ℓ k j * s k j * ((w k * a k) ^ 2 / 2) + ℓ k j * s k j * ((w j * a j) ^ 2 / 2) := by
        ring
      calc (w k ^ 2 - w j ^ 2) * (a k * (ℓ k j * a j))
          ≤ s k j * (w k * w j) * (a k * (ℓ k j * a j)) := h2
        _ = ℓ k j * s k j * ((w k * a k) * (w j * a j)) := e
        _ ≤ ℓ k j * s k j * (((w k * a k) ^ 2 + (w j * a j) ^ 2) / 2) := h6
        _ = ℓ k j * s k j * ((w k * a k) ^ 2 / 2) +
            ℓ k j * s k j * ((w j * a j) ^ 2 / 2) := e'
    · rw [sum_ite_between_eq_zero n _ (not_lt.mp hjk), ite_eq_right hjk]
      simp
  have hcross : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (∑ m ∈ Finset.range n, if m ≤ k ∧ j < m then weightStep (fun k ↦ w k ^ 2) m else 0) *
          (a k * (ℓ k j * a j)) ≤
      δ * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 := by
    have hsum : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (∑ m ∈ Finset.range n,
            if m ≤ k ∧ j < m then weightStep (fun k ↦ w k ^ 2) m else 0) *
          (a k * (ℓ k j * a j)) ≤
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((if j < k then ℓ k j * s k j else 0) * ((w k * a k) ^ 2 / 2) +
            (if j < k then ℓ k j * s k j else 0) * ((w j * a j) ^ 2 / 2)) :=
      Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦ hpair k hk j hj
    have eB : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((if j < k then ℓ k j * s k j else 0) * ((w k * a k) ^ 2 / 2) +
          (if j < k then ℓ k j * s k j else 0) * ((w j * a j) ^ 2 / 2)) =
        ∑ k ∈ Finset.range n,
          ((∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
            (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0)) *
              ((w k * a k) ^ 2 / 2) := by
      have b1 : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((if j < k then ℓ k j * s k j else 0) * ((w k * a k) ^ 2 / 2) +
            (if j < k then ℓ k j * s k j else 0) * ((w j * a j) ^ 2 / 2)) =
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (if j < k then ℓ k j * s k j else 0) * ((w k * a k) ^ 2 / 2) +
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (if j < k then ℓ k j * s k j else 0) * ((w j * a j) ^ 2 / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
      have b2 : ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (if j < k then ℓ k j * s k j else 0) * ((w j * a j) ^ 2 / 2) =
          ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (if k < j then ℓ j k * s j k else 0) * ((w k * a k) ^ 2 / 2) := Finset.sum_comm
      rw [b1, b2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have hB : ∑ k ∈ Finset.range n,
          ((∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
            (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0)) *
              ((w k * a k) ^ 2 / 2) ≤
        ∑ k ∈ Finset.range n, 2 * δ * ((w k * a k) ^ 2 / 2) :=
      Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (hrow k hk) (by positivity)
    have eD : ∑ k ∈ Finset.range n, 2 * δ * ((w k * a k) ^ 2 / 2) =
        δ * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [eB] at hsum
    linarith
  rw [e1, e3] at hA
  -- the sum of squares against the forces
  have hS0 : 0 ≤ ∑ k ∈ Finset.range n, (w k * a k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hP0 : 0 ≤ ∑ k ∈ Finset.range n, (w k * Λ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hκδ : 0 < κ - δ := sub_pos.mpr hδ
  have hlin : (κ - δ) * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 ≤
      ∑ k ∈ Finset.range n, (w k * Λ k) * (w k * a k) := by
    have e : (κ - δ) * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 =
        κ * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 -
          δ * ∑ k ∈ Finset.range n, (w k * a k) ^ 2 := by ring
    rw [e]
    linarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun k ↦ w k * Λ k)
    (fun k ↦ w k * a k)
  have hsq : ((κ - δ) * ∑ k ∈ Finset.range n, (w k * a k) ^ 2) ^ 2 ≤
      (∑ k ∈ Finset.range n, (w k * Λ k) * (w k * a k)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hκδ.le hS0) hlin 2
  have hmain : (κ - δ) ^ 2 * (∑ k ∈ Finset.range n, (w k * a k) ^ 2) *
        (∑ k ∈ Finset.range n, (w k * a k) ^ 2) ≤
      (∑ k ∈ Finset.range n, (w k * Λ k) ^ 2) *
        (∑ k ∈ Finset.range n, (w k * a k) ^ 2) := by
    have e : (κ - δ) ^ 2 * (∑ k ∈ Finset.range n, (w k * a k) ^ 2) *
        (∑ k ∈ Finset.range n, (w k * a k) ^ 2) =
        ((κ - δ) * ∑ k ∈ Finset.range n, (w k * a k) ^ 2) ^ 2 := by ring
    rw [e]
    exact hsq.trans hCS
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hP0
  · exact le_of_mul_le_mul_right hmain hpos

/-- The same on each layer: `a k ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ - δ) w k)`. -/
theorem le_of_weighted_tail_system {n : ℕ} {a Λ w : ℕ → ℝ} {ℓ s : ℕ → ℕ → ℝ} {κ δ : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hw : ∀ k, 0 < w k) (hwmono : ∀ k, w k ≤ w (k + 1))
    (hs0 : ∀ k j, 0 ≤ s k j)
    (hs : ∀ k j, j < k → w k ^ 2 - w j ^ 2 ≤ s k j * (w k * w j))
    (hrow : ∀ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
        (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0) ≤ 2 * δ)
    (hδ : δ < κ)
    (htail : ∀ m ∈ Finset.range n,
      κ * ∑ k ∈ Finset.range n, (if m ≤ k then a k ^ 2 else 0) ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n, (if j < m then a k * (ℓ k j * a j) else 0) else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * a k else 0))
    {k : ℕ} (hk : k ∈ Finset.range n) :
    a k ≤ Real.sqrt (∑ j ∈ Finset.range n, (w j * Λ j) ^ 2) / ((κ - δ) * w k) := by
  have hmain := weighted_sq_le_of_tail_system ha hℓ hw hwmono hs0 hs hrow hδ htail
  have hκδ : 0 < κ - δ := sub_pos.mpr hδ
  have hone : (w k * a k) ^ 2 ≤ ∑ j ∈ Finset.range n, (w j * a j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (w j * a j) ^ 2) (fun j _ ↦ sq_nonneg _) hk
  have hsq : ((κ - δ) * (w k * a k)) ^ 2 ≤ ∑ j ∈ Finset.range n, (w j * Λ j) ^ 2 := by
    have h1 : (κ - δ) ^ 2 * (w k * a k) ^ 2 ≤
        (κ - δ) ^ 2 * ∑ j ∈ Finset.range n, (w j * a j) ^ 2 :=
      mul_le_mul_of_nonneg_left hone (sq_nonneg _)
    rw [mul_pow]
    exact h1.trans hmain
  have hle : (κ - δ) * (w k * a k) ≤ Real.sqrt (∑ j ∈ Finset.range n, (w j * Λ j) ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  rw [le_div_iff₀ (mul_pos hκδ (hw k))]
  calc a k * ((κ - δ) * w k) = (κ - δ) * (w k * a k) := by ring
    _ ≤ _ := hle

/-- The weights `r ^ k`: `(r ^ k) ^ 2 - (r ^ j) ^ 2 = (r ^ (k - j) - r⁻¹ ^ (k - j)) (r ^ k r ^ j)`
    for `j < k`. -/
theorem geom_weight_sq_sub {r : ℝ} (hr : 0 < r) {j k : ℕ} (hjk : j < k) :
    (r ^ k) ^ 2 - (r ^ j) ^ 2 = (r ^ (k - j) - r⁻¹ ^ (k - j)) * (r ^ k * r ^ j) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have he : j + e + 1 - j = e + 1 := by omega
  have h1 : r⁻¹ ^ (e + 1) * r ^ (e + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have h2 : r ^ (j + e + 1) = r ^ j * r ^ (e + 1) := by rw [add_assoc, pow_add]
  rw [he, h2]
  linear_combination (r ^ j) ^ 2 * h1

theorem geom_weight_gap_nonneg {r : ℝ} (hr : 1 ≤ r) (e : ℕ) : 0 ≤ r ^ e - r⁻¹ ^ e := by
  have h1 : (1 : ℝ) ≤ r ^ e := one_le_pow₀ hr
  have h2 : r⁻¹ ^ e ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (le_trans zero_le_one hr)) (inv_le_one_of_one_le₀ hr)
  linarith

/-! ## Section 3. The tail inequalities of the displacement of a minimiser -/

variable {ι : Type*}

/-- The layer `k` of the hybrid of the set with `k` replaced by that of `y`, for `k` outside
    the set: the hybrid of the set. -/
theorem setLayer_hybrid_insert_right (lay : ι → ℕ) {k : ℕ} {S : Finset ℕ} (hk : k ∉ S)
    (x y : ι → ℝ) : setLayer lay k (hybrid lay (insert k S) x y) y = hybrid lay S x y := by
  funext i
  by_cases h : lay i = k
  · have hm : lay i ∉ S := by
      rw [h]
      exact hk
    rw [setLayer_apply_eq lay _ _ h, hybrid_apply_not_mem lay x y hm]
  · rw [setLayer_apply_ne lay _ _ h]
    by_cases hS : lay i ∈ S
    · rw [hybrid_apply_mem lay x y (Finset.mem_insert_of_mem hS), hybrid_apply_mem lay x y hS]
    · have hm : lay i ∉ insert k S := fun hm ↦ (Finset.mem_insert.mp hm).elim h hS
      rw [hybrid_apply_not_mem lay x y hm, hybrid_apply_not_mem lay x y hS]

variable [Fintype ι]

/-- A sum over the coordinates, layer by layer. -/
theorem sum_eq_sum_layers (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n) (f : ι → ℝ) :
    ∑ i, f i = ∑ k ∈ Finset.range n, ∑ i, if lay i = k then f i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (lay i)]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    exact ite_eq_right fun h ↦ hk h.symm
  · intro h
    exact absurd (Finset.mem_range.mpr (hlay i)) h

/-- The layer distance to a hybrid, on a layer of its set. -/
theorem layerDist_hybrid_right_of_mem (lay : ι → ℕ) {k : ℕ} {S : Finset ℕ} (hk : k ∈ S)
    (v x y : ι → ℝ) : layerDist lay k v (hybrid lay S x y) = layerDist lay k v x := by
  unfold layerDist layerSq
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : lay i = k
  · have hm : lay i ∈ S := by
      rw [hi]
      exact hk
    rw [ite_eq_left hi, ite_eq_left hi, hybrid_apply_mem lay x y hm]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- The square of the distance from `x` of the vector that is `x` on the layers below `m` and
    `y` on the others. -/
theorem sum_sq_hybrid_range_sub (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n) (m : ℕ)
    (x y : ι → ℝ) :
    ∑ i, (hybrid lay (Finset.range m) x y i - x i) ^ 2 =
      ∑ k ∈ Finset.range n, if m ≤ k then layerSq lay k y x else 0 := by
  rw [sum_eq_sum_layers lay hlay]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : m ≤ k
  · rw [ite_eq_left hk]
    unfold layerSq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : lay i = k
    · have hm : lay i ∉ Finset.range m := by
        rw [hi]
        exact fun h ↦ absurd (Finset.mem_range.mp h) (not_lt.mpr hk)
      rw [ite_eq_left hi, ite_eq_left hi, hybrid_apply_not_mem lay x y hm]
    · rw [ite_eq_right hi, ite_eq_right hi]
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : lay i = k
    · have hm : lay i ∈ Finset.range m := by
        rw [hi]
        exact Finset.mem_range.mpr (not_le.mp hk)
      rw [ite_eq_left hi, hybrid_apply_mem lay x y hm, sub_self]
      norm_num
    · rw [ite_eq_right hi]

/-- The square of the distance from `y` of the vector that is `x` on the layers from `m` on
    and `y` on the others. -/
theorem sum_sq_hybrid_Ico_sub (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n) (m : ℕ)
    (x y : ι → ℝ) :
    ∑ i, (hybrid lay (Finset.Ico m n) x y i - y i) ^ 2 =
      ∑ k ∈ Finset.range n, if m ≤ k then layerSq lay k x y else 0 := by
  rw [sum_eq_sum_layers lay hlay]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : m ≤ k
  · rw [ite_eq_left hk]
    unfold layerSq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : lay i = k
    · have hm : lay i ∈ Finset.Ico m n := by
        rw [Finset.mem_Ico]
        exact ⟨by rw [hi]; exact hk, hlay i⟩
      rw [ite_eq_left hi, ite_eq_left hi, hybrid_apply_mem lay x y hm]
    · rw [ite_eq_right hi, ite_eq_right hi]
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : lay i = k
    · have hm : lay i ∉ Finset.Ico m n := by
        intro h
        have h1 := (Finset.mem_Ico.mp h).1
        rw [hi] at h1
        exact hk h1
      rw [ite_eq_left hi, hybrid_apply_not_mem lay x y hm, sub_self]
      norm_num
    · rw [ite_eq_right hi]

/-- **The increment of one layer at two settings of the other layers, over a base set.** The
    statement `abs_layerIncrement_sub_le` of root 2085 with the layers of a set `A` at `x` in
    both settings. -/
theorem abs_layerIncrement_sub_le_base (lay : ι → ℕ) {a b : ℝ} {F : (ι → ℝ) → ℝ}
    {ℓ : ℕ → ℕ → ℝ} (hF : LayerCrossOn lay a b F ℓ) {x y : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) (k : ℕ) (A : Finset ℕ)
    (hkA : k ∉ A) (S : Finset ℕ) :
    k ∉ S → Disjoint A S →
      |(F (hybrid lay (insert k (A ∪ S)) x y) - F (hybrid lay (A ∪ S) x y)) -
          (F (hybrid lay (insert k A) x y) - F (hybrid lay A x y))| ≤
        layerDist lay k x y * ∑ j ∈ S, ℓ k j * layerDist lay j x y := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | insert j S hjS ih =>
    intro hk hdis
    have hkS : k ∉ S := fun h ↦ hk (Finset.mem_insert_of_mem h)
    have hjk : j ≠ k := fun h ↦ hk (by rw [h]; exact Finset.mem_insert_self k S)
    have hjA : j ∉ A := fun h ↦
      Finset.disjoint_left.mp hdis h (Finset.mem_insert_self j S)
    have hdis' : Disjoint A S :=
      Finset.disjoint_left.mpr fun i hiA hiS ↦
        Finset.disjoint_left.mp hdis hiA (Finset.mem_insert_of_mem hiS)
    have ih' := ih hkS hdis'
    have hjAS : j ∉ A ∪ S := fun h ↦ (Finset.mem_union.mp h).elim hjA hjS
    have hkAS : k ∉ A ∪ S := fun h ↦ (Finset.mem_union.mp h).elim hkA hkS
    have hkjAS : k ∉ insert j (A ∪ S) := fun h ↦
      (Finset.mem_insert.mp h).elim (fun e ↦ hjk e.symm) hkAS
    have hz : ∀ i, hybrid lay (A ∪ S) x y i ∈ Set.Icc a b := hybrid_mem lay (A ∪ S) hx hy
    have hm := hF k j hjk (hybrid lay (A ∪ S) x y) y x y x hz hy hx hy hx
    have e1 : setLayer lay k (setLayer lay j (hybrid lay (A ∪ S) x y) x) x =
        hybrid lay (insert k (insert j (A ∪ S))) x y := by
      rw [setLayer_hybrid_left, setLayer_hybrid_left]
    have e2 : setLayer lay k (setLayer lay j (hybrid lay (A ∪ S) x y) x) y =
        hybrid lay (insert j (A ∪ S)) x y := by
      rw [setLayer_hybrid_left, setLayer_hybrid_right lay hkjAS]
    have e3 : setLayer lay k (setLayer lay j (hybrid lay (A ∪ S) x y) y) x =
        hybrid lay (insert k (A ∪ S)) x y := by
      rw [setLayer_hybrid_right lay hjAS, setLayer_hybrid_left]
    have e4 : setLayer lay k (setLayer lay j (hybrid lay (A ∪ S) x y) y) y =
        hybrid lay (A ∪ S) x y := by
      rw [setLayer_hybrid_right lay hjAS, setLayer_hybrid_right lay hkAS]
    rw [e1, e2, e3, e4] at hm
    rw [Finset.union_insert, Finset.sum_insert hjS, mul_add]
    have e : layerDist lay k x y * (ℓ k j * layerDist lay j x y) =
        ℓ k j * layerDist lay k x y * layerDist lay j x y := by ring
    rw [e]
    have t1 := abs_le.mp hm
    have t2 := abs_le.mp ih'
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- **The increment of the layers from `m` on, at two settings of the layers below `m`.** For
    `m ≤ t`: the increment of `F` when the layers from `m` below `t` pass from `y` to `x` with
    the layers below `m` at `x`, less the same increment with the layers below `m` at `y`, is
    at most the sum over these layers `k` of the layer distance of `k` times the sum over
    `j < m` of the couplings times the layer distances. -/
theorem abs_tail_increment_sub_le (lay : ι → ℕ) {a b : ℝ} {F : (ι → ℝ) → ℝ}
    {ℓ : ℕ → ℕ → ℝ} (hF : LayerCrossOn lay a b F ℓ) {x y : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) {m t : ℕ} (hmt : m ≤ t) :
    |(F (hybrid lay (Finset.range t) x y) - F (hybrid lay (Finset.range m) x y)) -
        (F (hybrid lay (Finset.Ico m t) x y) - F (hybrid lay ∅ x y))| ≤
      ∑ k ∈ Finset.Ico m t,
        layerDist lay k x y * ∑ j ∈ Finset.range m, ℓ k j * layerDist lay j x y := by
  induction t, hmt using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self]
    simp
  | succ t hmt ih =>
    have hI : Finset.Ico m (t + 1) = insert t (Finset.Ico m t) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      constructor <;> intro h <;> omega
    have hR : Finset.Ico m t ∪ Finset.range m = Finset.range t := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
      constructor <;> intro h <;> omega
    have htA : t ∉ Finset.Ico m t := fun h ↦ absurd (Finset.mem_Ico.mp h).2 (lt_irrefl t)
    have htS : t ∉ Finset.range m := fun h ↦ absurd (Finset.mem_range.mp h) (not_lt.mpr hmt)
    have hdis : Disjoint (Finset.Ico m t) (Finset.range m) :=
      Finset.disjoint_left.mpr fun j hj hj' ↦
        absurd (Finset.mem_range.mp hj') (not_lt.mpr (Finset.mem_Ico.mp hj).1)
    have hstep := abs_layerIncrement_sub_le_base lay hF hx hy t (Finset.Ico m t) htA
      (Finset.range m) htS hdis
    rw [hR, ← Finset.range_add_one] at hstep
    rw [hI, Finset.sum_insert htA]
    have t1 := abs_le.mp hstep
    have t2 := abs_le.mp ih
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- **The change of `g` when the layers from `m` on pass from `y` to `x`.** -/
theorem abs_tail_force_le (lay : ι → ℕ) {a b : ℝ} {g : (ι → ℝ) → ℝ} {Λ : ℕ → ℝ}
    (hg : LayerForceOn lay a b g Λ) {x y : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b) {m t : ℕ} (hmt : m ≤ t) :
    |g (hybrid lay (Finset.range t) x y) - g (hybrid lay (Finset.range m) x y)| ≤
      ∑ k ∈ Finset.Ico m t, Λ k * layerDist lay k x y := by
  induction t, hmt using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self]
    simp
  | succ t hmt ih =>
    have hI : Finset.Ico m (t + 1) = insert t (Finset.Ico m t) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      constructor <;> intro h <;> omega
    have htA : t ∉ Finset.Ico m t := fun h ↦ absurd (Finset.mem_Ico.mp h).2 (lt_irrefl t)
    have htR : t ∉ Finset.range t := fun h ↦ absurd (Finset.mem_range.mp h) (lt_irrefl t)
    have e : setLayer lay t (hybrid lay (Finset.range (t + 1)) x y) y =
        hybrid lay (Finset.range t) x y := by
      rw [Finset.range_add_one]
      exact setLayer_hybrid_insert_right lay htR x y
    have hz : ∀ i, hybrid lay (Finset.range (t + 1)) x y i ∈ Set.Icc a b :=
      hybrid_mem lay _ hx hy
    have h1 := hg t (hybrid lay (Finset.range (t + 1)) x y) y hz hy
    rw [e, layerDist_hybrid_right_of_mem lay (Finset.self_mem_range_succ t),
      layerDist_comm lay t y x] at h1
    rw [hI, Finset.sum_insert htA]
    have t1 := abs_le.mp h1
    have t2 := abs_le.mp ih
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- **THE TAIL INEQUALITY OF THE DISPLACEMENT OF A MINIMISER.** For layers numbered below `n`,
    `F₀` with the couplings `ℓ` of its layers on a box and `g` with the layer forces `Λ`, a
    point `x` of the box from which `F₀ + g` grows at least like `κ / 4` times the square of
    the distance and a point `y` from which `F₀` does: for every `m ≤ n`, with
    `a k = layerDist k x y`,
    `κ / 2 ∑_{k ≥ m} a k ^ 2 ≤ ∑_{k ≥ m} ∑_{j < m} a k (ℓ k j a j) + ∑_{k ≥ m} Λ k a k`. -/
theorem tail_displacement_inequality (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n)
    {F₀ g : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {Λ : ℕ → ℝ} {κ a b : ℝ} {x y : ι → ℝ}
    (hF : LayerCrossOn lay a b F₀ ℓ) (hg : LayerForceOn lay a b g Λ)
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hminx : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ x + g x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ F₀ z + g z)
    (hminy : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ F₀ z)
    {m : ℕ} (hmn : m ≤ n) :
    κ / 2 * ∑ k ∈ Finset.range n, (if m ≤ k then layerDist lay k x y ^ 2 else 0) ≤
      ∑ k ∈ Finset.range n, (if m ≤ k then
          ∑ j ∈ Finset.range n,
            (if j < m then layerDist lay k x y * (ℓ k j * layerDist lay j x y) else 0)
          else 0) +
        ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * layerDist lay k x y else 0) := by
  have h1 := hminx _ (hybrid_mem lay (Finset.range m) hx hy)
  have h2 := hminy _ (hybrid_mem lay (Finset.Ico m n) hx hy)
  rw [sum_sq_hybrid_range_sub lay hlay] at h1
  rw [sum_sq_hybrid_Ico_sub lay hlay] at h2
  have eS1 : ∑ k ∈ Finset.range n, (if m ≤ k then layerSq lay k y x else 0) =
      ∑ k ∈ Finset.range n, (if m ≤ k then layerDist lay k x y ^ 2 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [layerSq_comm lay k y x, layerDist_sq]
  have eS2 : ∑ k ∈ Finset.range n, (if m ≤ k then layerSq lay k x y else 0) =
      ∑ k ∈ Finset.range n, (if m ≤ k then layerDist lay k x y ^ 2 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [layerDist_sq]
  rw [eS1] at h1
  rw [eS2] at h2
  have hx' : hybrid lay (Finset.range n) x y = x :=
    hybrid_eq_left lay (fun i ↦ Finset.mem_range.mpr (hlay i)) x y
  have hy' : hybrid lay ∅ x y = y := hybrid_empty lay x y
  have hF' := abs_tail_increment_sub_le lay hF hx hy hmn
  have hg' := abs_tail_force_le lay hg hx hy hmn
  rw [hx', hy'] at hF'
  rw [hx'] at hg'
  have ecross : ∑ k ∈ Finset.Ico m n,
        layerDist lay k x y * ∑ j ∈ Finset.range m, ℓ k j * layerDist lay j x y =
      ∑ k ∈ Finset.range n, (if m ≤ k then
          ∑ j ∈ Finset.range n,
            (if j < m then layerDist lay k x y * (ℓ k j * layerDist lay j x y) else 0)
          else 0) := by
    rw [sum_Ico_eq_sum_range_ite]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : m ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk, Finset.mul_sum, sum_range_eq_sum_range_ite hmn]
    · rw [ite_eq_right hk, ite_eq_right hk]
  have eforce : ∑ k ∈ Finset.Ico m n, Λ k * layerDist lay k x y =
      ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * layerDist lay k x y else 0) :=
    sum_Ico_eq_sum_range_ite m n _
  rw [ecross] at hF'
  rw [eforce] at hg'
  have t1 := (abs_le.mp hF').1
  have t2 := (abs_le.mp hg').1
  linarith

/-- **THE DISPLACEMENT OF A MINIMISER DECAYS, FROM THE JOINT MODULUS.** Under the hypotheses of
    `tail_displacement_inequality`, with couplings and forces that are not negative, positive
    weights `w` that do not fall, numbers `s k j ≥ 0` with
    `w k ^ 2 - w j ^ 2 ≤ s k j (w k w j)` for `j < k`, and
    `∑_{j < k} ℓ k j s k j + ∑_{j > k} ℓ j k s j k ≤ 2 δ` on every row with `δ < κ / 2`:
    `(κ / 2 - δ) ^ 2 ∑ (w k layerDist k x y) ^ 2 ≤ ∑ (w k Λ k) ^ 2`, and on every layer
    `layerDist k x y ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ / 2 - δ) w k)`. -/
theorem layer_displacement_weighted (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n)
    {F₀ g : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {Λ : ℕ → ℝ} {κ a b : ℝ} {x y : ι → ℝ}
    (hF : LayerCrossOn lay a b F₀ ℓ) (hg : LayerForceOn lay a b g Λ)
    (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hminx : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ x + g x + κ / 4 * ∑ i, (z i - x i) ^ 2 ≤ F₀ z + g z)
    (hminy : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      F₀ y + κ / 4 * ∑ i, (z i - y i) ^ 2 ≤ F₀ z)
    {w : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {δ : ℝ}
    (hw : ∀ k, 0 < w k) (hwmono : ∀ k, w k ≤ w (k + 1))
    (hs0 : ∀ k j, 0 ≤ s k j)
    (hs : ∀ k j, j < k → w k ^ 2 - w j ^ 2 ≤ s k j * (w k * w j))
    (hrow : ∀ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
        (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0) ≤ 2 * δ)
    (hδ : δ < κ / 2) :
    (κ / 2 - δ) ^ 2 * ∑ k ∈ Finset.range n, (w k * layerDist lay k x y) ^ 2 ≤
        ∑ k ∈ Finset.range n, (w k * Λ k) ^ 2 ∧
      ∀ k ∈ Finset.range n, layerDist lay k x y ≤
        Real.sqrt (∑ j ∈ Finset.range n, (w j * Λ j) ^ 2) / ((κ / 2 - δ) * w k) := by
  have htail : ∀ m ∈ Finset.range n,
      κ / 2 * ∑ k ∈ Finset.range n, (if m ≤ k then layerDist lay k x y ^ 2 else 0) ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n,
              (if j < m then layerDist lay k x y * (ℓ k j * layerDist lay j x y) else 0)
            else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then Λ k * layerDist lay k x y else 0) :=
    fun m hm ↦ tail_displacement_inequality lay hlay hF hg hx hy hminx hminy
      (Finset.mem_range.mp hm).le
  have ha : ∀ k, 0 ≤ layerDist lay k x y := fun k ↦ layerDist_nonneg lay k x y
  exact ⟨weighted_sq_le_of_tail_system (a := fun k ↦ layerDist lay k x y) ha hℓ hw hwmono hs0
      hs hrow hδ htail,
    fun k hk ↦ le_of_weighted_tail_system (a := fun k ↦ layerDist lay k x y) ha hℓ hw hwmono
      hs0 hs hrow hδ htail hk⟩

end

end Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
