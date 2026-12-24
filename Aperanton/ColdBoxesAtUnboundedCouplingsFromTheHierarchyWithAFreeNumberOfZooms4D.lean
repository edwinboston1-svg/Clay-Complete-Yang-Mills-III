/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonOfTheTwoEndsOfTheMoveFromACurvatureBoundRelativeToTheDefect4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ColdGainOneTargetWeakCoupling4D

/-!
# Cold boxes at unbounded couplings from the hierarchy, with a free number of zooms

Namespace
`Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D`.

The levels of the hierarchy of a class function `s` at the setting `β`: `levelSet β k` is `β` at
the level `0` and `1` at every later level; `levelFun s β k` is `s` at the level `0` and
`convLog (levelFun s β k) (4 * levelSet β k) 0` at the level `k + 1` (the moved end of the move
of root 1498: the fourth power of the weight, convolved four times); `levelDefect s β k N` is
the comparison of the boxes of the side `N` at the level `k`.

* `levelDefect_two_mul_le`: THE BRIDGE AT ONE LEVEL ON ONE BOX. For `0 < w < π / 2`: if the
  curvature along the move at the level `k` on the box `N` is at least `-(w²)` times the
  comparison along the move on `(0, 1)`, then
  `levelDefect s β k (2N) ≤ (cos w)⁻¹ * levelDefect s β (k + 1) N` (root 2421).
* `chain_from_hierarchy_mul`: THE CHAIN. For numbers `A k N` and factors `c k ≥ 0`: if
  `A k (2 · 2^(n-1-k) N) ≤ c k * A (k + 1) (2^(n-1-k) N)` at the levels `k < n`, then
  `A 0 (2ⁿ N) ≤ (∏ k < n, c k) * A n N`. The bridge is asked on the `n` boxes of the chain and
  on no other box and no other level.
* `swapDefect4D_le_prod_mul_levelDefect_chain`: with the bound of the curvature at the levels
  `k < n` on the boxes `2^(n-1-k) N`:
  `swapDefect4D G s β (2ⁿ N) ≤ (∏ k < n, (cos (w k))⁻¹) * levelDefect s β n N`.
* `exp_neg_sq_le_cos`, `prod_inv_cos_le_exp_sum`: for `0 ≤ w ≤ 1`, `exp (-(w²)) ≤ cos w`; so
  for `0 < w k ≤ 1` the product of the factors is at most `exp (∑ k < n, (w k)²)`.
* `ColdChainAt s β`: A COLD CHAIN AT ONE SETTING: a number `n` of zooms, a side `N > 0`,
  numbers `0 < w k ≤ 1`, `S` and `δ ≥ 0` with the bound of the curvature at the levels `k < n`
  on the boxes of the chain, `∑ k < n, (w k)² ≤ S`, `levelDefect s β n N ≤ δ` and
  `exp S * δ ≤ 1 / 80`. The number of zooms is free: it is tied to no schedule.
* `coldCoupling_of_coldChainAt`: a cold chain at `β ≥ 0` gives a cold box at `β`, of the side
  `2ⁿ N`.
* `unboundedCold_of_coldChains`: COLD BOXES AT UNBOUNDED COUPLINGS FROM THE HIERARCHY. If for
  every `B` there is a setting `β ≥ B`, `β ≥ 0`, with a cold chain, then
  `UnboundedCold (swapDefect4D G s)`.
* `coldCoupling_of_coldChains_above`: cold chains at every setting from `β₀ ≥ 0` on give a cold
  box at every such setting.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the factor of one level is `(cos w)⁻¹`:
`1.0321` at `w = 1/4`, `1.1395` at `w = 1/2`, `1.8508` at `w = 1`; the bound `exp (w²)` of it
is `1.0645`, `1.2840`, `2.7183`. With `∑ (w k)² ≤ S` the chain costs at most `exp S`, whatever
the number of levels; at the bar `1/80` the level `n` has to be at most `1 / (80 exp S)`:
`0.0097` at `S = 1/4`, `0.0046` at `S = 1`.

WHY THE NUMBER OF ZOOMS IS FREE AND THE BOUND IS ASKED ON THE CHAIN ALONE. For SU(2) one zoom
takes `1/8` off the Gaussian dial of the weight (the fourth power of `(φ / sin φ) exp (-a φ²)`
has the dial `4a - 1/2`, and the fourfold convolution divides the dial by four), while the
two-loop schedule adds `11 log 2 / (6 π²) = 0.128756` a rung in the same unit. So the level `m`
at the `m`-th point of the schedule keeps a dial that grows like `0.00376 m`, and a fixed box is
not cold there: a statement that ties the number of zooms to the rung has a hypothesis that
fails at large rungs. At a level of strong coupling, with the coefficient `u` of the
fundamental character below `1/16`, and a coarse side `N ≥ 2`, the leading order of the strong
coupling expansion gives the comparison of the fine box the order `u^(8N)` and that of the moved
box the order `(256 u⁴)^(4N)`, so the bridge fails there: a statement that asks the bound of the
curvature at every level and every box has a hypothesis that fails. Both are desk counts and no
kernel statements. Here the bound is asked at the levels below the end of the chain, on the
boxes of the chain.

THE CONTROLS: at `n = 0` the chain reads `swapDefect4D G s β N ≤ levelDefect s β 0 N`, an
equality of the two sides, and a cold chain with `n = 0` is a cold box at `β` itself. For the
circle group the conclusion fails at large settings (no box is cold there), so the hypothesis
is not empty of content: there the bound of the curvature must fail on some box of every chain
whose end is cold.

THE FIELD IT WORKS TOWARDS: `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`, the first
hypothesis of `completeTheory_of_unboundedCold_and_sandwich` (the master assembly, piece 16),
FROM cold chains at unbounded settings: the bound of the curvature along the move by `(w k)²`
times the comparison on the boxes of a chain, and a cold level at its end.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.ComparisonOfTheTwoEndsOfTheMoveFromACurvatureBoundRelativeToTheDefect4D

noncomputable section

/-! ## Section 1. The levels of the hierarchy -/

/-- The setting of the level `k` of the hierarchy: `β` at the level `0`, and `1` at every
later level. -/
def levelSet (β : ℝ) (k : ℕ) : ℝ := if k = 0 then β else 1

theorem levelSet_zero (β : ℝ) : levelSet β 0 = β := by
  simp [levelSet]

theorem levelSet_succ (β : ℝ) (k : ℕ) : levelSet β (k + 1) = 1 := by
  simp [levelSet]

theorem levelSet_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) : 0 ≤ levelSet β k := by
  unfold levelSet
  split_ifs
  · exact hβ
  · exact zero_le_one

/-- The class function of the level `k` of the hierarchy of `s` at the setting `β`: `s` at the
level `0`; at the level `k + 1` the class function that the fine squares of the coarse planes
carry at four times the setting of the level `k`. -/
def levelFun {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) : ℕ → G → ℝ
  | 0 => s
  | k + 1 => convLog (levelFun s β k) (4 * levelSet β k) 0

theorem levelFun_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) : levelFun s β 0 = s := rfl

theorem levelFun_succ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) (k : ℕ) :
    levelFun s β (k + 1) = convLog (levelFun s β k) (4 * levelSet β k) 0 := rfl

/-- The class function of every level of a continuous function is continuous. -/
theorem continuous_levelFun {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ) :
    Continuous (levelFun s β k) := by
  induction k with
  | zero =>
    rw [levelFun_zero]
    exact hs
  | succ k ih =>
    rw [levelFun_succ]
    exact continuous_convLog ih (4 * levelSet β k) 0

/-- The class function of every level of a class function is a class function. -/
theorem levelFun_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (β : ℝ) (k : ℕ) :
    ∀ g u : G, levelFun s β k (g * u * g⁻¹) = levelFun s β k u := by
  induction k with
  | zero =>
    rw [levelFun_zero]
    exact hsc
  | succ k ih =>
    rw [levelFun_succ]
    exact fun g u ↦ convLog_conj ih (4 * levelSet β k) 0 g u

/-- The comparison of the boxes of the side `N` at the level `k` of the hierarchy. -/
def levelDefect {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) (k N : ℕ) : ℝ :=
  swapDefect4D G (levelFun s β k) (levelSet β k) N

/-- At the level `0` the comparison is the comparison of the boxes for `s` at `β`. -/
theorem levelDefect_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) (N : ℕ) :
    levelDefect s β 0 N = swapDefect4D G s β N := by
  unfold levelDefect
  rw [levelFun_zero, levelSet_zero]

/-! ## Section 2. The bridge at one level and the chain -/

/-- **The bridge at one level on one box.** For `0 < w < π / 2`: if the curvature along the
move at the level `k` on the box `N` is at least `-(w²)` times the comparison along the move on
`(0, 1)`, the comparison of the level `k` on the box of the side `2N` is at most `(cos w)⁻¹`
times the comparison of the level `k + 1` on the box of the side `N`. -/
theorem levelDefect_two_mul_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (k N : ℕ) [NeZero N]
    {w : ℝ} (hw0 : 0 < w) (hw2 : w < Real.pi / 2)
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w ^ 2) * moveDefect G (levelFun s β k) (levelSet β k) N t ≤
        moveCurv G (levelFun s β k) (levelSet β k) N t) :
    levelDefect s β k (2 * N) ≤ (Real.cos w)⁻¹ * levelDefect s β (k + 1) N := by
  have h := swapDefect4D_le_convLog_div_cos_of_rel_moveCurv G (continuous_levelFun hs β k)
    (levelFun_conj hsc β k) (levelSet_nonneg hβ k) N hw0 hw2 hw
  rw [div_eq_inv_mul] at h
  unfold levelDefect
  rw [levelFun_succ, levelSet_succ]
  exact h

/-- **The chain.** For numbers `A k N` and factors `c k ≥ 0`: if the bridge
`A k (2 · 2^(n-1-k) N) ≤ c k * A (k + 1) (2^(n-1-k) N)` holds at the levels `k < n`, then
`A 0 (2ⁿ N) ≤ (∏ k < n, c k) * A n N`. The bridge is asked on the boxes of the chain alone. -/
theorem chain_from_hierarchy_mul (N : ℕ) :
    ∀ (n : ℕ) (A : ℕ → ℕ → ℝ) (c : ℕ → ℝ), (∀ k, 0 ≤ c k) →
      (∀ k, k < n →
        A k (2 * (2 ^ (n - 1 - k) * N)) ≤ c k * A (k + 1) (2 ^ (n - 1 - k) * N)) →
      A 0 (2 ^ n * N) ≤ (∏ k ∈ Finset.range n, c k) * A n N := by
  intro n
  induction n with
  | zero =>
    intro A c _ _
    simp
  | succ n ih =>
    intro A c hc h
    have h0 : A 0 (2 * (2 ^ n * N)) ≤ c 0 * A 1 (2 ^ n * N) := by
      have h00 := h 0 (Nat.succ_pos n)
      have e0 : n + 1 - 1 - 0 = n := by omega
      rw [e0] at h00
      exact h00
    have hih : A 1 (2 ^ n * N) ≤
        (∏ k ∈ Finset.range n, c (k + 1)) * A (n + 1) N :=
      ih (fun k M ↦ A (k + 1) M) (fun k ↦ c (k + 1)) (fun k ↦ hc (k + 1))
        (fun k hk ↦ by
          have hk' := h (k + 1) (Nat.add_lt_add_right hk 1)
          have e1 : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
          rw [e1] at hk'
          exact hk')
    have e3 : (2 : ℕ) ^ (n + 1) * N = 2 * (2 ^ n * N) := by ring
    rw [e3, Finset.prod_range_succ']
    calc A 0 (2 * (2 ^ n * N)) ≤ c 0 * A 1 (2 ^ n * N) := h0
      _ ≤ c 0 * ((∏ k ∈ Finset.range n, c (k + 1)) * A (n + 1) N) :=
          mul_le_mul_of_nonneg_left hih (hc 0)
      _ = (∏ k ∈ Finset.range n, c (k + 1)) * c 0 * A (n + 1) N := by ring

/-- **The chain from the hierarchy.** With a bound of the curvature along the move by
`-(w k)²` times the comparison along the move at the levels `k < n` on the boxes
`2^(n-1-k) N`, `0 < w k < π / 2`: the comparison of the boxes of the side `2ⁿ N` for `s` at `β`
is at most the product of the factors `(cos (w k))⁻¹`, `k < n`, times the comparison of the
level `n` on the box of the side `N`. -/
theorem swapDefect4D_le_prod_mul_levelDefect_chain {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ → ℝ}
    (hw0 : ∀ k, 0 < w k) (hw2 : ∀ k, w k < Real.pi / 2) (n : ℕ) {N : ℕ} (hN : 0 < N)
    (hw : ∀ k, k < n → ∀ [NeZero (2 ^ (n - 1 - k) * N)], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w k ^ 2) * moveDefect G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t ≤
        moveCurv G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t) :
    swapDefect4D G s β (2 ^ n * N) ≤
      (∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹) * levelDefect s β n N := by
  have hc : ∀ k, 0 ≤ (Real.cos (w k))⁻¹ := fun k ↦
    inv_nonneg.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw0 k], hw2 k⟩).le
  have hbridge : ∀ k, k < n → levelDefect s β k (2 * (2 ^ (n - 1 - k) * N)) ≤
      (Real.cos (w k))⁻¹ * levelDefect s β (k + 1) (2 ^ (n - 1 - k) * N) := by
    intro k hk
    have : NeZero (2 ^ (n - 1 - k) * N) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'⟩
    exact levelDefect_two_mul_le hs hsc hβ k (2 ^ (n - 1 - k) * N) (hw0 k) (hw2 k) (hw k hk)
  have h := chain_from_hierarchy_mul N n (fun k M ↦ levelDefect s β k M)
    (fun k ↦ (Real.cos (w k))⁻¹) hc hbridge
  rw [← levelDefect_zero s β (2 ^ n * N)]
  exact h

/-! ## Section 3. The cost of the whole chain -/

/-- For `0 ≤ w ≤ 1`: `exp (-(w²)) ≤ cos w`. -/
theorem exp_neg_sq_le_cos {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp (-(w ^ 2)) ≤ Real.cos w := by
  have hx0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hx1 : w ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
  have h1 : Real.exp (-(w ^ 2)) ≤ 1 / (1 + w ^ 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (w ^ 2)])
  have h2 : 1 / (1 + w ^ 2) ≤ 1 - w ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  linarith [Real.one_sub_sq_div_two_le_cos (x := w)]

/-- For `0 < w k ≤ 1` the product of the factors `(cos (w k))⁻¹`, `k < n`, is at most
`exp (∑ k < n, (w k)²)`. -/
theorem prod_inv_cos_le_exp_sum {w : ℕ → ℝ} (hw0 : ∀ k, 0 < w k) (hw1 : ∀ k, w k ≤ 1)
    (n : ℕ) :
    ∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹ ≤
      Real.exp (∑ k ∈ Finset.range n, w k ^ 2) := by
  have hcos : ∀ k, 0 < Real.cos (w k) := fun k ↦
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hw0 k], by linarith [hw1 k, Real.pi_gt_three]⟩
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ inv_nonneg.mpr (hcos k).le) (fun k _ ↦ ?_)
  have h := inv_anti₀ (Real.exp_pos (-(w k ^ 2))) (exp_neg_sq_le_cos (hw0 k).le (hw1 k))
  rwa [Real.exp_neg, inv_inv] at h

/-- **A cold level at the end of a chain gives a cold box.** With the bounds of the curvature
at the levels `k < n` on the boxes of the chain, `0 < w k ≤ 1`, `∑ k < n, (w k)² ≤ S`, `0 ≤ δ`
and the comparison of the level `n` on the box of the side `N` at most `δ`: the comparison of
the boxes of the side `2ⁿ N` for `s` at `β` is at most `exp S * δ`. -/
theorem swapDefect4D_le_exp_mul_of_level_cold_chain {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ → ℝ}
    (hw0 : ∀ k, 0 < w k) (hw1 : ∀ k, w k ≤ 1) (n : ℕ) {N : ℕ} (hN : 0 < N)
    (hw : ∀ k, k < n → ∀ [NeZero (2 ^ (n - 1 - k) * N)], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w k ^ 2) * moveDefect G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t ≤
        moveCurv G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t) {S δ : ℝ}
    (hS : ∑ k ∈ Finset.range n, w k ^ 2 ≤ S) (hδ0 : 0 ≤ δ)
    (hcold : levelDefect s β n N ≤ δ) :
    swapDefect4D G s β (2 ^ n * N) ≤ Real.exp S * δ := by
  have hw2 : ∀ k, w k < Real.pi / 2 := fun k ↦ by linarith [hw1 k, Real.pi_gt_three]
  have h := swapDefect4D_le_prod_mul_levelDefect_chain hs hsc hβ hw0 hw2 n hN hw
  have hP0 : 0 ≤ ∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹ :=
    Finset.prod_nonneg fun k _ ↦ inv_nonneg.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw0 k], hw2 k⟩).le
  have hP1 : ∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹ ≤ Real.exp S :=
    (prod_inv_cos_le_exp_sum hw0 hw1 n).trans (Real.exp_le_exp.mpr hS)
  calc swapDefect4D G s β (2 ^ n * N)
      ≤ (∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹) * levelDefect s β n N := h
    _ ≤ (∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹) * δ :=
        mul_le_mul_of_nonneg_left hcold hP0
    _ ≤ Real.exp S * δ := mul_le_mul_of_nonneg_right hP1 hδ0

/-! ## Section 4. Cold chains and cold boxes at unbounded couplings -/

/-- **A cold chain at one setting.** A number `n` of zooms, a side `N > 0`, numbers
`0 < w k ≤ 1`, `S` and `δ ≥ 0` such that: at the levels `k < n` the curvature along the move on
the box `2^(n-1-k) N` is at least `-(w k)²` times the comparison along the move on `(0, 1)`;
`∑ k < n, (w k)² ≤ S`; the comparison of the level `n` on the box of the side `N` is at most
`δ`; and `exp S * δ ≤ 1 / 80`. -/
def ColdChainAt {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (n N : ℕ) (S δ : ℝ), 0 < N ∧ (∀ k, 0 < w k) ∧ (∀ k, w k ≤ 1) ∧
    (∀ k, k < n → ∀ [NeZero (2 ^ (n - 1 - k) * N)], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w k ^ 2) * moveDefect G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t ≤
        moveCurv G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t) ∧
    ∑ k ∈ Finset.range n, w k ^ 2 ≤ S ∧ 0 ≤ δ ∧ levelDefect s β n N ≤ δ ∧
    Real.exp S * δ ≤ 1 / 80

/-- **A cold chain gives a cold box.** For a continuous class function `s` and `β ≥ 0`: a cold
chain at `β` gives a box of positive side whose comparison for `s` at `β` is at most `1/80`. -/
theorem coldCoupling_of_coldChainAt {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (h : ColdChainAt s β) :
    ColdCoupling (swapDefect4D G s) β := by
  obtain ⟨w, n, N, S, δ, hN, hw0, hw1, hw, hS, hδ0, hcold, hbar⟩ := h
  exact ⟨2 ^ n * N,
    Nat.pos_of_ne_zero (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'),
    (swapDefect4D_le_exp_mul_of_level_cold_chain hs hsc hβ hw0 hw1 n hN hw hS hδ0 hcold).trans
      hbar⟩

/-- **A cold box at the setting itself is a cold chain with no zoom.** -/
theorem coldChainAt_of_cold_box {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β : ℝ) {N : ℕ} (hN : 0 < N)
    (h : swapDefect4D G s β N ≤ 1 / 80) :
    ColdChainAt s β := by
  refine ⟨fun _ ↦ 1, 0, N, 0, 1 / 80, hN, fun _ ↦ one_pos, fun _ ↦ le_rfl,
    fun k hk ↦ absurd hk (Nat.not_lt_zero k), ?_, by norm_num, ?_, ?_⟩
  · simp
  · rw [levelDefect_zero]
    exact h
  · rw [Real.exp_zero, one_mul]

/-- **Cold boxes at unbounded couplings from the hierarchy.** For a continuous class function
`s`: if for every `B` there is a setting `β ≥ B`, `β ≥ 0`, with a cold chain, then the
comparison of the boxes for `s` has cold boxes at unbounded couplings. -/
theorem unboundedCold_of_coldChains {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (h : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ColdChainAt s β) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨β, hB, hβ, hch⟩ := h B
  obtain ⟨N, hN, hle⟩ := coldCoupling_of_coldChainAt hs hsc hβ hch
  exact ⟨β, hB, N, hN, hle⟩

/-- **Cold chains at every setting from a point on.** For a continuous class function `s` and
`β₀ ≥ 0`: if every setting `β ≥ β₀` has a cold chain, then every such setting has a cold box,
and the comparison of the boxes for `s` has cold boxes at unbounded couplings. -/
theorem coldCoupling_of_coldChains_above {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (h : ∀ β : ℝ, β₀ ≤ β → ColdChainAt s β) :
    (∀ β : ℝ, β₀ ≤ β → ColdCoupling (swapDefect4D G s) β) ∧
      UnboundedCold (swapDefect4D G s) := by
  refine ⟨fun β hβ ↦ coldCoupling_of_coldChainAt hs hsc (hβ₀.trans hβ) (h β hβ), ?_⟩
  refine unboundedCold_of_coldChains hs hsc fun B ↦ ?_
  exact ⟨max B β₀, le_max_left B β₀, hβ₀.trans (le_max_right B β₀),
    h (max B β₀) (le_max_right B β₀)⟩

end

end Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
