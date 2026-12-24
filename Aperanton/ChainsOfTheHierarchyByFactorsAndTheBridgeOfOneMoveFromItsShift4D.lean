/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D

/-!
# Chains of the hierarchy by factors, and the bridge of one move from its shift

Namespace
`Aperanton.ChainsOfTheHierarchyByFactorsAndTheBridgeOfOneMoveFromItsShift4D`.

Root 2421 compares the two ends of the move of root 1498 from a bound of its CURVATURE (the
second derivative of the comparison along the move) relative to the comparison. Here the same
ends are compared from a bound of its SHIFT (the first derivative), and the chains of root 2443
are stated with the factor of each level as a number, whatever its source.

* `le_exp_mul_of_rel_first_deriv`: a function with the derivative `g ≥ -κ f` on `(0, 1)` has
  `f 0 ≤ exp κ * f 1`.
* `swapDefect4D_le_exp_mul_convLog_of_rel_moveShift`: THE BRIDGE OF ONE MOVE FROM ITS SHIFT. If
  `moveShift G s β N t ≥ -κ * moveDefect G s β N t` on `(0, 1)`, then
  `swapDefect4D G s β (2N) ≤ exp κ * swapDefect4D G (convLog s (4β) 0) 1 N`. With `κ = 0`: if
  the comparison does not fall along the move, the fine box is at most the moved box.
* `levelDefect_two_mul_le_exp_mul`: the same at a level of the hierarchy.
* `ColdFactorChainAt s β`: A COLD CHAIN BY FACTORS: a number `n` of zooms, a side `N > 0`,
  factors `c k ≥ 0` and `δ ≥ 0` with the bridge
  `levelDefect s β k (2 · 2^(n-1-k) N) ≤ c k * levelDefect s β (k + 1) (2^(n-1-k) N)` at the
  levels `k < n`, `levelDefect s β n N ≤ δ` and `(∏ k < n, c k) * δ ≤ 1 / 80`.
* `coldCoupling_of_coldFactorChainAt`, `unboundedCold_of_coldFactorChains`: a cold chain by
  factors at `β` gives a cold box at `β`; such chains at unbounded settings give
  `UnboundedCold (swapDefect4D G s)`. No continuity of `s` is used.
* `coldFactorChainAt_of_coldChainAt`: a cold chain of root 2443 (bounds of the curvature) is a
  cold chain by factors, with the factors `(cos (w k))⁻¹`.
* `coldFactorChainAt_of_shift`: bounds of the shift at the levels `k < n` on the boxes of the
  chain, with `∑ k < n, κ k ≤ S`, a level `n` on `N` at most `δ ≥ 0` and `exp S * δ ≤ 1 / 80`
  give a cold chain by factors, with the factors `exp (κ k)`.
* `swapDefect4D_le_levelDefect_of_monotone_moves`: THE CHAIN OF MONOTONE MOVES. If at every
  level `k < n` the shift is not negative on `(0, 1)` on the box of the chain, then
  `swapDefect4D G s β (2ⁿ N) ≤ levelDefect s β n N`: no factor, whatever the number of levels.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: a bound of the curvature by `-(w²)` times the
comparison costs `(cos w)⁻¹` a level and `exp (∑ w²)` a chain at most; a bound of the shift by
`-κ` times the comparison costs `exp κ` a level and `exp (∑ κ)` a chain; `κ = 0` costs nothing.
Since the slope of the comparison is `0` at the tilt `0` (root 1498), a curvature that is not
negative on `(0, 1)` gives a shift that is not negative there: the hypothesis on the shift is
the weaker of the two at `w = 0`, `κ = 0`.

THE CONTROLS: at `n = 0` the chain of monotone moves reads
`swapDefect4D G s β N ≤ levelDefect s β 0 N`, an equality of the two sides; with `κ ≥ 0` and a
comparison that is not negative the hypothesis `g ≥ -κ f` is implied by `g ≥ 0`; for `f = exp`
on the line and `κ = -1` the first statement reads `1 ≤ exp (-1) * exp 1`, an equality: the
factor `exp κ` cannot be made smaller.

THE FIELD IT WORKS TOWARDS: `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`, the first
hypothesis of `completeTheory_of_unboundedCold_and_sandwich` (the master assembly, piece 16),
FROM bridges of the levels in any form with a number for each; no theorem of the library
concludes a bound of the shift or of the curvature along the move.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.ChainsOfTheHierarchyByFactorsAndTheBridgeOfOneMoveFromItsShift4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D

noncomputable section

/-! ## Section 1. The comparison of the two ends from the first derivative -/

/-- A function whose derivative is at least `-κ` times the function on `(0, 1)`: its value at
`0` is at most `exp κ` times its value at `1`. -/
theorem le_exp_mul_of_rel_first_deriv {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) {κ : ℝ}
    (hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -κ * f t ≤ g t) : f 0 ≤ Real.exp κ * f 1 := by
  have hexp : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Real.exp (κ * τ)) (Real.exp (κ * t) * κ) t :=
    fun t ↦ (((hasDerivAt_id' t).const_mul κ).exp).congr_deriv (by ring)
  have hΨ : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ f τ * Real.exp (κ * τ))
      ((g t + κ * f t) * Real.exp (κ * t)) t := fun t ↦
    ((hf t).mul (hexp t)).congr_deriv (by ring)
  obtain ⟨c, hc01, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ f τ * Real.exp (κ * τ))
    (fun t : ℝ ↦ (g t + κ * f t) * Real.exp (κ * t)) zero_lt_one
    (fun t _ ↦ (hΨ t).continuousAt.continuousWithinAt) (fun t _ ↦ hΨ t)
  have hcd' : (g c + κ * f c) * Real.exp (κ * c) =
      (f 1 * Real.exp (κ * 1) - f 0 * Real.exp (κ * 0)) / (1 - 0) := hcd
  have e1 : f 1 * Real.exp (κ * 1) = f 1 * Real.exp κ := by rw [mul_one]
  have e0 : f 0 * Real.exp (κ * 0) = f 0 := by simp
  rw [e1, e0, sub_zero, div_one] at hcd'
  have hnn : 0 ≤ (g c + κ * f c) * Real.exp (κ * c) :=
    mul_nonneg (by linarith [hc c hc01]) (Real.exp_pos _).le
  rw [hcd'] at hnn
  linarith

/-! ## Section 2. The bridge of one move from its shift -/

/-- **The bridge of one move from its shift.** For a continuous class function `s`, `β ≥ 0`
and a side `N > 0`: if the shift along the move is at least `-κ` times the comparison along the
move on `(0, 1)`, the comparison of the fine boxes of the side `2N` is at most `exp κ` times
the comparison of the moved boxes of the side `N`. -/
theorem swapDefect4D_le_exp_mul_convLog_of_rel_moveShift (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] {κ : ℝ}
    (hκ : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -κ * moveDefect G s β N t ≤ moveShift G s β N t) :
    swapDefect4D G s β (2 * N) ≤ Real.exp κ * swapDefect4D G (convLog s (4 * β) 0) 1 N := by
  have h := le_exp_mul_of_rel_first_deriv (hasDerivAt_moveDefect G hs β N) hκ
  rw [moveDefect_zero G s hβ N, moveDefect_one G hs hsc β N] at h
  exact h

/-- **The bridge at one level of the hierarchy from the shift.** -/
theorem levelDefect_two_mul_le_exp_mul {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (k N : ℕ) [NeZero N]
    {κ : ℝ}
    (hκ : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -κ * moveDefect G (levelFun s β k) (levelSet β k) N t ≤
        moveShift G (levelFun s β k) (levelSet β k) N t) :
    levelDefect s β k (2 * N) ≤ Real.exp κ * levelDefect s β (k + 1) N := by
  have h := swapDefect4D_le_exp_mul_convLog_of_rel_moveShift G (continuous_levelFun hs β k)
    (levelFun_conj hsc β k) (levelSet_nonneg hβ k) N hκ
  unfold levelDefect
  rw [levelFun_succ, levelSet_succ]
  exact h

/-! ## Section 3. Cold chains by factors -/

/-- **A cold chain by factors at one setting.** A number `n` of zooms, a side `N > 0`, factors
`c k ≥ 0` and a number `δ ≥ 0` such that: at the levels `k < n` the comparison of the level `k`
on the box `2 · 2^(n-1-k) N` is at most `c k` times the comparison of the level `k + 1` on the
box `2^(n-1-k) N`; the comparison of the level `n` on the box `N` is at most `δ`; and the
product of the factors times `δ` is at most `1 / 80`. -/
def ColdFactorChainAt {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (β : ℝ) : Prop :=
  ∃ (c : ℕ → ℝ) (n N : ℕ) (δ : ℝ), 0 < N ∧ (∀ k, 0 ≤ c k) ∧
    (∀ k, k < n → levelDefect s β k (2 * (2 ^ (n - 1 - k) * N)) ≤
      c k * levelDefect s β (k + 1) (2 ^ (n - 1 - k) * N)) ∧
    0 ≤ δ ∧ levelDefect s β n N ≤ δ ∧ (∏ k ∈ Finset.range n, c k) * δ ≤ 1 / 80

/-- **A cold chain by factors gives a cold box.** -/
theorem coldCoupling_of_coldFactorChainAt {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} {β : ℝ} (h : ColdFactorChainAt s β) :
    ColdCoupling (swapDefect4D G s) β := by
  obtain ⟨c, n, N, δ, hN, hc, hbr, _, hcold, hbar⟩ := h
  have hch := chain_from_hierarchy_mul N n (fun k M ↦ levelDefect s β k M) c hc hbr
  have hP0 : 0 ≤ ∏ k ∈ Finset.range n, c k := Finset.prod_nonneg fun k _ ↦ hc k
  have hle : swapDefect4D G s β (2 ^ n * N) ≤ 1 / 80 := by
    rw [← levelDefect_zero s β (2 ^ n * N)]
    exact (hch.trans (mul_le_mul_of_nonneg_left hcold hP0)).trans hbar
  exact ⟨2 ^ n * N,
    Nat.pos_of_ne_zero (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'), hle⟩

/-- **Cold boxes at unbounded couplings from cold chains by factors.** -/
theorem unboundedCold_of_coldFactorChains {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (h : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ ColdFactorChainAt s β) :
    UnboundedCold (swapDefect4D G s) := by
  intro B
  obtain ⟨β, hB, hch⟩ := h B
  obtain ⟨N, hN, hle⟩ := coldCoupling_of_coldFactorChainAt hch
  exact ⟨β, hB, N, hN, hle⟩

/-- **A cold chain of bounds of the curvature is a cold chain by factors**, with the factors
`(cos (w k))⁻¹`. -/
theorem coldFactorChainAt_of_coldChainAt {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (h : ColdChainAt s β) :
    ColdFactorChainAt s β := by
  obtain ⟨w, n, N, S, δ, hN, hw0, hw1, hw, hS, hδ0, hcold, hbar⟩ := h
  have hw2 : ∀ k, w k < Real.pi / 2 := fun k ↦ by linarith [hw1 k, Real.pi_gt_three]
  have hc : ∀ k, 0 ≤ (Real.cos (w k))⁻¹ := fun k ↦
    inv_nonneg.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw0 k], hw2 k⟩).le
  have hbr : ∀ k, k < n → levelDefect s β k (2 * (2 ^ (n - 1 - k) * N)) ≤
      (Real.cos (w k))⁻¹ * levelDefect s β (k + 1) (2 ^ (n - 1 - k) * N) := by
    intro k hk
    have : NeZero (2 ^ (n - 1 - k) * N) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'⟩
    exact levelDefect_two_mul_le hs hsc hβ k (2 ^ (n - 1 - k) * N) (hw0 k) (hw2 k) (hw k hk)
  have hP1 : ∏ k ∈ Finset.range n, (Real.cos (w k))⁻¹ ≤ Real.exp S :=
    (prod_inv_cos_le_exp_sum hw0 hw1 n).trans (Real.exp_le_exp.mpr hS)
  exact ⟨fun k ↦ (Real.cos (w k))⁻¹, n, N, δ, hN, hc, hbr, hδ0, hcold,
    (mul_le_mul_of_nonneg_right hP1 hδ0).trans hbar⟩

/-- **A cold chain by factors from bounds of the shift.** With a bound of the shift along the
move by `-(κ k)` times the comparison along the move at the levels `k < n` on the boxes
`2^(n-1-k) N`, `∑ k < n, κ k ≤ S`, `0 ≤ δ`, the comparison of the level `n` on the box `N` at
most `δ` and `exp S * δ ≤ 1 / 80`: there is a cold chain by factors at `β`, with the factors
`exp (κ k)`. -/
theorem coldFactorChainAt_of_shift {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) {κ : ℕ → ℝ} (n : ℕ)
    {N : ℕ} (hN : 0 < N)
    (hκ : ∀ k, k < n → ∀ [NeZero (2 ^ (n - 1 - k) * N)], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(κ k) * moveDefect G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t ≤
        moveShift G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t) {S δ : ℝ}
    (hS : ∑ k ∈ Finset.range n, κ k ≤ S) (hδ0 : 0 ≤ δ)
    (hcold : levelDefect s β n N ≤ δ) (hbar : Real.exp S * δ ≤ 1 / 80) :
    ColdFactorChainAt s β := by
  have hbr : ∀ k, k < n → levelDefect s β k (2 * (2 ^ (n - 1 - k) * N)) ≤
      Real.exp (κ k) * levelDefect s β (k + 1) (2 ^ (n - 1 - k) * N) := by
    intro k hk
    have : NeZero (2 ^ (n - 1 - k) * N) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'⟩
    exact levelDefect_two_mul_le_exp_mul hs hsc hβ k (2 ^ (n - 1 - k) * N) (hκ k hk)
  have hP1 : ∏ k ∈ Finset.range n, Real.exp (κ k) ≤ Real.exp S := by
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr hS
  exact ⟨fun k ↦ Real.exp (κ k), n, N, δ, hN, fun k ↦ (Real.exp_pos _).le, hbr, hδ0, hcold,
    (mul_le_mul_of_nonneg_right hP1 hδ0).trans hbar⟩

/-- **The chain of monotone moves.** For a continuous class function `s`, `β ≥ 0` and a side
`N > 0`: if at every level `k < n` the shift along the move on the box `2^(n-1-k) N` is not
negative on `(0, 1)`, the comparison of the boxes of the side `2ⁿ N` for `s` at `β` is at most
the comparison of the level `n` on the box of the side `N`. -/
theorem swapDefect4D_le_levelDefect_of_monotone_moves {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) {N : ℕ}
    (hN : 0 < N)
    (hmono : ∀ k, k < n → ∀ [NeZero (2 ^ (n - 1 - k) * N)], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ moveShift G (levelFun s β k) (levelSet β k) (2 ^ (n - 1 - k) * N) t) :
    swapDefect4D G s β (2 ^ n * N) ≤ levelDefect s β n N := by
  have hbr : ∀ k, k < n → levelDefect s β k (2 * (2 ^ (n - 1 - k) * N)) ≤
      (1 : ℝ) * levelDefect s β (k + 1) (2 ^ (n - 1 - k) * N) := by
    intro k hk
    have : NeZero (2 ^ (n - 1 - k) * N) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hN.ne'⟩
    have h := levelDefect_two_mul_le_exp_mul hs hsc hβ k (2 ^ (n - 1 - k) * N) (κ := 0)
      (fun t ht ↦ by
        have h0 := hmono k hk t ht
        linarith)
    rwa [Real.exp_zero] at h
  have hch := chain_from_hierarchy_mul N n (fun k M ↦ levelDefect s β k M) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) hbr
  rw [Finset.prod_const_one, one_mul] at hch
  rw [← levelDefect_zero s β (2 ^ n * N)]
  exact hch

end

end Aperanton.ChainsOfTheHierarchyByFactorsAndTheBridgeOfOneMoveFromItsShift4D
