/-
  Aperanton.MatchedEndpointRecursionWithTwoBoundaryConditions4D
  The step form of the matched endpoint comparison (S1 and Task B3): a discrepancy that
  contracts going down the layers and a coupling gap that vanishes at the terminal layer and
  grows by a bounded factor going up, coupled linearly, are both exponentially small in the
  distance from the upper layer, with no bound on the ratio of the two bare couplings.
-/
import Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D

set_option linter.style.header false

/-!
# The two-boundary recursion of the matched endpoint comparison

Two blocking trajectories of depths `N ≥ K` with the same terminal coupling are compared on
their last `K` layers, indexed by the remaining layer `j = K, …, 0`. Their shape discrepancy `u`
contracts forward (down the layers), their coupling gap `l` vanishes at the terminal layer
`j = 0`, and the two are coupled linearly (Theorem 7.2 of OpenAI's *Sharp mass bounds for the
two-dimensional O(4) model*, 2026-09-23, whose step inequalities are (5.12)–(5.13)):

`u (j − 1) ≤ q u j + η l j + f j`,  `l j ≤ a l (j − 1) + a C u j + a f j`,  `l 0 = 0`,

with `f j ≤ F ρ^{K − j}`, `0 ≤ q < ρ`, `a ρ < 1`. This module proves, with the weights `ρ^{K − j}`:

* the downward half (`shape_bound_of_coupling_bound`): a weighted bound `W` on the gap gives
  `u j ≤ (u K + (η W + F)/(ρ − q)) ρ^{K − j}`;
* the upward half (`coupling_bound_of_shape_bound`): a weighted bound `U` on the shape gives
  `l j ≤ a (C U + F)/(1 − a ρ) · ρ^{K − j}`;
* THE TWO-BOUNDARY BOUND (`matched_endpoint_bound`): when `2 η a C ≤ (1 − a ρ)(ρ − q)`,
  `u j ≤ shapeConst · ρ^{K − j}` and `(1 − a ρ) l j ≤ a (C · shapeConst + F) ρ^{K − j}` at every
  `j ≤ K`, where `shapeConst = 2 (u K + F/(ρ − q) + η a F/((1 − a ρ)(ρ − q)))`. The two weighted
  maxima close as a fixed point; nothing bounds the ratio of the two bare couplings.
-/

set_option autoImplicit false

namespace Aperanton.MatchedEndpointRecursionWithTwoBoundaryConditions4D

open Finset

/-- The constant of the two-boundary bound on the shape discrepancy. -/
noncomputable def shapeConst (uK q a η ρ F : ℝ) : ℝ :=
  2 * (uK + F / (ρ - q) + η * a * F / ((1 - a * ρ) * (ρ - q)))

/-- The downward half: a weighted bound `W` on the coupling gap gives
`u (K − m) ≤ (u K + (η W + F)/(ρ − q)) ρ^m` for `m ≤ K`. -/
theorem shape_bound_of_coupling_bound {K : ℕ} {u l f : ℕ → ℝ} {q η ρ F W : ℝ}
    (hρ : 0 < ρ) (hqρ : q < ρ) (hq : 0 ≤ q) (huK : 0 ≤ u K) (hη : 0 ≤ η) (hW : 0 ≤ W)
    (hF : 0 ≤ F) (hl : ∀ j, j ≤ K → l j ≤ W * ρ ^ (K - j))
    (hf : ∀ j, 1 ≤ j → j ≤ K → f j ≤ F * ρ ^ (K - j))
    (hu : ∀ j, 1 ≤ j → j ≤ K → u (j - 1) ≤ q * u j + η * l j + f j) :
    ∀ m, m ≤ K → u (K - m) ≤ (u K + (η * W + F) / (ρ - q)) * ρ ^ m := by
  have hD : 0 < ρ - q := by linarith
  have hT0 : 0 ≤ (η * W + F) / (ρ - q) := div_nonneg (by positivity) hD.le
  have hTdef : (ρ - q) * ((η * W + F) / (ρ - q)) = η * W + F := by
    field_simp
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, mul_one]
    linarith
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have hj1 : 1 ≤ K - m := by omega
    have hjK : K - m ≤ K := by omega
    have hjm : K - m - 1 = K - (m + 1) := by omega
    have hKj : K - (K - m) = m := by omega
    have hstep := hu (K - m) hj1 hjK
    have hlj := hl (K - m) hjK
    have hfj := hf (K - m) hj1 hjK
    rw [hKj] at hlj hfj
    rw [hjm] at hstep
    have hρm : 0 ≤ ρ ^ m := pow_nonneg hρ.le m
    set T := (η * W + F) / (ρ - q) with hT
    have hkey : q * (u K + T) + η * W + F ≤ ρ * (u K + T) := by
      have h1 : 0 ≤ (ρ - q) * u K := mul_nonneg hD.le huK
      nlinarith [hTdef]
    calc u (K - (m + 1)) ≤ q * u (K - m) + η * l (K - m) + f (K - m) := hstep
      _ ≤ q * ((u K + T) * ρ ^ m) + η * (W * ρ ^ m) + F * ρ ^ m :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h hq)
            (mul_le_mul_of_nonneg_left hlj hη)) hfj
      _ = (q * (u K + T) + η * W + F) * ρ ^ m := by ring
      _ ≤ (ρ * (u K + T)) * ρ ^ m := mul_le_mul_of_nonneg_right hkey hρm
      _ = (u K + T) * ρ ^ (m + 1) := by ring

/-- The upward half: a weighted bound `U` on the shape discrepancy gives
`l j ≤ a (C U + F)/(1 − a ρ) · ρ^{K − j}` for `j ≤ K`. -/
theorem coupling_bound_of_shape_bound {K : ℕ} {u l f : ℕ → ℝ} {a C ρ F U : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (haρ : a * ρ < 1) (hC : 0 ≤ C) (hU : 0 ≤ U) (hF : 0 ≤ F)
    (hl00 : l 0 = 0) (hu : ∀ j, j ≤ K → u j ≤ U * ρ ^ (K - j))
    (hf : ∀ j, 1 ≤ j → j ≤ K → f j ≤ F * ρ ^ (K - j))
    (hl : ∀ j, 1 ≤ j → j ≤ K → l j ≤ a * l (j - 1) + a * C * u j + a * f j) :
    ∀ j, j ≤ K → l j ≤ a * (C * U + F) / (1 - a * ρ) * ρ ^ (K - j) := by
  have hD : 0 < 1 - a * ρ := by linarith
  have hS0 : 0 ≤ a * (C * U + F) / (1 - a * ρ) := div_nonneg (by positivity) hD.le
  have hSdef : (1 - a * ρ) * (a * (C * U + F) / (1 - a * ρ)) = a * (C * U + F) := by
    field_simp
  intro j
  induction j with
  | zero =>
    intro _
    rw [hl00]
    exact mul_nonneg hS0 (pow_nonneg hρ.le _)
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have hstep := hl (j + 1) (by omega) hj
    rw [Nat.add_sub_cancel] at hstep
    have huj := hu (j + 1) hj
    have hfj := hf (j + 1) (by omega) hj
    have hKj : K - j = K - (j + 1) + 1 := by omega
    rw [hKj, pow_succ] at h
    set S := a * (C * U + F) / (1 - a * ρ) with hS
    set r := ρ ^ (K - (j + 1)) with hr
    have hr0 : 0 ≤ r := pow_nonneg hρ.le _
    have h1 := mul_le_mul_of_nonneg_left h ha
    have h2 := mul_le_mul_of_nonneg_left huj (mul_nonneg ha hC)
    have h3 := mul_le_mul_of_nonneg_left hfj ha
    calc l (j + 1) ≤ a * l j + a * C * u (j + 1) + a * f (j + 1) := hstep
      _ ≤ a * (S * (r * ρ)) + a * C * (U * r) + a * (F * r) := by linarith
      _ = (a * ρ * S + a * (C * U + F)) * r := by ring
      _ = S * r := by rw [← hSdef]; ring

/-- **The two-boundary bound of the matched endpoint comparison.** With the step inequalities of a
forward-contracting shape discrepancy `u` and a coupling gap `l` vanishing at the terminal layer,
`f j ≤ F ρ^{K − j}`, `0 ≤ q < ρ`, `a ρ < 1` and `2 η a C ≤ (1 − a ρ)(ρ − q)`: at every `j ≤ K`,
`u j ≤ shapeConst · ρ^{K − j}` and `(1 − a ρ) l j ≤ a (C · shapeConst + F) · ρ^{K − j}`. -/
theorem matched_endpoint_bound {K : ℕ} {u l f : ℕ → ℝ} {q a C η ρ F : ℝ}
    (hρ : 0 < ρ) (hqρ : q < ρ) (hq : 0 ≤ q) (ha : 0 ≤ a) (haρ : a * ρ < 1) (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hF : 0 ≤ F) (hu0 : ∀ j, 0 ≤ u j) (hl0 : ∀ j, 0 ≤ l j) (hl00 : l 0 = 0)
    (hf : ∀ j, 1 ≤ j → j ≤ K → f j ≤ F * ρ ^ (K - j))
    (hu : ∀ j, 1 ≤ j → j ≤ K → u (j - 1) ≤ q * u j + η * l j + f j)
    (hl : ∀ j, 1 ≤ j → j ≤ K → l j ≤ a * l (j - 1) + a * C * u j + a * f j)
    (hsmall : 2 * (η * (a * C)) ≤ (1 - a * ρ) * (ρ - q)) :
    ∀ j, j ≤ K → u j ≤ shapeConst (u K) q a η ρ F * ρ ^ (K - j) ∧
      (1 - a * ρ) * l j ≤ a * (C * shapeConst (u K) q a η ρ F + F) * ρ ^ (K - j) := by
  have hD₁ : 0 < ρ - q := by linarith
  have hD₂ : 0 < 1 - a * ρ := by linarith
  have hwpos : ∀ j, 0 < ρ ^ (K - j) := fun j => pow_pos hρ _
  have hne : (range (K + 1)).Nonempty := ⟨K, mem_range.mpr (Nat.lt_succ_self K)⟩
  set Us := (range (K + 1)).sup' hne (fun j => u j / ρ ^ (K - j)) with hUs
  set Ws := (range (K + 1)).sup' hne (fun j => l j / ρ ^ (K - j)) with hWs
  have huU : ∀ j, j ≤ K → u j ≤ Us * ρ ^ (K - j) := by
    intro j hj
    have h := le_sup' (fun j => u j / ρ ^ (K - j)) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (div_le_iff₀ (hwpos j)).mp h
  have hlW : ∀ j, j ≤ K → l j ≤ Ws * ρ ^ (K - j) := by
    intro j hj
    have h := le_sup' (fun j => l j / ρ ^ (K - j)) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (div_le_iff₀ (hwpos j)).mp h
  have hUs0 : 0 ≤ Us := by
    have h := le_sup' (fun j => u j / ρ ^ (K - j)) (mem_range.mpr (Nat.lt_succ_self K))
    exact le_trans (div_nonneg (hu0 K) (hwpos K).le) h
  have hWs0 : 0 ≤ Ws := by
    have h := le_sup' (fun j => l j / ρ ^ (K - j)) (mem_range.mpr (Nat.lt_succ_self K))
    exact le_trans (div_nonneg (hl0 K) (hwpos K).le) h
  -- the upward half at `Us` bounds `Ws`
  have hcb := coupling_bound_of_shape_bound hρ ha haρ hC hUs0 hF hl00 huU hf hl
  have hWsle : Ws ≤ a * (C * Us + F) / (1 - a * ρ) := by
    refine sup'_le hne _ (fun j hj => ?_)
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact (div_le_iff₀ (hwpos j)).mpr (hcb j hjK)
  -- the downward half at `Ws` bounds `Us`
  have hsb := shape_bound_of_coupling_bound hρ hqρ hq (hu0 K) hη hWs0 hF hlW hf hu
  have hUsle : Us ≤ u K + (η * Ws + F) / (ρ - q) := by
    refine sup'_le hne _ (fun j hj => ?_)
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h := hsb (K - j) (by omega)
    rw [show K - (K - j) = j by omega] at h
    exact (div_le_iff₀ (hwpos j)).mpr h
  -- the fixed point
  have e1 : Ws * (1 - a * ρ) ≤ a * (C * Us + F) := (le_div_iff₀ hD₂).mp hWsle
  have e2 : (Us - u K) * (ρ - q) ≤ η * Ws + F :=
    (le_div_iff₀ hD₁).mp (by linarith)
  have p1 := mul_le_mul_of_nonneg_right e2 hD₂.le
  have p2 := mul_le_mul_of_nonneg_left e1 hη
  have p3 := mul_le_mul_of_nonneg_right hsmall hUs0
  have key : Us * ((1 - a * ρ) * (ρ - q)) ≤
      2 * ((1 - a * ρ) * (ρ - q) * u K + η * a * F + (1 - a * ρ) * F) := by
    nlinarith
  have hsc : shapeConst (u K) q a η ρ F * ((1 - a * ρ) * (ρ - q)) =
      2 * ((1 - a * ρ) * (ρ - q) * u K + η * a * F + (1 - a * ρ) * F) := by
    unfold shapeConst
    have h1 : ρ - q ≠ 0 := hD₁.ne'
    have h2 : 1 - a * ρ ≠ 0 := hD₂.ne'
    have e3 : F / (ρ - q) * ((1 - a * ρ) * (ρ - q)) = F * (1 - a * ρ) := by
      rw [mul_comm (1 - a * ρ) (ρ - q), ← mul_assoc, div_mul_cancel₀ _ h1]
    have e4 : η * a * F / ((1 - a * ρ) * (ρ - q)) * ((1 - a * ρ) * (ρ - q)) = η * a * F :=
      div_mul_cancel₀ _ (mul_ne_zero h2 h1)
    calc 2 * (u K + F / (ρ - q) + η * a * F / ((1 - a * ρ) * (ρ - q))) *
          ((1 - a * ρ) * (ρ - q))
        = 2 * (u K * ((1 - a * ρ) * (ρ - q)) + F / (ρ - q) * ((1 - a * ρ) * (ρ - q)) +
            η * a * F / ((1 - a * ρ) * (ρ - q)) * ((1 - a * ρ) * (ρ - q))) := by ring
      _ = 2 * ((1 - a * ρ) * (ρ - q) * u K + η * a * F + (1 - a * ρ) * F) := by
          rw [e3, e4]; ring
  have hUsc : Us ≤ shapeConst (u K) q a η ρ F := by
    have hP : 0 < (1 - a * ρ) * (ρ - q) := mul_pos hD₂ hD₁
    rw [← hsc] at key
    exact le_of_mul_le_mul_right key hP
  intro j hj
  have hw0 := (hwpos j).le
  refine ⟨le_trans (huU j hj) (mul_le_mul_of_nonneg_right hUsc hw0), ?_⟩
  have hlj := hcb j hj
  have hSdef : (1 - a * ρ) * (a * (C * Us + F) / (1 - a * ρ)) = a * (C * Us + F) := by
    field_simp
  calc (1 - a * ρ) * l j ≤ (1 - a * ρ) * (a * (C * Us + F) / (1 - a * ρ) * ρ ^ (K - j)) :=
        mul_le_mul_of_nonneg_left hlj hD₂.le
    _ = a * (C * Us + F) * ρ ^ (K - j) := by rw [← mul_assoc, hSdef]
    _ ≤ a * (C * shapeConst (u K) q a η ρ F + F) * ρ ^ (K - j) := by
        apply mul_le_mul_of_nonneg_right _ hw0
        apply mul_le_mul_of_nonneg_left _ ha
        nlinarith [mul_le_mul_of_nonneg_left hUsc hC]

end Aperanton.MatchedEndpointRecursionWithTwoBoundaryConditions4D
