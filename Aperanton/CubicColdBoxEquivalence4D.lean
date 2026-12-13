/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxCriterion4D
import Aperanton.SwapDefectChain

/-!
# Converse of the cubic cold-box bound and two-sided equivalence with `swapDefect4D`
(`Aperanton.CubicColdBoxEquivalence4D`)

Certifies in Lean 4 the converse staircase bound and three-doubling cold-cube transfer argued in
the slope page (Section 146) and the reading log of 2026-11-22 (Sections 34.3 and 36.2, `W = 0` on
classical reflection/transfer-matrix positivity).

## What this file proves

* **`CCE1` (`shifted_cubic_le_sharp_sum`, `shifted_cubic_le_140_sq`):**
  For any symmetric box function `g : Box 4 → ℝ` with non-negative box defects and `B_sharp`
  single-axis doubling below `Real.log 2`, if `A := boxDefect g 3 (box4 1 1 1 0) ≤ 1 / 80`, then
  `16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) ≤
    8 * B_sharp A + 4 * F_2d_sharp A + 2 * F_3d_sharp A + F_4d_sharp A ≤ 140 * A ^ 2`.
* **`CCE2` (`cubicDefect_two_mul_le_140_swapDefect_sq`, `cubicDefect_two_mul_le_140_sq`):**
  For every compact group `G`, continuous unitary representation `R`, coupling `β ≥ 0`, and side
  `M > 0`, `swapDefect4D G (charPlaq G R) β M ≤ 1 / 80` implies
  `cubicDefect G R β (2 * M) ≤ 140 * (swapDefect4D G (charPlaq G R) β M) ^ 2`, and hence
  `cubicDefect G R β M ≤ 1 / 80` implies
  `cubicDefect G R β (2 * M) ≤ 140 * (cubicDefect G R β M) ^ 2`.
* **`CCE3` (`cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar`):**
  If `swapDefect4D G (charPlaq G R) β N ≤ 1 / 80` (`β ≥ 0`, `N > 0`), three side doublings yield a
  cold pair of cubes `(8 * N)^4` and `(16 * N)^4`:
  `cubicDefect G R β (8 * N) ≤ 1 / 120` (and in particular `≤ 1 / 80`).
* **`CCE4` (`unboundedCold_cubicDefect_iff_swapDefect4D`):**
  `UnboundedCold (cubicDefect G R) ↔ UnboundedCold (swapDefect4D G (charPlaq G R))`.

## What this file does not prove

* Proves an equivalence and quadratic step bound between two finite-volume partition-function
  quantities at one coupling; proves NO cold box at any coupling.
* Holds for every compact group and continuous unitary representation (`Circle` included), so it
  does not separate confining non-abelian gauge theories from abelian massless phases.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CubicColdBoxEquivalence4D

open SwapDefectSpine (Box bump dec boxDefect SymBox boxDefect_perm box4 B_sharp B_sharp_nonneg
  B_sharp_mono F_4d_sharp lemma_2_mixed_upper lemma_3_second_order_sharp seven_step_4d_bound)
open SwapDefectChain (q2_2d F_2d_sharp q1_3d F_3d_sharp q0_4d bar_4d_sharp
  F_2d_sharp_le_sq F_3d_sharp_le_sq F_4d_sharp_le_sq)
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.CubicColdBoxCriterion4D

noncomputable section

/-! ## Section 1 (`CCE1`): Shifted Staircase Bound `16 g(1,1,1,1) - g(2,2,2,2) ≤ 140 A^2` -/

/-- Shifted staircase identity from `(1,1,1,1)` to `(2,2,2,2)` for any `g : Box 4 → ℝ`. -/
theorem shifted_cubic_eq_sum_boxDefect (g : Box 4 → ℝ) :
    16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) =
      8 * boxDefect g 0 (box4 1 1 1 1) + 4 * boxDefect g 1 (box4 2 1 1 1) +
        2 * boxDefect g 2 (box4 2 2 1 1) + boxDefect g 3 (box4 2 2 2 1) := by
  have hb0 : bump (box4 1 1 1 1) 0 1 = box4 2 1 1 1 := by ext μ; fin_cases μ <;> rfl
  have hb1 : bump (box4 2 1 1 1) 1 1 = box4 2 2 1 1 := by ext μ; fin_cases μ <;> rfl
  have hb2 : bump (box4 2 2 1 1) 2 1 = box4 2 2 2 1 := by ext μ; fin_cases μ <;> rfl
  have hb3 : bump (box4 2 2 2 1) 3 1 = box4 2 2 2 2 := by ext μ; fin_cases μ <;> rfl
  unfold boxDefect
  rw [hb0, hb1, hb2, hb3]
  ring

/-- **CCE1a (`shifted_cubic_le_sharp_sum`):**
    Under `SymBox g`, non-negative box defects, `B_sharp` doubling up to `Real.log 2`, and
    `q0_4d (boxDefect g 3 (box4 1 1 1 0)) ≤ Real.log 2`, the shifted cubic combination obeys
    `16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) ≤
      8 * B_sharp A + 4 * F_2d_sharp A + 2 * F_3d_sharp A + F_4d_sharp A`. -/
theorem shifted_cubic_le_sharp_sum (g : Box 4 → ℝ) (hsym : SymBox g)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hq0_lt : q0_4d (boxDefect g 3 (box4 1 1 1 0)) ≤ Real.log 2) :
    let A := boxDefect g 3 (box4 1 1 1 0)
    16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) ≤
      8 * B_sharp A + 4 * F_2d_sharp A + 2 * F_3d_sharp A + F_4d_sharp A := by
  set A := boxDefect g 3 (box4 1 1 1 0)
  set u := B_sharp A
  set q2 := q2_2d A
  set c1 := F_2d_sharp A
  set q1 := q1_3d A
  set c2 := F_3d_sharp A
  set q0 := q0_4d A
  have hA0 : 0 ≤ A := hpos 3 (box4 1 1 1 0)
  have hu0 : 0 ≤ u := B_sharp_nonneg A
  have hq2_0 : 0 ≤ q2 := by change 0 ≤ 2 * A + u; linarith
  have hc1_0 : 0 ≤ c1 := by
    change 0 ≤ 2 * u + B_sharp q2; linarith [B_sharp_nonneg q2]
  have hq1_0 : 0 ≤ q1 := by change 0 ≤ 2 * q2 + c1; linarith
  have hc2_0 : 0 ≤ c2 := by
    change 0 ≤ 2 * c1 + B_sharp q1; linarith [B_sharp_nonneg q1]
  have hq1_le : q1 ≤ q0 := by change q1 ≤ 2 * q1 + c2; linarith
  have hq2_le : q2 ≤ q1 := by change q2 ≤ 2 * q2 + c1; linarith
  have hA_le : A ≤ q2 := by change A ≤ 2 * A + u; linarith
  have hq1_lt : q1 ≤ Real.log 2 := hq1_le.trans hq0_lt
  have hq2_lt : q2 ≤ Real.log 2 := hq2_le.trans hq1_lt
  have hA_lt : A ≤ Real.log 2 := hA_le.trans hq2_lt
  -- Line 1 & symmetry `0 ↔ 3` on `(1,1,1,1)`
  have hb1 : bump (box4 1 1 1 0) 3 1 = box4 1 1 1 1 := by ext i; fin_cases i <;> rfl
  have hL1 : boxDefect g 3 (box4 1 1 1 1) ≤ u := by rw [← hb1]; exact hdoub 3 _ hA_lt
  have hsw03_a : (box4 1 1 1 1) ∘ Equiv.swap (0 : Fin 4) 3 = box4 1 1 1 1 := by
    ext i; fin_cases i <;> rfl
  have hsym03_a : boxDefect g 0 (box4 1 1 1 1) = boxDefect g 3 (box4 1 1 1 1) := by
    simpa [hsw03_a] using boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0 (box4 1 1 1 1)
  -- Line 2: `D^3(2,1,1,0) ≤ q2`
  have hb2 : bump (box4 1 1 1 0) 0 1 = box4 2 1 1 0 := by ext i; fin_cases i <;> rfl
  have hL2 : boxDefect g 3 (box4 2 1 1 0) ≤ q2 := by
    have hl := lemma_2_mixed_upper g (box4 1 1 1 0) (by decide : (0 : Fin 4) ≠ 3) (hpos 0 _)
    rw [hb2, hb1, hsym03_a] at hl
    change boxDefect g 3 (box4 2 1 1 0) ≤ 2 * A + u
    linarith
  -- Line 3 & symmetry `1 ↔ 3` on `(2,1,1,1)`
  have hb3 : bump (box4 1 1 1 1) 0 1 = box4 2 1 1 1 := by ext i; fin_cases i <;> rfl
  have hdec3 : dec (bump (box4 1 1 1 1) 3 1) 0 = box4 0 1 1 2 := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw03_b : (box4 2 1 1 0) ∘ Equiv.swap (0 : Fin 4) 3 = box4 0 1 1 2 := by
    ext i; fin_cases i <;> rfl
  have hsym03_b : boxDefect g 0 (box4 0 1 1 2) = boxDefect g 3 (box4 2 1 1 0) := by
    simpa [hsw03_b] using boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0 (box4 2 1 1 0)
  have hL3 : boxDefect g 3 (box4 2 1 1 1) ≤ c1 := by
    have hd_arg : boxDefect g 0 (dec (bump (box4 1 1 1 1) 3 1) 0) ≤ Real.log 2 := by
      rw [hdec3, hsym03_b]; exact hL2.trans hq2_lt
    have hl := lemma_3_second_order_sharp g (box4 1 1 1 1)
      (by decide : (0 : Fin 4) ≠ 3) (by simp [box4]) (hpos 0 _) (hdoub 0 _ hd_arg)
    rw [hb3, hdec3, hsym03_b] at hl
    have hbm := B_sharp_mono (hpos 3 _) hL2 hq2_lt
    change boxDefect g 3 (box4 2 1 1 1) ≤ 2 * u + B_sharp q2
    linarith
  have hsw13_a : (box4 2 1 1 1) ∘ Equiv.swap (1 : Fin 4) 3 = box4 2 1 1 1 := by
    ext i; fin_cases i <;> rfl
  have hsym13_a : boxDefect g 1 (box4 2 1 1 1) = boxDefect g 3 (box4 2 1 1 1) := by
    simpa [hsw13_a] using boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1 (box4 2 1 1 1)
  -- Line 4: `D^3(2,2,1,0) ≤ q1`
  have hb4 : bump (box4 2 1 1 0) 1 1 = box4 2 2 1 0 := by ext i; fin_cases i <;> rfl
  have hb4' : bump (box4 2 1 1 0) 3 1 = box4 2 1 1 1 := by ext i; fin_cases i <;> rfl
  have hL4 : boxDefect g 3 (box4 2 2 1 0) ≤ q1 := by
    have hl := lemma_2_mixed_upper g (box4 2 1 1 0) (by decide : (1 : Fin 4) ≠ 3) (hpos 1 _)
    rw [hb4, hb4', hsym13_a] at hl
    change boxDefect g 3 (box4 2 2 1 0) ≤ 2 * q2 + c1
    linarith
  -- Line 5 & symmetry `2 ↔ 3` on `(2,2,1,1)`
  have hb5 : bump (box4 2 1 1 1) 1 1 = box4 2 2 1 1 := by ext i; fin_cases i <;> rfl
  have hdec5 : dec (bump (box4 2 1 1 1) 3 1) 1 = box4 2 0 1 2 := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw13_b : (box4 2 2 1 0) ∘ Equiv.swap (1 : Fin 4) 3 = box4 2 0 1 2 := by
    ext i; fin_cases i <;> rfl
  have hsym13_b : boxDefect g 1 (box4 2 0 1 2) = boxDefect g 3 (box4 2 2 1 0) := by
    simpa [hsw13_b] using boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1 (box4 2 2 1 0)
  have hL5 : boxDefect g 3 (box4 2 2 1 1) ≤ c2 := by
    have hd_arg : boxDefect g 1 (dec (bump (box4 2 1 1 1) 3 1) 1) ≤ Real.log 2 := by
      rw [hdec5, hsym13_b]; exact hL4.trans hq1_lt
    have hl := lemma_3_second_order_sharp g (box4 2 1 1 1)
      (by decide : (1 : Fin 4) ≠ 3) (by simp [box4]) (hpos 1 _) (hdoub 1 _ hd_arg)
    rw [hb5, hdec5, hsym13_b] at hl
    have hbm := B_sharp_mono (hpos 3 _) hL4 hq1_lt
    change boxDefect g 3 (box4 2 2 1 1) ≤ 2 * c1 + B_sharp q1
    linarith
  have hsw23_a : (box4 2 2 1 1) ∘ Equiv.swap (2 : Fin 4) 3 = box4 2 2 1 1 := by
    ext i; fin_cases i <;> rfl
  have hsym23_a : boxDefect g 2 (box4 2 2 1 1) = boxDefect g 3 (box4 2 2 1 1) := by
    simpa [hsw23_a] using boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2 (box4 2 2 1 1)
  -- Line 7: `D^3(2,2,2,1) ≤ F_4d_sharp A` via `seven_step_4d_bound` at `k = 0`
  have hL7 : boxDefect g 3 (box4 2 2 2 1) ≤ F_4d_sharp A :=
    seven_step_4d_bound g hsym 0 hpos hdoub hq0_lt
  rw [shifted_cubic_eq_sum_boxDefect g, hsym03_a, hsym13_a, hsym23_a]
  linarith

private lemma q0_4d_mono_le_bar {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 80) :
    q0_4d A ≤ Real.log 2 := by
  have hb := bar_4d_sharp
  have hq2_bar_ge : (1 / 80 : ℝ) ≤ q2_2d (1 / 80) := by
    change (1 / 80 : ℝ) ≤ 2 * (1 / 80) + B_sharp (1 / 80)
    linarith [B_sharp_nonneg (1 / 80)]
  have hc1_bar_nn : 0 ≤ F_2d_sharp (1 / 80) := by
    change 0 ≤ 2 * B_sharp (1 / 80) + B_sharp (q2_2d (1 / 80))
    linarith [B_sharp_nonneg (1 / 80), B_sharp_nonneg (q2_2d (1 / 80))]
  have hq1_bar_ge : q2_2d (1 / 80) ≤ q1_3d (1 / 80) := by
    change q2_2d (1 / 80) ≤ 2 * q2_2d (1 / 80) + F_2d_sharp (1 / 80)
    linarith
  have hc2_bar_nn : 0 ≤ F_3d_sharp (1 / 80) := by
    change 0 ≤ 2 * F_2d_sharp (1 / 80) + B_sharp (q1_3d (1 / 80))
    linarith [B_sharp_nonneg (q1_3d (1 / 80))]
  have hq0_bar_ge : q1_3d (1 / 80) ≤ q0_4d (1 / 80) := by
    change q1_3d (1 / 80) ≤ 2 * q1_3d (1 / 80) + F_3d_sharp (1 / 80)
    linarith
  have hq2_bar_le : q2_2d (1 / 80) ≤ q0_4d (1 / 80) := hq1_bar_ge.trans hq0_bar_ge
  have hlog2 : (1 / 80 : ℝ) ≤ Real.log 2 := (hq2_bar_ge.trans hq2_bar_le).trans hb.2.1.le
  have hu : B_sharp A ≤ B_sharp (1 / 80) := B_sharp_mono hA0 hA hlog2
  have hq2 : q2_2d A ≤ q2_2d (1 / 80) := by unfold q2_2d; linarith
  have hq2_nn : 0 ≤ q2_2d A := by unfold q2_2d; linarith [B_sharp_nonneg A]
  have hbq2 : B_sharp (q2_2d A) ≤ B_sharp (q2_2d (1 / 80)) :=
    B_sharp_mono hq2_nn hq2 (hq2_bar_le.trans hb.2.1.le)
  have hc1 : F_2d_sharp A ≤ F_2d_sharp (1 / 80) := by unfold F_2d_sharp; linarith
  have hq1 : q1_3d A ≤ q1_3d (1 / 80) := by unfold q1_3d; linarith
  have hq1_nn : 0 ≤ q1_3d A := by
    have hc1_nn : 0 ≤ F_2d_sharp A := by
      change 0 ≤ 2 * B_sharp A + B_sharp (q2_2d A)
      linarith [B_sharp_nonneg A, B_sharp_nonneg (q2_2d A)]
    change 0 ≤ 2 * q2_2d A + F_2d_sharp A; linarith
  have hbq1 : B_sharp (q1_3d A) ≤ B_sharp (q1_3d (1 / 80)) :=
    B_sharp_mono hq1_nn hq1 (hq0_bar_ge.trans hb.2.1.le)
  have hc2 : F_3d_sharp A ≤ F_3d_sharp (1 / 80) := by unfold F_3d_sharp; linarith
  have hq0 : q0_4d A ≤ q0_4d (1 / 80) := by unfold q0_4d; linarith
  exact hq0.trans hb.2.1.le

/-- **CCE1b (`shifted_cubic_le_140_sq`):**
    Under the hypotheses of `CCE1a`, `boxDefect g 3 (box4 1 1 1 0) ≤ 1 / 80` implies
    `16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) ≤ 140 * (boxDefect g 3 (box4 1 1 1 0)) ^ 2`. -/
theorem shifted_cubic_le_140_sq (g : Box 4 → ℝ) (hsym : SymBox g)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hA : boxDefect g 3 (box4 1 1 1 0) ≤ 1 / 80) :
    16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) ≤
      140 * (boxDefect g 3 (box4 1 1 1 0)) ^ 2 := by
  set A := boxDefect g 3 (box4 1 1 1 0)
  have hA0 : 0 ≤ A := hpos 3 _
  have hsum := shifted_cubic_le_sharp_sum g hsym hpos hdoub (q0_4d_mono_le_bar hA0 hA)
  have hc1_sq : F_2d_sharp A ≤ (460 / 100) * A ^ 2 :=
    F_2d_sharp_le_sq hA0 (hA.trans (by norm_num))
  have hc2_sq : F_3d_sharp A ≤ (1749 / 100) * A ^ 2 :=
    F_3d_sharp_le_sq hA0 (hA.trans (by norm_num))
  have hf4_sq : F_4d_sharp A ≤ 68 * A ^ 2 := F_4d_sharp_le_sq hA0 hA
  have h2u_le : 2 * B_sharp A ≤ F_2d_sharp A := by
    unfold F_2d_sharp; linarith [B_sharp_nonneg (q2_2d A)]
  linarith [sq_nonneg A]

/-! ## Section 2 (`CCE2`–`CCE4`): Wilson `cubicDefect` Converse and Two-Sided Equivalence -/

/-- **CCE2a (`cubicDefect_two_mul_le_140_swapDefect_sq`):**
    At `β ≥ 0` and `M > 0`, `swapDefect4D G (charPlaq G R) β M ≤ 1 / 80` implies
    `cubicDefect G R β (2 * M) ≤ 140 * (swapDefect4D G (charPlaq G R) β M) ^ 2`. -/
theorem cubicDefect_two_mul_le_140_swapDefect_sq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M)
    (hbar : swapDefect4D G (charPlaq G R) β M ≤ 1 / 80) :
    cubicDefect G R β (2 * M) ≤ 140 * (swapDefect4D G (charPlaq G R) β M) ^ 2 := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2M : 0 < 2 * M := Nat.mul_pos two_pos hM
  have : NeZero (2 * M) := ⟨h2M.ne'⟩
  have h4M : 0 < 2 * (2 * M) := Nat.mul_pos two_pos h2M
  have : NeZero (2 * (2 * M)) := ⟨h4M.ne'⟩
  have hdoub : ∀ (i : Fin 4) (b : Box 4),
      boxDefect (logZBox G R β M) i b ≤ Real.log 2 →
        boxDefect (logZBox G R β M) i (bump b i 1) ≤
          B_sharp (boxDefect (logZBox G R β M) i b) := by
    intro i b hle_log
    have htrans_eq : transverseOf M (bump b i 1) i = transverseOf M b i := by
      ext a
      have hne_i : (Equiv.swap (0 : Fin 4) i) (Fin.succ a) ≠ i := by
        intro heq
        have h0 : Fin.succ a = 0 := (Equiv.swap (0 : Fin 4) i).injective
          (heq.trans (Equiv.swap_apply_left (0 : Fin 4) i).symm)
        exact Fin.succ_ne_zero a h0
      simp [transverseOf, sideOf, bump, hne_i]
    have hL_eq : sideOf M (bump b i 1) i = 2 * sideOf M b i := by
      simp only [sideOf, bump, Function.update_self, pow_add, pow_one]; ring
    rw [boxDefect_logZBox_eq_exactAxis0Defect G R β M i b] at hle_log ⊢
    rw [boxDefect_logZBox_eq_exactAxis0Defect G R β M i (bump b i 1),
      exactAxis0Defect_congr G R β hL_eq htrans_eq]
    exact (exactAxis0Defect_bounds G R hβ (sideOf M b i)
      (Nat.pos_of_ne_zero (NeZero.ne (sideOf M b i))) (transverseOf M b i)).2 hle_log
  have hcub_eq : cubicDefect G R β (2 * M) =
      16 * logZBox G R β M (box4 1 1 1 1) - logZBox G R β M (box4 2 2 2 2) := by
    unfold cubicDefect
    simp only [h2M, ↓reduceDIte]
    unfold logZBox
    have hc1 : cube4 (2 * M) = sideOf M (box4 1 1 1 1) := by
      ext μ; fin_cases μ <;> simp [cube4, sideOf, box4]
    have hc2 : cube4 (2 * (2 * M)) = sideOf M (box4 2 2 2 2) := by
      ext μ; fin_cases μ <;> (simp [cube4, sideOf, box4]; ring)
    rw [wilsonPartition4D_congr_sides G hc1, wilsonPartition4D_congr_sides G hc2]
  have hA_eq := swapDefect4D_eq_boxDefect_logZBox G R hβ M
  rw [hcub_eq, hA_eq]
  rw [hA_eq] at hbar
  exact shifted_cubic_le_140_sq (logZBox G R β M)
    (logZBox_symBox G R β M) (boxDefect_logZBox_nonneg G R hβ M) hdoub hbar

/-- **CCE2b (`cubicDefect_two_mul_le_140_sq`):**
    Purely cubic quadratic contraction: `cubicDefect G R β M ≤ 1 / 80` (`β ≥ 0`, `M > 0`) implies
    `cubicDefect G R β (2 * M) ≤ 140 * (cubicDefect G R β M) ^ 2`. -/
theorem cubicDefect_two_mul_le_140_sq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M)
    (hcub : cubicDefect G R β M ≤ 1 / 80) :
    cubicDefect G R β (2 * M) ≤ 140 * (cubicDefect G R β M) ^ 2 := by
  have hsw_le := swapDefect4D_le_cubicDefect G R hβ hM
  have hsw_nn := (interfaceICrit_swapDefect4D_char G R).1 β M
  have h1 := cubicDefect_two_mul_le_140_swapDefect_sq G R hβ hM (hsw_le.trans hcub)
  have hsq : (swapDefect4D G (charPlaq G R) β M) ^ 2 ≤ (cubicDefect G R β M) ^ 2 :=
    pow_le_pow_left₀ hsw_nn hsw_le 2
  linarith

/-- **CCE3 (`cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar`):**
    Certifies Reading Log Section 36.2: a cold box `swapDefect4D G (charPlaq G R) β N ≤ 1 / 80`
    (`β ≥ 0`, `N > 0`) yields a cold pair of cubes `(8 * N)^4` and `(16 * N)^4` after three side
    doublings (`cubicDefect G R β (8 * N) ≤ 1 / 120 ≤ 1 / 80`). -/
theorem cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    cubicDefect G R β (8 * N) ≤ 1 / 120 ∧ cubicDefect G R β (8 * N) ≤ 1 / 80 := by
  obtain ⟨hnn, hicrit⟩ := interfaceICrit_swapDefect4D_char G R
  have hd1 : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 17 / 1600 := by
    have h := hicrit β N hbar
    have hsq : (swapDefect4D G (charPlaq G R) β N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (hnn β N) hbar 2
    linarith
  have hd1_bar : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 80 := by linarith
  have hd2 : swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤ 68 * (17 / 1600 : ℝ) ^ 2 := by
    have h := hicrit β (2 * N) hd1_bar
    have hsq : (swapDefect4D G (charPlaq G R) β (2 * N)) ^ 2 ≤ (17 / 1600 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (hnn β (2 * N)) hd1 2
    linarith
  have hd2_bar : swapDefect4D G (charPlaq G R) β (4 * N) ≤ 1 / 80 := by
    have h4 : 2 * (2 * N) = 4 * N := by omega
    rw [← h4]; linarith
  have h4N_pos : 0 < 4 * N := by omega
  have hcub := cubicDefect_two_mul_le_140_swapDefect_sq G R hβ h4N_pos hd2_bar
  have h8 : 2 * (4 * N) = 8 * N := by omega
  have h4 : 2 * (2 * N) = 4 * N := by omega
  rw [h8] at hcub
  rw [h4] at hd2
  have hsq2 : (swapDefect4D G (charPlaq G R) β (4 * N)) ^ 2 ≤
      (68 * (17 / 1600 : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (hnn β (4 * N)) hd2 2
  have h120 : cubicDefect G R β (8 * N) ≤ 1 / 120 := by linarith
  exact ⟨h120, by linarith⟩

/-- **CCE4 (`unboundedCold_cubicDefect_iff_swapDefect4D`):**
    Exact two-sided equivalence between unbounded cold cube pairs and `(UNB)` for every compact
    group `G` and continuous unitary representation `R`. -/
theorem unboundedCold_cubicDefect_iff_swapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) :
    UnboundedCold (cubicDefect G R) ↔ UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  refine ⟨unboundedCold_of_cubicDefect G R, fun h B ↦ ?_⟩
  obtain ⟨β, hBβ, N, hN, hle⟩ := h (max B 0)
  have hβ : 0 ≤ β := (le_max_right B 0).trans hBβ
  exact ⟨β, (le_max_left B 0).trans hBβ, 8 * N, by omega,
    (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G R hβ hN hle).2⟩

end

end Aperanton.CubicColdBoxEquivalence4D
