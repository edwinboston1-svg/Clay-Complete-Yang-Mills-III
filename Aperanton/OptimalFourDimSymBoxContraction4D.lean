/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectTraceRung4D
import Aperanton.LatticeSchwingerO4

/-!
# The sharper doubling of the swap defect in four dimensions, its closure and the bar `1/45`
(`Aperanton.OptimalFourDimSymBoxContraction4D`, `OSBC1`–`OSBC6`)

The kernel form of the campaign page's 69.41 (Theorem E₂ at `d = 4`).
`SwapDefectSpine.seven_step_4d_bound` (`60 A² + O(A³)`, fixed point near `1 / 69.31`) keeps in
three of its lines a term `2 F_3d_sharp(A)` that the argument does not need: those lines call
`Lemma 3` along the axes `0, 1, 2` where the doubling law along the axis `3` (`hdoub 3`) serves.
With `hdoub 3` in their place the doubling map is
`F_4d_opt A = B_sharp (optQ0_4d A) = 32 A² + O(A³)`, where `optQ0_4d = T ∘ T ∘ T` and
`T x = 2 x + B_sharp x`.

Sections 1 to 4 (`OSBC1`–`OSBC4`) are the text the kernel accepted on 2026-11-25 as a patched
copy; no statement and no proof of them is changed here. Sections 5 and 6 (`OSBC5`, `OSBC6`)
were staked on the page
`DOCS/III-UNB-AND-SPANNING-CUT-SET-LAYER2A-JOIN-GROUNDED-WELD-4D-PREREGISTRATION.md`, section 21,
before their first compile.

## What this file proves

1. **`OSBC1` (`optQ0_4d_le_q0_4d_and_F_4d_opt_le_sharp`):**
   `optQ0_4d A ≤ SwapDefectChain.q0_4d A` and `F_4d_opt A ≤ SwapDefectSpine.F_4d_sharp A`
   for all `0 ≤ A` with `SwapDefectChain.q0_4d A ≤ Real.log 2`.
2. **`OSBC2` (`six_step_4d_opt_halfbox_bound`, `seven_step_4d_opt_bound`):**
   under `SymBox g`, `hpos` and `hdoub` alone,
   `boxDefect g 3 (box4 (k+2) (k+2) (k+2) k) ≤ optQ0_4d A` and
   `boxDefect g 3 (box4 (k+2) (k+2) (k+2) (k+1)) ≤ F_4d_opt A`.
3. **`OSBC3` (`B_rat_lb_le_B_sharp`, `bar_4d_opt_at_one_fortyfifth`):**
   at `A = 1 / 45`: `optQ0_4d (1 / 45) ≤ 2 / 5 < Real.log 2` and
   `F_4d_opt (1 / 45) ≤ (19 / 20) * (1 / 45)`, while the old map expands there:
   `(7 / 5) * (1 / 45) ≤ SwapDefectSpine.F_4d_sharp (1 / 45)`.
4. **`OSBC4` (`wilson4D_opt_box_facts`):**
   for every compact group `G`, unitary representation `R`, `β ≥ 0` and `N > 0`, with no
   hypothesis on the measure: the half-time defect over the slice `(4N)³` is at most `optQ0_4d`
   of the defect of the box `N`, and `swapDefect4D G (charPlaq G R) β (2 * N)` is at most
   `F_4d_opt` of it.
5. **`OSBC5` (the closure, the two bars, the passage from `1/45` to `1/80`):**
   `starShaped_optQ0_4d_and_secondOrder_F_4d_opt` (where `optQ0_4d a < log 2`, `optQ0_4d` is
   star-shaped on `[0, a]` and `F_4d_opt x / x²` does not decrease there);
   `F_4d_opt_le_sq_of_le_one_fortyfifth` (`F_4d_opt A ≤ (171/4) A²` on `[0, 1/45]`);
   `bar_4d_opt_at_one_sixtieth`, `F_4d_opt_le_sq_of_le_one_sixtieth` (`F_4d_opt A ≤ 40 A²` on
   `[0, 1/60]`); for Wilson's measure of every compact group, at EVERY coupling and EVERY side:
   `swapDefect4D_double_le_F_4d_opt`, `swapDefect4D_double_le_sq_of_le_one_fortyfifth`,
   `swapDefect4D_double_le_sq_of_le_one_sixtieth`,
   `swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth` (a defect of at most `1/45` at `(β, N)`
   gives a defect of at most `1/80` at `(β, 16 N)`), and `unboundedCold_bar_one_fortyfifth_iff`
   (the proposition `UnboundedCold` unfolds to, with its bar `1/80`, holds if and only if the
   same proposition holds with the bar `1/45`).
6. **`OSBC6` (consumers):**
   `swapDefect4D_rung_of_defect_comparison_wide`, `walk_of_defect_comparison_wide` (D36 and D37
   of `SwapDefectTraceRung4D` with the comparison of the two exact defects at the constant
   `200/81`, where D36 at the bar asks `25/18`);
   `cold_sides_of_additive_chain_under_one_fortyfifth`,
   `cold_rungs_of_additive_chain_under_one_fortyfifth` (an additive chain of defects whose
   partial sums stay under `1/45` has the sides `16 S_m` cold).

## What this file does not prove

* No cold box at any coupling: every statement takes a bound on a defect at one box, or a
  comparison between two couplings, as a hypothesis. It compares no two couplings.
* `UnboundedCold` (`(UNB)`) is not proved: `OSBC5` lowers what it asks at each coupling from
  `1/80` to `1/45`. The hypothesis `hcomp` of D36 and D37 is not proved: `OSBC6` widens its
  admissible constant. `hoffB` is not touched.
* The certified constants of 69.41 (`37.294` at `1/80`, `41.317` at `1/50`, the crossing at
  `1/43.242`) are not reproduced: the rational envelope `B_rat_ub` gives `171/4` at `1/45` and
  `40` at `1/60`. Theorem `E_q` at `q ≠ 2` and Theorem `E₁₃` of 69.41 are not here.
* The first conjunct of `wilson4D_opt_box_facts` (`linkHaar4D SU2Group (cube4 2) Set.univ = 1`)
  is the normalisation of Haar measure; it is kept because the statement is the accepted one.
* The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.OptimalFourDimSymBoxContraction4D

open MeasureTheory
open SwapDefectSpine SwapDefectChain
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TraceRung

noncomputable section

/-! ## Section 1 (`OSBC1`): Optimal `32 A²` 4D Doubling Envelopes and Dominance over `F_4d_sharp` -/

/-- Optimal first mixed-axis envelope `2 A + B_sharp A` (`= q2_2d A`). -/
def optQ2_4d (A : ℝ) : ℝ :=
  2 * A + B_sharp A

/-- Optimal second mixed-axis envelope `2 * optQ2_4d A + B_sharp (optQ2_4d A)`. -/
def optQ1_4d (A : ℝ) : ℝ :=
  2 * optQ2_4d A + B_sharp (optQ2_4d A)

/-- Optimal third mixed-axis (half-time `(4N)³`) envelope
    `2 * optQ1_4d A + B_sharp (optQ1_4d A) = 8 A + O(A²)`. -/
def optQ0_4d (A : ℝ) : ℝ :=
  2 * optQ1_4d A + B_sharp (optQ1_4d A)

/-- Optimal 4D `SymBox + B_sharp` doubling map `B_sharp (optQ0_4d A) = 32 A² + O(A³)`. -/
def F_4d_opt (A : ℝ) : ℝ :=
  B_sharp (optQ0_4d A)

/-- Pure-rational global lower bound `2 * (x / 2)² / (1 + (x / 2)²)` on `B_sharp x` (`x ≥ 0`). -/
def B_rat_lb (x : ℝ) : ℝ :=
  let z := (x / 2) ^ 2
  2 * z / (1 + z)

lemma optQ_nonneg {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ optQ2_4d A ∧ 0 ≤ optQ1_4d A ∧ 0 ≤ optQ0_4d A ∧ 0 ≤ F_4d_opt A := by
  have h2 : 0 ≤ optQ2_4d A := by unfold optQ2_4d; linarith [B_sharp_nonneg A]
  have h1 : 0 ≤ optQ1_4d A := by unfold optQ1_4d; linarith [B_sharp_nonneg (optQ2_4d A)]
  have h0 : 0 ≤ optQ0_4d A := by unfold optQ0_4d; linarith [B_sharp_nonneg (optQ1_4d A)]
  exact ⟨h2, h1, h0, B_sharp_nonneg (optQ0_4d A)⟩

/-- **`OSBC1` (`optQ0_4d_le_q0_4d_and_F_4d_opt_le_sharp`):**
    Dominates the legacy `q0_4d` and `F_4d_sharp` maps across `[0, log 2]`. -/
theorem optQ0_4d_le_q0_4d_and_F_4d_opt_le_sharp
    {A : ℝ} (hA0 : 0 ≤ A) (hq0 : q0_4d A ≤ Real.log 2) :
    optQ1_4d A ≤ q1_3d A ∧
    optQ0_4d A ≤ q0_4d A ∧
    F_4d_opt A ≤ F_4d_sharp A := by
  obtain ⟨ho2_0, ho1_0, ho0_0, -⟩ := optQ_nonneg hA0
  have hbu : 0 ≤ B_sharp A := B_sharp_nonneg A
  have hf2_0 : 0 ≤ F_2d_sharp A := by
    unfold F_2d_sharp; linarith [B_sharp_nonneg (q2_2d A)]
  have hf3_0 : 0 ≤ F_3d_sharp A := by
    unfold F_3d_sharp; linarith [B_sharp_nonneg (q1_3d A)]
  have hq2_eq : optQ2_4d A = q2_2d A := rfl
  have hq1_le : optQ1_4d A ≤ q1_3d A := by
    unfold optQ1_4d q1_3d F_2d_sharp
    rw [hq2_eq]
    linarith
  have hq1_le_q0 : q1_3d A ≤ q0_4d A := by
    unfold q0_4d; linarith [ho1_0, hq1_le]
  have hq1_log : q1_3d A ≤ Real.log 2 := hq1_le_q0.trans hq0
  have hb1_le : B_sharp (optQ1_4d A) ≤ B_sharp (q1_3d A) :=
    B_sharp_mono ho1_0 hq1_le hq1_log
  have hq0_le : optQ0_4d A ≤ q0_4d A := by
    unfold optQ0_4d q0_4d F_3d_sharp
    linarith
  have hb0_le : B_sharp (optQ0_4d A) ≤ B_sharp (q0_4d A) :=
    B_sharp_mono ho0_0 hq0_le hq0
  refine ⟨hq1_le, hq0_le, ?_⟩
  unfold F_4d_opt
  rw [← F_4d_sharp_eq_step A]
  linarith

/-! ## Section 2 (`OSBC2`): Optimal Half-Box and Full-Box Doubling Without `Lemma 3` -/

/-- **`OSBC2a` (`six_step_4d_opt_halfbox_bound`):**
    Sharpens `D25` (`six_step_4d_halfbox_bound`) from `q0_4d A` to `optQ0_4d A` by replacing
    `Lemma 3` at Lines 3 and 5 with direct `hdoub 3` doubling. -/
theorem six_step_4d_opt_halfbox_bound
    (g : Box 4 → ℝ) (hsym : SymBox g) (k : ℕ)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hq1_lt : optQ1_4d (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) ≤ Real.log 2) :
    boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k) ≤
      optQ0_4d (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) := by
  set A := boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)
  have hA0 : 0 ≤ A := hpos 3 _
  obtain ⟨hq2_0, hq1_0, -, -⟩ := optQ_nonneg hA0
  have hq2_le_q1 : optQ2_4d A ≤ optQ1_4d A := by
    unfold optQ1_4d; linarith [B_sharp_nonneg (optQ2_4d A)]
  have hA_le_q2 : A ≤ optQ2_4d A := by
    unfold optQ2_4d; linarith [B_sharp_nonneg A]
  have hq2_lt : optQ2_4d A ≤ Real.log 2 := hq2_le_q1.trans hq1_lt
  have hA_lt : A ≤ Real.log 2 := hA_le_q2.trans hq2_lt
  -- Step 1: `hdoub 3` at `(k+1, k+1, k+1, k)`
  have hb1 : bump (box4 (k + 1) (k + 1) (k + 1) k) 3 1 =
      box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hL1 : boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) ≤ B_sharp A := by
    rw [← hb1]; exact hdoub 3 _ hA_lt
  -- Step 2: `lemma_2` + swap `0 ↔ 3` -> `optQ2_4d A`
  have hb2 : bump (box4 (k + 1) (k + 1) (k + 1) k) 0 1 =
      box4 (k + 2) (k + 1) (k + 1) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw03 : (box4 (k + 1) (k + 1) (k + 1) (k + 1)) ∘ Equiv.swap (0 : Fin 4) 3 =
      box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym03 : boxDefect g 0 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) := by
    have hp := boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0
      (box4 (k + 1) (k + 1) (k + 1) (k + 1))
    rw [hsw03] at hp; exact hp
  have hL2 : boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) ≤ optQ2_4d A := by
    have hl := lemma_2_mixed_upper g (box4 (k + 1) (k + 1) (k + 1) k)
      (by decide : (0 : Fin 4) ≠ 3) (hpos 0 _)
    rw [hb2, hb1, hsym03] at hl
    unfold optQ2_4d; linarith
  -- Step 3 (`direct hdoub 3` instead of `Lemma 3`!):
  have hb3 : bump (box4 (k + 2) (k + 1) (k + 1) k) 3 1 =
      box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hL3 : boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤ B_sharp (optQ2_4d A) := by
    have hd := hdoub 3 (box4 (k + 2) (k + 1) (k + 1) k) (hL2.trans hq2_lt)
    rw [hb3] at hd
    exact hd.trans (B_sharp_mono (hpos 3 _) hL2 hq2_lt)
  -- Step 4: `lemma_2` + swap `1 ↔ 3` -> `optQ1_4d A`
  have hb4 : bump (box4 (k + 2) (k + 1) (k + 1) k) 1 1 =
      box4 (k + 2) (k + 2) (k + 1) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw13 : (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ∘ Equiv.swap (1 : Fin 4) 3 =
      box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym13 : boxDefect g 1 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) := by
    have hp := boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1
      (box4 (k + 2) (k + 1) (k + 1) (k + 1))
    rw [hsw13] at hp; exact hp
  have hL4 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) ≤ optQ1_4d A := by
    have hl := lemma_2_mixed_upper g (box4 (k + 2) (k + 1) (k + 1) k)
      (by decide : (1 : Fin 4) ≠ 3) (hpos 1 _)
    rw [hb4, hb3, hsym13] at hl
    unfold optQ1_4d; linarith
  -- Step 5 (`direct hdoub 3` instead of `Lemma 3`!):
  have hb5 : bump (box4 (k + 2) (k + 2) (k + 1) k) 3 1 =
      box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hL5 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤ B_sharp (optQ1_4d A) := by
    have hd := hdoub 3 (box4 (k + 2) (k + 2) (k + 1) k) (hL4.trans hq1_lt)
    rw [hb5] at hd
    exact hd.trans (B_sharp_mono (hpos 3 _) hL4 hq1_lt)
  -- Step 6: `lemma_2` + swap `2 ↔ 3` -> `optQ0_4d A`
  have hb6 : bump (box4 (k + 2) (k + 2) (k + 1) k) 2 1 =
      box4 (k + 2) (k + 2) (k + 2) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw23 : (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ∘ Equiv.swap (2 : Fin 4) 3 =
      box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym23 : boxDefect g 2 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) := by
    have hp := boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2
      (box4 (k + 2) (k + 2) (k + 1) (k + 1))
    rw [hsw23] at hp; exact hp
  have hl6 := lemma_2_mixed_upper g (box4 (k + 2) (k + 2) (k + 1) k)
    (by decide : (2 : Fin 4) ≠ 3) (hpos 2 _)
  rw [hb6, hb5, hsym23] at hl6
  unfold optQ0_4d; linarith

/-- **`OSBC2b` (`seven_step_4d_opt_bound`):**
    Optimal `32 A²` 4D `SymBox + B_sharp` recursion: bounds
    `boxDefect g 3 (box4 (k+2) (k+2) (k+2) (k+1))` by `F_4d_opt A = B_sharp (optQ0_4d A)`
    whenever `optQ0_4d A ≤ Real.log 2`. -/
theorem seven_step_4d_opt_bound
    (g : Box 4 → ℝ) (hsym : SymBox g) (k : ℕ)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hq0_lt : optQ0_4d (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) ≤ Real.log 2) :
    boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) (k + 1)) ≤
      F_4d_opt (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) := by
  set A := boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)
  obtain ⟨-, hq1_0, -, -⟩ := optQ_nonneg (hpos 3 _)
  have hq1_le_q0 : optQ1_4d A ≤ optQ0_4d A := by
    unfold optQ0_4d; linarith [B_sharp_nonneg (optQ1_4d A)]
  have hL6 := six_step_4d_opt_halfbox_bound g hsym k hpos hdoub (hq1_le_q0.trans hq0_lt)
  have hb7 : bump (box4 (k + 2) (k + 2) (k + 2) k) 3 1 =
      box4 (k + 2) (k + 2) (k + 2) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hd7 := hdoub 3 (box4 (k + 2) (k + 2) (k + 2) k) (hL6.trans hq0_lt)
  rw [hb7] at hd7
  exact hd7.trans (B_sharp_mono (hpos 3 _) hL6 hq0_lt)

/-! ## Section 3 (`OSBC3`): Global Rational Lower Bound and Separation at `A = 1 / 45` -/

/-- **`OSBC3a` (`B_rat_lb_le_B_sharp`):**
    Pure-rational lower bound `2 * (x / 2)² / (1 + (x / 2)²) ≤ B_sharp x` for all `x ≥ 0`. -/
theorem B_rat_lb_le_B_sharp {x : ℝ} (hx0 : 0 ≤ x) :
    B_rat_lb x ≤ B_sharp x := by
  unfold B_rat_lb B_sharp psi
  set y := Real.exp x - 1
  have hy_ge : x ≤ y := by
    have h1 := Real.add_one_le_exp x
    dsimp only [y]; linarith
  have hy0 : 0 ≤ y := hx0.trans hy_ge
  have hsq_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - y ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
      _ = 1 := Real.sqrt_one
  have hden_pos : 0 < 1 + Real.sqrt (1 - y ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hpsi_ge : x / 2 ≤ y / (1 + Real.sqrt (1 - y ^ 2)) := by
    have h1 : x / 2 ≤ y / 2 := by linarith
    have h2 : y / 2 ≤ y / (1 + Real.sqrt (1 - y ^ 2)) :=
      div_le_div_of_nonneg_left hy0 hden_pos (by linarith)
    exact h1.trans h2
  set z := (x / 2) ^ 2
  have hz0 : 0 ≤ z := sq_nonneg _
  have hz_le : z ≤ (y / (1 + Real.sqrt (1 - y ^ 2))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpsi_ge 2
  set v := z / (1 + z)
  have h1z_pos : 0 < 1 + z := by positivity
  have h1_sub_v : 1 - v = 1 / (1 + z) := by
    dsimp only [v]; field_simp [h1z_pos.ne']; ring
  have hexp_nv : 1 / (1 + z) ≤ Real.exp (-v) := by
    have h := Real.add_one_le_exp (-v)
    linarith
  have hexp_v : Real.exp v ≤ 1 + z := by
    rw [Real.exp_neg] at hexp_nv
    have he_pos : 0 < Real.exp v := Real.exp_pos v
    have hm := mul_le_mul_of_nonneg_right hexp_nv (mul_nonneg h1z_pos.le he_pos.le)
    have hlhs : 1 / (1 + z) * ((1 + z) * Real.exp v) = Real.exp v := by
      field_simp [h1z_pos.ne']
    have hrhs : (Real.exp v)⁻¹ * ((1 + z) * Real.exp v) = 1 + z := by
      field_simp [he_pos.ne']
    linarith
  have hv_le_log : v ≤ Real.log (1 + z) := by
    have hl := Real.log_le_log (Real.exp_pos v) hexp_v
    rwa [Real.log_exp] at hl
  have hlog_mono : Real.log (1 + z) ≤ Real.log (1 + (y / (1 + Real.sqrt (1 - y ^ 2))) ^ 2) :=
    Real.log_le_log h1z_pos (by linarith)
  have h2v : 2 * z / (1 + z) = 2 * v := by dsimp only [v]; ring
  linarith

private lemma B_rat_lb_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    B_rat_lb a ≤ B_rat_lb b := by
  unfold B_rat_lb
  set za := (a / 2) ^ 2
  set zb := (b / 2) ^ 2
  have hza0 : 0 ≤ za := sq_nonneg _
  have hzb : za ≤ zb := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hda : 0 < 1 + za := by positivity
  have hdb : 0 < 1 + zb := by linarith
  rw [div_le_div_iff₀ hda hdb]
  linarith

/-- **`OSBC3b` (`bar_4d_opt_at_one_fortyfifth`):**
    Certified strict contraction of `F_4d_opt` at `A = 1 / 45` (`≤ 19 / 20 * (1 / 45)`) alongside
    strict `+40%` expansion of legacy `F_4d_sharp` (`≥ 7 / 5 * (1 / 45)`). -/
theorem bar_4d_opt_at_one_fortyfifth :
    optQ0_4d (1 / 45 : ℝ) ≤ 2 / 5 ∧
    optQ0_4d (1 / 45 : ℝ) < Real.log 2 ∧
    F_4d_opt (1 / 45 : ℝ) ≤ (19 / 20 : ℝ) * (1 / 45 : ℝ) ∧
    (7 / 5 : ℝ) * (1 / 45 : ℝ) ≤ F_4d_sharp (1 / 45 : ℝ) := by
  have hlog2 := SwapDefectChain.two_fifths_lt_log_two
  obtain ⟨ho2_0, ho1_0, ho0_0, -⟩ := optQ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 45)
  -- Upper chain via `SwapDefectChain.B_sharp_le_B_rat_ub`:
  have hb0_ub : B_sharp (1 / 45 : ℝ) ≤ B_rat_ub (1 / 45 : ℝ) :=
    B_sharp_le_B_rat_ub (by norm_num) (by norm_num)
  have hq2_ub : optQ2_4d (1 / 45 : ℝ) ≤ 447 / 10000 := by
    unfold optQ2_4d
    have hn : 2 * (1 / 45 : ℝ) + B_rat_ub (1 / 45 : ℝ) ≤ 447 / 10000 := by
      unfold B_rat_ub; norm_num
    linarith
  have hb2_ub : B_sharp (optQ2_4d (1 / 45 : ℝ)) ≤ B_rat_ub (447 / 10000 : ℝ) :=
    (B_sharp_mono ho2_0 hq2_ub (by linarith)).trans
      (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
  have hq1_ub : optQ1_4d (1 / 45 : ℝ) ≤ 1809 / 20000 := by
    unfold optQ1_4d
    have hn : 2 * (447 / 10000 : ℝ) + B_rat_ub (447 / 10000 : ℝ) ≤ 1809 / 20000 := by
      unfold B_rat_ub; norm_num
    linarith
  have hb1_ub : B_sharp (optQ1_4d (1 / 45 : ℝ)) ≤ B_rat_ub (1809 / 20000 : ℝ) :=
    (B_sharp_mono ho1_0 hq1_ub (by linarith)).trans
      (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
  have hq0_ub : optQ0_4d (1 / 45 : ℝ) ≤ 927 / 5000 := by
    unfold optQ0_4d
    have hn : 2 * (1809 / 20000 : ℝ) + B_rat_ub (1809 / 20000 : ℝ) ≤ 927 / 5000 := by
      unfold B_rat_ub; norm_num
    linarith
  have hq0_25 : optQ0_4d (1 / 45 : ℝ) ≤ 2 / 5 := by linarith
  have hf_ub : F_4d_opt (1 / 45 : ℝ) ≤ (19 / 20 : ℝ) * (1 / 45 : ℝ) := by
    unfold F_4d_opt
    have hb := (B_sharp_mono ho0_0 hq0_ub (by linarith)).trans
      (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
    have hn : B_rat_ub (927 / 5000 : ℝ) ≤ (19 / 20 : ℝ) * (1 / 45 : ℝ) := by
      unfold B_rat_ub; norm_num
    linarith
  -- Lower chain on legacy `F_4d_sharp (1 / 45)` via `B_rat_lb_le_B_sharp`:
  set u := B_sharp (1 / 45 : ℝ)
  set q2 := 2 * (1 / 45 : ℝ) + u
  set c1 := 2 * u + B_sharp q2
  set q1 := 2 * q2 + c1
  set c2 := 2 * c1 + B_sharp q1
  set q0 := 2 * q1 + c2
  have hu_lb : (1 / 4055 : ℝ) ≤ u := by
    have hb := B_rat_lb_le_B_sharp (by norm_num : (0 : ℝ) ≤ 1 / 45)
    have hn : (1 / 4055 : ℝ) ≤ B_rat_lb (1 / 45 : ℝ) := by unfold B_rat_lb; norm_num
    exact hn.trans hb
  have hq2_lb : (2 * (1 / 45 : ℝ) + 1 / 4055 : ℝ) ≤ q2 := by change _ ≤ 2 * _ + u; linarith
  have hc1_lb : (2 * (1 / 4055 : ℝ) + 99 / 100000 : ℝ) ≤ c1 := by
    have hb := (B_rat_lb_mono (by norm_num) hq2_lb).trans
      (B_rat_lb_le_B_sharp (by linarith : (0 : ℝ) ≤ q2))
    have hn : (99 / 100000 : ℝ) ≤ B_rat_lb (2 * (1 / 45 : ℝ) + 1 / 4055) := by
      unfold B_rat_lb; norm_num
    change _ ≤ 2 * u + B_sharp q2; linarith
  have hq1_lb : (2 * (2 * (1 / 45 : ℝ) + 1 / 4055) +
      (2 * (1 / 4055 : ℝ) + 99 / 100000)) ≤ q1 := by
    change _ ≤ 2 * q2 + c1; linarith
  have hc2_lb : (2 * (2 * (1 / 4055 : ℝ) + 99 / 100000) + 408 / 100000 : ℝ) ≤ c2 := by
    have hb := (B_rat_lb_mono (by norm_num) hq1_lb).trans
      (B_rat_lb_le_B_sharp (by linarith : (0 : ℝ) ≤ q1))
    have hn : (408 / 100000 : ℝ) ≤
        B_rat_lb (2 * (2 * (1 / 45 : ℝ) + 1 / 4055) + (2 * (1 / 4055 : ℝ) + 99 / 100000)) := by
      unfold B_rat_lb; norm_num
    change _ ≤ 2 * c1 + B_sharp q1; linarith
  have hq0_lb : (1877 / 10000 : ℝ) ≤ q0 := by change _ ≤ 2 * q1 + c2; linarith
  have hfold_lb : (7 / 5 : ℝ) * (1 / 45 : ℝ) ≤ F_4d_sharp (1 / 45 : ℝ) := by
    have hb := (B_rat_lb_mono (by norm_num) hq0_lb).trans
      (B_rat_lb_le_B_sharp (by linarith : (0 : ℝ) ≤ q0))
    have hn : (7 / 5 : ℝ) * (1 / 45 : ℝ) ≤
        2 * (2 * (2 * (1 / 4055 : ℝ) + 99 / 100000) + 408 / 100000) +
          B_rat_lb (1877 / 10000) := by
      unfold B_rat_lb; norm_num
    rw [← F_4d_sharp_eq_step (1 / 45 : ℝ)]
    change _ ≤ 2 * c2 + B_sharp q0; linarith
  exact ⟨hq0_25, hq0_25.trans_lt hlog2, hf_ub, hfold_lb⟩

/-! ## Section 4 (`OSBC4`): Concrete 4D Lattice Gauge Instantiation on `linkHaar4D` -/

/-- **`OSBC4` (`wilson4D_opt_box_facts`):**
    Unconditional sharpening of `Aperanton.TraceRung.kernel_box_facts` on `linkHaar4D G`:
    for every compact group `G`, unitary representation `R`, `β ≥ 0`, and `N > 0`,
    bounds both `exactAxis0Defect G R β N (slice4 N)` by `optQ0_4d` and
    `swapDefect4D G (charPlaq G R) β (2 * N)` by `F_4d_opt`. -/
theorem wilson4D_opt_box_facts
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    linkHaar4D SU2Group (cube4 2) Set.univ = 1 ∧
    (optQ1_4d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2 →
      exactAxis0Defect G R β N (slice4 N) ≤
        optQ0_4d (swapDefect4D G (charPlaq G R) β N)) ∧
    (optQ0_4d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2 →
      swapDefect4D G (charPlaq G R) β (2 * N) ≤
        F_4d_opt (swapDefect4D G (charPlaq G R) β N)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set s := charPlaq G R
  have hs_inv : ∀ u : G, s u⁻¹ = s u := charPlaq_inv G R
  let sideOf (b : Box 4) (μ : Fin 4) : ℕ := 2 ^ (b μ) * N
  let gBox (b : Box 4) : ℝ :=
    letI : ∀ μ : Fin 4, NeZero (sideOf b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    Real.log (wilsonPartition4D G s β (sideOf b))
  have hg_sym : SymBox gBox := by
    intro σ b
    have : ∀ μ : Fin 4, NeZero (sideOf b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    dsimp only [gBox]
    exact congrArg Real.log (wilsonPartition4D_perm_axes G hs_inv β (sideOf b) σ)
  have hbox_eq_axis0 : ∀ (i : Fin 4) (b : Box 4),
      let L := 2 ^ (b i) * N
      let M : Fin 3 → ℕ := fun a ↦ sideOf (b ∘ Equiv.swap 0 i) (Fin.succ a)
      letI : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
      letI : ∀ a, NeZero (M a) := fun a ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
      boxDefect gBox i b = exactAxis0Defect G R β L M := by
    intro i b
    set b' := b ∘ Equiv.swap 0 i
    have hb'_0 : b' 0 = b i := by simp [b']
    have hperm_def : boxDefect gBox 0 b' = boxDefect gBox i b := by
      have hp := boxDefect_perm hg_sym (Equiv.swap 0 i) 0 b
      simp only [b', Equiv.swap_apply_left] at hp ⊢
      exact hp
    rw [← hperm_def]
    unfold boxDefect exactAxis0Defect
    dsimp only [gBox]
    let L := 2 ^ (b i) * N
    let M : Fin 3 → ℕ := fun a ↦ sideOf b' (Fin.succ a)
    have : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
    have : ∀ a, NeZero (M a) := fun a ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    have : ∀ μ : Fin 4, NeZero (sideOf b' μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf (bump b' 0 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hside1 : sideOf b' = cons4 L M := by
      ext μ; refine Fin.cases ?_ (fun _ ↦ rfl) μ; simp [sideOf, L, hb'_0]
    have hside2 : sideOf (bump b' 0 1) = cons4 (2 * L) M := by
      ext μ; refine Fin.cases ?_ (fun _ ↦ ?_) μ
      · simp only [sideOf, bump, Function.update_self, cons4_zero, hb'_0, pow_add, pow_one, L]
        ring
      · simp [sideOf, bump, M]
    rw [wilsonPartition4D_congr_sides G hside1, wilsonPartition4D_congr_sides G hside2]
  have hpos : ∀ (i : Fin 4) (b : Box 4), 0 ≤ boxDefect gBox i b := by
    intro i b; rw [hbox_eq_axis0 i b]
    exact (exactAxis0Defect_bounds G R hβ (2 ^ (b i) * N)
      (Nat.mul_pos (pow_pos two_pos _) hN) _).1
  have hdoub : ∀ (i : Fin 4) (b : Box 4), boxDefect gBox i b ≤ Real.log 2 →
      boxDefect gBox i (bump b i 1) ≤ B_sharp (boxDefect gBox i b) := by
    intro i b hle_log
    have hM_eq : (fun a : Fin 3 ↦ sideOf ((bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) =
        (fun a : Fin 3 ↦ sideOf (b ∘ Equiv.swap 0 i) (Fin.succ a)) := by
      ext a
      have hne_i : (Equiv.swap (0 : Fin 4) i) (Fin.succ a) ≠ i := by
        intro heq
        exact Fin.succ_ne_zero a ((Equiv.swap (0 : Fin 4) i).injective
          (heq.trans (Equiv.swap_apply_left (0 : Fin 4) i).symm))
      simp [sideOf, bump, hne_i]
    have hL_eq : 2 ^ (bump b i 1 i) * N = 2 * (2 ^ (b i) * N) := by
      simp only [bump, Function.update_self, pow_add, pow_one]; ring
    have hb1 := hbox_eq_axis0 i b
    have hb2 := hbox_eq_axis0 i (bump b i 1)
    dsimp only at hb1 hb2
    rw [hb1] at hle_log ⊢; rw [hb2]
    have : NeZero (2 ^ (b i) * N) := ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    have : NeZero (2 * (2 ^ (b i) * N)) :=
      ⟨(Nat.mul_pos two_pos (Nat.mul_pos (pow_pos two_pos _) hN)).ne'⟩
    have : NeZero (2 ^ (bump b i 1 i) * N) := ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    have : ∀ a : Fin 3, NeZero (sideOf (b ∘ Equiv.swap 0 i) (Fin.succ a)) :=
      fun _ ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    have : ∀ a : Fin 3, NeZero (sideOf ((bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) :=
      fun _ ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    rw [exactAxis0Defect_congr G R β hL_eq hM_eq]
    exact (exactAxis0Defect_bounds G R hβ (2 ^ (b i) * N)
      (Nat.mul_pos (pow_pos two_pos _) hN) _).2 hle_log
  have hsw1 : swapDefect4D G s β N = boxDefect gBox 3 (box4 1 1 1 0) := by
    unfold swapDefect4D boxDefect; simp only [hN, ↓reduceDIte]; dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf (box4 1 1 1 0) μ) :=
      fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf (box4 1 1 1 0)) ∘ Equiv.swap 0 3) μ) :=
      fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf (bump (box4 1 1 1 0) 3 1) μ) :=
      fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf : wilsonPartition4D G s β (boxHalf4D N) =
        wilsonPartition4D G s β (sideOf (box4 1 1 1 0)) := by
      have heq_p : (sideOf (box4 1 1 1 0)) ∘ Equiv.swap 0 3 = boxHalf4D N := by
        ext μ; fin_cases μ <;> simp [Function.comp_apply, sideOf, box4, boxHalf4D,
          Equiv.swap_apply_def]
      exact (wilsonPartition4D_congr_sides G heq_p.symm).trans
        (wilsonPartition4D_perm_axes G hs_inv β (sideOf (box4 1 1 1 0)) (Equiv.swap 0 3))
    have hfull_eq : boxFull4D N = sideOf (bump (box4 1 1 1 0) 3 1) := by
      ext μ; fin_cases μ <;> simp [sideOf, bump, box4, boxFull4D, Function.update]
    rw [max_eq_left hβ, hhalf, wilsonPartition4D_congr_sides G hfull_eq]
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hsw2 : swapDefect4D G s β (2 * N) = boxDefect gBox 3 (box4 2 2 2 1) := by
    unfold swapDefect4D boxDefect; simp only [h2N, ↓reduceDIte]; dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf (box4 2 2 2 1) μ) :=
      fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf (box4 2 2 2 1)) ∘ Equiv.swap 0 3) μ) :=
      fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf (bump (box4 2 2 2 1) 3 1) μ) :=
      fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf2 : wilsonPartition4D G s β (boxHalf4D (2 * N)) =
        wilsonPartition4D G s β (sideOf (box4 2 2 2 1)) := by
      have heq_p : (sideOf (box4 2 2 2 1)) ∘ Equiv.swap 0 3 = boxHalf4D (2 * N) := by
        ext μ; (fin_cases μ <;> simp [Function.comp_apply, sideOf, box4, boxHalf4D,
          Equiv.swap_apply_def]); all_goals ring
      exact (wilsonPartition4D_congr_sides G heq_p.symm).trans
        (wilsonPartition4D_perm_axes G hs_inv β (sideOf (box4 2 2 2 1)) (Equiv.swap 0 3))
    have hfull2 : boxFull4D (2 * N) = sideOf (bump (box4 2 2 2 1) 3 1) := by
      ext μ; fin_cases μ <;>
        (simp only [sideOf, bump, box4, boxFull4D, Function.update]; simp; ring)
    rw [max_eq_left hβ, hhalf2, wilsonPartition4D_congr_sides G hfull2]
  have hLh : 2 ^ ((box4 2 2 2 0) 3) * N = N := by simp [box4]
  have hMh : (fun a : Fin 3 ↦ sideOf ((box4 2 2 2 0) ∘ Equiv.swap 0 3) (Fin.succ a)) =
      slice4 N := by
    ext a; fin_cases a <;> simp [sideOf, box4, slice4, Equiv.swap_apply_def]
  have h1 := hbox_eq_axis0 3 (box4 2 2 2 0)
  dsimp only at h1
  have : NeZero (2 ^ ((box4 2 2 2 0) 3) * N) := ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
  have : ∀ a : Fin 3, NeZero (sideOf ((box4 2 2 2 0) ∘ Equiv.swap 0 3) (Fin.succ a)) :=
    fun _ ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
  rw [exactAxis0Defect_congr G R β hLh hMh] at h1
  refine ⟨measure_univ, ?_, ?_⟩
  · intro hq1
    rw [hsw1] at hq1 ⊢
    rw [← h1]
    exact six_step_4d_opt_halfbox_bound gBox hg_sym 0 hpos hdoub hq1
  · intro hq0
    rw [hsw1] at hq0 ⊢
    rw [hsw2]
    exact seven_step_4d_opt_bound gBox hg_sym 0 hpos hdoub hq0

/-! ## Section 5 (`OSBC5`): The Closure, the Bars `1 / 45` and `1 / 60`, and Wilson's Measure -/

private lemma B_sharp_zero_osbc : B_sharp 0 = 0 := by
  unfold B_sharp psi
  simp

private lemma optQ_zero_osbc :
    optQ2_4d 0 = 0 ∧ optQ1_4d 0 = 0 ∧ optQ0_4d 0 = 0 ∧ F_4d_opt 0 = 0 := by
  have h2 : optQ2_4d 0 = 0 := by
    unfold optQ2_4d
    rw [B_sharp_zero_osbc]
    ring
  have h1 : optQ1_4d 0 = 0 := by
    unfold optQ1_4d
    rw [h2, B_sharp_zero_osbc]
    ring
  have h0 : optQ0_4d 0 = 0 := by
    unfold optQ0_4d
    rw [h1, B_sharp_zero_osbc]
    ring
  have hF : F_4d_opt 0 = 0 := by
    unfold F_4d_opt
    rw [h0, B_sharp_zero_osbc]
  exact ⟨h2, h1, h0, hF⟩

/-- The identity is star-shaped (`SwapDefectChain` keeps its copy private). -/
private lemma starShaped_id_osbc (a : ℝ) : StarShapedOn (fun x : ℝ => x) a := by
  refine ⟨fun _ hx _ => hx, fun x y hx hxy _ => ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : x / x = 1 := div_self hx.ne'
  have h2 : y / y = 1 := div_self hy.ne'
  exact le_of_eq (h1.trans h2.symm)

/-- A function of the second order is star-shaped (`SwapDefectChain` keeps its copy private). -/
private lemma starShaped_of_secondOrder_osbc {f : ℝ → ℝ} {a : ℝ} (hf : SecondOrderOn f a) :
    StarShapedOn f a := by
  refine ⟨hf.1, fun x y hx hxy hya => ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h2 := hf.2 x y hx hxy hya
  have hfy_nn : 0 ≤ f y / y ^ 2 := div_nonneg (hf.1 y hy.le hya) (sq_nonneg y)
  have hprod : f x / x ^ 2 * x ≤ f y / y ^ 2 * y :=
    le_trans (mul_le_mul_of_nonneg_right h2 hx.le) (mul_le_mul_of_nonneg_left hxy hfy_nn)
  have hl : f x / x ^ 2 * x = f x / x := by
    rw [div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hx.ne']
  have hr : f y / y ^ 2 * y = f y / y := by
    rw [div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hy.ne']
  rw [hl, hr] at hprod
  exact hprod

/-- `2 f + g` is star-shaped when `f` and `g` are (`SwapDefectChain` keeps its copy private). -/
private lemma starShaped_two_add_osbc {f g : ℝ → ℝ} {a : ℝ}
    (hf : StarShapedOn f a) (hg : StarShapedOn g a) :
    StarShapedOn (fun x => 2 * f x + g x) a := by
  refine ⟨fun x hx0 hxa => add_nonneg (mul_nonneg (by norm_num) (hf.1 x hx0 hxa))
    (hg.1 x hx0 hxa), fun x y hx hxy hya => ?_⟩
  have h1 : 2 * (f x / x) ≤ 2 * (f y / y) :=
    mul_le_mul_of_nonneg_left (hf.2 x y hx hxy hya) (by norm_num)
  have h2 : g x / x ≤ g y / y := hg.2 x y hx hxy hya
  have hl : (2 * f x + g x) / x = 2 * (f x / x) + g x / x := by ring
  have hr : (2 * f y + g y) / y = 2 * (f y / y) + g y / y := by ring
  have hgoal : (2 * f x + g x) / x ≤ (2 * f y + g y) / y := by
    rw [hl, hr]
    exact add_le_add h1 h2
  exact hgoal

/-- A star-shaped function vanishing at `0` does not decrease on `[0, a]`. -/
private lemma starShaped_mono_osbc {q : ℝ → ℝ} {a : ℝ}
    (hq : StarShapedOn q a) (hq0 : q 0 = 0) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hya : y ≤ a) : q x ≤ q y := by
  rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
  · rw [← hx_eq, hq0]
    exact hq.1 y (hx0.trans hxy) hya
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hdiv := hq.2 x y hx_pos hxy hya
    have hqy_nn : 0 ≤ q y / y := div_nonneg (hq.1 y hy_pos.le hya) hy_pos.le
    calc
      q x = q x / x * x := (div_mul_cancel₀ _ hx_pos.ne').symm
      _ ≤ q y / y * x := mul_le_mul_of_nonneg_right hdiv hx_pos.le
      _ ≤ q y / y * y := mul_le_mul_of_nonneg_left hxy hqy_nn
      _ = q y := div_mul_cancel₀ _ hy_pos.ne'

/-- A function of the second order on `[0, a]` that vanishes at `0` and is at most `c a²` at `a`
is at most `c A²` on `[0, a]`. -/
private lemma le_sq_of_secondOrder_osbc {f : ℝ → ℝ} {a c A : ℝ}
    (ha : 0 < a) (hf : SecondOrderOn f a) (hf0 : f 0 = 0)
    (hfa : f a ≤ c * a ^ 2) (hA0 : 0 ≤ A) (hAa : A ≤ a) :
    f A ≤ c * A ^ 2 := by
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · rw [← hA_eq, hf0]
    norm_num
  · have hdiv := hf.2 A a hA_pos hAa le_rfl
    have hfa_div : f a / a ^ 2 ≤ c := by
      rw [div_le_iff₀ (pow_pos ha 2)]
      exact hfa
    have hA_div : f A / A ^ 2 ≤ c := le_trans hdiv hfa_div
    exact (div_le_iff₀ (pow_pos hA_pos 2)).mp hA_div

/-- **`OSBC5a` (`starShaped_optQ0_4d_and_secondOrder_F_4d_opt`), THE CLOSURE.**
    Where `optQ0_4d a < log 2` (and `0 ≤ a`): `optQ0_4d` is star-shaped on `[0, a]` and
    `F_4d_opt x / x²` does not decrease there. It is the closure of the campaign page's 69.41 at
    `q = 2`, `d = 4`: `x ↦ 2 x + B_sharp x` keeps star-shapedness, and `B_sharp` of a star-shaped
    function is of the second order (`SwapDefectChain.lemma_C_comp_B_sharp`). -/
theorem starShaped_optQ0_4d_and_secondOrder_F_4d_opt {a : ℝ} (ha : 0 ≤ a)
    (hq0 : optQ0_4d a < Real.log 2) :
    StarShapedOn optQ0_4d a ∧ SecondOrderOn F_4d_opt a := by
  obtain ⟨hz2, hz1, hz0, -⟩ := optQ_zero_osbc
  obtain ⟨hq2_nn, hq1_nn, -, -⟩ := optQ_nonneg ha
  have ha_le_q2 : a ≤ optQ2_4d a := by
    unfold optQ2_4d
    linarith [B_sharp_nonneg a]
  have hq2_le_q1 : optQ2_4d a ≤ optQ1_4d a := by
    unfold optQ1_4d
    linarith [B_sharp_nonneg (optQ2_4d a)]
  have hq1_le_q0 : optQ1_4d a ≤ optQ0_4d a := by
    unfold optQ0_4d
    linarith [B_sharp_nonneg (optQ1_4d a)]
  have hq1_lt : optQ1_4d a < Real.log 2 := lt_of_le_of_lt hq1_le_q0 hq0
  have hq2_lt : optQ2_4d a < Real.log 2 := lt_of_le_of_lt hq2_le_q1 hq1_lt
  have ha_lt : a < Real.log 2 := lt_of_le_of_lt ha_le_q2 hq2_lt
  have h_id : StarShapedOn (fun x : ℝ => x) a := starShaped_id_osbc a
  have hu : SecondOrderOn B_sharp a := lemma_C_comp_B_sharp h_id rfl ha_lt
  have hq2_star : StarShapedOn optQ2_4d a :=
    starShaped_two_add_osbc h_id (starShaped_of_secondOrder_osbc hu)
  have hb2 : SecondOrderOn (fun x => B_sharp (optQ2_4d x)) a :=
    lemma_C_comp_B_sharp hq2_star hz2 hq2_lt
  have hq1_star : StarShapedOn optQ1_4d a :=
    starShaped_two_add_osbc hq2_star (starShaped_of_secondOrder_osbc hb2)
  have hb1 : SecondOrderOn (fun x => B_sharp (optQ1_4d x)) a :=
    lemma_C_comp_B_sharp hq1_star hz1 hq1_lt
  have hq0_star : StarShapedOn optQ0_4d a :=
    starShaped_two_add_osbc hq1_star (starShaped_of_secondOrder_osbc hb1)
  exact ⟨hq0_star, lemma_C_comp_B_sharp hq0_star hz0 hq0⟩

/-- **`OSBC5b` (`F_4d_opt_le_sq_of_le_one_fortyfifth`), THE BAR `1 / 45`.**
    For `0 ≤ A ≤ 1 / 45`: `optQ0_4d A ≤ 2 / 5` and `F_4d_opt A ≤ (171 / 4) A²`
    (`(171 / 4) (1 / 45)² = (19 / 20) (1 / 45)`, the value of `bar_4d_opt_at_one_fortyfifth`). -/
theorem F_4d_opt_le_sq_of_le_one_fortyfifth {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 45) :
    optQ0_4d A ≤ 2 / 5 ∧ F_4d_opt A ≤ 171 / 4 * A ^ 2 := by
  obtain ⟨hq0_25, hq0_lt, hf, -⟩ := bar_4d_opt_at_one_fortyfifth
  obtain ⟨-, -, hz0, hzF⟩ := optQ_zero_osbc
  obtain ⟨hstar, hsec⟩ :=
    starShaped_optQ0_4d_and_secondOrder_F_4d_opt (by norm_num : (0 : ℝ) ≤ 1 / 45) hq0_lt
  have hmono : optQ0_4d A ≤ optQ0_4d (1 / 45 : ℝ) :=
    starShaped_mono_osbc hstar hz0 hA0 hA le_rfl
  have hfa : F_4d_opt (1 / 45 : ℝ) ≤ 171 / 4 * (1 / 45 : ℝ) ^ 2 := by
    have he : (171 / 4 : ℝ) * (1 / 45 : ℝ) ^ 2 = 19 / 20 * (1 / 45 : ℝ) := by norm_num
    rw [he]
    exact hf
  exact ⟨hmono.trans hq0_25,
    le_sq_of_secondOrder_osbc (by norm_num : (0 : ℝ) < 1 / 45) hsec hzF hfa hA0 hA⟩

/-- **`OSBC5c` (`bar_4d_opt_at_one_sixtieth`), THE BAR `1 / 60`.**
    `optQ0_4d (1 / 60) ≤ 2 / 5 < log 2` and `F_4d_opt (1 / 60) ≤ 40 (1 / 60)²`, by the rational
    envelope `B_rat_ub` with the caps `67 / 2000`, `169 / 2500`, `1377 / 10000`. The constant `40`
    is the one the hypothesis `hE2` of
    `ConstructiveCrossoverAndTreeRG4D.theorem_E2_one_step_and_direct_cold_bar_80` asks. -/
theorem bar_4d_opt_at_one_sixtieth :
    optQ0_4d (1 / 60 : ℝ) ≤ 2 / 5 ∧
    optQ0_4d (1 / 60 : ℝ) < Real.log 2 ∧
    F_4d_opt (1 / 60 : ℝ) ≤ 40 * (1 / 60 : ℝ) ^ 2 := by
  have hlog2 := SwapDefectChain.two_fifths_lt_log_two
  obtain ⟨ho2_0, ho1_0, ho0_0, -⟩ := optQ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 60)
  have hb0_ub : B_sharp (1 / 60 : ℝ) ≤ B_rat_ub (1 / 60 : ℝ) :=
    B_sharp_le_B_rat_ub (by norm_num) (by norm_num)
  have hq2_ub : optQ2_4d (1 / 60 : ℝ) ≤ 67 / 2000 := by
    unfold optQ2_4d
    have hn : 2 * (1 / 60 : ℝ) + B_rat_ub (1 / 60 : ℝ) ≤ 67 / 2000 := by
      unfold B_rat_ub; norm_num
    linarith
  have hb2_ub : B_sharp (optQ2_4d (1 / 60 : ℝ)) ≤ B_rat_ub (67 / 2000 : ℝ) :=
    (B_sharp_mono ho2_0 hq2_ub (by linarith)).trans
      (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
  have hq1_ub : optQ1_4d (1 / 60 : ℝ) ≤ 169 / 2500 := by
    unfold optQ1_4d
    have hn : 2 * (67 / 2000 : ℝ) + B_rat_ub (67 / 2000 : ℝ) ≤ 169 / 2500 := by
      unfold B_rat_ub; norm_num
    linarith
  have hb1_ub : B_sharp (optQ1_4d (1 / 60 : ℝ)) ≤ B_rat_ub (169 / 2500 : ℝ) :=
    (B_sharp_mono ho1_0 hq1_ub (by linarith)).trans
      (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
  have hq0_ub : optQ0_4d (1 / 60 : ℝ) ≤ 1377 / 10000 := by
    unfold optQ0_4d
    have hn : 2 * (169 / 2500 : ℝ) + B_rat_ub (169 / 2500 : ℝ) ≤ 1377 / 10000 := by
      unfold B_rat_ub; norm_num
    linarith
  have hq0_25 : optQ0_4d (1 / 60 : ℝ) ≤ 2 / 5 := by linarith
  have hf_ub : F_4d_opt (1 / 60 : ℝ) ≤ 40 * (1 / 60 : ℝ) ^ 2 := by
    unfold F_4d_opt
    have hb := (B_sharp_mono ho0_0 hq0_ub (by linarith)).trans
      (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
    have hn : B_rat_ub (1377 / 10000 : ℝ) ≤ 40 * (1 / 60 : ℝ) ^ 2 := by
      unfold B_rat_ub; norm_num
    linarith
  exact ⟨hq0_25, hq0_25.trans_lt hlog2, hf_ub⟩

/-- **`OSBC5c'` (`F_4d_opt_le_sq_of_le_one_sixtieth`).** `F_4d_opt A ≤ 40 A²` for
    `0 ≤ A ≤ 1 / 60`. -/
theorem F_4d_opt_le_sq_of_le_one_sixtieth {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 60) :
    F_4d_opt A ≤ 40 * A ^ 2 := by
  obtain ⟨-, hq0_lt, hf⟩ := bar_4d_opt_at_one_sixtieth
  obtain ⟨-, -, -, hzF⟩ := optQ_zero_osbc
  exact le_sq_of_secondOrder_osbc (by norm_num : (0 : ℝ) < 1 / 60)
    (starShaped_optQ0_4d_and_secondOrder_F_4d_opt (by norm_num : (0 : ℝ) ≤ 1 / 60) hq0_lt).2
    hzF hf hA0 hA

/-- The defect depends on the coupling through `max β 0` (the definition clamps it). -/
private lemma swapDefect4D_clamp_osbc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : ℕ) :
    swapDefect4D G s β N = swapDefect4D G s (max β 0) N := by
  unfold swapDefect4D
  rw [max_eq_left (le_max_right β 0)]

/-- **`OSBC5d` (`swapDefect4D_double_le_F_4d_opt`), THE DOUBLING MAP AT EVERY COUPLING AND EVERY
    SIDE.** For every compact group, every `β : ℝ` and every `N : ℕ`: where
    `optQ0_4d` of the defect of the side `N` is at most `log 2`, the defect of the side `2 N` is
    at most `F_4d_opt` of it. (`wilson4D_opt_box_facts` asks `0 ≤ β` and `N > 0`; the defect
    clamps the coupling at `0` and vanishes at the side `0`.) No hypothesis on the measure. -/
theorem swapDefect4D_double_le_F_4d_opt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hq0 : optQ0_4d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤
      F_4d_opt (swapDefect4D G (charPlaq G R) β N) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hz : swapDefect4D G (charPlaq G R) β 0 = 0 := by simp [swapDefect4D]
    rw [hN0, Nat.mul_zero, hz]
    exact (optQ_nonneg (le_refl (0 : ℝ))).2.2.2
  · have hNe : NeZero N := ⟨hNpos.ne'⟩
    rw [swapDefect4D_clamp_osbc G (charPlaq G R) β N] at hq0
    rw [swapDefect4D_clamp_osbc G (charPlaq G R) β N,
      swapDefect4D_clamp_osbc G (charPlaq G R) β (2 * N)]
    obtain ⟨-, -, hdbl⟩ := wilson4D_opt_box_facts G R (le_max_right β 0) N
    exact hdbl hq0

/-- **`OSBC5e` (`swapDefect4D_double_le_sq_of_le_one_fortyfifth`).** At every coupling and every
    side: a defect of at most `1 / 45` at `(β, N)` gives
    `swapDefect4D (β, 2 N) ≤ (171 / 4) swapDefect4D (β, N)²`. (`InterfaceICrit.hdoub` has `68` at
    the bar `1 / 80`.) -/
theorem swapDefect4D_double_le_sq_of_le_one_fortyfifth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤
      171 / 4 * (swapDefect4D G (charPlaq G R) β N) ^ 2 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq0, hsq⟩ := F_4d_opt_le_sq_of_le_one_fortyfifth hA0 hA
  exact (swapDefect4D_double_le_F_4d_opt G R β N
    (hq0.trans two_fifths_lt_log_two.le)).trans hsq

/-- **`OSBC5e'` (`swapDefect4D_double_le_sq_of_le_one_sixtieth`).** At every coupling and every
    side: a defect of at most `1 / 60` at `(β, N)` gives
    `swapDefect4D (β, 2 N) ≤ 40 swapDefect4D (β, N)²`: the hypothesis `hE2` of
    `ConstructiveCrossoverAndTreeRG4D.theorem_E2_one_step_and_direct_cold_bar_80` for Wilson's
    measure. -/
theorem swapDefect4D_double_le_sq_of_le_one_sixtieth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 60) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤
      40 * (swapDefect4D G (charPlaq G R) β N) ^ 2 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  have hA45 : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45 := hA.trans (by norm_num)
  have hq0 : optQ0_4d (swapDefect4D G (charPlaq G R) β N) ≤ 2 / 5 :=
    (F_4d_opt_le_sq_of_le_one_fortyfifth hA0 hA45).1
  exact (swapDefect4D_double_le_F_4d_opt G R β N
    (hq0.trans two_fifths_lt_log_two.le)).trans (F_4d_opt_le_sq_of_le_one_sixtieth hA0 hA)

/-- One step of the quadratic recursion with the constant `171 / 4`. -/
private lemma quad_step_osbc {A0 A1 a b : ℝ} (hA0 : 0 ≤ A0) (hA0a : A0 ≤ a)
    (h : A1 ≤ 171 / 4 * A0 ^ 2) (hab : 171 / 4 * a ^ 2 ≤ b) : A1 ≤ b := by
  have hsq : A0 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hA0 hA0a 2
  have hm : (171 / 4 : ℝ) * A0 ^ 2 ≤ 171 / 4 * a ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by norm_num)
  exact h.trans (hm.trans hab)

/-- **`OSBC5f` (`swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`), FROM THE BAR `1 / 45` TO
    THE BAR `1 / 80`.** At every coupling and every side: a defect of at most `1 / 45` at
    `(β, N)` gives a defect of at most `1 / 80` at `(β, 16 N)`. Four doublings, through `19 / 900`,
    `191 / 10000`, `156 / 10000`. (The library's `Klitys.swapDefect4D_double_of_le_seventy_five`
    passes from `1 / 75` to `1 / 80` in one doubling.) -/
theorem swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) :
    swapDefect4D G (charPlaq G R) β (16 * N) ≤ 1 / 80 := by
  have IC := interfaceICrit_swapDefect4D_char G R
  have h0 : 0 ≤ swapDefect4D G (charPlaq G R) β N := IC.hA_nonneg β N
  have h1 : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 19 / 900 :=
    quad_step_osbc h0 hA
      (swapDefect4D_double_le_sq_of_le_one_fortyfifth G R β N hA) (by norm_num)
  have h1_0 : 0 ≤ swapDefect4D G (charPlaq G R) β (2 * N) := IC.hA_nonneg β (2 * N)
  have h1_45 : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 45 := h1.trans (by norm_num)
  have h2 : swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤ 191 / 10000 :=
    quad_step_osbc h1_0 h1
      (swapDefect4D_double_le_sq_of_le_one_fortyfifth G R β (2 * N) h1_45) (by norm_num)
  have h2_0 : 0 ≤ swapDefect4D G (charPlaq G R) β (2 * (2 * N)) := IC.hA_nonneg β (2 * (2 * N))
  have h2_45 : swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤ 1 / 45 :=
    h2.trans (by norm_num)
  have h3 : swapDefect4D G (charPlaq G R) β (2 * (2 * (2 * N))) ≤ 156 / 10000 :=
    quad_step_osbc h2_0 h2
      (swapDefect4D_double_le_sq_of_le_one_fortyfifth G R β (2 * (2 * N)) h2_45) (by norm_num)
  have h3_0 : 0 ≤ swapDefect4D G (charPlaq G R) β (2 * (2 * (2 * N))) :=
    IC.hA_nonneg β (2 * (2 * (2 * N)))
  have h3_45 : swapDefect4D G (charPlaq G R) β (2 * (2 * (2 * N))) ≤ 1 / 45 :=
    h3.trans (by norm_num)
  have h4 : swapDefect4D G (charPlaq G R) β (2 * (2 * (2 * (2 * N)))) ≤ 1 / 80 :=
    quad_step_osbc h3_0 h3
      (swapDefect4D_double_le_sq_of_le_one_fortyfifth G R β (2 * (2 * (2 * N))) h3_45)
      (by norm_num)
  have e : 16 * N = 2 * (2 * (2 * (2 * N))) := by ring
  rw [e]
  exact h4

/-- **`OSBC5g` (`unboundedCold_bar_one_fortyfifth_iff`), `(UNB)` AT THE BAR `1 / 45`.**
    The proposition that `UnboundedCold (swapDefect4D G (charPlaq G R))` unfolds to (cold boxes,
    at the bar `1 / 80`, at couplings as large as asked) holds if and only if the same holds at
    the bar `1 / 45`. It is stated unfolded so that this module stays below
    `UnboundedColdCouplings4D` in the import order; the probe states it with `UnboundedCold`. -/
theorem unboundedCold_bar_one_fortyfifth_iff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) :
    (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
        swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) ↔
      (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
        swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) := by
  constructor
  · intro h B
    obtain ⟨β, hβ, N, hN, hA⟩ := h B
    exact ⟨β, hβ, N, hN, hA.trans (by norm_num)⟩
  · intro h B
    obtain ⟨β, hβ, N, hN, hA⟩ := h B
    exact ⟨β, hβ, 16 * N, Nat.mul_pos (by norm_num) hN,
      swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β N hA⟩

/-! ## Section 6 (`OSBC6`): Consumers: the Rung and the Walk at a Wider Constant, Additive Chains -/

/-- **`OSBC6a` (`swapDefect4D_rung_of_defect_comparison_wide`), D36 AT THE CONSTANT `200 / 81`.**
    With a defect of at most `1 / 900` at `(β, N)` and the comparison of the two exact defects on
    the slice `(4N)³` at the constant `200 / 81` (the library's
    `TraceRung.swapDefect4D_rung_of_defect_comparison_bar` asks `25 / 18`), the side `32 N` is
    cold at `β'`: the side `2 N` has a defect of at most `1 / 45` at `β'`, and `OSBC5f` passes to
    `1 / 80` at sixteen times that side. The comparison stays a hypothesis. -/
theorem swapDefect4D_rung_of_defect_comparison_wide
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hcomp : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G R β' (2 * N) (slice4 N) ≤
        200 / 81 * exactAxis0Defect G R β N (slice4 N)) :
    swapDefect4D G (charPlaq G R) β' (32 * N) ≤ 1 / 80 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hA
  have h := swapDefect4D_rung_of_defect_comparison G R hβ hβ' N
    (by norm_num : (0 : ℝ) ≤ 200 / 81) hq1 hcomp
  have h2 : (200 / 81 : ℝ) * q0_4d (swapDefect4D G (charPlaq G R) β N) ≤
      200 / 81 * (9 / 1000) := mul_le_mul_of_nonneg_left hq0 (by norm_num)
  have h45 : swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 45 := by linarith
  have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β' (2 * N) h45
  have e : 32 * N = 16 * (2 * N) := by ring
  rw [e]
  exact h16

/-- **`OSBC6b` (`walk_of_defect_comparison_wide`), D37 AT THE CONSTANT `200 / 81`.**
    As `TraceRung.walk_of_defect_comparison`, with the comparison at the constant `200 / 81` at
    each step and each side whose defect is at most `aW 4`: an `InterfaceIBase` at `βs J` of side
    `512^J L_star`. -/
theorem walk_of_defect_comparison_wide
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G C.rep (βs (j + 1)) (2 * N) (slice4 N) ≤
        200 / 81 * exactAxis0Defect G C.rep (βs j) N (slice4 N)) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 512 ^ J * L_star := by
  have hzero : ∀ x : ℝ, swapDefect4D G C.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 32) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    change swapDefect4D G C.wilsonPlaq (βs (j + 1)) (32 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0, Nat.mul_zero, hzero]
      norm_num
    · have hNe : NeZero N := ⟨hNpos.ne'⟩
      exact swapDefect4D_rung_of_defect_comparison_wide G C.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA aW_four_le) (hcomp j hj N hA)
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G C βs 4
    (fun _ ↦ 32) (fun _ ↦ 0) L_star J hL (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  refine ⟨I, ?_⟩
  rw [hI, W9Walk.sideW_const]
  norm_num

/-- **`OSBC6c` (`cold_sides_of_additive_chain_under_one_fortyfifth`), AN ADDITIVE CHAIN KEPT UNDER
    `1 / 45`.** Couplings `βs m` and sides `S m`, a defect of at most `a₀` at `(βs 0, S 0)`,
    additive steps asked only where the defect is at most `1 / 45`, and partial sums
    `a₀ + ε 0 + … + ε (m - 1) ≤ 1 / 45`: then every defect `(βs m, S m)` is under its partial sum,
    and every side `16 (S m)` is cold at `βs m`. (A chain kept under `1 / 80` has the budget
    `1 / 80 - a₀`; this one has `1 / 45 - a₀`.) The steps stay hypotheses. -/
theorem cold_sides_of_additive_chain_under_one_fortyfifth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (βs : ℕ → ℝ) (S : ℕ → ℕ) (ε : ℕ → ℝ) {a₀ : ℝ}
    (hbase : swapDefect4D G (charPlaq G R) (βs 0) (S 0) ≤ a₀)
    (hstep : ∀ m, swapDefect4D G (charPlaq G R) (βs m) (S m) ≤ 1 / 45 →
      swapDefect4D G (charPlaq G R) (βs (m + 1)) (S (m + 1)) ≤
        swapDefect4D G (charPlaq G R) (βs m) (S m) + ε m)
    (hbudget : ∀ m, a₀ + ∑ i ∈ Finset.range m, ε i ≤ 1 / 45) (m : ℕ) :
    swapDefect4D G (charPlaq G R) (βs m) (S m) ≤ a₀ + ∑ i ∈ Finset.range m, ε i ∧
      swapDefect4D G (charPlaq G R) (βs m) (16 * S m) ≤ 1 / 80 := by
  have hchain : ∀ n, swapDefect4D G (charPlaq G R) (βs n) (S n) ≤
      a₀ + ∑ i ∈ Finset.range n, ε i := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, add_zero]
      exact hbase
    | succ n ih =>
      have hs := hstep n (ih.trans (hbudget n))
      rw [Finset.sum_range_succ]
      linarith
  exact ⟨hchain m, swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R (βs m) (S m)
    ((hchain m).trans (hbudget m))⟩

/-- **`OSBC6d` (`cold_rungs_of_additive_chain_under_one_fortyfifth`), THE SAME ON THE RUNGS
    `13^m M`.** The sides `13^m (16 M)` (the rungs of the base side `16 M`) are cold at `βs m`. -/
theorem cold_rungs_of_additive_chain_under_one_fortyfifth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (βs : ℕ → ℝ) (M : ℕ) (ε : ℕ → ℝ) {a₀ : ℝ}
    (hbase : swapDefect4D G (charPlaq G R) (βs 0) M ≤ a₀)
    (hstep : ∀ m, swapDefect4D G (charPlaq G R) (βs m) (13 ^ m * M) ≤ 1 / 45 →
      swapDefect4D G (charPlaq G R) (βs (m + 1)) (13 ^ (m + 1) * M) ≤
        swapDefect4D G (charPlaq G R) (βs m) (13 ^ m * M) + ε m)
    (hbudget : ∀ m, a₀ + ∑ i ∈ Finset.range m, ε i ≤ 1 / 45) (m : ℕ) :
    swapDefect4D G (charPlaq G R) (βs m) (13 ^ m * (16 * M)) ≤ 1 / 80 := by
  have hbase' : swapDefect4D G (charPlaq G R) (βs 0) (13 ^ 0 * M) ≤ a₀ := by
    rw [pow_zero, one_mul]
    exact hbase
  have h := (cold_sides_of_additive_chain_under_one_fortyfifth G R βs (fun n ↦ 13 ^ n * M) ε
    hbase' hstep hbudget m).2
  have e : 13 ^ m * (16 * M) = 16 * (13 ^ m * M) := by ring
  rw [e]
  exact h

end

end Aperanton.OptimalFourDimSymBoxContraction4D
