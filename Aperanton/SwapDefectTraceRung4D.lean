/-
  Aperanton/SwapDefectTraceRung4D.lean -- THE RUNG OF THE LATTICE WALK FROM ONE COMPARISON OF TWO
  NORMALISED TRACES: NO DERIVATIVE, NO COUNT OF LEVELS, NO HALF-TIME HYPOTHESIS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  sections 20, 20.1, 22 and 24 (staked before their statements, commits ca7fb0c5c6, 00b955a356,
  1993e8ca98 and 65e068245c); predictions D25 to D38.

  WHAT WAS READ IN THE KERNEL.  `boxHalf4D L = (L, 2L, 2L, 2L)`: the defect `swapDefect4D β L`
  is the defect at the time `L` over the slice `(2L)³`.  Line 6 of the proof of
  `SwapDefectSpine.seven_step_4d_bound` bounds, inside that proof, the defect at the time `L`
  over the slice `(4L)³` by `q0_4d A`, about `8A`.  That defect bounds the half-time sum of the
  doubled box ABSOLUTELY, and the rung needs no more.  CORRECTED (the page's 22.1): it does not
  give the level theorem of `GibbsLogSlopeLevels` its hypothesis, which is the half-time sum
  RELATIVE to the full-time sum of the same box; that hypothesis is open as it was.

  For a truncation `K`, a slice `M`, a coupling `β ≥ 0`: `normTrace β K n = (∑ λ_iⁿ)/λ₀ⁿ`, the
  truncated partition function at the time `n` over `M` divided by the `n`-th power of the
  largest eigenvalue of the Gram slice.  It is one plus the excited trace.

  D25.  `six_step_4d_halfbox_bound`: the sixth line as a statement.
  D26.  `polyPartition4D_eq_pow_mul_normTrace`, `polyAxis0Defect_eq_normTrace`, `normTrace_facts`:
        the level form of a truncation.  NOT NEW: `Aperanton.WilsonExcitedTrace4D.poly_family`
        and `poly_excited_trace_window` hold it with a chosen top index; this is the same content
        with no chosen index.  `two_mul_le_of_defect_scalar` (`2 S (1 - A)² ≤ A`) is half of that
        window's upper bound `S ≤ e^A - 1` at a small defect.
  D27.  `polyAxis0Defect_rung`: if `normTrace β' K (2L) ≤ normTrace β K L` and the truncated
        defect `D` at `(β, L)` is under one, the truncated defect at `(β', 2L)` is at most
        `D/(1 - D)²`.
  D28.  `exactAxis0Defect_rung`: the same for the exact defect, the comparison asked of every
        large truncation.  The truncation goes to its limit in the conclusion.
  D29.  `q0_4d_le_of_le_bar` (`A ≤ 1/900`: `q0_4d A ≤ 9/1000`), `q0_4d_le_of_le_cold`
        (`A ≤ 1/80`: `q0_4d A ≤ 104/1000`), `phi_le_bar`, `phi_mono`, `aW_four_le`.
  D30.  `swapDefect4D_rung_of_trace_comparison`: a defect of at most `1/900` at `(β, N)` and the
        comparison on the slice `(4N)³` give a cold box `2N` at `β'`.
  D31.  `walk_of_trace_comparison`: Theorem W at four doublings with the side factor two, its
        rung supplied by D30: an `InterfaceIBase` at `βs J` of side `32^J L_star`.
  D32.  `normTrace_double_le_of_ratio_sq_le`: a bijection of the indices with
        `(λ'_{σ i}/λ'₀)² ≤ λ_i/λ₀` gives the comparison (no gap more than halves).
  D33.  `halfTime_trace_eventually_le`: where the box `N` is cold, the excited trace at the time
        `N` over the slice `(4N)³` -- the half-time sum of the box `2N` -- is at most `7/100` for
        every large truncation, whatever `N`.
  D34.  `normTrace_double_le_self`: the comparison holds at `β' = β`.
  D35.  `halfTime_sum_eventually_le`: D33 in the form of `WilsonExcitedTrace4D.poly_family` --
        for every decidable equality on the index and every index `i₀` of the largest eigenvalue,
        `∑_{i ≠ i₀} √((λ_i/λ_{i₀})^(2N)) ≤ 7/100` -- through `eigenvalues_eq_gramEig` and
        `sum_erase_ratio_pow_eq`, the dictionary between the two packagings.
  D36.  `swapDefect4D_rung_of_defect_comparison` (and `_bar`): the rung restated against the
        half-time defect.  If `exactAxis0Defect β' (2N) (4N)³ ≤ C · exactAxis0Defect β N (4N)³`,
        then `swapDefect4D β' (2N) ≤ C · q0_4d (swapDefect4D β N)`; at the bar `1/900` with
        `C = 25/18` the box `2N` is cold.  CORRECTED (the page's section 26): this is a
        RESTATEMENT and adds no reach.  The left side of its hypothesis is `swapDefect4D β' (2N)`
        itself (the first clause of `kernel_box_facts`), so the hypothesis is Theorem W's own
        rung with a smaller right side.  The minimal open statement of the walk is that rung,
        the hypothesis `hrung` of `W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk`.
  D37.  `walk_of_defect_comparison`: the walk of D31 from that hypothesis (the same remark).
  D38.  `B_sharp_le_self` (`B♯ x ≤ x` up to `2/5`), `exactAxis0Defect_double_le_self`: the
        comparison of D36 holds at `β' = β` with the constant one.

  The technique is the kernel's own: the positivity of the transfer matrix, the swap identity,
  the doubling law (`W = 0`).

  WHAT THIS IS NOT.  Each comparison -- of the normalised traces (D27 to D31), of the exact
  defects (D36, D37) -- is SUFFICIENT for the rung of Theorem W and neither is needed for it.
  Neither is proved for a lattice at any `β' > β` uniformly in the side.  D34 and D38 give
  them at `β' = β`.  For the traces: D34 gives the comparison at `β' = β`;
  for each side and truncation it then holds on some interval above `β`, and the open statement
  is the uniformity of that interval.  D33 stands where the half-size box is cold and does not
  reach the last cold coupling of the box itself.  The four-dimensional continuum gap is not
  proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectChain
import Aperanton.W9TheoremW

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory

namespace Aperanton.TraceRung

open SwapDefectSpine SwapDefectChain
open Aperanton.LatticeGaugeModel4D

/-! ## D25. The sixth line of the seven-step recursion, as a statement -/

/-- **D25, THE HALF-TIME BOX.**  Under the kernel's two box laws and the symmetry of the axes, the
defect along the axis 3 of the box `(k+2, k+2, k+2, k)` -- the time of the box `k`, over the slice
of the box `k + 1` -- is at most `q0_4d` of the defect of the box `(k+1, k+1, k+1, k)`.  It is line
6 of the proof of `SwapDefectSpine.seven_step_4d_bound`, which keeps it inside that proof. -/
theorem six_step_4d_halfbox_bound (g : Box 4 → ℝ) (hsym : SymBox g) (k : ℕ)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hq1 : q1_3d (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) ≤ Real.log 2) :
    boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k) ≤
      q0_4d (boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)) := by
  set A  := boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k)
  set u  := B_sharp A
  set q2 := 2 * A + u
  set c1 := 2 * u + B_sharp q2
  set q1 := 2 * q2 + c1
  set c2 := 2 * c1 + B_sharp q1
  have hq1_lt : q1 ≤ Real.log 2 := hq1
  have hA0 : 0 ≤ A := hpos 3 _
  have hu0 : 0 ≤ u := B_sharp_nonneg A
  have hq2_0 : 0 ≤ q2 := by positivity
  have hc1_0 : 0 ≤ c1 := by
    change 0 ≤ 2 * u + B_sharp q2
    linarith [B_sharp_nonneg q2]
  have hq2_le : q2 ≤ q1 := by change q2 ≤ 2 * q2 + c1; linarith
  have hA_le  : A  ≤ q2 := by change A ≤ 2 * A + u; linarith
  have hq2_lt : q2 ≤ Real.log 2 := le_trans hq2_le hq1_lt
  have hA_lt  : A  ≤ Real.log 2 := le_trans hA_le hq2_lt
  -- Line 1: D^3(k+1, k+1, k+1, k+1) ≤ u = B_sharp A
  have hb1 : bump (box4 (k + 1) (k + 1) (k + 1) k) 3 1 = box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hL1 : boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) ≤ u := by
    rw [← hb1]; exact hdoub 3 _ hA_lt
  -- Line 2: D^3(k+2, k+1, k+1, k) ≤ q2 = 2A + u (Lemma 2 + swap 0 ↔ 3)
  have hb2 : bump (box4 (k + 1) (k + 1) (k + 1) k) 0 1 = box4 (k + 2) (k + 1) (k + 1) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw03_a : (box4 (k + 1) (k + 1) (k + 1) (k + 1)) ∘ Equiv.swap (0 : Fin 4) 3 =
      box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym03_a : boxDefect g 0 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) (k + 1)) := by
    have := boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0 (box4 (k + 1) (k + 1) (k + 1) (k + 1))
    simpa [hsw03_a] using this
  have hL2 : boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) ≤ q2 := by
    have hl := lemma_2_mixed_upper g (box4 (k + 1) (k + 1) (k + 1) k) (by decide : (0 : Fin 4) ≠ 3) (hpos 0 _)
    rw [hb2, hb1, hsym03_a] at hl
    change boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) ≤ 2 * A + u
    linarith
  -- Line 3: D^3(k+2, k+1, k+1, k+1) ≤ c1 = 2u + B_sharp q2 (Lemma 3 + swap 0 ↔ 3)
  have hb3 : bump (box4 (k + 1) (k + 1) (k + 1) (k + 1)) 0 1 = box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hdec3 : dec (bump (box4 (k + 1) (k + 1) (k + 1) (k + 1)) 3 1) 0 = box4 k (k + 1) (k + 1) (k + 2) := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw03_b : (box4 (k + 2) (k + 1) (k + 1) k) ∘ Equiv.swap (0 : Fin 4) 3 = box4 k (k + 1) (k + 1) (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym03_b : boxDefect g 0 (box4 k (k + 1) (k + 1) (k + 2)) =
      boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k) := by
    have := boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0 (box4 (k + 2) (k + 1) (k + 1) k)
    simpa [hsw03_b] using this
  have hL3 : boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤ c1 := by
    have hd_arg : boxDefect g 0 (dec (bump (box4 (k + 1) (k + 1) (k + 1) (k + 1)) 3 1) 0) ≤ Real.log 2 := by
      rw [hdec3, hsym03_b]; exact le_trans hL2 hq2_lt
    have hl := lemma_3_second_order_sharp g (box4 (k + 1) (k + 1) (k + 1) (k + 1))
      (by decide : (0 : Fin 4) ≠ 3) (by simp [box4]) (hpos 0 _) (hdoub 0 _ hd_arg)
    rw [hb3, hdec3, hsym03_b] at hl
    have hbm : B_sharp (boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) k)) ≤ B_sharp q2 :=
      B_sharp_mono (hpos 3 _) hL2 hq2_lt
    change boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤ 2 * u + B_sharp q2
    linarith
  -- Line 4: D^3(k+2, k+2, k+1, k) ≤ q1 = 2*q2 + c1 (Lemma 2 + swap 1 ↔ 3)
  have hb4 : bump (box4 (k + 2) (k + 1) (k + 1) k) 1 1 = box4 (k + 2) (k + 2) (k + 1) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hb4' : bump (box4 (k + 2) (k + 1) (k + 1) k) 3 1 = box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw13_a : (box4 (k + 2) (k + 1) (k + 1) (k + 1)) ∘ Equiv.swap (1 : Fin 4) 3 =
      box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym13_a : boxDefect g 1 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 2) (k + 1) (k + 1) (k + 1)) := by
    have := boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1 (box4 (k + 2) (k + 1) (k + 1) (k + 1))
    simpa [hsw13_a] using this
  have hL4 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) ≤ q1 := by
    have hl := lemma_2_mixed_upper g (box4 (k + 2) (k + 1) (k + 1) k) (by decide : (1 : Fin 4) ≠ 3) (hpos 1 _)
    rw [hb4, hb4', hsym13_a] at hl
    change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) ≤ 2 * q2 + c1
    linarith
  -- Line 5: D^3(k+2, k+2, k+1, k+1) ≤ c2 = 2*c1 + B_sharp q1 (Lemma 3 + swap 1 ↔ 3)
  have hb5 : bump (box4 (k + 2) (k + 1) (k + 1) (k + 1)) 1 1 = box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hdec5 : dec (bump (box4 (k + 2) (k + 1) (k + 1) (k + 1)) 3 1) 1 = box4 (k + 2) k (k + 1) (k + 2) := by
    ext i; fin_cases i <;> simp [bump, dec, box4]
  have hsw13_b : (box4 (k + 2) (k + 2) (k + 1) k) ∘ Equiv.swap (1 : Fin 4) 3 = box4 (k + 2) k (k + 1) (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym13_b : boxDefect g 1 (box4 (k + 2) k (k + 1) (k + 2)) =
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k) := by
    have := boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1 (box4 (k + 2) (k + 2) (k + 1) k)
    simpa [hsw13_b] using this
  have hL5 : boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤ c2 := by
    have hd_arg : boxDefect g 1 (dec (bump (box4 (k + 2) (k + 1) (k + 1) (k + 1)) 3 1) 1) ≤ Real.log 2 := by
      rw [hdec5, hsym13_b]; exact le_trans hL4 hq1_lt
    have hl := lemma_3_second_order_sharp g (box4 (k + 2) (k + 1) (k + 1) (k + 1))
      (by decide : (1 : Fin 4) ≠ 3) (by simp [box4]) (hpos 1 _) (hdoub 1 _ hd_arg)
    rw [hb5, hdec5, hsym13_b] at hl
    have hbm : B_sharp (boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) k)) ≤ B_sharp q1 :=
      B_sharp_mono (hpos 3 _) hL4 hq1_lt
    change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤ 2 * c1 + B_sharp q1
    linarith
  -- Line 6: D^3(k+2, k+2, k+2, k) ≤ q0 = 2*q1 + c2 (Lemma 2 + swap 2 ↔ 3)
  have hb6 : bump (box4 (k + 2) (k + 2) (k + 1) k) 2 1 = box4 (k + 2) (k + 2) (k + 2) k := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hb6' : bump (box4 (k + 2) (k + 2) (k + 1) k) 3 1 = box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [bump, box4]
  have hsw23_a : (box4 (k + 2) (k + 2) (k + 1) (k + 1)) ∘ Equiv.swap (2 : Fin 4) 3 =
      box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym23_a : boxDefect g 2 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) =
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 1) (k + 1)) := by
    have := boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2 (box4 (k + 2) (k + 2) (k + 1) (k + 1))
    simpa [hsw23_a] using this
  have hl := lemma_2_mixed_upper g (box4 (k + 2) (k + 2) (k + 1) k) (by decide : (2 : Fin 4) ≠ 3) (hpos 2 _)
  rw [hb6, hb6', hsym23_a] at hl
  change boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) k) ≤ 2 * q1 + c2
  linarith

/-! ## D29. The numbers at the bar `1/900` -/

/-- The kernel's private bracket, restated: a rational cap `q ≤ 2/5` and a value of the rational
envelope at `q` bound `B♯` below `q`. -/
theorem B_sharp_le_of_le_cap {x q bhi : ℝ} (hx0 : 0 ≤ x) (hxq : x ≤ q) (hq : q ≤ 2 / 5)
    (hb : B_rat_ub q ≤ bhi) : B_sharp x ≤ bhi :=
  le_trans (B_sharp_mono hx0 hxq (le_trans hq two_fifths_lt_log_two.le))
    (le_trans (B_sharp_le_B_rat_ub (le_trans hx0 hxq) hq) hb)

/-- **D29.**  At a defect of at most `1/900`: `q1_3d A ≤ log 2` and `q0_4d A ≤ 9/1000`. -/
theorem q0_4d_le_of_le_bar {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 900) :
    q1_3d A ≤ Real.log 2 ∧ q0_4d A ≤ 9 / 1000 := by
  have hu : B_sharp A ≤ 7 / 10000000 :=
    B_sharp_le_of_le_cap hA0 hA (by norm_num) (by norm_num [B_rat_ub])
  have hu0 : 0 ≤ B_sharp A := B_sharp_nonneg A
  have hq2_0 : 0 ≤ q2_2d A := by unfold q2_2d; linarith
  have hq2_le : q2_2d A ≤ 223 / 100000 := by unfold q2_2d; linarith
  have hbq2 : B_sharp (q2_2d A) ≤ 25 / 10000000 :=
    B_sharp_le_of_le_cap hq2_0 hq2_le (by norm_num) (by norm_num [B_rat_ub])
  have hbq2_0 : 0 ≤ B_sharp (q2_2d A) := B_sharp_nonneg _
  have hc1_le : F_2d_sharp A ≤ 39 / 10000000 := by unfold F_2d_sharp; linarith
  have hc1_0 : 0 ≤ F_2d_sharp A := by unfold F_2d_sharp; linarith
  have hq1_0 : 0 ≤ q1_3d A := by unfold q1_3d; linarith
  have hq1_le : q1_3d A ≤ 447 / 100000 := by unfold q1_3d; linarith
  have hbq1 : B_sharp (q1_3d A) ≤ 101 / 10000000 :=
    B_sharp_le_of_le_cap hq1_0 hq1_le (by norm_num) (by norm_num [B_rat_ub])
  have hc2_le : F_3d_sharp A ≤ 179 / 10000000 := by unfold F_3d_sharp; linarith
  refine ⟨?_, ?_⟩
  · have h25 : (447 : ℝ) / 100000 ≤ 2 / 5 := by norm_num
    exact le_trans hq1_le (le_trans h25 two_fifths_lt_log_two.le)
  · unfold q0_4d
    linarith

/-- At a cold box (`A ≤ 1/80`): `q1_3d A ≤ log 2` and `q0_4d A ≤ 104/1000`. -/
theorem q0_4d_le_of_le_cold {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 80) :
    q1_3d A ≤ Real.log 2 ∧ q0_4d A ≤ 104 / 1000 := by
  have hu : B_sharp A ≤ 8 / 100000 :=
    B_sharp_le_of_le_cap hA0 hA (by norm_num) (by norm_num [B_rat_ub])
  have hu0 : 0 ≤ B_sharp A := B_sharp_nonneg A
  have hq2_0 : 0 ≤ q2_2d A := by unfold q2_2d; linarith
  have hq2_le : q2_2d A ≤ 251 / 10000 := by unfold q2_2d; linarith
  have hbq2 : B_sharp (q2_2d A) ≤ 33 / 100000 :=
    B_sharp_le_of_le_cap hq2_0 hq2_le (by norm_num) (by norm_num [B_rat_ub])
  have hbq2_0 : 0 ≤ B_sharp (q2_2d A) := B_sharp_nonneg _
  have hc1_le : F_2d_sharp A ≤ 49 / 100000 := by unfold F_2d_sharp; linarith
  have hc1_0 : 0 ≤ F_2d_sharp A := by unfold F_2d_sharp; linarith
  have hq1_0 : 0 ≤ q1_3d A := by unfold q1_3d; linarith
  have hq1_le : q1_3d A ≤ 507 / 10000 := by unfold q1_3d; linarith
  have hbq1 : B_sharp (q1_3d A) ≤ 136 / 100000 :=
    B_sharp_le_of_le_cap hq1_0 hq1_le (by norm_num) (by norm_num [B_rat_ub])
  have hc2_le : F_3d_sharp A ≤ 234 / 100000 := by unfold F_3d_sharp; linarith
  refine ⟨?_, ?_⟩
  · have h25 : (507 : ℝ) / 10000 ≤ 2 / 5 := by norm_num
    exact le_trans hq1_le (le_trans h25 two_fifths_lt_log_two.le)
  · unfold q0_4d
    linarith

/-- `x/(1 - x)² ≤ 1/80` for `0 ≤ x ≤ 9/1000`. -/
theorem phi_le_bar {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9 / 1000) : x / (1 - x) ^ 2 ≤ 1 / 80 := by
  have h1 : 0 < (1 - x) ^ 2 := by
    have : 0 < 1 - x := by linarith
    positivity
  rw [div_le_iff₀ h1]
  nlinarith

/-- `x/(1 - x)²` grows on `[0, 1)`. -/
theorem phi_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x) ^ 2 ≤ y / (1 - y) ^ 2 := by
  have h1y : 0 < 1 - y := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hsq : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ h1y.le (by linarith) 2
  exact div_le_div₀ (le_trans hx0 hxy) hxy (by positivity) hsq

/-- The bar of Theorem W at four doublings is under `1/900`. -/
theorem aW_four_le : W9Walk.aW 4 ≤ 1 / 900 := by
  rw [W9Walk.aW_closed]
  norm_num


/-! ## A scalar form of `2 S (1 - A)² ≤ A` -/

/-- For `0 ≤ Q ≤ S`, `Q ≤ S²` and a defect `A = 2 log (1 + S) - log (1 + Q) < 1`:
`2 S (1 - A)² ≤ A`. -/
theorem two_mul_le_of_defect_scalar {S Q : ℝ} (hS0 : 0 ≤ S) (hQ0 : 0 ≤ Q) (hQS : Q ≤ S)
    (hQS2 : Q ≤ S ^ 2) (hA1 : 2 * Real.log (1 + S) - Real.log (1 + Q) < 1) :
    2 * S * (1 - (2 * Real.log (1 + S) - Real.log (1 + Q))) ^ 2 ≤
      2 * Real.log (1 + S) - Real.log (1 + Q) := by
  have h1S : 0 < 1 + S := by linarith
  have h1Q : 0 < 1 + Q := by linarith
  have h1S2 : 0 < (1 + S) ^ 2 := by positivity
  have hAeq : 2 * Real.log (1 + S) - Real.log (1 + Q) = Real.log ((1 + S) ^ 2 / (1 + Q)) := by
    rw [Real.log_div h1S2.ne' h1Q.ne', Real.log_pow]
    norm_num
  set A : ℝ := 2 * Real.log (1 + S) - Real.log (1 + Q) with hAdef
  have hx : 0 < (1 + S) ^ 2 / (1 + Q) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : ((1 + S) ^ 2 / (1 + Q))⁻¹ = (1 + Q) / (1 + S) ^ 2 := inv_div _ _
  rw [hinv, ← hAeq] at hlog
  have ha : S ≤ A * (1 + S) := by
    have hq1 : (1 + Q) / (1 + S) ^ 2 ≤ (1 + S) / (1 + S) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) h1S2.le
    have e : (1 + S) / (1 + S) ^ 2 = 1 / (1 + S) := by
      rw [sq, div_mul_eq_div_div, div_self h1S.ne']
    rw [e] at hq1
    have hA_ge : 1 - 1 / (1 + S) ≤ A := by linarith
    have e2 : (1 - 1 / (1 + S)) * (1 + S) = S := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right hA_ge h1S.le
    linarith
  have hb : 2 * S ≤ A * (1 + S) ^ 2 := by
    have hq2 : (1 + Q) / (1 + S) ^ 2 ≤ (1 + S ^ 2) / (1 + S) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) h1S2.le
    have hA_ge : 1 - (1 + S ^ 2) / (1 + S) ^ 2 ≤ A := by linarith
    have e2 : (1 - (1 + S ^ 2) / (1 + S) ^ 2) * (1 + S) ^ 2 = 2 * S := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right hA_ge h1S2.le
    linarith
  have h1A : 0 < 1 - A := by linarith
  have hc : (1 + S) * (1 - A) ≤ 1 := by nlinarith
  have hc0 : 0 ≤ (1 + S) * (1 - A) := by positivity
  have hc2 : ((1 + S) * (1 - A)) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hc0 hc 2
    simpa using this
  have hA0 : 0 ≤ A := by
    have : 0 ≤ A * (1 + S) ^ 2 := le_trans (by positivity) hb
    by_contra hneg
    have hneg' : A < 0 := not_le.mp hneg
    nlinarith
  calc 2 * S * (1 - A) ^ 2 ≤ A * (1 + S) ^ 2 * (1 - A) ^ 2 :=
        mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = A * ((1 + S) * (1 - A)) ^ 2 := by ring
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hc2 hA0
    _ = A := mul_one A

section Truncation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## D26. The level form of a truncation, as a statement -/

/-- The eigenvalues of the Gram slice of a truncation (the transfer matrix of the slice `M` at the
degree `K`), with the classical decidable equality on its index. -/
noncomputable def gramEig (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) : SliceMode M d K → ℝ :=
  letI : DecidableEq (SliceMode M d K) := Classical.decEq _
  (gramSlice_isHermitian G M R β (K := K)).eigenvalues

/-- The largest eigenvalue of the Gram slice: the vacuum's. -/
noncomputable def gramTopEig (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) : ℝ :=
  (Finset.univ : Finset (SliceMode M d K)).sup' ⟨fun _ ↦ default, Finset.mem_univ _⟩
    (gramEig G M R β K)

/-- The normalised trace `T_β(n) = (∑ λ_iⁿ)/λ₀ⁿ`: one plus the excited trace at the time `n`. -/
noncomputable def normTrace (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K n : ℕ) : ℝ :=
  (∑ i : SliceMode M d K, (gramEig G M R β K i) ^ n) / (gramTopEig G M R β K) ^ n

lemma gramEig_nonneg (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (i : SliceMode M d K) : 0 ≤ gramEig G M R β K i := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  exact gramSlice_eigenvalues_nonneg G M R β i

lemma gramEig_le_top (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (i : SliceMode M d K) : gramEig G M R β K i ≤ gramTopEig G M R β K :=
  Finset.le_sup' (gramEig G M R β K) (Finset.mem_univ i)

lemma exists_gramEig_eq_top (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    ∃ i₀ : SliceMode M d K, gramEig G M R β K i₀ = gramTopEig G M R β K := by
  obtain ⟨i₀, _, h⟩ := Finset.exists_mem_eq_sup'
    (⟨fun _ ↦ default, Finset.mem_univ _⟩ : (Finset.univ : Finset (SliceMode M d K)).Nonempty)
    (gramEig G M R β K)
  exact ⟨i₀, h.symm⟩

/-- The truncated partition function at the time `n` over the slice `M` is the `n`-th power sum
of the eigenvalues of the Gram slice. -/
lemma polyPartition4D_eq_sum_gramEig {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n : ℕ) (hn : 0 < n) :
    letI : NeZero n := ⟨hn.ne'⟩
    polyPartition4D G R β K (cons4 n M) = ∑ i : SliceMode M d K, (gramEig G M R β K i) ^ n := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [polyPartition4D_eq_trace_pow G R hβ m M,
    Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (gramSlice_isHermitian G M R β (K := K)) (m + 1)]
  rfl

lemma gramTopEig_pos {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) : 0 < gramTopEig G M R β K := by
  by_contra hneg
  have hle : gramTopEig G M R β K ≤ 0 := not_lt.mp hneg
  have hsum : ∑ i : SliceMode M d K, (gramEig G M R β K i) ^ 1 ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by
      rw [pow_one]
      exact le_trans (gramEig_le_top G M R β K i) hle
  have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
  rw [polyPartition4D_eq_sum_gramEig G R hβ M 1 one_pos] at h1
  linarith

/-- **D26.**  `Z_K(β; n | M) = λ₀ⁿ · T_β(n)`. -/
lemma polyPartition4D_eq_pow_mul_normTrace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n : ℕ) (hn : 0 < n) :
    letI : NeZero n := ⟨hn.ne'⟩
    polyPartition4D G R β K (cons4 n M) =
      (gramTopEig G M R β K) ^ n * normTrace G M R β K n := by
  have hlam := gramTopEig_pos G R hβ M K
  have h := polyPartition4D_eq_sum_gramEig G R (K := K) hβ M n hn
  rw [h]
  unfold normTrace
  rw [mul_div_cancel₀ _ (pow_pos hlam n).ne']

/-- The excited part of the normalised trace: nonnegative, and at the doubled time at most itself
and at most its square. -/
lemma normTrace_facts {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K L : ℕ) :
    0 ≤ normTrace G M R β K L - 1 ∧ 0 ≤ normTrace G M R β K (2 * L) - 1 ∧
      normTrace G M R β K (2 * L) - 1 ≤ normTrace G M R β K L - 1 ∧
      normTrace G M R β K (2 * L) - 1 ≤ (normTrace G M R β K L - 1) ^ 2 := by
  classical
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  set q : SliceMode M d K → ℝ := fun i ↦ gramEig G M R β K i / gramTopEig G M R β K with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (gramEig_nonneg G M R β K i) hlam.le
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ (div_le_one hlam).mpr (gramEig_le_top G M R β K i)
  have hqi₀ : q i₀ = 1 := by
    simp only [hq]
    rw [hi₀, div_self hlam.ne']
  have hT : ∀ n : ℕ, normTrace G M R β K n = 1 + ∑ i ∈ Finset.univ.erase i₀, (q i) ^ n := by
    intro n
    have h1 : normTrace G M R β K n = ∑ i : SliceMode M d K, (q i) ^ n := by
      unfold normTrace
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hq]
      rw [div_pow]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hqi₀, one_pow]
  set r : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.univ.erase i₀, (q i) ^ n with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n ↦ Finset.sum_nonneg fun i _ ↦ pow_nonneg (hq0 i) n
  have hpow : ∀ i ∈ Finset.univ.erase i₀, (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := fun i _ ↦ by ring
  have hr2 : r (2 * L) = ∑ i ∈ Finset.univ.erase i₀, ((q i) ^ L) ^ 2 := by
    simp only [hr]
    exact Finset.sum_congr rfl hpow
  have hle1 : r (2 * L) ≤ r L := by
    rw [hr2]
    exact SwapDefectSpine.sum_sq_le_sum_of_le_one _ (fun i ↦ (q i) ^ L)
      (fun i _ ↦ pow_nonneg (hq0 i) L) (fun i _ ↦ pow_le_one₀ (hq0 i) (hq1 i))
  have hle2 : r (2 * L) ≤ (r L) ^ 2 := by
    rw [hr2]
    exact SwapDefectSpine.sum_sq_le_sq_sum _ (fun i ↦ (q i) ^ L)
      (fun i _ ↦ pow_nonneg (hq0 i) L)
  have e1 : normTrace G M R β K L - 1 = r L := by rw [hT L]; simp [hr]
  have e2 : normTrace G M R β K (2 * L) - 1 = r (2 * L) := by rw [hT (2 * L)]; simp [hr]
  rw [e1, e2]
  exact ⟨hr0 L, hr0 (2 * L), hle1, hle2⟩

/-- **D26, the defect.**  The truncated defect at the time `L` is
`2 log T_β(L) - log T_β(2L)`. -/
lemma polyAxis0Defect_eq_normTrace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero L := ⟨hL.ne'⟩
    polyAxis0Defect G R β K L M =
      2 * Real.log (normTrace G M R β K L) - Real.log (normTrace G M R β K (2 * L)) := by
  have : NeZero L := ⟨hL.ne'⟩
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have : NeZero (2 * L) := ⟨h2L.ne'⟩
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨hS0, hQ0, -, -⟩ := normTrace_facts G R hβ M K L
  have hT1 : 0 < normTrace G M R β K L := by linarith
  have hT2 : 0 < normTrace G M R β K (2 * L) := by linarith
  have hZ1 := polyPartition4D_eq_pow_mul_normTrace G R (K := K) hβ M L hL
  have hZ2 := polyPartition4D_eq_pow_mul_normTrace G R (K := K) hβ M (2 * L) h2L
  unfold polyAxis0Defect
  rw [hZ1, hZ2, Real.log_mul (pow_pos hlam L).ne' hT1.ne',
    Real.log_mul (pow_pos hlam (2 * L)).ne' hT2.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

/-! ## D27. The rung of a truncation from one comparison of two normalised traces -/

/-- **D27.**  If `T_{β'}(2L) ≤ T_β(L)` and the truncated defect `D` at `(β, L)` is under one, the
truncated defect at `(β', 2L)` is at most `D/(1 - D)²`. -/
theorem polyAxis0Defect_rung {d K : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hcomp : normTrace G M R β' K (2 * L) ≤ normTrace G M R β K L)
    (hD : letI : NeZero L := ⟨hL.ne'⟩; polyAxis0Defect G R β K L M < 1) :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
    polyAxis0Defect G R β' K (2 * L) M ≤
      polyAxis0Defect G R β K L M / (1 - polyAxis0Defect G R β K L M) ^ 2 := by
  have : NeZero L := ⟨hL.ne'⟩
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have : NeZero (2 * L) := ⟨h2L.ne'⟩
  have e := polyAxis0Defect_eq_normTrace G R (K := K) hβ L hL M
  have e' := polyAxis0Defect_eq_normTrace G R (K := K) hβ' (2 * L) h2L M
  obtain ⟨hS0, hQ0, hQS, hQS2⟩ := normTrace_facts G R hβ M K L
  obtain ⟨hS0', hQ0', -, -⟩ := normTrace_facts G R hβ' M K (2 * L)
  set D : ℝ := polyAxis0Defect G R β K L M with hDdef
  set S : ℝ := normTrace G M R β K L - 1 with hSdef
  set Q : ℝ := normTrace G M R β K (2 * L) - 1 with hQdef
  have eS : normTrace G M R β K L = 1 + S := by simp [hSdef]
  have eQ : normTrace G M R β K (2 * L) = 1 + Q := by simp [hQdef]
  have hDform : D = 2 * Real.log (1 + S) - Real.log (1 + Q) := by rw [← eS, ← eQ]; exact e
  have hD1 : 2 * Real.log (1 + S) - Real.log (1 + Q) < 1 := by rw [← hDform]; exact hD
  have hkey := two_mul_le_of_defect_scalar hS0 hQ0 hQS hQS2 hD1
  rw [← hDform] at hkey
  have h1D : 0 < (1 - D) ^ 2 := by
    have : 0 < 1 - D := by linarith
    positivity
  have h2S : 2 * S ≤ D / (1 - D) ^ 2 := by
    rw [le_div_iff₀ h1D]
    exact hkey
  -- the defect at (β', 2L) is at most twice its excited trace
  have hT' : 0 < normTrace G M R β' K (2 * L) := by linarith
  have hT4' : 1 ≤ normTrace G M R β' K (2 * (2 * L)) := by linarith
  have hlog4 : 0 ≤ Real.log (normTrace G M R β' K (2 * (2 * L))) := Real.log_nonneg hT4'
  have hlog2 : Real.log (normTrace G M R β' K (2 * L)) ≤ normTrace G M R β' K (2 * L) - 1 :=
    Real.log_le_sub_one_of_pos hT'
  have hstep : polyAxis0Defect G R β' K (2 * L) M ≤ 2 * (normTrace G M R β' K (2 * L) - 1) := by
    rw [e']
    linarith
  calc polyAxis0Defect G R β' K (2 * L) M ≤ 2 * (normTrace G M R β' K (2 * L) - 1) := hstep
    _ ≤ 2 * S := by simp only [hSdef]; linarith
    _ ≤ D / (1 - D) ^ 2 := h2S

/-! ## D28. The rung of the exact defect: the truncation goes to its limit in the conclusion -/

/-- **D28.**  If the comparison of D27 holds for every large truncation and the exact defect `D`
at `(β, L)` is under one, the exact defect at `(β', 2L)` is at most `D/(1 - D)²`. -/
theorem exactAxis0Defect_rung {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hcomp : ∀ᶠ K : ℕ in atTop, normTrace G M R β' K (2 * L) ≤ normTrace G M R β K L)
    (hD : letI : NeZero L := ⟨hL.ne'⟩; exactAxis0Defect G R β L M < 1) :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
    exactAxis0Defect G R β' (2 * L) M ≤
      exactAxis0Defect G R β L M / (1 - exactAxis0Defect G R β L M) ^ 2 := by
  have : NeZero L := ⟨hL.ne'⟩
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have : NeZero (2 * L) := ⟨h2L.ne'⟩
  have ht1 := tendsto_polyAxis0Defect G R hβ L M
  have ht2 := tendsto_polyAxis0Defect G R hβ' (2 * L) M
  have hev1 : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K L M < 1 :=
    ht1.eventually (gt_mem_nhds hD)
  have hev : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β' K (2 * L) M ≤
      polyAxis0Defect G R β K L M / (1 - polyAxis0Defect G R β K L M) ^ 2 := by
    filter_upwards [hev1, hcomp] with K h1 hc
    exact polyAxis0Defect_rung G R hβ hβ' L hL M hc h1
  have hne : (1 - exactAxis0Defect G R β L M) ^ 2 ≠ 0 := by
    have : 0 < 1 - exactAxis0Defect G R β L M := by linarith
    positivity
  have hcont : ContinuousAt (fun x : ℝ ↦ x / (1 - x) ^ 2) (exactAxis0Defect G R β L M) :=
    ContinuousAt.div continuousAt_id ((continuousAt_const.sub continuousAt_id).pow 2) hne
  exact le_of_tendsto_of_tendsto ht2 (hcont.tendsto.comp ht1) hev

end Truncation


section Rung

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## D32. No gap more than halving is enough -/

lemma normTrace_eq_sum (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K n : ℕ) :
    normTrace G M R β K n =
      ∑ i : SliceMode M d K, (gramEig G M R β K i / gramTopEig G M R β K) ^ n := by
  unfold normTrace
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow]

/-- **D32.**  If a bijection `σ` of the indices of the Gram slice has
`(λ'_{σ i}/λ'₀)² ≤ λ_i/λ₀` for every `i` (no gap of the spectrum at `β'` is under half the gap it
is matched with at `β`), then `T_{β'}(2n) ≤ T_β(n)` at every time `n`.  A top index at `β'` is
then matched with a top index at `β`, with no clause asking it. -/
theorem normTrace_double_le_of_ratio_sq_le (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β β' : ℝ) (K : ℕ) (σ : SliceMode M d K ≃ SliceMode M d K)
    (hσ : ∀ i, (gramEig G M R β' K (σ i) / gramTopEig G M R β' K) ^ 2 ≤
      gramEig G M R β K i / gramTopEig G M R β K) (n : ℕ) :
    normTrace G M R β' K (2 * n) ≤ normTrace G M R β K n := by
  rw [normTrace_eq_sum, normTrace_eq_sum]
  calc ∑ i : SliceMode M d K, (gramEig G M R β' K i / gramTopEig G M R β' K) ^ (2 * n)
      = ∑ i : SliceMode M d K,
          (gramEig G M R β' K (σ i) / gramTopEig G M R β' K) ^ (2 * n) :=
        (Equiv.sum_comp σ
          (fun i ↦ (gramEig G M R β' K i / gramTopEig G M R β' K) ^ (2 * n))).symm
    _ = ∑ i : SliceMode M d K,
          ((gramEig G M R β' K (σ i) / gramTopEig G M R β' K) ^ 2) ^ n :=
        Finset.sum_congr rfl fun i _ ↦ pow_mul _ 2 n
    _ ≤ ∑ i : SliceMode M d K, (gramEig G M R β K i / gramTopEig G M R β K) ^ n :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (sq_nonneg _) (hσ i) n

/-! ## D34. The comparison at one coupling -/

/-- **D34.**  At one coupling `β ≥ 0` the comparison holds at every time: `T_β(2n) ≤ T_β(n)`,
because every ratio of the Gram slice is at most one.  So the hypothesis of D27 to D31 holds at
`β' = β`; what is open is how far above `β` it goes on holding. -/
theorem normTrace_double_le_self {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K n : ℕ) :
    normTrace G M R β K (2 * n) ≤ normTrace G M R β K n := by
  have hlam := gramTopEig_pos G R hβ M K
  refine normTrace_double_le_of_ratio_sq_le G M R β β K (Equiv.refl _) (fun i ↦ ?_) n
  have h0 : 0 ≤ gramEig G M R β K i / gramTopEig G M R β K :=
    div_nonneg (gramEig_nonneg G M R β K i) hlam.le
  have h1 : gramEig G M R β K i / gramTopEig G M R β K ≤ 1 :=
    (div_le_one hlam).mpr (gramEig_le_top G M R β K i)
  rw [Equiv.refl_apply, sq]
  calc gramEig G M R β K i / gramTopEig G M R β K * (gramEig G M R β K i / gramTopEig G M R β K)
      ≤ gramEig G M R β K i / gramTopEig G M R β K * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = gramEig G M R β K i / gramTopEig G M R β K := mul_one _

/-! ## The kernel's boxes at one coupling -/

/-- The slice of the doubled box: the cube of side `4 N`. -/
def slice4 (N : ℕ) : Fin 3 → ℕ := fun _ ↦ 4 * N

instance instNeZeroSlice4 (N : ℕ) [NeZero N] (a : Fin 3) : NeZero (slice4 N a) :=
  ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩

/-- **THE KERNEL'S BOXES AT ONE COUPLING.**  For `β ≥ 0` and a side `N > 0`: the defect of the box
`2N` is the axis-0 defect at the time `2N` over the slice `(4N)³`; the axis-0 defect at the time
`N` over that slice is nonnegative; and it is at most `q0_4d` of the defect of the box `N`, when
`q1_3d` of that defect is at most `log 2` (D25 applied to the kernel's box function).  The locals
of the proof are those of `interfaceICrit_swapDefect4D_char`, where they stand inside one proof. -/
theorem kernel_box_facts {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    swapDefect4D G (charPlaq G R) β (2 * N) = exactAxis0Defect G R β (2 * N) (slice4 N) ∧
    0 ≤ exactAxis0Defect G R β N (slice4 N) ∧
    (SwapDefectChain.q1_3d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2 →
      exactAxis0Defect G R β N (slice4 N) ≤
        SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set s := charPlaq G R
  have hs_inv : ∀ u : G, s u⁻¹ = s u := charPlaq_inv G R
  have hβ_nn : ∀ β : ℝ, 0 ≤ max β 0 := fun β ↦ le_max_right β 0
  -- the kernel's own locals, as they stand in the proof of `interfaceICrit_swapDefect4D_char`
  let sideOf (N : ℕ) (b : SwapDefectSpine.Box 4) (μ : Fin 4) : ℕ := 2 ^ (b μ) * N
  let gBox (β : ℝ) (N : ℕ) [NeZero N] (b : SwapDefectSpine.Box 4) : ℝ :=
    letI : ∀ μ : Fin 4, NeZero (sideOf N b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    Real.log (wilsonPartition4D G s (max β 0) (sideOf N b))
  have hg_sym : ∀ (β : ℝ) (N : ℕ) [NeZero N], SwapDefectSpine.SymBox (gBox β N) := by
    intro β N _ σ b
    have : ∀ μ : Fin 4, NeZero (sideOf N b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    dsimp only [gBox]
    refine congrArg Real.log ?_
    exact wilsonPartition4D_perm_axes G hs_inv (max β 0) (sideOf N b) σ
  have hbox_eq_axis0 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N) (i : Fin 4) (b : SwapDefectSpine.Box 4),
      letI : NeZero N := ⟨hN.ne'⟩
      let L := 2 ^ (b i) * N
      let M : Fin 3 → ℕ := fun a ↦ sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)
      letI : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
      letI : ∀ a, NeZero (M a) := fun a ↦
        ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
      SwapDefectSpine.boxDefect (gBox β N) i b =
        exactAxis0Defect G R (max β 0) L M := by
    intro β N hN i b
    have : NeZero N := ⟨hN.ne'⟩
    set b' := b ∘ Equiv.swap 0 i
    have hb'_0 : b' 0 = b i := by simp [b']
    have hperm_def : SwapDefectSpine.boxDefect (gBox β N) 0 b' =
        SwapDefectSpine.boxDefect (gBox β N) i b := by
      have hp := SwapDefectSpine.boxDefect_perm (hg_sym β N) (Equiv.swap 0 i) 0 b
      simpa [b', Equiv.swap_apply_left] using hp
    rw [← hperm_def]
    unfold SwapDefectSpine.boxDefect exactAxis0Defect
    dsimp only [gBox]
    let L := 2 ^ (b i) * N
    let M : Fin 3 → ℕ := fun a ↦ sideOf N b' (Fin.succ a)
    have : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
    have : ∀ a, NeZero (M a) := fun a ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N b' μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump b' 0 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hside1 : sideOf N b' = cons4 L M := by
      ext μ
      refine Fin.cases ?_ (fun a ↦ rfl) μ
      simp [sideOf, L, hb'_0]
    have hside2 : sideOf N (SwapDefectSpine.bump b' 0 1) = cons4 (2 * L) M := by
      ext μ
      refine Fin.cases ?_ (fun a ↦ ?_) μ
      · simp only [sideOf, SwapDefectSpine.bump, Function.update_self, cons4_zero, hb'_0,
          pow_add, pow_one, L]
        ring
      · simp [sideOf, SwapDefectSpine.bump, M]
    rw [wilsonPartition4D_congr_sides G hside1, wilsonPartition4D_congr_sides G hside2]
  have hswap_eq_box3 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      swapDefect4DClamped G s β N =
        SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0) := by
    intro β N hN
    have : NeZero N := ⟨hN.ne'⟩
    unfold swapDefect4DClamped swapDefect4D
    simp only [hN, ↓reduceDIte]
    unfold SwapDefectSpine.boxDefect
    dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.box4 1 1 1 0) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf N (SwapDefectSpine.box4 1 1 1 0)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 1 1 1 0) 3 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf : wilsonPartition4D G s (max β 0) (boxHalf4D N) =
        wilsonPartition4D G s (max β 0) (sideOf N (SwapDefectSpine.box4 1 1 1 0)) := by
      have heq_perm : (sideOf N (SwapDefectSpine.box4 1 1 1 0)) ∘ Equiv.swap 0 3 = boxHalf4D N := by
        ext μ
        fin_cases μ <;>
          simp [Function.comp_apply, sideOf, SwapDefectSpine.box4, boxHalf4D, Equiv.swap_apply_def]
      have hp := wilsonPartition4D_perm_axes G hs_inv (max β 0)
        (sideOf N (SwapDefectSpine.box4 1 1 1 0)) (Equiv.swap 0 3)
      exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
    have hfull_eq : boxFull4D N =
        sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 1 1 1 0) 3 1) := by
      ext μ
      fin_cases μ <;>
        simp [sideOf, SwapDefectSpine.bump, SwapDefectSpine.box4, boxFull4D, Function.update]
    rw [hhalf, wilsonPartition4D_congr_sides G hfull_eq]
  have hswap2_eq_box3 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      swapDefect4DClamped G s β (2 * N) =
        SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 2 2 2 1) := by
    intro β N hN
    have : NeZero N := ⟨hN.ne'⟩
    have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
    have : NeZero (2 * N) := ⟨h2N.ne'⟩
    unfold swapDefect4DClamped swapDefect4D
    simp only [h2N, ↓reduceDIte]
    unfold SwapDefectSpine.boxDefect
    dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.box4 2 2 2 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf N (SwapDefectSpine.box4 2 2 2 1)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 2 2 2 1) 3 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf2 : wilsonPartition4D G s (max β 0) (boxHalf4D (2 * N)) =
        wilsonPartition4D G s (max β 0) (sideOf N (SwapDefectSpine.box4 2 2 2 1)) := by
      have heq_perm : (sideOf N (SwapDefectSpine.box4 2 2 2 1)) ∘ Equiv.swap 0 3 =
          boxHalf4D (2 * N) := by
        ext μ
        (fin_cases μ <;>
          simp [Function.comp_apply, sideOf, SwapDefectSpine.box4, boxHalf4D,
            Equiv.swap_apply_def]); all_goals ring
      have hp := wilsonPartition4D_perm_axes G hs_inv (max β 0)
        (sideOf N (SwapDefectSpine.box4 2 2 2 1)) (Equiv.swap 0 3)
      exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
    have hfull2_eq : boxFull4D (2 * N) =
        sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 2 2 2 1) 3 1) := by
      ext μ
      fin_cases μ <;>
        (simp only [sideOf, SwapDefectSpine.bump, SwapDefectSpine.box4, boxFull4D,
          Function.update]; simp; ring)
    rw [hhalf2, wilsonPartition4D_congr_sides G hfull2_eq]
  have hpos : ∀ (β : ℝ) (i : Fin 4) (b : SwapDefectSpine.Box 4),
      0 ≤ SwapDefectSpine.boxDefect (gBox β N) i b := by
    intro β i b
    rw [hbox_eq_axis0 β N hN i b]
    exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ (b i) * N)
      (Nat.mul_pos (pow_pos two_pos _) hN) _).1
  have hdoub : ∀ (β : ℝ) (i : Fin 4) (b : SwapDefectSpine.Box 4),
      SwapDefectSpine.boxDefect (gBox β N) i b ≤ Real.log 2 →
        SwapDefectSpine.boxDefect (gBox β N) i (SwapDefectSpine.bump b i 1) ≤
          SwapDefectSpine.B_sharp (SwapDefectSpine.boxDefect (gBox β N) i b) := by
    intro β i b hle_log
    have hM_eq : (fun a : Fin 3 ↦ sideOf N ((SwapDefectSpine.bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) =
        (fun a : Fin 3 ↦ sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)) := by
      ext a
      have hne_i : (Equiv.swap (0 : Fin 4) i) (Fin.succ a) ≠ i := by
        intro heq
        have h0 : Fin.succ a = 0 := (Equiv.swap (0 : Fin 4) i).injective
          (heq.trans (Equiv.swap_apply_left (0 : Fin 4) i).symm)
        exact Fin.succ_ne_zero a h0
      simp [sideOf, SwapDefectSpine.bump, hne_i]
    have hL_eq : 2 ^ (SwapDefectSpine.bump b i 1 i) * N = 2 * (2 ^ (b i) * N) := by
      simp only [SwapDefectSpine.bump, Function.update_self, pow_add, pow_one]
      ring
    have hb1 := hbox_eq_axis0 β N hN i b
    have hb2 := hbox_eq_axis0 β N hN i (SwapDefectSpine.bump b i 1)
    dsimp only at hb1 hb2
    rw [hb1] at hle_log ⊢
    rw [hb2]
    have : NeZero (2 ^ (b i) * N) := ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    have : NeZero (2 * (2 ^ (b i) * N)) :=
      ⟨(Nat.mul_pos two_pos (Nat.mul_pos (pow_pos two_pos _) hN)).ne'⟩
    have : NeZero (2 ^ (SwapDefectSpine.bump b i 1 i) * N) :=
      ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    have : ∀ a : Fin 3, NeZero (sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)) :=
      fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    have : ∀ a : Fin 3, NeZero (sideOf N ((SwapDefectSpine.bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) :=
      fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
    rw [exactAxis0Defect_congr G R (max β 0) hL_eq hM_eq]
    exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ (b i) * N)
      (Nat.mul_pos (pow_pos two_pos _) hN) _).2 hle_log
  -- the half-time box at β is the axis-0 defect at the time N over the slice (4N)³
  have hLh : 2 ^ ((SwapDefectSpine.box4 2 2 2 0) 3) * N = N := by simp [SwapDefectSpine.box4]
  have hMh : (fun a : Fin 3 ↦ sideOf N ((SwapDefectSpine.box4 2 2 2 0) ∘ Equiv.swap 0 3) (Fin.succ a)) =
      slice4 N := by
    ext a
    fin_cases a <;>
      simp [sideOf, SwapDefectSpine.box4, slice4, Equiv.swap_apply_def]
  have h1 := hbox_eq_axis0 β N hN 3 (SwapDefectSpine.box4 2 2 2 0)
  dsimp only at h1
  have : NeZero (2 ^ ((SwapDefectSpine.box4 2 2 2 0) 3) * N) :=
    ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
  have : ∀ a : Fin 3, NeZero (sideOf N ((SwapDefectSpine.box4 2 2 2 0) ∘ Equiv.swap 0 3) (Fin.succ a)) :=
    fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
  rw [exactAxis0Defect_congr G R (max β 0) hLh hMh, max_eq_left hβ] at h1
  -- the box 2N at β is the axis-0 defect at the time 2N over the same slice
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hL2 : 2 ^ ((SwapDefectSpine.box4 2 2 2 1) 3) * N = 2 * N := by simp [SwapDefectSpine.box4]
  have hM2 : (fun a : Fin 3 ↦ sideOf N ((SwapDefectSpine.box4 2 2 2 1) ∘ Equiv.swap 0 3) (Fin.succ a)) =
      slice4 N := by
    ext a
    fin_cases a <;>
      simp [sideOf, SwapDefectSpine.box4, slice4, Equiv.swap_apply_def]
  have h2 := hbox_eq_axis0 β N hN 3 (SwapDefectSpine.box4 2 2 2 1)
  dsimp only at h2
  have : NeZero (2 ^ ((SwapDefectSpine.box4 2 2 2 1) 3) * N) :=
    ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
  have : ∀ a : Fin 3, NeZero (sideOf N ((SwapDefectSpine.box4 2 2 2 1) ∘ Equiv.swap 0 3) (Fin.succ a)) :=
    fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
  rw [exactAxis0Defect_congr G R (max β 0) hL2 hM2, max_eq_left hβ] at h2
  have hsw1 : swapDefect4D G s β N =
      SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0) :=
    hswap_eq_box3 β N hN
  have hsw2 : swapDefect4D G s β (2 * N) =
      SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 2 2 2 1) :=
    hswap2_eq_box3 β N hN
  refine ⟨?_, ?_, ?_⟩
  · rw [hsw2, h2]
  · rw [← h1]
    exact hpos β 3 _
  · intro hq1
    rw [hsw1] at hq1 ⊢
    rw [← h1]
    exact six_step_4d_halfbox_bound (gBox β N) (hg_sym β N) 0 (hpos β) (hdoub β) hq1

/-! ## D30. The rung of the kernel's defect -/

/-- **D30, THE RUNG FROM ONE COMPARISON OF TWO NORMALISED TRACES.**  If the box of side `N` has a
defect of at most `1/900` at `β`, and for every large truncation the normalised trace of the slice
`(4N)³` at `(β', 2N)` is at most that at `(β, N)`, then the box of side `2N` is cold at `β'`.
No derivative is taken and no half-time sum is assumed: the defect at the time `N` over the slice
`(4N)³` is bounded by the kernel's own sixth line. -/
theorem swapDefect4D_rung_of_trace_comparison {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hcomp : ∀ᶠ K : ℕ in atTop,
      normTrace G (slice4 N) R β' K (2 * N) ≤ normTrace G (slice4 N) R β K N) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : NeZero (2 * N) := ⟨(Nat.mul_pos two_pos hN).ne'⟩
  obtain ⟨-, hD0, hDq⟩ := kernel_box_facts G R hβ N
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ' N
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hA
  have hDle : exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000 := le_trans (hDq hq1) hq0
  have hrung := exactAxis0Defect_rung G R hβ hβ' N hN (slice4 N) hcomp (by linarith)
  rw [hdbl]
  calc exactAxis0Defect G R β' (2 * N) (slice4 N)
      ≤ exactAxis0Defect G R β N (slice4 N) / (1 - exactAxis0Defect G R β N (slice4 N)) ^ 2 :=
        hrung
    _ ≤ (9 / 1000 : ℝ) / (1 - 9 / 1000) ^ 2 := phi_mono hD0 hDle (by norm_num)
    _ ≤ 1 / 80 := phi_le_bar (by norm_num) le_rfl

/-! ## D33. The half-time sum where the half-size box is cold -/

/-- **D33, THE HALF-TIME SUM.**  At a coupling `β ≥ 0` at which the box of side `N` is cold, the
axis-0 defect at the time `N` over the slice `(4N)³` is at most `104/1000`, and for every large
truncation the excited trace at the time `N` over that slice -- the half-time sum
`∑_{j ≠ i₀} √((λ_j/λ_{i₀})^(2N))` of the box `2N` -- is at most `7/100`.  The bound does not depend
on `N`.  `Aperanton.WilsonExcitedTrace4D` names a bound of that sum, uniform in the truncation and
in the rung, as not proved; this is one at the couplings where the half-size box is cold. -/
theorem halfTime_trace_eventually_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    exactAxis0Defect G R β N (slice4 N) ≤ 104 / 1000 ∧
      ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K N - 1 ≤ 7 / 100 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨-, hD0, hDq⟩ := kernel_box_facts G R hβ N
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_cold hA0 hA
  have hDle : exactAxis0Defect G R β N (slice4 N) ≤ 104 / 1000 := le_trans (hDq hq1) hq0
  refine ⟨hDle, ?_⟩
  have ht := tendsto_polyAxis0Defect G R hβ N (slice4 N)
  have hev : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K N (slice4 N) < 105 / 1000 :=
    ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with K hK
  obtain ⟨hS0, hQ0, hQS, hQS2⟩ := normTrace_facts G R hβ (slice4 N) K N
  have e := polyAxis0Defect_eq_normTrace G R (K := K) hβ N hN (slice4 N)
  set D : ℝ := polyAxis0Defect G R β K N (slice4 N) with hDdef
  set S : ℝ := normTrace G (slice4 N) R β K N - 1 with hSdef
  set Q : ℝ := normTrace G (slice4 N) R β K (2 * N) - 1 with hQdef
  have eS : normTrace G (slice4 N) R β K N = 1 + S := by simp [hSdef]
  have eQ : normTrace G (slice4 N) R β K (2 * N) = 1 + Q := by simp [hQdef]
  have hDform : D = 2 * Real.log (1 + S) - Real.log (1 + Q) := by rw [← eS, ← eQ]; exact e
  have hD1 : 2 * Real.log (1 + S) - Real.log (1 + Q) < 1 := by rw [← hDform]; linarith
  have hkey := two_mul_le_of_defect_scalar hS0 hQ0 hQS hQS2 hD1
  rw [← hDform] at hkey
  have h1D : (895 / 1000 : ℝ) ^ 2 ≤ (1 - D) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h3 := mul_le_mul_of_nonneg_left h1D (by linarith : (0 : ℝ) ≤ 2 * S)
  have h4 : 2 * S * (895 / 1000 : ℝ) ^ 2 ≤ 105 / 1000 := by linarith
  norm_num at h4
  linarith

/-! ## D31. The walk -/

/-- **D31, THE WALK FROM COMPARISONS OF TRACES.**  An anchor at which a side `L_star` is cold;
couplings `βs j ≥ 0`; at each step `j < J` and each side `N > 0` whose defect at `βs j` is at
most `aW 4`, the comparison of D30 between `βs j` and `βs (j+1)`.  Then for every such `J` there
is an `InterfaceIBase` at `βs J`, of side `32^J L_star`: Theorem W at four doublings with the
side factor two, its rung supplied by D30. -/
theorem walk_of_trace_comparison {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) C.rep (βs (j + 1)) K (2 * N) ≤
        normTrace G (slice4 N) C.rep (βs j) K N) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star := by
  have hzero : ∀ x : ℝ, swapDefect4D G C.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    show swapDefect4D G C.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      rw [Nat.mul_zero, hzero]
      norm_num
    · have : NeZero N := ⟨hNpos.ne'⟩
      exact swapDefect4D_rung_of_trace_comparison G C.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA aW_four_le) (hcomp j hj N hA)
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G C βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) L_star J hL (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  refine ⟨I, ?_⟩
  rw [hI, W9Walk.sideW_const]
  norm_num

end Rung

section Bridge

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## D35. The half-time sum in the form of `WilsonExcitedTrace4D` -/

/-- Under any decidable equality on its index, the eigenvalues of the Gram slice are `gramEig`. -/
lemma eigenvalues_eq_gramEig (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [inst : DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) (β : ℝ) :
    (gramSlice_isHermitian G M R β (K := K)).eigenvalues = gramEig G M R β K := by
  have h : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst h
  rfl

/-- For an index `i₀` of the largest eigenvalue, the sum over the other indices of the `n`-th
powers of the ratios `λ_i/λ_{i₀}` is `normTrace - 1`. -/
lemma sum_erase_ratio_pow_eq (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (i₀ : SliceMode M d K) (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀) (n : ℕ) :
    ∑ i ∈ Finset.univ.erase i₀, (gramEig G M R β K i / gramEig G M R β K i₀) ^ n =
      normTrace G M R β K n - 1 := by
  have htop : gramEig G M R β K i₀ = gramTopEig G M R β K :=
    le_antisymm (gramEig_le_top G M R β K i₀) (Finset.sup'_le _ _ fun i _ ↦ hmax i)
  have hlam := gramTopEig_pos G R hβ M K
  rw [normTrace_eq_sum, htop,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), htop, div_self hlam.ne', one_pow]
  ring

/-- **D35, THE HALF-TIME SUM IN THE FORM OF `WilsonExcitedTrace4D.poly_family`.**  At a coupling
`β ≥ 0` at which the box of side `N` is cold: for every large truncation, every decidable equality
on the index of the Gram slice of the slice `(4N)³`, and every index `i₀` of the largest
eigenvalue, `∑_{i ≠ i₀} √((λ_i/λ_{i₀})^(2N)) ≤ 7/100`.  This is `P w 2` of `poly_family` at the
time `2N` over that slice: the half-time sum of the box `2N`. -/
theorem halfTime_sum_eventually_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 N) d K)]
      (i₀ : SliceMode (slice4 N) d K),
      (∀ i, (gramSlice_isHermitian G (slice4 N) R β (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian G (slice4 N) R β (K := K)).eigenvalues i₀) →
      ∑ i ∈ Finset.univ.erase i₀,
        Real.sqrt (((gramSlice_isHermitian G (slice4 N) R β (K := K)).eigenvalues i /
          (gramSlice_isHermitian G (slice4 N) R β (K := K)).eigenvalues i₀) ^ (2 * N)) ≤
        7 / 100 := by
  filter_upwards [(halfTime_trace_eventually_le G R hβ N hA).2] with K hK
  intro inst i₀ hmax
  rw [eigenvalues_eq_gramEig G (slice4 N) R β] at hmax ⊢
  have hlam := gramTopEig_pos G R hβ (slice4 N) K
  have htop : gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K :=
    le_antisymm (gramEig_le_top G (slice4 N) R β K i₀) (Finset.sup'_le _ _ fun i _ ↦ hmax i)
  have hsqrt : ∀ i : SliceMode (slice4 N) d K,
      Real.sqrt ((gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * N)) =
        (gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ N := by
    intro i
    have h0 : 0 ≤ gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀ :=
      div_nonneg (gramEig_nonneg G (slice4 N) R β K i) (by rw [htop]; exact hlam.le)
    rw [Nat.mul_comm 2 N, pow_mul, Real.sqrt_sq (pow_nonneg h0 N)]
  rw [Finset.sum_congr rfl (fun i _ ↦ hsqrt i),
    sum_erase_ratio_pow_eq G (slice4 N) R hβ i₀ hmax N]
  exact hK

end Bridge

/-! ## D38. The sharp doubling map is under its argument up to `2/5` -/

/-- `B♯(x) ≤ x` for `0 ≤ x ≤ 2/5`: by the kernel's `lemma_M_B_sharp`, `B♯(x)/x²` is at most its
value at `2/5`, which the rational envelope puts under `27/32`. -/
theorem B_sharp_le_self {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 5) : B_sharp x ≤ x := by
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · have h := B_sharp_le_B_rat_ub (le_refl (0 : ℝ)) (by norm_num)
    have hz : B_rat_ub 0 = 0 := by norm_num [B_rat_ub]
    rw [← h0]
    linarith
  · have hM := lemma_M_B_sharp hpos hx two_fifths_lt_log_two
    have hcap : B_sharp (2 / 5) ≤ 135 / 1000 :=
      le_trans (B_sharp_le_B_rat_ub (by norm_num) le_rfl) (by norm_num [B_rat_ub])
    have hx2 : 0 < x ^ 2 := by positivity
    rw [div_le_iff₀ hx2] at hM
    have h2 : B_sharp (2 / 5) / (2 / 5 : ℝ) ^ 2 ≤ 27 / 32 := by
      rw [div_le_iff₀ (by norm_num)]
      have e : (27 / 32 : ℝ) * (2 / 5) ^ 2 = 135 / 1000 := by norm_num
      rw [e]
      exact hcap
    have h3 : B_sharp x ≤ 27 / 32 * x ^ 2 :=
      le_trans hM (mul_le_mul_of_nonneg_right h2 hx2.le)
    have hxx : x ^ 2 ≤ 2 / 5 * x := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hxx (by norm_num : (0 : ℝ) ≤ 27 / 32)]

section Defects

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **D38, THE COMPARISON AT ONE COUPLING.**  For `β ≥ 0`, a time `L > 0` and a slice `M`: if the
exact defect at the time `L` is at most `2/5`, the exact defect at the time `2L` is at most it.
So the hypothesis of D36 holds at `β' = β` with the constant one. -/
theorem exactAxis0Defect_double_le_self {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hD : letI : NeZero L := ⟨hL.ne'⟩; exactAxis0Defect G R β L M ≤ 2 / 5) :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
    exactAxis0Defect G R β (2 * L) M ≤ exactAxis0Defect G R β L M := by
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
  obtain ⟨h0, hdbl⟩ := exactAxis0Defect_bounds G R hβ L hL M
  exact le_trans (hdbl (le_trans hD two_fifths_lt_log_two.le)) (B_sharp_le_self h0 hD)

/-! ## D36. The rung from a comparison of two exact defects on one slice -/

/-- **D36, THE RUNG FROM A COMPARISON OF TWO DEFECTS.**  If, on the slice `(4N)³`, the exact defect
at `(β', 2N)` is at most `C` times the exact defect at `(β, N)`, then the defect of the box `2N`
at `β'` is at most `C · q0_4d` of the defect of the box `N` at `β`.  The hypothesis is one
inequality between four partition functions of Wilson's measure: no truncation, no eigenvalue,
no normalised trace, no derivative. -/
theorem swapDefect4D_rung_of_defect_comparison {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N] {C : ℝ} (hC : 0 ≤ C)
    (hq1 : q1_3d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2)
    (hcomp : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G R β' (2 * N) (slice4 N) ≤ C * exactAxis0Defect G R β N (slice4 N)) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤
      C * q0_4d (swapDefect4D G (charPlaq G R) β N) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  obtain ⟨-, -, hDq⟩ := kernel_box_facts G R hβ N
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ' N
  rw [hdbl]
  exact le_trans hcomp (mul_le_mul_of_nonneg_left (hDq hq1) hC)

/-- **D36 at the bar.**  With a defect of at most `1/900` at `(β, N)` and the comparison at the
constant `25/18`, the box `2N` is cold at `β'`. -/
theorem swapDefect4D_rung_of_defect_comparison_bar {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hcomp : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G R β' (2 * N) (slice4 N) ≤
        25 / 18 * exactAxis0Defect G R β N (slice4 N)) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hA
  have h := swapDefect4D_rung_of_defect_comparison G R hβ hβ' N
    (by norm_num : (0 : ℝ) ≤ 25 / 18) hq1 hcomp
  have h2 : (25 / 18 : ℝ) * q0_4d (swapDefect4D G (charPlaq G R) β N) ≤ 25 / 18 * (9 / 1000) :=
    mul_le_mul_of_nonneg_left hq0 (by norm_num)
  linarith

/-! ## D37. The walk from comparisons of defects -/

/-- **D37, THE WALK FROM COMPARISONS OF DEFECTS.**  As `walk_of_trace_comparison`, with the
hypothesis of D36 at the constant `25/18` at each step and each side whose defect is at most
`aW 4`: an `InterfaceIBase` at `βs J` of side `32^J L_star`. -/
theorem walk_of_defect_comparison {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G C.rep (βs (j + 1)) (2 * N) (slice4 N) ≤
        25 / 18 * exactAxis0Defect G C.rep (βs j) N (slice4 N)) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star := by
  have hzero : ∀ x : ℝ, swapDefect4D G C.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    show swapDefect4D G C.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      rw [Nat.mul_zero, hzero]
      norm_num
    · have : NeZero N := ⟨hNpos.ne'⟩
      exact swapDefect4D_rung_of_defect_comparison_bar G C.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA aW_four_le) (hcomp j hj N hA)
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G C βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) L_star J hL (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  refine ⟨I, ?_⟩
  rw [hI, W9Walk.sideW_const]
  norm_num

end Defects

end Aperanton.TraceRung

#print axioms Aperanton.TraceRung.six_step_4d_halfbox_bound
#print axioms Aperanton.TraceRung.q0_4d_le_of_le_bar
#print axioms Aperanton.TraceRung.q0_4d_le_of_le_cold
#print axioms Aperanton.TraceRung.aW_four_le
#print axioms Aperanton.TraceRung.two_mul_le_of_defect_scalar
#print axioms Aperanton.TraceRung.polyPartition4D_eq_pow_mul_normTrace
#print axioms Aperanton.TraceRung.polyAxis0Defect_eq_normTrace
#print axioms Aperanton.TraceRung.polyAxis0Defect_rung
#print axioms Aperanton.TraceRung.exactAxis0Defect_rung
#print axioms Aperanton.TraceRung.normTrace_double_le_of_ratio_sq_le
#print axioms Aperanton.TraceRung.normTrace_double_le_self
#print axioms Aperanton.TraceRung.kernel_box_facts
#print axioms Aperanton.TraceRung.swapDefect4D_rung_of_trace_comparison
#print axioms Aperanton.TraceRung.halfTime_trace_eventually_le
#print axioms Aperanton.TraceRung.walk_of_trace_comparison
#print axioms Aperanton.TraceRung.halfTime_sum_eventually_le
#print axioms Aperanton.TraceRung.B_sharp_le_self
#print axioms Aperanton.TraceRung.exactAxis0Defect_double_le_self
#print axioms Aperanton.TraceRung.swapDefect4D_rung_of_defect_comparison
#print axioms Aperanton.TraceRung.swapDefect4D_rung_of_defect_comparison_bar
#print axioms Aperanton.TraceRung.walk_of_defect_comparison
