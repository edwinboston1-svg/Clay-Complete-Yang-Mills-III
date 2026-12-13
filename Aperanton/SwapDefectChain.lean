/-
  Aperanton/SwapDefectChain.lean -- THE ROAD'S PLAN, R25.3
    (stakes step22_r25_3_stake.txt and step22_r25_3_add1_stake.txt):
    Formalization of the Campaign Page's 69.4 and 69.31 Swap-Defect Contraction Chain.
-/
import Mathlib
import Aperanton.AnchorNumbers
import Aperanton.SwapDefectSpine

set_option linter.style.header false

/-!
# Swap-Defect Contraction Chain (`69.4` and `69.31`, Road `R25.3`)

1. 2D and 3D `B_sharp` recursions `F_2d_sharp`, `F_3d_sharp` and certified bars at `1/6`,
   `1/22`, `1/80`.
2. `Lemma M` (`69.4`): monotonicity of `B_sharp(x)/x^2` on `(0, log 2)` and `B_map(x)/x^2`
   on `(0, log(4/3)]`.
3. `Lemma C` (`69.4`): `StarShapedOn` / `SecondOrderOn` closure and grid-free
   `F(A) <= c A^2` on `[0, a]`.
4. `Theorem E_sharp` (`69.4`): super-exponential contraction in `d = 2, 3, 4`, full 4D
   box-defect contraction discharging `hq0_lt`, and periodic-cube spectral gap transfer.
5. `Theorem G` (`69.31`): `J`-step crossover walk + `13^m` UV decimation + `PhysicalGapAlong`,
   welding `AnchorNumbers.three_doublings`.
6. Coarse `B_map` Contraction (`Theorem E` of `69.4` at `(1/300, 257)`, rate `1547/10000`).
7. Polymer Gas Convergence (`69.32` `Lemma 3`, `Theorem KP`, and `Corollary`).
8. `Proposition P` (`69.12`), `Theorem S` (`69.31`), and `Theorem I` / `I'` (`69.31`).
-/

namespace SwapDefectChain

/-! ## Section 1. Dimension-Reduced Recursions, Rational Envelope, and Certified Bars -/

noncomputable def q2_2d (A : ℝ) : ℝ :=
  2 * A + SwapDefectSpine.B_sharp A

noncomputable def F_2d_sharp (A : ℝ) : ℝ :=
  2 * SwapDefectSpine.B_sharp A + SwapDefectSpine.B_sharp (q2_2d A)

noncomputable def q1_3d (A : ℝ) : ℝ :=
  2 * q2_2d A + F_2d_sharp A

noncomputable def F_3d_sharp (A : ℝ) : ℝ :=
  2 * F_2d_sharp A + SwapDefectSpine.B_sharp (q1_3d A)

noncomputable def q0_4d (A : ℝ) : ℝ :=
  2 * q1_3d A + F_3d_sharp A

noncomputable def B_rat_ub (x : ℝ) : ℝ :=
  let y := x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4
  let p := y / (2 - y ^ 2 / 2 - y ^ 4 / 6)
  let z := p ^ 2
  z * (2 + z) / (1 + z)

def StarShapedOn (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ a → 0 ≤ f x) ∧
    ∀ x y, 0 < x → x ≤ y → y ≤ a → f x / x ≤ f y / y

def SecondOrderOn (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ a → 0 ≤ f x) ∧
    ∀ x y, 0 < x → x ≤ y → y ≤ a → f x / x ^ 2 ≤ f y / y ^ 2

theorem F_4d_sharp_eq_step (A : ℝ) :
    2 * F_3d_sharp A + SwapDefectSpine.B_sharp (q0_4d A) =
      SwapDefectSpine.F_4d_sharp A := rfl

private theorem exp_sub_one_le_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 5) :
    Real.exp x - 1 ≤ x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 := by
  have hx_abs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    linarith
  have hb := Real.exp_bound hx_abs (n := 4) (by decide)
  have habs := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg hx0] at habs
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) +
      x ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  linarith

theorem two_fifths_lt_log_two : (2 / 5 : ℝ) < Real.log 2 := by
  have hq := exp_sub_one_le_quartic (x := 2 / 5) (by norm_num) (by norm_num)
  have hexp : Real.exp (2 / 5 : ℝ) < 2 := by linarith
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  exact Real.exp_lt_exp.mp (by linarith)

private theorem psi_le_quartic_ub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 3 / 5) :
    SwapDefectSpine.psi y ≤ y / (2 - y ^ 2 / 2 - y ^ 4 / 6) := by
  unfold SwapDefectSpine.psi
  set r := 1 - y ^ 2 / 2 - y ^ 4 / 6
  have hy2 : y ^ 2 ≤ 9 / 25 := by nlinarith
  have hy4_0 : 0 ≤ y ^ 4 := by positivity
  have hy4_le : y ^ 4 ≤ 81 / 625 := by
    have hsq : (y ^ 2) ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg y) hy2 2
    linarith
  have hr0 : 0 ≤ 1 - y ^ 2 / 2 - y ^ 4 / 6 := by linarith
  have hr_sq : r ^ 2 ≤ 1 - y ^ 2 := by
    have hid : (1 - y ^ 2) - r ^ 2 = y ^ 4 * (3 - 6 * y ^ 2 - y ^ 4) / 36 := by
      change (1 - y ^ 2) - (1 - y ^ 2 / 2 - y ^ 4 / 6) ^ 2 = _
      ring
    have hfac : 0 ≤ 3 - 6 * y ^ 2 - y ^ 4 := by linarith
    have hprod : 0 ≤ y ^ 4 * (3 - 6 * y ^ 2 - y ^ 4) / 36 :=
      div_nonneg (mul_nonneg hy4_0 hfac) (by norm_num)
    linarith
  have hr_le_sqrt : 1 - y ^ 2 / 2 - y ^ 4 / 6 ≤ Real.sqrt (1 - y ^ 2) :=
    (Real.sqrt_sq hr0).symm.trans_le (Real.sqrt_le_sqrt hr_sq)
  have hden : 2 - y ^ 2 / 2 - y ^ 4 / 6 ≤ 1 + Real.sqrt (1 - y ^ 2) := by
    linarith
  have hden_pos : 0 < 2 - y ^ 2 / 2 - y ^ 4 / 6 := by
    linarith
  exact div_le_div_of_nonneg_left hy0 hden_pos hden

private theorem two_log_one_add_le_pade {z : ℝ} (hz : 0 ≤ z) :
    2 * Real.log (1 + z) ≤ z * (2 + z) / (1 + z) := by
  have hz1 : 0 < 1 + z := by linarith
  set w := z * (2 + z) / (2 * (1 + z))
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hz (by linarith)) (by positivity)
  have hexp : 1 + w + w ^ 2 / 2 ≤ Real.exp w := Real.quadratic_le_exp_of_nonneg hw0
  have halg : 1 + z ≤ 1 + w + w ^ 2 / 2 := by
    have hid : (1 + w + w ^ 2 / 2) - (1 + z) = z ^ 4 / (8 * (1 + z) ^ 2) := by
      change (1 + (z * (2 + z) / (2 * (1 + z))) +
        (z * (2 + z) / (2 * (1 + z))) ^ 2 / 2) - (1 + z) = _
      field_simp [hz1.ne']
      ring
    have hnn : 0 ≤ z ^ 4 / (8 * (1 + z) ^ 2) := by positivity
    linarith
  have hlog : Real.log (1 + z) ≤ w :=
    (Real.log_le_log hz1 (le_trans halg hexp)).trans_eq (Real.log_exp w)
  have h2w : 2 * w = z * (2 + z) / (1 + z) := by
    change 2 * (z * (2 + z) / (2 * (1 + z))) = z * (2 + z) / (1 + z)
    field_simp [hz1.ne']
  linarith

theorem B_sharp_le_B_rat_ub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 5) :
    SwapDefectSpine.B_sharp x ≤ B_rat_ub x := by
  unfold SwapDefectSpine.B_sharp B_rat_ub
  set η := Real.exp x - 1
  set y := x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4
  have heta0 : 0 ≤ η := by linarith [Real.one_le_exp hx0]
  have heta_le_y : η ≤ y := exp_sub_one_le_quartic hx0 hx1
  have hy0 : 0 ≤ y := le_trans heta0 heta_le_y
  have hx2 : x ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have hx3 : x ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
  have hx4 : x ^ 4 ≤ (2 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
  have hy_le : y ≤ 3 / 5 := by
    change x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 ≤ 3 / 5
    linarith
  have hy_le1 : y ≤ 1 := by linarith
  have hpsi_le : SwapDefectSpine.psi η ≤ y / (2 - y ^ 2 / 2 - y ^ 4 / 6) :=
    le_trans (SwapDefectSpine.psi_mono heta0 heta_le_y hy_le1) (psi_le_quartic_ub hy0 hy_le)
  set p := y / (2 - y ^ 2 / 2 - y ^ 4 / 6)
  have hsq : (SwapDefectSpine.psi η) ^ 2 ≤ p ^ 2 :=
    pow_le_pow_left₀ (SwapDefectSpine.psi_nonneg heta0) hpsi_le 2
  have hpos_eta : 0 < 1 + (SwapDefectSpine.psi η) ^ 2 := by
    linarith [sq_nonneg (SwapDefectSpine.psi η)]
  have hle_p : 1 + (SwapDefectSpine.psi η) ^ 2 ≤ 1 + p ^ 2 := by linarith
  have hlog1 : 2 * Real.log (1 + (SwapDefectSpine.psi η) ^ 2) ≤ 2 * Real.log (1 + p ^ 2) := by
    have hl := Real.log_le_log hpos_eta hle_p
    linarith
  have hlog2 : 2 * Real.log (1 + p ^ 2) ≤ p ^ 2 * (2 + p ^ 2) / (1 + p ^ 2) :=
    two_log_one_add_le_pade (sq_nonneg p)
  exact le_trans hlog1 hlog2

private theorem B_sharp_le_of_le_rat {x q bhi : ℝ}
    (hx0 : 0 ≤ x) (hxq : x ≤ q) (hq : q ≤ 2 / 5) (hb : B_rat_ub q ≤ bhi) :
    SwapDefectSpine.B_sharp x ≤ bhi := by
  have hq_log2 : q ≤ Real.log 2 := le_trans hq two_fifths_lt_log_two.le
  have hmono : SwapDefectSpine.B_sharp x ≤ SwapDefectSpine.B_sharp q :=
    SwapDefectSpine.B_sharp_mono hx0 hxq hq_log2
  have hq0 : 0 ≤ q := le_trans hx0 hxq
  exact le_trans hmono (le_trans (B_sharp_le_B_rat_ub hq0 hq) hb)

theorem bar_2d_sharp :
    q2_2d (1 / 6) ≤ 2 / 5 ∧
      q2_2d (1 / 6) < Real.log 2 ∧
      F_2d_sharp (1 / 6) ≤ (460 / 100) * (1 / 6) ^ 2 := by
  have hu : SwapDefectSpine.B_sharp (1 / 6) ≤ 1665466 / 100000000 :=
    B_sharp_le_of_le_rat (by norm_num) le_rfl (by norm_num) (by norm_num [B_rat_ub])
  have hq2_0 : 0 ≤ q2_2d (1 / 6) := by
    unfold q2_2d
    linarith [SwapDefectSpine.B_sharp_nonneg (1 / 6)]
  set q2_hi : ℝ := 2 * (1 / 6) + 1665466 / 100000000
  have hq2_le : q2_2d (1 / 6) ≤ q2_hi := by
    unfold q2_2d
    linarith
  have hq2_25 : q2_2d (1 / 6) ≤ 2 / 5 := le_trans hq2_le (by norm_num)
  have hbq2 : SwapDefectSpine.B_sharp (q2_2d (1 / 6)) ≤ 9439767 / 100000000 :=
    B_sharp_le_of_le_rat hq2_0 hq2_le (by norm_num) (by norm_num [B_rat_ub])
  refine ⟨hq2_25, lt_of_le_of_lt hq2_25 two_fifths_lt_log_two, ?_⟩
  unfold F_2d_sharp
  linarith

theorem bar_3d_sharp :
    q1_3d (1 / 22) ≤ 2 / 5 ∧
      q1_3d (1 / 22) < Real.log 2 ∧
      F_3d_sharp (1 / 22) ≤ (1749 / 100) * (1 / 22) ^ 2 := by
  have hu : SwapDefectSpine.B_sharp (1 / 22) ≤ 108219 / 100000000 :=
    B_sharp_le_of_le_rat (by norm_num) le_rfl (by norm_num) (by norm_num [B_rat_ub])
  have hq2_0 : 0 ≤ q2_2d (1 / 22) := by
    unfold q2_2d
    linarith [SwapDefectSpine.B_sharp_nonneg (1 / 22)]
  set q2_hi : ℝ := 2 * (1 / 22) + 108219 / 100000000
  have hq2_le : q2_2d (1 / 22) ≤ q2_hi := by
    unfold q2_2d
    linarith
  have hbq2 : SwapDefectSpine.B_sharp (q2_2d (1 / 22)) ≤ 465853 / 100000000 :=
    B_sharp_le_of_le_rat hq2_0 hq2_le (by norm_num) (by norm_num [B_rat_ub])
  set c1_hi : ℝ := 2 * (108219 / 100000000) + 465853 / 100000000
  have hc1_0 : 0 ≤ F_2d_sharp (1 / 22) := by
    unfold F_2d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg (1 / 22),
      SwapDefectSpine.B_sharp_nonneg (q2_2d (1 / 22))]
  have hc1_le : F_2d_sharp (1 / 22) ≤ c1_hi := by
    unfold F_2d_sharp
    linarith
  have hq1_0 : 0 ≤ q1_3d (1 / 22) := by
    unfold q1_3d
    linarith
  set q1_hi : ℝ := 2 * q2_hi + c1_hi
  have hq1_le : q1_3d (1 / 22) ≤ q1_hi := by
    unfold q1_3d
    linarith
  have hq1_25 : q1_3d (1 / 22) ≤ 2 / 5 := le_trans hq1_le (by norm_num)
  have hbq1 : SwapDefectSpine.B_sharp (q1_3d (1 / 22)) ≤ 2247728 / 100000000 :=
    B_sharp_le_of_le_rat hq1_0 hq1_le (by norm_num) (by norm_num [B_rat_ub])
  refine ⟨hq1_25, lt_of_le_of_lt hq1_25 two_fifths_lt_log_two, ?_⟩
  unfold F_3d_sharp
  linarith

theorem bar_4d_sharp :
    q0_4d (1 / 80) ≤ 2 / 5 ∧
      q0_4d (1 / 80) < Real.log 2 ∧
      SwapDefectSpine.F_4d_sharp (1 / 80) ≤ 68 * (1 / 80) ^ 2 := by
  have hu : SwapDefectSpine.B_sharp (1 / 80) ≤ 7914 / 100000000 :=
    B_sharp_le_of_le_rat (by norm_num) le_rfl (by norm_num) (by norm_num [B_rat_ub])
  have hq2_0 : 0 ≤ q2_2d (1 / 80) := by
    unfold q2_2d
    linarith [SwapDefectSpine.B_sharp_nonneg (1 / 80)]
  set q2_hi : ℝ := 2 * (1 / 80) + 7914 / 100000000
  have hq2_le : q2_2d (1 / 80) ≤ q2_hi := by
    unfold q2_2d
    linarith
  have hbq2 : SwapDefectSpine.B_sharp (q2_2d (1 / 80)) ≤ 32259 / 100000000 :=
    B_sharp_le_of_le_rat hq2_0 hq2_le (by norm_num) (by norm_num [B_rat_ub])
  set c1_hi : ℝ := 2 * (7914 / 100000000) + 32259 / 100000000
  have hc1_0 : 0 ≤ F_2d_sharp (1 / 80) := by
    unfold F_2d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg (1 / 80),
      SwapDefectSpine.B_sharp_nonneg (q2_2d (1 / 80))]
  have hc1_le : F_2d_sharp (1 / 80) ≤ c1_hi := by
    unfold F_2d_sharp
    linarith
  have hq1_0 : 0 ≤ q1_3d (1 / 80) := by
    unfold q1_3d
    linarith
  set q1_hi : ℝ := 2 * q2_hi + c1_hi
  have hq1_le : q1_3d (1 / 80) ≤ q1_hi := by
    unfold q1_3d
    linarith
  have hbq1 : SwapDefectSpine.B_sharp (q1_3d (1 / 80)) ≤ 135045 / 100000000 :=
    B_sharp_le_of_le_rat hq1_0 hq1_le (by norm_num) (by norm_num [B_rat_ub])
  set c2_hi : ℝ := 2 * c1_hi + 135045 / 100000000
  have hc2_0 : 0 ≤ F_3d_sharp (1 / 80) := by
    unfold F_3d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg (q1_3d (1 / 80))]
  have hc2_le : F_3d_sharp (1 / 80) ≤ c2_hi := by
    unfold F_3d_sharp
    linarith
  have hq0_0 : 0 ≤ q0_4d (1 / 80) := by
    unfold q0_4d
    linarith
  set q0_hi : ℝ := 2 * q1_hi + c2_hi
  have hq0_le : q0_4d (1 / 80) ≤ q0_hi := by
    unfold q0_4d
    linarith
  have hq0_25 : q0_4d (1 / 80) ≤ 2 / 5 := le_trans hq0_le (by norm_num)
  have hbq0 : SwapDefectSpine.B_sharp (q0_4d (1 / 80)) ≤ 598342 / 100000000 :=
    B_sharp_le_of_le_rat hq0_0 hq0_le (by norm_num) (by norm_num [B_rat_ub])
  refine ⟨hq0_25, lt_of_le_of_lt hq0_25 two_fifths_lt_log_two, ?_⟩
  rw [← F_4d_sharp_eq_step]
  linarith

/-! ## Section 2. Lemma M and Lemma C (`69.4`) -/

private noncomputable def xParam (t : ℝ) : ℝ :=
  2 * Real.log (1 + t) - Real.log (1 + t ^ 2)

private noncomputable def gParam (t : ℝ) : ℝ :=
  2 * Real.log (1 + t ^ 2) / (xParam t) ^ 2

private noncomputable def gDeriv (t : ℝ) : ℝ :=
  let x' := 2 * (1 / (1 + t)) - 2 * t / (1 + t ^ 2)
  ((2 * (2 * t / (1 + t ^ 2))) * (xParam t) ^ 2 -
      (2 * Real.log (1 + t ^ 2)) * ((2 : ℝ) * (xParam t) ^ (2 - 1) * x')) /
    ((xParam t) ^ 2) ^ 2

private theorem xParam_eq_log_div {t : ℝ} (ht : 0 < 1 + t) :
    xParam t = Real.log ((1 + t) ^ 2 / (1 + t ^ 2)) := by
  have ht2 : 0 < 1 + t ^ 2 := by positivity
  rw [Real.log_div (pow_pos ht 2).ne' ht2.ne', Real.log_pow]
  unfold xParam
  push_cast
  ring

private theorem xParam_ge_rat {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t * (1 - t) / (1 + t) ≤ xParam t := by
  have ht_p1 : 0 < 1 + t := by linarith
  have ht_p2 : 0 < 1 + t ^ 2 := by positivity
  set w := 2 * t * (1 - t) / (1 + t)
  have h1mw_eq : 1 - w = (1 - t + 2 * t ^ 2) / (1 + t) := by
    change 1 - 2 * t * (1 - t) / (1 + t) = _
    field_simp [ht_p1.ne']
    ring
  have hden_pos : 0 < 1 - t + 2 * t ^ 2 := by nlinarith
  have h1mw_pos : 0 < 1 - w := by
    rw [h1mw_eq]
    exact div_pos hden_pos ht_p1
  have hexp_neg : 1 - w ≤ (Real.exp w)⁻¹ := by
    have h := Real.add_one_le_exp (-w)
    rw [Real.exp_neg] at h
    linarith
  have hexp_le1 : Real.exp w ≤ (1 + t) / (1 - t + 2 * t ^ 2) := by
    have hmul : (1 - w) * Real.exp w ≤ 1 := by
      have hp := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos w).le
      rw [inv_mul_cancel₀ (Real.exp_pos w).ne'] at hp
      exact hp
    have hdiv : Real.exp w ≤ 1 / (1 - w) := by
      rw [le_div_iff₀ h1mw_pos, mul_comm]
      exact hmul
    have hinv : 1 / (1 - w) = (1 + t) / (1 - t + 2 * t ^ 2) := by
      rw [h1mw_eq]
      field_simp [ht_p1.ne', hden_pos.ne']
    linarith
  have hrat_le : (1 + t) / (1 - t + 2 * t ^ 2) ≤ (1 + t) ^ 2 / (1 + t ^ 2) := by
    rw [div_le_div_iff₀ hden_pos ht_p2]
    have hid : (1 + t) ^ 2 * (1 - t + 2 * t ^ 2) - (1 + t) * (1 + t ^ 2) =
        2 * t ^ 3 * (1 + t) := by ring
    have hpos_cub : 0 < 2 * t ^ 3 * (1 + t) := by positivity
    linarith
  have hexp_le : Real.exp w ≤ (1 + t) ^ 2 / (1 + t ^ 2) := le_trans hexp_le1 hrat_le
  rw [xParam_eq_log_div ht_p1]
  exact (Real.log_exp w).symm.trans_le (Real.log_le_log (Real.exp_pos w) hexp_le)

private theorem hasDerivAt_gParam {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt gParam (gDeriv t) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hp1 : 0 < 1 + t := by linarith
  have hp2 : 0 < 1 + t ^ 2 := by positivity
  have hx_pos : 0 < xParam t := by
    have hw_pos : 0 < 2 * t * (1 - t) / (1 + t) :=
      div_pos (mul_pos (by linarith) (by linarith)) hp1
    exact lt_of_lt_of_le hw_pos (xParam_ge_rat ht0 ht1)
  have h_id : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h_1pt : HasDerivAt (fun s : ℝ => 1 + s) 1 t := h_id.const_add 1
  have h_sq0 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℝ) * t ^ (2 - 1)) t :=
    hasDerivAt_pow 2 t
  have h_sq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert h_sq0 using 1
    ring
  have h_1psq : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := h_sq.const_add 1
  have h_log1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
    h_1pt.log hp1.ne'
  have h_log2 : HasDerivAt (fun s : ℝ => Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t :=
    h_1psq.log hp2.ne'
  have h_x : HasDerivAt xParam (2 * (1 / (1 + t)) - 2 * t / (1 + t ^ 2)) t :=
    (h_log1.const_mul 2).fun_sub h_log2
  have h_num : HasDerivAt (fun s : ℝ => 2 * Real.log (1 + s ^ 2))
      (2 * (2 * t / (1 + t ^ 2))) t := h_log2.const_mul 2
  have h_den : HasDerivAt (fun s : ℝ => (xParam s) ^ 2)
      ((2 : ℝ) * (xParam t) ^ (2 - 1) * (2 * (1 / (1 + t)) - 2 * t / (1 + t ^ 2))) t :=
    h_x.fun_pow 2
  exact h_num.fun_div h_den (pow_ne_zero 2 hx_pos.ne')

private theorem gDeriv_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ gDeriv t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hp1 : 0 < 1 + t := by linarith
  have hp2 : 0 < 1 + t ^ 2 := by positivity
  have hx_ge := xParam_ge_rat ht0 ht1
  have hx_pos : 0 < xParam t :=
    lt_of_lt_of_le (div_pos (mul_pos (by linarith) (by linarith)) hp1) hx_ge
  have hlog_le : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
    have he := Real.add_one_le_exp (t ^ 2)
    exact (Real.log_le_log hp2 (by linarith)).trans_eq (Real.log_exp (t ^ 2))
  have hcore1 : 2 * (1 - t) * Real.log (1 + t ^ 2) ≤ 2 * (1 - t) * t ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_le (by linarith)
  have hcore2 : 2 * (1 - t) * t ^ 2 ≤ t * (1 + t) * xParam t := by
    have hm := mul_le_mul_of_nonneg_left hx_ge (mul_pos ht0 hp1).le
    have hsimp : t * (1 + t) * (2 * t * (1 - t) / (1 + t)) = 2 * (1 - t) * t ^ 2 := by
      field_simp [hp1.ne']
    linarith
  have hcore : 0 ≤ t * (1 + t) * xParam t - 2 * (1 - t) * Real.log (1 + t ^ 2) := by
    linarith
  have hid : gDeriv t =
      (4 * xParam t * (t * (1 + t) * xParam t - 2 * (1 - t) * Real.log (1 + t ^ 2))) /
        ((1 + t) * (1 + t ^ 2) * (xParam t) ^ 4) := by
    unfold gDeriv
    norm_num
    field_simp [hp1.ne', hp2.ne', hx_pos.ne']
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (by positivity) hcore) (by positivity)

theorem lemma_M_B_sharp {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.log 2) :
    SwapDefectSpine.B_sharp x / x ^ 2 ≤ SwapDefectSpine.B_sharp y / y ^ 2 := by
  have hmono : MonotoneOn gParam (Set.Ioo (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun t ht => (hasDerivAt_gParam ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_gParam (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => gDeriv_nonneg (interior_subset ht))
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  set ηx := Real.exp x - 1
  set ηy := Real.exp y - 1
  set tx := SwapDefectSpine.psi ηx
  set ty := SwapDefectSpine.psi ηy
  have heta_x0 : 0 < ηx := by linarith [Real.one_lt_exp_iff.mpr hx]
  have heta_xy : ηx ≤ ηy := by linarith [Real.exp_le_exp.mpr hxy]
  have heta_y1 : ηy < 1 := by linarith [Real.exp_lt_exp.mpr hy]
  have htx0 : 0 < tx := by
    unfold tx SwapDefectSpine.psi
    exact div_pos heta_x0 (by positivity)
  have htx_ty : tx ≤ ty := SwapDefectSpine.psi_mono heta_x0.le heta_xy heta_y1.le
  have hty1 : ty < 1 :=
    lt_of_le_of_lt (SwapDefectSpine.psi_le_self (le_trans heta_x0.le heta_xy)) heta_y1
  have htx1 : tx < 1 := lt_of_le_of_lt htx_ty hty1
  have hx_eq : xParam tx = x := by
    have hinv := SwapDefectSpine.psi_quad_inv heta_x0.le (lt_of_le_of_lt heta_xy heta_y1).le
    have hexp_eq : (1 + tx) ^ 2 / (1 + tx ^ 2) = Real.exp x := by
      have hd : 0 < 1 + tx ^ 2 := by positivity
      have h1 : (1 + tx) ^ 2 / (1 + tx ^ 2) = 1 + (2 * tx) / (1 + tx ^ 2) := by
        field_simp [hd.ne']
        ring
      rw [h1, hinv]
      change 1 + (Real.exp x - 1) = Real.exp x
      ring
    rw [xParam_eq_log_div (by linarith), hexp_eq, Real.log_exp]
  have hy_eq : xParam ty = y := by
    have hinv := SwapDefectSpine.psi_quad_inv (le_trans heta_x0.le heta_xy) heta_y1.le
    have hexp_eq : (1 + ty) ^ 2 / (1 + ty ^ 2) = Real.exp y := by
      have hd : 0 < 1 + ty ^ 2 := by positivity
      have h1 : (1 + ty) ^ 2 / (1 + ty ^ 2) = 1 + (2 * ty) / (1 + ty ^ 2) := by
        field_simp [hd.ne']
        ring
      rw [h1, hinv]
      change 1 + (Real.exp y - 1) = Real.exp y
      ring
    rw [xParam_eq_log_div (by linarith), hexp_eq, Real.log_exp]
  have hgx : gParam tx = SwapDefectSpine.B_sharp x / x ^ 2 := by
    unfold gParam SwapDefectSpine.B_sharp
    rw [hx_eq]
  have hgy : gParam ty = SwapDefectSpine.B_sharp y / y ^ 2 := by
    unfold gParam SwapDefectSpine.B_sharp
    rw [hy_eq]
  rw [← hgx, ← hgy]
  exact hmono ⟨htx0, htx1⟩ ⟨lt_of_lt_of_le htx0 htx_ty, hty1⟩ htx_ty

private noncomputable def hParam (t : ℝ) : ℝ :=
  2 * Real.log (1 + t ^ 2) / (Real.log (1 + t)) ^ 2

private noncomputable def hDeriv (t : ℝ) : ℝ :=
  ((2 * (2 * t / (1 + t ^ 2))) * (Real.log (1 + t)) ^ 2 -
      (2 * Real.log (1 + t ^ 2)) *
        ((2 : ℝ) * (Real.log (1 + t)) ^ (2 - 1) * (1 / (1 + t)))) /
    ((Real.log (1 + t)) ^ 2) ^ 2

private theorem log_one_add_ge_pade {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  have hp : 0 < 2 + t := by linarith
  set w := 2 * t / (2 + t)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hp.le
  have hw1 : w ≤ 2 / 5 := by
    change 2 * t / (2 + t) ≤ 2 / 5
    rw [div_le_div_iff₀ hp (by norm_num)]
    linarith
  have hq := exp_sub_one_le_quartic hw0 hw1
  have hpoly : w + w ^ 2 / 2 + w ^ 3 / 6 + (5 / 96) * w ^ 4 ≤ t := by
    have hid : t - (w + w ^ 2 / 2 + w ^ 3 / 6 + (5 / 96) * w ^ 4) =
        t ^ 3 * (4 / 3 + (11 / 6) * t + t ^ 2) / (2 + t) ^ 4 := by
      change t - ((2 * t / (2 + t)) + (2 * t / (2 + t)) ^ 2 / 2 +
        (2 * t / (2 + t)) ^ 3 / 6 + (5 / 96) * (2 * t / (2 + t)) ^ 4) = _
      field_simp [hp.ne']
      ring
    have hnn : 0 ≤ t ^ 3 * (4 / 3 + (11 / 6) * t + t ^ 2) / (2 + t) ^ 4 := by positivity
    linarith
  have hexp : Real.exp w ≤ 1 + t := by linarith
  exact (Real.log_exp w).symm.trans_le (Real.log_le_log (Real.exp_pos w) hexp)

private theorem hasDerivAt_hParam {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt hParam (hDeriv t) t := by
  have ht0 : 0 < t := ht.1
  have hp1 : 0 < 1 + t := by linarith
  have hp2 : 0 < 1 + t ^ 2 := by positivity
  have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have h_id : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h_1pt : HasDerivAt (fun s : ℝ => 1 + s) 1 t := h_id.const_add 1
  have h_sq0 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℝ) * t ^ (2 - 1)) t :=
    hasDerivAt_pow 2 t
  have h_sq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert h_sq0 using 1
    ring
  have h_1psq : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := h_sq.const_add 1
  have h_log1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
    h_1pt.log hp1.ne'
  have h_log2 : HasDerivAt (fun s : ℝ => Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t :=
    h_1psq.log hp2.ne'
  have h_num : HasDerivAt (fun s : ℝ => 2 * Real.log (1 + s ^ 2))
      (2 * (2 * t / (1 + t ^ 2))) t := h_log2.const_mul 2
  have h_den : HasDerivAt (fun s : ℝ => (Real.log (1 + s)) ^ 2)
      ((2 : ℝ) * (Real.log (1 + t)) ^ (2 - 1) * (1 / (1 + t))) t :=
    h_log1.fun_pow 2
  exact h_num.fun_div h_den (pow_ne_zero 2 hlog_pos.ne')

private theorem hDeriv_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 ≤ hDeriv t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hp1 : 0 < 1 + t := by linarith
  have hp2 : 0 < 1 + t ^ 2 := by positivity
  have hp2t : 0 < 2 + t := by linarith
  have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hpade_up : (1 + t ^ 2) * Real.log (1 + t ^ 2) ≤ t ^ 2 * (2 + t ^ 2) / 2 := by
    have hu := two_log_one_add_le_pade (sq_nonneg t)
    rw [le_div_iff₀ hp2] at hu
    linarith
  have hpade_lo : 2 * t ^ 2 * (1 + t) / (2 + t) ≤ t * (1 + t) * Real.log (1 + t) := by
    have hl := log_one_add_ge_pade ht0 ht1
    have hm := mul_le_mul_of_nonneg_left hl (mul_pos ht0 hp1).le
    have hsimp : t * (1 + t) * (2 * t / (2 + t)) = 2 * t ^ 2 * (1 + t) / (2 + t) := by ring
    linarith
  have hmid : t ^ 2 * (2 + t ^ 2) / 2 ≤ 2 * t ^ 2 * (1 + t) / (2 + t) := by
    rw [div_le_div_iff₀ (by norm_num) hp2t]
    have hid : 2 * t ^ 2 * (1 + t) * 2 - t ^ 2 * (2 + t ^ 2) * (2 + t) =
        t ^ 3 * (2 - 2 * t - t ^ 2) := by ring
    have hfac : 0 < 2 - 2 * t - t ^ 2 := by nlinarith
    have hpos : 0 < t ^ 3 * (2 - 2 * t - t ^ 2) := by positivity
    linarith
  have hcore : 0 ≤ t * (1 + t) * Real.log (1 + t) - (1 + t ^ 2) * Real.log (1 + t ^ 2) := by
    linarith
  have hid : hDeriv t =
      (4 * Real.log (1 + t) *
          (t * (1 + t) * Real.log (1 + t) - (1 + t ^ 2) * Real.log (1 + t ^ 2))) /
        ((1 + t) * (1 + t ^ 2) * (Real.log (1 + t)) ^ 4) := by
    unfold hDeriv
    norm_num
    field_simp [hp1.ne', hp2.ne', hlog_pos.ne']
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (by positivity) hcore) (by positivity)

theorem lemma_M_B_map {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.log (4 / 3)) :
    SwapDefectSpine.B_map x / x ^ 2 ≤ SwapDefectSpine.B_map y / y ^ 2 := by
  have hmono : MonotoneOn hParam (Set.Ioo (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 (1 / 2))
      (fun t ht => (hasDerivAt_hParam ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_hParam (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hDeriv_nonneg (interior_subset ht))
  have h43 : Real.exp (Real.log (4 / 3)) = 4 / 3 := Real.exp_log (by norm_num)
  set tx := Real.exp x - 1
  set ty := Real.exp y - 1
  have htx0 : 0 < tx := by linarith [Real.one_lt_exp_iff.mpr hx]
  have htx_ty : tx ≤ ty := by linarith [Real.exp_le_exp.mpr hxy]
  have hty_le : ty ≤ 1 / 3 := by linarith [Real.exp_le_exp.mpr hy]
  have hty_lt : ty < 1 / 2 := by linarith
  have htx_lt : tx < 1 / 2 := lt_of_le_of_lt htx_ty hty_lt
  have hx_log : Real.log (1 + tx) = x := by
    have h1 : 1 + tx = Real.exp x := by change 1 + (Real.exp x - 1) = _; ring
    rw [h1, Real.log_exp]
  have hy_log : Real.log (1 + ty) = y := by
    have h1 : 1 + ty = Real.exp y := by change 1 + (Real.exp y - 1) = _; ring
    rw [h1, Real.log_exp]
  have hhx : hParam tx = SwapDefectSpine.B_map x / x ^ 2 := by
    unfold hParam SwapDefectSpine.B_map
    rw [hx_log]
  have hhy : hParam ty = SwapDefectSpine.B_map y / y ^ 2 := by
    unfold hParam SwapDefectSpine.B_map
    rw [hy_log]
  rw [← hhx, ← hhy]
  exact hmono ⟨htx0, htx_lt⟩ ⟨lt_of_lt_of_le htx0 htx_ty, hty_lt⟩ htx_ty

private theorem starShaped_mono {q : ℝ → ℝ} {a : ℝ}
    (hq : StarShapedOn q a) (hq0 : q 0 = 0) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hya : y ≤ a) : q x ≤ q y := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [hq0]
    exact hq.1 y (le_trans le_rfl hxy) hya
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hdiv := hq.2 x y hx_pos hxy hya
    have hqy_nn : 0 ≤ q y / y := div_nonneg (hq.1 y hy_pos.le hya) hy_pos.le
    calc
      q x = (q x / x) * x := (div_mul_cancel₀ _ hx_pos.ne').symm
      _ ≤ (q y / y) * x := mul_le_mul_of_nonneg_right hdiv hx_pos.le
      _ ≤ (q y / y) * y := mul_le_mul_of_nonneg_left hxy hqy_nn
      _ = q y := div_mul_cancel₀ _ hy_pos.ne'

private theorem B_sharp_zero : SwapDefectSpine.B_sharp 0 = 0 := by
  unfold SwapDefectSpine.B_sharp SwapDefectSpine.psi
  simp

theorem lemma_C_comp_B_sharp {q : ℝ → ℝ} {a : ℝ}
    (hq : StarShapedOn q a) (hq0 : q 0 = 0) (hqa : q a < Real.log 2) :
    SecondOrderOn (fun x => SwapDefectSpine.B_sharp (q x)) a := by
  refine ⟨fun x _ _ => SwapDefectSpine.B_sharp_nonneg (q x), fun x y hx hxy hya => ?_⟩
  dsimp only
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hqx_nn : 0 ≤ q x := hq.1 x hx.le (le_trans hxy hya)
  have hqx_qy : q x ≤ q y := starShaped_mono hq hq0 hx.le hxy hya
  have hqy_qa : q y ≤ q a := starShaped_mono hq hq0 hy_pos.le hya le_rfl
  have hqy_lt : q y < Real.log 2 := lt_of_le_of_lt hqy_qa hqa
  rcases eq_or_lt_of_le hqx_nn with hqx0 | hqx_pos
  · rw [← hqx0, B_sharp_zero, zero_div]
    exact div_nonneg (SwapDefectSpine.B_sharp_nonneg (q y)) (sq_nonneg y)
  · have hm := lemma_M_B_sharp hqx_pos hqx_qy hqy_lt
    have hq_div := hq.2 x y hx hxy hya
    have hq_sq : (q x / x) ^ 2 ≤ (q y / y) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hqx_pos.le hx.le) hq_div 2
    have hqy_pos : 0 < q y := lt_of_lt_of_le hqx_pos hqx_qy
    have hm_nn : 0 ≤ SwapDefectSpine.B_sharp (q x) / (q x) ^ 2 :=
      div_nonneg (SwapDefectSpine.B_sharp_nonneg (q x)) (sq_nonneg (q x))
    have hbm_nn : 0 ≤ SwapDefectSpine.B_sharp (q y) / (q y) ^ 2 :=
      div_nonneg (SwapDefectSpine.B_sharp_nonneg (q y)) (sq_nonneg (q y))
    have hprod : (SwapDefectSpine.B_sharp (q x) / (q x) ^ 2) * (q x / x) ^ 2 ≤
        (SwapDefectSpine.B_sharp (q y) / (q y) ^ 2) * (q y / y) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hq_sq hbm_nn)
    have hleft : (SwapDefectSpine.B_sharp (q x) / (q x) ^ 2) * (q x / x) ^ 2 =
        SwapDefectSpine.B_sharp (q x) / x ^ 2 := by
      field_simp [hqx_pos.ne', hx.ne']
    have hright : (SwapDefectSpine.B_sharp (q y) / (q y) ^ 2) * (q y / y) ^ 2 =
        SwapDefectSpine.B_sharp (q y) / y ^ 2 := by
      field_simp [hqy_pos.ne', hy_pos.ne']
    linarith [hm_nn]

private theorem lemma_C_id (a : ℝ) : StarShapedOn (fun x => x) a := by
  refine ⟨fun _ hx _ => hx, fun x y hx _hxy _hya => ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx _hxy
  rw [div_self hx.ne', div_self hy.ne']

private theorem lemma_C_second_to_star {f : ℝ → ℝ} {a : ℝ} (hf : SecondOrderOn f a) :
    StarShapedOn f a := by
  refine ⟨hf.1, fun x y hx hxy hya => ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h2 := hf.2 x y hx hxy hya
  have hfy_nn : 0 ≤ f y / y ^ 2 := div_nonneg (hf.1 y hy.le hya) (sq_nonneg y)
  have hprod : (f x / x ^ 2) * x ≤ (f y / y ^ 2) * y :=
    le_trans (mul_le_mul_of_nonneg_right h2 hx.le) (mul_le_mul_of_nonneg_left hxy hfy_nn)
  have hl : (f x / x ^ 2) * x = f x / x := by field_simp [hx.ne']
  have hr : (f y / y ^ 2) * y = f y / y := by field_simp [hy.ne']
  linarith

private theorem lemma_C_two_add_one_star {f g : ℝ → ℝ} {a : ℝ}
    (hf : StarShapedOn f a) (hg : StarShapedOn g a) :
    StarShapedOn (fun x => 2 * f x + g x) a := by
  refine ⟨fun x hx0 hxa => add_nonneg (mul_nonneg (by norm_num) (hf.1 x hx0 hxa))
    (hg.1 x hx0 hxa), fun x y hx hxy hya => ?_⟩
  dsimp only
  have h1 : 2 * (f x / x) ≤ 2 * (f y / y) :=
    mul_le_mul_of_nonneg_left (hf.2 x y hx hxy hya) (by norm_num)
  have h2 : g x / x ≤ g y / y := hg.2 x y hx hxy hya
  have hl : (2 * f x + g x) / x = 2 * (f x / x) + g x / x := by ring
  have hr : (2 * f y + g y) / y = 2 * (f y / y) + g y / y := by ring
  linarith

private theorem lemma_C_two_add_one_second {f g : ℝ → ℝ} {a : ℝ}
    (hf : SecondOrderOn f a) (hg : SecondOrderOn g a) :
    SecondOrderOn (fun x => 2 * f x + g x) a := by
  refine ⟨fun x hx0 hxa => add_nonneg (mul_nonneg (by norm_num) (hf.1 x hx0 hxa))
    (hg.1 x hx0 hxa), fun x y hx hxy hya => ?_⟩
  dsimp only
  have h1 : 2 * (f x / x ^ 2) ≤ 2 * (f y / y ^ 2) :=
    mul_le_mul_of_nonneg_left (hf.2 x y hx hxy hya) (by norm_num)
  have h2 : g x / x ^ 2 ≤ g y / y ^ 2 := hg.2 x y hx hxy hya
  have hl : (2 * f x + g x) / x ^ 2 = 2 * (f x / x ^ 2) + g x / x ^ 2 := by ring
  have hr : (2 * f y + g y) / y ^ 2 = 2 * (f y / y ^ 2) + g y / y ^ 2 := by ring
  linarith

private theorem le_sq_of_secondOrder {f : ℝ → ℝ} {a c A : ℝ}
    (ha : 0 < a) (hf : SecondOrderOn f a) (hf0 : f 0 = 0)
    (hfa : f a ≤ c * a ^ 2) (hA0 : 0 ≤ A) (hAa : A ≤ a) :
    f A ≤ c * A ^ 2 := by
  rcases eq_or_lt_of_le hA0 with rfl | hA_pos
  · rw [hf0]
    norm_num
  · have hdiv := hf.2 A a hA_pos hAa le_rfl
    have hfa_div : f a / a ^ 2 ≤ c := by
      rw [div_le_iff₀ (pow_pos ha 2)]
      exact hfa
    have hA_div : f A / A ^ 2 ≤ c := le_trans hdiv hfa_div
    exact (div_le_iff₀ (pow_pos hA_pos 2)).mp hA_div

private theorem secondOrder_F_2d_sharp {a : ℝ} (_ha : 0 < a) (hq2 : q2_2d a < Real.log 2) :
    SecondOrderOn F_2d_sharp a := by
  have h_id := lemma_C_id a
  have h_a_lt : a < Real.log 2 := by
    have hle : a ≤ q2_2d a := by
      unfold q2_2d
      linarith [SwapDefectSpine.B_sharp_nonneg a]
    exact lt_of_le_of_lt hle hq2
  have hu : SecondOrderOn SwapDefectSpine.B_sharp a :=
    lemma_C_comp_B_sharp h_id rfl h_a_lt
  have hq2_star : StarShapedOn q2_2d a :=
    lemma_C_two_add_one_star h_id (lemma_C_second_to_star hu)
  have hq2_0 : q2_2d 0 = 0 := by unfold q2_2d; rw [B_sharp_zero]; ring
  have hbq2 : SecondOrderOn (fun x => SwapDefectSpine.B_sharp (q2_2d x)) a :=
    lemma_C_comp_B_sharp hq2_star hq2_0 hq2
  exact lemma_C_two_add_one_second hu hbq2

private theorem secondOrder_F_3d_sharp {a : ℝ} (ha : 0 < a) (hq1 : q1_3d a < Real.log 2) :
    SecondOrderOn F_3d_sharp a := by
  have hq2_nn : 0 ≤ q2_2d a := by
    unfold q2_2d
    linarith [SwapDefectSpine.B_sharp_nonneg a]
  have hc1_nn : 0 ≤ F_2d_sharp a := by
    unfold F_2d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg a, SwapDefectSpine.B_sharp_nonneg (q2_2d a)]
  have hq2_le_q1 : q2_2d a ≤ q1_3d a := by
    unfold q1_3d
    linarith
  have hc1 : SecondOrderOn F_2d_sharp a :=
    secondOrder_F_2d_sharp ha (lt_of_le_of_lt hq2_le_q1 hq1)
  have h_id := lemma_C_id a
  have h_a_lt : a < Real.log 2 := by
    have hle : a ≤ q2_2d a := by unfold q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg a]
    exact lt_of_le_of_lt (le_trans hle hq2_le_q1) hq1
  have hu : SecondOrderOn SwapDefectSpine.B_sharp a := lemma_C_comp_B_sharp h_id rfl h_a_lt
  have hq2_star : StarShapedOn q2_2d a :=
    lemma_C_two_add_one_star h_id (lemma_C_second_to_star hu)
  have hq1_star : StarShapedOn q1_3d a :=
    lemma_C_two_add_one_star hq2_star (lemma_C_second_to_star hc1)
  have hq1_0 : q1_3d 0 = 0 := by unfold q1_3d F_2d_sharp q2_2d; simp [B_sharp_zero]
  have hbq1 : SecondOrderOn (fun x => SwapDefectSpine.B_sharp (q1_3d x)) a :=
    lemma_C_comp_B_sharp hq1_star hq1_0 hq1
  exact lemma_C_two_add_one_second hc1 hbq1

private theorem secondOrder_F_4d_sharp_and_q0 {a : ℝ} (ha : 0 < a) (hq0 : q0_4d a < Real.log 2) :
    StarShapedOn q0_4d a ∧ SecondOrderOn SwapDefectSpine.F_4d_sharp a := by
  have hq2_nn : 0 ≤ q2_2d a := by unfold q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg a]
  have hc1_nn : 0 ≤ F_2d_sharp a := by
    unfold F_2d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg a, SwapDefectSpine.B_sharp_nonneg (q2_2d a)]
  have hq1_nn : 0 ≤ q1_3d a := by unfold q1_3d; linarith
  have hc2_nn : 0 ≤ F_3d_sharp a := by
    unfold F_3d_sharp
    linarith [SwapDefectSpine.B_sharp_nonneg (q1_3d a)]
  have hq1_le_q0 : q1_3d a ≤ q0_4d a := by unfold q0_4d; linarith
  have hq2_le_q1 : q2_2d a ≤ q1_3d a := by unfold q1_3d; linarith
  have hc2 : SecondOrderOn F_3d_sharp a :=
    secondOrder_F_3d_sharp ha (lt_of_le_of_lt hq1_le_q0 hq0)
  have hc1 : SecondOrderOn F_2d_sharp a :=
    secondOrder_F_2d_sharp ha (lt_of_le_of_lt (le_trans hq2_le_q1 hq1_le_q0) hq0)
  have h_id := lemma_C_id a
  have h_a_lt : a < Real.log 2 := by
    have hle : a ≤ q2_2d a := by unfold q2_2d; linarith [SwapDefectSpine.B_sharp_nonneg a]
    exact lt_of_le_of_lt (le_trans hle (le_trans hq2_le_q1 hq1_le_q0)) hq0
  have hu : SecondOrderOn SwapDefectSpine.B_sharp a := lemma_C_comp_B_sharp h_id rfl h_a_lt
  have hq2_star : StarShapedOn q2_2d a :=
    lemma_C_two_add_one_star h_id (lemma_C_second_to_star hu)
  have hq1_star : StarShapedOn q1_3d a :=
    lemma_C_two_add_one_star hq2_star (lemma_C_second_to_star hc1)
  have hq0_star : StarShapedOn q0_4d a :=
    lemma_C_two_add_one_star hq1_star (lemma_C_second_to_star hc2)
  have hq0_0 : q0_4d 0 = 0 := by
    unfold q0_4d F_3d_sharp q1_3d F_2d_sharp q2_2d
    simp [B_sharp_zero]
  have hbq0 : SecondOrderOn (fun x => SwapDefectSpine.B_sharp (q0_4d x)) a :=
    lemma_C_comp_B_sharp hq0_star hq0_0 hq0
  have hf4 : SecondOrderOn (fun x => 2 * F_3d_sharp x + SwapDefectSpine.B_sharp (q0_4d x)) a :=
    lemma_C_two_add_one_second hc2 hbq0
  refine ⟨hq0_star, ?_⟩
  have hfun : (fun x => 2 * F_3d_sharp x + SwapDefectSpine.B_sharp (q0_4d x)) =
      SwapDefectSpine.F_4d_sharp := by
    ext x
    exact F_4d_sharp_eq_step x
  rwa [← hfun]

theorem F_2d_sharp_le_sq {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 6) :
    F_2d_sharp A ≤ (460 / 100) * A ^ 2 := by
  have hb := bar_2d_sharp
  have hf0 : F_2d_sharp 0 = 0 := by unfold F_2d_sharp q2_2d; simp [B_sharp_zero]
  exact le_sq_of_secondOrder (by norm_num) (secondOrder_F_2d_sharp (by norm_num) hb.2.1)
    hf0 hb.2.2 hA0 hA

theorem F_3d_sharp_le_sq {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 22) :
    F_3d_sharp A ≤ (1749 / 100) * A ^ 2 := by
  have hb := bar_3d_sharp
  have hf0 : F_3d_sharp 0 = 0 := by
    unfold F_3d_sharp q1_3d F_2d_sharp q2_2d
    simp [B_sharp_zero]
  exact le_sq_of_secondOrder (by norm_num) (secondOrder_F_3d_sharp (by norm_num) hb.2.1)
    hf0 hb.2.2 hA0 hA

theorem F_4d_sharp_le_sq {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 80) :
    SwapDefectSpine.F_4d_sharp A ≤ 68 * A ^ 2 := by
  have hb := bar_4d_sharp
  have hf0 : SwapDefectSpine.F_4d_sharp 0 = 0 := by
    rw [← F_4d_sharp_eq_step]
    unfold q0_4d F_3d_sharp q1_3d F_2d_sharp q2_2d
    simp [B_sharp_zero]
  exact le_sq_of_secondOrder (by norm_num)
    (secondOrder_F_4d_sharp_and_q0 (by norm_num) hb.2.1).2 hf0 hb.2.2 hA0 hA

private theorem q0_4d_le_log_two_of_le_bar {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 80) :
    q0_4d A ≤ Real.log 2 := by
  have hb := bar_4d_sharp
  have hstar := (secondOrder_F_4d_sharp_and_q0 (by norm_num) hb.2.1).1
  have hq0_0 : q0_4d 0 = 0 := by
    unfold q0_4d F_3d_sharp q1_3d F_2d_sharp q2_2d
    simp [B_sharp_zero]
  exact le_trans (starShaped_mono hstar hq0_0 hA0 hA le_rfl) hb.2.1.le

/-! ## Section 3. Theorem E_sharp (`69.4`) and Theorem G (`69.31`) -/

private theorem quad_contraction_seq {a c : ℝ} (hc : 0 < c) (hca : c * a ≤ 1)
    (A : ℕ → ℝ) (hpos : ∀ k, 0 ≤ A k) (hA0 : A 0 ≤ a)
    (hstep : ∀ k, A k ≤ a → A (k + 1) ≤ c * (A k) ^ 2) :
    ∀ k, A k ≤ (c * A 0) ^ (2 ^ k) / c ∧ A k ≤ a := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, pow_one]
    have heq : c * A 0 / c = A 0 := mul_div_cancel_left₀ (A 0) hc.ne'
    exact ⟨heq.ge, hA0⟩
  | succ k ih =>
    have h1 := hstep k ih.2
    have h2 : c * (A k) ^ 2 ≤ c * ((c * A 0) ^ (2 ^ k) / c) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos k) ih.1 2) hc.le
    have hpow : c * ((c * A 0) ^ (2 ^ k) / c) ^ 2 = (c * A 0) ^ (2 ^ (k + 1)) / c := by
      have h2k : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [h2k, pow_mul]
      field_simp [hc.ne']
    have hAk1 : A (k + 1) ≤ (c * A 0) ^ (2 ^ (k + 1)) / c := by linarith
    have hcA0_nn : 0 ≤ c * A 0 := mul_nonneg hc.le (hpos 0)
    have hcA0_le1 : c * A 0 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hA0 hc.le) hca
    have hne : 2 ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by decide)
    have hpow_le : (c * A 0) ^ (2 ^ (k + 1)) ≤ c * A 0 :=
      pow_le_of_le_one hcA0_nn hcA0_le1 hne
    have hbar : (c * A 0) ^ (2 ^ (k + 1)) / c ≤ a := by
      have hd : (c * A 0) ^ (2 ^ (k + 1)) / c ≤ c * A 0 / c :=
        div_le_div_of_nonneg_right hpow_le hc.le
      rw [mul_div_cancel_left₀ (A 0) hc.ne'] at hd
      exact le_trans hd hA0
    exact ⟨hAk1, le_trans hAk1 hbar⟩

theorem theorem_E_sharp_seq_2d (A : ℕ → ℝ)
    (hpos : ∀ k, 0 ≤ A k) (hA0 : A 0 ≤ 1 / 6)
    (hstep : ∀ k, A k ≤ 1 / 6 → A (k + 1) ≤ F_2d_sharp (A k)) :
    ∀ k, A k ≤ ((460 / 100 : ℝ) * A 0) ^ (2 ^ k) / (460 / 100) ∧ A k ≤ 1 / 6 :=
  quad_contraction_seq (by norm_num) (by norm_num) A hpos hA0 fun k hk =>
    le_trans (hstep k hk) (F_2d_sharp_le_sq (hpos k) hk)

theorem theorem_E_sharp_seq_3d (A : ℕ → ℝ)
    (hpos : ∀ k, 0 ≤ A k) (hA0 : A 0 ≤ 1 / 22)
    (hstep : ∀ k, A k ≤ 1 / 22 → A (k + 1) ≤ F_3d_sharp (A k)) :
    ∀ k, A k ≤ ((1749 / 100 : ℝ) * A 0) ^ (2 ^ k) / (1749 / 100) ∧ A k ≤ 1 / 22 :=
  quad_contraction_seq (by norm_num) (by norm_num) A hpos hA0 fun k hk =>
    le_trans (hstep k hk) (F_3d_sharp_le_sq (hpos k) hk)

theorem theorem_E_sharp_seq_4d (A : ℕ → ℝ)
    (hpos : ∀ k, 0 ≤ A k) (hA0 : A 0 ≤ 1 / 80)
    (hstep : ∀ k, A k ≤ 1 / 80 → A (k + 1) ≤ SwapDefectSpine.F_4d_sharp (A k)) :
    ∀ k, A k ≤ (68 * A 0) ^ (2 ^ k) / 68 ∧ A k ≤ 1 / 80 :=
  quad_contraction_seq (by norm_num) (by norm_num) A hpos hA0 fun k hk =>
    le_trans (hstep k hk) (F_4d_sharp_le_sq (hpos k) hk)

theorem theorem_E_sharp_4d (g : SwapDefectSpine.Box 4 → ℝ)
    (hsym : SwapDefectSpine.SymBox g)
    (hpos : ∀ (i : Fin 4) (s : SwapDefectSpine.Box 4), 0 ≤ SwapDefectSpine.boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : SwapDefectSpine.Box 4),
      SwapDefectSpine.boxDefect g i s ≤ Real.log 2 →
        SwapDefectSpine.boxDefect g i (SwapDefectSpine.bump s i 1) ≤
          SwapDefectSpine.B_sharp (SwapDefectSpine.boxDefect g i s))
    (hA0 : SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 1 1 1 0) ≤ 1 / 80) :
    ∀ k : ℕ,
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k) ≤
        (68 * SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 1 1 1 0)) ^ (2 ^ k) / 68 ∧
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k) ≤
        1 / 80 := by
  refine theorem_E_sharp_seq_4d
    (fun k => SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k))
    (fun k => hpos 3 _) hA0 (fun k hk => ?_)
  exact SwapDefectSpine.seven_step_4d_bound g hsym k hpos hdoub
    (q0_4d_le_log_two_of_le_bar (hpos 3 _) hk)

theorem theorem_E_sharp_4d_gap (h : SwapDefectSpine.H1Data) {A0 q : ℝ} {k L0 : ℕ}
    (hA0_pos : 0 < A0) (hA0_bar : A0 ≤ 1 / 80) (hq : 0 < q) (hL0 : 0 < L0)
    (hqt : q ^ (2 ^ k * L0) ≤ h.r_t)
    (hD_le : SwapDefectSpine.swapDefect h.r_t h.r_2t ≤ (68 * A0) ^ (2 ^ k) / 68) :
    Real.log (1 / (68 * A0)) / (L0 : ℝ) ≤ -Real.log q ∧
      (13 / 80 : ℝ) / (L0 : ℝ) ≤ -Real.log q := by
  set t := 2 ^ k * L0
  set D := SwapDefectSpine.swapDefect h.r_t h.r_2t
  have ht_pos : 0 < t := Nat.mul_pos (Nat.two_pow_pos k) hL0
  have hAgap := SwapDefectSpine.theorem_A_gap h hq ht_pos hqt
  have hD0 : 0 ≤ D := (SwapDefectSpine.theorem_A h).1
  have hcA0_pos : 0 < 68 * A0 := mul_pos (by norm_num) hA0_pos
  have hcA0_le1 : 68 * A0 ≤ 1 := by linarith
  have hpow_le : (68 * A0) ^ (2 ^ k) ≤ 68 * A0 :=
    pow_le_of_le_one hcA0_pos.le hcA0_le1 (pow_ne_zero k (by decide))
  have hD_bar : D ≤ 1 / 80 := by linarith
  have hD_25 : D ≤ 2 / 5 := by linarith
  have heta_pos : 0 < Real.exp D - 1 :=
    lt_of_lt_of_le (pow_pos hq t) (le_trans hqt (SwapDefectSpine.theorem_A h).2.2.2)
  have hD2 : D ^ 2 ≤ (1 / 80 : ℝ) * D := by nlinarith
  have hD3 : D ^ 3 ≤ (1 / 80 : ℝ) ^ 2 * D := by
    have hs : D ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ hD0 hD_bar 2
    nlinarith
  have hD4 : D ^ 4 ≤ (1 / 80 : ℝ) ^ 3 * D := by
    have hs : D ^ 3 ≤ (1 / 80 : ℝ) ^ 3 := pow_le_pow_left₀ hD0 hD_bar 3
    nlinarith
  have heta_le_68D : Real.exp D - 1 ≤ 68 * D := by
    have hq4 := exp_sub_one_le_quartic hD0 hD_25
    linarith
  have heta_le_pow : Real.exp D - 1 ≤ (68 * A0) ^ (2 ^ k) := by linarith
  have hlog_le : Real.log (Real.exp D - 1) ≤ Real.log ((68 * A0) ^ (2 ^ k)) :=
    Real.log_le_log heta_pos heta_le_pow
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hL0R_pos : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hL0
  have hdiv_ge : -Real.log ((68 * A0) ^ (2 ^ k)) / (t : ℝ) ≤
      -Real.log (Real.exp D - 1) / (t : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) htR_pos.le
  have hsimp : -Real.log ((68 * A0) ^ (2 ^ k)) / (t : ℝ) =
      Real.log (1 / (68 * A0)) / (L0 : ℝ) := by
    have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    rw [Real.log_pow, one_div, Real.log_inv]
    change -(((2 ^ k : ℕ) : ℝ) * Real.log (68 * A0)) / (((2 ^ k * L0 : ℕ) : ℝ)) = _
    push_cast
    field_simp [hpow_ne, hL0R_pos.ne']
  have h1 : Real.log (1 / (68 * A0)) / (L0 : ℝ) ≤ -Real.log q := by
    linarith
  have hinv_ge : (80 / 68 : ℝ) ≤ 1 / (68 * A0) := by
    rw [div_le_div_iff₀ (by norm_num) hcA0_pos]
    linarith
  have hrate : (13 / 80 : ℝ) ≤ Real.log (1 / (68 * A0)) :=
    le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hinv_ge)
  exact ⟨h1, le_trans (div_le_div_of_nonneg_right hrate hL0R_pos.le) h1⟩

theorem three_doublings_real : (68 * (1 / 80 : ℝ)) ^ 8 / 68 ≤ 1 / 160 := by
  have hnat : (160 * 68 ^ 7 : ℕ) ≤ 80 ^ 8 := AnchorNumbers.three_doublings
  have hreal : (160 : ℝ) * 68 ^ 7 ≤ 80 ^ 8 := by exact_mod_cast hnat
  have hid : (68 * (1 / 80 : ℝ)) ^ 8 / 68 = (68 : ℝ) ^ 7 / 80 ^ 8 := by norm_num
  rw [hid, div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

theorem theorem_G_crossover_and_uv (A : ℝ → ℕ → ℝ)
    (β_step : ℕ → ℝ) (stepUV : ℝ → ℝ) (Δlat : ℕ → ℝ)
    (L_star J : ℕ) (a_UV : ℝ) (hL_star : 0 < L_star) (ha_UV : 0 < a_UV)
    (hS : ∀ L : ℕ, L_star ≤ L → 0 < A (β_step 0) L ∧ A (β_step 0) L ≤ 1 / 80)
    (hdoub8 : ∀ β N, 0 < A β N → A β N ≤ 1 / 80 →
      A β (8 * N) ≤ (68 * A β N) ^ 8 / 68)
    (hR2 : ∀ j < J, ∀ N, 8 ^ (j + 1) * L_star ≤ N →
      A (β_step j) N ≤ 1 / 160 →
        0 < A (β_step (j + 1)) N ∧ A (β_step (j + 1)) N ≤ A (β_step j) N + 1 / 160)
    (hR3 : ∀ β N, 0 < A β N → A β N ≤ 1 / 80 →
      0 < A (stepUV β) (13 * N) ∧ A (stepUV β) (13 * N) ≤ A β N)
    (hGap_lat : ∀ m : ℕ,
      Real.log (1 / (68 * A (stepUV^[m] (β_step J)) (13 ^ m * (8 ^ J * L_star)))) /
        ((13 ^ m * (8 ^ J * L_star) : ℕ) : ℝ) ≤ Δlat m) :
    (∀ m : ℕ, A (stepUV^[m] (β_step J)) (13 ^ m * (8 ^ J * L_star)) ≤ 1 / 80) ∧
      0 < ((13 / 80 : ℝ)) / (((8 ^ J * L_star : ℕ) : ℝ) * a_UV) ∧
      Aperanton.PhysicalGapAlong
        (SwapDefectSpine.decimationScaling13 a_UV ha_UV (fun m => stepUV^[m] (β_step J)))
        Δlat (((13 / 80 : ℝ)) / (((8 ^ J * L_star : ℕ) : ℝ) * a_UV)) := by
  have hwalk : ∀ j ≤ J, ∀ Λ, L_star ≤ Λ →
      0 < A (β_step j) (8 ^ j * Λ) ∧ A (β_step j) (8 ^ j * Λ) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      intro _ Λ hΛ
      simpa using hS Λ hΛ
    | succ j ih =>
      intro hj1 Λ hΛ
      have hj_le : j ≤ J := Nat.le_of_succ_le hj1
      have hj_lt : j < J := Nat.lt_of_succ_le hj1
      obtain ⟨hpos_j, hbar_j⟩ := ih hj_le Λ hΛ
      have h8 := hdoub8 (β_step j) (8 ^ j * Λ) hpos_j hbar_j
      have hpow_le :
          (68 * A (β_step j) (8 ^ j * Λ)) ^ 8 / 68 ≤ (68 * (1 / 80 : ℝ)) ^ 8 / 68 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) 8) (by norm_num)
      have hhalf : A (β_step j) (8 * (8 ^ j * Λ)) ≤ 1 / 160 :=
        le_trans h8 (le_trans hpow_le three_doublings_real)
      have hmul8 : 8 ^ (j + 1) * Λ = 8 * (8 ^ j * Λ) := by rw [pow_succ]; ring
      rw [← hmul8] at hhalf
      have hN_ge : 8 ^ (j + 1) * L_star ≤ 8 ^ (j + 1) * Λ :=
        Nat.mul_le_mul_left (8 ^ (j + 1)) hΛ
      obtain ⟨hp1, hle1⟩ := hR2 j hj_lt (8 ^ (j + 1) * Λ) hN_ge hhalf
      exact ⟨hp1, by linarith⟩
  have hUV0 := hwalk J le_rfl L_star le_rfl
  set L_ss : ℕ := 8 ^ J * L_star
  have hL_ss_pos : 0 < L_ss := Nat.mul_pos (pow_pos (by decide) J) hL_star
  have hseq : ∀ m : ℕ,
      0 < A (stepUV^[m] (β_step J)) (13 ^ m * L_ss) ∧
        A (stepUV^[m] (β_step J)) (13 ^ m * L_ss) ≤ 1 / 80 := by
    intro m
    induction m with
    | zero => simpa using hUV0
    | succ m ih =>
      have hstep := hR3 (stepUV^[m] (β_step J)) (13 ^ m * L_ss) ih.1 ih.2
      have h13 : 13 ^ (m + 1) * L_ss = 13 * (13 ^ m * L_ss) := by rw [pow_succ]; ring
      have hiter : stepUV^[m + 1] (β_step J) = stepUV (stepUV^[m] (β_step J)) :=
        Function.iterate_succ_apply' stepUV m (β_step J)
      rw [h13, hiter]
      exact ⟨hstep.1, le_trans hstep.2 ih.2⟩
  have hL_ssR_pos : (0 : ℝ) < (L_ss : ℝ) := Nat.cast_pos.mpr hL_ss_pos
  refine ⟨fun m => (hseq m).2, div_pos (by norm_num) (mul_pos hL_ssR_pos ha_UV), ?_⟩
  intro m
  obtain ⟨hAm_pos, hAm_bar⟩ := hseq m
  have hcAm_pos : 0 < 68 * A (stepUV^[m] (β_step J)) (13 ^ m * L_ss) :=
    mul_pos (by norm_num) hAm_pos
  have hinv_ge : (80 / 68 : ℝ) ≤ 1 / (68 * A (stepUV^[m] (β_step J)) (13 ^ m * L_ss)) := by
    rw [div_le_div_iff₀ (by norm_num) hcAm_pos]
    linarith
  have hlog_ge : (13 / 80 : ℝ) ≤
      Real.log (1 / (68 * A (stepUV^[m] (β_step J)) (13 ^ m * L_ss))) :=
    le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hinv_ge)
  have hNm_pos : 0 < 13 ^ m * L_ss := Nat.mul_pos (pow_pos (by decide) m) hL_ss_pos
  have hNmR_pos : (0 : ℝ) < ((13 ^ m * L_ss : ℕ) : ℝ) := Nat.cast_pos.mpr hNm_pos
  have hlat_ge : (13 / 80 : ℝ) / ((13 ^ m * L_ss : ℕ) : ℝ) ≤ Δlat m :=
    le_trans (div_le_div_of_nonneg_right hlog_ge hNmR_pos.le) (hGap_lat m)
  change ((13 / 80 : ℝ)) / ((L_ss : ℝ) * a_UV) ≤ Δlat m / (a_UV / (13 : ℝ) ^ m)
  have ha_m_pos : 0 < a_UV / (13 : ℝ) ^ m := div_pos ha_UV (pow_pos (by norm_num) m)
  have hscale_eq : ((13 / 80 : ℝ) / ((13 ^ m * L_ss : ℕ) : ℝ)) / (a_UV / (13 : ℝ) ^ m) =
      ((13 / 80 : ℝ)) / ((L_ss : ℝ) * a_UV) := by
    have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    push_cast
    field_simp [ha_UV.ne', hL_ssR_pos.ne', h13]
  rw [← hscale_eq]
  exact div_le_div_of_nonneg_right hlat_ge ha_m_pos.le

/-! ## Section 5. Coarse `B_map` Contraction (`Theorem E` of `69.4` at `(1/300, 257)`) -/

noncomputable def q2_2d_map (A : ℝ) : ℝ :=
  2 * A + SwapDefectSpine.B_map A

noncomputable def F_2d_map (A : ℝ) : ℝ :=
  2 * SwapDefectSpine.B_map A + SwapDefectSpine.B_map (q2_2d_map A)

noncomputable def q1_3d_map (A : ℝ) : ℝ :=
  2 * q2_2d_map A + F_2d_map A

noncomputable def F_3d_map (A : ℝ) : ℝ :=
  2 * F_2d_map A + SwapDefectSpine.B_map (q1_3d_map A)

noncomputable def q0_4d_map (A : ℝ) : ℝ :=
  2 * q1_3d_map A + F_3d_map A

noncomputable def F_4d_map (A : ℝ) : ℝ :=
  2 * F_3d_map A + SwapDefectSpine.B_map (q0_4d_map A)

noncomputable def B_map_rat_ub (x : ℝ) : ℝ :=
  let y := x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4
  let z := y ^ 2
  z * (2 + z) / (1 + z)

private theorem B_map_nonneg (x : ℝ) : 0 ≤ SwapDefectSpine.B_map x := by
  unfold SwapDefectSpine.B_map
  have h1 : (1 : ℝ) ≤ 1 + (Real.exp x - 1) ^ 2 := by
    linarith [sq_nonneg (Real.exp x - 1)]
  linarith [Real.log_nonneg h1]

private theorem B_map_zero : SwapDefectSpine.B_map 0 = 0 := by
  unfold SwapDefectSpine.B_map
  simp

private theorem B_map_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    SwapDefectSpine.B_map x ≤ SwapDefectSpine.B_map y := by
  unfold SwapDefectSpine.B_map
  have hx_eta : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx0]
  have hxy_eta : Real.exp x - 1 ≤ Real.exp y - 1 := by
    linarith [Real.exp_le_exp.mpr hxy]
  have hsq : (Real.exp x - 1) ^ 2 ≤ (Real.exp y - 1) ^ 2 :=
    pow_le_pow_left₀ hx_eta hxy_eta 2
  have hpos : 0 < 1 + (Real.exp x - 1) ^ 2 := by positivity
  have h1le : 1 + (Real.exp x - 1) ^ 2 ≤ 1 + (Real.exp y - 1) ^ 2 := by linarith
  have hlog := Real.log_le_log hpos h1le
  linarith

theorem one_fourth_lt_log_four_thirds : (1 / 4 : ℝ) < Real.log (4 / 3) := by
  have hq := exp_sub_one_le_quartic (x := 1 / 4) (by norm_num) (by norm_num)
  have hexp : Real.exp (1 / 4 : ℝ) < 4 / 3 := by linarith
  have h43 : Real.exp (Real.log (4 / 3)) = 4 / 3 := Real.exp_log (by norm_num)
  exact Real.exp_lt_exp.mp (by linarith)

theorem B_map_le_B_map_rat_ub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 5) :
    SwapDefectSpine.B_map x ≤ B_map_rat_ub x := by
  unfold SwapDefectSpine.B_map B_map_rat_ub
  set η := Real.exp x - 1
  set y := x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4
  have heta0 : 0 ≤ η := by linarith [Real.one_le_exp hx0]
  have heta_le_y : η ≤ y := exp_sub_one_le_quartic hx0 hx1
  have hsq : η ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ heta0 heta_le_y 2
  have hpos : 0 < 1 + η ^ 2 := by positivity
  have h1le : 1 + η ^ 2 ≤ 1 + y ^ 2 := by linarith
  have hlog0 := Real.log_le_log hpos h1le
  have hlog1 : 2 * Real.log (1 + η ^ 2) ≤ 2 * Real.log (1 + y ^ 2) := by linarith
  exact le_trans hlog1 (two_log_one_add_le_pade (sq_nonneg y))

private theorem B_map_le_of_le_rat {x q bhi : ℝ}
    (hx0 : 0 ≤ x) (hxq : x ≤ q) (hq : q ≤ 2 / 5) (hb : B_map_rat_ub q ≤ bhi) :
    SwapDefectSpine.B_map x ≤ bhi := by
  have hq0 : 0 ≤ q := le_trans hx0 hxq
  exact le_trans (B_map_mono hx0 hxq) (le_trans (B_map_le_B_map_rat_ub hq0 hq) hb)

theorem bar_4d_coarse :
    q0_4d_map (1 / 300) ≤ 1 / 4 ∧
      q0_4d_map (1 / 300) < Real.log (4 / 3) ∧
      F_4d_map (1 / 300) ≤ 257 * (1 / 300) ^ 2 := by
  have hu : SwapDefectSpine.B_map (1 / 300) ≤ 2230 / 100000000 :=
    B_map_le_of_le_rat (by norm_num) le_rfl (by norm_num) (by norm_num [B_map_rat_ub])
  have hq2_0 : 0 ≤ q2_2d_map (1 / 300) := by
    unfold q2_2d_map
    linarith [B_map_nonneg (1 / 300)]
  have hq2_le : q2_2d_map (1 / 300) ≤ 6689 / 1000000 := by
    unfold q2_2d_map
    linarith
  have hbq2 : SwapDefectSpine.B_map (q2_2d_map (1 / 300)) ≤ 9010 / 100000000 :=
    B_map_le_of_le_rat hq2_0 hq2_le (by norm_num) (by norm_num [B_map_rat_ub])
  have hc1_le : F_2d_map (1 / 300) ≤ 1347 / 10000000 := by
    unfold F_2d_map
    linarith
  have hc1_0 : 0 ≤ F_2d_map (1 / 300) := by
    unfold F_2d_map
    linarith [B_map_nonneg (1 / 300), B_map_nonneg (q2_2d_map (1 / 300))]
  have hq1_0 : 0 ≤ q1_3d_map (1 / 300) := by
    unfold q1_3d_map
    linarith
  have hq1_le : q1_3d_map (1 / 300) ≤ 13513 / 1000000 := by
    unfold q1_3d_map
    linarith
  have hbq1 : SwapDefectSpine.B_map (q1_3d_map (1 / 300)) ≤ 37020 / 100000000 :=
    B_map_le_of_le_rat hq1_0 hq1_le (by norm_num) (by norm_num [B_map_rat_ub])
  have hc2_le : F_3d_map (1 / 300) ≤ 6396 / 10000000 := by
    unfold F_3d_map
    linarith
  have hc2_0 : 0 ≤ F_3d_map (1 / 300) := by
    unfold F_3d_map
    linarith [B_map_nonneg (q1_3d_map (1 / 300))]
  have hq0_0 : 0 ≤ q0_4d_map (1 / 300) := by
    unfold q0_4d_map
    linarith
  have hq0_le : q0_4d_map (1 / 300) ≤ 27666 / 1000000 := by
    unfold q0_4d_map
    linarith
  have hq0_14 : q0_4d_map (1 / 300) ≤ 1 / 4 := le_trans hq0_le (by norm_num)
  have hbq0 : SwapDefectSpine.B_map (q0_4d_map (1 / 300)) ≤ 157390 / 100000000 :=
    B_map_le_of_le_rat hq0_0 hq0_le (by norm_num) (by norm_num [B_map_rat_ub])
  refine ⟨hq0_14, lt_of_le_of_lt hq0_14 one_fourth_lt_log_four_thirds, ?_⟩
  unfold F_4d_map
  linarith

theorem lemma_C_comp_B_map {q : ℝ → ℝ} {a : ℝ}
    (hq : StarShapedOn q a) (hq0 : q 0 = 0) (hqa : q a ≤ Real.log (4 / 3)) :
    SecondOrderOn (fun x => SwapDefectSpine.B_map (q x)) a := by
  refine ⟨fun x _ _ => B_map_nonneg (q x), fun x y hx hxy hya => ?_⟩
  dsimp only
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hqx_nn : 0 ≤ q x := hq.1 x hx.le (le_trans hxy hya)
  have hqx_qy : q x ≤ q y := starShaped_mono hq hq0 hx.le hxy hya
  have hqy_qa : q y ≤ q a := starShaped_mono hq hq0 hy_pos.le hya le_rfl
  have hqy_le : q y ≤ Real.log (4 / 3) := le_trans hqy_qa hqa
  rcases eq_or_lt_of_le hqx_nn with hqx0 | hqx_pos
  · rw [← hqx0, B_map_zero, zero_div]
    exact div_nonneg (B_map_nonneg (q y)) (sq_nonneg y)
  · have hm := lemma_M_B_map hqx_pos hqx_qy hqy_le
    have hq_div := hq.2 x y hx hxy hya
    have hq_sq : (q x / x) ^ 2 ≤ (q y / y) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hqx_pos.le hx.le) hq_div 2
    have hqy_pos : 0 < q y := lt_of_lt_of_le hqx_pos hqx_qy
    have hbm_nn : 0 ≤ SwapDefectSpine.B_map (q y) / (q y) ^ 2 :=
      div_nonneg (B_map_nonneg (q y)) (sq_nonneg (q y))
    have hprod : (SwapDefectSpine.B_map (q x) / (q x) ^ 2) * (q x / x) ^ 2 ≤
        (SwapDefectSpine.B_map (q y) / (q y) ^ 2) * (q y / y) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hq_sq hbm_nn)
    have hleft : (SwapDefectSpine.B_map (q x) / (q x) ^ 2) * (q x / x) ^ 2 =
        SwapDefectSpine.B_map (q x) / x ^ 2 := by
      field_simp [hqx_pos.ne', hx.ne']
    have hright : (SwapDefectSpine.B_map (q y) / (q y) ^ 2) * (q y / y) ^ 2 =
        SwapDefectSpine.B_map (q y) / y ^ 2 := by
      field_simp [hqy_pos.ne', hy_pos.ne']
    linarith

private theorem secondOrder_F_4d_map {a : ℝ} (ha : 0 < a)
    (hq0 : q0_4d_map a ≤ Real.log (4 / 3)) :
    SecondOrderOn F_4d_map a := by
  have hq2_nn : 0 ≤ q2_2d_map a := by
    unfold q2_2d_map
    linarith [B_map_nonneg a]
  have hc1_nn : 0 ≤ F_2d_map a := by
    unfold F_2d_map
    linarith [B_map_nonneg a, B_map_nonneg (q2_2d_map a)]
  have hq1_nn : 0 ≤ q1_3d_map a := by unfold q1_3d_map; linarith
  have hc2_nn : 0 ≤ F_3d_map a := by
    unfold F_3d_map
    linarith [B_map_nonneg (q1_3d_map a)]
  have h_a_le_q2 : a ≤ q2_2d_map a := by unfold q2_2d_map; linarith [B_map_nonneg a]
  have hq2_le_q1 : q2_2d_map a ≤ q1_3d_map a := by unfold q1_3d_map; linarith
  have hq1_le_q0 : q1_3d_map a ≤ q0_4d_map a := by unfold q0_4d_map; linarith
  have h_id := lemma_C_id a
  have h_a_le : a ≤ Real.log (4 / 3) :=
    le_trans h_a_le_q2 (le_trans hq2_le_q1 (le_trans hq1_le_q0 hq0))
  have hu : SecondOrderOn SwapDefectSpine.B_map a :=
    lemma_C_comp_B_map h_id rfl h_a_le
  have hq2_star : StarShapedOn q2_2d_map a :=
    lemma_C_two_add_one_star h_id (lemma_C_second_to_star hu)
  have hq2_0 : q2_2d_map 0 = 0 := by unfold q2_2d_map; simp [B_map_zero]
  have hbq2 : SecondOrderOn (fun x => SwapDefectSpine.B_map (q2_2d_map x)) a :=
    lemma_C_comp_B_map hq2_star hq2_0 (le_trans hq2_le_q1 (le_trans hq1_le_q0 hq0))
  have hc1 : SecondOrderOn F_2d_map a := lemma_C_two_add_one_second hu hbq2
  have hq1_star : StarShapedOn q1_3d_map a :=
    lemma_C_two_add_one_star hq2_star (lemma_C_second_to_star hc1)
  have hq1_0 : q1_3d_map 0 = 0 := by unfold q1_3d_map F_2d_map q2_2d_map; simp [B_map_zero]
  have hbq1 : SecondOrderOn (fun x => SwapDefectSpine.B_map (q1_3d_map x)) a :=
    lemma_C_comp_B_map hq1_star hq1_0 (le_trans hq1_le_q0 hq0)
  have hc2 : SecondOrderOn F_3d_map a := lemma_C_two_add_one_second hc1 hbq1
  have hq0_star : StarShapedOn q0_4d_map a :=
    lemma_C_two_add_one_star hq1_star (lemma_C_second_to_star hc2)
  have hq0_0 : q0_4d_map 0 = 0 := by
    unfold q0_4d_map F_3d_map q1_3d_map F_2d_map q2_2d_map
    simp [B_map_zero]
  have hbq0 : SecondOrderOn (fun x => SwapDefectSpine.B_map (q0_4d_map x)) a :=
    lemma_C_comp_B_map hq0_star hq0_0 hq0
  exact lemma_C_two_add_one_second hc2 hbq0

theorem F_4d_map_le_sq {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 300) :
    F_4d_map A ≤ 257 * A ^ 2 := by
  have hb := bar_4d_coarse
  have hf0 : F_4d_map 0 = 0 := by
    unfold F_4d_map q0_4d_map F_3d_map q1_3d_map F_2d_map q2_2d_map
    simp [B_map_zero]
  exact le_sq_of_secondOrder (by norm_num)
    (secondOrder_F_4d_map (by norm_num) hb.2.1.le) hf0 hb.2.2 hA0 hA

private theorem lemma_3_second_order_map {d : ℕ} (g : SwapDefectSpine.Box d → ℝ)
    (s : SwapDefectSpine.Box d) {i j : Fin d} (hij : i ≠ j) (hsi : 1 ≤ s i)
    (hpos : 0 ≤ SwapDefectSpine.boxDefect g i s)
    (hdoub : SwapDefectSpine.boxDefect g i
        (SwapDefectSpine.bump (SwapDefectSpine.dec (SwapDefectSpine.bump s j 1) i) i 1) ≤
      SwapDefectSpine.B_map
        (SwapDefectSpine.boxDefect g i (SwapDefectSpine.dec (SwapDefectSpine.bump s j 1) i))) :
    SwapDefectSpine.boxDefect g j (SwapDefectSpine.bump s i 1) ≤
      2 * SwapDefectSpine.boxDefect g j s +
        SwapDefectSpine.B_map
          (SwapDefectSpine.boxDefect g i (SwapDefectSpine.dec (SwapDefectSpine.bump s j 1) i)) := by
  have hsi' : 1 ≤ (SwapDefectSpine.bump s j 1) i := by
    simpa [SwapDefectSpine.bump, hij] using hsi
  rw [SwapDefectSpine.bump_dec_cancel (SwapDefectSpine.bump s j 1) i hsi'] at hdoub
  have hl2 := SwapDefectSpine.lemma_2_mixed_upper g s hij hpos
  linarith

theorem seven_step_4d_coarse_bound (g : SwapDefectSpine.Box 4 → ℝ)
    (hsym : SwapDefectSpine.SymBox g) (k : ℕ)
    (hpos : ∀ (i : Fin 4) (s : SwapDefectSpine.Box 4), 0 ≤ SwapDefectSpine.boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : SwapDefectSpine.Box 4),
      SwapDefectSpine.boxDefect g i (SwapDefectSpine.bump s i 1) ≤
        SwapDefectSpine.B_map (SwapDefectSpine.boxDefect g i s)) :
    SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) (k + 1)) ≤
      F_4d_map
        (SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k)) := by
  set A := SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k)
  set u := SwapDefectSpine.B_map A
  set q2 := 2 * A + u
  set c1 := 2 * u + SwapDefectSpine.B_map q2
  set q1 := 2 * q2 + c1
  set c2 := 2 * c1 + SwapDefectSpine.B_map q1
  set q0 := 2 * q1 + c2
  have hb1 : SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k) 3 1 =
      SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hL1 : SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1)) ≤ u := by
    rw [← hb1]; exact hdoub 3 _
  have hb2 : SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k) 0 1 =
      SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hsw03_a : (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1)) ∘
      Equiv.swap (0 : Fin 4) 3 =
      SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym03_a : SwapDefectSpine.boxDefect g 0
      (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1)) =
      SwapDefectSpine.boxDefect g 3
        (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1)) := by
    have := SwapDefectSpine.boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0
      (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1))
    simpa [hsw03_a] using this
  have hL2 : SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k) ≤ q2 := by
    have hl := SwapDefectSpine.lemma_2_mixed_upper g
      (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k)
      (by decide : (0 : Fin 4) ≠ 3) (hpos 0 _)
    rw [hb2, hb1, hsym03_a] at hl
    change SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k) ≤
      2 * A + u
    linarith
  have hb3 : SwapDefectSpine.bump
      (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1)) 0 1 =
      SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hdec3 : SwapDefectSpine.dec
      (SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1)) 3 1) 0 =
      SwapDefectSpine.box4 k (k + 1) (k + 1) (k + 2) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.dec, SwapDefectSpine.box4]
  have hsw03_b : (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k) ∘ Equiv.swap (0 : Fin 4) 3 =
      SwapDefectSpine.box4 k (k + 1) (k + 1) (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym03_b : SwapDefectSpine.boxDefect g 0
      (SwapDefectSpine.box4 k (k + 1) (k + 1) (k + 2)) =
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k) := by
    have := SwapDefectSpine.boxDefect_perm hsym (Equiv.swap (0 : Fin 4) 3) 0
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k)
    simpa [hsw03_b] using this
  have hL3 : SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤ c1 := by
    have hl := lemma_3_second_order_map g
      (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) (k + 1))
      (by decide : (0 : Fin 4) ≠ 3) (by simp [SwapDefectSpine.box4]) (hpos 0 _) (hdoub 0 _)
    rw [hb3, hdec3, hsym03_b] at hl
    have hbm : SwapDefectSpine.B_map
        (SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k)) ≤
        SwapDefectSpine.B_map q2 := B_map_mono (hpos 3 _) hL2
    change SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) ≤
      2 * u + SwapDefectSpine.B_map q2
    linarith
  have hb4 : SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k) 1 1 =
      SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hb4' : SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k) 3 1 =
      SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hsw13_a : (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) ∘
      Equiv.swap (1 : Fin 4) 3 =
      SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym13_a : SwapDefectSpine.boxDefect g 1
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) =
      SwapDefectSpine.boxDefect g 3
        (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) := by
    have := SwapDefectSpine.boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1))
    simpa [hsw13_a] using this
  have hL4 : SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k) ≤ q1 := by
    have hl := SwapDefectSpine.lemma_2_mixed_upper g
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) k)
      (by decide : (1 : Fin 4) ≠ 3) (hpos 1 _)
    rw [hb4, hb4', hsym13_a] at hl
    change SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k) ≤
      2 * q2 + c1
    linarith
  have hb5 : SwapDefectSpine.bump
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) 1 1 =
      SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hdec5 : SwapDefectSpine.dec
      (SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1)) 3 1) 1 =
      SwapDefectSpine.box4 (k + 2) k (k + 1) (k + 2) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.dec, SwapDefectSpine.box4]
  have hsw13_b : (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k) ∘ Equiv.swap (1 : Fin 4) 3 =
      SwapDefectSpine.box4 (k + 2) k (k + 1) (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym13_b : SwapDefectSpine.boxDefect g 1
      (SwapDefectSpine.box4 (k + 2) k (k + 1) (k + 2)) =
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k) := by
    have := SwapDefectSpine.boxDefect_perm hsym (Equiv.swap (1 : Fin 4) 3) 1
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k)
    simpa [hsw13_b] using this
  have hL5 : SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤ c2 := by
    have hl := lemma_3_second_order_map g
      (SwapDefectSpine.box4 (k + 2) (k + 1) (k + 1) (k + 1))
      (by decide : (1 : Fin 4) ≠ 3) (by simp [SwapDefectSpine.box4]) (hpos 1 _) (hdoub 1 _)
    rw [hb5, hdec5, hsym13_b] at hl
    have hbm : SwapDefectSpine.B_map
        (SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k)) ≤
        SwapDefectSpine.B_map q1 := B_map_mono (hpos 3 _) hL4
    change SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) ≤
      2 * c1 + SwapDefectSpine.B_map q1
    linarith
  have hb6 : SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k) 2 1 =
      SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hb6' : SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k) 3 1 =
      SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hsw23_a : (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) ∘
      Equiv.swap (2 : Fin 4) 3 =
      SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1) := by
    ext i; fin_cases i <;> rfl
  have hsym23_a : SwapDefectSpine.boxDefect g 2
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) =
      SwapDefectSpine.boxDefect g 3
        (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) := by
    have := SwapDefectSpine.boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1))
    simpa [hsw23_a] using this
  have hL6 : SwapDefectSpine.boxDefect g 3
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k) ≤ q0 := by
    have hl := SwapDefectSpine.lemma_2_mixed_upper g
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) k)
      (by decide : (2 : Fin 4) ≠ 3) (hpos 2 _)
    rw [hb6, hb6', hsym23_a] at hl
    change SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k) ≤
      2 * q1 + c2
    linarith
  have hb7 : SwapDefectSpine.bump
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) 2 1 =
      SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) (k + 1) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.box4]
  have hdec7 : SwapDefectSpine.dec
      (SwapDefectSpine.bump (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1)) 3 1) 2 =
      SwapDefectSpine.box4 (k + 2) (k + 2) k (k + 2) := by
    ext i; fin_cases i <;> simp [SwapDefectSpine.bump, SwapDefectSpine.dec, SwapDefectSpine.box4]
  have hsw23_b : (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k) ∘ Equiv.swap (2 : Fin 4) 3 =
      SwapDefectSpine.box4 (k + 2) (k + 2) k (k + 2) := by
    ext i; fin_cases i <;> rfl
  have hsym23_b : SwapDefectSpine.boxDefect g 2
      (SwapDefectSpine.box4 (k + 2) (k + 2) k (k + 2)) =
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k) := by
    have := SwapDefectSpine.boxDefect_perm hsym (Equiv.swap (2 : Fin 4) 3) 2
      (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k)
    simpa [hsw23_b] using this
  have hl7 := lemma_3_second_order_map g
    (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 1) (k + 1))
    (by decide : (2 : Fin 4) ≠ 3) (by simp [SwapDefectSpine.box4]) (hpos 2 _) (hdoub 2 _)
  rw [hb7, hdec7, hsym23_b] at hl7
  have hbm7 : SwapDefectSpine.B_map
      (SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) k)) ≤
      SwapDefectSpine.B_map q0 := B_map_mono (hpos 3 _) hL6
  unfold F_4d_map q0_4d_map F_3d_map q1_3d_map F_2d_map q2_2d_map
  change SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 2) (k + 2) (k + 2) (k + 1)) ≤
    2 * c2 + SwapDefectSpine.B_map q0
  linarith

theorem rate_const_coarse_real : (1547 / 10000 : ℝ) ≤ Real.log (300 / 257) := by
  have hx : |(1547 / 10000 : ℝ)| ≤ 1 := by norm_num
  have hbound := Real.exp_bound hx (n := 5) (by decide)
  have habs := (abs_sub_le_iff.mp hbound).1
  have hsum : (∑ m ∈ Finset.range 5, (1547 / 10000 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(1547 / 10000 : ℝ)| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤
      300 / 257 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : Real.exp (1547 / 10000 : ℝ) ≤ 300 / 257 := by linarith
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp

theorem theorem_E_coarse_4d (g : SwapDefectSpine.Box 4 → ℝ)
    (hsym : SwapDefectSpine.SymBox g)
    (hpos : ∀ (i : Fin 4) (s : SwapDefectSpine.Box 4), 0 ≤ SwapDefectSpine.boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : SwapDefectSpine.Box 4),
      SwapDefectSpine.boxDefect g i (SwapDefectSpine.bump s i 1) ≤
        SwapDefectSpine.B_map (SwapDefectSpine.boxDefect g i s))
    (hA0 : SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 1 1 1 0) ≤ 1 / 300) :
    ∀ k : ℕ,
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k) ≤
        (257 * SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 1 1 1 0)) ^ (2 ^ k) / 257 ∧
      SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k) ≤
        1 / 300 := by
  refine quad_contraction_seq (c := 257) (a := 1 / 300) (by norm_num) (by norm_num)
    (fun k => SwapDefectSpine.boxDefect g 3 (SwapDefectSpine.box4 (k + 1) (k + 1) (k + 1) k))
    (fun k => hpos 3 _) hA0 (fun k hk => ?_)
  exact le_trans (seven_step_4d_coarse_bound g hsym k hpos hdoub) (F_4d_map_le_sq (hpos 3 _) hk)

theorem theorem_E_coarse_4d_gap (h : SwapDefectSpine.H1Data) {A0 q : ℝ} {k L0 : ℕ}
    (hA0_pos : 0 < A0) (hA0_bar : A0 ≤ 1 / 300) (hq : 0 < q) (hL0 : 0 < L0)
    (hqt : q ^ (2 ^ k * L0) ≤ h.r_t)
    (hD_le : SwapDefectSpine.swapDefect h.r_t h.r_2t ≤ (257 * A0) ^ (2 ^ k) / 257) :
    Real.log (1 / (257 * A0)) / (L0 : ℝ) ≤ -Real.log q ∧
      (1547 / 10000 : ℝ) / (L0 : ℝ) ≤ -Real.log q := by
  set t := 2 ^ k * L0
  set D := SwapDefectSpine.swapDefect h.r_t h.r_2t
  have ht_pos : 0 < t := Nat.mul_pos (Nat.two_pow_pos k) hL0
  have hAgap := SwapDefectSpine.theorem_A_gap h hq ht_pos hqt
  have hD0 : 0 ≤ D := (SwapDefectSpine.theorem_A h).1
  have hcA0_pos : 0 < 257 * A0 := mul_pos (by norm_num) hA0_pos
  have hcA0_le1 : 257 * A0 ≤ 1 := by linarith
  have hpow_le : (257 * A0) ^ (2 ^ k) ≤ 257 * A0 :=
    pow_le_of_le_one hcA0_pos.le hcA0_le1 (pow_ne_zero k (by decide))
  have hD_bar : D ≤ 1 / 300 := by linarith
  have hD_25 : D ≤ 2 / 5 := by linarith
  have heta_pos : 0 < Real.exp D - 1 :=
    lt_of_lt_of_le (pow_pos hq t) (le_trans hqt (SwapDefectSpine.theorem_A h).2.2.2)
  have hD2 : D ^ 2 ≤ (1 / 300 : ℝ) * D := by nlinarith
  have hD3 : D ^ 3 ≤ (1 / 300 : ℝ) ^ 2 * D := by
    have hs : D ^ 2 ≤ (1 / 300 : ℝ) ^ 2 := pow_le_pow_left₀ hD0 hD_bar 2
    nlinarith
  have hD4 : D ^ 4 ≤ (1 / 300 : ℝ) ^ 3 * D := by
    have hs : D ^ 3 ≤ (1 / 300 : ℝ) ^ 3 := pow_le_pow_left₀ hD0 hD_bar 3
    nlinarith
  have heta_le_257D : Real.exp D - 1 ≤ 257 * D := by
    have hq4 := exp_sub_one_le_quartic hD0 hD_25
    linarith
  have heta_le_pow : Real.exp D - 1 ≤ (257 * A0) ^ (2 ^ k) := by linarith
  have hlog_le : Real.log (Real.exp D - 1) ≤ Real.log ((257 * A0) ^ (2 ^ k)) :=
    Real.log_le_log heta_pos heta_le_pow
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hL0R_pos : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hL0
  have hdiv_ge : -Real.log ((257 * A0) ^ (2 ^ k)) / (t : ℝ) ≤
      -Real.log (Real.exp D - 1) / (t : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) htR_pos.le
  have hsimp : -Real.log ((257 * A0) ^ (2 ^ k)) / (t : ℝ) =
      Real.log (1 / (257 * A0)) / (L0 : ℝ) := by
    have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    rw [Real.log_pow, one_div, Real.log_inv]
    change -(((2 ^ k : ℕ) : ℝ) * Real.log (257 * A0)) / (((2 ^ k * L0 : ℕ) : ℝ)) = _
    push_cast
    field_simp [hpow_ne, hL0R_pos.ne']
  have h1 : Real.log (1 / (257 * A0)) / (L0 : ℝ) ≤ -Real.log q := by linarith
  have hinv_ge : (300 / 257 : ℝ) ≤ 1 / (257 * A0) := by
    rw [div_le_div_iff₀ (by norm_num) hcA0_pos]
    linarith
  have hrate : (1547 / 10000 : ℝ) ≤ Real.log (1 / (257 * A0)) :=
    le_trans rate_const_coarse_real (Real.log_le_log (by norm_num) hinv_ge)
  exact ⟨h1, le_trans (div_le_div_of_nonneg_right hrate hL0R_pos.le) h1⟩

/-! ## Section 6. Polymer Gas Convergence (`69.32` `Lemma 3`, `Theorem KP`, and `Corollary`) -/

def IsCompatSet {P : Type*} (incompat : P → P → Prop) (S : Finset P) : Prop :=
  ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂

noncomputable def polymerZGen {P R : Type*} [CommSemiring R]
    (incompat : P → P → Prop) (Λ : Finset P) (w : P → R) : R :=
  open Classical in
  ∑ S ∈ Λ.powerset.filter (IsCompatSet incompat), ∏ γ ∈ S, w γ

noncomputable def polymerZ {P : Type*}
    (incompat : P → P → Prop) (Λ : Finset P) (w : P → ℂ) : ℂ :=
  polymerZGen incompat Λ w

noncomputable def polymerZReal {P : Type*}
    (incompat : P → P → Prop) (Λ : Finset P) (w : P → ℝ) : ℝ :=
  polymerZGen incompat Λ w

private theorem polymerZGen_empty {P R : Type*} [CommSemiring R]
    (incompat : P → P → Prop) (w : P → R) :
    polymerZGen incompat ∅ w = 1 := by
  classical
  unfold polymerZGen IsCompatSet
  rw [Finset.powerset_empty, Finset.filter_singleton]
  simp

private theorem polymerZReal_cast {P : Type*}
    (incompat : P → P → Prop) (Λ : Finset P) (w : P → ℝ) :
    (polymerZReal incompat Λ w : ℂ) = polymerZ incompat Λ (fun γ => (w γ : ℂ)) := by
  unfold polymerZReal polymerZ polymerZGen
  push_cast
  rfl

private theorem polymerZGen_decomp {P R : Type*} [DecidableEq P] [CommSemiring R]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    (hsym : ∀ γ₁ γ₂ : P, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (Λ : Finset P) {γ : P} (hγ : γ ∈ Λ) (w : P → R) :
    polymerZGen incompat Λ w =
      polymerZGen incompat (Λ.erase γ) w +
        w γ * polymerZGen incompat (Λ.filter (fun δ => ¬ incompat γ δ)) w := by
  classical
  unfold polymerZGen
  set C : Finset P → Finset (Finset P) := fun A => A.powerset.filter (IsCompatSet incompat)
  set Λ_pin := Λ.filter (fun δ => ¬ incompat γ δ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (C Λ) (fun S => γ ∈ S)
    (fun S => ∏ x ∈ S, w x)).symm
  have hnot : (C Λ).filter (fun S => ¬ γ ∈ S) = C (Λ.erase γ) := by
    ext S
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSΛ, hcomp⟩, hγS⟩
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun hxeq => hγS (hxeq ▸ hx), hSΛ hx⟩, hcomp⟩
    · rintro ⟨hS_er, hcomp⟩
      refine ⟨⟨fun x hx => Finset.mem_of_mem_erase (hS_er hx), hcomp⟩, ?_⟩
      intro hγS
      exact (Finset.mem_erase.mp (hS_er hγS)).1 rfl
  have hγ_not_pin : γ ∉ Λ_pin := by
    simp [Λ_pin, hrefl γ]
  have himg : (C Λ_pin).image (insert γ) = (C Λ).filter (fun S => γ ∈ S) := by
    ext S
    simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨T, ⟨hT_pin, hT_comp⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self γ T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hγ
        · exact (Finset.mem_filter.mp (hT_pin hxT)).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact False.elim (hxy rfl)
          · exact (Finset.mem_filter.mp (hT_pin hyT)).2
        · rcases Finset.mem_insert.mp hy with rfl | hyT
          · intro hinc
            exact (Finset.mem_filter.mp (hT_pin hxT)).2 (hsym _ _ hinc)
          · exact hT_comp x hxT y hyT hxy
    · rintro ⟨⟨hSΛ, hS_comp⟩, hγS⟩
      refine ⟨S.erase γ, ⟨?_, ?_⟩, Finset.insert_erase hγS⟩
      · intro x hx
        obtain ⟨hx_ne, hxS⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_filter.mpr ⟨hSΛ hxS, hS_comp γ hγS x hxS (Ne.symm hx_ne)⟩
      · intro x hx y hy hxy
        exact hS_comp x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  have hinj : ∀ T₁ ∈ C Λ_pin, ∀ T₂ ∈ C Λ_pin, insert γ T₁ = insert γ T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : γ ∉ T₁ :=
      fun hm => hγ_not_pin ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) hm)
    have h2 : γ ∉ T₂ :=
      fun hm => hγ_not_pin ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1) hm)
    have her := congrArg (fun A => A.erase γ) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her
  have hyes : (∑ S ∈ (C Λ).filter (fun S => γ ∈ S), ∏ x ∈ S, w x) =
      w γ * ∑ T ∈ C Λ_pin, ∏ x ∈ T, w x := by
    rw [← himg, Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hγT : γ ∉ T :=
      fun hm => hγ_not_pin ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hm)
    exact Finset.prod_insert hγT
  rw [hsplit, hnot, hyes, add_comm]

private theorem mul_exp_neg_le_one_sub (t : ℝ) :
    t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : (t + 1) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
  have h3 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

private theorem kp_pin_sum_le {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    {U Λ : Finset P} (hΛU : Λ ⊆ U) {γ : P} (hγ : γ ∈ Λ)
    (a ρ : P → ℝ) (hρ : ∀ δ ∈ U, 0 ≤ ρ δ)
    (hK : ∀ δ ∈ U, (∑ δ' ∈ U.filter (incompat δ), ρ δ' * Real.exp (a δ')) ≤ a δ) :
    (∑ δ ∈ (Λ.erase γ) \ (Λ.filter (fun δ => ¬ incompat γ δ)), ρ δ * Real.exp (a δ)) ≤
      a γ - ρ γ * Real.exp (a γ) := by
  set S := (Λ.erase γ) \ (Λ.filter (fun δ => ¬ incompat γ δ))
  have hγ_not_S : γ ∉ S := by
    intro hm
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1 rfl
  have hsub : insert γ S ⊆ U.filter (incompat γ) := by
    intro δ hδ
    rcases Finset.mem_insert.mp hδ with hδeq | hδS
    · rw [hδeq]
      exact Finset.mem_filter.mpr ⟨hΛU hγ, hrefl γ⟩
    · obtain ⟨hδ_er, hδ_npin⟩ := Finset.mem_sdiff.mp hδS
      have hδΛ : δ ∈ Λ := Finset.mem_of_mem_erase hδ_er
      have hinc : incompat γ δ := by
        by_contra hni
        exact hδ_npin (Finset.mem_filter.mpr ⟨hδΛ, hni⟩)
      exact Finset.mem_filter.mpr ⟨hΛU hδΛ, hinc⟩
  have hnn : ∀ δ ∈ U.filter (incompat γ), δ ∉ insert γ S → 0 ≤ ρ δ * Real.exp (a δ) := by
    intro δ hδ _
    exact mul_nonneg (hρ δ (Finset.mem_filter.mp hδ).1) (Real.exp_pos _).le
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  rw [Finset.sum_insert hγ_not_S] at hle
  linarith [hK γ (hΛU hγ)]

private theorem lemma_3_le_card {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    (hsym : ∀ γ₁ γ₂ : P, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (U : Finset P) (a ρ : P → ℝ)
    (hρ : ∀ γ ∈ U, 0 ≤ ρ γ)
    (hK : ∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ), ρ γ' * Real.exp (a γ')) ≤ a γ)
    (w : P → ℂ) (hw : ∀ γ ∈ U, ‖w γ‖ ≤ ρ γ) :
    ∀ (n : ℕ) (Λ Λ' : Finset P), Λ.card ≤ n → Λ ⊆ U → Λ' ⊆ Λ →
      polymerZ incompat Λ w ≠ 0 ∧
        ‖polymerZ incompat Λ' w / polymerZ incompat Λ w‖ ≤
          Real.exp (∑ γ ∈ Λ \ Λ', ρ γ * Real.exp (a γ)) := by
  intro n
  induction n with
  | zero =>
    intro Λ Λ' hcard _ hΛ'
    have hΛ0 : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hΛ0
    have hΛ'0 : Λ' = ∅ := Finset.subset_empty.mp hΛ'
    subst hΛ'0
    unfold polymerZ
    rw [polymerZGen_empty]
    simp
  | succ n ih =>
    intro Λ Λ' hcard hΛU hΛ'
    rcases Finset.eq_empty_or_nonempty Λ with rfl | hne
    · exact ih ∅ Λ' (by simp) hΛU hΛ'
    · have hstep : ∀ γ ∈ Λ,
          polymerZ incompat Λ w ≠ 0 ∧
            ‖polymerZ incompat (Λ.erase γ) w / polymerZ incompat Λ w‖ ≤
              Real.exp (ρ γ * Real.exp (a γ)) := by
        intro γ hγ
        set M := Λ.erase γ
        set M_pin := Λ.filter (fun δ => ¬ incompat γ δ)
        have hM_card : M.card ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγ) hcard)
        have hMU : M ⊆ U := fun x hx => hΛU (Finset.mem_of_mem_erase hx)
        have hpin_sub : M_pin ⊆ M := by
          intro x hx
          obtain ⟨hxΛ, hni⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨fun heq => hni (heq ▸ hrefl γ), hxΛ⟩
        obtain ⟨hZM_ne, hpin_bd⟩ := ih M M_pin hM_card hMU hpin_sub
        have hsum_bd := kp_pin_sum_le incompat hrefl hΛU hγ a ρ hρ hK
        set t := ρ γ * Real.exp (a γ)
        set u : ℂ := w γ * (polymerZ incompat M_pin w / polymerZ incompat M w)
        have hdecomp : polymerZ incompat Λ w = polymerZ incompat M w * (1 + u) := by
          have hd : polymerZ incompat Λ w =
              polymerZ incompat M w + w γ * polymerZ incompat M_pin w :=
            polymerZGen_decomp incompat hrefl hsym Λ hγ w
          have hmul : polymerZ incompat M w * u = w γ * polymerZ incompat M_pin w := by
            unfold u
            rw [← mul_assoc, mul_comm (polymerZ incompat M w) (w γ), mul_assoc,
              mul_div_cancel₀ _ hZM_ne]
          rw [hd, mul_add, mul_one, hmul]
        have hu_norm : ‖u‖ ≤ 1 - Real.exp (-t) := by
          have h1 : ‖u‖ ≤ ρ γ * Real.exp (a γ - t) := by
            unfold u
            rw [norm_mul]
            have hwγ := hw γ (hΛU hγ)
            have hexp_le : Real.exp (∑ δ ∈ M \ M_pin, ρ δ * Real.exp (a δ)) ≤
                Real.exp (a γ - t) := Real.exp_le_exp.mpr hsum_bd
            exact le_trans (mul_le_mul hwγ hpin_bd (norm_nonneg _) (hρ γ (hΛU hγ)))
              (mul_le_mul_of_nonneg_left hexp_le (hρ γ (hΛU hγ)))
          have h2 : ρ γ * Real.exp (a γ - t) = t * Real.exp (-t) := by
            rw [sub_eq_add_neg, Real.exp_add]
            unfold t
            ring
          exact le_trans h1 (h2 ▸ mul_exp_neg_le_one_sub t)
        have h1pu_ge : Real.exp (-t) ≤ ‖(1 : ℂ) + u‖ := by
          have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + u‖ + ‖u‖ := by
            have ht1 := norm_add_le ((1 : ℂ) + u) (-u)
            simpa using ht1
          linarith
        have h1pu_pos : 0 < ‖(1 : ℂ) + u‖ := lt_of_lt_of_le (Real.exp_pos (-t)) h1pu_ge
        have h1pu_ne : (1 : ℂ) + u ≠ 0 := norm_ne_zero_iff.mp h1pu_pos.ne'
        have hZΛ_ne : polymerZ incompat Λ w ≠ 0 := by
          rw [hdecomp]
          exact mul_ne_zero hZM_ne h1pu_ne
        refine ⟨hZΛ_ne, ?_⟩
        have hquot : polymerZ incompat M w / polymerZ incompat Λ w = (1 + u)⁻¹ := by
          rw [hdecomp]
          field_simp [hZM_ne, h1pu_ne]
        rw [hquot, norm_inv]
        have hinv : (‖(1 : ℂ) + u‖)⁻¹ ≤ (Real.exp (-t))⁻¹ :=
          inv_anti₀ (Real.exp_pos (-t)) h1pu_ge
        simpa [Real.exp_neg] using hinv
      obtain ⟨γ₀, hγ₀⟩ := hne
      have hZΛ_ne := (hstep γ₀ hγ₀).1
      refine ⟨hZΛ_ne, ?_⟩
      by_cases heq : Λ' = Λ
      · subst heq
        simp [div_self hZΛ_ne]
      · have hsd_ne : (Λ \ Λ').Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact heq (Finset.Subset.antisymm hΛ' hem)
        obtain ⟨γ, hγ_sd⟩ := hsd_ne
        obtain ⟨hγΛ, hγ_not_Λ'⟩ := Finset.mem_sdiff.mp hγ_sd
        set M := Λ.erase γ
        have hM_card : M.card ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγΛ) hcard)
        have hMU : M ⊆ U := fun x hx => hΛU (Finset.mem_of_mem_erase hx)
        have hΛ'M : Λ' ⊆ M :=
          fun x hx => Finset.mem_erase.mpr ⟨fun hxeq => hγ_not_Λ' (hxeq ▸ hx), hΛ' hx⟩
        obtain ⟨hZM_ne, hih_bd⟩ := ih M Λ' hM_card hMU hΛ'M
        have hstep_γ := (hstep γ hγΛ).2
        have hprod_eq : polymerZ incompat Λ' w / polymerZ incompat Λ w =
            (polymerZ incompat Λ' w / polymerZ incompat M w) *
              (polymerZ incompat M w / polymerZ incompat Λ w) := by
          field_simp [hZM_ne, hZΛ_ne]
        rw [hprod_eq, norm_mul]
        have hmul_bd : ‖polymerZ incompat Λ' w / polymerZ incompat M w‖ *
            ‖polymerZ incompat M w / polymerZ incompat Λ w‖ ≤
            Real.exp (∑ δ ∈ M \ Λ', ρ δ * Real.exp (a δ)) *
              Real.exp (ρ γ * Real.exp (a γ)) :=
          mul_le_mul hih_bd hstep_γ (norm_nonneg _) (Real.exp_pos _).le
        have hsd_ins : insert γ (M \ Λ') = Λ \ Λ' := by
          ext x
          simp only [M, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨⟨_, hxΛ⟩, hxΛ'⟩)
            · exact ⟨hγΛ, hγ_not_Λ'⟩
            · exact ⟨hxΛ, hxΛ'⟩
          · rintro ⟨hxΛ, hxΛ'⟩
            by_cases hxγ : x = γ
            · exact Or.inl hxγ
            · exact Or.inr ⟨⟨hxγ, hxΛ⟩, hxΛ'⟩
        have hγ_not_msd : γ ∉ M \ Λ' :=
          fun hm => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1 rfl
        have hexp_eq : Real.exp (∑ δ ∈ M \ Λ', ρ δ * Real.exp (a δ)) *
            Real.exp (ρ γ * Real.exp (a γ)) =
            Real.exp (∑ δ ∈ Λ \ Λ', ρ δ * Real.exp (a δ)) := by
          rw [← Real.exp_add, ← hsd_ins, Finset.sum_insert hγ_not_msd, add_comm]
        exact le_trans hmul_bd hexp_eq.le

theorem lemma_3_polymer_induction {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    (hsym : ∀ γ₁ γ₂ : P, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (U Λ Λ' : Finset P) (hΛU : Λ ⊆ U) (hΛ' : Λ' ⊆ Λ)
    (a ρ : P → ℝ) (_ha : ∀ γ ∈ U, 0 ≤ a γ) (hρ : ∀ γ ∈ U, 0 ≤ ρ γ)
    (hK : ∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ), ρ γ' * Real.exp (a γ')) ≤ a γ)
    (w : P → ℂ) (hw : ∀ γ ∈ U, ‖w γ‖ ≤ ρ γ) :
    polymerZ incompat Λ w ≠ 0 ∧
      ‖polymerZ incompat Λ' w / polymerZ incompat Λ w‖ ≤
        Real.exp (∑ γ ∈ Λ \ Λ', ρ γ * Real.exp (a γ)) :=
  lemma_3_le_card incompat hrefl hsym U a ρ hρ hK w hw Λ.card Λ Λ' le_rfl hΛU hΛ'

private theorem polymerZReal_bounds {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    (hsym : ∀ γ₁ γ₂ : P, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (U : Finset P) (a ρ w : P → ℝ)
    (ha : ∀ γ ∈ U, 0 ≤ a γ) (hρ : ∀ γ ∈ U, 0 ≤ ρ γ)
    (hK : ∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ), ρ γ' * Real.exp (a γ')) ≤ a γ)
    (hw : ∀ γ ∈ U, |w γ| ≤ ρ γ) :
    ∀ (n : ℕ) (Λ Λ' : Finset P), Λ.card ≤ n → Λ ⊆ U → Λ' ⊆ Λ →
      0 < polymerZReal incompat Λ w ∧
        polymerZReal incompat Λ w ≤
          polymerZReal incompat Λ' w * Real.exp (∑ γ ∈ Λ \ Λ', ρ γ * Real.exp (a γ)) ∧
        ((∀ γ ∈ Λ \ Λ', w γ ≤ 0) → polymerZReal incompat Λ w ≤ polymerZReal incompat Λ' w) := by
  have hwC : ∀ γ ∈ U, ‖(w γ : ℂ)‖ ≤ ρ γ := by
    intro γ hγ
    simpa [Complex.norm_real, Real.norm_eq_abs] using hw γ hγ
  intro n
  induction n with
  | zero =>
    intro Λ Λ' hcard _ hΛ'
    have hΛ0 : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hΛ0
    have hΛ'0 : Λ' = ∅ := Finset.subset_empty.mp hΛ'
    subst hΛ'0
    unfold polymerZReal
    rw [polymerZGen_empty]
    simp
  | succ n ih =>
    intro Λ Λ' hcard hΛU hΛ'
    rcases Finset.eq_empty_or_nonempty Λ with rfl | hne
    · exact ih ∅ Λ' (by simp) hΛU hΛ'
    · have hone : ∀ γ ∈ Λ,
          0 < polymerZReal incompat Λ w ∧
            polymerZReal incompat Λ w ≤
              polymerZReal incompat (Λ.erase γ) w * Real.exp (ρ γ * Real.exp (a γ)) ∧
            (w γ ≤ 0 → polymerZReal incompat Λ w ≤ polymerZReal incompat (Λ.erase γ) w) := by
        intro γ hγ
        set M := Λ.erase γ
        set M_pin := Λ.filter (fun δ => ¬ incompat γ δ)
        have hM_card : M.card ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγ) hcard)
        have hMU : M ⊆ U := fun x hx => hΛU (Finset.mem_of_mem_erase hx)
        have hpin_sub : M_pin ⊆ M := by
          intro x hx
          obtain ⟨hxΛ, hni⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨fun heq => hni (heq ▸ hrefl γ), hxΛ⟩
        have hpin_card : M_pin.card ≤ n := le_trans (Finset.card_le_card hpin_sub) hM_card
        have hZM_pos : 0 < polymerZReal incompat M w := (ih M M hM_card hMU le_rfl).1
        have hZpin_pos : 0 < polymerZReal incompat M_pin w :=
          (ih M_pin M_pin hpin_card (Finset.Subset.trans hpin_sub hMU) le_rfl).1
        have hC_rat := (lemma_3_polymer_induction incompat hrefl hsym U M M_pin
          hMU hpin_sub a ρ ha hρ hK (fun δ => (w δ : ℂ)) hwC).2
        have hR_rat : polymerZReal incompat M_pin w / polymerZReal incompat M w ≤
            Real.exp (∑ δ ∈ M \ M_pin, ρ δ * Real.exp (a δ)) := by
          have hdiv_pos : 0 ≤ polymerZReal incompat M_pin w / polymerZReal incompat M w :=
            div_nonneg hZpin_pos.le hZM_pos.le
          have hcast : ‖polymerZ incompat M_pin (fun δ => (w δ : ℂ)) /
              polymerZ incompat M (fun δ => (w δ : ℂ))‖ =
              |polymerZReal incompat M_pin w / polymerZReal incompat M w| := by
            rw [← polymerZReal_cast, ← polymerZReal_cast, ← Complex.ofReal_div,
              Complex.norm_real, Real.norm_eq_abs]
          rw [hcast, abs_of_nonneg hdiv_pos] at hC_rat
          exact hC_rat
        have hsum_bd := kp_pin_sum_le incompat hrefl hΛU hγ a ρ hρ hK
        set t := ρ γ * Real.exp (a γ)
        have ht_nn : 0 ≤ t := mul_nonneg (hρ γ (hΛU hγ)) (Real.exp_pos _).le
        set uR := w γ * (polymerZReal incompat M_pin w / polymerZReal incompat M w)
        have hdecomp : polymerZReal incompat Λ w = polymerZReal incompat M w * (1 + uR) := by
          have hd : polymerZReal incompat Λ w =
              polymerZReal incompat M w + w γ * polymerZReal incompat M_pin w :=
            polymerZGen_decomp incompat hrefl hsym Λ hγ w
          have hmul : polymerZReal incompat M w * uR =
              w γ * polymerZReal incompat M_pin w := by
            unfold uR
            rw [← mul_assoc, mul_comm (polymerZReal incompat M w) (w γ), mul_assoc,
              mul_div_cancel₀ _ hZM_pos.ne']
          rw [hd, mul_add, mul_one, hmul]
        have huR_abs : |uR| ≤ t * Real.exp (-t) := by
          unfold uR
          rw [abs_mul, abs_of_nonneg (div_nonneg hZpin_pos.le hZM_pos.le)]
          have h1 : |w γ| * (polymerZReal incompat M_pin w / polymerZReal incompat M w) ≤
              ρ γ * Real.exp (a γ - t) :=
            le_trans (mul_le_mul (hw γ (hΛU hγ)) hR_rat
              (div_nonneg hZpin_pos.le hZM_pos.le) (hρ γ (hΛU hγ)))
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_bd) (hρ γ (hΛU hγ)))
          have h2 : ρ γ * Real.exp (a γ - t) = t * Real.exp (-t) := by
            rw [sub_eq_add_neg, Real.exp_add]
            unfold t
            ring
          exact h2 ▸ h1
        have huR_lo : Real.exp (-t) ≤ 1 + uR := by
          have hle1 := le_trans huR_abs (mul_exp_neg_le_one_sub t)
          linarith [(abs_le.mp hle1).1]
        have huR_hi : 1 + uR ≤ Real.exp t := by
          have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hle_t : |uR| ≤ t := le_trans huR_abs (by nlinarith)
          have h1pt : 1 + uR ≤ 1 + t := by linarith [(abs_le.mp hle_t).2]
          exact le_trans h1pt (by linarith [Real.add_one_le_exp t])
        refine ⟨?_, ?_, ?_⟩
        · rw [hdecomp]
          exact mul_pos hZM_pos (lt_of_lt_of_le (Real.exp_pos (-t)) huR_lo)
        · rw [hdecomp]
          exact mul_le_mul_of_nonneg_left huR_hi hZM_pos.le
        · intro hw_neg
          rw [hdecomp]
          have huR_np : uR ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hw_neg (div_nonneg hZpin_pos.le hZM_pos.le)
          nlinarith
      obtain ⟨γ₀, hγ₀⟩ := hne
      have hZΛ_pos := (hone γ₀ hγ₀).1
      refine ⟨hZΛ_pos, ?_, ?_⟩
      · by_cases heq : Λ' = Λ
        · subst heq
          simp
        · have hsd_ne : (Λ \ Λ').Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
            exact heq (Finset.Subset.antisymm hΛ' hem)
          obtain ⟨γ, hγ_sd⟩ := hsd_ne
          obtain ⟨hγΛ, hγ_not_Λ'⟩ := Finset.mem_sdiff.mp hγ_sd
          set M := Λ.erase γ
          have hM_card : M.card ≤ n :=
            Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγΛ) hcard)
          have hMU : M ⊆ U := fun x hx => hΛU (Finset.mem_of_mem_erase hx)
          have hΛ'M : Λ' ⊆ M :=
            fun x hx => Finset.mem_erase.mpr ⟨fun hxeq => hγ_not_Λ' (hxeq ▸ hx), hΛ' hx⟩
          have hih_up := (ih M Λ' hM_card hMU hΛ'M).2.1
          have hone_up := (hone γ hγΛ).2.1
          have hsd_ins : insert γ (M \ Λ') = Λ \ Λ' := by
            ext x
            simp only [M, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨⟨_, hxΛ⟩, hxΛ'⟩)
              · exact ⟨hγΛ, hγ_not_Λ'⟩
              · exact ⟨hxΛ, hxΛ'⟩
            · rintro ⟨hxΛ, hxΛ'⟩
              by_cases hxγ : x = γ
              · exact Or.inl hxγ
              · exact Or.inr ⟨⟨hxγ, hxΛ⟩, hxΛ'⟩
          have hγ_not_msd : γ ∉ M \ Λ' :=
            fun hm => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1 rfl
          calc
            polymerZReal incompat Λ w ≤
                polymerZReal incompat M w * Real.exp (ρ γ * Real.exp (a γ)) := hone_up
            _ ≤ (polymerZReal incompat Λ' w *
                  Real.exp (∑ δ ∈ M \ Λ', ρ δ * Real.exp (a δ))) *
                  Real.exp (ρ γ * Real.exp (a γ)) :=
                mul_le_mul_of_nonneg_right hih_up (Real.exp_pos _).le
            _ = polymerZReal incompat Λ' w *
                  Real.exp (∑ δ ∈ Λ \ Λ', ρ δ * Real.exp (a δ)) := by
                rw [mul_assoc, ← Real.exp_add, ← hsd_ins, Finset.sum_insert hγ_not_msd, add_comm]
      · intro hw_neg
        by_cases heq : Λ' = Λ
        · subst heq; exact le_rfl
        · have hsd_ne : (Λ \ Λ').Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
            exact heq (Finset.Subset.antisymm hΛ' hem)
          obtain ⟨γ, hγ_sd⟩ := hsd_ne
          obtain ⟨hγΛ, hγ_not_Λ'⟩ := Finset.mem_sdiff.mp hγ_sd
          set M := Λ.erase γ
          have hM_card : M.card ≤ n :=
            Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγΛ) hcard)
          have hMU : M ⊆ U := fun x hx => hΛU (Finset.mem_of_mem_erase hx)
          have hΛ'M : Λ' ⊆ M :=
            fun x hx => Finset.mem_erase.mpr ⟨fun hxeq => hγ_not_Λ' (hxeq ▸ hx), hΛ' hx⟩
          have hw_neg_M : ∀ δ ∈ M \ Λ', w δ ≤ 0 := fun δ hδ =>
            hw_neg δ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hδ).1, (Finset.mem_sdiff.mp hδ).2⟩)
          exact le_trans ((hone γ hγΛ).2.2 (hw_neg γ hγ_sd))
            ((ih M Λ' hM_card hMU hΛ'M).2.2 hw_neg_M)

theorem lemma_3_polymer_neg_real {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    (hsym : ∀ γ₁ γ₂ : P, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (U Λ Λ' : Finset P) (hΛU : Λ ⊆ U) (hΛ' : Λ' ⊆ Λ)
    (a ρ : P → ℝ) (ha : ∀ γ ∈ U, 0 ≤ a γ) (hρ : ∀ γ ∈ U, 0 ≤ ρ γ)
    (hK : ∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ), ρ γ' * Real.exp (a γ')) ≤ a γ) :
    0 < polymerZReal incompat Λ (fun γ => -ρ γ) ∧
      polymerZReal incompat Λ (fun γ => -ρ γ) ≤
        polymerZReal incompat Λ' (fun γ => -ρ γ) ∧
      polymerZReal incompat Λ' (fun γ => -ρ γ) /
          polymerZReal incompat Λ (fun γ => -ρ γ) ≤
        Real.exp (∑ γ ∈ Λ \ Λ', ρ γ * Real.exp (a γ)) := by
  have hw_abs : ∀ γ ∈ U, |-ρ γ| ≤ ρ γ := by
    intro γ hγ
    rw [abs_neg, abs_of_nonneg (hρ γ hγ)]
  have hb := polymerZReal_bounds incompat hrefl hsym U a ρ (fun γ => -ρ γ)
    ha hρ hK hw_abs Λ.card Λ Λ' le_rfl hΛU hΛ'
  have hb' := polymerZReal_bounds incompat hrefl hsym U a ρ (fun γ => -ρ γ)
    ha hρ hK hw_abs Λ'.card Λ' Λ' le_rfl (Finset.Subset.trans hΛ' hΛU) le_rfl
  have hneg : ∀ γ ∈ Λ \ Λ', -ρ γ ≤ 0 := fun γ hγ =>
    neg_nonpos.mpr (hρ γ (hΛU (Finset.mem_sdiff.mp hγ).1))
  have hC := (lemma_3_polymer_induction incompat hrefl hsym U Λ Λ' hΛU hΛ' a ρ ha hρ hK
    (fun γ => ((-ρ γ : ℝ) : ℂ)) (fun γ hγ => by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hw_abs γ hγ)).2
  have hcast : ‖polymerZ incompat Λ' (fun γ => ((-ρ γ : ℝ) : ℂ)) /
      polymerZ incompat Λ (fun γ => ((-ρ γ : ℝ) : ℂ))‖ =
      polymerZReal incompat Λ' (fun γ => -ρ γ) /
        polymerZReal incompat Λ (fun γ => -ρ γ) := by
    rw [← polymerZReal_cast, ← polymerZReal_cast, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hb'.1.le hb.1.le)]
  rw [hcast] at hC
  exact ⟨hb.1, hb.2.2 hneg, hC⟩

theorem theorem_KP_pinned_log_bound {P : Type*}
    (incompat : P → P → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ : P, incompat γ γ)
    (hsym : ∀ γ₁ γ₂ : P, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (U Λ : Finset P) (hΛU : Λ ⊆ U) (γ₀ : P) (hγ₀ : γ₀ ∈ U)
    (a ρ w : P → ℝ) (ha : ∀ γ ∈ U, 0 ≤ a γ) (hρ : ∀ γ ∈ U, 0 ≤ ρ γ)
    (hK : ∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ), ρ γ' * Real.exp (a γ')) ≤ a γ)
    (hw : ∀ γ ∈ U, |w γ| ≤ ρ γ) :
    (0 ≤ Real.log (polymerZReal incompat (Λ.filter (fun γ => ¬ incompat γ₀ γ)) (fun γ => -ρ γ)) -
        Real.log (polymerZReal incompat Λ (fun γ => -ρ γ)) ∧
      Real.log (polymerZReal incompat (Λ.filter (fun γ => ¬ incompat γ₀ γ)) (fun γ => -ρ γ)) -
          Real.log (polymerZReal incompat Λ (fun γ => -ρ γ)) ≤ a γ₀) ∧
    (0 < polymerZReal incompat Λ w ∧
      |Real.log (polymerZReal incompat Λ w) -
          Real.log (polymerZReal incompat (Λ.filter (fun γ => ¬ incompat γ₀ γ)) w)| ≤ a γ₀) := by
  classical
  set Λ' := Λ.filter (fun γ => ¬ incompat γ₀ γ)
  have hΛ' : Λ' ⊆ Λ := Finset.filter_subset _ Λ
  have hsd_sub : Λ \ Λ' ⊆ U.filter (incompat γ₀) := by
    intro γ hγ
    obtain ⟨hγΛ, hγn⟩ := Finset.mem_sdiff.mp hγ
    have hinc : incompat γ₀ γ := by
      by_contra hni
      exact hγn (Finset.mem_filter.mpr ⟨hγΛ, hni⟩)
    exact Finset.mem_filter.mpr ⟨hΛU hγΛ, hinc⟩
  have hsum_le : (∑ γ ∈ Λ \ Λ', ρ γ * Real.exp (a γ)) ≤ a γ₀ := by
    have hnn : ∀ γ ∈ U.filter (incompat γ₀), γ ∉ Λ \ Λ' → 0 ≤ ρ γ * Real.exp (a γ) :=
      fun γ hγ _ => mul_nonneg (hρ γ (Finset.mem_filter.mp hγ).1) (Real.exp_pos _).le
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsd_sub hnn) (hK γ₀ hγ₀)
  obtain ⟨hneg_pos, hneg_le, hneg_rat⟩ :=
    lemma_3_polymer_neg_real incompat hrefl hsym U Λ Λ' hΛU hΛ' a ρ ha hρ hK
  have hneg_pos' : 0 < polymerZReal incompat Λ' (fun γ => -ρ γ) :=
    lt_of_lt_of_le hneg_pos hneg_le
  have hlog_neg_ge : 0 ≤ Real.log (polymerZReal incompat Λ' (fun γ => -ρ γ)) -
      Real.log (polymerZReal incompat Λ (fun γ => -ρ γ)) :=
    sub_nonneg.mpr (Real.log_le_log hneg_pos hneg_le)
  have hlog_neg_le : Real.log (polymerZReal incompat Λ' (fun γ => -ρ γ)) -
      Real.log (polymerZReal incompat Λ (fun γ => -ρ γ)) ≤ a γ₀ := by
    rw [← Real.log_div hneg_pos'.ne' hneg_pos.ne']
    have hexp_le : polymerZReal incompat Λ' (fun γ => -ρ γ) /
        polymerZReal incompat Λ (fun γ => -ρ γ) ≤ Real.exp (a γ₀) :=
      le_trans hneg_rat (Real.exp_le_exp.mpr hsum_le)
    exact (Real.log_le_log (div_pos hneg_pos' hneg_pos) hexp_le).trans_eq (Real.log_exp _)
  have hbw := polymerZReal_bounds incompat hrefl hsym U a ρ w ha hρ hK hw Λ.card Λ Λ' le_rfl hΛU hΛ'
  have hbw' := polymerZReal_bounds incompat hrefl hsym U a ρ w ha hρ hK hw
    Λ'.card Λ' Λ' le_rfl (Finset.Subset.trans hΛ' hΛU) le_rfl
  have hw_up : Real.log (polymerZReal incompat Λ w) - Real.log (polymerZReal incompat Λ' w) ≤
      a γ₀ := by
    rw [← Real.log_div hbw.1.ne' hbw'.1.ne']
    have hdiv_le : polymerZReal incompat Λ w / polymerZReal incompat Λ' w ≤ Real.exp (a γ₀) := by
      rw [div_le_iff₀ hbw'.1, mul_comm]
      exact le_trans hbw.2.1
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hbw'.1.le)
    exact (Real.log_le_log (div_pos hbw.1 hbw'.1) hdiv_le).trans_eq (Real.log_exp _)
  have hwC := (lemma_3_polymer_induction incompat hrefl hsym U Λ Λ' hΛU hΛ' a ρ ha hρ hK
    (fun γ => (w γ : ℂ)) (fun γ hγ => by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hw γ hγ)).2
  have hcast : ‖polymerZ incompat Λ' (fun γ => (w γ : ℂ)) /
      polymerZ incompat Λ (fun γ => (w γ : ℂ))‖ =
      polymerZReal incompat Λ' w / polymerZReal incompat Λ w := by
    rw [← polymerZReal_cast, ← polymerZReal_cast, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hbw'.1.le hbw.1.le)]
  rw [hcast] at hwC
  have hw_lo : -(a γ₀) ≤ Real.log (polymerZReal incompat Λ w) -
      Real.log (polymerZReal incompat Λ' w) := by
    have hrev : Real.log (polymerZReal incompat Λ' w) - Real.log (polymerZReal incompat Λ w) ≤
        a γ₀ := by
      rw [← Real.log_div hbw'.1.ne' hbw.1.ne']
      have hdiv_le : polymerZReal incompat Λ' w / polymerZReal incompat Λ w ≤ Real.exp (a γ₀) :=
        le_trans hwC (Real.exp_le_exp.mpr hsum_le)
      exact (Real.log_le_log (div_pos hbw'.1 hbw.1) hdiv_le).trans_eq (Real.log_exp _)
    linarith
  exact ⟨⟨hlog_neg_ge, hlog_neg_le⟩, ⟨hbw.1, abs_le.mpr ⟨hw_lo, hw_up⟩⟩⟩

theorem corollary_KP_weighted_tail {P ι : Type*}
    (incompat : P → P → Prop) [DecidableRel incompat]
    (U : Finset P) (a d w : P → ℝ)
    (_hd : ∀ γ ∈ U, 0 ≤ d γ)
    (hwK : ∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ), |w γ'| * Real.exp (a γ' + d γ')) ≤ a γ)
    (T : Finset ι) (c sz : ι → ℝ) {α δ L : ℝ}
    (hc : ∀ i ∈ T, 0 ≤ c i) (hδ : 0 ≤ δ) (hsz : ∀ i ∈ T, L ≤ sz i)
    (hsum : (∑ i ∈ T, c i * Real.exp (δ * sz i)) ≤ α) :
    (∀ γ ∈ U, (∑ γ' ∈ U.filter (incompat γ),
        (|w γ'| * Real.exp (d γ')) * Real.exp (a γ')) ≤ a γ) ∧
      (∑ i ∈ T, c i) ≤ α * Real.exp (-δ * L) := by
  refine ⟨fun γ hγ => ?_, ?_⟩
  · have heq : (∑ γ' ∈ U.filter (incompat γ), (|w γ'| * Real.exp (d γ')) * Real.exp (a γ')) =
        ∑ γ' ∈ U.filter (incompat γ), |w γ'| * Real.exp (a γ' + d γ') := by
      refine Finset.sum_congr rfl fun γ' _ => ?_
      rw [Real.exp_add]
      ring
    rw [heq]
    exact hwK γ hγ
  · have hmul : (∑ i ∈ T, c i) * Real.exp (δ * L) ≤ ∑ i ∈ T, c i * Real.exp (δ * sz i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsz i hi) hδ)) (hc i hi)
    have hle_α : (∑ i ∈ T, c i) * Real.exp (δ * L) ≤ α := le_trans hmul hsum
    have hm := mul_le_mul_of_nonneg_right hle_α (Real.exp_pos (-δ * L)).le
    have hcancel : (∑ i ∈ T, c i) * Real.exp (δ * L) * Real.exp (-δ * L) = ∑ i ∈ T, c i := by
      rw [mul_assoc, ← Real.exp_add]
      have hz : δ * L + -δ * L = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    linarith

/-! ## Section 7. `Proposition P` (`69.12`) and `Theorem S` (`69.31`) -/

structure HypothesisPG where
  Z1 : ℝ
  Z2 : ℝ
  Zpoly1 : ℝ
  Zpoly2 : ℝ
  c : ℝ
  V1 : ℝ
  V2 : ℝ
  short1 : ℝ
  short2 : ℝ
  long1 : ℝ
  long2 : ℝ
  α : ℝ
  δ : ℝ
  L : ℝ
  hZpoly1_pos : 0 < Zpoly1
  hZpoly2_pos : 0 < Zpoly2
  hZ1_eq : Z1 = Real.exp (c * V1) * Zpoly1
  hZ2_eq : Z2 = Real.exp (c * V2) * Zpoly2
  hV2 : V2 = 2 * V1
  hlog1 : Real.log Zpoly1 = short1 + long1
  hlog2 : Real.log Zpoly2 = short2 + long2
  hlift : short2 = 2 * short1
  hlong1 : |long1| ≤ V1 * α * Real.exp (-δ * L)
  hlong2 : |long2| ≤ V2 * α * Real.exp (-δ * L)

theorem proposition_P_69_12 (h : HypothesisPG) :
    |2 * Real.log h.Z1 - Real.log h.Z2| ≤
      (2 * h.V1 + h.V2) * h.α * Real.exp (-h.δ * h.L) ∧
    |2 * Real.log h.Z1 - Real.log h.Z2| ≤
      4 * h.V1 * h.α * Real.exp (-h.δ * h.L) := by
  have hlogZ1 : Real.log h.Z1 = h.c * h.V1 + (h.short1 + h.long1) := by
    rw [h.hZ1_eq, Real.log_mul (Real.exp_pos _).ne' h.hZpoly1_pos.ne', Real.log_exp, h.hlog1]
  have hlogZ2 : Real.log h.Z2 = h.c * h.V2 + (h.short2 + h.long2) := by
    rw [h.hZ2_eq, Real.log_mul (Real.exp_pos _).ne' h.hZpoly2_pos.ne', Real.log_exp, h.hlog2]
  have hdiff : 2 * Real.log h.Z1 - Real.log h.Z2 = 2 * h.long1 - h.long2 := by
    rw [hlogZ1, hlogZ2, h.hV2, h.hlift]
    ring
  obtain ⟨hl1_lo, hl1_hi⟩ := abs_le.mp h.hlong1
  obtain ⟨hl2_lo, hl2_hi⟩ := abs_le.mp h.hlong2
  have hdist : (2 * h.V1 + h.V2) * h.α * Real.exp (-h.δ * h.L) =
      2 * (h.V1 * h.α * Real.exp (-h.δ * h.L)) +
        h.V2 * h.α * Real.exp (-h.δ * h.L) := by ring
  have hb1 : |2 * Real.log h.Z1 - Real.log h.Z2| ≤
      (2 * h.V1 + h.V2) * h.α * Real.exp (-h.δ * h.L) := by
    rw [hdiff, hdist]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb2 : (2 * h.V1 + h.V2) * h.α * Real.exp (-h.δ * h.L) =
      4 * h.V1 * h.α * Real.exp (-h.δ * h.L) := by
    rw [h.hV2]
    ring
  exact ⟨hb1, hb2 ▸ hb1⟩

theorem theorem_S_plaquette_activity {β s : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 5) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    Real.exp (β * s) = Real.cosh β * (1 + (Real.exp (β * s) / Real.cosh β - 1)) ∧
      |Real.exp (β * s) / Real.cosh β - 1| ≤ Real.tanh β ∧
      Real.tanh β ≤ β := by
  have hcosh_pos : 0 < Real.cosh β := Real.cosh_pos β
  have hid1 : Real.exp (β * s) = Real.cosh β * (1 + (Real.exp (β * s) / Real.cosh β - 1)) := by
    field_simp [hcosh_pos.ne']
    ring
  have hbs_lo : -β ≤ β * s := by nlinarith
  have hbs_hi : β * s ≤ β := by nlinarith
  have hexp_lo : Real.exp (-β) / Real.cosh β - 1 ≤ Real.exp (β * s) / Real.cosh β - 1 := by
    have hd := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hbs_lo) hcosh_pos.le
    linarith
  have hexp_hi : Real.exp (β * s) / Real.cosh β - 1 ≤ Real.exp β / Real.cosh β - 1 := by
    have hd := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hbs_hi) hcosh_pos.le
    linarith
  have hsum_pos : 0 < Real.exp β + Real.exp (-β) := by positivity
  have htanh_hi : Real.exp β / Real.cosh β - 1 = Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]
    field_simp [hsum_pos.ne']
    ring
  have htanh_lo : Real.exp (-β) / Real.cosh β - 1 = -Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]
    field_simp [hsum_pos.ne']
    ring
  have habs : |Real.exp (β * s) / Real.cosh β - 1| ≤ Real.tanh β :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have htanh_le : Real.tanh β ≤ β := by
    have hq := exp_sub_one_le_quartic (x := 2 * β) (by linarith) (by linarith)
    set P := 1 + 2 * β + (2 * β) ^ 2 / 2 + (2 * β) ^ 3 / 6 + (5 / 96) * (2 * β) ^ 4
    have hexp_le_P : Real.exp (2 * β) ≤ P := by unfold P; linarith
    have hmul1 : Real.exp (2 * β) * (1 - β) ≤ P * (1 - β) :=
      mul_le_mul_of_nonneg_right hexp_le_P (by linarith)
    have hpoly_gap : (1 + β) - P * (1 - β) =
        (2 / 3) * β ^ 3 + (1 / 2) * β ^ 4 + (5 / 6) * β ^ 5 := by
      unfold P
      ring
    have hgap_nn : 0 ≤ (2 / 3) * β ^ 3 + (1 / 2) * β ^ 4 + (5 / 6) * β ^ 5 := by positivity
    have hcore2 : Real.exp (2 * β) - 1 ≤ β * (Real.exp (2 * β) + 1) := by linarith
    have hm := mul_le_mul_of_nonneg_right hcore2 (Real.exp_pos (-β)).le
    have hl : (Real.exp (2 * β) - 1) * Real.exp (-β) = Real.exp β - Real.exp (-β) := by
      rw [sub_mul, one_mul, ← Real.exp_add]
      have h2b : 2 * β + -β = β := by ring
      rw [h2b]
    have hr : β * (Real.exp (2 * β) + 1) * Real.exp (-β) =
        β * (Real.exp β + Real.exp (-β)) := by
      have hdist : β * (Real.exp (2 * β) + 1) * Real.exp (-β) =
          β * (Real.exp (2 * β) * Real.exp (-β) + Real.exp (-β)) := by ring
      rw [hdist, ← Real.exp_add]
      have h2b : 2 * β + -β = β := by ring
      rw [h2b]
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hcosh_pos, Real.sinh_eq, Real.cosh_eq]
    linarith
  exact ⟨hid1, habs, htanh_le⟩

private theorem anchor_bar_all_ge_seven {L : ℕ} (hL : 7 ≤ L) :
    192 * L ^ 4 * 80 ≤ 20 * 8 ^ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    exact AnchorNumbers.anchor_bar_at_seven
  | succ k ih =>
    have hk2 : 2 ≤ 7 + k := by omega
    have hfall := AnchorNumbers.anchor_falls (7 + k) hk2
    have hstep : 7 + (k + 1) = (7 + k) + 1 := by omega
    rw [hstep]
    calc
      192 * ((7 + k) + 1) ^ 4 * 80 ≤ 192 * (8 * (7 + k) ^ 4) * 80 :=
        Nat.mul_le_mul_right 80 (Nat.mul_le_mul_left 192 hfall)
      _ = 8 * (192 * (7 + k) ^ 4 * 80) := by ring
      _ ≤ 8 * (20 * 8 ^ (7 + k)) := Nat.mul_le_mul_left 8 ih
      _ = 20 * 8 ^ ((7 + k) + 1) := by rw [pow_succ]; ring

private theorem exp_neg_mul_nat {δ : ℝ} (hδ : Real.exp δ = 8) (L : ℕ) :
    Real.exp (-δ * (L : ℝ)) = 1 / (8 : ℝ) ^ L := by
  have hpos : Real.exp (δ * (L : ℝ)) = (8 : ℝ) ^ L := by
    induction L with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [mul_add, mul_one, Real.exp_add, ih, hδ, pow_succ]
  rw [neg_mul, Real.exp_neg, hpos, one_div]

theorem theorem_S_69_31 {β : ℝ} {L : ℕ}
    (hβ0 : 0 ≤ β) (hβ_bar : β ≤ 1 / 7000) (hL : 7 ≤ L)
    (hPG : HypothesisPG)
    (hV1 : hPG.V1 = 48 * (L : ℝ) ^ 4)
    (hα : hPG.α = 1 / 20)
    (hδ : Real.exp hPG.δ = 8)
    (hL_eq : hPG.L = (L : ℝ)) :
    let x := β * Real.exp (1 / 20 : ℝ) * 8
    x ≤ 3368 / 2800000 ∧
      21 * x / (1 - 400 * x) ≤ 1 / 20 ∧
      |2 * Real.log hPG.Z1 - Real.log hPG.Z2| ≤
        192 * (L : ℝ) ^ 4 * (1 / 20) / (8 : ℝ) ^ L ∧
      |2 * Real.log hPG.Z1 - Real.log hPG.Z2| ≤ 1 / 80 := by
  intro x
  have hq := exp_sub_one_le_quartic (x := 1 / 20) (by norm_num) (by norm_num)
  have hexp_120 : Real.exp (1 / 20 : ℝ) ≤ 421 / 400 := by linarith
  have hx_nn : 0 ≤ x := by unfold x; positivity
  have hx_le : x ≤ 3368 / 2800000 := by
    unfold x
    have hm1 : β * Real.exp (1 / 20 : ℝ) ≤ (1 / 7000) * (421 / 400) :=
      mul_le_mul hβ_bar hexp_120 (Real.exp_pos _).le (by norm_num)
    linarith
  have hcrit_nat : (20 * (21 * 3368) : ℕ) ≤ 1452800 := AnchorNumbers.anchor_criterion
  have hcrit_real : (20 : ℝ) * (21 * 3368) ≤ 1452800 := by exact_mod_cast hcrit_nat
  have hden_pos : 0 < 1 - 400 * x := by linarith [hx_nn]
  have hkp_bar : 21 * x / (1 - 400 * x) ≤ 1 / 20 := by
    rw [div_le_iff₀ hden_pos]
    linarith [hx_nn, hcrit_real]
  have hpP := (proposition_P_69_12 hPG).2
  rw [hV1, hα, hL_eq, exp_neg_mul_nat hδ L] at hpP
  have hlong_eq : 4 * (48 * (L : ℝ) ^ 4) * (1 / 20) * (1 / (8 : ℝ) ^ L) =
      192 * (L : ℝ) ^ 4 * (1 / 20) / (8 : ℝ) ^ L := by ring
  have hbd_L : |2 * Real.log hPG.Z1 - Real.log hPG.Z2| ≤
      192 * (L : ℝ) ^ 4 * (1 / 20) / (8 : ℝ) ^ L := hlong_eq ▸ hpP
  have hbar_nat := anchor_bar_all_ge_seven hL
  have hbar_real : (192 : ℝ) * (L : ℝ) ^ 4 * 80 ≤ 20 * (8 : ℝ) ^ L := by
    exact_mod_cast hbar_nat
  have h8_pos : (0 : ℝ) < (8 : ℝ) ^ L := pow_pos (by norm_num) L
  have h180 : 192 * (L : ℝ) ^ 4 * (1 / 20) / (8 : ℝ) ^ L ≤ 1 / 80 := by
    rw [div_le_div_iff₀ h8_pos (by norm_num)]
    linarith
  exact ⟨hx_le, hkp_bar, hbd_L, le_trans hbd_L h180⟩

/-! ## Section 8. `Theorem I` and `Theorem I'` (`69.31` Limit State and Slab Clustering) -/

theorem four_doublings_to_coarse_bar :
    (68 * (1 / 80 : ℝ)) ^ 16 / 68 ≤ 1 / 300 := by
  have hnat : (300 * 68 ^ 15 : ℕ) ≤ 80 ^ 16 := AnchorNumbers.four_doublings_base
  have hreal : (300 : ℝ) * 68 ^ 15 ≤ 80 ^ 16 := by exact_mod_cast hnat
  have hid : (68 * (1 / 80 : ℝ)) ^ 16 / 68 = (68 : ℝ) ^ 15 / 80 ^ 16 := by norm_num
  rw [hid, div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

theorem theorem_I_and_I_prime {N t : ℕ} {A0 supO supO' C_inf : ℝ}
    (hN : 0 < N) (hA0_pos : 0 < A0) (hA0_bar : A0 ≤ 1 / 80)
    (hsupO : 0 ≤ supO) (hsupO' : 0 ≤ supO')
    (E E_sym d C x1 rem1 rem2 : ℕ → ℝ)
    (hd_step : ∀ k : ℕ, |E (k + 1) - E k| ≤ d k)
    (hd_sum : Summable d)
    (hsym_cube : ∀ k : ℕ, E_sym k = E k)
    (hC_lim : Filter.Tendsto C Filter.atTop (nhds C_inf))
    (hrem1 : Filter.Tendsto rem1 Filter.atTop (nhds 0))
    (hrem2 : Filter.Tendsto rem2 Filter.atTop (nhds 0))
    (hx1_nn : ∀ k : ℕ, 0 ≤ x1 k)
    (hx1_le : ∀ k : ℕ, x1 k ≤ Real.exp (-(Real.log (1 / (68 * A0)) / (N : ℝ))))
    (hC_bd : ∀ k : ℕ, |C k| ≤ supO * supO' * ((x1 k) ^ t + rem1 k + 5 * rem2 k)) :
    (∃ E_inf : ℝ, Filter.Tendsto E Filter.atTop (nhds E_inf) ∧
      Filter.Tendsto E_sym Filter.atTop (nhds E_inf)) ∧
    (68 * A0) ^ 16 / 68 ≤ 1 / 300 ∧
    (13 / 80 : ℝ) / (N : ℝ) ≤ Real.log (1 / (68 * A0)) / (N : ℝ) ∧
    |C_inf| ≤ supO * supO' * Real.exp (-(Real.log (1 / (68 * A0)) / (N : ℝ)) * (t : ℝ)) := by
  have hu_norm : Summable (fun k : ℕ => ‖E (k + 1) - E k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hd_step k) hd_sum
  have hu_sum : Summable (fun k : ℕ => E (k + 1) - E k) := Summable.of_norm hu_norm
  have htel : ∀ n : ℕ, E 0 + (∑ k ∈ Finset.range n, (E (k + 1) - E k)) = E n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      ring
  have hE_lim0 : Filter.Tendsto
      (fun n : ℕ => E 0 + ∑ k ∈ Finset.range n, (E (k + 1) - E k))
      Filter.atTop (nhds (E 0 + ∑' k : ℕ, (E (k + 1) - E k))) :=
    tendsto_const_nhds.add hu_sum.hasSum.tendsto_sum_nat
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds (E 0 + ∑' k : ℕ, (E (k + 1) - E k))) :=
    hE_lim0.congr htel
  have hEsym_lim : Filter.Tendsto E_sym Filter.atTop
      (nhds (E 0 + ∑' k : ℕ, (E (k + 1) - E k))) :=
    hE_lim.congr fun k => (hsym_cube k).symm
  have hfour : (68 * A0) ^ 16 / 68 ≤ 1 / 300 := by
    have hpow : (68 * A0) ^ 16 / 68 ≤ (68 * (1 / 80 : ℝ)) ^ 16 / 68 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) 16) (by norm_num)
    exact le_trans hpow four_doublings_to_coarse_bar
  have hcA0_pos : 0 < 68 * A0 := mul_pos (by norm_num) hA0_pos
  have hinv_ge : (80 / 68 : ℝ) ≤ 1 / (68 * A0) := by
    rw [div_le_div_iff₀ (by norm_num) hcA0_pos]
    linarith
  have hrate0 : (13 / 80 : ℝ) ≤ Real.log (1 / (68 * A0)) :=
    le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hinv_ge)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrate : (13 / 80 : ℝ) / (N : ℝ) ≤ Real.log (1 / (68 * A0)) / (N : ℝ) :=
    div_le_div_of_nonneg_right hrate0 hNR_pos.le
  set m := Real.log (1 / (68 * A0)) / (N : ℝ)
  have hexp_pow_all : ∀ n : ℕ, (Real.exp (-m)) ^ n = Real.exp (-m * (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
  have hexp_pow : (Real.exp (-m)) ^ t = Real.exp (-m * (t : ℝ)) := hexp_pow_all t
  have hC_upper : ∀ k : ℕ,
      |C k| ≤ supO * supO' * (Real.exp (-m * (t : ℝ)) + rem1 k + 5 * rem2 k) := by
    intro k
    have hx_pow : (x1 k) ^ t ≤ Real.exp (-m * (t : ℝ)) :=
      hexp_pow ▸ pow_le_pow_left₀ (hx1_nn k) (hx1_le k) t
    have hsup_nn : 0 ≤ supO * supO' := mul_nonneg hsupO hsupO'
    exact le_trans (hC_bd k) (mul_le_mul_of_nonneg_left (by linarith) hsup_nn)
  have hRHS_lim : Filter.Tendsto
      (fun k : ℕ => supO * supO' * (Real.exp (-m * (t : ℝ)) + rem1 k + 5 * rem2 k))
      Filter.atTop (nhds (supO * supO' * Real.exp (-m * (t : ℝ)))) := by
    have hinner : Filter.Tendsto
        (fun k : ℕ => Real.exp (-m * (t : ℝ)) + rem1 k + 5 * rem2 k)
        Filter.atTop (nhds (Real.exp (-m * (t : ℝ)) + 0 + 5 * 0)) :=
      (tendsto_const_nhds.add hrem1).add (tendsto_const_nhds.mul hrem2)
    simpa using tendsto_const_nhds.mul hinner
  have hC_inf_le : |C_inf| ≤ supO * supO' * Real.exp (-m * (t : ℝ)) :=
    le_of_tendsto_of_tendsto hC_lim.abs hRHS_lim (Filter.Eventually.of_forall hC_upper)
  exact ⟨⟨E 0 + ∑' k : ℕ, (E (k + 1) - E k), hE_lim, hEsym_lim⟩, hfour, hrate, hC_inf_le⟩

#print axioms F_4d_sharp_eq_step
#print axioms two_fifths_lt_log_two
#print axioms B_sharp_le_B_rat_ub
#print axioms bar_2d_sharp
#print axioms bar_3d_sharp
#print axioms bar_4d_sharp
#print axioms lemma_M_B_sharp
#print axioms lemma_M_B_map
#print axioms lemma_C_comp_B_sharp
#print axioms F_2d_sharp_le_sq
#print axioms F_3d_sharp_le_sq
#print axioms F_4d_sharp_le_sq
#print axioms theorem_E_sharp_seq_2d
#print axioms theorem_E_sharp_seq_3d
#print axioms theorem_E_sharp_seq_4d
#print axioms theorem_E_sharp_4d
#print axioms theorem_E_sharp_4d_gap
#print axioms three_doublings_real
#print axioms theorem_G_crossover_and_uv
#print axioms one_fourth_lt_log_four_thirds
#print axioms B_map_le_B_map_rat_ub
#print axioms bar_4d_coarse
#print axioms lemma_C_comp_B_map
#print axioms F_4d_map_le_sq
#print axioms seven_step_4d_coarse_bound
#print axioms rate_const_coarse_real
#print axioms theorem_E_coarse_4d
#print axioms theorem_E_coarse_4d_gap
#print axioms lemma_3_polymer_induction
#print axioms lemma_3_polymer_neg_real
#print axioms theorem_KP_pinned_log_bound
#print axioms corollary_KP_weighted_tail
#print axioms proposition_P_69_12
#print axioms theorem_S_plaquette_activity
#print axioms theorem_S_69_31
#print axioms four_doublings_to_coarse_bar
#print axioms theorem_I_and_I_prime

end SwapDefectChain
