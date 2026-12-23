/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SwapDefectChain

/-!
# A fixed point of the sharp doubling map is zero or above a floor, in dimensions two to four

WHAT IT BINDS. The doubling maps of the library: `SwapDefectSpine.B_sharp` (Theorem B♯: the
defect of a box doubled in one direction is at most `B_sharp` of the defect), and the maps
`SwapDefectChain.F_2d_sharp`, `SwapDefectChain.F_3d_sharp`, `SwapDefectSpine.F_4d_sharp` of
Theorem E♯, which bound the defect of the box of the next scale by the defect of the box of
this scale (`SwapDefectSpine.seven_step_4d_bound` in four dimensions), with their envelopes
`q2_2d`, `q1_3d`, `q0_4d`. The library holds `F ≤ c A²` up to the bars `1/6`, `1/22`, `1/80`.

WHAT IT PROVES.
* `B_sharp_scale`: `B_sharp (lam * x) ≤ lam ^ 2 * B_sharp x` for `0 ≤ lam ≤ 1` and
  `0 ≤ x < log 2`, from Lemma M (`SwapDefectChain.lemma_M_B_sharp`).
* `B_sharp_le_wide`: a rational cap of `B_sharp` at every `0 ≤ x ≤ 1` with `exp x - 1 < 1`,
  past the range `x ≤ 2/5` of `SwapDefectChain.B_rat_ub`.
* `chain_2d`, `chain_3d`, `chain_4d`: with caps of `B_sharp` at the points of the chain at a
  bar `a`, the envelopes and the maps at `lam * a` are at most `lam` times their caps at `a`.
* `F_2d_sharp_lt_self`, `F_3d_sharp_lt_self`, `F_4d_sharp_lt_self`: `F A < A` for
  `0 < A ≤ 391/2000` in two dimensions, `0 < A ≤ 54/1000` in three, `0 < A ≤ 144/10000` in
  four.
* `fixed_point_floor_2d`, `fixed_point_floor_3d`, `fixed_point_floor_4d`: THE FLOOR. A number
  `A ≥ 0` with `A ≤ F A` is zero or above `0.1955`, `0.054`, `0.0144`.
* `F_4d_sharp_le_cap`: the cap of the map at the floor, `F_4d_sharp A ≤ (143683/144000) A`;
  `q0_4d_le_of_le_floor`: below the floor the envelope of four dimensions is at most `2/5`.
* `scale_invariant_reading_floor_4d`: for a symmetric box function with non-negative defects
  that obey `B_sharp`, if the defect of the half cube does not fall from one scale to the next,
  it is zero or above `144/10000`.

THE PROOF. Lemma M says that `B_sharp x / x ^ 2` does not fall on `(0, log 2)`, so
`B_sharp (lam * x) ≤ lam ^ 2 * B_sharp x ≤ lam * B_sharp x`. Each line of the chain of
Theorem E♯ is `2 * (a quantity) + B_sharp (an envelope)`, so if the quantities at the bar are
capped by rationals, the quantities at `lam * a` are capped by `lam` times them. The caps come
from `SwapDefectChain.B_rat_ub`, and in two dimensions at the envelope `0.41474` from
`B_sharp_le_wide`; all are checked by `norm_num`. The last cap is below the bar.

THE NUMBERS. The fixed points of the three maps read `0.19581`, `0.05433`, `0.014428` in a
floating computation (`hand_20261210b/places_1223/floor.cjs`, not a statement of this module);
the floors of the module are `0.1955`, `0.054`, `0.0144`, with the last caps `0.19527`,
`0.053588`, `0.0143683`.

THE FIELD IT WORKS TOWARDS. The cold schedule of the swap defect (`theorem_E_sharp_4d`): a
defect at or below the floor falls at every doubling, and a reading of a scale-invariant theory
(a fixed point of the doubling of all the sides) cannot lie in the open interval between zero
and the floor.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.FixedPointOfTheSharpDoublingMapIsZeroOrAboveAFloorInTwoThreeAndFourDimensions

open SwapDefectSpine (B_sharp B_sharp_nonneg B_sharp_mono F_4d_sharp Box SymBox boxDefect bump
  box4 seven_step_4d_bound)
open SwapDefectChain (q2_2d F_2d_sharp q1_3d F_3d_sharp q0_4d B_rat_ub lemma_M_B_sharp
  B_sharp_le_B_rat_ub two_fifths_lt_log_two F_4d_sharp_eq_step)

/-! ## The doubling map under a scaling of its argument -/

theorem B_sharp_zero : B_sharp 0 = 0 := by
  unfold SwapDefectSpine.B_sharp SwapDefectSpine.psi
  simp

/-- `B♯(lam x) ≤ lam² B♯(x)` for `0 ≤ lam ≤ 1` and `0 ≤ x < log 2`. -/
theorem B_sharp_scale {lam x : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hx0 : 0 ≤ x)
    (hx : x < Real.log 2) : B_sharp (lam * x) ≤ lam ^ 2 * B_sharp x := by
  rcases eq_or_lt_of_le hl0 with h | hlpos
  · rw [← h, zero_mul, B_sharp_zero]
    norm_num
  rcases eq_or_lt_of_le hx0 with h | hxpos
  · rw [← h, mul_zero, B_sharp_zero, mul_zero]
  have hlx : 0 < lam * x := mul_pos hlpos hxpos
  have hle : lam * x ≤ x := mul_le_of_le_one_left hx0 hl1
  have hM := lemma_M_B_sharp hlx hle hx
  rw [div_le_div_iff₀ (pow_pos hlx 2) (pow_pos hxpos 2)] at hM
  have e : B_sharp x * (lam * x) ^ 2 = lam ^ 2 * B_sharp x * x ^ 2 := by ring
  have h3 : B_sharp (lam * x) * x ^ 2 ≤ lam ^ 2 * B_sharp x * x ^ 2 := by linarith
  exact le_of_mul_le_mul_right h3 (pow_pos hxpos 2)

/-- One line of the chain: a cap `b` of `B♯` at `Q < log 2` gives the cap `lam * b` at every
`q ≤ lam * Q`. -/
theorem B_sharp_le_scale {lam q Q b : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hq0 : 0 ≤ q)
    (hq : q ≤ lam * Q) (hQ0 : 0 ≤ Q) (hQ : Q < Real.log 2) (hb : B_sharp Q ≤ b) :
    B_sharp q ≤ lam * b := by
  have hlQ : lam * Q ≤ Q := mul_le_of_le_one_left hQ0 hl1
  have h1 : B_sharp q ≤ B_sharp (lam * Q) := B_sharp_mono hq0 hq (le_trans hlQ hQ.le)
  have h2 : B_sharp (lam * Q) ≤ lam ^ 2 * B_sharp Q := B_sharp_scale hl0 hl1 hQ0 hQ
  have h5 : lam ^ 2 ≤ lam := by nlinarith
  have h6 : lam ^ 2 * B_sharp Q ≤ lam * B_sharp Q :=
    mul_le_mul_of_nonneg_right h5 (B_sharp_nonneg Q)
  have h7 : lam * B_sharp Q ≤ lam * b := mul_le_mul_of_nonneg_left hb hl0
  linarith

/-- A point of `(0, a]` is `lam * a` with `0 ≤ lam ≤ 1`. -/
theorem exists_scale {a A : ℝ} (ha : 0 < a) (hA0 : 0 ≤ A) (hA : A ≤ a) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ A = lam * a :=
  ⟨A / a, div_nonneg hA0 ha.le, (div_le_one ha).mpr hA, (div_mul_cancel₀ A ha.ne').symm⟩

/-! ## Rational caps of the doubling map -/

/-- The cap of the library, for `Q ≤ 2/5`. -/
theorem cap_of_rat {Q b : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 / 5) (hb : B_rat_ub Q ≤ b) :
    B_sharp Q ≤ b :=
  le_trans (B_sharp_le_B_rat_ub hQ0 hQ) hb

theorem lt_log_two_of_le {Q : ℝ} (hQ : Q ≤ 2 / 5) : Q < Real.log 2 :=
  lt_of_le_of_lt hQ two_fifths_lt_log_two

theorem exp_sub_one_le_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 := by
  have hx_abs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hb := Real.exp_bound hx_abs (n := 4) (by decide)
  have habs := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg hx0] at habs
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) +
      x ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  linarith

theorem two_log_one_add_le_pade {z : ℝ} (hz : 0 ≤ z) :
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

/-- **A cap past the range of `B_rat_ub`.** With `y` above the quartic of `exp x - 1` and `r`
below `√(1 - y²)`, the doubling map at `x` is at most the Padé value at `(y / (1 + r))²`. -/
theorem B_sharp_le_wide {x y r b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : x + x ^ 2 / 2 + x ^ 3 / 6 + (5 / 96) * x ^ 4 ≤ y) (hy1 : y ≤ 1) (hr0 : 0 ≤ r)
    (hr : r ^ 2 ≤ 1 - y ^ 2)
    (hb : (y / (1 + r)) ^ 2 * (2 + (y / (1 + r)) ^ 2) / (1 + (y / (1 + r)) ^ 2) ≤ b) :
    B_sharp x ≤ b := by
  have heta0 : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx0]
  have heta : Real.exp x - 1 ≤ y := le_trans (exp_sub_one_le_quartic hx0 hx1) hy
  have hy0 : 0 ≤ y := le_trans heta0 heta
  have hpsi1 : SwapDefectSpine.psi (Real.exp x - 1) ≤ SwapDefectSpine.psi y :=
    SwapDefectSpine.psi_mono heta0 heta hy1
  have hsqrt : r ≤ Real.sqrt (1 - y ^ 2) :=
    (Real.sqrt_sq hr0).symm.trans_le (Real.sqrt_le_sqrt hr)
  have hpsi2 : SwapDefectSpine.psi y ≤ y / (1 + r) := by
    unfold SwapDefectSpine.psi
    exact div_le_div_of_nonneg_left hy0 (by linarith) (by linarith)
  have hp0 : 0 ≤ SwapDefectSpine.psi (Real.exp x - 1) := SwapDefectSpine.psi_nonneg heta0
  have hsq : (SwapDefectSpine.psi (Real.exp x - 1)) ^ 2 ≤ (y / (1 + r)) ^ 2 :=
    pow_le_pow_left₀ hp0 (le_trans hpsi1 hpsi2) 2
  have hlog : Real.log (1 + (SwapDefectSpine.psi (Real.exp x - 1)) ^ 2) ≤
      Real.log (1 + (y / (1 + r)) ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hpade := two_log_one_add_le_pade (z := (y / (1 + r)) ^ 2) (by positivity)
  unfold SwapDefectSpine.B_sharp
  linarith

/-! ## The chain of Theorem E♯ at `lam * a` against its caps at `a` -/

/-- Two dimensions. -/
theorem chain_2d {lam a b1 b2 : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ha : 0 ≤ a)
    (halog : a < Real.log 2) (hb1 : B_sharp a ≤ b1) (hQ2 : 2 * a + b1 < Real.log 2)
    (hb2 : B_sharp (2 * a + b1) ≤ b2) :
    0 ≤ q2_2d (lam * a) ∧ q2_2d (lam * a) ≤ lam * (2 * a + b1) ∧
      0 ≤ F_2d_sharp (lam * a) ∧ F_2d_sharp (lam * a) ≤ lam * (2 * b1 + b2) := by
  have hb1_0 : 0 ≤ b1 := le_trans (B_sharp_nonneg a) hb1
  have hla : 0 ≤ lam * a := mul_nonneg hl0 ha
  have hu : B_sharp (lam * a) ≤ lam * b1 := B_sharp_le_scale hl0 hl1 hla le_rfl ha halog hb1
  have hu0 := B_sharp_nonneg (lam * a)
  have hq0 : 0 ≤ q2_2d (lam * a) := by
    unfold SwapDefectChain.q2_2d
    linarith
  have hq : q2_2d (lam * a) ≤ lam * (2 * a + b1) := by
    unfold SwapDefectChain.q2_2d
    linarith
  have hQ2_0 : 0 ≤ 2 * a + b1 := by linarith
  have hv : B_sharp (q2_2d (lam * a)) ≤ lam * b2 :=
    B_sharp_le_scale hl0 hl1 hq0 hq hQ2_0 hQ2 hb2
  have hv0 := B_sharp_nonneg (q2_2d (lam * a))
  refine ⟨hq0, hq, ?_, ?_⟩
  · unfold SwapDefectChain.F_2d_sharp
    linarith
  · unfold SwapDefectChain.F_2d_sharp
    linarith

/-- Three dimensions. -/
theorem chain_3d {lam a b1 b2 b3 : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ha : 0 ≤ a)
    (halog : a < Real.log 2) (hb1 : B_sharp a ≤ b1) (hQ2 : 2 * a + b1 < Real.log 2)
    (hb2 : B_sharp (2 * a + b1) ≤ b2)
    (hQ1 : 2 * (2 * a + b1) + (2 * b1 + b2) < Real.log 2)
    (hb3 : B_sharp (2 * (2 * a + b1) + (2 * b1 + b2)) ≤ b3) :
    0 ≤ q1_3d (lam * a) ∧ q1_3d (lam * a) ≤ lam * (2 * (2 * a + b1) + (2 * b1 + b2)) ∧
      0 ≤ F_3d_sharp (lam * a) ∧ F_3d_sharp (lam * a) ≤ lam * (2 * (2 * b1 + b2) + b3) := by
  obtain ⟨hq2_0, hq2, hc1_0, hc1⟩ := chain_2d hl0 hl1 ha halog hb1 hQ2 hb2
  have hb1_0 : 0 ≤ b1 := le_trans (B_sharp_nonneg a) hb1
  have hb2_0 : 0 ≤ b2 := le_trans (B_sharp_nonneg _) hb2
  have hq0 : 0 ≤ q1_3d (lam * a) := by
    unfold SwapDefectChain.q1_3d
    linarith
  have hq : q1_3d (lam * a) ≤ lam * (2 * (2 * a + b1) + (2 * b1 + b2)) := by
    unfold SwapDefectChain.q1_3d
    linarith
  have hQ1_0 : 0 ≤ 2 * (2 * a + b1) + (2 * b1 + b2) := by linarith
  have hw : B_sharp (q1_3d (lam * a)) ≤ lam * b3 :=
    B_sharp_le_scale hl0 hl1 hq0 hq hQ1_0 hQ1 hb3
  have hw0 := B_sharp_nonneg (q1_3d (lam * a))
  refine ⟨hq0, hq, ?_, ?_⟩
  · unfold SwapDefectChain.F_3d_sharp
    linarith
  · unfold SwapDefectChain.F_3d_sharp
    linarith

/-- Four dimensions. -/
theorem chain_4d {lam a b1 b2 b3 b4 : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ha : 0 ≤ a)
    (halog : a < Real.log 2) (hb1 : B_sharp a ≤ b1) (hQ2 : 2 * a + b1 < Real.log 2)
    (hb2 : B_sharp (2 * a + b1) ≤ b2)
    (hQ1 : 2 * (2 * a + b1) + (2 * b1 + b2) < Real.log 2)
    (hb3 : B_sharp (2 * (2 * a + b1) + (2 * b1 + b2)) ≤ b3)
    (hQ0 : 2 * (2 * (2 * a + b1) + (2 * b1 + b2)) + (2 * (2 * b1 + b2) + b3) < Real.log 2)
    (hb4 : B_sharp (2 * (2 * (2 * a + b1) + (2 * b1 + b2)) + (2 * (2 * b1 + b2) + b3)) ≤ b4) :
    q0_4d (lam * a) ≤
        lam * (2 * (2 * (2 * a + b1) + (2 * b1 + b2)) + (2 * (2 * b1 + b2) + b3)) ∧
      F_4d_sharp (lam * a) ≤ lam * (2 * (2 * (2 * b1 + b2) + b3) + b4) := by
  obtain ⟨hq1_0, hq1, hc2_0, hc2⟩ := chain_3d hl0 hl1 ha halog hb1 hQ2 hb2 hQ1 hb3
  have hb1_0 : 0 ≤ b1 := le_trans (B_sharp_nonneg a) hb1
  have hb2_0 : 0 ≤ b2 := le_trans (B_sharp_nonneg _) hb2
  have hb3_0 : 0 ≤ b3 := le_trans (B_sharp_nonneg _) hb3
  have hq0 : 0 ≤ q0_4d (lam * a) := by
    unfold SwapDefectChain.q0_4d
    linarith
  have hq : q0_4d (lam * a) ≤
      lam * (2 * (2 * (2 * a + b1) + (2 * b1 + b2)) + (2 * (2 * b1 + b2) + b3)) := by
    unfold SwapDefectChain.q0_4d
    linarith
  have hQ0_0 : 0 ≤ 2 * (2 * (2 * a + b1) + (2 * b1 + b2)) + (2 * (2 * b1 + b2) + b3) := by
    linarith
  have hx : B_sharp (q0_4d (lam * a)) ≤ lam * b4 :=
    B_sharp_le_scale hl0 hl1 hq0 hq hQ0_0 hQ0 hb4
  refine ⟨hq, ?_⟩
  rw [← F_4d_sharp_eq_step]
  linarith

/-! ## Below the floor the map is below the identity -/

/-- The chain of two dimensions at the floor `391/2000`, with its caps: the second cap is taken
at the envelope `0.41474`, past `2/5`. -/
theorem chain_2d_at_floor {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    F_2d_sharp (lam * (391 / 2000)) ≤ lam * (19527 / 100000) := by
  have hb1 : B_sharp (391 / 2000) ≤ 2374 / 100000 :=
    cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub])
  have hQ2 : (2 * (391 / 2000) + 2374 / 100000 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hb2 : B_sharp (2 * (391 / 2000) + 2374 / 100000) ≤ 14779 / 100000 :=
    B_sharp_le_wide (y := 51418 / 100000) (r := 8576 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := chain_2d (a := 391 / 2000) hl0 hl1 (by norm_num)
    (lt_log_two_of_le (by norm_num)) hb1 hQ2 hb2
  linarith [h.2.2.2]

/-- **Two dimensions.** `F_2d_sharp A < A` for `0 < A ≤ 0.1955`. -/
theorem F_2d_sharp_lt_self {A : ℝ} (hA0 : 0 < A) (hA : A ≤ 391 / 2000) :
    F_2d_sharp A < A := by
  obtain ⟨lam, hl0, hl1, rfl⟩ := exists_scale (a := 391 / 2000) (by norm_num) hA0.le hA
  have hlpos : 0 < lam := by linarith
  linarith [chain_2d_at_floor hl0 hl1]

/-- The chain of three dimensions at the floor `54/1000`, with its caps. -/
theorem chain_3d_at_floor {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    F_3d_sharp (lam * (54 / 1000)) ≤ lam * (53588 / 1000000) := by
  have h := chain_3d (a := 54 / 1000) (b1 := 1542 / 1000000) (b2 := 6736 / 1000000)
    (b3 := 33948 / 1000000) hl0 hl1 (by norm_num) (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
    (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
    (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
  linarith [h.2.2.2]

/-- **Three dimensions.** `F_3d_sharp A < A` for `0 < A ≤ 0.054`. -/
theorem F_3d_sharp_lt_self {A : ℝ} (hA0 : 0 < A) (hA : A ≤ 54 / 1000) : F_3d_sharp A < A := by
  obtain ⟨lam, hl0, hl1, rfl⟩ := exists_scale (a := 54 / 1000) (by norm_num) hA0.le hA
  have hlpos : 0 < lam := by linarith
  linarith [chain_3d_at_floor hl0 hl1]

/-- The chain of four dimensions at the floor `144/10000`, with its caps. -/
theorem chain_4d_at_floor {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    q0_4d (lam * (144 / 10000)) ≤ lam * (1199973 / 10000000) ∧
      F_4d_sharp (lam * (144 / 10000)) ≤ lam * (143683 / 10000000) := by
  have h := chain_4d (a := 144 / 10000) (b1 := 1052 / 10000000) (b2 := 4302 / 10000000)
    (b3 := 18141 / 10000000) (b4 := 81777 / 10000000) hl0 hl1 (by norm_num)
    (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
    (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
    (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
    (lt_log_two_of_le (by norm_num))
    (cap_of_rat (by norm_num) (by norm_num) (by norm_num [B_rat_ub]))
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- **Four dimensions.** `F_4d_sharp A < A` for `0 < A ≤ 0.0144`. -/
theorem F_4d_sharp_lt_self {A : ℝ} (hA0 : 0 < A) (hA : A ≤ 144 / 10000) :
    F_4d_sharp A < A := by
  obtain ⟨lam, hl0, hl1, rfl⟩ := exists_scale (a := 144 / 10000) (by norm_num) hA0.le hA
  have hlpos : 0 < lam := by linarith
  linarith [(chain_4d_at_floor hl0 hl1).2]

/-- The cap of the map of four dimensions at the floor: `F_4d_sharp A ≤ (143683/144000) A`. -/
theorem F_4d_sharp_le_cap {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 144 / 10000) :
    F_4d_sharp A ≤ 143683 / 144000 * A := by
  obtain ⟨lam, hl0, hl1, rfl⟩ := exists_scale (a := 144 / 10000) (by norm_num) hA0 hA
  linarith [(chain_4d_at_floor hl0 hl1).2]

/-- Below the floor of four dimensions the envelope is at most `2/5`, hence below `log 2`. -/
theorem q0_4d_le_of_le_floor {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 144 / 10000) :
    q0_4d A ≤ 2 / 5 := by
  obtain ⟨lam, hl0, hl1, rfl⟩ := exists_scale (a := 144 / 10000) (by norm_num) hA0 hA
  linarith [(chain_4d_at_floor hl0 hl1).1]

/-! ## The floor -/

/-- **The floor in two dimensions.** -/
theorem fixed_point_floor_2d {A : ℝ} (hA0 : 0 ≤ A) (hfix : A ≤ F_2d_sharp A) :
    A = 0 ∨ 391 / 2000 < A := by
  rcases eq_or_lt_of_le hA0 with h | h
  · exact Or.inl h.symm
  · exact Or.inr (lt_of_not_ge fun hle => absurd (F_2d_sharp_lt_self h hle) (not_lt.mpr hfix))

/-- **The floor in three dimensions.** -/
theorem fixed_point_floor_3d {A : ℝ} (hA0 : 0 ≤ A) (hfix : A ≤ F_3d_sharp A) :
    A = 0 ∨ 54 / 1000 < A := by
  rcases eq_or_lt_of_le hA0 with h | h
  · exact Or.inl h.symm
  · exact Or.inr (lt_of_not_ge fun hle => absurd (F_3d_sharp_lt_self h hle) (not_lt.mpr hfix))

/-- **The floor in four dimensions.** -/
theorem fixed_point_floor_4d {A : ℝ} (hA0 : 0 ≤ A) (hfix : A ≤ F_4d_sharp A) :
    A = 0 ∨ 144 / 10000 < A := by
  rcases eq_or_lt_of_le hA0 with h | h
  · exact Or.inl h.symm
  · exact Or.inr (lt_of_not_ge fun hle => absurd (F_4d_sharp_lt_self h hle) (not_lt.mpr hfix))

/-- **A reading that does not fall is zero or above the floor.** For a symmetric box function
with non-negative defects that obey `B♯`, if the defect of the half cube of the scale `k + 1`
is at least the defect of the half cube of the scale `k`, the latter is zero or above
`144/10000`. -/
theorem scale_invariant_reading_floor_4d (g : Box 4 → ℝ) (hsym : SymBox g) (k : ℕ)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hfix : boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k) ≤
      boxDefect g 3 (box4 (k + 2) (k + 2) (k + 2) (k + 1))) :
    boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k) = 0 ∨
      144 / 10000 < boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k) := by
  by_cases hle : boxDefect g 3 (box4 (k + 1) (k + 1) (k + 1) k) ≤ 144 / 10000
  · exact fixed_point_floor_4d (hpos 3 _) (le_trans hfix (seven_step_4d_bound g hsym k hpos hdoub
      (le_trans (q0_4d_le_of_le_floor (hpos 3 _) hle) two_fifths_lt_log_two.le)))
  · exact Or.inr (not_le.mp hle)

end Aperanton.FixedPointOfTheSharpDoublingMapIsZeroOrAboveAFloorInTwoThreeAndFourDimensions
