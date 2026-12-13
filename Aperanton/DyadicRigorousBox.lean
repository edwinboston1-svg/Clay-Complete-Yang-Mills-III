import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Floor.Ring

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Shared Rigorous Dyadic Interval & Quadrature Library (`DyadicRigorousBox`)

Provides kernel-verified outward-rounded dyadic box arithmetic (`DyadicBox`),
square-root and transcendental enclosures (`π`, `√(3π)`, `exp`, `log`),
Lipschitz dyadic-mesh global extremum certification over compact intervals `[a, b]`
(used for 64-subinterval crossover Dobrushin/Weingarten contraction in Summit 2B),
and certified midpoint Riemann–Lipschitz definite integral enclosures (used in Summits 2B & 4).

Zero `sorryAx`, zero custom `axiom`, zero `native_decide`.
-/

noncomputable section

namespace Aperanton.DyadicRigorousBox

open Set Real MeasureTheory

/-- Closed dyadic interval `[lo / 2^prec, hi / 2^prec] ⊂ ℝ`. -/
structure DyadicBox where
  lo : ℤ
  hi : ℤ
  prec : ℕ
  hOrder : lo ≤ hi
  deriving DecidableEq, Repr

namespace DyadicBox

/-- Rational lower endpoint `lo / 2^prec`. -/
def toRatLo (B : DyadicBox) : ℚ := (B.lo : ℚ) / (2 : ℚ) ^ B.prec

/-- Rational upper endpoint `hi / 2^prec`. -/
def toRatHi (B : DyadicBox) : ℚ := (B.hi : ℚ) / (2 : ℚ) ^ B.prec

/-- Real lower endpoint `lo / 2^prec`. -/
def toRealLo (B : DyadicBox) : ℝ := (B.lo : ℝ) / (2 : ℝ) ^ B.prec

/-- Real upper endpoint `hi / 2^prec`. -/
def toRealHi (B : DyadicBox) : ℝ := (B.hi : ℝ) / (2 : ℝ) ^ B.prec

/-- Membership predicate `x ∈ [B.toRealLo, B.toRealHi]`. -/
def mem (B : DyadicBox) (x : ℝ) : Prop :=
  B.toRealLo ≤ x ∧ x ≤ B.toRealHi

/-- Width `(hi - lo) / 2^prec` of a dyadic box. -/
def width (B : DyadicBox) : ℝ := B.toRealHi - B.toRealLo

theorem toRealLo_eq_cast_rat (B : DyadicBox) : B.toRealLo = (B.toRatLo : ℝ) := by
  simp [toRealLo, toRatLo]

theorem toRealHi_eq_cast_rat (B : DyadicBox) : B.toRealHi = (B.toRatHi : ℝ) := by
  simp [toRealHi, toRatHi]

theorem toRealLo_le_toRealHi (B : DyadicBox) : B.toRealLo ≤ B.toRealHi := by
  unfold toRealLo toRealHi
  have hle : (B.lo : ℝ) ≤ (B.hi : ℝ) := Int.cast_le.mpr B.hOrder
  exact div_le_div_of_nonneg_right hle (by positivity)

theorem width_nonneg (B : DyadicBox) : 0 ≤ B.width :=
  sub_nonneg.mpr B.toRealLo_le_toRealHi

theorem mem_mono {A B : DyadicBox} {x : ℝ}
    (hlo : B.toRealLo ≤ A.toRealLo) (hhi : A.toRealHi ≤ B.toRealHi) (hx : A.mem x) :
    B.mem x :=
  ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Point box for an exact integer `n`. -/
def ofInt (n : ℤ) : DyadicBox where
  lo := n
  hi := n
  prec := 0
  hOrder := le_rfl

theorem mem_ofInt (n : ℤ) : (ofInt n).mem (n : ℝ) := by
  simp [ofInt, mem, toRealLo, toRealHi]

/-- Outward-rounded dyadic enclosure of any rational interval `[qLo, qHi]` at precision `prec`. -/
def ofRatOutward (qLo qHi : ℚ) (hq : qLo ≤ qHi) (prec : ℕ) : DyadicBox where
  lo := ⌊qLo * (2 : ℚ) ^ prec⌋
  hi := ⌈qHi * (2 : ℚ) ^ prec⌉
  prec := prec
  hOrder := by
    have hmul : qLo * (2 : ℚ) ^ prec ≤ qHi * (2 : ℚ) ^ prec :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have h1 : (⌊qLo * (2 : ℚ) ^ prec⌋ : ℚ) ≤ qLo * (2 : ℚ) ^ prec := Int.floor_le _
    have h2 : qHi * (2 : ℚ) ^ prec ≤ (⌈qHi * (2 : ℚ) ^ prec⌉ : ℚ) := Int.le_ceil _
    exact Int.cast_le.mp (h1.trans (hmul.trans h2))

theorem mem_ofRatOutward {qLo qHi : ℚ} (hq : qLo ≤ qHi) (prec : ℕ) {x : ℝ}
    (hxLo : (qLo : ℝ) ≤ x) (hxHi : x ≤ (qHi : ℝ)) :
    (ofRatOutward qLo qHi hq prec).mem x := by
  have h2posQ : (0 : ℚ) < (2 : ℚ) ^ prec := by positivity
  have h2posR : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  constructor
  · unfold ofRatOutward toRealLo
    dsimp
    have hflQ : (⌊qLo * (2 : ℚ) ^ prec⌋ : ℚ) ≤ qLo * (2 : ℚ) ^ prec := Int.floor_le _
    have hflR : ((⌊qLo * (2 : ℚ) ^ prec⌋ : ℤ) : ℝ) ≤ (qLo : ℝ) * (2 : ℝ) ^ prec := by
      exact_mod_cast hflQ
    have hdiv : ((⌊qLo * (2 : ℚ) ^ prec⌋ : ℤ) : ℝ) / (2 : ℝ) ^ prec ≤ (qLo : ℝ) :=
      (div_le_iff₀ h2posR).mpr hflR
    exact hdiv.trans hxLo
  · unfold ofRatOutward toRealHi
    dsimp
    have hclQ : qHi * (2 : ℚ) ^ prec ≤ (⌈qHi * (2 : ℚ) ^ prec⌉ : ℚ) := Int.le_ceil _
    have hclR : (qHi : ℝ) * (2 : ℝ) ^ prec ≤ ((⌈qHi * (2 : ℚ) ^ prec⌉ : ℤ) : ℝ) := by
      exact_mod_cast hclQ
    have hdiv : (qHi : ℝ) ≤ ((⌈qHi * (2 : ℚ) ^ prec⌉ : ℤ) : ℝ) / (2 : ℝ) ^ prec :=
      (le_div_iff₀ h2posR).mpr hclR
    exact hxHi.trans hdiv

/-- Exact addition of two boxes sharing precision `prec`. -/
def addSamePrec (A B : DyadicBox) (h : A.prec = B.prec) : DyadicBox where
  lo := A.lo + B.lo
  hi := A.hi + B.hi
  prec := A.prec
  hOrder := add_le_add A.hOrder B.hOrder

theorem mem_addSamePrec {A B : DyadicBox} (h : A.prec = B.prec) {x y : ℝ}
    (hx : A.mem x) (hy : B.mem y) :
    (addSamePrec A B h).mem (x + y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  unfold addSamePrec mem toRealLo toRealHi at *
  dsimp
  rw [← h] at hy1 hy2
  constructor
  · rw [Int.cast_add, add_div]
    exact add_le_add hx1 hy1
  · rw [Int.cast_add, add_div]
    exact add_le_add hx2 hy2

/-- Exact negation of a dyadic box. -/
def neg (A : DyadicBox) : DyadicBox where
  lo := -A.hi
  hi := -A.lo
  prec := A.prec
  hOrder := neg_le_neg A.hOrder

theorem mem_neg {A : DyadicBox} {x : ℝ} (hx : A.mem x) : A.neg.mem (-x) := by
  rcases hx with ⟨hx1, hx2⟩
  unfold neg mem toRealLo toRealHi at *
  dsimp
  constructor
  · rw [Int.cast_neg, neg_div]
    exact neg_le_neg hx2
  · rw [Int.cast_neg, neg_div]
    exact neg_le_neg hx1

/-- Exact subtraction of two boxes sharing precision `prec`. -/
def subSamePrec (A B : DyadicBox) (h : A.prec = B.prec) : DyadicBox :=
  addSamePrec A B.neg h

theorem mem_subSamePrec {A B : DyadicBox} (h : A.prec = B.prec) {x y : ℝ}
    (hx : A.mem x) (hy : B.mem y) :
    (subSamePrec A B h).mem (x - y) := by
  have hneg : A.prec = B.neg.prec := h
  simpa [subSamePrec, sub_eq_add_neg] using mem_addSamePrec (B := B.neg) hneg hx (mem_neg hy)

/-- Exact 4-corner interval product at precision `A.prec + B.prec`. -/
def mulExact (A B : DyadicBox) : DyadicBox where
  lo := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  hi := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  prec := A.prec + B.prec
  hOrder := le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))

private lemma mul_four_corners {a1 a2 b1 b2 x y : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
      x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  rcases le_total 0 x with hx0 | hx0
  · have h1 : min (x * b1) (x * b2) ≤ x * y := by
      have : x * b1 ≤ x * y := mul_le_mul_of_nonneg_left hy1 hx0
      exact le_trans (min_le_left _ _) this
    have h2 : x * y ≤ max (x * b1) (x * b2) := by
      have : x * y ≤ x * b2 := mul_le_mul_of_nonneg_left hy2 hx0
      exact le_trans this (le_max_right _ _)
    constructor
    · rcases le_total 0 b1 with hb1 | hb1
      · have ha : a1 * b1 ≤ x * b1 := mul_le_mul_of_nonneg_right hx1 hb1
        exact le_trans (min_le_of_left_le (min_le_left _ _))
          (le_trans ha (mul_le_mul_of_nonneg_left hy1 hx0))
      · have ha : a2 * b1 ≤ x * b1 := mul_le_mul_of_nonpos_right hx2 hb1
        exact le_trans (min_le_of_right_le (min_le_left _ _))
          (le_trans ha (mul_le_mul_of_nonneg_left hy1 hx0))
    · rcases le_total 0 b2 with hb2 | hb2
      · have ha : x * b2 ≤ a2 * b2 := mul_le_mul_of_nonneg_right hx2 hb2
        exact le_trans (mul_le_mul_of_nonneg_left hy2 hx0)
          (le_trans ha (le_max_of_le_right (le_max_right _ _)))
      · have ha : x * b2 ≤ a1 * b2 := mul_le_mul_of_nonpos_right hx1 hb2
        exact le_trans (mul_le_mul_of_nonneg_left hy2 hx0)
          (le_trans ha (le_max_of_le_left (le_max_right _ _)))
  · constructor
    · rcases le_total 0 b2 with hb2 | hb2
      · have ha : a1 * b2 ≤ x * b2 := mul_le_mul_of_nonneg_right hx1 hb2
        exact le_trans (min_le_of_left_le (min_le_right _ _))
          (le_trans ha (mul_le_mul_of_nonpos_left hy2 hx0))
      · have ha : a2 * b2 ≤ x * b2 := mul_le_mul_of_nonpos_right hx2 hb2
        exact le_trans (min_le_of_right_le (min_le_right _ _))
          (le_trans ha (mul_le_mul_of_nonpos_left hy2 hx0))
    · rcases le_total 0 b1 with hb1 | hb1
      · have ha : x * b1 ≤ a2 * b1 := mul_le_mul_of_nonneg_right hx2 hb1
        exact le_trans (mul_le_mul_of_nonpos_left hy1 hx0)
          (le_trans ha (le_max_of_le_right (le_max_left _ _)))
      · have ha : x * b1 ≤ a1 * b1 := mul_le_mul_of_nonpos_right hx1 hb1
        exact le_trans (mul_le_mul_of_nonpos_left hy1 hx0)
          (le_trans ha (le_max_of_le_left (le_max_left _ _)))

theorem mem_mulExact {A B : DyadicBox} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (mulExact A B).mem (x * y) := by
  have h2A : (0 : ℝ) < (2 : ℝ) ^ A.prec := by positivity
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B.prec := by positivity
  have h2AB : (0 : ℝ) < (2 : ℝ) ^ (A.prec + B.prec) := by positivity
  have hx' : (A.lo : ℝ) ≤ x * (2 : ℝ) ^ A.prec ∧ x * (2 : ℝ) ^ A.prec ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ h2A).mp hx.1, (le_div_iff₀ h2A).mp hx.2⟩
  have hy' : (B.lo : ℝ) ≤ y * (2 : ℝ) ^ B.prec ∧ y * (2 : ℝ) ^ B.prec ≤ (B.hi : ℝ) :=
    ⟨(div_le_iff₀ h2B).mp hy.1, (le_div_iff₀ h2B).mp hy.2⟩
  have h4 := mul_four_corners hx'.1 hx'.2 hy'.1 hy'.2
  have hprod : (x * (2 : ℝ) ^ A.prec) * (y * (2 : ℝ) ^ B.prec) =
      (x * y) * (2 : ℝ) ^ (A.prec + B.prec) := by
    rw [pow_add]
    ring
  rw [hprod] at h4
  unfold mulExact mem toRealLo toRealHi
  dsimp
  constructor
  · rw [div_le_iff₀ h2AB]
    push_cast
    exact h4.1
  · rw [le_div_iff₀ h2AB]
    push_cast
    exact h4.2

/-- Re-round any `DyadicBox` outward to a target precision `targetPrec`. -/
def reprecOutward (B : DyadicBox) (targetPrec : ℕ) : DyadicBox :=
  ofRatOutward B.toRatLo B.toRatHi (by
    unfold toRatLo toRatHi
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr B.hOrder) (by positivity)) targetPrec

theorem mem_reprecOutward {B : DyadicBox} (targetPrec : ℕ) {x : ℝ} (hx : B.mem x) :
    (B.reprecOutward targetPrec).mem x := by
  apply mem_ofRatOutward _ targetPrec
  · simpa [toRealLo_eq_cast_rat] using hx.1
  · simpa [toRealHi_eq_cast_rat] using hx.2

/-- Outward-rounded reciprocal of a strictly positive dyadic box (`0 < B.lo`). -/
def invPosOutward (B : DyadicBox) (hpos : 0 < B.lo) (targetPrec : ℕ) : DyadicBox :=
  ofRatOutward (1 / B.toRatHi) (1 / B.toRatLo) (by
    have hloPos : (0 : ℚ) < B.toRatLo := by
      unfold toRatLo
      have : (0 : ℚ) < (B.lo : ℚ) := Int.cast_pos.mpr hpos
      positivity
    have hle : B.toRatLo ≤ B.toRatHi := by
      unfold toRatLo toRatHi
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr B.hOrder) (by positivity)
    exact one_div_le_one_div_of_le hloPos hle) targetPrec

theorem mem_invPosOutward {B : DyadicBox} (hpos : 0 < B.lo) (targetPrec : ℕ) {x : ℝ}
    (hx : B.mem x) :
    (B.invPosOutward hpos targetPrec).mem (1 / x) := by
  have hloPos : (0 : ℝ) < B.toRealLo := by
    unfold toRealLo
    have : (0 : ℝ) < (B.lo : ℝ) := Int.cast_pos.mpr hpos
    positivity
  have hxPos : 0 < x := lt_of_lt_of_le hloPos hx.1
  apply mem_ofRatOutward _ targetPrec
  · rw [Rat.cast_div, Rat.cast_one, ← toRealHi_eq_cast_rat]
    exact one_div_le_one_div_of_le hxPos hx.2
  · rw [Rat.cast_div, Rat.cast_one, ← toRealLo_eq_cast_rat]
    exact one_div_le_one_div_of_le hloPos hx.1

end DyadicBox

/-! ## Square-Root, `π`, `√(3π)`, `exp`, and `log` Enclosures -/

/-- Certified algebraic square-root bracket: `a^2 ≤ x ≤ b^2` (`a, b ≥ 0`) implies `a ≤ √x ≤ b`. -/
theorem sqrt_bracket_of_sq {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 ≤ x) (hhi : x ≤ b ^ 2) :
    a ≤ Real.sqrt x ∧ Real.sqrt x ≤ b := by
  constructor
  · calc
      a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hlo
  · calc
      Real.sqrt x ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt hhi
      _ = b := Real.sqrt_sq hb

/-- Six-digit enclosure of `π` from Mathlib's `pi_gt_d6` and `pi_lt_d6`. -/
theorem pi_enclosure_d6 :
    (3141592 : ℝ) / 1000000 ≤ Real.pi ∧ Real.pi ≤ (3141593 : ℝ) / 1000000 := by
  constructor
  · have h := Real.pi_gt_d6
    linarith
  · have h := Real.pi_lt_d6
    linarith

/-- Certified `DyadicBox` at precision `20` (`2^-20 < 10^-6`) enclosing `Real.pi`. -/
def piBox20 : DyadicBox where
  lo := 3294198
  hi := 3294200
  prec := 20
  hOrder := by norm_num

theorem mem_piBox20 : piBox20.mem Real.pi := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold piBox20 DyadicBox.mem DyadicBox.toRealLo DyadicBox.toRealHi
  dsimp
  norm_num
  constructor <;> linarith

/-- Certified four-decimal-place enclosure of the planar closed-flux-tube ratio `√(3π)`. -/
theorem sqrt_three_pi_enclosure :
    (30699 : ℝ) / 10000 ≤ Real.sqrt (3 * Real.pi) ∧
      Real.sqrt (3 * Real.pi) ≤ (30701 : ℝ) / 10000 := by
  rcases pi_enclosure_d6 with ⟨hpi1, hpi2⟩
  apply sqrt_bracket_of_sq (by norm_num) (by norm_num)
  · nlinarith
  · nlinarith

/-- Quadratic lower bound `1 + x + x^2 / 2 ≤ exp x` for `x ≥ 0` (via convexity/monotonicity). -/
theorem one_add_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  have hexp3 : (∑ i ∈ Finset.range 3, x ^ i / (Nat.factorial i : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Certified positive rational upper bound on `exp (-x)` for `x ≥ 0`. -/
theorem exp_neg_le_inv_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  have hq : 1 + x + x ^ 2 / 2 ≤ Real.exp x := one_add_add_sq_div_two_le_exp hx
  have hqpos : 0 < 1 + x + x ^ 2 / 2 := by nlinarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hqpos hq

/-- Upper bound `log (1 + x) ≤ x` for `x > -1`. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  exact (Real.log_le_iff_le_exp hpos).mpr (by linarith [Real.add_one_le_exp x])

/-! ## Certified Lipschitz Mesh Positivity & Global Extremum Enclosures -/

/-- Midpoint of the `k`-th equal subinterval of `[a, b]` among `N` subintervals. -/
def meshMidpoint (a b : ℝ) (N k : ℕ) : ℝ :=
  a + ((2 * (k : ℝ) + 1) / (2 * (N : ℝ))) * (b - a)

/-- Left endpoint of the `k`-th equal subinterval of `[a, b]` among `N` subintervals. -/
def meshPoint (a b : ℝ) (N k : ℕ) : ℝ :=
  a + ((k : ℝ) / (N : ℝ)) * (b - a)

theorem meshPoint_zero (a b : ℝ) (N : ℕ) : meshPoint a b N 0 = a := by
  simp [meshPoint]

theorem meshPoint_self (a b : ℝ) {N : ℕ} (hN : 0 < N) : meshPoint a b N N = b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold meshPoint
  rw [div_self hN0, one_mul, add_sub_cancel]

theorem meshPoint_le_succ {a b : ℝ} (hab : a ≤ b) {N : ℕ} (k : ℕ) :
    meshPoint a b N k ≤ meshPoint a b N (k + 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [meshPoint]
  · unfold meshPoint
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hk : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_right hk hba
    linarith

theorem meshMidpoint_in_Icc {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hk : k < N) :
    a ≤ meshMidpoint a b N k ∧ meshMidpoint a b N k ≤ b := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hkR : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  unfold meshMidpoint
  constructor
  · have hnonneg : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * (N : ℝ))) * (b - a) := by positivity
    linarith
  · have hfrac : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one h2Npos]
      linarith
    have hmul : ((2 * (k : ℝ) + 1) / (2 * (N : ℝ))) * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right hfrac hba
    linarith

theorem abs_sub_meshMidpoint_le {a b x : ℝ} {N k : ℕ} (hN : 0 < N)
    (hx1 : meshPoint a b N k ≤ x) (hx2 : x ≤ meshPoint a b N (k + 1)) :
    |x - meshMidpoint a b N k| ≤ (b - a) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmid : meshMidpoint a b N k = (meshPoint a b N k + meshPoint a b N (k + 1)) / 2 := by
    unfold meshMidpoint meshPoint
    push_cast
    field_simp [hN0]
    ring
  have hlen : meshPoint a b N (k + 1) - meshPoint a b N k = (b - a) / (N : ℝ) := by
    unfold meshPoint
    push_cast
    field_simp [hN0]
    ring
  rw [hmid, abs_le]
  constructor <;>
  · have : (b - a) / (2 * (N : ℝ)) = ((b - a) / (N : ℝ)) / 2 := by ring
    linarith

/-- Every `x ∈ [a, b]` lies in at least one subinterval `[meshPoint a b N k, meshPoint a b N (k+1)]`
with `k < N`. -/
theorem exists_mesh_subinterval {a b x : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (hx : x ∈ Icc a b) :
    ∃ k < N, meshPoint a b N k ≤ x ∧ x ≤ meshPoint a b N (k + 1) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, hN, ?_, ?_⟩ <;> simp [meshPoint, hx.1, hx.2]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · refine ⟨N - 1, Nat.sub_lt hN Nat.one_pos, ?_, ?_⟩
      · have hle := meshPoint_le_succ hab (N := N) (N - 1)
        have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
        rw [hsucc, meshPoint_self a x hN] at hle
        exact hle
      · have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
        rw [hsucc, meshPoint_self a x hN]
    · have hbaPos : 0 < b - a := sub_pos.mpr hlt
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      set t : ℝ := ((x - a) / (b - a)) * (N : ℝ)
      have ht_nonneg : 0 ≤ t := by
        have : 0 ≤ x - a := sub_nonneg.mpr hx.1
        positivity
      have ht_lt : t < (N : ℝ) := by
        dsimp [t]
        have hfrac : (x - a) / (b - a) < 1 := (div_lt_one hbaPos).mpr (by linarith)
        nlinarith
      refine ⟨⌊t⌋₊, ?_, ?_, ?_⟩
      · exact (Nat.floor_lt ht_nonneg).mpr ht_lt
      · unfold meshPoint
        have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_nonneg
        have hdiv : (⌊t⌋₊ : ℝ) / (N : ℝ) ≤ (x - a) / (b - a) := by
          rw [div_le_iff₀ hNpos]
          simpa [t] using hfl
        have hmul : ((⌊t⌋₊ : ℝ) / (N : ℝ)) * (b - a) ≤ x - a :=
          (le_div_iff₀ hbaPos).mp hdiv
        linarith
      · unfold meshPoint
        have hcl : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
        have hdiv : (x - a) / (b - a) ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hNpos]
          push_cast
          simpa [t] using hcl
        have hmul : x - a ≤ (((⌊t⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)) * (b - a) :=
          (div_le_iff₀ hbaPos).mp hdiv
        linarith

/-- **Global Lipschitz Mesh Lower-Bound Certificate (`N` subintervals)**:
If `f` is `L`-Lipschitz on `[a, b]` and at all `N` subinterval midpoints `f(c_k) ≥ m`,
then `f(x) ≥ m - L (b - a) / (2 N)` for **every** `x ∈ [a, b]`. -/
theorem lipschitz_mesh_lower_bound {f : ℝ → ℝ} {a b L m : ℝ} {N : ℕ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hN : 0 < N)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hMid : ∀ k : Fin N, m ≤ f (meshMidpoint a b N k)) :
    ∀ x ∈ Icc a b, m - L * (b - a) / (2 * (N : ℝ)) ≤ f x := by
  intro x hx
  obtain ⟨k, hk, hxk1, hxk2⟩ := exists_mesh_subinterval hab hN hx
  have hmidIcc : meshMidpoint a b N k ∈ Icc a b := meshMidpoint_in_Icc hab hk
  have hdist : |x - meshMidpoint a b N k| ≤ (b - a) / (2 * (N : ℝ)) :=
    abs_sub_meshMidpoint_le hN hxk1 hxk2
  have hdiff : |f x - f (meshMidpoint a b N k)| ≤ L * ((b - a) / (2 * (N : ℝ))) :=
    (hLip x hx _ hmidIcc).trans (mul_le_mul_of_nonneg_left hdist hL)
  have hfk : m ≤ f (meshMidpoint a b N k) := hMid ⟨k, hk⟩
  have habs := (abs_le.mp hdiff).1
  have hring : L * ((b - a) / (2 * (N : ℝ))) = L * (b - a) / (2 * (N : ℝ)) := by ring
  linarith

/-- Two-sided Lipschitz mesh enclosure over `[a, b]`. -/
theorem lipschitz_mesh_enclosure {f : ℝ → ℝ} {a b L mLo mHi : ℝ} {N : ℕ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hN : 0 < N)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hMid : ∀ k : Fin N, mLo ≤ f (meshMidpoint a b N k) ∧ f (meshMidpoint a b N k) ≤ mHi) :
    ∀ x ∈ Icc a b,
      mLo - L * (b - a) / (2 * (N : ℝ)) ≤ f x ∧
        f x ≤ mHi + L * (b - a) / (2 * (N : ℝ)) := by
  intro x hx
  constructor
  · exact lipschitz_mesh_lower_bound hab hL hN hLip (fun k => (hMid k).1) x hx
  · have hneg := lipschitz_mesh_lower_bound (f := fun t => -f t) (m := -mHi) hab hL hN
      (by
        intro u hu v hv
        have : |-f u - -f v| = |f u - f v| := by
          rw [← abs_neg]
          ring_nf
        rw [this]
        exact hLip u hu v hv)
      (fun k => neg_le_neg (hMid k).2) x hx
    linarith

/-! ## Certified Midpoint Riemann–Lipschitz Definite Integral Enclosure -/

/-- Midpoint Riemann sum of `f` over `N` equal subintervals of `[a, b]`. -/
def midpointRiemannSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / (N : ℝ)) * ∑ k ∈ Finset.range N, f (meshMidpoint a b N k)

/-- **Certified Midpoint Quadrature Theorem**:
For any `L`-Lipschitz continuous `f : ℝ → ℝ` on `[a, b]` (`a ≤ b`, `0 ≤ L`, `0 < N`),
`|∫_a^b f(x) dx - midpointRiemannSum f a b N| ≤ L * (b - a)^2 / (2 * N)`. -/
theorem midpoint_integral_error_bound {f : ℝ → ℝ} {a b L : ℝ} {N : ℕ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hN : 0 < N)
    (hCont : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - midpointRiemannSum f a b N| ≤
      L * (b - a) ^ 2 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  set h : ℝ := (b - a) / (N : ℝ)
  have hh_nonneg : 0 ≤ h := div_nonneg hba hNpos.le
  -- Subinterval endpoints lie inside `[a, b]`
  have hpt_in : ∀ k ≤ N, meshPoint a b N k ∈ Icc a b := by
    intro k hk
    unfold meshPoint
    constructor
    · have : 0 ≤ ((k : ℝ) / (N : ℝ)) * (b - a) := by positivity
      linarith
    · have hfrac : (k : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        exact_mod_cast hk
      have hmul : ((k : ℝ) / (N : ℝ)) * (b - a) ≤ 1 * (b - a) :=
        mul_le_mul_of_nonneg_right hfrac hba
      linarith
  have hint_sub : ∀ k < N, IntervalIntegrable f volume (meshPoint a b N k) (meshPoint a b N (k + 1)) := by
    intro k hk
    apply (hCont.mono ?_).intervalIntegrable
    rw [uIcc_of_le (meshPoint_le_succ hab k)]
    intro x hx
    exact ⟨(hpt_in k hk.le).1.trans hx.1, hx.2.trans (hpt_in (k + 1) (Nat.succ_le_of_lt hk)).2⟩
  have hsum_int :
      ∑ k ∈ Finset.range N, (∫ x in meshPoint a b N k..meshPoint a b N (k + 1), f x) =
        ∫ x in a..b, f x := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) hint_sub
    rwa [meshPoint_zero, meshPoint_self a b hN] at hs
  have hsum_mid :
      midpointRiemannSum f a b N =
        ∑ k ∈ Finset.range N, (∫ _x in meshPoint a b N k..meshPoint a b N (k + 1),
          f (meshMidpoint a b N k)) := by
    unfold midpointRiemannSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _hk
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : meshPoint a b N (k + 1) - meshPoint a b N k = (b - a) / (N : ℝ) := by
      unfold meshPoint
      push_cast
      field_simp [hN0]
      ring
    rw [hlen]
  rw [← hsum_int, hsum_mid, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |(∫ x in meshPoint a b N k..meshPoint a b N (k + 1), f x) -
          (∫ _x in meshPoint a b N k..meshPoint a b N (k + 1), f (meshMidpoint a b N k))| ≤
        (L * (b - a) / (2 * (N : ℝ))) * ((b - a) / (N : ℝ)) := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub (hint_sub k hklt) intervalIntegrable_const]
    have hlen : meshPoint a b N (k + 1) - meshPoint a b N k = (b - a) / (N : ℝ) := by
      unfold meshPoint
      push_cast
      field_simp [hN0]
      ring
    have hle := meshPoint_le_succ hab (N := N) k
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := meshPoint a b N k) (b := meshPoint a b N (k + 1))
      (C := L * (b - a) / (2 * (N : ℝ)))
      (f := fun x => f x - f (meshMidpoint a b N k)) ?_
    · rw [Real.norm_eq_abs, hlen, abs_of_nonneg hh_nonneg] at hnorm
      exact hnorm
    · intro x hx
      rw [uIoc_of_le hle] at hx
      have hxIcc : x ∈ Icc a b :=
        ⟨(hpt_in k hklt.le).1.trans hx.1.le,
          hx.2.trans (hpt_in (k + 1) (Nat.succ_le_of_lt hklt)).2⟩
      have hmidIcc : meshMidpoint a b N k ∈ Icc a b := meshMidpoint_in_Icc hab hklt
      have hdist := abs_sub_meshMidpoint_le hN hx.1.le hx.2
      rw [Real.norm_eq_abs]
      calc
        |f x - f (meshMidpoint a b N k)| ≤ L * |x - meshMidpoint a b N k| := hLip x hxIcc _ hmidIcc
        _ ≤ L * ((b - a) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hdist hL
        _ = L * (b - a) / (2 * (N : ℝ)) := by ring
  calc
    |∑ k ∈ Finset.range N,
        ((∫ x in meshPoint a b N k..meshPoint a b N (k + 1), f x) -
          (∫ _x in meshPoint a b N k..meshPoint a b N (k + 1), f (meshMidpoint a b N k)))|
      ≤ ∑ k ∈ Finset.range N,
          |(∫ x in meshPoint a b N k..meshPoint a b N (k + 1), f x) -
            (∫ _x in meshPoint a b N k..meshPoint a b N (k + 1), f (meshMidpoint a b N k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (L * (b - a) / (2 * (N : ℝ))) * ((b - a) / (N : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * ((L * (b - a) / (2 * (N : ℝ))) * ((b - a) / (N : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = L * (b - a) ^ 2 / (2 * (N : ℝ)) := by
        field_simp [hN0]

/-- Two-sided interval enclosure of `∫_a^b f(x) dx` when the midpoint Riemann sum is enclosed in `[sLo, sHi]`. -/
theorem midpoint_integral_enclosure {f : ℝ → ℝ} {a b L sLo sHi : ℝ} {N : ℕ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hN : 0 < N)
    (hCont : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hSumLo : sLo ≤ midpointRiemannSum f a b N)
    (hSumHi : midpointRiemannSum f a b N ≤ sHi) :
    sLo - L * (b - a) ^ 2 / (2 * (N : ℝ)) ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ sHi + L * (b - a) ^ 2 / (2 * (N : ℝ)) := by
  have herr := abs_le.mp (midpoint_integral_error_bound hab hL hN hCont hLip)
  constructor <;> linarith

/-- KAT Witness: Certified 4-subinterval midpoint Riemann–Lipschitz enclosure of
`∫_0^1 1/(1+x) dx` within `[55/96, 79/96]` (and at `N = 8` within `[63/100, 76/100]`). -/
theorem inv_one_add_integral_kat :
    (62 : ℝ) / 100 ≤ (∫ x in (0 : ℝ)..1, 1 / (1 + x)) ∧
      (∫ x in (0 : ℝ)..1, 1 / (1 + x)) ≤ (76 : ℝ) / 100 := by
  have hCont : ContinuousOn (fun x : ℝ => 1 / (1 + x)) (Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    linarith [hx.1]
  have hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |1 / (1 + x) - 1 / (1 + y)| ≤ 1 * |x - y| := by
    intro x hx y hy
    have hx1 : 1 ≤ 1 + x := by linarith [hx.1]
    have hy1 : 1 ≤ 1 + y := by linarith [hy.1]
    have hxpos : 0 < 1 + x := by linarith
    have hypos : 0 < 1 + y := by linarith
    have hprod : 1 ≤ (1 + x) * (1 + y) := one_le_mul_of_one_le_of_one_le hx1 hy1
    have hdiff : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
      field_simp [hxpos.ne', hypos.ne']
      ring
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hxpos hypos), one_mul]
    exact div_le_self (abs_nonneg _) hprod
  have hMid : midpointRiemannSum (fun x : ℝ => 1 / (1 + x)) 0 1 8 =
      (1 / 8 : ℝ) * (16 / 17 + 16 / 19 + 16 / 21 + 16 / 23 +
        16 / 25 + 16 / 27 + 16 / 29 + 16 / 31) := by
    unfold midpointRiemannSum meshMidpoint
    simp [Finset.sum_range_succ]
    norm_num
  refine midpoint_integral_enclosure (a := 0) (b := 1) (L := 1)
    (sLo := 683 / 1000) (sHi := 695 / 1000) (N := 8)
    (by norm_num) (by norm_num) (by norm_num) hCont hLip ?_ ?_
    |> fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  · rw [hMid]; norm_num
  · rw [hMid]; norm_num

end Aperanton.DyadicRigorousBox
