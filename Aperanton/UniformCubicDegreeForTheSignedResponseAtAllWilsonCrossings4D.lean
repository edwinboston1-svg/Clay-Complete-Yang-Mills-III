import Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
import Aperanton.TheFullPeriodicWilsonRatioWithAPolynomialChangeOfInteraction4D

/-!
# Uniform truncation of the signed response at every Wilson crossing

Control the unused rows in the positive expansion in powers of
the squared spread by a finite, exponentially weighted sum of tails.
The Riccati equation gives a differential inequality for this sum.

For q at least one and 36(q - 1)t² at most one, the sum through m of
q^i row(i,0,t) is at most 72t. In the convolution estimate, the negative
linear term in the coefficient identity cancels the square of the initial
value. The proof uses finite sums throughout.

At degree 288(k+1)³ this gives decay 2^(-8(k+1)) below coupling k+1.
Above that coupling the energy cost of a small radius and the exponential
moment of the local deficit control the same tail. The signed derivative
on the actual half and full boxes of side 2^(k+1) N thus differs from
the finite response by at most B N^4 (1/8)^k, simultaneously at every
nonnegative coupling. No condition about membership in a two-loop band
enters the proof.

On the first-crossing sequence this bounds the error in the entire sum
after replacing the sampled slope by the finite expansion. The remaining
upper bound on the signed polynomial contributions is stated explicitly
in the final theorem.
-/

noncomputable section

open Finset hiding box
open Set MeasureTheory
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (value value_cont half_side full_side half_even full_even J)
open Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D

namespace Aperanton.UniformCubicDegreeForTheSignedResponseAtAllWilsonCrossings4D

def series (q : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range (n + 1), q ^ i * row i 0 t

def rhs (q : ℝ) (n : ℕ) (t : ℝ) :=
  144 + value t 6 ^ 2 + ∑ i ∈ range (n + 1), q ^ (i + 1) * source i 0 t

private theorem rzero (t : ℝ) : row 0 0 t = value t 6 := by
  rw [row_zero,first_zero]

private theorem rn (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ row i 0 t :=
  row_nn _ ⟨le_rfl,by norm_num⟩ ht

private theorem cn (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ row i 6 t :=
  row_nn _ ⟨by norm_num,le_rfl⟩ ht

theorem series_nonneg {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ series q n t :=
  sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hq _) (rn i ht)

theorem series_first {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (n : ℕ) :
    value t 6 ≤ series q n t := by
  simpa only [series,pow_zero,one_mul,rzero,Nat.succ_eq_add_one] using
    (single_le_sum (f := fun i ↦ q ^ i * row i 0 t)
      (fun i _ ↦ mul_nonneg (pow_nonneg hq _) (rn i ht)) (mem_range.mpr (Nat.succ_pos n)))

theorem coefficient_identity (q : ℝ) (n : ℕ) (t : ℝ) :
    (∑ i ∈ range (n + 1), q ^ (i + 1) * row i 6 t) + q ^ (n + 1) * row (n + 1) 0 t =
      value t 6 + (q - 1) * series q n t := by
  have he (i : ℕ) : row i 6 t = row i 0 t - row (i + 1) 0 t := by
    have h := row_diff i (r := 0) ⟨le_rfl,by norm_num⟩ t
    rw [spread_zero,one_mul] at h
    linarith only [h]
  induction n with
  | zero => simp only [series,Nat.zero_add,sum_range_one,he,rzero]; ring
  | succ n ih =>
    rw [sum_range_succ,he (n+1)]
    have hs : series q (n+1) t = series q n t + q ^ (n+1) * row (n+1) 0 t :=
      sum_range_succ _ _
    rw [hs]
    linear_combination ih

private theorem triangle (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range i, a j * b (i - j - 1)) =
    ∑ j ∈ range (n + 1), a j * ∑ l ∈ range (n - j), b l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun j ↦ a j * ∑ l ∈ range (n + 1 - j), b l)]
    simp only [Nat.sub_self,range_zero,sum_empty,mul_zero,add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [show n + 1 - j = n - j + 1 by omega,Nat.add_sub_cancel,sum_range_succ,mul_add]

private theorem part (q : ℝ) (i : ℕ) (t : ℝ) :
    q ^ (i + 1) * source i 0 t =
      q * value t 6 * (q ^ i * row i 0 t) +
      ∑ j ∈ range i, (q ^ (j + 1) * row j 6 t) *
        (q ^ (i - j - 1 + 1) * row (i - j - 1 + 1) 0 t) := by
  rw [source,first_zero,mul_add,mul_sum,← Fin.sum_univ_eq_sum_range
    (fun j ↦ (q ^ (j + 1) * row j 6 t) *
      (q ^ (i - j - 1 + 1) * row (i - j - 1 + 1) 0 t))]
  congr 1
  · ring
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show i - j.val - 1 + 1 = i - j.val by omega,mul_mul_mul_comm (q ^ (j.val + 1)),
    ← pow_add,show j.val + 1 + (i - j.val) = i + 1 by omega]

theorem rhs_bound {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) (n : ℕ) :
    rhs q n t ≤ 144 + 2 * value t 6 * series q n t + (q - 1) * series q n t ^ 2 := by
  let a := fun j ↦ q ^ (j + 1) * row j 6 t
  let b := fun l ↦ q ^ (l + 1) * row (l + 1) 0 t
  have hp := zero_le_one.trans hq
  have hs : (∑ l ∈ range n, b l) = series q n t - value t 6 := by
    rw [series,sum_range_succ',pow_zero,one_mul,rzero,add_sub_cancel_right]
  have hc : ∑ j ∈ range (n + 1), a j ≤ value t 6 + (q - 1) * series q n t :=
    (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hp (n+1)) (rn (n+1) ht))).trans_eq
      (coefficient_identity q n t)
  have hx : (∑ j ∈ range (n + 1), a j * ∑ l ∈ range (n - j), b l) ≤
      (value t 6 + (q - 1) * series q n t) * (series q n t - value t 6) := by
    refine le_trans (b := (∑ j ∈ range (n + 1), a j) * (series q n t - value t 6))
      ?_ (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (series_first hp ht n)))
    rw [sum_mul,← hs]
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pow_nonneg hp _) (cn j ht))
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n j)) fun l _ _ ↦
      mul_nonneg (pow_nonneg hp _) (rn _ ht)
  rw [← triangle] at hx
  have he : rhs q n t = 144 + value t 6 ^ 2 + (q * value t 6 * series q n t +
      ∑ i ∈ range (n + 1), ∑ j ∈ range i, a j * b (i - j - 1)) := by
    unfold rhs series
    simp_rw [part,sum_add_distrib,← mul_sum]
    rfl
  rw [he]
  linarith only [hx]

private theorem solve_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    solve (fun x ↦ f x + g x) t = solve f t + solve g t := by
  simp only [solve,mul_add]
  rw [intervalIntegral.integral_add (f := fun u ↦ W u * f u) (g := fun u ↦ W u * g u)
    ((W_cont.mul hf).intervalIntegrable _ _)
    ((W_cont.mul hg).intervalIntegrable _ _),add_div]

private theorem solve_rows (q : ℝ) (n : ℕ) (t : ℝ) :
    solve (fun x ↦ ∑ i ∈ range n, q ^ (i + 1) * source i 0 x) t =
      ∑ i ∈ range n, q ^ (i + 1) * row (i + 1) 0 t := by
  induction n with
  | zero => simp [solve]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [solve_add (f := fun x ↦ ∑ i ∈ range n, q ^ (i+1) * source i 0 x)
      (g := fun x ↦ q ^ (n+1) * source n 0 x) (continuous_finsetSum _ (fun i _ ↦
      continuous_const.mul (source_cont i 0))) (continuous_const.mul (source_cont n 0)),
      ih,solve_const,row_succ n]

private theorem start_eq (t : ℝ) :
    value t 6 = solve (fun x ↦ 144 + value x 6 ^ 2) t := by
  simpa [dropAt,value,spread_zero] using solve_drop 0 t

theorem solve_rhs (q : ℝ) (n : ℕ) (t : ℝ) : series q (n + 1) t = solve (rhs q n) t := by
  rw [series,sum_range_succ',pow_zero,one_mul,rzero,add_comm]
  unfold rhs
  rw [solve_add (f := fun x ↦ 144 + value x 6 ^ 2)
      (g := fun x ↦ ∑ i ∈ range (n + 1), q ^ (i+1) * source i 0 x)
      (continuous_const.add ((v_cont 6).pow 2))
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (source_cont i 0)),
    solve_rows,← start_eq]

def capSource (t : ℝ) := 288 + 2 * value t 6 * (72 * t)

theorem cap_deriv (t : ℝ) :
    HasDerivAt (fun x ↦ W x * (72 * x)) (W t * capSource t) t := by
  have h := (((hasDerivAt_pow 3 t).mul ((j_deriv 6 t).pow 2)).mul
    ((hasDerivAt_id' t).const_mul 72))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply,Pi.pow_apply,W,capSource]
  push_cast
  ring

theorem cap_solve (t : ℝ) : solve capSource t = 72 * t := by
  have hc : Continuous capSource :=
    continuous_const.add ((continuous_const.mul (v_cont 6)).mul
      (continuous_const.mul continuous_id))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ cap_deriv s) ((W_cont.mul hc).intervalIntegrable _ _)
  rw [solve,hi,mul_zero,mul_zero,sub_zero]
  by_cases ht : t = 0
  · simp [ht]
  have hn : W t ≠ 0 := mul_ne_zero (pow_ne_zero _ ht)
    (pow_ne_zero _ (Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D.J_pos
      _).ne')
  exact mul_div_cancel_left₀ _ hn

private theorem below_cap {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc (0 : ℝ) t, f x ≤ capSource x) : solve f t ≤ 72 * t := by
  have hc : Continuous capSource :=
    continuous_const.add ((continuous_const.mul (v_cont 6)).mul
      (continuous_const.mul continuous_id))
  rw [← cap_solve]
  refine div_le_div_of_nonneg_right ?_ (W_nn ht)
  exact intervalIntegral.integral_mono_on ht ((W_cont.mul hf).intervalIntegrable _ _)
    ((W_cont.mul hc).intervalIntegrable _ _)
    fun x hx ↦ mul_le_mul_of_nonneg_left (h x hx) (W_nn hx.1)

/-- The finite generating sum includes every unspent coefficient tail. -/
theorem series_bound {q : ℝ} (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hqt : 36 * (q - 1) * t ^ 2 ≤ 1) : series q n t ≤ 72 * t := by
  induction n generalizing t with
  | zero =>
    rw [series,Nat.zero_add,sum_range_one,pow_zero,one_mul,rzero,start_eq]
    refine below_cap (f := fun x ↦ 144 + value x 6 ^ 2)
      (continuous_const.add ((v_cont 6).pow 2)) ht fun x hx ↦ ?_
    have hp := v_nn (by norm_num : (0 : ℝ) ≤ 6) hx.1
    unfold capSource
    linarith only [pow_le_pow_left₀ hp (v_le hx.1) 2,mul_nonneg hp hx.1]
  | succ n ih =>
    rw [solve_rhs]
    have hc : Continuous (rhs q n) :=
      (continuous_const.add ((v_cont 6).pow 2)).add
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (source_cont i 0))
    refine below_cap hc ht fun x hx ↦ (rhs_bound hq hx.1 n).trans ?_
    have hp := sub_nonneg.mpr hq
    have hxq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2)
      (show 0 ≤ 36 * (q - 1) by positivity)).trans hqt
    have hi := ih hx.1 hxq
    have hz := series_nonneg (zero_le_one.trans hq) hx.1 n
    have hv := v_nn (by norm_num : (0 : ℝ) ≤ 6) hx.1
    unfold capSource
    linarith only [mul_le_mul_of_nonneg_left hi hv,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hi 2) hp,hxq]

theorem tail_bound {q : ℝ} (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hqt : 36 * (q - 1) * t ^ 2 ≤ 1) : q ^ n * row n 0 t ≤ 72 * t :=
  (single_le_sum (f := fun i ↦ q ^ i * row i 0 t)
    (fun i _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans hq) _) (rn i ht))
    (mem_range.mpr (Nat.lt_succ_self n))).trans (series_bound hq n ht hqt)

def degree (k : ℕ) := 288 * (k + 1) ^ 3

def weight (k : ℕ) := (1 / 2 : ℝ) ^ (8 * (k + 1))

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

theorem row_cut (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ k + 1) :
    row (degree k) 0 t ≤ 72 * (k + 1) * weight k := by
  let d := 36 * (k + 1) ^ 2
  let q := 1 + (d : ℝ)⁻¹
  have hd : (0 : ℝ) < d := by unfold d; positivity
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hqt : 36 * (q - 1) * t ^ 2 ≤ 1 := by
    have he : (d : ℝ) = 36 * (k + 1 : ℝ) ^ 2 := by unfold d; push_cast; rfl
    rw [show q - 1 = (d : ℝ)⁻¹ by unfold q; ring]
    field_simp
    linarith only [he,pow_le_pow_left₀ ht hu 2]
  have hpow : 2 ≤ q ^ d := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ (d : ℝ)⁻¹ by
      linarith only [inv_pos.mpr hd]) d
    rw [mul_inv_cancel₀ hd.ne'] at h
    exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans h
  have hh : (2 : ℝ) ^ (8 * (k+1)) ≤ q ^ degree k := by
    rw [show degree k = d * (8 * (k+1)) by unfold degree d; ring,pow_mul q]
    exact pow_le_pow_left₀ (by norm_num) hpow _
  rw [weight,one_div,inv_pow,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hh (rn _ ht)).trans
    ((tail_bound hq _ ht hqt).trans (by linarith only [hu]))

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PerfectCoverDecimation4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D (bulk_identity)
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D (radius_range)
open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
  (box box_const box_mono box_sub box_mul signed_value)
open Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
  (lengthAt lengthAt_cont major major_cont box_as_sum priceBound uniform_cost sizes price budget)
open Aperanton.HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D
  (power power_cont power_le pointwise responseSum response_sum_eq)

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "E" => ymExpect4D G χ
local notation "massAt" => Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D.mass

theorem exp_weight (k : ℕ) : Real.exp (-8 * (k + 1 : ℝ)) ≤ weight k := by
  unfold weight
  rw [one_div,inv_pow,← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (k : ℝ) + 1 by positivity),Nat.cast_nonneg (α := ℝ) k]

theorem damp (k : ℕ) {r m t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6)
    (hm : 108 / 5 ≤ m + 8 * r ^ 2) (ht : 0 ≤ t) :
    Real.exp (-(8 * t)) * (power (degree k + 1) r - weight k) ≤
      Real.exp (-(108 / 5) * t) * Real.exp (t * m) := by
  by_cases h : 108 / 5 - 8 ≤ m
  · have hp : power (degree k + 1) r ≤ 1 :=
      pow_le_one₀ (spread_mem hr).1 (spread_mem hr).2
    refine (mul_le_of_le_one_right (Real.exp_pos _).le
      ((sub_le_self _ (weight_pos k).le).trans hp)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h ht]
  have hd : 288 * (k + 1 : ℝ) ≤ (↑(degree k + 1 : ℕ) : ℝ) := by
    have hn : 288 * (k+1) ≤ degree k + 1 := by
      unfold degree
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _))
        (Nat.le_succ _)
    exact_mod_cast hn
  have hw := power_le hr hm hd (by positivity)
  rw [← Real.exp_add] at hw
  have he : power (degree k + 1) r ≤ weight k := by
    refine hw.trans (le_trans ?_ (exp_weight k))
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show 0 ≤ (k : ℝ) + 1 by positivity)]
  exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr he)).trans
    (by positivity)

section Box

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

theorem damped_box {C : ℝ} (hc : priceBound C)
    (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i))
    (hf : ∃ p : Fin 4 → ℕ, ∀ i, N i = 16 * p i) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let h₂ := fun i ↦ (by decide : 2 ≤ 5).trans (hN i)
    box h₂ t (power (degree k + 1)) ≤ (↑(∏ i, N i) : ℝ) *
      (weight k + Real.exp C * Real.exp (-8 * t)) := by
  intro h₂
  obtain ⟨p,hp⟩ := hf
  let f := fun r ↦ Real.exp (-(8*t)) * (power (degree k + 1) r - weight k)
  have hfc : Continuous f := continuous_const.mul ((power_cont _).sub continuous_const)
  have he : box h₂ t f ≤ budget N C t := by
    rw [box_as_sum h₂ hE t hfc]
    refine le_trans ?_ (hc N p hp t ht)
    refine ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
      (continuous_finsetSum _ fun i _ ↦ hfc.comp (lengthAt_cont h₂ hE i)) (major_cont t) ?_
    exact fun U ↦ sum_le_sum fun a _ ↦ damp k (radius_range h₂ (fun l ↦ U l.val) a)
      (pointwise hN hE a U) ht
  unfold f at he
  rw [box_mul,box_sub h₂ hE t (power_cont _) continuous_const,box_const h₂ hE] at he
  have hz : Real.exp (8*t) * Real.exp (C - price * t) ≤ Real.exp C * Real.exp (-8*t) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,price]
    linarith only [ht]
  have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (8*t)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,budget] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (∏ i, N i))]

def tol (C : ℝ) (k : ℕ) := (72 * (k + 1 : ℝ) + 12 * Real.exp C) * weight k

theorem box_tail {C : ℝ} (hc : priceBound C) (h₂ : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hh : ((∀ i, 5 ≤ N i) ∧ ∃ p : Fin 4 → ℕ, ∀ i, N i = 16 * p i) ∨ 12 ≤ tol C k) :
    (↑(∏ i, N i) : ℝ) * value t 6 - box h₂ t (value t) - box h₂ t (low (degree k) t) ∈
      Icc (0 : ℝ) ((↑(∏ i, N i) : ℝ) * tol C k) := by
  have hd : Continuous (fun r ↦ value t 6 - value t r) := continuous_const.sub (value_cont t)
  have hn := box_mono h₂ hE t (low_r (degree k) t) hd fun r hr ↦ (sandwich _ hr ht).1
  rw [box_sub h₂ hE t continuous_const (value_cont t),box_const h₂ hE] at hn
  refine ⟨sub_nonneg.mpr hn,?_⟩
  have hw := weight_pos k
  have hb := Nat.cast_nonneg (α := ℝ) (∏ i, N i)
  by_cases hrw : row (degree k) 0 t ≤ tol C k
  · have he := box_mono h₂ hE t (hd.sub (low_r (degree k) t))
      (continuous_const (y := tol C k)) fun r hr ↦ by
        change dropAt r t - low (degree k) t r ≤ tol C k
        rw [expansion (degree k) hr,add_sub_cancel_left]
        have hp := pow_le_one₀ (spread_mem hr).1 (spread_mem hr).2 (n := degree k + 1)
        exact (mul_le_of_le_one_right (row_nn (degree k) hr ht) hp).trans
          ((row_le _ hr ht).trans hrw)
    change box h₂ t (fun r ↦ (value t 6 - value t r) - low (degree k) t r) ≤ _ at he
    rw [box_sub h₂ hE t hd (low_r _ t),box_sub h₂ hE t continuous_const (value_cont t),
      box_const h₂ hE,box_const h₂ hE] at he
    exact he
  have hu : (k + 1 : ℝ) ≤ t := by
    by_contra! h
    apply hrw
    unfold tol
    linarith only [row_cut k ht h.le,mul_pos (Real.exp_pos C) hw]
  obtain ⟨hN,hf⟩ := hh.resolve_right fun h ↦ hrw ((row_le_twelve _ ht).trans h)
  have he := box_mono h₂ hE t (hd.sub (low_r (degree k) t))
    (show Continuous (fun r ↦ 12 * power (degree k + 1) r) from
      continuous_const.mul (power_cont _)) fun r hr ↦
    (sub_le_sub (sandwich (degree k) hr ht).2.1 le_rfl).trans (sandwich (degree k) hr ht).2.2
  change box h₂ t (fun r ↦ (value t 6 - value t r) - low (degree k) t r) ≤ _ at he
  rw [box_sub h₂ hE t hd (low_r _ t),box_sub h₂ hE t continuous_const (value_cont t),
    box_const h₂ hE,box_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (damped_box hc hN hE hf k ht)
    (by norm_num : (0 : ℝ) ≤ 12)).trans ?_)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hb
  have hq : Real.exp (-8 * t) ≤ weight k :=
    (Real.exp_le_exp.mpr (by linarith only [hu])).trans (exp_weight k)
  unfold tol
  linarith only [mul_le_mul_of_nonneg_left hq (Real.exp_pos C).le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hw.le,hw]

end Box

open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase)
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)

theorem signed_tail {C : ℝ} (hc : priceBound C)
    (L : ℕ) [NeZero L] (k : ℕ) (hd : 8 ∣ L ∨ 12 ≤ tol C k) {t : ℝ} (ht : 0 ≤ t) :
    |slope L t - responseSum L t (degree k)| ≤
      (↑(∏ i, boxFull4D (2 * L) i) : ℝ) * tol C k := by
  obtain ⟨a,b⟩ := box_tail hc (half_side L) (half_even L) k ht
    (hd.imp_left fun h ↦ ⟨(sizes L h).1,(sizes L h).2.2.1⟩)
  obtain ⟨c,d⟩ := box_tail hc (full_side L) (full_even L) k ht
    (hd.imp_left fun h ↦ ⟨(sizes L h).2.1,(sizes L h).2.2.2⟩)
  change |Klitys.defectSlope χ t (2 * L) - _| ≤ _
  rw [signed_value,response_sum_eq,abs_le,bulk_identity]
  rw [bulk_identity] at c d
  push_cast at a b c d ⊢
  exact ⟨by linarith only [c,b],by linarith only [a,d]⟩

def totalPrice (C : ℝ) (N : ℕ) := (N : ℝ) ^ 4 * (72 + 12 * Real.exp C)

theorem price_pos (C : ℝ) (N : ℕ) : 0 ≤ totalPrice C N := by
  unfold totalPrice
  positivity

theorem volume_bound (C : ℝ) (N k : ℕ) :
    (↑(∏ i, boxFull4D (2 * dyadicConfBase N k) i) : ℝ) * tol C k ≤
      totalPrice C N * (1 / 8 : ℝ) ^ k := by
  have hv : (∏ i, boxFull4D (2 * dyadicConfBase N k) i) = (4 * (2 ^ k * N)) ^ 4 := by
    rw [Fin.prod_univ_four]
    simp [boxFull4D,dyadicConfBase]
    ring
  have he : (4 * ((2 : ℝ) ^ k * N)) ^ 4 * weight k = (N : ℝ) ^ 4 * (1 / 16 : ℝ) ^ k := by
    rw [weight,mul_pow,mul_pow,← pow_mul,mul_comm k 4,pow_mul,
      mul_add (8 : ℕ) k 1,pow_add,pow_mul]
    rw [show (1 / 16 : ℝ) = 2 ^ 4 * (1 / 2 : ℝ) ^ 8 by norm_num,mul_pow]
    ring
  have hh : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  rw [hv,tol,totalPrice]
  push_cast
  rw [mul_left_comm,he,show (1 / 8 : ℝ) = 2 * (1 / 16 : ℝ) by norm_num,mul_pow]
  have hb : 72 * (k + 1 : ℝ) + 12 * Real.exp C ≤ (72 + 12 * Real.exp C) * 2 ^ k := by
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
    linarith only [hh,mul_le_mul_of_nonneg_left h (Real.exp_pos C).le]
  exact (mul_le_mul_of_nonneg_right hb (show 0 ≤ (N : ℝ) ^ 4 * (1 / 16 : ℝ) ^ k by
    positivity)).trans_eq (by ring)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

/-- One degree works at every nonnegative coupling. No lower or upper
bound on the rate of the crossing sequence enters this estimate. -/
theorem all_couplings :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) [NeZero N] (k : ℕ) (t : ℝ), 0 ≤ t →
      |slope (dyadicConfBase N k) t -
        responseSum (dyadicConfBase N k) t (degree k)| ≤
        (N : ℝ) ^ 4 * B * (1 / 8 : ℝ) ^ k := by
  obtain ⟨D,hD⟩ := uniform_cost
  let C := max D 24
  have hc : priceBound C := by
    intro J _ p hp t ht
    refine (hD J p hp t ht).trans ?_
    unfold budget
    gcongr
    exact le_max_left _ _
  refine ⟨72 + 12 * Real.exp C,by positivity,?_⟩
  intro N _ k t ht
  have hd : 8 ∣ dyadicConfBase N k ∨ 12 ≤ tol C k := by
    by_cases h : 3 ≤ k
    · exact Or.inl (dvd_mul_of_dvd_left (show 8 ∣ 2 ^ k from pow_dvd_pow 2 h) N)
    right
    have hp : 1 ≤ Real.exp C * weight k := by
      rw [weight,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      calc
        (2 : ℝ) ^ (8 * (k + 1)) ≤ 2 ^ 24 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp 24 := by
          have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
          have he' := (pow_le_pow_left₀ (by norm_num) he 24).trans_eq
            (Real.exp_nat_mul 1 24).symm
          simpa using he'
        _ ≤ Real.exp C := Real.exp_le_exp.mpr (le_max_right _ _)
    unfold tol
    linarith only [hp,weight_pos k,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (weight_pos k).le]
  exact (signed_tail hc _ k hd ht).trans (volume_bound C N k)

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (excess tangent samples starting_sides can_sample)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D (sample_floor)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (paired can_pair minimumTime earlyTime wall1_with_early_time)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (step step_range beyond beyond_iff integrated due net exact_net
   comparison remove_first)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open SwapDefectSpine

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

variable (N : ℕ) [NeZero N]

def readout (k : ℕ) (t : ℝ) :=
  responseSum (dyadicConfBase N k) t (degree k)

theorem geometric_bound (n : ℕ) : ∑ k ∈ range n, (1 / 8 : ℝ) ^ k ≤ 8 / 7 := by
  rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1),
    div_eq_mul_inv _ ((1 / 8 : ℝ) - 1),show ((1 / 8 : ℝ) - 1)⁻¹ = -8 / 7 by norm_num]
  linarith only [show 0 ≤ (1 / 8 : ℝ) ^ n by positivity]

/-- The covariance of any subinterval of the positive coupling axis
is computed by two polynomial responses with a geometric error. -/
theorem arbitrary_intervals :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |(∫ x in a..b,
          SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D.weightedShift
            (dyadicConfBase N k) x) -
        (readout N k b - readout N k a)| ≤ B * (1 / 8 : ℝ) ^ k := by
  obtain ⟨M,hM,hm⟩ := all_couplings
  refine ⟨2 * ((N : ℝ) ^ 4 * M),by positivity,?_⟩
  intro k a b ha hb
  rw [integrated,readout,readout]
  have hi := abs_le.mp (hm N k a ha)
  have hj := abs_le.mp (hm N k b hb)
  exact abs_le.mpr ⟨by linarith only [hi.2,hj.1],by linarith only [hi.1,hj.2]⟩

variable (z u : ℕ → ℝ)


/-- The finite signed moment expression uses only the sampled
couplings, the early allowance and the two true Wilson boxes. -/
def polynomialPart (n : ℕ) := ∑ k ∈ range n,
  (step (z k) * readout N k (z k) - due (minimumTime N u k))

theorem uniform_moment_tail :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y v : ℕ → ℝ, (∀ k, base ≤ y k) → ∀ n,
      ∑ k ∈ range n, |step (y k) * slope (dyadicConfBase N k) (y k) -
        due (minimumTime N v k) -
        (step (y k) * readout N k (y k) - due (minimumTime N v k))| ≤ B := by
  obtain ⟨D,hD,hd⟩ := all_couplings
  let K := (N : ℝ) ^ 4 * D
  have hp : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hp,?_⟩
  intro y v hy n
  refine le_trans (b := ∑ k ∈ range n, 19 / 100 * K * (1 / 8 : ℝ) ^ k) ?_ ?_
  · refine sum_le_sum fun k _ ↦ ?_
    have h := step_range (hy k)
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos h.1,mul_assoc (19 / 100 : ℝ)]
    exact mul_le_mul h.2 (hd N k _ (by linarith only [hy k] : 0 ≤ y k))
      (abs_nonneg _) (by norm_num)
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (geometric_bound n) hp,hp]

theorem uniform_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y v : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y → paired N v →
      ∀ n, |beyond N y v n - polynomialPart N y v n| ≤ B := by
  obtain ⟨K,hK,hh⟩ := uniform_moment_tail N
  refine ⟨K + 3900 * (N : ℝ) ^ 4 + 3 / 256,by positivity,?_⟩
  intro y v hb hs hu n
  have he : |net N y v n - polynomialPart N y v n| ≤ K := by
    rw [exact_net N y v hb hs hu n]
    unfold excess earlyTime polynomialPart
    rw [sum_div,← sum_sub_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (le_of_eq ?_) (hh y v (sample_floor N y hb hs) n)
    refine sum_congr rfl fun k _ ↦ ?_
    unfold tangent step due TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D.slope
    congr 1
    ring
  have hx := abs_le.mp (remove_first N y v hb hs hu n)
  have hz := abs_le.mp (comparison N y v hb hs hu n)
  rw [abs_le] at he
  exact abs_le.mpr ⟨by linarith only [he.1,hx.2,hz.1],
    by linarith only [he.2,hx.1,hz.2]⟩

theorem bounded_iff (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u) :
    (∃ C : ℝ, ∀ n, beyond N z u n ≤ C) ↔
      ∃ B : ℝ, ∀ n, polynomialPart N z u n ≤ B := by
  obtain ⟨K,_,hk⟩ := uniform_error N
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C + K,fun n ↦ by linarith only [hC n,(abs_le.mp (hk z u hb hs hu n)).1]⟩
  · rintro ⟨B,hB⟩
    exact ⟨B + K,fun n ↦ by linarith only [hB n,(abs_le.mp (hk z u hb hs hu n)).2]⟩

theorem actual_crossings :
    ∀ᶠ M : ℕ in Filter.atTop, ∃ _hm : NeZero M, (∃ y, samples M y) ∧ (∃ v, paired M v) ∧
      ∃ B : ℝ, ∀ y v, samples M y → paired M v →
        (∀ n, |beyond M y v n - polynomialPart M y v n| ≤ B) ∧
        ((∃ C : ℝ, ∀ n, polynomialPart M y v n ≤ C) → Goal₁) := by
  filter_upwards [starting_sides] with M hm
  let _ : NeZero M := ⟨hm.1.ne'⟩
  obtain ⟨B,_,hB⟩ := uniform_error M
  refine ⟨inferInstance,can_sample hm.1 hm.2,can_pair M hm.2,B,fun y v hy hv ↦
    ⟨hB y v hm.2 hy hv,fun h ↦ ?_⟩⟩
  have h' := (bounded_iff M y v hm.2 hy hv).mpr h
  obtain ⟨_,hh⟩ := (beyond_iff M y v hm.2 hy hv).mpr h'
  exact (wall1_with_early_time M y v hm.2 hy hv hh).2

end Aperanton.UniformCubicDegreeForTheSignedResponseAtAllWilsonCrossings4D
