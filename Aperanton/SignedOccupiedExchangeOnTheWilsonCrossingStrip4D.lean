/-
  The signed determinant on the wider Wilson strip, at its original normalization.
  Each term uses one star on the half torus and one on the full torus. No identification
  of their gauge frames or their samples. The conclusion on a complete crossing is a
  lower bound conditional on that crossing, not existence or exclusion of a crossing.
-/
import Aperanton.OccupiedWilsonStarAndItsSignedExchange4D
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.SwapDefectAnalytic4D
import Aperanton.HotDeconfinementAndLinkGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.style.setOption false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.OccupiedWilsonStar4D
open MeasureTheory Finset Set

namespace Aperanton.OccupiedStrip4D
noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "hχ" => continuous_charPlaq SU2Group su2FundRep
local notation "E" => ymExpect4D SU2Group χ

section Geometry

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

open Aperanton.Peristrophe in
theorem star_shift (x : Site4D N) (μ : Fin 4) (U : Link4D N → SU2Group) :
    stapleSum (x, μ) (shiftConfig x U) = stapleSum ((0 : Site4D N), μ) U := by
  unfold stapleSum linkStaplePlaquettes
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (plaqShiftEquiv x)]
  refine sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨y, pq⟩
  change (if ((y + x, pq.val.1) = (x, μ) ∨
    (shiftSite4D (y + x) pq.val.1, pq.val.2) = (x, μ) ∨
    (shiftSite4D (y + x) pq.val.2, pq.val.1) = (x, μ) ∨
    (y + x, pq.val.2) = (x, μ))
    then χ (plaquetteHolonomy4D (shiftConfig x U) (y + x, pq)) else 0) = _
  have cancel (w : Site4D N) : w + x = x ↔ w = 0 := by
    constructor
    · intro hw
      exact add_right_cancel (hw.trans (zero_add x).symm)
    · rintro rfl
      exact zero_add x
  simp only [plaquetteHolonomy4D_shiftConfig, shiftSite4D_add, Prod.mk.injEq, cancel]

theorem central_count (hN : ∀ μ, 2 ≤ N μ) (t : ℝ) :
    (Fintype.card (Site4D N) : ℝ) *
      (∑ μ : Fin 4, mean t ((0 : Site4D N), μ)) = 2 * t * E t N (plaqSum χ) := by
  have hm (x : Site4D N) (μ : Fin 4) : mean t (x, μ) = mean t ((0 : Site4D N), μ) := by
    unfold mean
    rw [← Aperanton.Peristrophe.ymExpect4D_shiftConfig χ t x (stapleSum (x, μ))]
    simp only [star_shift]
  have hv : (∑ e : Link4D N, mean t e) = (Fintype.card (Site4D N) : ℝ) *
      (∑ μ : Fin 4, mean t ((0 : Site4D N), μ)) := by
    rw [Fintype.sum_prod_type]
    simp only [hm, sum_const, card_univ, nsmul_eq_mul]
  rw [← hv]
  have hpt : (fun U : Link4D N → SU2Group ↦ ∑ e : Link4D N, stapleSum e U) =
      fun U ↦ 4 * plaqSum χ U := by
    funext U
    exact sum_staple_eq_four_mul hN (fun p ↦ χ (plaquetteHolonomy4D U p))
  have h := Aperanton.Peristrophe.ymExpect4D_sum hχ t univ
    (fun e : Link4D N ↦ stapleSum e) (fun e _ ↦ continuous_stapleSum e)
  rw [hpt, ymExpect4D_const_mul] at h
  unfold mean
  rw [← mul_sum, ← h]
  ring

lemma cont_occupied (e : Link4D N) (j : ℕ) : Continuous (fun t ↦ occupied t e j) := by
  refine Aperanton.PlaquetteSliceCumulant4D.continuous_ymExpect4D_param hχ N
    (fun t U ↦ Real.exp (-(arg t e U)) * coeff j (arg t e U)) ?_
  have h : Continuous (fun p : ℝ × (Link4D N → SU2Group) ↦ arg p.1 e p.2) :=
    continuous_fst.mul ((continuous_stapleSum e).comp continuous_snd)
  exact (Real.continuous_exp.comp h.neg).mul ((h.pow _).div_const _)

end Geometry

def sigma (a : ℝ) : ℝ := Real.sqrt (Real.exp (a / 2) - 1)
def angle (a : ℝ) : ℝ := 4 * Real.arctan (sigma a)
def A (n : ℕ) (t : ℝ) : ℝ := swapDefect4D SU2Group χ t n
def cutoff (n : ℕ) : ℕ := ⌈5 * Real.log n⌉₊ + 1

lemma sigma_lower {a : ℝ} (ha : 0.035 ≤ a) : 0.13 ≤ sigma a := by
  have h : 0.13 ^ 2 ≤ Real.exp (a / 2) - 1 := by linarith [Real.add_one_le_exp (a / 2)]
  exact Real.le_sqrt_of_sq_le h

lemma sigma_pos {a : ℝ} (ha : 0.035 ≤ a) : 0 < sigma a :=
  lt_of_lt_of_le (by norm_num) (sigma_lower ha)

lemma angle_deriv {a : ℝ} (ha : 0.035 ≤ a) : HasDerivAt angle (1 / sigma a) a := by
  have he : 0 < Real.exp (a / 2) - 1 := by linarith [Real.add_one_le_exp (a / 2)]
  have h := (((((hasDerivAt_id' a).div_const 2).exp.sub_const 1).sqrt he.ne').arctan).const_mul 4
  unfold angle sigma
  convert h using 1
  rw [Real.sq_sqrt he.le, add_sub_cancel]
  have hpos := Real.sqrt_pos.mpr he
  field_simp
  ring

lemma cutoff_cost {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≤ 0.19 * Real.log n) :
    Real.exp (36 * t) / 16 ^ cutoff n ≤ 1 / (16 * (n : ℝ) ^ 7) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n : ℝ) := by linarith
  have hlog := Real.log_nonneg hn'
  have hl : (2.77 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hk : 5 * Real.log n ≤ (⌈5 * Real.log n⌉₊ : ℝ) := Nat.le_ceil _
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, cutoff]
  push_cast
  nlinarith only [ht, hlog, mul_le_mul hk hl (by norm_num) (by positivity)]

section Physical

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma half_sides (hn : 2 ≤ n) : ∀ μ, 2 ≤ boxHalf4D n μ := by
  intro μ
  fin_cases μ <;> simp [boxHalf4D] <;> omega

omit [NeZero n] in
lemma full_sides (hn : 2 ≤ n) : ∀ μ, 2 ≤ boxFull4D n μ := by
  intro μ
  fin_cases μ <;> simp [boxFull4D] <;> omega

def row (n : ℕ) [NeZero n] (t : ℝ) (μ : Fin 4) : ℝ :=
  exchange (cutoff n) (occupied t ((0 : Site4D (boxHalf4D n)), μ))
    (occupied t ((0 : Site4D (boxFull4D n)), μ))

def whole (n : ℕ) [NeZero n] (t : ℝ) (μ : Fin 4) : ℝ :=
  mean t ((0 : Site4D (boxHalf4D n)), μ) - mean t ((0 : Site4D (boxFull4D n)), μ)

/-- The four central positive links and both full partition functions. -/
def rate (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  (n : ℝ) ^ 4 * (∑ μ : Fin 4, row n t μ) / (4 * t * sigma (A n t))

def balance (n : ℕ) [NeZero n] (l u : ℝ) : ℝ := ∫ t in l..u, rate n t

theorem whole_count (hn : 2 ≤ n) (t : ℝ) :
    8 * (n : ℝ) ^ 4 * (∑ μ : Fin 4, whole n t μ) = t * defectSlope χ t n := by
  have h := central_count (half_sides hn) t
  have f := central_count (full_sides hn) t
  rw [card_site4D_half] at h
  rw [card_site4D_full] at f
  push_cast at h f
  unfold whole defectSlope
  rw [sum_sub_distrib, meanActionHalf_of_pos χ t (NeZero.pos n),
    meanActionFull_of_pos χ t (NeZero.pos n)]
  linarith only [h, f]

/-- The error comes only from truncation. The complete signed response is retained. -/
theorem rate_error (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 0.19 * Real.log n)
    (ha : 0.035 ≤ A n t) :
    |rate n t - defectSlope χ t n / (32 * sigma (A n t))| ≤ 15 / (n : ℝ) ^ 3 := by
  have hs := sigma_pos ha
  have hp : 0 < (n : ℝ) := by positivity
  have hsum : |∑ μ : Fin 4, (row n t μ - whole n t μ)| ≤
      4 * (30 * t * (1 / (16 * (n : ℝ) ^ 7))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _μ : Fin 4, 30 * t * (1 / (16 * (n : ℝ) ^ 7)) := by
        refine sum_le_sum fun μ _ ↦ ?_
        have h := signed_loss (half_sides hn) (full_sides hn) ht.le
          ((0 : Site4D (boxHalf4D n)), μ) ((0 : Site4D (boxFull4D n)), μ) (cutoff n)
        rw [mul_div_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_left (cutoff_cost hn hu) (by positivity))
      _ = _ := by simp
  have heq : rate n t - defectSlope χ t n / (32 * sigma (A n t)) =
      (n : ℝ) ^ 4 * (∑ μ : Fin 4, (row n t μ - whole n t μ)) / (4 * t * sigma (A n t)) := by
    rw [rate, sum_sub_distrib]
    field_simp
    linarith only [whole_count hn t]
  rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 4),
    abs_of_pos (by positivity : 0 < 4 * t * sigma (A n t))]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (n : ℝ) ^ 4)) (by positivity)) ?_
  field_simp
  linarith [sigma_lower ha]

lemma continuous_row (n : ℕ) [NeZero n] (μ : Fin 4) : Continuous (fun t ↦ row n t μ) := by
  unfold row exchange
  refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
  exact continuous_const.mul (((cont_occupied _ _).mul (cont_occupied _ _)).sub
    ((cont_occupied _ _).mul (cont_occupied _ _)))

lemma cont_sigma (n : ℕ) : Continuous (fun t ↦ sigma (A n t)) := by
  have h : Continuous (A n) := Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group hχ n
  exact ((Real.continuous_exp.comp (h.div_const 2)).sub continuous_const).sqrt

/-- These assumptions cover any subinterval of any one step in the source strip.
No monotonicity of A inside it is required. -/
structure Strip (n : ℕ) (l u : ℝ) : Prop where
  size : 2 ^ 22 ≤ n
  left : 0.32957 ≤ l
  order : l ≤ u
  right : u ≤ 0.19 * Real.log n
  width : u - l ≤ 1 / 6
  band : ∀ t ∈ Set.Icc l u, 0.035 ≤ A n t ∧ A n t ≤ 0.10

variable {l u : ℝ}

lemma rate_integrable (h : Strip n l u) : IntervalIntegrable (rate n) volume l u := by
  have hpos (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 < t := by linarith [h.left, ht.1]
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le h.order]
  have hc : Continuous (fun t ↦ (n : ℝ) ^ 4 * ∑ μ : Fin 4, row n t μ) :=
    continuous_const.mul (continuous_finsetSum _ fun μ _ ↦ continuous_row n μ)
  exact hc.continuousOn.div
    ((continuous_const.mul continuous_id').mul (cont_sigma n)).continuousOn
    (fun t ht ↦ (mul_pos (mul_pos (by norm_num) (hpos t ht)) (sigma_pos (h.band t ht).1)).ne')

theorem integrated_error (h : Strip n l u) :
    |balance n l u - (angle (A n u) - angle (A n l)) / 32| ≤
      15 / (n : ℝ) ^ 3 * (u-l) := by
  let q : ℝ → ℝ := fun t ↦ defectSlope χ t n / (32 * sigma (A n t))
  have hpos (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 < t := by linarith [h.left, ht.1]
  have hp (t : ℝ) (ht : t ∈ Set.Icc l u) := sigma_pos (h.band t ht).1
  have hr := rate_integrable h
  have hq : IntervalIntegrable q volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h.order]
    exact (continuous_defectSlope hχ n).continuousOn.div
      (continuous_const.mul (cont_sigma n)).continuousOn (fun t ht ↦
        (mul_pos (by norm_num) (hp t ht)).ne')
  have hd : ∀ t ∈ Set.uIcc l u, HasDerivAt (fun v ↦ angle (A n v) / 32) (q t) t := by
    rw [Set.uIcc_of_le h.order]
    intro t ht
    have hA : HasDerivAt (A n) (defectSlope χ t n) t :=
      hasDerivAt_swapDefect4D hχ (hpos t ht) (NeZero.pos n)
    have hh := ((angle_deriv (h.band t ht).1).comp t hA).div_const 32
    rw [show q t = (1 / sigma (A n t) * defectSlope χ t n) / 32 by unfold q; ring]
    exact hh
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hq
  rw [balance, sub_div, ← hf, ← intervalIntegral.integral_sub hr hq,
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr h.order)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro t ht
  rw [Set.uIoc_of_le h.order] at ht
  rw [Real.norm_eq_abs]
  have hi := Set.Ioc_subset_Icc_self ht
  exact rate_error (by have := h.size; omega) (hpos t hi) (hi.2.trans h.right) (h.band t hi).1

theorem strip_precision (h : Strip n l u) :
    |balance n l u - (angle (A n u) - angle (A n l)) / 32| < 1 / 10 ^ 18 := by
  have hn : (2 : ℝ) ^ 22 ≤ n := by exact_mod_cast h.size
  have hp : (0 : ℝ) < n := by positivity
  refine (integrated_error h).trans_lt ?_
  calc
    _ ≤ 15 / ((2 : ℝ) ^ 22) ^ 3 * (1 / 6) := by
      have hw := h.width
      have h0 := sub_nonneg.mpr h.order
      gcongr
    _ < _ := by norm_num

end Physical

/-! Endpoint certificates. Only two short arctangent polynomials are needed. -/

private lemma rising {f d : ℝ → ℝ} (h : ∀ x, HasDerivAt f (d x) x)
    (hn : ∀ x, 0 ≤ d x) {v : ℝ} (hv : 0 < v) : f 0 ≤ f v := by
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope f d hv
    (continuous_iff_continuousAt.mpr (fun x ↦ (h x).continuousAt)).continuousOn
    (fun x _ ↦ h x)
  have hh := hn x
  rw [hx, sub_zero] at hh
  rw [le_div_iff₀ hv, zero_mul] at hh
  exact sub_nonneg.mp hh

private lemma atan_low {v : ℝ} (hv : 0 < v) :
    v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 ≤ Real.arctan v := by
  have h (x : ℝ) : HasDerivAt
      (fun y : ℝ ↦ Real.arctan y - (y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7))
      (x ^ 8 / (1 + x ^ 2)) x := by
    have hi := hasDerivAt_id' x
    convert (Real.hasDerivAt_arctan x).sub (((hi.sub ((hi.pow 3).div_const 3)).add
      ((hi.pow 5).div_const 5)).sub ((hi.pow 7).div_const 7)) using 1
    field_simp
    ring
  simpa using rising h (fun _ ↦ by positivity) hv

private lemma atan_high {v : ℝ} (hv : 0 < v) :
    Real.arctan v ≤ v - v ^ 3 / 3 + v ^ 5 / 5 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 3 + y ^ 5 / 5 - Real.arctan y)
      (x ^ 6 / (1 + x ^ 2)) x := by
    have hi := hasDerivAt_id' x
    convert ((hi.sub ((hi.pow 3).div_const 3)).add ((hi.pow 5).div_const 5)).sub
      (Real.hasDerivAt_arctan x) using 1
    field_simp
    ring
  simpa using rising h (fun _ ↦ by positivity) hv

private lemma lower_cut : 0.1328684 ≤ sigma 0.035 ∧ sigma 0.035 ≤ 0.1328685 := by
  have h := Real.exp_bound (x := 0.035 / 2) (by norm_num) (n := 6) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)⟩

theorem crossing_angle : 0.36232 < angle 0.10 - angle 0.035 := by
  have h := Real.exp_bound (x := 0.10 / 2) (by norm_num) (n := 6) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  have hu : 0.2264312 ≤ sigma 0.10 := Real.le_sqrt_of_sq_le (by linarith)
  have hl := Real.arctan_le_arctan_iff.mpr lower_cut.2
  have hr := Real.arctan_le_arctan_iff.mpr hu
  unfold angle
  linarith only [hl, hr, atan_low (v := 0.2264312) (by norm_num),
    atan_high (v := 0.1328685) (by norm_num)]

theorem shorter_angle : angle 0.09 - angle 0.035 < 0.31699 := by
  have h := Real.exp_bound (x := 0.09 / 2) (by norm_num) (n := 6) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  have hu : sigma 0.09 ≤ 0.2145411 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hl := Real.arctan_le_arctan_iff.mpr lower_cut.1
  have hr := Real.arctan_le_arctan_iff.mpr hu
  unfold angle
  linarith only [hl, hr, atan_high (v := 0.2145411) (by norm_num),
    atan_low (v := 0.1328684) (by norm_num)]

lemma angle_mono : Monotone angle := by
  intro a b hab
  unfold angle sigma
  have h := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab (by norm_num : (0 : ℝ) ≤ 2))
  exact mul_le_mul_of_nonneg_left
    (Real.arctan_le_arctan_iff.mpr (Real.sqrt_le_sqrt (sub_le_sub h le_rfl))) (by norm_num)

variable {n : ℕ} [NeZero n] {l u : ℝ}

/-- Quantitative lower obstruction for the actual finite triangle of occupied moments. -/
theorem crossing_cost (h : Strip n l u) (hl : A n l = 0.035) (hu : A n u = 0.10) :
    0.01132249 < balance n l u := by
  have he := (abs_lt.mp (strip_precision h)).1
  rw [hl, hu] at he
  linarith only [he, crossing_angle]

theorem excludes_crossing (h : Strip n l u) (hl : A n l = 0.035)
    (h8 : balance n l u ≤ 0.0099975) : A n u ≠ 0.10 := by
  intro hu
  linarith only [h8, crossing_cost h hl hu]

/-- Below the narrower endpoint the same signed test has room, including all errors. -/
theorem below_nine_percent (h : Strip n l u) (hu : A n u ≤ 0.09) :
    balance n l u < 0.009907 := by
  have hl := (h.band l (Set.left_mem_Icc.mpr h.order)).1
  linarith only [(abs_lt.mp (strip_precision h)).2, angle_mono hu,
    angle_mono hl, shorter_angle]

theorem below_nine_percent_passes (h : Strip n l u) (hu : A n u ≤ 0.09) :
    balance n l u ≤ 0.0099975 := by
  linarith only [below_nine_percent h hu]

end
end Aperanton.OccupiedStrip4D
