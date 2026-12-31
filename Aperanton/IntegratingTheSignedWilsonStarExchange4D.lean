/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedWilsonExchangeInsideTheChangedStar4D

/-!
# Integration of the signed star exchange on actual Wilson rectangles

For fixed y the inner integration runs from 0 to y², with the same cutoff
and both original partition functions. At y=1 this is exactly (8).
The estimates cover short intervals at y=1 and the whole admissible width
for the indicated initial segment of the inner integral at large heights.
-/

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.OccupiedWilsonStar4D Aperanton.OccupiedStrip4D Aperanton.WardExchange4D
open Aperanton.JointWilsonTilt4D Aperanton.DirectionalWilsonContact4D
open Aperanton.ChangedStarExchange4D Aperanton.SignedWilsonSchedule4D
open MeasureTheory Finset Set

namespace Aperanton.IntegratedWilsonStar4D

noncomputable section

variable {n : ℕ} [NeZero n] {l u y t B : ℝ}

def partialRate (n : ℕ) [NeZero n] (y t : ℝ) :=
  (n : ℝ) ^ 4 * (∑ μ : Fin 4, boundary (cutoff n) y (shortLaw n t μ) (longLaw n t μ)) /
    (4 * t * sigma (A n t))

def portion (n : ℕ) [NeZero n] (y l u : ℝ) := ∫ t in l..u, partialRate n y t

theorem portion_eq (n : ℕ) [NeZero n] (y l u : ℝ) :
    portion n y l u = ∫ t in l..u,
      (n : ℝ) ^ 4 * (∑ μ : Fin 4, ∫ z in (0 : ℝ)..y ^ 2,
        det (cutoff n) (shortLaw n t μ) (longLaw n t μ) z) / (4*t*sigma (A n t)) := by
  simp only [portion, partialRate, primitive]

theorem original (n : ℕ) [NeZero n] (l u : ℝ) : portion n 1 l u = balance n l u := by
  simp only [portion, balance, partialRate, rate, row, shortLaw, longLaw, boundary_one]

private theorem charge (h : Strip n l u) (he : Even n) (ht : t ∈ Icc l u)
    (hy : 0 ≤ y) (hu : y ≤ 1)
    (hb : ∀ μ : Fin 4, ratio t ((0 : Site4D (boxHalf4D n)), μ) y *
      ratio t ((0 : Site4D (boxFull4D n)), μ) y ≤ B) :
    |partialRate n y t| ≤ 6 * (n : ℝ) ^ 4 * B / (l * 0.13) + 15 / (n : ℝ) ^ 3 := by
  have hl : 0 < l := by linarith only [h.left]
  have hp := hl.trans_le ht.1
  have hs := sigma_lower (h.band t ht).1
  have hs0 := sigma_pos (h.band t ht).1
  have hsize := h.size
  obtain ⟨hh, hf⟩ := both_sides (by omega : 4 ≤ n) he
  have hb0 : 0 ≤ B := (mul_nonneg (ratio_pos _ _ _).le (ratio_pos _ _ _).le).trans (hb 0)
  have hfini := cutoff_cost (by omega : 2 ≤ n) (ht.2.trans h.right)
  have hc : |∑ μ : Fin 4, boundary (cutoff n) y (shortLaw n t μ) (longLaw n t μ)| ≤
      4 * (6 * B + 30*t * (1 / (16 * (n : ℝ)^7))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _μ : Fin 4, (6 * B + 30*t * (1 / (16 * (n : ℝ)^7))) := by
        refine sum_le_sum fun μ _ ↦ (signed_boundary hh hf hp.le hy hu μ (cutoff n)).trans ?_
        apply le_trans (mul_le_of_le_one_left (by
          have h₁ := ratio_pos t ((0 : Site4D (boxHalf4D n)), μ) y
          have h₂ := ratio_pos t ((0 : Site4D (boxFull4D n)), μ) y
          positivity) (pow_le_one₀ hy hu))
        exact add_le_add (mul_le_mul_of_nonneg_left (hb μ) (by norm_num))
          (mul_le_mul_of_nonneg_left hfini (by positivity))
      _ = _ := by simp; ring
  rw [partialRate, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ)^4),
    abs_of_pos (by positivity : 0 < 4 * t * sigma (A n t))]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (n : ℝ)^4)) (by positivity)).trans ?_
  rw [mul_add 4, mul_add ((n : ℝ)^4), add_div]
  apply add_le_add
  · rw [show (n : ℝ)^4 * (4 * (6*B)) / (4*t*sigma (A n t)) =
        6 * (n : ℝ)^4 * B / (t*sigma (A n t)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul ht.1 hs (by norm_num) hp.le)
  · field_simp
    linarith only [hs]

/-- No comparison of exteriors is assumed in this bound. -/
theorem price (h : Strip n l u) (he : Even n) (hy : 0 < y) (hu : y ≤ 1) :
    |portion n y l u| ≤
      (6 * (n : ℝ)^4 * min 1 (((y^12)⁻¹ * Real.exp (-(12*(1-y)*l))) ^ 2) /
        (l*0.13)) * (u-l) + 1 / 10 ^ 18 := by
  let b := (y^12)⁻¹ * Real.exp (-(12*(1-y)*l))
  let C := 6 * (n : ℝ)^4 * min 1 (b^2) / (l*0.13)
  have hsize := h.size
  obtain ⟨hh, hf⟩ := both_sides (by omega : 4 ≤ n) he
  have hl : 0 < l := by linarith only [h.left]
  have hh' : |portion n y l u| ≤ (C + 15 / (n : ℝ)^3) * (u-l) := by
    rw [portion, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr h.order)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    rw [uIoc_of_le h.order] at ht
    rw [Real.norm_eq_abs]
    have ht' := hl.trans ht.1
    refine charge h he (Ioc_subset_Icc_self ht) hy.le hu ?_
    intro μ
    have hb (N : Fin 4 → ℕ) [∀ ν, NeZero (N ν)] (hN : Sides N) :
        ratio t ((0 : Site4D N), μ) y ≤ b := by
      refine (ratio_bound hN ht'.le hy hu μ).trans ?_
      unfold b
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left ht.1.le (by have := sub_nonneg.mpr hu; positivity)
    refine le_min ?_ ?_
    · simpa using mul_le_mul (ratio_le_one hh t ((0 : Site4D (boxHalf4D n)), μ) hy.le hu)
        (ratio_le_one hf t ((0 : Site4D (boxFull4D n)), μ) hy.le hu)
        (ratio_pos _ _ _).le zero_le_one
    · rw [sq]
      exact mul_le_mul (hb _ hh) (hb _ hf) (ratio_pos _ _ _).le (by unfold b; positivity)
  rw [add_mul] at hh'
  refine hh'.trans (add_le_add le_rfl ?_)
  have hn : (2 : ℝ) ^ 22 ≤ n := by exact_mod_cast h.size
  calc
    _ ≤ 15 / ((2 : ℝ) ^ 22) ^ 3 * (1 / 6) := by
      have hw := h.width
      have h0 := sub_nonneg.mpr h.order
      gcongr
    _ ≤ _ := by norm_num

/-- The full signed exchange, with the source coefficient, on intervals
of width at most 0.0002166 times the lower coupling divided by N⁴. -/
theorem short_exchange (h : Strip n l u) (he : Even n)
    (hw : (n : ℝ) ^ 4 * (u - l) ≤ 0.0002166 * l) :
    |balance n l u| < 0.0099975 := by
  have hs := price h he zero_lt_one le_rfl
  rw [original] at hs
  norm_num at hs
  have hl : 0 < l := by linarith only [h.left]
  refine hs.trans_lt ?_
  field_simp
  linarith only [hw, hl]

/-- On a full crossing even a very short time slice must have positive width
on the scale l/N⁴. This uses the actual signed lower cost of that crossing. -/
theorem width_floor {j i : ℕ} (h : First j i l u) :
    0.0002453 * l < (side j i : ℝ)^4 * (u-l) := by
  have hs := price h.strip (side_even j i) zero_lt_one le_rfl
  rw [original] at hs
  norm_num at hs
  have hh := (crossing_cost h.strip h.low h.high).trans_le ((le_abs_self _).trans hs)
  have hl : 0 < l := by linarith only [h.strip.left]
  field_simp at hh
  unfold side base
  push_cast
  linarith only [hh, hl]

/-- The first 1/16 of the coupling change meets a much smaller budget even
with the full allowed outer width. The exponent uses BOTH partition ratios. -/
theorem inner_full_width (h : Strip n l u) (he : Even n)
    (hn : 1024 ≤ Real.log n) (hl : 0.184 * Real.log n ≤ l) :
    |portion n (1/16) l u| < 2 / 10 ^ 18 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.size; omega)
  have hl' : 1 ≤ l := by linarith only [hn, hl]
  let b : ℝ := ((1/16 : ℝ)^12)⁻¹ * Real.exp (-(12*(1-1/16)*l))
  have hb : 0 < b := by unfold b; positivity
  have hsmall : (n : ℝ)^4 * b^2 ≤ 1 / 2^80 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    unfold b
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (16 : ℝ) = 2^4 by norm_num, Real.log_pow,
      Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
    push_cast
    linarith only [hn, hl, Real.log_two_lt_d9, Real.log_exp (-(12*(1-1/2^4)*l))]
  refine (price h he (y := 1/16) (by norm_num) (by norm_num)).trans_lt ?_
  have hc : (n : ℝ)^4 * min 1 (b^2) ≤ 1 / 2^80 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hsmall
  have hle : 6 * (n : ℝ)^4 * min 1 (b^2) / (l*0.13) ≤ 1 / 10^20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hl', hc]
  have h0 := sub_nonneg.mpr h.order
  have he' := mul_le_mul hle h.width h0 (by norm_num)
  change 6 * (n : ℝ)^4 * min 1 (b^2) / (l*0.13) * (u-l) + 1/10^18 < _
  linarith only [he']

theorem late_coupling {j i : ℕ} (hi : 200 * (22 + j) ≤ i) :
    1024 ≤ Real.log (side j i) ∧ 0.184 * Real.log (side j i) ≤ start i := by
  have he : Real.log (side j i) = (i : ℝ) * Real.log 2 + (22 + (j : ℝ)) * Real.log 2 := by
    unfold side base
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    rfl
  rw [he]
  cases i with
  | zero => omega
  | succ i =>
    have ha : 200 * (22 + (j : ℝ)) ≤ (i : ℝ) + 1 := by exact_mod_cast hi
    have hb := mul_le_mul_of_nonneg_right ha (Real.log_pos one_lt_two).le
    have hj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Real.log_pos one_lt_two).le
    have hi' := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Real.log_pos one_lt_two).le
    have hs := Real.log_nonneg (by linarith only [hi'] :
      1 ≤ 2 + (i : ℝ) * Real.log 2)
    rw [start, formula]
    push_cast
    constructor
    · linarith only [hb, hj, Real.log_two_gt_d9]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right slope_bounds.1
        (by linarith only [hs, hi'] : 0 ≤ 2 + (i : ℝ)*Real.log 2 +
          51/121 * Real.log (2 + (i : ℝ)*Real.log 2)))
      linarith only [hb, hj, hi', hs, Real.log_two_lt_d9]

/-- Every candidate of every sufficiently high step, on any one fixed base,
with the original angular denominator throughout. -/
theorem first_segment {j i : ℕ} (hi : 200 * (22 + j) ≤ i) (h : First j i l u) :
    |portion (side j i) (1/16) l u| < 2 / 10 ^ 18 :=
  inner_full_width h.strip (side_even j i) (late_coupling hi).1
    ((late_coupling hi).2.trans h.fromStart)

/-- The same rate with a partial sum over a < d and b < a.
For d ≤ cutoff n this is a literal subset of the occupied pairs of (8). -/
def blockRate (n : ℕ) [NeZero n] (d : ℕ) (y t : ℝ) :=
  (n : ℝ) ^ 4 * (∑ μ : Fin 4, boundary d y (shortLaw n t μ) (longLaw n t μ)) /
    (4 * t * sigma (A n t))

theorem integrable_block (h : Strip n l u) (d : ℕ) (y : ℝ) :
    IntervalIntegrable (blockRate n d y) volume l u := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h.order]
  have hc : Continuous (fun t ↦ (n : ℝ) ^ 4 *
      ∑ μ : Fin 4, boundary d y (shortLaw n t μ) (longLaw n t μ)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun μ _ ↦ continuous_const.mul ?_)
    unfold exchange
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
    exact continuous_const.mul
      (((continuous_const.mul (cont_occupied _ _)).mul
        (continuous_const.mul (cont_occupied _ _))).sub
      ((continuous_const.mul (cont_occupied _ _)).mul
        (continuous_const.mul (cont_occupied _ _))))
  exact hc.continuousOn.div
    ((continuous_const.mul continuous_id').mul (cont_sigma n)).continuousOn
    (fun t ht ↦ (mul_pos (mul_pos (by norm_num) (by linarith only [h.left, ht.1] : 0 < t))
      (sigma_pos (h.band t ht).1)).ne')

theorem integrable_partial (h : Strip n l u) (y : ℝ) :
    IntervalIntegrable (partialRate n y) volume l u :=
  integrable_block h _ y

private lemma small_mass {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : Sides N)
    (ht : 0 ≤ t) (d : ℕ) (μ : Fin 4) :
    mass d (occupied t ((0 : Site4D N), μ)) ≤
      (2 : ℝ) ^ (12*d+72) * Real.exp (-(12 * (1-1/64) * t)) := by
  let e : Link4D N := (0, μ)
  let y : ℝ := 1/64
  have hy : 0 < y := by unfold y; norm_num
  have hu : y ≤ 1 := by unfold y; norm_num
  have hm := sub_nonneg.mp (moved_tails h ht hy.le hu e d).1
  have hc : (2 : ℝ)^(12*d) * (y^2)^d = 1 := by
    rw [pow_mul, ← mul_pow]
    unfold y
    norm_num
  calc
    _ ≤ (2 : ℝ)^(12*d) * mass d (moved y (occupied t e)) := by
      unfold mass
      rw [mul_sum]
      refine sum_le_sum fun a ha ↦ ?_
      rw [moved, ← mul_assoc]
      apply le_mul_of_one_le_left (occupied_nn t e a)
      rw [← hc]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hy.le hu) (mem_range.mp ha).le)
        (by positivity)
    _ ≤ (2 : ℝ)^(12*d) * ((y^12)⁻¹ * Real.exp (-(12 * (1-y) * t))) :=
      mul_le_mul_of_nonneg_left (hm.trans (ratio_bound h ht hy hu μ)) (by positivity)
    _ = _ := by rw [pow_add, ← mul_assoc]; unfold y; norm_num

private lemma small_pair {p q : ℕ → ℝ} (d : ℕ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp' : mass d p ≤ B) (hq' : mass d q ≤ B) :
    |exchange d p q| ≤ d * B^2 := by
  have mp : 0 ≤ mass d p := sum_nonneg fun a _ ↦ hp a
  have mq : 0 ≤ mass d q := sum_nonneg fun a _ ↦ hq a
  have hb := mp.trans hp'
  have aux (r : ℕ → ℝ) (hr : ∀ a, 0 ≤ r a) (hr' : mass d r ≤ B) :
      0 ≤ first d r ∧ first d r ≤ d * B := by
    refine ⟨sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr a), ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg d))
    rw [mass, mul_sum]
    exact sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp ha).le) (hr a)
  obtain ⟨fp, bp⟩ := aux p hp hp'
  obtain ⟨fq, bq⟩ := aux q hq hq'
  rw [exchange_eq, abs_le, sq, ← mul_assoc]
  constructor
  · linarith only [mul_nonneg fp mq, mul_le_mul bq hp' mp (by positivity)]
  · linarith only [mul_nonneg fq mp, mul_le_mul bp hq' mq (by positivity)]

/-- Low occupation pairs at *full* coupling, with no restriction on the outer
width beyond the original strip. Neither law is renormalized after truncation. -/
theorem low_pairs (h : Strip n l u) (he : Even n)
    (hn : 1024 ≤ Real.log n) (hl : 0.184 * Real.log n ≤ l)
    {d : ℕ} (hd : 100 * (d : ℝ) ≤ Real.log n) :
    |∫ t in l..u, blockRate n d 1 t| < 1 / 10^20 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.size; omega)
  have hsize := h.size
  obtain ⟨hh, hf⟩ := both_sides (by omega : 4 ≤ n) he
  have hmain : |∫ t in l..u, blockRate n d 1 t| ≤ 1/10^20 * (u-l) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr h.order)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    rw [uIoc_of_le h.order] at ht
    have ht' : 0 < t := by linarith only [h.left, ht.1]
    have hs := sigma_lower (h.band t (Ioc_subset_Icc_self ht)).1
    have hs' := sigma_pos (h.band t (Ioc_subset_Icc_self ht)).1
    let b := (2 : ℝ) ^ (12*d+72) * Real.exp (-(12 * (1-1/64) * t))
    have hb : 0 < b := by unfold b; positivity
    have ho : (n : ℝ)^4 * b^2 ≤ 1 / 2^80 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      unfold b
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
        Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
      push_cast
      linarith only [hn, hl, ht.1, hd, Real.log_two_lt_d9,
        mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) d)]
    have ha : |∑ μ : Fin 4, boundary d 1 (shortLaw n t μ) (longLaw n t μ)| ≤
        4 * (d * b^2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _μ : Fin 4, (d * b^2) := by
          refine sum_le_sum fun μ _ ↦ ?_
          rw [boundary_one]
          exact small_pair d (fun _ ↦ occupied_nn _ _ _) (fun _ ↦ occupied_nn _ _ _)
            (small_mass hh ht'.le d μ) (small_mass hf ht'.le d μ)
        _ = _ := by simp
    rw [Real.norm_eq_abs, blockRate, abs_div, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^4),
      abs_of_pos (mul_pos (mul_pos (by norm_num) ht') hs'), div_le_iff₀ (by positivity)]
    have hdt : (d : ℝ) ≤ t := by linarith only [hd, hn, hl, ht.1]
    have hd' := mul_le_mul hdt ho (by positivity) ht'.le
    linarith only [mul_le_mul_of_nonneg_left ha (pow_nonneg hp.le 4), hd',
      mul_le_mul_of_nonneg_left hs ht'.le, ht']
  linarith only [hmain, h.width]

theorem low_pairs_on_schedule {j i d : ℕ} (hi : 200 * (22 + j) ≤ i) (h : First j i l u)
    (hd : 100 * (d : ℝ) ≤ Real.log (side j i)) :
    |∫ t in l..u, blockRate (side j i) d 1 t| < 1 / 10^20 :=
  low_pairs h.strip (side_even j i) (late_coupling hi).1
    ((late_coupling hi).2.trans h.fromStart) hd

omit [NeZero n] in
private lemma high_tail (h : Strip n l u) (ht : t ∈ Icc l u)
    {d : ℕ} (hd : 4 * Real.log n + 36 * u + 70 ≤ 2.77 * (d : ℝ)) :
    (n : ℝ)^4 * (Real.exp (36*t) / 16^d) ≤ 1 / 2^100 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.size; omega)
  have hb : (2.77 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow,
    Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
  push_cast
  linarith only [hd, ht.2, Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) d)]

/-- The actual high occupation pairs of the original determinant.
The hypothesis uses the upper endpoint, so the bound works even at low heights. -/
theorem high_pairs (h : Strip n l u) {d : ℕ}
    (hd : 4 * Real.log n + 36 * u + 70 ≤ 2.77 * (d : ℝ)) (hk : d ≤ cutoff n) :
    |balance n l u - ∫ t in l..u, blockRate n d 1 t| < 1 / 10^26 := by
  have hn := h.size
  have hn' : 2 ≤ n := by omega
  rw [balance, ← intervalIntegral.integral_sub (rate_integrable h) (integrable_block h d 1)]
  have hmain : |∫ t in l..u, rate n t - blockRate n d 1 t| ≤ 1/10^26 * (u-l) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr h.order)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    rw [uIoc_of_le h.order] at ht
    have hi := Ioc_subset_Icc_self ht
    have hp : 0 < t := by linarith only [h.left, ht.1]
    have hs := sigma_lower (h.band t hi).1
    have hs' := sigma_pos (h.band t hi).1
    let E := Real.exp (36*t) / 16^d
    have hE : (n : ℝ)^4 * E ≤ 1 / 2^100 := high_tail h hi hd
    let r (μ : Fin 4) := boundary d 1 (shortLaw n t μ) (longLaw n t μ)
    have hh : |∑ μ : Fin 4, (row n t μ - r μ)| ≤ 4 * (60 * t * E) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _μ : Fin 4, 60 * t * E := by
          refine sum_le_sum fun μ _ ↦ ?_
          have H (k : ℕ) (hk' : d ≤ k) :
              |exchange k (shortLaw n t μ) (longLaw n t μ) - whole n t μ| ≤
                30 * t * E := by
            have he := signed_loss (half_sides hn') (full_sides hn') hp.le
              ((0 : Site4D (boxHalf4D n)), μ) ((0 : Site4D (boxFull4D n)), μ) k
            rw [mul_div_assoc] at he
            exact he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
              (Real.exp_pos _).le (by positivity)
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hk')) (by positivity))
          unfold r
          rw [boundary_one, abs_le]
          change -(60 * t * E) ≤
              exchange (cutoff n) (shortLaw n t μ) (longLaw n t μ) - _ ∧
            exchange (cutoff n) (shortLaw n t μ) (longLaw n t μ) - _ ≤ _
          constructor <;> linarith only [(abs_le.mp (H (cutoff n) hk)).1,
            (abs_le.mp (H (cutoff n) hk)).2, (abs_le.mp (H d le_rfl)).1,
            (abs_le.mp (H d le_rfl)).2]
        _ = _ := by simp
    rw [Real.norm_eq_abs, rate, blockRate, ← sub_div, ← mul_sub, ← sum_sub_distrib,
      abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^4),
      abs_of_pos (mul_pos (mul_pos (by norm_num) hp) hs'), div_le_iff₀ (by positivity)]
    change (n : ℝ)^4 * |∑ μ : Fin 4, (row n t μ - r μ)| ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n : ℝ)^4),
      mul_le_mul_of_nonneg_left hE hp.le, mul_le_mul_of_nonneg_left hs hp.le, hp]
  linarith only [hmain, h.width]

/-- Both omitted regions together, priced against the original (8).
The surviving terms have a ∈ [d,D), b < a, including b below d. -/
theorem occupation_window {j i d D : ℕ} (hi : 200 * (22 + j) ≤ i) (h : First j i l u)
    (hd : 100 * (d : ℝ) ≤ Real.log (side j i))
    (hD : 4 * Real.log (side j i) ≤ (D : ℝ)) (hk : D ≤ cutoff (side j i)) :
    |balance (side j i) l u - ∫ t in l..u,
      blockRate (side j i) D 1 t - blockRate (side j i) d 1 t| < 2/10^20 := by
  have hc := high_pairs h.strip (by
    linarith only [hD, h.strip.right, (late_coupling hi).1]) hk
  have ha := low_pairs_on_schedule hi h hd
  rw [intervalIntegral.integral_sub (integrable_block h.strip D 1)
    (integrable_block h.strip d 1), abs_lt]
  constructor <;> linarith only [(abs_lt.mp hc).1, (abs_lt.mp hc).2,
    (abs_lt.mp ha).1, (abs_lt.mp ha).2]

/-- Concrete limits in the original normalization at every sufficiently
late height on each fixed base. -/
theorem central_pairs {j i : ℕ} (hi : 200 * (22 + j) ≤ i) (h : First j i l u) :
    let N := side j i
    |balance N l u - ∫ t in l..u, blockRate N ⌈4 * Real.log N⌉₊ 1 t -
      blockRate N ⌊Real.log N / 100⌋₊ 1 t| < 2/10^20 := by
  have hl := (late_coupling hi).1
  have hp : 0 ≤ Real.log (side j i) / 100 := by linarith only [hl]
  apply occupation_window hi h
  · linarith only [Nat.floor_le hp]
  · exact Nat.le_ceil _
  · exact (Nat.ceil_mono (by linarith only [hl] :
      4 * Real.log (side j i) ≤ 5 * Real.log (side j i))).trans (Nat.le_succ _)

end

end Aperanton.IntegratedWilsonStar4D
