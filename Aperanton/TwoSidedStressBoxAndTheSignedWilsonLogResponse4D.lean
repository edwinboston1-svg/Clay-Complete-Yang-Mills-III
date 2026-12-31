/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

/-!
# Two sides of the stress box and its signed Wilson log response

A reverse estimate for the angular tensor keeps the lower signal in the loss
itself. Bounding the original box at both couplings gives the logarithm on
their common power window, without assuming a calibration limit.
-/

namespace Aperanton.TwoSidedStressBoxAndTheSignedWilsonLogResponse4D

open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax infNorm_ax normSq_ax)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.WilsonStressBoxAndRetention4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D
open scoped Real

set_option autoImplicit false
noncomputable section

set_option maxHeartbeats 1000000 in
-- Both sides of the homogeneous estimate are multiplied by the positive sixth power.
theorem reverse_tensor {a r s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hr : s ≤ r)
    (ht : 100 * r ≤ a) :
    (a / (a+r))^4 * (-((a+r)^2 - 2*(a+r)*(a+s) + 8*a*s) / (a+r)^2) ≤
      1 - 9/10*((6*r+6*s)/a) := by
  have h := hs.trans hr
  have hq : 0 < a+r := by positivity
  have h₁ := pow_le_pow_left₀ hq.le (by linarith : a+r ≤ 101/100*a) 6
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r+s by positivity)
  have h₃ : a^6 + 6*a^5*r ≤ (a+r)^6 := by
    linarith only [show 0 ≤ a^4*r^2 by positivity, show 0 ≤ a^3*r^3 by positivity,
      show 0 ≤ a^2*r^4 by positivity, show 0 ≤ a*r^5 by positivity, show 0 ≤ r^6 by positivity]
  have h₄ := mul_le_mul_of_nonneg_right ht (show 0 ≤ a^5*s by positivity)
  field_simp
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ ha.le,h₄,
    show 0 ≤ a^6*r by positivity, show 0 ≤ a^6*s by positivity, show 0 ≤ a^5*r^2 by positivity]

theorem sq_le {i b : ℕ} (hi : i < 2 * b + 1) : sq b i ≤ (b : ℝ) ^ 2 := by
  have hu : (i:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (by omega : i ≤ 2*b)
  unfold WilsonStressBoxAndRetention4D.sq
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

set_option maxHeartbeats 1000000 in
-- Use the original stress orientation in the shifted tensor numerator.
theorem point_upper {t b i j k : ℕ} (ht : 0 < t) (hb : 30 * b ≤ t)
    (hi : i < 2 * b + 1) (hj : j < 2 * b + 1) (hk : k < 2 * b + 1) (F : SiteZ4 → ℝ)
    (hh : |normSq (shift t b i j k) ^ 4 * (-F (shift t b i j k)) -
      offLimit (shift t b i j k)| ≤ coeff .stress / 10000) :
    F (shift t b i j k) ≤ coeff .stress * (10001/10000) / (t : ℝ)^8 -
      (9/10*coeff .stress) / (t : ℝ)^10 * (12*sq b i+6*sq b j+6*sq b k) := by
  let a := (t : ℝ)^2
  let s := sq b i
  let r := sq b i + sq b j + sq b k
  let c := coeff .stress
  let f := F (shift t b i j k)
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 ≤ s := sq_nonneg _
  have hr : s ≤ r := by
    unfold r s WilsonStressBoxAndRetention4D.sq
    nlinarith [sq_nonneg ((j : ℝ)-b), sq_nonneg ((k : ℝ)-b)]
  have hc : 0 < c := coeff_pos _
  have hr' := hs.trans hr
  have hq : 0 < a+r := by positivity
  let v := -((a+r)^2 - 2*(a+r)*(a+s) + 8*a*s) / (a+r)^2
  have ho : offLimit (shift t b i j k) = -(c*v) := by
    unfold offLimit
    rw [shift_sq]
    simp only [shift, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast, Int.cast_sub]
    change 3 * ((a+r)^2 - 2*(a+r)*(a+s) + 8*a*s) / (8*π^4*(a+r)^2) = -(c*v)
    rw [div_mul_eq_div_div]
    dsimp only [c, coeff, v]
    ring
  rw [ho, shift_sq] at hh
  have h₁ : (a+r)^4*f ≤ c*v + c/10000 := by
    change |(a+r)^4 * (-f) - -(c*v)| ≤ c/10000 at hh
    linarith only [(abs_le.mp hh).1]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (a/(a+r))^4 by positivity)
  rw [← mul_assoc, div_pow, div_mul_cancel₀ _ (by positivity : (a+r)^4 ≠ 0)] at h₂
  have h₀ : 100*r ≤ a := by
    have h₀ : 30*(b:ℝ) ≤ t := by exact_mod_cast hb
    dsimp only [r,a]
    linarith only [sq_le hi,sq_le hj,sq_le hk,pow_le_pow_left₀ (by positivity) h₀ 2,
      sq_nonneg (b:ℝ)]
  have h₃ := mul_le_mul_of_nonneg_left (reverse_tensor ha hs hr h₀) hc.le
  have h₄ := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (by positivity : 0 ≤ a/(a+r)) ((div_le_one hq).mpr (by linarith)) (n := 4))
    (show 0 ≤ c/10000 by positivity)
  have h₅ : a^4*f ≤ c*(10001/10000) - 9/10*c*((6*r+6*s)/a) := by
    rw [div_pow] at h₃ h₄
    change c * (a^4/(a+r)^4 * v) ≤ c * _ at h₃
    linarith only [h₂, h₃, h₄]
  have h₆ : (12*sq b i+6*sq b j+6*sq b k) = 6*r+6*s := by unfold r s; ring
  rw [h₆]
  apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ)^8 by positivity)
  change (t : ℝ)^8 * f ≤ (t:ℝ)^8 * (c * _ / _ - (9/10*c) / _ * _)
  dsimp [a] at h₅
  convert h₅ using 1
  · ring
  · field_simp

set_option maxHeartbeats 800000 in
-- Two rational endpoint checks including the extra term in the discrete second moment.
theorem endpoint_bounds {w t : ℕ} (hw : 8 ≤ w) (ht : 254 * w ≤ t) (ht' : t ≤ 256 * w)
    {c : ℝ} (hc : 0 < c) :
    (9915/10000) * (c * (10001/10000) / (t : ℝ)^8) ≤
      c * (9999/10000) / (t : ℝ)^8 -
        c / (t : ℝ)^10 * (8 * (↑(8*w : ℕ) : ℝ) * (↑(8*w : ℕ) + (1 : ℝ))) ∧
    c * (10001/10000) / (t : ℝ)^8 -
        (9/10*c) / (t : ℝ)^10 * (8 * (↑(8*w : ℕ) : ℝ) * (↑(8*w : ℕ) + (1 : ℝ))) ≤
      (9932/10000) * (c * (9999/10000) / (t : ℝ)^8) := by
  have ha : 254*(w:ℝ) ≤ t := by exact_mod_cast ht
  have hb : (t:ℝ) ≤ 256*(w:ℝ) := by exact_mod_cast ht'
  have hx : 8 ≤ (w:ℝ) := by exact_mod_cast hw
  have hy : 0 < (t:ℝ) := by linarith
  have h₁ := pow_le_pow_left₀ (by positivity) ha 2
  have h₂ := pow_le_pow_left₀ (by positivity) hb 2
  have h₃ : 8*(w:ℝ) ≤ (w:ℝ)^2 := by nlinarith
  push_cast
  constructor <;> field_simp <;>
    nlinarith only [h₁,h₂,h₃,sq_nonneg (w:ℝ),Nat.cast_nonneg (α := ℝ) w]

theorem box_at_time {w t : ℕ} (hw : 8 ≤ w) (ht : 254 * w ≤ t) (ht' : t ≤ 256 * w)
    (F : SiteZ4 → ℝ)
    (h : ∀ x : SiteZ4, infNormZ4 x = t →
      |normSq x^4 * (-F x) - offLimit x| ≤ coeff .stress / 10000) :
    0 < F (ax t) ∧
    9915/10000 * F (ax t) ≤
    box (8*w) (fun a b c ↦ F (shift t (8*w) a b c)) ∧
    box (8*w) (fun a b c ↦ F (shift t (8*w) a b c)) ≤ 9932/10000 * F (ax t) := by
  have hp : 0 < t := by omega
  have hc := coeff_pos .stress
  have hh := h (ax t) (by simp [infNorm_ax])
  rw [normSq_ax, Int.cast_natCast, ← pow_mul, offLimit_ax (by omega),
    show -3/(8 * π^4) = -coeff .stress by unfold coeff; ring] at hh
  norm_num only [Nat.reduceMul] at hh
  have ha : 0 < (t : ℝ)^8 * F (ax t) := by
    linarith only [(abs_le.mp hh).2,hc]
  have hb : F (ax t) ≤ coeff .stress * (10001/10000)/(t : ℝ)^8 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [(abs_le.mp hh).1]
  have hl : coeff .stress * (9999/10000)/(t : ℝ)^8 ≤ F (ax t) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(abs_le.mp hh).2]
  obtain ⟨hu,hv⟩ := endpoint_bounds hw ht ht' hc
  refine ⟨pos_of_mul_pos_right ha (by positivity), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 9915/10000)).trans (hu.trans ?_)
    rw [← box_quadratic]
    refine box_mono ?_
    intro i hi j hj k hk
    exact point_lower hp F (h _ (shift_norm (by omega) hi hj hk))
  · refine le_trans ?_ (hv.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))
    rw [← box_quadratic]
    refine box_mono ?_
    intro i hi j hj k hk
    exact point_upper hp (by omega) hi hj hk F (h _ (shift_norm (by omega) hi hj hk))

def loss (F : SiteZ4 → ℝ) (w : ℕ) := (earlyOf F w - displacedOf F w) / earlyOf F w

def interval (F : SiteZ4 → ℝ) (w : ℕ) : Prop :=
  0 < earlyOf F w ∧ 68/10000 ≤ loss F w ∧ loss F w ≤ 85/10000

theorem in_interval {w : ℕ} (hw : 8 ≤ w) (F : SiteZ4 → ℝ)
    (hF : ∀ x : SiteZ4, 254*w ≤ infNormZ4 x → infNormZ4 x ≤ 256*w →
      |normSq x^4 * (-F x) - offLimit x| ≤ coeff .stress / 10000) :
    interval F w := by
  have h (i : ℕ) (hi : i ∈ Finset.range w) :=
    box_at_time (t := 254*w+2*i+1) hw (by omega) (by have := Finset.mem_range.mp hi; omega)
      F (fun x hx ↦ hF x (by omega) (by have := Finset.mem_range.mp hi; omega))
  have hp : 0 < w := by omega
  have ha : 0 < earlyOf F w := by
    exact div_pos (Finset.sum_pos (fun i hi ↦ (h i hi).1) ⟨0, Finset.mem_range.mpr hp⟩)
      (by positivity)
  have hb : 9915/10000 * earlyOf F w ≤ displacedOf F w := by
    unfold earlyOf displacedOf
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ (h i hi).2.1) (by positivity)
  have hc : displacedOf F w ≤ 9932/10000 * earlyOf F w := by
    unfold earlyOf displacedOf
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ (h i hi).2.2) (by positivity)
  exact ⟨ha,(le_div_iff₀ ha).mpr (by linarith only [hc]),
    (div_le_iff₀ ha).mpr (by linarith only [hb])⟩

theorem compare_loss {F G : SiteZ4 → ℝ} {w : ℕ} (hf : interval F w) (hg : interval G w) :
    |Real.log (loss F w / loss G w)| ≤ 1/4 ∧
      Real.log (loss F w / loss G w) + 1/2^29 < 28483/100000 ∧
      2 * (earlyOf F w - displacedOf F w) < earlyOf F w / 48 := by
  have hl {x y : ℝ} (hx : 68/10000 ≤ x ∧ x ≤ 85/10000)
      (hy : 68/10000 ≤ y ∧ y ≤ 85/10000) : Real.log (x/y) ≤ 1/4 := by
    have hx' : 0 < x := by linarith only [hx.1]
    have hy' : 0 < y := by linarith only [hy.1]
    have hu : x/y ≤ 5/4 := (div_le_iff₀ hy').mpr (by linarith only [hx.2,hy.1])
    exact (Real.log_le_sub_one_of_pos (by positivity : 0 < x/y)).trans (by linarith)
  have h₀ := hl hf.2 hg.2
  have h₁ := hl hg.2 hf.2
  rw [← inv_div, Real.log_inv] at h₁
  have h₂ := (div_le_iff₀ hf.1).mp hf.2.2
  exact ⟨abs_le.mpr ⟨by linarith,h₀⟩,by linarith only [h₀],by linarith only [h₂,hf.1]⟩

/-- The reference is on the same torus and at the same width. -/
def reference (w : ℕ) (β : ℝ) := max (2*β) (((128*w:ℕ):ℝ)^11)

theorem stress_interval :
    ∃ T : ℕ, ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 8 ≤ w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      ∀ z : Site4D (cube4 M), interval (signal .stress β z) w ∧
      ∀ D : ℕ, 8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ coeff .stress / 20000 →
        interval (priced D .stress β z) w := by
  obtain ⟨T,hT⟩ := su2_offdiag_pair_law
    (show 0 < coeff .stress / 20000 from div_pos (coeff_pos _) (by norm_num))
  refine ⟨T, ?_⟩
  intro M m w _ β hM hm hw ht hs hb z
  have hw' : 0 < w := by omega
  constructor
  · refine in_interval hw (signal .stress β z) ?_
    intro x hx hx'
    rw [signal_eq, neg_neg]
    exact (hT hM hm ht hs hb z (by omega : 128*w ≤ infNormZ4 x) (by omega)).trans
      (by linarith only [coeff_pos .stress])
  intro D hd heD
  refine in_interval hw (priced D .stress β z) ?_
  intro x hx hx'
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h₀ := hT hM hm ht hs hb z (by omega : 128*w ≤ infNormZ4 x) (by omega)
  have h₁ : (infNormZ4 x : ℝ) ≤ 256 * (w : ℝ) := by exact_mod_cast hx'
  have h₂ : 0 ≤ normSq x := (sq_nonneg _).trans (sq_infNorm_le_normSq x)
  have h₃ : normSq x ≤ (1024 * (w : ℝ))^2 := by
    linarith only [normSq_le x, pow_le_pow_left₀ (by positivity) h₁ 2, sq_nonneg (w : ℝ)]
  have h₄ : |-signal .stress β z x - -priced D .stress β z x| ≤
      β^2 * (faces M : ℝ) * (1/2 : ℝ)^D := by
    rw [neg_sub_neg, abs_sub_comm]
    exact price_pair .stress z x hp.le hd
  rw [signal_eq, neg_neg] at h₄
  have h₅ := pow_le_pow_left₀ h₂ h₃ 4
  rw [← pow_mul] at h₅
  refine (perturb (by positivity) h₅ h₀ h₄).trans ?_
  unfold allowance at heD
  norm_num only [Nat.reduceMul]
  linarith only [heD]

theorem signed_response :
    ∃ T : ℕ, ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 8 ≤ w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      ∀ z : Site4D (cube4 M),
      let B := loss (signal .stress (reference w β) z) w
      let A := loss (signal .stress β z) w
      0 < B ∧ 0 < A ∧ |Real.log (A/B)| ≤ 1/4 ∧ Real.log (A/B) + 1/2^29 < 28483/100000 ∧
      2 * (early β z w - displaced β z w) < early β z w / 48 ∧
      ∀ D : ℕ, 8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ coeff .stress / 20000 →
        let F := priced D .stress β z
        0 < loss F w ∧ |Real.log (loss F w/B)| ≤ 1/4 ∧
        Real.log (loss F w/B) + 1/2^29 < 28483/100000 ∧
        2 * (earlyOf F w - displacedOf F w) < earlyOf F w / 48 := by
  obtain ⟨T,hT⟩ := stress_interval
  refine ⟨T,?_⟩
  intro M m w _ β hM hm hw ht hs hb z B A
  have hw' : 0 < w := by omega
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hr : β ≤ reference w β := le_max_of_le_left (by linarith)
  have hg := (hT hM hm hw ht hs (hb.trans hr) z).1
  obtain ⟨hf,hD⟩ := hT hM hm hw ht hs hb z
  obtain ⟨h₁,h₂,h₃⟩ := compare_loss hf hg
  refine ⟨lt_of_lt_of_le (by norm_num) hg.2.1,lt_of_lt_of_le (by norm_num) hf.2.1,h₁,h₂,h₃,?_⟩
  intro D hd heD
  have hu := hD D hd heD
  exact ⟨lt_of_lt_of_le (by norm_num) hu.2.1,compare_loss hu hg⟩

end
end Aperanton.TwoSidedStressBoxAndTheSignedWilsonLogResponse4D
