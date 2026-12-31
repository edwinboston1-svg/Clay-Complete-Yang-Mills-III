import Aperanton.SignedWilsonRowsAndMasks4D

/-!
# Stress on the synchronized early row of the Wilson torus

The final theorem estimates the difference between the axial and the displaced
row directly.  It uses the tensor coefficient, including the longitudinal term.
The lattice hypotheses are exactly a power window at scale 128w.
-/

namespace Aperanton.WilsonStressBoxAndRetention4D

open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax infNorm_ax normSq_ax)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open scoped Real

set_option autoImplicit false
noncomputable section

/-- One coordinate of a uniform integer displacement on [-b,b]. -/
def av (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (2*b+1), f i) / (2*(b : ℝ)+1)

def sq (b i : ℕ) : ℝ := ((i : ℝ) - b)^2

theorem av_mono {b : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i < 2 * b + 1, f i ≤ g i) : av b f ≤ av b g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_range.mp hi))
    (by positivity)

theorem sq_sum (n b : ℕ) :
    ∑ i ∈ Finset.range n, sq b i =
      (n : ℝ) * ((n-1 : ℝ) * (2*n-1) / 6 - (n-1)*b + (b : ℝ)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold sq
    push_cast
    ring

theorem av_affine (b : ℕ) (x y : ℝ) :
    av b (fun i ↦ x - y * sq b i) = x - y * (b * ((b : ℝ)+1) / 3) := by
  unfold av
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sq_sum]
  push_cast
  field_simp
  ring

def box (b : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  av b (fun i ↦ av b (fun j ↦ av b (fun k ↦ f i j k)))

theorem box_mono {b : ℕ} {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i < 2 * b + 1, ∀ j < 2 * b + 1, ∀ k < 2 * b + 1, f i j k ≤ g i j k) :
    box b f ≤ box b g :=
  av_mono (fun i hi ↦ av_mono (fun j hj ↦ av_mono (h i hi j hj)))

theorem box_quadratic (b : ℕ) (c y : ℝ) :
    box b (fun i j k ↦ c - y * (12 * sq b i + 6 * sq b j + 6 * sq b k)) =
      c - y * (8 * b * ((b : ℝ)+1)) := by
  let m := b * ((b : ℝ)+1) / 3
  have hk (i j : ℕ) :
      av b (fun k ↦ c - y * (12 * sq b i + 6 * sq b j + 6 * sq b k)) =
      (c - 12*y*sq b i - 6*y*sq b j) - 6*y*m := by
    unfold m
    rw [← av_affine b (c - 12*y*sq b i - 6*y*sq b j) (6*y)]
    congr 1
    funext k
    ring
  have hj (i : ℕ) :
      av b (fun j ↦ (c - 12*y*sq b i - 6*y*sq b j) - 6*y*m) =
      (c - 12*y*m) - 12*y*sq b i := by
    have h := av_affine b (c - 6*y*m - 12*y*sq b i) (6*y)
    convert h using 1
    · congr 1
      funext j
      ring
    · dsimp [m]
      ring
  unfold box
  simp_rw [hk, hj, av_affine]
  dsimp [m]
  ring

set_option maxHeartbeats 1000000 in
-- The radial and angular denominators are cleared in separate nonlinear estimates.
/-- The scalar radial loss is bounded by 4r/a.  The tensor costs another
2r/a + 6s/a where a is time squared, r spatial length squared and s its first part. -/
theorem tensor_loss {a r s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hr : s ≤ r) :
    1 - (6*r + 6*s)/a ≤
    (a / (a+r))^4 * (-( (a+r)^2 - 2*(a+r)*(a+s) + 8*a*s) / (a+r)^2) := by
  have hr' := hs.trans hr
  have hq : 0 < a+r := by positivity
  let u := a / (a+r)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one hq).mpr (by linarith)
  have hu4 : u^4 ≤ 1 := pow_le_one₀ hu hu'
  have hrad : 1-u^4 ≤ 4*r/a := by
    have h₁ : 1-u ≤ r/a := by
      dsimp [u]
      field_simp
      nlinarith [sq_nonneg r]
    have h₂ : 1+u+u^2+u^3 ≤ 4 := by
      linarith [pow_le_one₀ hu hu' (n := 2), pow_le_one₀ hu hu' (n := 3)]
    rw [show 4*r/a = 4*(r/a) by ring]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu')]
  have ht : 1 - (2*r+6*s)/a ≤
      -((a+r)^2 - 2*(a+r)*(a+s) + 8*a*s) / (a+r)^2 := by
    field_simp
    linarith only [show 0 ≤ a*r^2 by positivity, show 0 ≤ r^3 by positivity,
      show 0 ≤ a*r*s by positivity, show 0 ≤ s*r^2 by positivity]
  have hh := mul_le_mul_of_nonneg_left ht (pow_nonneg hu 4)
  have hd := mul_le_mul_of_nonneg_right hu4 (show 0 ≤ (2*r+6*s)/a by positivity)
  change _ ≤ u^4 * _
  rw [show (6*r+6*s)/a = 4*r/a + (2*r+6*s)/a by ring]
  linarith only [hrad, hh, hd]

def shift (t b i j k : ℕ) : SiteZ4 := ![(t : ℤ), (i : ℤ)-b, (j : ℤ)-b, (k : ℤ)-b]

theorem shift_norm {t b i j k : ℕ} (ht : b ≤ t) (hi : i < 2 * b + 1)
    (hj : j < 2 * b + 1) (hk : k < 2 * b + 1) : infNormZ4 (shift t b i j k) = t := by
  apply le_antisymm
  · rw [infNormZ4, Finset.sup_le_iff]
    intro μ _
    fin_cases μ <;> simp [shift] <;> omega
  · have h := Finset.le_sup (f := fun μ ↦ (shift t b i j k μ).natAbs)
      (Finset.mem_univ (0 : Fin 4))
    simpa [shift, infNormZ4] using h

theorem shift_sq (t b i j k : ℕ) : normSq (shift t b i j k) =
    (t : ℝ)^2 + (sq b i + sq b j + sq b k) := by
  simp [normSq, Fin.sum_univ_four, shift, sq]
  ring

variable {N : ℕ} [NeZero N]

def early (β : ℝ) (z : Site4D (cube4 N)) (w : ℕ) :=
  (∑ i ∈ Finset.range w, signal .stress β z (ax (↑(254*w + 2*i+1 : ℕ)))) / w

def displaced (β : ℝ) (z : Site4D (cube4 N)) (w : ℕ) :=
  (∑ i ∈ Finset.range w, box (8*w) (fun a b c ↦
    signal .stress β z (shift (254*w+2*i+1) (8*w) a b c))) / w

set_option maxHeartbeats 1000000 in
-- Normalize the full stress numerator and the powers in the two error terms.
/-- Conversion of the true tensor law to a lower bound with an exactly
summable loss.  Here t is an odd separation, in lattice units. -/
theorem point_lower {t b i j k : ℕ} (ht : 0 < t) (F : SiteZ4 → ℝ)
    (hh : |normSq (shift t b i j k) ^ 4 * (-F (shift t b i j k)) -
      offLimit (shift t b i j k)| ≤ coeff .stress / 10000) :
    coeff .stress * (9999/10000) / (t : ℝ)^8 -
      coeff .stress / (t : ℝ)^10 * (12*sq b i+6*sq b j+6*sq b k) ≤
      F (shift t b i j k) := by
  let a := (t : ℝ)^2
  let s := sq b i
  let r := sq b i + sq b j + sq b k
  let c := coeff .stress
  let f := F (shift t b i j k)
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 ≤ s := sq_nonneg _
  have hr : s ≤ r := by unfold r s sq; nlinarith [sq_nonneg ((j : ℝ)-b), sq_nonneg ((k : ℝ)-b)]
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
  have h₁ : c*v - c/10000 ≤ (a+r)^4*f := by
    change |(a+r)^4 * (-f) - -(c*v)| ≤ c/10000 at hh
    linarith only [(abs_le.mp hh).2]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (a/(a+r))^4 by positivity)
  rw [← mul_assoc, div_pow, div_mul_cancel₀ _ (by positivity : (a+r)^4 ≠ 0)] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (tensor_loss ha hs hr) hc.le
  have h₄ := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (by positivity : 0 ≤ a/(a+r)) ((div_le_one hq).mpr (by linarith)) (n := 4))
    (show 0 ≤ c/10000 by positivity)
  have h₅ : c*(9999/10000) - c*((6*r+6*s)/a) ≤ a^4*f := by
    rw [div_pow] at h₃ h₄
    change c * _ ≤ c * (a^4/(a+r)^4 * v) at h₃
    linarith only [h₂, h₃, h₄]
  have h₆ : (12*sq b i+6*sq b j+6*sq b k) = 6*r+6*s := by unfold r s; ring
  rw [h₆]
  apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ)^8 by positivity)
  change (t : ℝ)^8 * (c * _ / _ - c / _ * _) ≤ _ * f
  dsimp [a] at h₅
  convert h₅ using 1
  · field_simp
  · ring

set_option maxHeartbeats 1000000 in
-- Clear the tenth-power denominator before polynomial comparison.
theorem box_budget {w t : ℕ} (hw : 0 < w) (ht : 254 * w ≤ t)
    {c : ℝ} (hc : 0 < c) :
    (99/100) * (c * (10001/10000) / (t : ℝ)^8) ≤
      c * (9999/10000) / (t : ℝ)^8 -
      c / (t : ℝ)^10 * (8 * (↑(8*w : ℕ) : ℝ) * (↑(8*w : ℕ) + (1 : ℝ))) := by
  have ha : 254 * (w : ℝ) ≤ t := by exact_mod_cast ht
  have hb : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hx : 0 < (t : ℝ) := by linarith
  have h := pow_le_pow_left₀ (by positivity) ha 2
  have hy : 0 ≤ (w : ℝ)^2 - w := by nlinarith
  push_cast
  field_simp
  nlinarith only [h, hy, sq_nonneg (w : ℝ)]

/-- A bound for the average at one fixed time including the lattice endpoints. -/
theorem one_time {w t : ℕ} (hw : 0 < w) (ht : 254 * w ≤ t)
    (F : SiteZ4 → ℝ)
    (h : ∀ x : SiteZ4, infNormZ4 x = t →
      |normSq x^4 * (-F x) - offLimit x| ≤ coeff .stress / 10000) :
    0 < F (ax t) ∧
    99/100 * F (ax t) ≤
    box (8*w) (fun a b c ↦ F (shift t (8*w) a b c)) := by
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
  refine ⟨pos_of_mul_pos_right ha (by positivity), ?_⟩
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 99/100)).trans
    ((box_budget hw ht hc).trans ?_)
  rw [← box_quadratic]
  refine box_mono ?_
  intro i hi j hj k hk
  exact point_lower hp F (h _ (shift_norm (by omega) hi hj hk))

def earlyOf (F : SiteZ4 → ℝ) (w : ℕ) :=
  (∑ i ∈ Finset.range w, F (ax (↑(254*w + 2*i+1 : ℕ)))) / w

def displacedOf (F : SiteZ4 → ℝ) (w : ℕ) :=
  (∑ i ∈ Finset.range w, box (8*w) (fun a b c ↦
    F (shift (254*w+2*i+1) (8*w) a b c))) / w

theorem stress_rows_of {w : ℕ} (hw : 0 < w) (F : SiteZ4 → ℝ)
    (hF : ∀ x : SiteZ4, 254*w ≤ infNormZ4 x → infNormZ4 x ≤ 256*w →
      |normSq x^4 * (-F x) - offLimit x| ≤ coeff .stress / 10000) :
    0 < earlyOf F w ∧ earlyOf F w - displacedOf F w ≤ (1/100) * earlyOf F w ∧
      2 * (earlyOf F w - displacedOf F w) < earlyOf F w / 48 := by
  have h (i : ℕ) (hi : i ∈ Finset.range w) :
      0 < F (ax (↑(254*w+2*i+1 : ℕ))) ∧
      99/100 * F (ax (↑(254*w+2*i+1 : ℕ))) ≤
      box (8*w) (fun a b c ↦ F (shift (254*w+2*i+1) (8*w) a b c)) := by
    have hi' := Finset.mem_range.mp hi
    refine one_time (t := 254*w+2*i+1) hw (by omega) F ?_
    intro x hx
    exact hF x (by omega) (by omega)
  have ha : 0 < earlyOf F w := by
    exact div_pos (Finset.sum_pos (fun i hi ↦ (h i hi).1) ⟨0, Finset.mem_range.mpr hw⟩)
      (by positivity)
  have hb' : 99/100 * earlyOf F w ≤ displacedOf F w := by
    unfold earlyOf displacedOf
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ (h i hi).2) (by positivity)
  exact ⟨ha, by linarith only [hb'], by linarith only [ha,hb']⟩

/-- The stress predictor has slack at the true threshold 1/96.
No bound on a momentum moment and no assumption of coldness occur. -/
theorem stress_box :
    ∃ T : ℕ, ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 0 < w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      ∀ z : Site4D (cube4 M), 0 < early β z w ∧
      early β z w - displaced β z w ≤ (1/100) * early β z w ∧
      2 * (early β z w - displaced β z w) < early β z w / 48 := by
  obtain ⟨T,hT⟩ := su2_offdiag_pair_law
    (show 0 < coeff .stress / 10000 from div_pos (coeff_pos _) (by norm_num))
  refine ⟨T, ?_⟩
  intro M m w _ β hM hm hw ht hs hb z
  refine stress_rows_of hw (signal .stress β z) ?_
  intro x hx hx'
  rw [signal_eq, neg_neg]
  exact hT hM hm ht hs hb z (by omega : 128*w ≤ infNormZ4 x) (by omega)

set_option maxHeartbeats 1000000 in
-- Evaluate the nine rational terms and the exponential remainder exactly.
/-- Sufficient signed *box* price, including a finite reference drift
of four millionths in log units and a trial error of 2⁻²⁹. -/
theorem signed_box_price {a ref trial : ℝ} (ha : 0 < a) (hr : 0 < ref)
    (href : Real.log ref ≤ Real.log (7834738182 / 10 ^ 12) + 4 / 10 ^ 6)
    (htrial : Real.log (a / ref) ≤ trial + 1 / 2 ^ 29)
    (hprice : trial ≤ 28483 / 100000) :
    a < 1/96 := by
  have he : Real.exp (284835/1000000) < (1329544/1000000 : ℝ) := by
    refine (Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 284835/1000000)
      (by norm_num) (show 0 < 9 by decide)).trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.log_div ha.ne' hr.ne'] at htrial
  have hh : Real.log a ≤ Real.log (7834738182/10^12) + 284835/1000000 := by
    linarith only [htrial, hprice, href]
  have hh' := Real.exp_le_exp.mpr hh
  rw [Real.exp_log ha, Real.exp_add, Real.exp_log (by norm_num)] at hh'
  exact hh'.trans_lt ((mul_lt_mul_of_pos_left he
    (by norm_num : (0 : ℝ) < 7834738182/10^12)).trans (by norm_num))

set_option maxHeartbeats 1000000 in
-- Normalize the products of both perturbed rows with their denominators.
/-- No lower bound on the *next* signal is needed to charge the cap error. -/
theorem cap_strip {u v x y e γ : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (he : 0 < e) (he' : e ≤ 1)
    (hx : |x - u| ≤ e * u / 1024) (hy : |y - v| ≤ e * u / 1024) :
    0 < x ∧ |256*γ*y/x - 256*γ*v/u| < e := by
  have hl : u * (3/4) ≤ x := by
    linarith only [(abs_le.mp hx).1, mul_le_mul_of_nonneg_right he' hu.le, hu]
  have hp := lt_of_lt_of_le (show 0 < u*(3/4) by positivity) hl
  have hb : |y*u-v*x| ≤ e*u^2/512 := by
    rw [show y*u-v*x = (y-v)*u-v*(x-u) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_right hy hu.le, mul_le_mul_of_nonneg_left hx hv,
      mul_le_mul_of_nonneg_right hvu (show 0 ≤ e*u/1024 by positivity)]
  refine ⟨hp, ?_⟩
  rw [div_sub_div _ _ hp.ne' hu.ne',
    show 256*γ*y*u - x*(256*γ*v) = (256*γ)*(y*u-v*x) by ring,
    abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 256*γ),
    abs_of_pos (mul_pos hp hu), div_lt_iff₀ (mul_pos hp hu)]
  linarith only [mul_le_mul_of_nonneg_left hb hg, mul_le_mul_of_nonneg_right hg'
    (show 0 ≤ e*u^2/512 by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ e*u by positivity), show 0 < e*u^2 by positivity]

end
end Aperanton.WilsonStressBoxAndRetention4D
