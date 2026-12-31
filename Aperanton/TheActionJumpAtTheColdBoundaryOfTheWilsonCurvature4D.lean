/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationOfTheFullSusceptibilityBeforeTheWilsonDerivative4D
import Aperanton.TheVolumeFloorInTheHalfBoxVarianceTest4D

/-!
# Action variation and the signed curvature at a cold Wilson coupling

Freeze the full-box coefficient before taking either derivative. Choose the
complex radius by the variation of the interacting half-box mean, including
the cost of the logarithmic coupling tilt. The variance floor supplies that
cost through the same mean increment.

On the four-direction clustering scale, excess curvature forces both a
large action variance and a warmer defect at the same displaced coupling.

Set a = A(b, 2N), T = 1 - log a, L = 5 + log(1 + T) and
R = a T² √L / 10¹⁰. Write J(r) for the increase of the mean action
on the shorter torus between b - r and b + r. For b ≥ 1/10 and
0 < a ≤ 1/40, `measured` bounds a log²(a) |Q + S²| by
10²⁸ exp(9) max(1, (1+b) J(R) R / (c T))² for a universal c > 0.

At N ≥ 8, (N⁴ a)² L ≤ T, a signed value above 10²⁸ exp(9)
forces a larger positive value on the same side at distance less
than R. The proof of `amplification` follows the slope through
[exp(T/4), 2 exp(T/4)] in the direction of the excursion. Before
the defect reaches exp(-T/2) the weighted curvature exceeds exp(T/2)
outside the starting range. The excursion can be stopped at the first
crossing of 1/80. The theorem `on_failure` uses this fact at each
sufficiently late doubling.
-/

namespace Aperanton.WilsonBoundaryHeat

open Set Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.WilsonEndDisc (centred height spread)
open Aperanton.WilsonFrozen (frozen short entire_frozen entire_short second_frozen)
open Aperanton.WilsonInterior (loss)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.ZeroFreeAlone (norm_complexPartition_le)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open private entire_centred centred_disk growth from
  Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open private energy rate changeRate from Aperanton.SignedCurvatureAtVanishingWilsonDefectAndSlope4D
open private slope_local from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D
open private second from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D
open private spread_bound from Aperanton.RecoveryOfTheNegativeWilsonSlopeAndHalfBoxVariance4D
open private short_deriv relative_deriv split rel_bound on_disk from
  Aperanton.CancellationOfTheFullSusceptibilityBeforeTheWilsonDerivative4D

noncomputable section
set_option autoImplicit false

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "Z" => wilsonPartition4D G χ
variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t (2 * N)
local notation "μ" => fun t : ℝ ↦ ymExpect4D G χ t H (Klitys.plaqSum χ)
local notation "V" => fun t : ℝ ↦ Klitys.actionVariance χ t H
local notation "D" => fun b : ℝ ↦ centred N b (m b)
local notation "W" => fun b a : ℝ ↦ factor a * |weightedShift N b + slope N b ^ 2|

/-- Length in coupling units determined by the central value alone. -/
def reach (a : ℝ) := a * height a ^ 2 * Real.sqrt (loss (height a)) / 10 ^ 10

/-- Increment of the unnormalized mean action on the shorter torus. -/
def jump (b r : ℝ) := μ (b + r) - μ (b - r)

private theorem short_bound {b P r : ℝ} (hP : 0 < P) (hs : spread N b r ≤ P)
    (z : ℂ) (hz : ‖z - (b : ℂ)‖ ≤ r) :
    ‖short N b z‖ ≤ Z b H ^ 2 * Real.exp (P * ‖z - (b : ℂ)‖) := by
  have hx : |z.re - b| ≤ ‖z - (b : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (z - (b : ℂ))
  have hg := growth N (show |z.re - b| ≤ r from hx.trans hz)
  have hZ := norm_complexPartition_le G (s := χ) H z
  rw [short, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.ofReal_re, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
    (Real.exp_pos _).le).trans (hg.trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul hs hx (abs_nonneg _) hP.le)) (sq_nonneg _)

private theorem dynamic_disk {b a P : ℝ} (hb : 0 < b) (hP : 0 < P)
    (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hr : 4 * (height a / P) < b)
    (hsd : spread N b (4 * (height a / P)) * (4 * (height a / P)) ≤ height a)
    (hLr : 10000 * (N : ℝ) ^ 4 * (height a / P) ^ 2 ≤ b * height a) :
    ‖iteratedDeriv 2 (frozen N b) (b : ℂ)‖ ≤
      64 * Z b H ^ 2 * a * Real.exp 9 * (256 * P) ^ 2 * loss (height a) := by
  let T := height a
  have ht : 1 ≤ T := by
    unfold T height
    linarith only [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]
  have he' : Real.exp (-T) ≤ a := by
    rw [← Real.le_log_iff_exp_le ha]
    unfold T height
    linarith
  have hT := zero_lt_one.trans_le ht
  have hm := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  obtain ⟨L,hL,hL',hc⟩ := WilsonExterior.all_tilts N hb
  have hq : L * (T / P) ^ 2 ≤ b * T :=
    (mul_le_mul_of_nonneg_right hL' (sq_nonneg _)).trans hLr
  have hd := centred_disk N hr hsd
  have hs := short_bound N (b := b) hP (r := 4 * (T / P)) (by
    apply le_of_mul_le_mul_right _ (show 0 < 4 * (T / P) by positivity)
    rw [mul_left_comm P,mul_div_cancel₀ _ hP.ne']
    exact hsd.trans (by change T ≤ 4 * T; linarith))
  refine second (P := 256 * P) (M := 64 * Z b H ^ 2) (by positivity) (by positivity)
    ha ht he' (entire_frozen N b)
    (on_disk N hP ht he ha hu hd hs) ?_
  intro x hx
  have hr₁ := relative_deriv N hb hP ha ht he he' hL hr.le hq hd hc hx
  have hr₂ := short_deriv N hP ht hs hx
  have heq : deriv (frozen N b) x =
      (Real.exp a : ℂ) * deriv (D b) x - ((Real.exp a : ℂ) - 1) * deriv (short N b) x := by
    rw [split N he]
    exact ((((entire_centred N b (m b) x).hasDerivAt.const_mul (Real.exp a : ℂ))).sub
      ((entire_short N b x).hasDerivAt.const_mul ((Real.exp a : ℂ) - 1))).deriv
  rw [heq]
  let u := P * Z b H ^ 2 * Real.exp (16 * P * |x - b|)
  refine (rel_bound (u := u) ha hu (by unfold u; positivity)
    (hr₁.trans_eq (by unfold u; ring)) (hr₂.trans_eq (by unfold u; ring))).trans ?_
  unfold u
  have hh := Real.exp_le_exp.mpr
    (show 16 * P * |x - b| ≤ 256 * P * |x - b| from
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity))
  ring


private theorem size {a : ℝ} (ha : 0 < a) (ht : 1 ≤ height a) :
    0 < reach a ∧ reach a < 1 / 10 := by
  let T := height a
  have hp : 0 < T := zero_lt_one.trans_le ht
  have h1 : 1 ≤ 1 + T := by linarith
  have hl : 0 < loss T := by unfold loss; linarith [Real.log_nonneg h1]
  have hl' : Real.sqrt (loss T) ≤ 3 * T := by
    rw [Real.sqrt_le_iff]
    unfold loss
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + T by positivity)
    exact ⟨by positivity,by nlinarith [show 1 ≤ T from ht]⟩
  have h := Real.pow_div_factorial_le_exp _ hp.le 3
  rw [show Real.exp T = Real.exp 1 / a by
    rw [show T = 1 - Real.log a from rfl,Real.exp_sub,Real.exp_log ha]] at h
  norm_num at h
  change 0 < a * T ^ 2 * Real.sqrt (loss T) / 10 ^ 10 ∧
    a * T ^ 2 * Real.sqrt (loss T) / 10 ^ 10 < 1 / 10
  exact ⟨by positivity,by linarith only [(le_div_iff₀ ha).mp h, Real.exp_one_lt_three,
    mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ a * T ^ 2)]⟩

/-- Numerical constant in the estimate at a measured radius. -/
def charge := 10 ^ 28 * Real.exp 9

private theorem ht_pos {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 40) : 1 ≤ height a := by
  unfold height
  linarith only [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]

set_option maxHeartbeats 1200000 in
-- The radius and the normalized second derivative are expanded in one identity.
/-- Choose the disk before estimating the two separate traces. -/
theorem at_radius {a b s : ℝ} (hb : 0 < b) (he : A b (2 * N) = a)
    (ha : 0 < a) (hu : a ≤ 1 / 40) (hs : 0 < s) (hsb : s < b)
    (hc : 4 * jump N b s * s ≤ height a)
    (hl : 10000 * (N : ℝ) ^ 4 * s ^ 2 ≤ b * height a) :
    W b a * s ^ 2 ≤ charge * reach a ^ 2 := by
  let T := height a
  let P := 4 * T / s
  have ht : 1 ≤ T := ht_pos ha hu
  have hp := zero_lt_one.trans_le ht
  have hP : 0 < P := by unfold P; positivity
  have hr : 4 * (height a / P) = s := by change 4 * (T / P) = s; unfold P; field_simp
  have hsd : spread N b s * s ≤ height a := by
    have h := mul_le_mul_of_nonneg_right (spread_bound N hs hsb.le) hs.le
    rw [add_mul,div_mul_cancel₀ _ hs.ne',he] at h
    unfold jump at hc
    linarith only [h,hc,hu,ht_pos ha hu]
  have hq : 10000 * (N : ℝ) ^ 4 * (height a / P) ^ 2 ≤ b * height a := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (zero_le_one.trans (ht_pos ha hu)) hP.le)
      (show height a / P ≤ s by linarith only [hr,hs]) 2) (by positivity)) hl
  have hh := (Complex.abs_re_le_norm _).trans (dynamic_disk N hb hP he ha hu
    (by rwa [hr]) (by rwa [hr]) hq)
  rw [second_frozen N hb,abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  have hZ := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  have h₁ : |weightedShift N b + slope N b ^ 2| ≤
      64 * a * Real.exp 9 * (256 * P) ^ 2 * loss T := by
    apply le_of_mul_le_mul_left _ hZ
    exact hh.trans_eq (by unfold T; ring)
  have hL : 0 ≤ loss T := by
    unfold loss
    linarith only [Real.log_nonneg (show 1 ≤ 1 + T by linarith)]
  have hf : factor a ≤ a * T ^ 2 := by
    unfold factor T height
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith only [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hf h₁ (abs_nonneg _) (by positivity))
    (sq_nonneg s)).trans ?_
  change _ ≤ charge * (a * T ^ 2 * Real.sqrt (loss T) / 10 ^ 10) ^ 2
  rw [div_pow,mul_pow (a * T ^ 2),Real.sq_sqrt hL]
  have hps : P * s = 4 * T := div_mul_cancel₀ _ hs.ne'
  calc
    _ = (64 * 256 ^ 2 * 16 : ℝ) * (a ^ 2 * T ^ 4 * Real.exp 9 * loss T) := by
      linear_combination (64 * 256 ^ 2 * a ^ 2 * T ^ 2 * Real.exp 9 * loss T *
        (P*s + 4*T)) * hps
    _ ≤ _ := by
      unfold charge
      linarith only [show 0 ≤ a ^ 2 * T ^ 4 * Real.exp 9 * loss T by positivity]

private theorem jump_eq {b s : ℝ} (hs : 0 < s) :
    ∃ x ∈ Ioo (b - s) (b + s), jump N b s = 2 * s * V x := by
  have hc := su2GaugeCarrier.continuous_wilsonPlaq
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope μ V
    (show b - s < b + s by linarith)
    (fun t _ ↦ (Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H).continuousAt.continuousWithinAt)
    (fun t _ ↦ Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H)
  rw [eq_div_iff (by linarith : b + s - (b - s) ≠ 0)] at he
  exact ⟨x,hx,by unfold jump; linarith only [he]⟩

/-- The Wilson variance floor absorbs the cost of the tilt into the
measured action increment. The coefficient is independent of side,
coupling, defect and radius. -/
theorem action :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ {a b s : ℝ}, 1 / 10 ≤ b →
      A b (2 * n) = a → 0 < a → a ≤ 1 / 40 → 0 < s → s < b →
      (1 + b) * jump n b s * s ≤ c * height a →
      factor a * |weightedShift n b + slope n b ^ 2| * s ^ 2 ≤ charge * reach a ^ 2 := by
  obtain ⟨d,hd,hf⟩ := WilsonVarianceBulk.floor_all
  refine ⟨min (1 / 4) (d / 10 ^ 6),by positivity,?_⟩
  intro n _ a b s hb he ha hu hs hsb h
  have hp : 0 < b := by linarith
  have ht := zero_lt_one.trans_le (ht_pos ha hu)
  have hj : 0 ≤ jump n b s := sub_nonneg.mpr
    (Klitys.ymExpect4D_plaqSum_mono su2GaugeCarrier.continuous_wilsonPlaq
      (by linarith : b - s ≤ b + s) _)
  refine at_radius n hp he ha hu hs hsb ?_ ?_
  · linarith only [h,mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) (d / 10 ^ 6)) ht.le,
      mul_nonneg (mul_nonneg hp.le hj) hs.le]
  obtain ⟨x,hx,hj'⟩ := jump_eq n (b := b) hs
  have hv : 0 ≤ WilsonVarianceBulk.variance n x := by
    rw [hj'] at hj
    exact nonneg_of_mul_nonneg_right hj (by positivity : 0 < 2 * s)
  have hc := (hf n x (by linarith only [hsb,hx.1])).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by linarith only [hsb,hx.1] : 0 ≤ 1 + x)
      (by linarith only [hsb,hx.2] : 1 + x ≤ 2 * (1 + b)) 2) hv)
  have hv' : d * (n : ℝ) ^ 4 * s ^ 2 ≤
      2 * (1 + b) * ((1 + b) * jump n b s * s) := by
    rw [hj']
    unfold WilsonVarianceBulk.variance at hc
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg s)).trans_eq (by ring)
  have hx' := hv'.trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)) (by positivity))
  apply le_of_mul_le_mul_left _ hd
  linarith only [hx',mul_le_mul_of_nonneg_right hb (mul_pos hd ht).le,
    mul_nonneg (mul_pos hd ht).le hp.le]

/-- Bound in terms of two real half-box action readings at displacements
depending only on the defect. No power of the side occurs in the estimate. -/
theorem measured :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ {a b : ℝ}, 1 / 10 ≤ b →
      A b (2 * n) = a → 0 < a → a ≤ 1 / 40 →
      factor a * |weightedShift n b + slope n b ^ 2| ≤
        charge * (max 1 ((1 + b) * jump n b (reach a) * reach a / (c * height a))) ^ 2 := by
  obtain ⟨c,hc,h⟩ := action
  refine ⟨c,hc,?_⟩
  intro n _ a b hb he ha hu
  let r := reach a
  let u := max 1 ((1 + b) * jump n b r * r / (c * height a))
  have ht := ht_pos ha hu
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨hr,hrb⟩ := size ha ht
  have h1 : 1 ≤ u := le_max_left _ _
  have hp := zero_lt_one.trans_le h1
  have hs : 0 < r / u := div_pos hr hp
  have hsr : r / u ≤ r := div_le_self hr.le h1
  have hinc : jump n b (r / u) ≤ jump n b r := by
    unfold jump
    exact sub_le_sub
      (Klitys.ymExpect4D_plaqSum_mono su2GaugeCarrier.continuous_wilsonPlaq
        (show b + r / u ≤ b + r by linarith) _)
      (Klitys.ymExpect4D_plaqSum_mono su2GaugeCarrier.continuous_wilsonPlaq
        (sub_le_sub_left hsr _) _)
  have hj : (1 + b) * jump n b (r / u) * (r / u) ≤ c * height a := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc
      (by linarith only [hb] : 0 ≤ 1 + b)) hr.le).trans ?_
    rw [mul_comm (c * height a)]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hh := h n hb he ha hu hs (hsr.trans_lt (hrb.trans_le hb)) hj
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  exact hh.trans_eq (by change charge * r ^ 2 * u ^ 2 = charge * u ^ 2 * r ^ 2; ring)

/-- Wilson clustering at the displaced coupling. Only the defect at x
enters the four exponential sums. -/
private theorem cluster {x T : ℝ} (hx0 : 0 < x) (ht : 8 ≤ T) (hn : T ≤ N)
    (hs : A x (2 * N) ≤ Real.exp (-(T / 2))) :
    8 * V x * T ^ 4 ≤ 10 ^ 20 * (N : ℝ) ^ 8 := by
  have h8 : 8 ≤ N := by exact_mod_cast (show (8 : ℝ) ≤ N by linarith)
  have hp : 0 < (N : ℝ) := by linarith
  have hT : 0 < T := by linarith
  have h40 : Real.exp (-(T / 2)) ≤ 1 / 40 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hh := Real.exp_le_exp.mpr (show (4 : ℝ) ≤ T / 2 by linarith)
    rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num,Real.exp_nat_mul] at hh
    have h2 : (13 : ℝ) / 5 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact le_trans (by norm_num : (40:ℝ) ≤ (13/5 : ℝ) ^ 4)
      ((pow_le_pow_left₀ (by norm_num) h2 4).trans hh)
  let u := T / (64 * N)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 / 8 := (div_le_iff₀ (by positivity : 0 < (64:ℝ)*N)).mpr (by linarith)
  have he : Real.exp (A x (2 * N)) - 1 ≤ Real.exp (-8 * (↑(2 * N) : ℝ) * u) := by
    have hc := OneColdBoxClusteringRate4D.exp_sub_one_le_two_mul
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg x (2 * N)) (hs.trans h40)
    have h2 : 2 ≤ Real.exp (T / 4) := by linarith only [ht,Real.add_one_le_exp (T / 4)]
    refine hc.trans ((mul_le_mul h2 hs
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    unfold u
    push_cast
    field_simp
    ring
  have hv : V x ≤ 1000000000 * (N : ℝ) ^ 4 * (4 / u) ^ 4 :=
    WilsonVarianceCluster.half N h8 hx0 hu hu' he
  have h2 := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ T ^ 4)
  rw [mul_assoc, ← mul_pow,show 4 / u * T = 256 * (N : ℝ) by
    unfold u
    field_simp
    ring] at h2
  linarith only [h2,show 0 ≤ (N : ℝ) ^ 8 by positivity]

/-- Squared radius in terms of the defect. -/
private theorem reach_sq {a : ℝ} (ht : 1 ≤ height a) :
    10 ^ 20 * reach a ^ 2 = a ^ 2 * height a ^ 4 * loss (height a) := by
  have h : 0 ≤ loss (height a) := by
    unfold loss
    linarith [Real.log_nonneg (show 1 ≤ 1 + height a by linarith)]
  unfold reach
  rw [div_pow,mul_pow,Real.sq_sqrt h]
  ring

/-- Excess above the numerical constant forces the jump of the mean
action, a point realizing its average susceptibility, and a defect above
exp(-T/2) at that very point. -/
theorem escape {b a : ℝ} (hb : 1 / 10 ≤ b)
    (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (ht : 8 ≤ height a) (hn : height a ≤ N)
    (hd : ((N : ℝ) ^ 4 * a) ^ 2 * loss (height a) ≤ height a)
    (hw : charge < W b a) :
    4 * jump N b (reach a) * reach a > height a ∧
      ∃ x ∈ Ioo (b - reach a) (b + reach a),
        jump N b (reach a) = 2 * reach a * V x ∧
        height a < 8 * V x * reach a ^ 2 ∧
        Real.exp (-(height a / 2)) < A x (2 * N) := by
  let T := height a
  let r := reach a
  have hT : 0 < T := by unfold T; linarith
  have hN : 0 < (N : ℝ) := hT.trans_le hn
  obtain ⟨hr,hrb⟩ := size ha (ht_pos ha hu)
  have hnr : 10 ^ 20 * (N : ℝ) ^ 8 * r ^ 2 ≤ T ^ 5 := by
    calc
      _ = (N : ℝ) ^ 8 * (10 ^ 20 * r ^ 2) := by ring
      _ = ((N : ℝ) ^ 4 * a) ^ 2 * loss T * T ^ 4 := by
        rw [show 10 ^ 20 * r ^ 2 = _ from reach_sq (ht_pos ha hu)]
        unfold T
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hd (pow_nonneg hT.le 4)).trans_eq (by unfold T; ring)
  have hj : height a < 4 * jump N b r * r := by
    by_contra! h
    have hl : 10000 * (N : ℝ) ^ 4 * r ^ 2 ≤ b * T := by
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hn 4) hT.le
      apply le_of_mul_le_mul_right _ (pow_pos hN 4)
      linarith only [hnr,h1,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ T * (N : ℝ) ^ 4),
        show 0 ≤ T * (N : ℝ) ^ 4 by positivity]
    exact (mul_lt_mul_of_pos_right hw (pow_pos hr 2)).not_ge
      (at_radius N (by linarith) he ha hu hr (hrb.trans_le hb) h hl)
  obtain ⟨x,hx,hx'⟩ := jump_eq N (b := b) hr
  have hv : T < 8 * V x * r ^ 2 := by
    change height a < 4 * jump N b (reach a) * reach a at hj
    rw [hx'] at hj
    unfold T r
    linarith only [hj]
  refine ⟨hj,x,hx,hx',hv,?_⟩
  by_contra! h
  have hpos : 0 < x := by linarith only [hb,hrb,hx.1]
  have hc := cluster N hpos ht hn h
  have hv' := mul_lt_mul_of_pos_right hv (pow_pos hT 4)
  change 8 * V x * T ^ 4 ≤ _ at hc
  linarith only [hv',mul_le_mul_of_nonneg_right hc (sq_nonneg r),hnr]

open Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D (slope_cont)
local notation "Y" => fun t : ℝ ↦ A t (2 * N)
local notation "S" => slope N

/-- A passage along either direction on the coupling axis. At a point
of large oriented derivative the defect is strictly positive. -/
private theorem passage {f g : ℝ → ℝ} {d p δ : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hf : ∀ t ∈ Icc 0 d, HasDerivAt f (g t) t)
    (hg : Continuous g) (h0 : g 0 < p) (ha : f 0 < δ / 2) (he : δ < f d)
    (hlen : 2 * p * d < δ / 2) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r < d ∧ g l = p ∧ g r = 2 * p ∧
      ∀ t ∈ Icc l r, p ≤ g t ∧ g t ≤ 2 * p ∧ f t < δ := by
  have hcont : ContinuousOn f (Icc 0 d) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f g hd hcont
    (fun t ht ↦ hf t (Ioo_subset_Icc_self ht))
  have hq : 2 * p ≤ g v := by
    rw [hv',sub_zero,le_div_iff₀ hd]
    linarith only [ha,he,hlen]
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hv.1.le hg.continuousOn
    (show 2 * p ∈ Icc (g 0) (g v) from ⟨by linarith,hq⟩)
  obtain ⟨r,⟨hr,hr'⟩,hfirst⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hg continuous_const)).exists_isLeast
      (show (Icc 0 v ∩ {z | g z = 2 * p}).Nonempty from ⟨u,hu,hu'⟩)
  change g r = 2 * p at hr'
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hr.1 hg.continuousOn
    (show p ∈ Icc (g 0) (g r) from ⟨h0.le,by linarith⟩)
  obtain ⟨l,⟨hl,hl'⟩,hlast⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hg continuous_const)).exists_isGreatest
      (show (Icc 0 r ∩ {z | g z = p}).Nonempty from ⟨w,hw,hw'⟩)
  change g l = p at hl'
  have hlr : l < r := hl.2.lt_of_ne (by rintro rfl; linarith)
  have hrd := hr.2.trans_lt hv.2
  refine ⟨l,r,hl.1,hlr,hrd,hl',hr',?_⟩
  intro t ht
  have htp := hl.1.trans ht.1
  constructor
  · by_contra! h
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht.2 hg.continuousOn
      (show p ∈ Icc (g t) (g r) from ⟨h.le,by linarith⟩)
    have hzt := (hlast ⟨⟨htp.trans hz.1,hz.2⟩,hz'⟩).trans ht.1
    rw [hz.1.antisymm hzt,hz'] at h
    exact lt_irrefl _ h
  constructor
  · by_contra! h
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc htp hg.continuousOn
      (show 2 * p ∈ Icc (g 0) (g t) from ⟨by linarith,h.le⟩)
    have hry := hfirst ⟨⟨hy.1,hy.2.trans (ht.2.trans hr.2)⟩,hy'⟩
    have heq := (ht.2.trans hry).antisymm hy.2
    rw [heq,hy'] at h
    exact lt_irrefl _ h
  have htd := ht.2.trans hrd.le
  rcases htp.eq_or_lt with h|h
  · rw [← h]
    linarith only [ha,hlen,mul_pos hp hd]
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g h
    (hcont.mono (Icc_subset_Icc_right htd))
    (fun y hy ↦ hf y ⟨hy.1.le,hy.2.le.trans htd⟩)
  have hzq : g z ≤ 2 * p := by
    by_contra! h'
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hz.1.le hg.continuousOn
      (show 2 * p ∈ Icc (g 0) (g z) from ⟨by linarith,h'.le⟩)
    have hry := hfirst ⟨⟨hy.1,hy.2.trans (hz.2.le.trans (ht.2.trans hr.2))⟩,hy'⟩
    exact (hy.2.trans_lt hz.2).not_ge (ht.2.trans hry)
  rw [hz',sub_zero,div_le_iff₀ h] at hzq
  linarith only [ha,hzq,hlen,mul_le_mul_of_nonneg_left htd (by positivity : 0 ≤ 2 * p)]

set_option maxHeartbeats 1100000 in
-- Keep the orientation of the path in the differentiation of the energy.
/-- A fast excursion in either direction forces a positive signed
curvature in the indicated band of absolute slopes. -/
private theorem directed {b x δ p : ℝ} (hb : 0 < b) (hx : 0 < x) (hp : 0 < p)
    (hs : |S b| < p) (ha : Y b < δ / 2) (he : δ < Y x)
    (hd : 2 * p * |x - b| < δ / 2) (hδ : δ ≤ Real.exp (-1)) :
    ∃ t : ℝ, t < max b x ∧ |t - b| < |x - b| ∧ |S t| ∈ Icc p (2 * p) ∧ Y t ∈ Ioo (0 : ℝ) δ ∧
      p ^ 2 < factor (Y t) * weightedShift N t := by
  let d := |x - b|
  let e : ℝ := if b ≤ x then 1 else -1
  let z := fun t : ℝ ↦ b + t * e
  let g := fun t : ℝ ↦ S (z t) * e
  have he0 : |e| = 1 := by unfold e; split <;> norm_num
  have hz0 : z 0 = b := by simp [z]
  have hzd : z d = x := by
    unfold z d e
    split
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-b)]; ring
    · rw [abs_of_nonpos (by linarith : x-b ≤ 0)]; ring
  have hg (t : ℝ) : |g t| = |S (z t)| := by unfold g; rw [abs_mul,he0,mul_one]
  have hpos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (by
    intro h
    rw [h] at he
    have h₀ : 0 ≤ Y b := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
    linarith only [ha,he,h₀]))
  have hz (t : ℝ) (ht : t ∈ Icc 0 d) : 0 < z t := by
    unfold z at hzd ⊢
    rcases le_total 0 e with h|h
    · exact add_pos_of_pos_of_nonneg hb (mul_nonneg ht.1 h)
    linarith only [mul_le_mul_of_nonpos_right ht.2 h,hzd,hx]
  have dz (t : ℝ) : HasDerivAt z e t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const e).const_add b
  have df (t : ℝ) (ht : t ∈ Icc 0 d) : HasDerivAt (Y ∘ z) (g t) t :=
    (show HasDerivAt Y (S (z t)) (z t) from
      Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq (hz t ht)
        (NeZero.pos (2 * N))).comp t (dz t)
  have gc : Continuous g := ((slope_cont N).comp
    (show Continuous z by unfold z; fun_prop)).mul continuous_const
  obtain ⟨l,r,hl,hlr,hr,hl',hr',hband⟩ := passage (δ := δ) hpos hp df gc
    ((le_abs_self _).trans_lt (by rw [hg,hz0]; exact hs))
    (by simpa only [Function.comp_apply,hz0] using ha)
    (by simpa only [Function.comp_apply,hzd] using he) hd
  have hdt : δ < 1 := hδ.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpp (t : ℝ) (ht : t ∈ Icc l r) : 0 < Y (z t) := by
    have hS : 0 < |S (z t)| := by
      rw [← hg]
      exact (hp.trans_le (hband t ht).1).trans_le (le_abs_self _)
    have hpz := hz t ⟨hl.trans ht.1,ht.2.trans hr.le⟩
    have ht' := (WiderColdInterval.wilson_slope_and_sqrt su2GaugeCarrier
      (NeZero.pos (2 * N))).1 (z t) hpz.le
    refine (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _).lt_of_ne fun h ↦ ?_
    rw [← h,Real.sqrt_zero,mul_zero] at ht'
    exact hS.not_ge ht'
  let C := p ^ 2
  have hder (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivAt (energy N C ∘ z) (changeRate N C (z t) * e) t :=
    (rate N C (hz t ⟨hl.trans ht.1,ht.2.trans hr.le⟩) (hpp t ht)
      ((hband t ht).2.2.trans hdt)).comp t (dz t)
  have hgrow : energy N C (z l) < energy N C (z r) := by
    have h₁ := hpp l ⟨le_rfl,hlr.le⟩
    have h₂ := hpp r ⟨hlr.le,le_rfl⟩
    have hlog : 1 < -Real.log (Y (z r)) := by
      have hh : Y (z r) < δ := (hband r ⟨hlr.le,le_rfl⟩).2.2
      linarith only [(Real.log_lt_iff_lt_exp h₂).mpr (hh.trans_le hδ)]
    have hlog' := Real.log_neg h₁ ((hband l ⟨le_rfl,hlr.le⟩).2.2.trans hdt)
    have he₁ : S (z l) ^ 2 = p ^ 2 := by rw [← sq_abs,← hg,hl',sq_abs]
    have he₂ : S (z r) ^ 2 = (2 * p) ^ 2 := by rw [← sq_abs,← hg,hr',sq_abs]
    have hc : 0 < C := pow_pos hp 2
    have hfrac : 2 * C / (-Real.log (Y (z r))) ≤ 2 * C :=
      div_le_self (by positivity) hlog.le
    unfold energy
    change S (z l) ^ 2 - 2 * C / (-Real.log (Y (z l))) < S (z r) ^ 2 - 2 * C / (-Real.log (Y (z r)))
    have hp' := div_pos (mul_pos two_pos hc) (neg_pos.mpr hlog')
    unfold C at *
    linarith only [he₁,he₂,hfrac,hp',hc]
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (energy N C ∘ z)
    (fun u ↦ changeRate N C (z u) * e) hlr
    (fun u hu ↦ (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hder u (Ioo_subset_Icc_self hu))
  have ht₀ := Ioo_subset_Icc_self ht
  have ht₁ := hp.trans_le (hband t ht₀).1
  have ht₂ : Y (z t) < δ := (hband t ht₀).2.2
  have hgp : 0 < changeRate N C (z t) * e :=
    ht'.symm ▸ div_pos (sub_pos.mpr hgrow) (sub_pos.mpr hlr)
  have hgq := (hband t ht₀).2.1
  refine ⟨z t,?_,?_,?_,⟨hpp t ht₀,ht₂⟩,?_⟩
  · unfold z at hzd ⊢
    unfold e at hzd ⊢
    by_cases h : b ≤ x
    · rw [ite_eq_left h] at hzd ⊢
      exact lt_of_lt_of_le (by linarith only [ht.2,hr,hzd]) (le_max_right _ _)
    · rw [ite_eq_right h]
      exact lt_of_lt_of_le (by linarith only [hl,ht.1]) (le_max_left _ _)
  · change |b + t * e - b| < d
    rw [add_sub_cancel_left,abs_mul,he0,mul_one,abs_of_nonneg (hl.trans ht.1.le)]
    exact ht.2.trans hr
  · rw [← hg,abs_of_pos ht₁]
    exact ⟨(hband t ht₀).1,hgq⟩
  · have hgp' : 0 < 2 * g t * (weightedShift N (z t) - C / factor (Y (z t))) := by
      unfold g
      unfold changeRate at hgp
      convert hgp using 1
      ring
    rw [mul_comm,← div_lt_iff₀ (WilsonSmallSlope.factor_pos (hpp t ht₀) (ht₂.trans hdt))]
    exact sub_pos.mp (pos_of_mul_pos_right hgp' (mul_pos two_pos ht₁).le)

open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D
open private high from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

private theorem price {T : ℝ} (ht : 512 ≤ T) :
    10 ^ 14 * T ^ 3 < Real.exp (T / 4) := by
  have hp : 0 < T := by linarith
  have h1 : (2 : ℝ) ^ 64 ≤ Real.exp (T / 8) := by
    have h := Real.exp_le_exp.mpr (show (64 : ℝ) ≤ T / 8 by linarith)
    rw [show (64 : ℝ) = ↑(64 : ℕ) * 1 by norm_num,Real.exp_nat_mul] at h
    exact (pow_le_pow_left₀ (by norm_num)
      (show (2:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 64).trans h
  have h2 := Real.pow_div_factorial_le_exp (T / 8) (by positivity) 3
  norm_num at h2
  have hh := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show T / 8 + T / 8 = T / 4 by ring] at hh
  linarith only [hh,pow_pos hp 3]

private theorem lengths {a : ℝ} (ha : 0 < a) (ht : 512 ≤ height a) :
    let T := height a
    let p := Real.exp (T / 4)
    let δ := Real.exp (-(T / 2))
    a < δ / 2 ∧ 2 * p * reach a < δ / 2 := by
  intro T p δ
  have hT : 512 ≤ T := ht
  have hp : 0 < T := by linarith
  have ha0 : a < δ / 2 := by
    rw [lt_div_iff₀ two_pos]
    apply (Real.log_lt_iff_lt_exp (by positivity)).mp
    rw [Real.log_mul ha.ne' two_pos.ne']
    change Real.log a + Real.log 2 < -(height a / 2)
    unfold height at ht ⊢
    linarith only [ht,Real.log_le_sub_one_of_pos two_pos]
  refine ⟨ha0,?_⟩
  have hl : Real.sqrt (loss T) ≤ 3 * T := by
    rw [Real.sqrt_le_iff]
    unfold loss
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + T by positivity)
    exact ⟨by positivity,by nlinarith [show 1 ≤ T by linarith]⟩
  have hpd : p ^ 2 * δ = 1 := by
    unfold p δ
    rw [sq,← Real.exp_add,← Real.exp_add,show T / 4 + T / 4 + -(T / 2) = 0 by ring,Real.exp_zero]
  have hap : a * p ^ 4 < 3 := by
    unfold p
    rw [← Real.exp_nat_mul,show ↑(4:ℕ) * (T / 4) = T by push_cast; ring]
    change a * Real.exp (1 - Real.log a) < 3
    rw [Real.exp_sub,Real.exp_log ha,mul_div_cancel₀ _ ha.ne']
    exact Real.exp_one_lt_three
  have hpp : 0 < p := Real.exp_pos _
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hpp.le 3)
  change 2 * p * (a * T ^ 2 * Real.sqrt (loss T) / 10 ^ 10) * p ^ 3 < δ / 2 * p ^ 3
  have hh : 10 ^ 14 * T ^ 3 < p := price hT
  linarith only [hh,mul_lt_mul_of_pos_right hap (pow_pos hp 3),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ a * T ^ 2 * p ^ 4 by positivity),
    congrArg (fun u : ℝ ↦ u * p) hpd,pow_pos hp 3]

private theorem central {a b : ℝ} (hN : 8 ≤ N) (hb : 1 / 10 ≤ b)
    (he : A b (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hd : ((N : ℝ) ^ 4 * a) ^ 2 * loss (height a) ≤ height a) :
    factor a * weightedShift N b ≤ max (10 ^ 24) (3200153600 * height a ^ 3) ∧
      (height a ≤ N → |S b| ≤ 61440 * height a) := by
  have ht := ht_pos ha hu
  have hp := zero_lt_one.trans_le ht
  have hL : 1 ≤ loss (height a) := by
    unfold loss
    linarith only [Real.log_nonneg (show 1 ≤ 1 + height a by linarith)]
  have hx := (le_mul_of_one_le_right (sq_nonneg _) hL).trans hd
  constructor
  · refine (WilsonCurvature.signed N hN hb he ha hu).trans (max_le_max ?_ ?_)
    · exact mul_le_of_le_one_right (by norm_num) (weight_le ha (by linarith))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [mul_pow]
    have h₂ : Real.log a ^ 2 ≤ height a ^ 2 := by
      unfold height
      nlinarith [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]
    exact (mul_le_mul hx h₂ (sq_nonneg _) hp.le).trans_eq (by ring)
  intro hn
  have h₁ := slope_local N (x := b) (by linarith) ha hn le_rfl (by linarith)
    (by rw [he]; linarith only [Real.add_one_le_exp (-a)])
  have h₂ : (N : ℝ) ^ 4 * a ≤ height a := by
    apply (pow_le_pow_iff_left₀ (by positivity) hp.le (by decide : 2 ≠ 0)).mp
    exact hx.trans (by nlinarith)
  linarith only [h₁,h₂]

private theorem warmer {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hT : 512 ≤ height a) (hn : height a ≤ N)
    (hd : ((N : ℝ) ^ 4 * a) ^ 2 * loss (height a) ≤ height a)
    (hy : Y t ∈ Ioo (0 : ℝ) (Real.exp (-(height a / 2))))
    (hs : Real.exp (height a / 4) ≤ |S t|) :
    a < Y t ∧ height a < (N : ℝ) ^ 4 * Y t ∧ Y t ≤ 1 / 40 ∧
      height (Y t) < ((N : ℝ) ^ 4 * Y t) ^ 2 * loss (height (Y t)) := by
  let T := height a
  have hp : 512 ≤ T := hT
  have hp' : 1 ≤ T := by linarith
  have hy' : Y t ≤ 1 / 40 := by
    refine hy.2.le.trans ?_
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hT,Real.add_one_le_exp (height a / 2)]
  have hl (u : ℝ) (h : 1 ≤ u) : 1 ≤ loss u := by
    unfold loss
    linarith [Real.log_nonneg (show 1 ≤ 1 + u by linarith)]
  have h₁ := (le_mul_of_one_le_right (sq_nonneg _) (hl T hp')).trans hd
  have h₂ : (N : ℝ) ^ 4 * a ≤ T := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by linarith : 0 ≤ T) (by decide : 2 ≠ 0)).mp
    exact h₁.trans (by change T ≤ T ^ 2; nlinarith)
  have hm := slope_local N ht ha hn (le_max_left a (Y t))
    (max_le (by linarith only [hu]) (by linarith only [hy']))
    (le_trans (by linarith only [Real.add_one_le_exp (-(Y t))] :
      1 - Real.exp (-(Y t)) ≤ Y t) (le_max_right _ _))
  have hh : 61440 * T < |S t| := by
    have h₃ : T ≤ T ^ 3 := by simpa using pow_le_pow_right₀ hp' (show 1 ≤ 3 by decide)
    exact lt_of_lt_of_le (lt_trans (by linarith only [hp,h₃]) (price hp)) hs
  have hya : a < Y t := by
    by_contra! h
    rw [max_eq_left h] at hm
    linarith only [hh,hm,h₂]
  rw [max_eq_right hya.le] at hm
  have hyy : T < (N : ℝ) ^ 4 * Y t := by linarith only [hh,hm]
  have hlow : height (Y t) < T := sub_lt_sub_left (Real.log_lt_log ha hya) 1
  refine ⟨hya,hyy,hy',?_⟩
  refine hlow.trans_le (hyy.le.trans (le_trans ?_
    (le_mul_of_one_le_right (sq_nonneg _) (hl _ (ht_pos hy.1 hy')))))
  nlinarith only [hp',hyy]

/-- In the indicated range a signed violation forces a strictly larger
signed violation off that range, at the same side. Its slope is also
large. Neither the sign nor the size of the original slope is prescribed. -/
theorem amplification (hN : 8 ≤ N) {b a B : ℝ} (hb : 1 / 10 ≤ b)
    (he : Y b = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hd : ((N : ℝ) ^ 4 * a) ^ 2 * loss (height a) ≤ height a)
    (hw : charge < factor a * weightedShift N b)
    (hB : b < B) (hend : b + reach a ≤ B ∨ 1 / 80 ≤ Y B) :
    512 ≤ height a ∧ factor a * weightedShift N b < Real.exp (height a / 2) ∧
      ∃ t : ℝ, 0 < t ∧ t < B ∧ |t - b| < reach a ∧
        Y t ∈ Ioo a (Real.exp (-(height a / 2))) ∧ Y t ≤ 1 / 40 ∧
        height a < (N : ℝ) ^ 4 * Y t ∧
        height (Y t) < ((N : ℝ) ^ 4 * Y t) ^ 2 * loss (height (Y t)) ∧
        |S t| ∈ Icc (Real.exp (height a / 4)) (2 * Real.exp (height a / 4)) ∧
        Real.exp (height a / 2) < factor (Y t) * weightedShift N t := by
  let T := height a
  let p := Real.exp (T / 4)
  have hb' : 0 < b := by linarith
  have hf : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  have hc : (10 : ℝ) ^ 24 ≤ charge := by
    unfold charge
    linarith only [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 9)]
  have hn : height a ≤ N := by
    by_contra! h
    have hh := (le_abs_self _).trans (high N hb' he ha hu h.le hN)
    have hh' := mul_le_mul_of_nonneg_left hh hf
    linarith only [hw,hc,hh',weight_le ha (by linarith)]
  obtain ⟨hQ,hS⟩ := central N hN hb he ha hu hd
  rw [max_eq_right (show (10 : ℝ) ^ 24 ≤ 3200153600 * height a ^ 3 by
    by_contra! h
    rw [max_eq_left h.le] at hQ
    exact hw.not_ge (hQ.trans hc))] at hQ
  have ht := zero_lt_one.trans_le (ht_pos ha hu)
  have hp : 512 ≤ T := by
    by_contra! h
    have h3 := pow_le_pow_left₀ ht.le h.le 3
    linarith only [hw,hQ,h3,hc]
  have hpp : 1 < p := Real.one_lt_exp_iff.mpr (by linarith)
  have ht' : T ≤ T ^ 3 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ T) (show 1 ≤ 3 by decide)
  have hp' : 10 ^ 14 * T ^ 3 < p := price hp
  have hs : |S b| < p := by
    have h₁ : |S b| ≤ 61440 * T := hS hn
    linarith only [hp,hp',ht',h₁]
  have hsq : p ^ 2 = Real.exp (height a / 2) := by
    unfold p T
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hq : factor a * weightedShift N b < p ^ 2 := by
    have h₁ : factor a * weightedShift N b ≤ 3200153600 * T ^ 3 := hQ
    linarith only [hp',ht',hp,h₁,show p ≤ p ^ 2 by nlinarith]
  have hw' : charge < W b a := hw.trans_le (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _)) hf)
  obtain ⟨-,x,hx,-,-,hx'⟩ := escape N hb he ha hu (by linarith only [hp] : 8 ≤ T) hn hd hw'
  have hr := (size ha (ht_pos ha hu)).2.trans_le hb
  have hv : ∃ y : ℝ, y ≤ B ∧ y ∈ Ioo (b - reach a) (b + reach a) ∧
      Real.exp (-(height a / 2)) < Y y := by
    rcases le_or_gt x B with h|h
    · exact ⟨x,h,hx,hx'⟩
    refine ⟨B,le_rfl,⟨by linarith only [hB,(size ha (ht_pos ha hu)).1],h.trans hx.2⟩,?_⟩
    have huB := hend.resolve_left (not_le.mpr (h.trans hx.2))
    apply lt_of_lt_of_le _ huB
    rw [Real.exp_neg,← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith only [show 512 ≤ height a from hp,Real.add_one_le_exp (height a / 2)]
  obtain ⟨y,hyB,hy,hy'⟩ := hv
  have hd' : |y - b| < reach a := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨h₁,h₂⟩ := lengths ha hp
  obtain ⟨t,htB,htr,hts,hty,htq⟩ := directed N hb' (by linarith [hy.1] : 0 < y)
    (zero_lt_one.trans hpp) hs (he.trans_lt h₁) hy'
    ((mul_lt_mul_of_pos_left hd' (by positivity : 0 < 2 * p)).trans h₂)
    (Real.exp_le_exp.mpr (by change -(T / 2) ≤ -1; linarith))
  have htr' := htr.trans hd'
  have htp : 0 < t := by linarith only [(abs_lt.mp htr').1,hr]
  obtain ⟨h₃,h₄,h₅,h₆⟩ := warmer N htp ha hu hp hn hd hty hts.1
  exact ⟨hp,hq.trans_eq hsq,t,htp,htB.trans_le (max_le hB.le hyB),htr',
    ⟨h₃,hty.2⟩,h₅,h₄,h₆,hts,hsq.symm.trans_lt htq⟩

/-- Uniform upper bound at every maximum over a coupling neighbourhood
of the stated size, with comparison required only at warmer points
whose defect is still at most 1/40. -/
theorem peak (hN : 8 ≤ N) {b a : ℝ} (hb : 1 / 10 ≤ b)
    (he : Y b = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (hd : ((N : ℝ) ^ 4 * a) ^ 2 * loss (height a) ≤ height a)
    (hm : ∀ t : ℝ, |t - b| < reach a → a < Y t → Y t ≤ 1 / 40 →
      factor (Y t) * weightedShift N t ≤ factor a * weightedShift N b) :
    factor a * weightedShift N b ≤ charge := by
  by_contra! hw
  have hb' : b < b + reach a := lt_add_of_pos_right b (size ha (ht_pos ha hu)).1
  obtain ⟨-,hlt,t,-,-,ht,hh,hu',-,-,-,hq⟩ :=
    amplification N hN hb he ha hu hd hw hb' (Or.inl le_rfl)
  exact hq.not_ge ((hm t ht hh.1 hu').trans hlt.le)

open Filter
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first_eq dyadic_start successor closed_interval)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)

local notation "M" => dyadicConfBase N
local notation "x" => start N
local notation "base" => ((187 : ℝ) / 1000)

/-- If a coupling has no cold box, every sufficiently late side has a
positive signed spike strictly beyond the indicated range. The point
lies before that side's first crossing and after any fixed earlier one. -/
theorem on_failure (hs : A base N ≤ 1 / 80) {β : ℝ} (hb : base ≤ β)
    (hf : ¬ ColdCoupling A β) (j : ℕ) {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∃ t ∈ Ioo (x j) (x (k + 1)),
      t < β ∧ A t (2 * M k) ∈ Ioo (0 : ℝ) ε ∧
      height (A t (2 * M k)) <
        ((M k : ℝ) ^ 4 * A t (2 * M k)) ^ 2 * loss (height (A t (2 * M k))) ∧
      C < factor (A t (2 * M k)) * weightedShift (M k) t := by
  let u := min ε (x (j + 1) - x j)
  have hu : 0 < u := lt_min hε (sub_pos.mpr (start_growth N hs j))
  let δ := min (min ε (1 / 40)) (u ^ 2)
  have hδ : 0 < δ := lt_min (lt_min hε (by norm_num)) (pow_pos hu 2)
  have hr := WilsonSmallSlope.unbounded_at_zero_slope N hs hb hf (j + 1) hδ
    (hc.trans_le (le_max_left C charge))
  filter_upwards [hr,eventually_ge_atTop 8] with k hk hk8
  obtain ⟨b,hb',hbβ,ha,-,-,hw,-⟩ := hk
  have h1 := (le_max_left C charge).trans_lt hw
  by_cases hd : ((M k : ℝ) ^ 4 * A b (2 * M k)) ^ 2 * loss (height (A b (2 * M k))) ≤
      height (A b (2 * M k))
  · have hN : 8 ≤ M k := hk8.trans (Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos N)))
    have hx : A (x (k + 1)) (2 * M k) = 1 / 80 := by
      have h := first_eq (dyadicConfBase_pos (NeZero.pos N) (k + 1)) (dyadic_start hs (k + 1))
      unfold start
      rw [successor] at h ⊢
      exact h
    have htop : x (k + 1) < β := by
      by_contra! h
      exact hf ⟨M (k + 1),dyadicConfBase_pos (NeZero.pos N) (k + 1),
        closed_interval (dyadicConfBase_pos (NeZero.pos N) (k + 1)) (dyadic_start hs (k + 1))
          ⟨hb,h⟩⟩
    let a := A b (2 * M k)
    have ha' : a ≤ 1 / 40 := (ha.2.le.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hbase : 1 / 10 ≤ b := by
      linarith only [start_floor N (j + 1),hb'.1]
    obtain ⟨ht,hq,t,-,htB,htr,hty,-,-,hbig,_,htq⟩ :=
      amplification (M k) hN hbase rfl ha.1 ha' hd ((le_max_right C charge).trans_lt hw)
        hb'.2 (Or.inr hx.ge)
    have hsmall : Real.exp (-(height a / 2)) < u := by
      apply (pow_lt_pow_iff_left₀ (Real.exp_pos _).le hu.le (by decide : 2 ≠ 0)).mp
      rw [sq,← Real.exp_add]
      refine lt_of_le_of_lt ?_ (ha.2.trans_le (min_le_right _ _))
      rw [← Real.le_log_iff_exp_le ha.1]
      unfold height a
      linarith
    have hlen : reach a < u := by
      obtain ⟨-,h₂⟩ := lengths ha.1 ht
      have hp : 1 ≤ Real.exp (height a / 4) :=
        Real.one_le_exp_iff.mpr (by linarith only [show 512 ≤ height a from ht])
      have hr' := (size ha.1 (ht_pos ha.1 ha')).1
      linarith only [h₂,hsmall,hr',mul_le_mul_of_nonneg_right hp hr'.le]
    have hlt : x j < t := by
      have hlow : -(reach a) < t - b := (abs_lt.mp htr).1
      linarith only [hlow,hb'.1,hlen,show u ≤ x (j + 1) - x j from min_le_right _ _]
    exact ⟨t,⟨hlt,htB⟩,htB.trans htop,⟨ha.1.trans hty.1,hty.2.trans
      (hsmall.trans_le (min_le_left _ _))⟩,hbig,h1.trans (hq.trans htq)⟩
  exact ⟨b,⟨(start_growth N hs j).trans hb'.1,hb'.2⟩,hbβ,
    ⟨ha.1,ha.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,lt_of_not_ge hd,h1⟩

end
end Aperanton.WilsonBoundaryHeat
