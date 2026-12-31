/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D
import Aperanton.SignedSpectralTailsOfTheWilsonRowVariation4D
import Aperanton.TheSignedWilsonCurvatureFromTheTwoTransferEnergies4D
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Signed transition energy at and near ties of the Wilson transfer matrix

For the two trace powers z and w of lengths n and 2n, use the difference
z² - w.  At each polynomial cutoff the second derivative of any exponential
tilt in log coupling controls all the signed tails of WilsonRowVariation.
The diagonal terms combine into squares over distinct states.  Off the
diagonal the overlap stays in the coefficient until comparison with the
two-copy derivative.  No division by an eigenvalue spacing occurs.

The convexity of the tilted difference persists in the Wilson limit.
A relative estimate on a complex disk gives the signed curvature bound
`WilsonExterior.weighted`.  With T = 1 - log a and
X = N⁴ a |log a| (5 + log (1 + T)), `WilsonExterior.uniform` supplies
a constant independent of side and coupling when X³ ≤ β⁴ for N ≥ 8,
β ≥ 1/10 and 0 < a ≤ 1/40.  When β⁵ > N⁹ the estimate also requires
X² T ≤ β N⁴.
-/

/-!
## A relative Cauchy estimate from convexity of the exponential tilts

After the change of variable x = b exp t, remove the tangent of the
centering exponent. Two further tilts make both outer endpoint values
at most the central allowance. Convexity then controls the real diameter.
The complex estimate applies to the function itself and allows zeros.
-/

namespace Aperanton.WilsonTieBarrier

open Metric Set
open Aperanton.WilsonInterior (loss)
open private barrier loss_ge from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

noncomputable section
set_option autoImplicit false

private theorem small_log {b x : ℝ} (hb : 0 < b) (hx : b ≤ 2 * x) :
    b * |Real.log (x / b)| ≤ 2 * |x - b| := by
  have hp : 0 < x := by linarith only [hb, hx]
  let t := Real.log (x / b)
  have ht : b * Real.exp t = x := by
    rw [show t = Real.log (x / b) from rfl, Real.exp_log (div_pos hp hb), mul_div_cancel₀ _ hb.ne']
  have hn : x * Real.exp (-t) = b := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos t).ne', ht]
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hb.le
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) hp.le
  rw [ht] at hu
  rw [hn] at hl
  change b * |t| ≤ _
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    linarith only [hu, le_abs_self (x - b), abs_nonneg (x - b)]
  rw [abs_of_nonpos h]
  linarith only [hl, neg_le_abs (x - b), mul_le_mul_of_nonneg_right hx (neg_nonneg.mpr h)]

private theorem diameter {F : ℂ → ℂ} {b T P M a L : ℝ}
    (hb : 0 < b) (hp : 0 < P) (hm : 0 < M) (ht : 1 ≤ T)
    (he : Real.exp (-T) ≤ a) (hL : 0 ≤ L) (hr : 4 * (T / P) ≤ b)
    (hLr : L * (T / P) ^ 2 ≤ b * T)
    (hc : ∀ z ∈ closedBall (b : ℂ) (4 * (T / P)), ‖F z‖ ≤ 2 * M * Real.exp T)
    (hreal : ∀ x : ℝ, |x - b| ≤ 4 * (T / P) → ‖F (x : ℂ)‖ = (F (x : ℂ)).re)
    (h0 : (F (b : ℂ)).re ≤ M * a)
    (hconv : ∀ c : ℝ, ConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (c * t) *
      (Real.exp (L * (b * Real.exp t - b)) * (F ((b * Real.exp t : ℝ) : ℂ)).re)))
    (x : ℝ) (hx : |x - b| ≤ T / (16 * P)) :
    ‖F (x : ℂ)‖ ≤ M * a * Real.exp (16 * P * |x - b|) := by
  have hT := zero_lt_one.trans_le ht
  let d := T / P / (2 * b)
  have hd : 0 < d := by unfold d; positivity
  have hdb : 2 * b * d = T / P := mul_div_cancel₀ _ (by positivity)
  have hdu : d ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * b by positivity)
    linarith only [hdb, hr, hb]
  let g := fun c t : ℝ ↦ Real.exp (c * t) *
    (Real.exp (L * (b * Real.exp t - b)) * (F ((b * Real.exp t : ℝ) : ℂ)).re)
  have mid (c : ℝ) : g c 0 ≤ M * a := by simpa [g] using h0
  have edge (c t : ℝ) (h : |t| = d) (hc' : (c + L * b) * t = -(4 * T)) :
      g c t ≤ M * a := by
    have hu := h.trans_le hdu
    have hy : |b * Real.exp t - b| ≤ 4 * (T / P) := by
      rw [← mul_sub_one, abs_mul, abs_of_pos hb]
      have hl := mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hu) hb.le
      rw [h] at hl
      linarith only [hl, hdb, div_pos hT hp]
    have hF : (F ((b * Real.exp t : ℝ) : ℂ)).re ≤ 2 * M * Real.exp T := by
      apply (Complex.re_le_norm _).trans
      apply hc
      rwa [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ht2 : t ^ 2 = d ^ 2 := by rw [← h, sq_abs]
    have hs : L * b * d ^ 2 ≤ T := by
      apply le_of_mul_le_mul_left _ hb
      rw [← hdb] at hLr
      linarith only [hLr, mul_pos hb hT]
    have hq := mul_le_mul_of_nonneg_left
      (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2 (mul_nonneg hL hb.le)
    rw [ht2] at hq
    have hex : c * t + L * (b * Real.exp t - b) ≤ -(3 * T) := by
      linarith only [hq, hs, hc']
    have h2 : 2 ≤ Real.exp T := by linarith only [Real.add_one_le_exp T, ht]
    unfold g
    rw [← mul_assoc, ← Real.exp_add]
    calc
      _ ≤ Real.exp (-(3 * T)) * (Real.exp T * M * Real.exp T) := by
        refine (mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le).trans ?_
        exact mul_le_mul (Real.exp_le_exp.mpr hex)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hm.le)
            (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = M * Real.exp (-T) := by
        rw [show -T = -(3 * T) + T + T by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ M * a := mul_le_mul_of_nonneg_left he hm.le
  have hx' : 16 * |x - b| ≤ T / P := by
    have hh := (le_div_iff₀ (show 0 < 16 * P by positivity)).mp hx
    rw [le_div_iff₀ hp]
    linarith only [hh]
  have hx2 : b ≤ 2 * x := by
    linarith only [hx', hr, hb, neg_le_abs (x - b)]
  have hxp : 0 < x := by linarith only [hb, hx2]
  let t := Real.log (x / b)
  have htx : b * Real.exp t = x := by
    unfold t
    rw [Real.exp_log (div_pos hxp hb), mul_div_cancel₀ _ hb.ne']
  have ht1 : b * |t| ≤ 2 * |x - b| := small_log hb hx2
  have htd : |t| ≤ d := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [ht1, hx', hdb, abs_nonneg (x - b)]
  have hPd : 8 * b * P * d = 4 * T := by
    have h := congrArg (fun y : ℝ ↦ y * P) hdb
    change 2 * b * d * P = T / P * P at h
    rw [div_mul_cancel₀ _ hp.ne'] at h
    linarith only [h]
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c : ℝ, g c t ≤ M * a ∧
      (c + L * b) * t = -(8 * b * P * |t|) := by
    rcases le_total 0 t with ht'|ht'
    · let c := -(L * b) - 8 * b * P
      have hc' := edge c d (abs_of_pos hd) (by unfold c; linarith only [hPd])
      have hmem : t ∈ Icc 0 d := ⟨ht', (le_abs_self t).trans htd⟩
      exact ⟨c, ((hconv c).le_max_of_mem_Icc (mem_univ _) (mem_univ _) hmem).trans
        (max_le (mid c) hc'), by rw [abs_of_nonneg ht']; unfold c; ring⟩
    let c := -(L * b) + 8 * b * P
    have hc' := edge c (-d) (by rw [abs_neg, abs_of_pos hd]) (by unfold c; linarith only [hPd])
    have hmem : t ∈ Icc (-d) 0 := ⟨(abs_le.mp htd).1, ht'⟩
    exact ⟨c, ((hconv c).le_max_of_mem_Icc (mem_univ _) (mem_univ _) hmem).trans
      (max_le hc' (mid c)), by rw [abs_of_nonpos ht']; unfold c; ring⟩
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (mul_nonneg hL hb.le)
  have hex : 0 ≤ c * t + L * (b * Real.exp t - b) + 16 * P * |x - b| := by
    linarith only [hl, hc₂, mul_le_mul_of_nonneg_left ht1 hp.le]
  have he' := Real.one_le_exp hex
  rw [Real.exp_add, Real.exp_add] at he'
  rw [hreal x (by linarith only [hx', abs_nonneg (x - b)])]
  have hfn : 0 ≤ (F (x : ℂ)).re := by
    rw [← hreal x (by linarith only [hx', abs_nonneg (x - b)])]
    exact norm_nonneg _
  unfold g at hc₁
  rw [htx] at hc₁
  rw [htx] at he'
  refine (le_mul_of_one_le_right hfn he').trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc₁ (Real.exp_pos _).le)
  ring

/-- Convexity of every exponential tilt yields a relative second derivative
estimate with a squared logarithmic loss. -/
theorem second {F : ℂ → ℂ} {b T P M a L : ℝ}
    (hb : 0 < b) (hp : 0 < P) (hm : 0 < M) (ha : 0 < a) (ht : 1 ≤ T)
    (he : Real.exp (-T) ≤ a) (hL : 0 ≤ L) (hr : 4 * (T / P) ≤ b)
    (hLr : L * (T / P) ^ 2 ≤ b * T)
    (hf : Differentiable ℂ F)
    (hc : ∀ z ∈ closedBall (b : ℂ) (4 * (T / P)), ‖F z‖ ≤ 2 * M * Real.exp T)
    (hreal : ∀ x : ℝ, |x - b| ≤ 4 * (T / P) → ‖F (x : ℂ)‖ = (F (x : ℂ)).re)
    (h0 : (F (b : ℂ)).re ≤ M * a)
    (hconv : ∀ c : ℝ, ConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (c * t) *
      (Real.exp (L * (b * Real.exp t - b)) * (F ((b * Real.exp t : ℝ) : ℂ)).re))) :
    ‖iteratedDeriv 2 F (b : ℂ)‖ ≤ 512 * M * a * Real.exp 9 * P ^ 2 * loss T ^ 2 := by
  have hT := zero_lt_one.trans_le ht
  have hl := zero_lt_one.trans_le (loss_ge ht)
  let r := T / (16 * P)
  have hR : 0 < r := by unfold r; positivity
  have hPr : 16 * P * r = T := mul_div_cancel₀ _ (by positivity)
  let φ := fun z : ℂ ↦ (b : ℂ) + (r : ℂ) * z
  have hφ : Differentiable ℂ φ := by unfold φ; fun_prop
  have hh (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(F ∘ φ) z‖ ≤ 2 * M * Real.exp T := by
    apply hc
    rw [mem_closedBall, dist_eq_norm, show φ z = b + (r : ℂ) * z from rfl,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    refine (mul_le_of_le_one_right hR.le hz).trans ?_
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith only [hPr, hT]
  have hj (z : ℂ) (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
      ‖(F ∘ φ) z‖ ≤ M * a * Real.exp (T * ‖z‖) := by
    have hz' : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    have hφ' : ((b + r * z.re : ℝ) : ℂ) = φ z := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, hz']
    have heq : |b + r * z.re - b| = r * ‖z‖ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hR, ← Real.norm_eq_abs,
        ← Complex.norm_real, hz']
    rw [Function.comp_apply, ← hφ']
    refine (diameter hb hp hm ht he hL hr hLr hc hreal h0 hconv _
      (heq.trans_le (mul_le_of_le_one_right hR.le hz))).trans_eq ?_
    rw [heq, ← mul_assoc (16 * P) r, hPr]
  have hs (z : ℂ) (hz : z ∈ sphere (b : ℂ) (1 / (16 * P * loss T))) :
      ‖F z‖ ≤ M * a * Real.exp 9 := by
    let w := (z - b) / (r : ℂ)
    have hw : ‖w‖ ≤ 1 / (T * loss T) := by
      unfold w
      rw [norm_div, ← dist_eq_norm, mem_sphere.mp hz, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
      unfold r
      exact le_of_eq (by field_simp)
    have heq : φ w = z := by
      unfold φ w
      rw [mul_div_cancel₀ _ (by exact_mod_cast hR.ne' : (r : ℂ) ≠ 0), add_sub_cancel]
    have h := barrier hm ha ht he (hf.comp hφ) hh hj w hw
    rwa [Function.comp_apply, heq] at h
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by positivity) hf.diffContOnCl hs).trans_eq ?_
  rw [one_div, inv_pow, div_inv_eq_mul]
  norm_num
  ring

end
end Aperanton.WilsonTieBarrier

/-!
The leading action cancels across the two volumes. Its change in coupling
costs a factor |x - β| * 4^j. Keeping this product in the estimate allows
a disk with radius proportional to T at an exponential cost exp T.
-/

namespace Aperanton.WilsonTieRadius

open Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys (meanActionFull meanActionFull_of_pos plaqSum)
open Aperanton.WilsonEndDisc (centred spread)
open private centred_disk from Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D
  (constant_action_error)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)

noncomputable section
set_option autoImplicit false

private theorem compare_means {β x c v u w : ℝ} (hb : 0 < β) (hx : β ≤ 2 * x)
    (hc : 0 < c) (hv : 0 ≤ v) (ht : |x - β| * c ≤ β)
    (hu : c * |2 * x * (12 * (128 * v) - u) - 9 * (128 * v)| ≤ 272793 * (128 * v))
    (hw : c * |2 * β * (12 * (256 * v) - w) - 9 * (256 * v)| ≤ 272793 * (256 * v)) :
    β * c * |2 * u - w| ≤ 110000000 * v := by
  have hxp : 0 < x := by linarith only [hb, hx]
  have hd : |c * (x - β) * v| ≤ 2 * x * v := by
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hv, mul_comm c]
    exact mul_le_mul_of_nonneg_right (ht.trans hx) hv
  rw [abs_le] at hd
  rw [← abs_of_pos hc, ← abs_mul, abs_le] at hu hw
  have h₁ := mul_le_mul_of_nonneg_left hu.1 hb.le
  have h₂ := mul_le_mul_of_nonneg_left hu.2 hb.le
  have h₃ := mul_le_mul_of_nonneg_left hw.1 hxp.le
  have h₄ := mul_le_mul_of_nonneg_left hw.2 hxp.le
  have h₅ := mul_le_mul_of_nonneg_right hx hv
  have h₆ := mul_nonneg hxp.le hv
  apply le_of_mul_le_mul_left _ hxp
  rw [← mul_assoc, ← abs_of_pos (show 0 < x * (β * c) by positivity), ← abs_mul, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆, hd.1, hd.2]

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "Z" => wilsonPartition4D G χ
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "m" => fun t : ℝ ↦ meanActionFull χ t (2 * N)
local notation "μ" => fun t : ℝ ↦ ymExpect4D G χ t H (plaqSum χ)

private theorem means (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N)
    {β x : ℝ} (hb : 2 * 64 ^ j ≤ β) (hx : β ≤ 2 * x)
    (ht : |x - β| * 4 ^ j ≤ β) :
    β * 4 ^ j * |2 * μ x - m β| ≤ 110000000 * (N : ℝ) ^ 4 := by
  have hh : EvenPeriods H := by
    intro i
    fin_cases i
    · exact ⟨N, rfl, hN⟩
    all_goals exact ⟨2 * N, rfl, by omega⟩
  have hf : EvenPeriods F :=
    fun i ↦ ⟨2 * N, by fin_cases i <;> rfl, by omega⟩
  have ha := constant_action_error hh (show (64 : ℝ) ^ j ≤ x by linarith only [hb, hx]) (by
    intro i; fin_cases i <;> simp [boxHalf4D] <;> omega)
  have hβ : (64 : ℝ) ^ j ≤ β := by
    linarith only [hb, show 0 ≤ (64 : ℝ) ^ j by positivity]
  have h₁ := constant_action_error hf hβ (by
    intro i; fin_cases i <;> simp [boxFull4D] <;> omega)
  rw [card_site4D_half] at ha
  rw [card_site4D_full] at h₁
  push_cast at ha h₁
  rw [show 8 * (2 * (N : ℝ)) ^ 4 = 128 * (N : ℝ) ^ 4 by ring] at ha
  rw [show 16 * (2 * (N : ℝ)) ^ 4 = 256 * (N : ℝ) ^ 4 by ring] at h₁
  change β * 4 ^ j * |2 * μ x - meanActionFull χ β (2 * N)| ≤ _
  rw [meanActionFull_of_pos χ β (by omega)]
  exact compare_means (lt_of_lt_of_le (by positivity) hb) hx (by positivity)
    (by positivity) ht ha h₁

set_option maxHeartbeats 1200000 in
-- Track both action displacements and the growth of their complex difference.
/-- A disk of radius 4T/P with growth exp T, together with the real
displacement bound at T/P. -/
theorem disk (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N)
    {β T : ℝ} (hb : 2 * 64 ^ j ≤ β) (ht : 1 ≤ T) (hn : T ≤ (N : ℝ))
    (hlim : β * 16 ^ j * T ≤ (N : ℝ) ^ 4) :
    let P := 10 ^ 10 * (N : ℝ) ^ 4 / (β * 4 ^ j)
    let r := T / P
    0 < P ∧ 4 * r ≤ β ∧ (10000 * (N : ℝ) ^ 4) * r ^ 2 ≤ β * T ∧
      ∀ z ∈ closedBall (β : ℂ) (4 * r),
        ‖centred N β (m β) z‖ ≤ 2 * Z β H ^ 2 * Real.exp T := by
  intro P r
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hβ : 2 ≤ β := by
    linarith only [hb, show 1 ≤ (64 : ℝ) ^ j from one_le_pow₀ (by norm_num)]
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hv : 0 < (N : ℝ) ^ 4 := pow_pos (hT.trans_le hn) 4
  have hP : 0 < P := by unfold P; positivity
  have hr : 0 < r := div_pos hT hP
  have hr₄ : 0 < 4 * r := by positivity
  have he : r * (10 ^ 10 * (N : ℝ) ^ 4) = T * (β * 4 ^ j) := by
    unfold r P
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
  have hbound : 10 ^ 10 * r * 4 ^ j ≤ 1 := by
    rw [show (16 : ℝ) ^ j = ((4 : ℝ) ^ j) ^ 2 by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num] at hlim
    apply le_of_mul_le_mul_right _ hv
    linarith only [congrArg (fun a : ℝ ↦ a * 4 ^ j) he, hlim]
  have hsmall : 8 * r ≤ β := by
    have hc : 1 ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith only [hbound, mul_le_mul_of_nonneg_left hc hr.le, hβ]
  have hquad : (10000 * (N : ℝ) ^ 4) * r ^ 2 ≤ β * T := by
    linarith only [congrArg (fun a : ℝ ↦ a * r) he,
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hp.le hT.le),
      mul_nonneg hv.le (sq_nonneg r)]
  have hu (x : ℝ) (hx : |x - β| ≤ 4 * r) :
      |2 * μ x - m β| * (4 * r) ≤ T := by
    have hh := means N hN hj hb (x := x)
      (by linarith only [(abs_le.mp hx).1, hsmall])
      (by linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ (4 : ℝ) ^ j by positivity),
        hbound, hβ])
    apply le_of_mul_le_mul_right _ (show 0 < β * 4 ^ j by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh hr.le, he, mul_nonneg hr.le hv.le]
  have hs : spread N β (4 * r) * (4 * r) ≤ T := by
    rw [spread, max_mul_of_nonneg _ _ hr₄.le]
    exact max_le (hu _ (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hr₄]))
      (hu _ (by rw [add_sub_cancel_left, abs_of_pos hr₄]))
  exact ⟨hP, by linarith only [hsmall, hr], hquad,
    centred_disk N (by linarith only [hsmall, hr]) hs⟩

end
end Aperanton.WilsonTieRadius

namespace Aperanton.WilsonTieDial

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TraceRung (slice4)
open Aperanton.WilsonEndDisc (centred)
open private real_num from Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open private mean from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

noncomputable section
set_option autoImplicit false

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "P" => polyPartition4D G su2FundRep
local notation "Z" => wilsonPartition4D G χ

private theorem shifted_box {B C : Fin 4 → ℕ} [∀ i, NeZero (B i)] [∀ i, NeZero (C i)]
    (h : B = C) {x d : ℝ} (hx : 0 < x) (hd : (Fintype.card (Plaquette4D B) : ℝ) * 3 = d) :
    Tendsto (fun k ↦ P x k C) atTop (𝓝 (Real.exp (d * x) * Z x B)) := by
  subst C
  have ht := tendsto_polyPartition4D G su2FundRep hx.le B
  have he : (Fintype.card (Plaquette4D B) : ℝ) * (x * ((↑(2 : ℕ) : ℝ) + 1)) = d * x := by
    rw [← hd]
    push_cast
    ring
  rw [he] at ht
  exact ht

variable (N : ℕ) [NeZero N]
local notation "n" => (2 * N)
local notation "M" => slice4 N
local notation "H" => boxHalf4D n
local notation "F" => boxFull4D n
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t n

private theorem shifted_difference {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k ↦ P x k (cons4 n M) ^ 2 - P x k (cons4 (2 * n) M)) atTop
      (𝓝 (Real.exp (4608 * (N : ℝ) ^ 4 * x) * (Z x H ^ 2 - Z x F))) := by
  have hh : H = cons4 n M := by
    funext i
    fin_cases i
    · rfl
    all_goals change 2 * (2 * N) = 4 * N; ring
  have hf : F = cons4 (2 * n) M := by
    funext i
    fin_cases i
    · rfl
    all_goals change 2 * (2 * N) = 4 * N; ring
  have h₁ := shifted_box hh hx (d := 2304 * (N : ℝ) ^ 4) (by
    rw [card_plaquette4D_half]; push_cast; ring)
  have h₂ := shifted_box hf hx (d := 4608 * (N : ℝ) ^ 4) (by
    rw [card_plaquette4D_full]; push_cast; ring)
  have ht := (h₁.pow 2).sub h₂
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show 2304 * (N : ℝ) ^ 4 * x + 2304 * (N : ℝ) ^ 4 * x = 4608 * (N : ℝ) ^ 4 * x by ring,
    ← mul_sub] at ht
  exact ht

/-- The two half circles and the full circle have the same total number of
plaquettes. Their polynomial shift survives as one common exponential. -/
theorem real_convex {β : ℝ} (hb : 0 < β)
    (hpoly : ∀ (k : ℕ) (c : ℝ), ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (c * t) *
      (P (β * Real.exp t) k (cons4 n M) ^ 2 - P (β * Real.exp t) k (cons4 (2 * n) M)))) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 10000 * (N : ℝ) ^ 4 ∧ ∀ c : ℝ,
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (c * t) *
        (Real.exp (L * (β * Real.exp t - β)) *
          (centred N β (m β) (↑(β * Real.exp t))).re)) := by
  let d := 4608 * (N : ℝ) ^ 4
  obtain ⟨h₀,h₁⟩ := mean N hb.le
  refine ⟨d + m β, add_nonneg (by unfold d; positivity) h₀, ?_, ?_⟩
  · unfold d
    linarith only [h₁, show 0 ≤ (N : ℝ) ^ 4 by positivity]
  intro c
  let u := fun t : ℝ ↦ β * Real.exp t
  let f := fun t : ℝ ↦ Real.exp (c * t) *
    (Real.exp (d * u t) * (Z (u t) H ^ 2 - Z (u t) F))
  have lim (t : ℝ) : Tendsto (fun k ↦ Real.exp (c * t) *
      (P (u t) k (cons4 n M) ^ 2 - P (u t) k (cons4 (2 * n) M))) atTop (𝓝 (f t)) :=
    (shifted_difference N (mul_pos hb (Real.exp_pos t))).const_mul _
  have hc : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb' hab
    exact le_of_tendsto_of_tendsto (lim (a • x + b • y))
      (((lim x).const_mul a).add ((lim y).const_mul b))
      (Eventually.of_forall fun k ↦ (hpoly k c).2 hx hy ha hb' hab)
  apply (hc.smul (Real.exp_pos (-(d * β))).le).congr
  intro t _
  change Real.exp (-(d * β)) * f t =
    Real.exp (c * t) * (Real.exp ((d + m β) * (u t - β)) * (centred N β (m β) (u t)).re)
  rw [centred, real_num, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have he : Real.exp ((d + m β) * (u t - β)) * Real.exp (m β * (β - u t)) =
      Real.exp (-(d * β)) * Real.exp (d * u t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc (Real.exp ((d + m β) * (u t - β))), he]
  unfold f
  ring

end
end Aperanton.WilsonTieDial

/-!
## The signed comparison on a single spectral frame
-/

namespace Aperanton.WilsonExterior

noncomputable section
set_option autoImplicit false
open Finset Matrix
open Aperanton.WilsonJointContact Aperanton.WilsonRowVariation
open private twice together from Aperanton.TheSignedContactAndOffDiagonalPairsOfTheWilsonTransfer4D
open private net_eq flux from Aperanton.SignedSpectralTailsOfTheWilsonRowVariation4D

variable {I : Type*}

private lemma diag_cost [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (u : I → ℝ)
    {z : ℝ} (hz : z = ∑ i, p i) :
    0 ≤ ∑ i, (z - 2 * p i) * p i * (u i) ^ 2 + (∑ i, p i * u i) ^ 2 := by
  classical
  have h (i j : I) : 0 ≤ p i * u i ^ 2 * p j + p i * (p j * u j ^ 2) +
      2 * (p i * u i) * (p j * u j) - (if j = i then 4 * p i ^ 2 * u i ^ 2 else 0) := by
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact le_of_eq (by ring)
    rw [ite_eq_right e]
    linarith only [mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg (u i + u j))]
  have g := sum_nonneg (s := univ) fun i _ ↦ sum_nonneg (s := univ) fun j _ ↦ h i j
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,
    ← sum_mul,← hz] at g
  have e (i : I) : (z - 2 * p i) * p i * u i ^ 2 =
      z * (p i * u i ^ 2) - 2 * (p i ^ 2 * u i ^ 2) := by ring
  simp only [e,sum_sub_distrib,← mul_sum]
  simp only [mul_assoc,← mul_sum] at g
  linarith only [g]

private lemma diag_kernel {n : ℕ} (hn : 2 ≤ n) (x a : ℝ) :
    kernel n x x * (a ^ 2 / x) = (n : ℝ) * x ^ n * (a / x) ^ 2 := by
  by_cases e : x = 0
  · simp [e]
  rw [kernel,WilsonPairs.pair_self hn,show x ^ (n - 1) = x ^ (n - 2) * x by
    rw [← pow_succ,show n - 2 + 1 = n - 1 by omega],
    show x ^ n = x ^ (n - 2) * x ^ 2 by rw [← pow_add,Nat.sub_add_cancel hn]]
  field_simp
  ring

section Spectral

variable [Fintype I]

private def first (x : I → ℝ) (b : I → I → ℝ) (n : ℕ) :=
  ∑ i, x i ^ n * (b i i / x i)

private def work (x l : I → ℝ) (b : I → I → ℝ) (n : ℕ) :=
  (∑ i, x i ^ (n - 1) * l i) +
    ∑ i, ∑ j, kernel n (x i) (x j) * (b i j ^ 2 / x j)

/-- Second derivative of the tilted exterior trace divided by twice the short length. -/
def cost (x l : I → ℝ) (b : I → I → ℝ) (n : ℕ) (z : ℝ) :=
  z * work x l b n - work x l b (2 * n) + n * first x b n ^ 2

private lemma expand (x l : I → ℝ) (b : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    cost x l b n z = (∑ i, (z - x i ^ n) * (x i ^ (n - 1) * l i)) +
      (∑ i, ∑ j, (z - (x i ^ n + x j ^ n)) *
        (kernel n (x i) (x j) * (b i j ^ 2 / x j))) + n * first x b n ^ 2 := by
  simp only [cost,work,show 2 * n - 1 = n + (n - 1) by omega,pow_add,twice hn,
    sub_mul,mul_add,mul_sum,sum_sub_distrib,mul_assoc]
  ring

private lemma diag_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (b : I → I → ℝ)
    {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hZ : z = ∑ i, x i ^ n) :
    0 ≤ (∑ i, (z - (x i ^ n + x i ^ n)) *
      (kernel n (x i) (x i) * (b i i ^ 2 / x i))) + n * first x b n ^ 2 := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (diag_cost (p := fun i ↦ x i ^ n) (fun i ↦ pow_nonneg (hx i) n)
      (fun i ↦ b i i / x i) hZ)
  rw [mul_add,mul_sum] at h
  refine h.trans_eq (congrArg (· + (n : ℝ) * first x b n ^ 2) (sum_congr rfl fun i _ ↦ ?_))
  rw [diag_kernel hn]
  ring

private lemma pair_total {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (b : I → I → ℝ)
    (n : ℕ) {z : ℝ} (hZ : z = ∑ i, x i ^ n) (i j : I) (hij : i ≠ j) :
    0 ≤ (z - (x i ^ n + x j ^ n)) * (kernel n (x i) (x j) * (b i j ^ 2 / x j)) := by
  classical
  have h : x i ^ n + x j ^ n ≤ z := by
    rw [hZ]
    exact (show x i ^ n + x j ^ n = ∑ t ∈ ({i,j} : Finset I), x t ^ n by simp [hij]).le.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ pow_nonneg (hx k) n)
  exact mul_nonneg (sub_nonneg.mpr h) (mul_nonneg
    (add_nonneg (pow_nonneg (hx i) _) (mul_nonneg (hx j) (WilsonPairs.pair_nonneg n (hx i) (hx j))))
    (div_nonneg (sq_nonneg _) (hx j)))

private lemma domination {x l : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hl : ∀ i, 0 ≤ l i)
    (b : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hZ : z = ∑ i, x i ^ n)
    (g : I → I → ℝ) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (hoff : ∀ i j, i ≠ j → g i j ≤
      (z - (x i ^ n + x j ^ n)) * (kernel n (x i) (x j) * (b i j ^ 2 / x j)))
    (hdiag : ∀ i, g i i ≤ d *
      ((z - (x i ^ n + x i ^ n)) * (kernel n (x i) (x i) * (b i i ^ 2 / x i)))) :
    ∑ i, ∑ j, g i j ≤ cost x l b n z := by
  classical
  let e := fun i j ↦ (z - (x i ^ n + x j ^ n)) *
    (kernel n (x i) (x j) * (b i j ^ 2 / x j))
  have ht (i j : I) : g i j ≤ e i j - (if j = i then (1 - d) * e i i else 0) := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact (hdiag i).trans_eq (by unfold e; ring)
    rw [ite_eq_right h,sub_zero]
    exact hoff i j (Ne.symm h)
  have hs := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ ht i j
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum] at hs
  have hr : 0 ≤ ∑ i, (z - x i ^ n) * (x i ^ (n - 1) * l i) :=
    sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr
      ((single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) hi).trans_eq hZ.symm))
      (mul_nonneg (pow_nonneg (hx i) _) (hl i))
  have he : 0 ≤ (∑ i, e i i) + n * first x b n ^ 2 := diag_nonneg hx b hn hZ
  rw [expand x l b hn]
  unfold e at hs he
  linarith only [hs,hr,mul_nonneg (sub_nonneg.mpr hu) he,
    mul_nonneg hd (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (first x b n)))]

theorem cost_nonneg {x l : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hl : ∀ i, 0 ≤ l i)
    (b : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hZ : z = ∑ i, x i ^ n) :
    0 ≤ cost x l b n z := by
  simpa only [sum_const_zero] using domination hx hl b hn hZ (fun _ _ ↦ 0)
    le_rfl zero_le_one (pair_total hx b n hZ) (by simp)

private lemma signed_entry {x y z w a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 < z) (hw : 0 < w) (hwz : w ≤ z ^ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    z ^ 2 * (flux z w (x ^ n) (y ^ n) * ((a ^ 2 / y) / (x + y))) * weight n x y ≤
      (z - (x ^ n + y ^ n)) * (kernel n x y * (a ^ 2 / y)) := by
  rcases hy.eq_or_lt with he|he
  · simp [← he]
  have hd := add_pos_of_nonneg_of_pos (pow_nonneg hx n) (pow_pos he n)
  have eq : (a ^ 2 / y / (x + y)) * weight n x y =
      kernel n x y * (a ^ 2 / y) / (x ^ n + y ^ n) := by
    have h := share_eq hn (x := fun t : Bool ↦ if t then x else y)
      (by intro t; cases t <;> simp [hx,hy]) (fun _ _ ↦ a) true false
    rw [mul_comm]
    exact h.symm
  have hc : z ^ 2 * flux z w (x ^ n) (y ^ n) / (x ^ n + y ^ n) =
      z - z ^ 2 / w * (x ^ n + y ^ n) := by
    unfold flux
    field_simp
    ring
  rw [mul_assoc, mul_assoc,eq,← mul_assoc,← mul_div_assoc,← div_mul_eq_mul_div,hc]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (le_mul_of_one_le_left hd.le ((one_le_div hw).mpr hwz)) z)
    (mul_nonneg (add_nonneg (pow_nonneg hx _)
      (mul_nonneg hy (WilsonPairs.pair_nonneg n hx hy))) (div_nonneg (sq_nonneg _) hy))

/-- The full signed mass above any threshold, including all tied blocks,
is paid for at the threshold's actual weight. The estimate is simultaneous
in the threshold and does not estimate a principal pair by its magnitude. -/
theorem tail_le {x l : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hl : ∀ i, 0 ≤ l i)
    (b : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ n)
    (hs : ∀ i j, u < weight n (x i) (x j) → v ≤ weight n (x i) (x j)) :
    v * z ^ 2 * tail x b n z w u ≤ cost x l b n z := by
  have hv0 := zero_lt_one.trans_le (hu.trans huv.le)
  have hn0 := hv0.trans_le hv
  have hwz : w ≤ z ^ 2 := by
    rw [hW,sq, hZ, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) hi)
      (pow_nonneg (hx i) _)
  unfold tail
  rw [net_eq x _ n hz hw hZ hW]
  simp only [mul_zero,sum_const_zero,zero_div,zero_add,mul_sum]
  refine domination hx hl b hn hZ _ (div_nonneg hv0.le hn0.le) ((div_le_iff₀ hn0).mpr
    (by rw [one_mul]; exact hv)) ?_ ?_
  · intro i j hij
    have hp := pair_total hx b n hZ i j hij
    split
    · rename_i h
      have hd := hs i j h
      let r := z ^ 2 * (flux z w (x i ^ n) (x j ^ n) * energy x b i j)
      change v * z ^ 2 * _ ≤ _
      rw [mul_assoc v]
      rcases le_total r 0 with h0|h0
      · exact (mul_nonpos_of_nonneg_of_nonpos hv0.le h0).trans hp
      exact (mul_le_mul_of_nonneg_right hd h0).trans ((mul_comm _ r).le.trans
        (signed_entry (a := b i j) (hx i) (hx j) hz hw hwz hn))
    · simpa only [mul_zero] using hp
  · intro i
    rcases (hx i).eq_or_lt with e|e
    · simp [← e,energy]
    rw [tie hn e,ite_eq_left (huv.trans_le hv)]
    have h := mul_le_mul_of_nonneg_left
      (signed_entry (a := b i i) e.le e.le hz hw hwz hn) (div_nonneg hv0.le hn0.le)
    rw [tie hn e, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hn0.ne', ← mul_assoc] at h
    exact h

variable [DecidableEq I]

private lemma self_shift {n : ℕ} (hn : 2 ≤ n) (x a t : ℝ) :
    kernel n x x * ((a + t * x) ^ 2 / x) =
      kernel n x x * (a ^ 2 / x) + n * (2 * t * (x ^ n * (a / x)) + t ^ 2 * x ^ n) := by
  rw [diag_kernel hn,diag_kernel hn]
  by_cases hx : x = 0
  · simp [hx,zero_pow (by omega : n ≠ 0)]
  rw [add_div,mul_div_cancel_right₀ _ hx]
  ring

private lemma work_shift (x l : I → ℝ) (b : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {z : ℝ} (hz : z = ∑ i, x i ^ n) (t : ℝ) :
    work x l (center x b t) n =
      work x l b n + n * (2 * t * first x b n + t ^ 2 * z) := by
  let q (i : I) := (n : ℝ) * (2 * t * (x i ^ n * (b i i / x i)) + t ^ 2 * x i ^ n)
  have hh (i j : I) :
      kernel n (x i) (x j) * (center x b t i j ^ 2 / x j) =
        kernel n (x i) (x j) * (b i j ^ 2 / x j) + if j = i then q i else 0 := by
    by_cases he : j = i
    · subst j
      rw [center,diagonal_apply_eq,ite_eq_left rfl]
      exact self_shift hn _ _ _
    simp [center,he,Ne.symm he]
  simp only [work,hh,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,q,← mul_sum,← hz,first]
  ring

private lemma first_shift (x : I → ℝ) (b : I → I → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {z : ℝ} (hz : z = ∑ i, x i ^ n) (t : ℝ) :
    first x (center x b t) n = first x b n + t * z := by
  rw [first,first,hz,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [center,diagonal_apply_eq]
  by_cases h : x i = 0
  · simp [h,zero_pow (by omega : n ≠ 0)]
  rw [add_div,mul_div_cancel_right₀ _ h]
  ring

end Spectral

section Matrix

open Aperanton.SliceTransferDeriv4D Aperanton.WilsonPairs
open Aperanton.WilsonConnected (m pairMean)

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private lemma raw {n : ℕ} (hn : 2 ≤ n) (x : I → ℝ)
    (B C D : Matrix I I ℝ) (a : I → I → ℝ) (hd : data x B C D a) :
    (∑ i, x i ^ (n - 1) * B i i) = first x a n ∧
    (∑ i, x i ^ (n - 1) * C i i) + ∑ i, ∑ j, pair n (x i) (x j) * B i j ^ 2 =
      work x (residue x C D a) a n := by
  obtain ⟨hd,hb,he,hz,_⟩ := hd
  constructor
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [hb i i]
    by_cases h : x i = 0
    · simp [h,zero_pow (by omega : n ≠ 0),zero_pow (by omega : n - 1 ≠ 0)]
    rw [show x i ^ n = x i ^ (n - 1) * x i by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    ring
  simpa only [work,m,pairMean,div_one] using together hn x B C D a hd hb he hz 1

private lemma jet {A J : ℝ → Matrix I I ℝ} {C : Matrix I I ℝ}
    (ha : ∀ t i j, HasDerivAt (fun s ↦ A s i j) (J t i j) t)
    (hj : ∀ i j, HasDerivAt (fun s ↦ J s i j) (C i j) 0)
    (hs : (J 0)ᵀ = J 0)
    {x : I → ℝ} {U : Matrix I I ℝ} (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1)
    (ht : A 0 = U * diagonal x * Uᵀ)
    {D : Matrix I I ℝ} {a : I → I → ℝ} (hd : data x (Uᵀ * J 0 * U) (Uᵀ * C * U) D a)
    {n : ℕ} (hn : 2 ≤ n) :
    let f := fun t ↦ (A t ^ n).trace
    HasDerivAt f ((n : ℝ) * first x a n) 0 ∧
      HasDerivAt (deriv f)
        ((n : ℝ) * work x (residue x (Uᵀ * C * U) D a) a n) 0 := by
  intro f
  have h (t : ℝ) := hasDerivAt_trace_pow (ha t) n
  obtain ⟨h1,h2⟩ := raw hn x _ _ D a hd
  constructor
  · refine (h 0).congr_deriv ?_
    rw [ht,trace_mul_conj_diag_pow U _ x hu hv,h1]
  have hf : deriv f = fun t ↦ (n : ℝ) * (J t * A t ^ (n - 1)).trace :=
    funext fun t ↦ (h t).deriv
  have hg : HasDerivAt (fun t ↦ (J t * A t ^ (n - 1)).trace)
      (C * A 0 ^ (n - 1) + J 0 * powDeriv (A 0) (J 0) (n - 1)).trace 0 :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_mul_entry hj (hasDerivAt_pow_entry (ha 0) (n-1)) i i
  rw [hf]
  refine (hg.const_mul _).congr_deriv ?_
  rw [Matrix.trace_add,ht,trace_mul_conj_diag_pow U _ x hu hv,
    trace_powDeriv_pairs U _ x hu hv hs,h2]

end Matrix

section Differentiation

private lemma prod_jet {f g : ℝ → ℝ} (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    {u v r s : ℝ} (h1 : HasDerivAt f u 0) (h2 : HasDerivAt (deriv f) v 0)
    (h3 : HasDerivAt g r 0) (h4 : HasDerivAt (deriv g) s 0) :
    HasDerivAt (deriv (fun t ↦ f t * g t)) (v * g 0 + u * r + (u * r + f 0 * s)) 0 := by
  rw [show deriv (fun t ↦ f t * g t) = fun t ↦ deriv f t * g t + f t * deriv g t by
    funext t
    exact ((df t).hasDerivAt.mul (dg t).hasDerivAt).deriv]
  refine ((h2.mul h3).add (h1.mul h4)).congr_deriv ?_
  rw [h1.deriv,h3.deriv]

variable [Fintype I] [DecidableEq I]

private lemma tilted_jet {f : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (x l : I → ℝ) (a : I → I → ℝ) (t : ℝ)
    (df : Differentiable ℝ f) (hz : f 0 = ∑ i, x i ^ n)
    (h1 : HasDerivAt f ((n : ℝ) * first x a n) 0)
    (h2 : HasDerivAt (deriv f) ((n : ℝ) * work x l a n) 0) :
    let g := fun r ↦ Real.exp ((n : ℝ) * t * r) * f r
    HasDerivAt g ((n : ℝ) * first x (center x a t) n) 0 ∧
    HasDerivAt (deriv g) ((n : ℝ) * work x l (center x a t) n) 0 := by
  intro g
  let e := fun r ↦ Real.exp ((n : ℝ) * t * r)
  have he (r : ℝ) : HasDerivAt e (e r * (n * t)) r :=
    by simpa only [e,mul_one] using ((hasDerivAt_id' r).const_mul ((n : ℝ) * t)).exp
  have he' : HasDerivAt (deriv e) (e 0 * (n * t) * (n * t)) 0 := by
    rw [show deriv e = _ from funext fun r ↦ (he r).deriv]
    exact (he 0).mul_const _
  have h0 : e 0 = 1 := by simp [e]
  constructor
  · refine ((he 0).mul h1).congr_deriv ?_
    rw [h0, first_shift x a hn hz]
    ring
  refine (prod_jet (fun r ↦ (he r).differentiableAt) df (he 0) he' h1 h2).congr_deriv ?_
  rw [h0,work_shift x l a hn hz]
  ring

private lemma exterior_jet {f g : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (x l : I → ℝ) (a : I → I → ℝ) (t : ℝ)
    (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (hz : f 0 = ∑ i, x i ^ n) (hw : g 0 = ∑ i, x i ^ (2 * n))
    (h1 : HasDerivAt f ((n : ℝ) * first x a n) 0)
    (h2 : HasDerivAt (deriv f) ((n : ℝ) * work x l a n) 0)
    (h3 : HasDerivAt g ((↑(2 * n : ℕ) : ℝ) * first x a (2 * n)) 0)
    (h4 : HasDerivAt (deriv g) ((↑(2 * n : ℕ) : ℝ) * work x l a (2 * n)) 0) :
    let h := fun r ↦ Real.exp (2 * n * t * r) * (f r ^ 2 - g r)
    Differentiable ℝ h ∧ HasDerivAt (deriv h)
      (2 * n * cost x l (center x a t) n (f 0)) 0 := by
  intro h
  let F := fun r ↦ Real.exp ((n : ℝ) * t * r) * f r
  let G := fun r ↦ Real.exp ((↑(2 * n : ℕ) : ℝ) * t * r) * g r
  have dF : Differentiable ℝ F := by unfold F; fun_prop
  have dG : Differentiable ℝ G := by unfold G; fun_prop
  have e : h = fun r ↦ F r * F r - G r := by
    funext r
    unfold h F G
    push_cast
    rw [show 2 * (n : ℝ) * t * r = n * t * r + n * t * r by ring,Real.exp_add]
    ring
  rw [e]
  refine ⟨(dF.mul dF).sub dG,?_⟩
  have d (r : ℝ) : DifferentiableAt ℝ (fun r ↦ F r * F r) r := (dF r).mul (dF r)
  rw [show deriv (fun r ↦ F r * F r - G r) =
    fun r ↦ deriv (fun r ↦ F r * F r) r - deriv G r by
      funext r; exact ((d r).hasDerivAt.sub (dG r).hasDerivAt).deriv]
  obtain ⟨hF,hF'⟩ := tilted_jet hn x l a t df hz h1 h2
  have hG' := (tilted_jet (by omega : 2 ≤ 2 * n) x l a t dg hw h3 h4).2
  refine ((prod_jet dF dF hF hF' hF hF').sub hG').congr_deriv ?_
  simp only [F,cost,mul_zero,Real.exp_zero,one_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Differentiation

section Wilson

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonRows (insertion)
open Aperanton.SliceTransferDeriv4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.WilsonSlabCluster4D (polyPartition4D_eq_trace_pow')

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (M : Fin 3 → ℕ) [∀ i, NeZero (M i)] {d : ℕ} (R : ContUnitaryRep G d)
  (k : ℕ) [DecidableEq (SliceMode M d k)] {β : ℝ}

local notation "Z" => polyPartition4D G R
local notation "𝓘" => SliceMode M d k

set_option maxHeartbeats 1600000 in
-- Identify the two derivatives on one frame at one coupling.
/-- Convexity at the cutoff and a simultaneous estimate for all signed
spectral tails, including the block of coincident eigenvalues. -/
theorem at_cutoff (hb : 0 < β) {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℝ) :
    let z := Z β k (cons4 n M)
    let w := Z β k (cons4 (2 * n) M)
    let f := fun r ↦ Real.exp (2 * n * t * r) *
      (Z (β * Real.exp r) k (cons4 n M) ^ 2 - Z (β * Real.exp r) k (cons4 (2 * n) M))
    Differentiable ℝ f ∧ DifferentiableAt ℝ (deriv f) 0 ∧ 0 ≤ deriv (deriv f) 0 ∧
    ∃ (U C D : Matrix 𝓘 𝓘 ℝ) (x : 𝓘 → ℝ) (a : 𝓘 → 𝓘 → ℝ),
      (∀ i j, HasDerivAt (fun r ↦ insertion G M R (β * Real.exp r) k i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ gramSlice G M R β (K := k) = U * diagonal x * Uᵀ ∧
      (∀ i, 0 ≤ x i) ∧ D = Uᵀ * diagonal (fun i : 𝓘 ↦ (sliceModeDeg i : ℝ)) * U ∧
      let B := Uᵀ * insertion G M R β k * U
      let H := Uᵀ * C * U
      let b := center x a t
      data x B H D a ∧ deriv (deriv f) 0 = 2 * n * cost x (residue x H D a) b n z ∧
      ∀ u v : ℝ, 1 ≤ u → u < v → v ≤ n →
        (∀ i j, u < weight n (x i) (x j) → v ≤ weight n (x i) (x j)) →
        2 * n * (v * z ^ 2 * tail x b n z w u) ≤ deriv (deriv f) 0 := by
  intro z w f
  let A := fun r ↦ gramSlice G M R (β * Real.exp r) (K := k)
  let J := fun r ↦ insertion G M R (β * Real.exp r) k
  have h0 (r : ℝ) := mul_pos hb (Real.exp_pos r)
  have hA (r : ℝ) (i j : 𝓘) : HasDerivAt (fun s ↦ A s i j) (J r i j) r := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M (K := k) R
      (h0 r)).2.2.2 i j
    exact (h.comp r ((Real.hasDerivAt_exp r).const_mul β)).congr_deriv (mul_comm _ _)
  have hS : (J 0)ᵀ = J 0 := by
    have h := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M (K := k) R
      (h0 0)).2.2.1
    unfold J insertion
    rw [Matrix.transpose_smul, ← Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
  obtain ⟨_,_,U,C,x,_,_,hc,hu,hv,ht,hx,hz,hw,hZ,hW,_⟩ :=
    WilsonContrast.polynomial G M R k hb hn
  obtain ⟨D,a,eqD,hd⟩ := wilson_data G M R k hb U C x hu hv ht hx hc
  have eq : A 0 = gramSlice G M R β (K := k) := by simp [A]
  have eqJ : J 0 = insertion G M R β k := by simp [J]
  have hr := @jet 𝓘 _ _ A J C hA hc hS x U hu hv (eq.trans ht) D a (by rw [eqJ]; exact hd)
  have diff (q : ℕ) : Differentiable ℝ (fun r ↦ (A r ^ q).trace) :=
    fun r ↦ (hasDerivAt_trace_pow (hA r) q).differentiableAt
  have e := exterior_jet hn x (residue x (Uᵀ * C * U) D a) a t (diff n) (diff (2 * n))
    (by rw [eq]; exact hZ) (by rw [eq]; exact hW)
    (hr hn).1 (hr hn).2 (hr (by omega : 2 ≤ 2 * n)).1 (hr (by omega : 2 ≤ 2 * n)).2
  have hf : f = fun r ↦ Real.exp (2 * n * t * r) *
      ((A r ^ n).trace ^ 2 - (A r ^ (2 * n)).trace) := by
    funext r
    unfold f A
    rw [polyPartition4D_eq_trace_pow' G R (h0 r).le,polyPartition4D_eq_trace_pow' G R (h0 r).le]
  have ez : z = (gramSlice G M R β (K := k) ^ n).trace :=
    polyPartition4D_eq_trace_pow' G R hb.le n M
  have ew : w = (gramSlice G M R β (K := k) ^ (2 * n)).trace :=
    polyPartition4D_eq_trace_pow' G R hb.le (2 * n) M
  dsimp only at e
  rw [hf,ez,ew]
  have he := e.2.deriv
  rw [eq] at he
  refine ⟨e.1,e.2.differentiableAt,?_,U,C,D,x,a,hc,hu,hv,ht,hx,eqD,hd,he,?_⟩
  · rw [he]
    exact mul_nonneg (by positivity) (cost_nonneg hx hd.2.2.2.2 _ hn hZ)
  intro u v hu' huv hv' hs
  rw [he]
  exact mul_le_mul_of_nonneg_left (tail_le hx hd.2.2.2.2 _ hn hz hw hZ hW hu' huv hv' hs)
    (by positivity)

omit [DecidableEq (SliceMode M d k)] in
open scoped Classical in
/-- Every exponential tilt of the two-copy difference is convex in log coupling. -/
theorem tilted_convex (hb : 0 < β) {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.exp (c * r) *
      (Z (β * Real.exp r) k (cons4 n M) ^ 2 - Z (β * Real.exp r) k (cons4 (2 * n) M))) := by
  let f := fun r : ℝ ↦ Real.exp (c * r) *
    (Z (β * Real.exp r) k (cons4 n M) ^ 2 - Z (β * Real.exp r) k (cons4 (2 * n) M))
  have he (r : ℝ) : DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      0 ≤ deriv (deriv f) r := by
    obtain ⟨h1,h2,h3,_⟩ := at_cutoff G M R k (mul_pos hb (Real.exp_pos r)) hn
      (c / (2 * n))
    have h0 : 2 * (n : ℝ) * (c / (2 * n)) = c := mul_div_cancel₀ _ (by positivity)
    rw [h0] at h1 h2 h3
    let g := fun s ↦ f (r + s)
    have h : HasDerivAt g (Real.exp (c * r) * deriv
        (fun s ↦ Real.exp (c * s) *
          (Z (β * Real.exp r * Real.exp s) k (cons4 n M) ^ 2 -
           Z (β * Real.exp r * Real.exp s) k (cons4 (2 * n) M))) 0) 0 := by
      have hf := (h1 0).hasDerivAt.const_mul (Real.exp (c * r))
      apply hf.congr_of_eventuallyEq
      filter_upwards with s
      simp only [g,f,Real.exp_add,mul_add,mul_assoc]
    have eg : g = fun s ↦ Real.exp (c * r) * (Real.exp (c * s) *
          (Z (β * Real.exp r * Real.exp s) k (cons4 n M) ^ 2 -
           Z (β * Real.exp r * Real.exp s) k (cons4 (2 * n) M))) := by
      funext s
      simp only [g,f,Real.exp_add,mul_add,mul_assoc]
    have ht : DifferentiableAt ℝ (deriv g) 0 ∧ 0 ≤ deriv (deriv g) 0 := by
      rw [eg,show ∀ p : ℝ → ℝ, Differentiable ℝ p →
        deriv (fun s ↦ Real.exp (c * r) * p s) = fun s ↦ Real.exp (c * r) * deriv p s from
          fun _ hp ↦ funext fun s ↦ ((hp s).hasDerivAt.const_mul _).deriv]
      · exact ⟨(h2.hasDerivAt.const_mul _).differentiableAt,
          ((mul_nonneg (Real.exp_pos _).le h3).trans_eq
            (h2.hasDerivAt.const_mul _).deriv.symm)⟩
      · exact h1
    have shift (p : ℝ → ℝ) (hd : DifferentiableAt ℝ (fun s ↦ p (r + s)) 0) :
        DifferentiableAt ℝ p r := by
      have hh : DifferentiableAt ℝ (fun s ↦ p (r + s)) (r + -r) := by simpa using hd
      apply (hh.hasDerivAt.comp_add_const r (-r)).differentiableAt.congr_of_eventuallyEq
      filter_upwards with y
      simp
    have ed : deriv g = fun s ↦ deriv f (r + s) := funext fun s ↦ deriv_comp_const_add f r s
    rw [ed,deriv_comp_const_add,add_zero] at ht
    exact ⟨shift f h.differentiableAt,shift _ ht.1,ht.2⟩
  exact convexOn_of_deriv2_nonneg' convex_univ (fun r _ ↦ (he r).1.differentiableWithinAt)
    (fun r _ ↦ (he r).2.1.differentiableWithinAt) (fun r _ ↦ (he r).2.2)

end Wilson
end
end Aperanton.WilsonExterior

namespace Aperanton.WilsonExterior

noncomputable section
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TraceRung (slice4)
open Aperanton.WilsonEndDisc (centred second_dominates height)
open Aperanton.WilsonInterior (loss)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open private real_num ratio entire_centred from
  Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "Z" => wilsonPartition4D G χ
local notation "A" => swapDefect4D G χ

variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "m" => fun t : ℝ ↦ Klitys.meanActionFull χ t (2 * N)

/-- The physical difference after restoring the common Taylor shift and
centering has a convex tilt for every real exponent. -/
theorem all_tilts {β : ℝ} (hb : 0 < β) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 10000 * (N : ℝ) ^ 4 ∧ ∀ c : ℝ,
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (c * t) *
        (Real.exp (L * (β * Real.exp t - β)) *
          (centred N β (m β) (↑(β * Real.exp t))).re)) := by
  classical
  have hN := NeZero.pos N
  exact WilsonTieDial.real_convex N hb fun k ↦
    tilted_convex G (slice4 N) su2FundRep k hb (by omega : 2 ≤ 2 * N)

private theorem real_value {x : ℝ} (hx : 0 ≤ x) (β : ℝ) :
    let y := centred N β (m β) (x : ℂ)
    ‖y‖ = y.re ∧ y.re =
      Real.exp (m β * (β - x)) * ((1 - Real.exp (-A x (2 * N))) * Z x H ^ 2) := by
  have hd : 0 ≤ 1 - Real.exp (-A x (2 * N)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  dsimp only
  rw [centred, real_num, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,Real.norm_eq_abs,
    ratio N hx, ← one_sub_mul,abs_of_nonneg (by positivity)]
  exact ⟨rfl,rfl⟩

/-- At the admissible heat times the squared inverse radius is multiplied
by the defect at the point of evaluation, with no shifted maximum. -/
theorem curvature (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N) {β a : ℝ}
    (hb : 2 * 64 ^ j ≤ β) (he : A β (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1)
    (hn : height a ≤ N) (hlim : β * 16 ^ j * height a ≤ (N : ℝ) ^ 4) :
    weightedShift N β ≤ 512 * a * Real.exp 9 *
      (10 ^ 10 * (N : ℝ) ^ 4 / (β * 4 ^ j)) ^ 2 * loss (height a) ^ 2 := by
  let T := height a
  have ht : 1 ≤ T := by
    unfold T height
    linarith only [Real.log_nonpos ha.le hu]
  have he' : Real.exp (-T) ≤ a := by
    rw [← Real.le_log_iff_exp_le ha]
    unfold T height
    linarith
  let M := Z β H ^ 2
  have hm : 0 < M := pow_pos (wilsonPartition4D_pos G
    su2GaugeCarrier.continuous_wilsonPlaq β H) 2
  let P := 10 ^ 10 * (N : ℝ) ^ 4 / (β * 4 ^ j)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨L,hL,hL',hc⟩ := all_tilts N hp
  obtain ⟨hP,hr,hr',hd⟩ := WilsonTieRadius.disk N hN hj hb ht hn hlim
  have hq : L * (T / P) ^ 2 ≤ β * T :=
    (mul_le_mul_of_nonneg_right hL' (sq_nonneg _)).trans hr'
  have h0 : (centred N β (m β) (β : ℂ)).re ≤ M * a := by
    rw [(real_value N hp.le β).2,he,sub_self,mul_zero,Real.exp_zero,one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-a)]) hm.le
  have h := WilsonTieBarrier.second hp hP hm ha ht he' hL hr hq (entire_centred N β (m β))
    hd (fun x hx ↦ (real_value N (by linarith only [hr,(abs_le.mp hx).1]) β).1) h0 hc
  have hh := @second_dominates N _ β (m β) hp (by simp)
  apply le_of_mul_le_mul_left _ hm
  exact (hh.trans ((Complex.re_le_norm _).trans h)).trans_eq (by ring)

/-- The physical weighted estimate at the original coupling. -/
theorem weighted (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N) {β a : ℝ}
    (hb : 2 * 64 ^ j ≤ β) (he : A β (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1)
    (hn : height a ≤ N) (hlim : β * 16 ^ j * height a ≤ (N : ℝ) ^ 4) :
    factor a * weightedShift N β ≤ 512 * Real.exp 9 *
      (10 ^ 10 * (N : ℝ) ^ 4 * a * Real.log a * loss (height a) / (β * 4 ^ j)) ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (curvature N hN hj hb he ha hu hn hlim)
    (show 0 ≤ factor a from mul_nonneg ha.le (sq_nonneg _))).trans_eq ?_
  unfold factor
  ring

open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D
open private high from Aperanton.InteriorEstimateForTheSignedWilsonCovariance4D

omit [NeZero N] in
private theorem select_heat {β T X : ℝ} (hb : 2 ≤ β) (hc : β ≤ (N : ℝ) ^ 3)
    (ht : 1 ≤ T) (hn : T ≤ N) (h₁ : X ^ 3 ≤ β ^ 4)
    (h₂ : X ^ 2 * T ≤ β * (N : ℝ) ^ 4) :
    ∃ j : ℕ, 2 ^ j ≤ N ∧ 2 * 64 ^ j ≤ β ∧ β * 16 ^ j * T ≤ (N : ℝ) ^ 4 ∧
      X ≤ 8 * (β * 4 ^ j) := by
  have hp : 0 < β := by linarith
  have hN : 1 ≤ (N : ℝ) := ht.trans hn
  rcases le_total X (2 * β) with h|h
  · refine ⟨0, by simpa using (show 1 ≤ N by exact_mod_cast hN), by simpa, ?_, ?_⟩
    · rw [pow_zero,mul_one,show (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * N by ring]
      exact mul_le_mul hc hn (by linarith) (by positivity)
    · rw [pow_zero]
      linarith
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div (by positivity : 0 < 2 * β)).mpr h)
    (show (1 : ℝ) < 4 by norm_num)
  rw [le_div_iff₀ (by positivity)] at hj
  rw [div_lt_iff₀ (by positivity),pow_succ] at hj'
  have hb' : 2 * 64 ^ j ≤ β := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 3)
    rw [show (64 : ℝ) ^ j = ((4 : ℝ) ^ j) ^ 3 by
      rw [← pow_mul,mul_comm j 3,pow_mul]; norm_num]
    linarith only [pow_le_pow_left₀ (by positivity) hj 3, h₁, pow_nonneg hp.le 4]
  have hside : (2 : ℝ) ^ j ≤ N := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← pow_mul,mul_comm j 3,pow_mul]
    norm_num
    linarith only [hb',hc,pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8)
      (by norm_num : (8 : ℝ) ≤ 64) j,show 0 ≤ (64 : ℝ) ^ j by positivity]
  refine ⟨j,by exact_mod_cast hside,hb',?_,by linarith only [hj']⟩
  apply le_of_mul_le_mul_left _ hp
  rw [show (16 : ℝ) ^ j = ((4 : ℝ) ^ j) ^ 2 by
    rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2)
    (zero_le_one.trans ht),h₂,mul_nonneg hp.le (pow_nonneg (Nat.cast_nonneg N) 4)]

/-- A single numerical upper bound, with no choice of heat scale in the hypotheses.
The two tests concern the value of the defect alone at the given side and coupling. -/
theorem uniform (hN : 8 ≤ N) {β a : ℝ} (hb : 1 / 10 ≤ β)
    (he : A β (2 * N) = a) (ha : 0 < a) (hu : a ≤ 1 / 40)
    (h₁ : ((N : ℝ) ^ 4 * a * |Real.log a| * loss (height a)) ^ 3 ≤ β ^ 4)
    (h₂ : (N : ℝ) ^ 9 < β ^ 5 →
      ((N : ℝ) ^ 4 * a * |Real.log a| * loss (height a)) ^ 2 * height a ≤
      β * (N : ℝ) ^ 4) :
    factor a * weightedShift N β ≤ 10 ^ 25 * Real.exp 9 := by
  have hp : 0 < β := by linarith
  have hf := weight_le ha (by linarith)
  have hf' : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  have ht : 1 ≤ height a := by
    unfold height
    linarith only [Real.log_nonpos ha.le (show a ≤ 1 by linarith)]
  have hl : 1 ≤ loss (height a) := by
    unfold loss
    linarith only [Real.log_nonneg (show 1 ≤ 1 + height a by linarith)]
  have hl' := zero_le_one.trans hl
  have hexp : 1 ≤ Real.exp 9 := Real.one_le_exp_iff.mpr (by norm_num)
  rcases le_total (N : ℝ) (height a) with hn|hn
  · have hh := high N hp he ha hu hn hN
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hf',hf,hexp]
  rcases le_total ((N : ℝ) ^ 3) β with hc|hc
  · have hh := WilsonRowVariation.cubic N (by omega) hc
    linarith only [mul_le_mul_of_nonneg_left hh hf',hf,hexp]
  let X := (N : ℝ) ^ 4 * a * |Real.log a| * loss (height a)
  rcases le_total β 2 with hs|hs
  · have hx : X ≤ 3 := by
      apply (pow_le_pow_iff_left₀ (by unfold X; positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
      change X ^ 3 ≤ _ at h₁
      linarith only [h₁, pow_le_pow_left₀ hp.le hs 4]
    have hh : |(N : ℝ) ^ 4 * a * Real.log a| ≤ 3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 4 * a)]
      exact (le_mul_of_one_le_right (by positivity) hl).trans hx
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    refine (WilsonCurvature.signed N hN hb he ha hu).trans (max_le ?_ ?_)
    · linarith only [hf,hexp]
    · linarith only [hsq,hexp]
  have hX : X ^ 2 * height a ≤ β * (N : ℝ) ^ 4 := by
    rcases lt_or_ge ((N : ℝ) ^ 9) (β ^ 5) with h|h
    · exact h₂ h
    have ht' := zero_le_one.trans ht
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    have hx : 0 ≤ X := by unfold X; positivity
    change X ^ 3 ≤ _ at h₁
    have hq := mul_le_mul (pow_le_pow_left₀ (pow_nonneg hx 3) h₁ 2)
      (pow_le_pow_left₀ ht' hn 3) (by positivity) (by positivity)
    linarith only [hq,mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ β ^ 3 * (N : ℝ) ^ 3)]
  obtain ⟨j,hj,hb',hlim,hx⟩ := select_heat N hs hc ht hn h₁ hX
  refine (weighted N (by omega) hj hb' he ha (by linarith) hn hlim).trans ?_
  have hh : |10 ^ 10 * (N : ℝ) ^ 4 * a * Real.log a * loss (height a) / (β * 4 ^ j)| ≤
      8 * 10 ^ 10 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < β * 4 ^ j),
      abs_mul,abs_of_nonneg hl',abs_mul,abs_of_nonneg (by positivity :
        0 ≤ 10 ^ 10 * (N : ℝ) ^ 4 * a),div_le_iff₀ (by positivity)]
    linarith only [hx]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hsq
  linarith only [mul_le_mul_of_nonneg_left hsq (Real.exp_pos 9).le, Real.exp_pos 9]

end
end Aperanton.WilsonExterior
