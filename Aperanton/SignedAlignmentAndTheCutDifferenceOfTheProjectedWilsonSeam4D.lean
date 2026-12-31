/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D

/-!
# Signed alignment on Wilson crossings

Every admissible cut gives the same pairing against one contrast on
the same two boundary slices. The difference of two readings belongs
to its orthogonal complement. Project it out before taking any bound.
The resulting identity splits the loss in the signed angular response
into three nonnegative terms on the original Wilson law.
-/

namespace Aperanton.SignedAlignmentAndTheCutDifferenceOfTheProjectedWilsonSeam4D

open Finset Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
  (seam seam_cov)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (contrast contrast_cont contrast_mean contrast_bound axisLoss axisLoss_nonneg
   axisLoss_eq_defect reading reading_cont projected_seam midpoint_local)
open Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D
  (reflectedPair reflectedPair_eq reflectedPair_nn slope_pair density density_cont arc)
open Aperanton.Klitys (defectSlope continuous_defectSlope hasDerivAt_swapDefect4D)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "C" => su2GaugeCarrier
local notation "E" => ymExpect4D G χ
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

def radius (L : ℕ) (t : ℝ) := Real.sqrt (Real.exp (A t L / 2) - 1)

def response (L : ℕ) (t : ℝ) := defectSlope χ t L / radius L t

variable {m n a b : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S
local notation "Ω" => (Link4D P → G)
local notation "F" => midpointPlaqSum G χ m
local notation "V" => (16 * ((m+1 : ℕ) : ℝ) ^ 4)

def signal (hp : 0 < m) (n a : ℕ) (t : ℝ) (U : Ω) :=
  reading t a n (F hp) U - E t P (F hp)

private theorem signal_cont (hp : 0 < m) (n a : ℕ) (t : ℝ) :
    Continuous (signal hp n a t) :=
  (reading_cont t a n (continuous_sitePlaqSum G (continuous_charPlaq G su2FundRep) _)).sub
    continuous_const

theorem signed_pair (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    defectSlope χ t (m+1) =
      -V * E t P (fun U ↦ contrast C t S n (m+1) U * signal hp n a t U) := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (F hp) := continuous_sitePlaqSum G hc _
  have hX : Continuous (contrast C t S n (m+1)) := contrast_cont C t S n (m+1)
  have hz : E t P (contrast C t S n (m+1)) = 0 := contrast_mean C t S n (m+1) (by omega)
  have he : E t P (fun U ↦ contrast C t S n (m+1) U * signal hp n a t U) =
      E t P (fun U ↦ seam m t U * F hp U) := by
    rw [projected_seam ht hm ha (by omega) hf (midpoint_local hm hp ha ha')]
    have h₁ : Continuous (fun U ↦ contrast C t S n (m+1) U * reading t a n (F hp) U) :=
      hX.mul (reading_cont t a n hf)
    have h₂ : Continuous (fun U ↦ E t P (F hp) * contrast C t S n (m+1) U) :=
      continuous_const.mul hX
    have h (U : Ω) : contrast C t S n (m+1) U * signal hp n a t U =
        contrast C t S n (m+1) U * reading t a n (F hp) U -
          E t P (F hp) * contrast C t S n (m+1) U := by unfold signal; ring
    simp_rw [h]
    rw [ymExpect4D_sub G hc t P h₁ h₂,ymExpect4D_const_mul,hz,mul_zero,sub_zero]
  rw [he,defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint G hc ht hp,
    seam_cov ht hf]
  ring

def changeOfCut (hp : 0 < m) (n a b : ℕ) (t : ℝ) (U : Ω) :=
  signal hp n a t U - signal hp n b t U

theorem cut_orthogonal (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    (hb : 0 < b) (hb' : b ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    E t P (fun U ↦ contrast C t S n (m+1) U * changeOfCut hp n a b t U) = 0 := by
  have hX : Continuous (contrast C t S n (m+1)) := contrast_cont C t S n (m+1)
  have h (i : ℕ) : Continuous (fun U ↦ contrast C t S n (m+1) U * signal hp n i t U) :=
    hX.mul (signal_cont hp n i t)
  unfold changeOfCut
  simp_rw [mul_sub]
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t P (h a) (h b),sub_eq_zero]
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : V ≠ 0))
    ((signed_pair hm hp ha ha' ht).symm.trans (signed_pair hm hp hb hb' ht))

private theorem square_sum (t : ℝ) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (u v : ℝ) :
    E t P (fun U ↦ (u * f U + v * g U)^2) =
      u^2 * E t P (fun U ↦ f U^2) + v^2 * E t P (fun U ↦ g U^2) +
        (2*u*v) * E t P (fun U ↦ f U * g U) := by
  have hc := continuous_charPlaq G su2FundRep
  have h₁ : Continuous (fun U ↦ u^2 * f U^2) := continuous_const.mul (hf.pow 2)
  have h₂ : Continuous (fun U ↦ v^2 * g U^2) := continuous_const.mul (hg.pow 2)
  have h₃ : Continuous (fun U ↦ (2*u*v) * (f U * g U)) := continuous_const.mul (hf.mul hg)
  have h₄ : Continuous (fun U ↦ u^2 * f U^2 + v^2 * g U^2) := h₁.add h₂
  have h (U : Ω) : (u * f U + v * g U)^2 =
      u^2 * f U^2 + v^2 * g U^2 + (2*u*v) * (f U * g U) := by ring
  simp_rw [h]
  rw [ymExpect4D_add G hc t P h₄ h₃,ymExpect4D_add G hc t P h₁ h₂]
  simp_rw [ymExpect4D_const_mul]

def cutGain (hp : 0 < m) (n a b : ℕ) (t : ℝ) :=
  (E t P (fun U ↦ signal hp n a t U * changeOfCut hp n a b t U))^2 /
    E t P (fun U ↦ changeOfCut hp n a b t U ^ 2)

def adjusted (hp : 0 < m) (n a b : ℕ) (t : ℝ) (U : Ω) :=
  let f := signal hp n a t
  let g := changeOfCut hp n a b t
  f U - (E t P (fun W ↦ f W * g W) / E t P (fun W ↦ g W^2)) * g U

theorem gain_nn (hp : 0 < m) (n a b : ℕ) (t : ℝ) : 0 ≤ cutGain hp n a b t :=
  div_nonneg (sq_nonneg _) (ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t P
    fun _ ↦ sq_nonneg _)

private theorem proj_algebra (x y z : ℝ) :
    1^2 * x + (-(y/z))^2 * z + 2 * 1 * (-(y/z)) * y = x - y^2 / z := by
  by_cases h : z = 0
  · simp [h]
  field_simp
  ring

theorem adjusted_square (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    (b : ℕ) (t : ℝ) :
    E t P (fun U ↦ adjusted hp n a b t U ^ 2) =
      reflectedPair hp a t - cutGain hp n a b t := by
  have hg : Continuous (changeOfCut hp n a b t) :=
    (signal_cont hp n a t).sub (signal_cont hp n b t)
  let y := E t P (fun U ↦ signal hp n a t U * changeOfCut hp n a b t U)
  let z := E t P (fun U ↦ changeOfCut hp n a b t U ^ 2)
  have h := square_sum t (signal_cont hp n a t) hg 1 (-(y/z))
  rw [proj_algebra] at h
  simp only [one_mul,neg_mul,← sub_eq_add_neg] at h
  rw [reflectedPair_eq hm hp ha ha']
  exact h

private theorem adjusted_cont (hp : 0 < m) (n a b : ℕ) (t : ℝ) :
    Continuous (adjusted hp n a b t) :=
  (signal_cont hp n a t).sub (continuous_const.mul
    ((signal_cont hp n a t).sub (signal_cont hp n b t)))

theorem adjusted_pair (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    (hb : 0 < b) (hb' : b ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    defectSlope χ t (m+1) =
      -V * E t P (fun U ↦ contrast C t S n (m+1) U * adjusted hp n a b t U) := by
  have hX : Continuous (contrast C t S n (m+1)) := contrast_cont C t S n (m+1)
  have hg : Continuous (changeOfCut hp n a b t) :=
    (signal_cont hp n a t).sub (signal_cont hp n b t)
  let c := E t P (fun U ↦ signal hp n a t U * changeOfCut hp n a b t U) /
    E t P (fun U ↦ changeOfCut hp n a b t U ^ 2)
  have h₁ : Continuous (fun U ↦ contrast C t S n (m+1) U * signal hp n a t U) :=
    hX.mul (signal_cont hp n a t)
  have h₂ : Continuous (fun U ↦ c * (contrast C t S n (m+1) U * changeOfCut hp n a b t U)) :=
    continuous_const.mul (hX.mul hg)
  have h (U : Ω) : contrast C t S n (m+1) U * adjusted hp n a b t U =
      contrast C t S n (m+1) U * signal hp n a t U -
        c * (contrast C t S n (m+1) U * changeOfCut hp n a b t U) := by
    change _ * (_ - c * _) = _
    ring
  simp_rw [h]
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t P h₁ h₂,ymExpect4D_const_mul,
    cut_orthogonal hm hp ha ha' hb hb' ht,mul_zero,sub_zero]
  exact signed_pair hm hp ha ha' ht

open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
  (ymExpect4D_cauchy_schwarz_sq)

private theorem least_square {x y z : ℝ} (hz : 0 ≤ z) (h : y ^ 2 ≤ x * z) (r : ℝ) :
    x - y^2 / z ≤ x + r^2 * z + 2*r*y := by
  rcases hz.eq_or_lt with he|hp
  · rw [← he,mul_zero] at h
    have hy : y = 0 := by nlinarith
    simp [← he,hy]
  rw [sub_le_comm,le_div_iff₀ hp]
  nlinarith only [sq_nonneg (r*z+y)]

/-- The adjusted reading has the least second moment among all signed
affine combinations of the two readings, without a nondegeneracy condition. -/
theorem optimal_cut (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    (b : ℕ) (t r : ℝ) :
    reflectedPair hp a t - cutGain hp n a b t ≤
      E t P (fun U ↦ ((1+r) * signal hp n a t U - r * signal hp n b t U)^2) := by
  have hc := continuous_charPlaq G su2FundRep
  have hd : Continuous (changeOfCut hp n a b t) :=
    (signal_cont hp n a t).sub (signal_cont hp n b t)
  have h := ymExpect4D_cauchy_schwarz_sq hc t (signal_cont hp n a t) hd
  have he (U : Ω) : (1+r) * signal hp n a t U - r * signal hp n b t U =
      1 * signal hp n a t U + r * changeOfCut hp n a b t U := by unfold changeOfCut; ring
  simp_rw [he]
  rw [square_sum t (signal_cont hp n a t) hd,one_pow,one_mul,mul_one,
    reflectedPair_eq hm hp ha ha']
  exact least_square (ymExpect4D_nonneg G hc t P fun _ ↦ sq_nonneg _) h r

theorem slope_after_projection (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    (hb : 0 < b) (hb' : b ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    defectSlope χ t (m+1) ^ 2 ≤
      V^2 * ((Real.exp ((A t (m+1) - axisLoss C t S (2*(m+1))) / 2) - 1) *
        (reflectedPair hp a t - cutGain hp n a b t)) := by
  have hc := continuous_charPlaq G su2FundRep
  have hX : Continuous (contrast C t S n (m+1)) := contrast_cont C t S n (m+1)
  have h := ymExpect4D_cauchy_schwarz_sq hc t hX (adjusted_cont hp n a b t)
  have hu := contrast_bound C t S n (m+1) (by omega)
  rw [axisLoss_eq_defect (m := m) ht] at hu
  rw [adjusted_pair hm hp ha ha' hb hb' ht,mul_pow,neg_sq,← adjusted_square hm hp ha ha']
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hu
    (ymExpect4D_nonneg G hc t P fun _ ↦ sq_nonneg _))) (sq_nonneg _)

def alignment (hp : 0 < m) (n a b : ℕ) (r t : ℝ) :=
  let q := (radius (m+1) t)⁻¹
  let f := contrast C t S n (m+1)
  (1 - q^2 * E t P (fun U ↦ f U^2)) + (r * V)^2 * cutGain hp n a b t +
    E t P (fun U ↦ (q * f U + r * V * adjusted hp n a b t U)^2)

theorem radius_sq (L : ℕ) (t : ℝ) :
    radius L t ^ 2 = Real.exp (A t L / 2) - 1 :=
  Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) (by norm_num))))

theorem gain_le_alignment (hm : m = n + n + 1) (hp : 0 < m) (a b : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    (r * V)^2 * cutGain hp n a b t ≤ alignment hp n a b r t := by
  have he : E t P (fun U ↦ contrast C t S n (m+1) U ^ 2) ≤ radius (m+1) t ^ 2 := by
    rw [radius_sq]
    refine (contrast_bound C t S n (m+1) (by omega)).trans ?_
    rw [axisLoss_eq_defect (m := m) ht]
    exact sub_le_sub (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sub_le_self _ (axisLoss_nonneg C t S m (2*(m+1)) (by omega))) (by norm_num))) le_rfl
  have hu : (radius (m+1) t)⁻¹ ^ 2 * radius (m+1) t ^ 2 ≤ 1 := by
    by_cases hz : radius (m+1) t = 0
    · simp [hz]
    rw [← mul_pow,inv_mul_cancel₀ hz,one_pow]
  refine le_trans (le_add_of_nonneg_left
    (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans hu))) ?_
  exact le_add_of_nonneg_right
    (ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t P fun _ ↦ sq_nonneg _)

theorem alignment_identity (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    (hb : 0 < b) (hb' : b ≤ n) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    alignment hp n a b r t =
      1 + (r * V)^2 * reflectedPair hp a t - 2 * r * response (m+1) t := by
  have hc : Continuous (contrast C t S n (m+1)) := contrast_cont C t S n (m+1)
  unfold alignment response
  dsimp only
  rw [square_sum t hc (adjusted_cont hp n a b t),adjusted_square hm hp ha ha',
    adjusted_pair hm hp ha ha' hb hb' ht]
  ring

open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D (wilsonAngle)

private theorem arc_deriv {f : ℝ → ℝ} {t p : ℝ} (hd : HasDerivAt f p t)
    (h : 0 < f t) :
    HasDerivAt (fun x ↦ arc (f x)) (p / Real.sqrt (Real.exp (f t / 2) - 1)) t := by
  let u := Real.exp (-(f t / 2) / 2)
  have hu : 0 < u := Real.exp_pos _
  have hl : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hh : u^2 = Real.exp (-(f t / 2)) := by
    unfold u
    rw [sq,← Real.exp_add,add_halves]
  have he : 1 - u^2 = u^2 * (Real.exp (f t / 2) - 1) := by
    rw [mul_sub,mul_one,hh,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have ha := ((Real.hasDerivAt_arccos (show u ≠ -1 by linarith) hl.ne).comp t
    (((hd.div_const 2).neg.div_const 2).exp)).const_mul 4
  have eq : p / Real.sqrt (Real.exp (f t / 2) - 1) =
      4 * (-(1 / Real.sqrt (1 - u^2)) * (u * (-(p/2) / 2))) := by
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hu.le]
    have hp : 0 < Real.exp (f t / 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    field_simp
    ring
  rw [eq]
  exact ha

private def offset (L : ℕ) (ε t : ℝ) := Real.sqrt (Real.exp ((A t L + ε) / 2) - 1)

private theorem offset_cont (L : ℕ) (ε : ℝ) : Continuous (offset L ε) := by
  have hc := Ekpyrosis.continuous_swapDefect4D G su2GaugeCarrier.continuous_wilsonPlaq L
  exact ((Real.continuous_exp.comp ((hc.add continuous_const).div_const 2)).sub
    continuous_const).sqrt

private theorem offset_pos (L : ℕ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < offset L ε t := by
  have h : 0 ≤ A t L := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  exact Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

private theorem slope_le (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    |defectSlope χ t (m+1)| ≤ radius (m+1) t * density hp a t := by
  have hr := reflectedPair_nn hm hp ha ha' t
  have hl := axisLoss_nonneg C t S m (2*(m+1)) (by omega)
  refine le_of_sq_le_sq ?_ (by unfold radius density; positivity)
  rw [sq_abs,mul_pow,radius_sq,density,mul_pow V,Real.sq_sqrt hr,mul_left_comm]
  exact (slope_pair hm hp ha ha' ht).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_sub (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (sub_le_self _ hl) (by norm_num))) le_rfl) hr) (sq_nonneg _))

private theorem div_le {p u v d : ℝ} (hp : |p| ≤ u * d) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hv : u ≤ v) : ‖p / v‖ ≤ d := by
  by_cases hz : v = 0
  · simpa [hz] using hd
  have hv' := lt_of_le_of_ne (hu.trans hv) (Ne.symm hz)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hv',div_le_iff₀ hv',mul_comm d]
  exact hp.trans (mul_le_mul_of_nonneg_right hv hd)

private theorem speed_bound (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖defectSlope χ t (m+1) / offset (m+1) ε t‖ ≤ density hp a t :=
  div_le (slope_le hm hp ha ha' ht) (by unfold density; positivity) (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (sub_le_sub (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hε) (by norm_num))) le_rfl))

private theorem response_integrable (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a)
    (ha' : a ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (response (m+1)) volume x y := by
  have hc : Continuous (radius (m+1)) := by
    rw [show radius (m+1) = offset (m+1) 0 by funext t; simp [offset,radius]]
    exact offset_cont _ _
  have hM : Measurable (response (m+1)) :=
    (continuous_defectSlope (continuous_charPlaq G su2FundRep) _).measurable.div hc.measurable
  refine ((density_cont hp a).intervalIntegrable x y).mono_fun' hM.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le hxy]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_le (slope_le hm hp ha ha' (hx.trans ht.1).le) (by unfold density; positivity)
    (Real.sqrt_nonneg _) le_rfl

/-- The signed response integrates exactly, including across zeros of the defect. -/
theorem arc_integral (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a) (ha' : a ≤ n)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (∫ t in x..y, response (m+1) t) = arc (A y (m+1)) - arc (A x (m+1)) := by
  let p (t : ℝ) := defectSlope χ t (m+1)
  let g (ε t : ℝ) := p t / offset (m+1) ε t
  let f (ε t : ℝ) := arc (A t (m+1) + ε)
  have hg {ε : ℝ} (he : 0 < ε) : Continuous (g ε) :=
    (continuous_defectSlope (continuous_charPlaq G su2FundRep) _).div (offset_cont _ ε)
      (fun t ↦ (offset_pos _ he t).ne')
  have ht (t : ℝ) (h : t ∈ Set.uIoc x y) : 0 < t := by
    rw [Set.uIoc_of_le hxy] at h
    exact hx.trans h.1
  have hc : Tendsto (fun ε ↦ ∫ t in x..y, g ε t) (𝓝[>] 0)
      (𝓝 (∫ t in x..y, response (m+1) t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (density hp a)
      ?_ ?_ ((density_cont hp a).intervalIntegrable x y) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hg hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun t h ↦
        speed_bound hm hp ha ha' (ht t h).le (le_of_lt hε)
    refine Eventually.of_forall fun t h ↦ ?_
    by_cases hz : radius (m+1) t = 0
    · have hl := slope_le hm hp ha ha' (ht t h).le
      rw [hz,zero_mul,abs_nonpos_iff] at hl
      simp only [g,p,response,hl,zero_div]
      exact tendsto_const_nhds
    have hu : Continuous (fun ε ↦ offset (m+1) ε t) := by unfold offset; fun_prop
    have hv : Tendsto (fun ε ↦ offset (m+1) ε t) (𝓝[>] 0) (𝓝 (radius (m+1) t)) := by
      simpa only [offset,radius,add_zero] using
        (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact tendsto_const_nhds.div hv hz
  have hf (t : ℝ) : Tendsto (fun ε ↦ f ε t) (𝓝[>] 0) (𝓝 (arc (A t (m+1)))) := by
    have h : Continuous (fun ε ↦ f ε t) := by unfold f arc wilsonAngle; fun_prop
    simpa only [f,add_zero] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_nhds_unique hc (((hf y).sub (hf x)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ε) ?_
    ((hg hε).intervalIntegrable x y)).symm
  intro t h
  rw [Set.uIcc_of_le hxy] at h
  exact arc_deriv ((hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
    (hx.trans_le h.1) (Nat.succ_pos m)).add_const ε)
    (add_pos_of_nonneg_of_pos (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) hε)

open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (samples first coefficients drift time_identity time_deriv cap)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (logWeight lowerClock speed)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start spanTime critical critical_pos start_pos start_growth drop drop_nn drop_sum)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D
  (signedMass overflow bonus signed_floor)
open Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D
  (endpoint signed_upper distance distance_pos ratio scaled scaled_sq pairVariance
   varianceExcess squareSaving)
open Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D (reflectedPair_cont)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

section Crossings

variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "w" => logWeight
local notation "base" => ((187 : ℝ) / 1000)

private theorem side (k : ℕ) : 0 < 2 * L k - 1 := by
  have := dyadicConfBase_pos (NeZero.pos N) k
  omega

def recovery (k a b : ℕ) :=
  ∫ t in start N k..start N (k+1),
    alignment (side N k) (L k - 1) a b (ratio N k) t

private theorem recover_point {k : ℕ} (ha : 0 < a) (ha' : a < L k) (hb : 0 < b)
    (hb' : b < L k) {t : ℝ} (ht : 0 ≤ t) :
    alignment (side N k) (L k - 1) a b (ratio N k) t =
      1 + pairVariance N k a t - 2 * ratio N k * response (2 * L k) t := by
  have hm : 2 * L k - 1 = (L k - 1) + (L k - 1) + 1 := by omega
  rw [alignment_identity hm _ ha (by omega) hb (by omega) ht]
  unfold pairVariance
  have h : 2 * L k - 1 + 1 = 2 * L k := by omega
  rw [h]

private theorem response_distance (hs : A base N ≤ 1 / 80) {k : ℕ}
    (ha : 0 < a) (ha' : a < L k) :
    IntervalIntegrable (response (2 * L k)) volume (start N k) (start N (k+1)) ∧
      (∫ t in start N k..start N (k+1), response (2 * L k) t) = distance N k := by
  have hm : 2 * L k - 1 = (L k - 1) + (L k - 1) + 1 := by omega
  have hi := response_integrable hm (side N k) ha (by omega)
    (start_pos N k) (start_growth N hs k).le
  have he := arc_integral hm (side N k) ha (by omega) (start_pos N k) (start_growth N hs k).le
  rw [show 2 * L k - 1 + 1 = 2 * L k by omega] at hi he
  rw [endpoint N hs k] at he
  exact ⟨hi,he⟩

private theorem variance_cont (k a : ℕ) : Continuous (pairVariance N k a) :=
  continuous_const.mul (reflectedPair_cont _ _)

theorem recovery_eq (hs : A base N ≤ 1 / 80) {k : ℕ} (ha : 0 < a) (ha' : a < L k)
    (hb : 0 < b) (hb' : b < L k) :
    recovery N k a b = ∫ t in start N k..start N (k+1),
      (1 + pairVariance N k a t - 2 * ratio N k * response (2 * L k) t) := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (start_growth N hs k).le] at ht
  exact recover_point N ha ha' hb hb' ((start_pos N k).trans_le ht.1).le

theorem saving_le_recovery (hs : A base N ≤ 1 / 80) {k : ℕ} (ha : 0 < a) (ha' : a < L k)
    (hb : 0 < b) (hb' : b < L k) :
    squareSaving N k a ≤ recovery N k a b := by
  have hm : 2 * L k - 1 = (L k - 1) + (L k - 1) + 1 := by omega
  have hc : Continuous (fun t ↦ (scaled N k a t - 1)^2) :=
    ((continuous_const.mul (density_cont _ _)).sub continuous_const).pow 2
  have hi := (response_distance N hs ha ha').1
  have hv : Continuous (fun t ↦ 1 + pairVariance N k a t) :=
    continuous_const.add (variance_cont N k a)
  rw [recovery_eq N hs ha ha' hb hb']
  refine intervalIntegral.integral_mono_on (start_growth N hs k).le
    (hc.intervalIntegrable _ _) ((hv.intervalIntegrable _ _).sub (hi.const_mul _)) ?_
  intro t ht
  have hh : response (2 * L k) t ≤ density (side N k) a t := by
    have hx := (start_pos N k).trans_le ht.1
    have h := speed_bound hm (side N k) ha (by omega) hx.le (le_refl 0)
    unfold offset at h
    rw [add_zero,show 2 * L k - 1 + 1 = 2 * L k by omega,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hr : 0 < ratio N k := by
    have := distance_pos N hs k
    have := start_pos N k
    obtain ⟨hw,hp⟩ := coefficients
    unfold ratio
    positivity
  rw [← scaled_sq N ha ha']
  unfold scaled
  linear_combination 2 * mul_le_mul_of_nonneg_left hh hr.le

theorem balance (hs : A base N ≤ 1 / 80) {k : ℕ} (ha : 0 < a) (ha' : a < L k)
    (hb : 0 < b) (hb' : b < L k) :
    varianceExcess N k a - recovery N k a b =
      2 * (speed * (1 + w / start N k) - (start N (k+1) - start N k)) := by
  obtain ⟨hi,he⟩ := response_distance N hs ha ha'
  have hv : Continuous (fun t ↦ 1 + pairVariance N k a t) :=
    continuous_const.add (variance_cont N k a)
  have hv' := (variance_cont N k a).intervalIntegrable (start N k) (start N (k+1)) (μ := volume)
  rw [recovery_eq N hs ha ha' hb hb',intervalIntegral.integral_sub
    (hv.intervalIntegrable _ _) (hi.const_mul _),intervalIntegral.integral_const_mul,
    he,intervalIntegral.integral_add intervalIntegrable_const hv',varianceExcess,
    intervalIntegral.integral_sub hv' intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul]
  have h : ratio N k * distance N k = speed * (1 + w / start N k) :=
    div_mul_cancel₀ _ (distance_pos N hs k).ne'
  linear_combination 2 * h

private theorem clock_lower (hb : A base N ≤ 1 / 80) (k : ℕ) :
    start N (k+1) - start N k ≤ (1 + w / start N k) * spanTime N k := by
  let x := start N k
  let y := start N (k+1)
  have hx : 0 < x := start_pos N k
  have hh : x < y := start_growth N hb k
  have hw := coefficients.1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun u ↦ u / (u + w)) hh
    (fun u hu ↦ (time_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ time_deriv (hx.trans hu.1))
  have hp := hx.trans ht.1
  have hc : 1 ≤ (1 + w/x) * (t/(t+w)) := by
    field_simp
    linarith only [mul_lt_mul_of_pos_left ht.1 hw]
  have h := (eq_div_iff (sub_pos.mpr hh).ne').mp he
  change _ = spanTime N k at h
  rw [← h,← mul_assoc]
  exact le_mul_of_one_le_left (sub_nonneg.mpr hh.le) hc

theorem signed_crossing (hs : A base N ≤ 1 / 80) {k : ℕ} (ha : 0 < a) (ha' : a < L k)
    (hb : 0 < b) (hb' : b < L k) :
    max (overflow N k + signedMass N k - bonus N k)
      (critical * (1+w/start N k) * (speed - spanTime N k)) ≤
        critical / 2 * (varianceExcess N k a - recovery N k a b) := by
  rw [balance N hs ha ha' hb hb']
  have hc : critical * speed = 1/80 - cap := div_mul_cancel₀ _ coefficients.2.ne'
  apply max_le
  · apply (signed_upper N hs k).trans
    exact le_of_eq (by linear_combination -(1+w/start N k) * hc)
  · linear_combination mul_le_mul_of_nonneg_left (clock_lower N hs k) critical_pos.le

/-- The gain over the reflected-pair bound includes the full preceding
square saving. The signed seam terms are integrated on the complete
interval between successive first crossings, for every pair of cuts. -/
theorem cumulative (hs : A base N ≤ 1 / 80) (I : Finset ℕ) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ I, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
    (∑ k ∈ I, max (overflow N k + signedMass N k - bonus N k)
      (critical * (1+w/start N k) * (speed - spanTime N k))) +
        critical / 2 * ∑ k ∈ I, recovery N k (a k) (b k) ≤
      critical / 2 * ∑ k ∈ I, varianceExcess N k (a k) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hab k hk
  have h := signed_crossing N hs h₁ h₂ h₃ h₄
  rw [mul_sub (critical/2)] at h
  exact le_sub_iff_add_le.mp h

theorem drift_bound (hb : A base N ≤ 1 / 80) {z : ℕ → ℝ} (hs : samples N z)
    (n : ℕ) (a b : ℕ → ℕ)
    (hab : ∀ k < n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
    drift N z n ≤ ∑ k ∈ range n, (varianceExcess N k (a k) - recovery N k (a k) (b k)) /
      (2 * (1+w/start N k)) := by
  have hd : drift N z n = ∑ k ∈ range n, (speed - spanTime N k) := by
    rw [time_identity hs,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold spanTime
    rw [sum_range_sub (fun i ↦ lowerClock (start N i))]
    have he : start N 0 = first N := by simp [start,dyadicConfBase]
    rw [he]
    unfold start
    ring
  rw [hd]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hab k (mem_range.mp hk)
  have hx := start_pos N k
  have hw := coefficients.1
  rw [balance N hb h₁ h₂ h₃ h₄,le_div_iff₀ (by positivity)]
  linear_combination 2 * clock_lower N hb k

/-- Uniform cost of passing from the aligned Wilson observable back
to the signed magnetic excess. This sum uses no restriction on the
lengths, signs, count or disposition of the crossing intervals. -/
theorem magnetic_error (hs : A base N ≤ 1 / 80) (I : Finset ℕ) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ I, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
    (∑ k ∈ I, |critical / 2 * (varianceExcess N k (a k) - recovery N k (a k) (b k)) -
        (overflow N k + signedMass N k - bonus N k)|) ≤ (1 / base) / 640 := by
  refine le_trans (sum_le_sum (g := fun k ↦ drop N k / 640) ?_) ?_
  · intro k hk
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hab k hk
    have hu := (le_max_left _ _).trans (signed_crossing N hs h₁ h₂ h₃ h₄)
    rw [abs_of_nonneg (sub_nonneg.mpr hu),balance N hs h₁ h₂ h₃ h₄]
    have hc : critical * speed = 1/80 - cap := div_mul_cancel₀ _ coefficients.2.ne'
    unfold bonus
    linear_combination signed_floor N hs k + (1 + w / start N k) * hc
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (drop_sum N hs I) (by norm_num)

def fraction (k : ℕ) := spanTime N k / (start N (k+1) - start N k)

private theorem fraction_bounds (hs : A base N ≤ 1 / 80) (k : ℕ) :
    1 ≤ (1 + w / start N k) * fraction N k ∧
      (1 + w / start N k) * fraction N k ≤ 1 + w * drop N k := by
  let x := start N k
  let y := start N (k+1)
  have hx : 0 < x := start_pos N k
  have hh : x < y := start_growth N hs k
  have hy := hx.trans hh
  have hw := coefficients.1
  constructor
  · unfold fraction
    rw [← mul_div_assoc,one_le_div (sub_pos.mpr hh)]
    exact clock_lower N hs k
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun u ↦ u / (u + w)) hh
    (fun u hu ↦ (time_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ time_deriv (hx.trans hu.1))
  have hp := hx.trans ht.1
  change t / (t + w) = fraction N k at he
  rw [← he]
  change (1 + w / x) * (t / (t+w)) ≤ 1 + w * (1/x - 1/y)
  have hm : t / (t+w) ≤ y / (y+w) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination mul_le_mul_of_nonneg_right ht.2.le hw.le
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + w/x)).trans ?_
  field_simp
  linear_combination mul_le_mul_of_nonneg_left hh.le (sq_nonneg w)

/-- With the mean rate of the clock on each crossing the total absolute
error is uniformly bounded even if some crossing intervals are arbitrarily long. -/
theorem clock_error (hs : A base N ≤ 1 / 80) (I : Finset ℕ) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ I, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
    (∑ k ∈ I, |fraction N k / 2 * (varianceExcess N k (a k) - recovery N k (a k) (b k)) -
        (speed - spanTime N k)|) ≤ speed * w * (1 / base) := by
  have hw := coefficients.1
  have hp := coefficients.2
  refine le_trans (sum_le_sum (g := fun k ↦ speed * w * drop N k) ?_) ?_
  · intro k hk
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hab k hk
    obtain ⟨hl,hu⟩ := fraction_bounds N hs k
    have hh : fraction N k * (start N (k+1) - start N k) = spanTime N k :=
      div_mul_cancel₀ _ (sub_pos.mpr (start_growth N hs k)).ne'
    rw [balance N hs h₁ h₂ h₃ h₄,abs_of_nonneg]
    · linear_combination mul_le_mul_of_nonneg_left hu hp.le - hh
    · linear_combination mul_le_mul_of_nonneg_left hl hp.le + hh
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (drop_sum N hs I) (by positivity)

end Crossings

end
end Aperanton.SignedAlignmentAndTheCutDifferenceOfTheProjectedWilsonSeam4D
