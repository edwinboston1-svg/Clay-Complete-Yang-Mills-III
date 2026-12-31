/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedCurvatureAtVanishingWilsonDefectAndSlope4D
import Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
import Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
import Aperanton.AbsenceOfZerosOfThePartitionFunctionsAloneGivesColdBoxesAtUnboundedCouplings4D

/-!
# Curvature from the defect on the same Wilson box

Work with the entire difference of the two totals, retaining the sign
of the second derivative. The layer estimate controls the real segment
to the left of the coupling. Squaring the complex variable maps the
diameter onto this segment. A harmonic barrier on each half disc and
Cauchy's estimate then give a curvature bound linear in the defect up
to logarithms, without a reading on any smaller box.

Write a for the defect on the side 2N. For nonnegative slope this gives
a uniform bound on a log²(a) times the signed covariance when
N⁴ a (1 - log a)² is bounded. The dependence on this quantity is explicit.

Centring both totals at the full-box mean gives a second bound, for either
sign of the slope. It replaces the volume by the observed spread of the
mean action over a real interval and uses the largest defect to the left.
The radius, spread and defect appear explicitly in measured.
-/

namespace Aperanton.WilsonEndDisc

open Filter Set Topology Metric MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys (hasDerivAt_swapDefect4D hasDerivAt_meanActionFull
  hasDerivAt_log_wilsonPartition4D meanActionFull meanActionFull_of_pos
  actionVarianceFull actionVarianceFull_of_pos carrier_meanActionFull_nonneg)
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D (actionVariance_nonneg)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative)
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (neg_le_defectSlope_of_half_box)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (card_link3D_and_plaquette3D_slice4)
open Aperanton.ZeroFreeAlone (abs_plaqSum_half_le abs_plaqSum_full_le norm_complexPartition_le)
open Aperanton.ZeroFreePartition (complexPartition complexPartition_ofReal
  differentiable_complexPartition plaqSum wilsonBoltzmann4D_eq_exp_plaqSum)
open Aperanton.WilsonSmallSlope (factor)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

/-- The half-disc argument of root 696 with a quadratic allowance on the diameter
and a radius depending on the logarithm of the observed defect. -/
private theorem barrier {f : ℂ → ℂ} {M a T : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hT : 1 ≤ T) (he0 : Real.exp (-T) ≤ a)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ 2 * M * Real.exp T)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im = 0 → ‖f z‖ ≤ M * a * Real.exp (T * z.re ^ 2))
    (w : ℂ) (hw : ‖w‖ ≤ 1 / T) : ‖f w‖ ≤ M * a * Real.exp 9 := by
  have ht := zero_lt_one.trans_le hT
  let t := 3 * T
  obtain ⟨s,hs,hw'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s*w.im := by
    rcases le_total 0 w.im with h | h
    · exact ⟨1,.inl rfl,by simpa⟩
    · exact ⟨-1,.inr rfl,by simpa⟩
  let p := fun z : ℂ ↦ s*z.im
  let U := closedBall (0:ℂ) 1 ∩ (p ⁻¹' Ici 0)
  let g := fun z : ℂ ↦ -(z^2) + 2*(s:ℂ)*Complex.I*z
  let F := fun z : ℂ ↦ f z * Complex.exp ((t:ℂ)*g z)
  have hp : Continuous p := continuous_const.mul Complex.continuous_im
  have hU : IsClosed U := isClosed_closedBall.inter (isClosed_Ici.preimage hp)
  have hG (z : ℂ) : (g z).re = -z.re^2 + z.im^2 - 2*s*z.im := by
    simp [g,pow_two]
    ring
  have hF (z : ℂ) : ‖F z‖ = ‖f z‖ * Real.exp (t * (g z).re) := by
    simp [F,Complex.norm_exp]
  have hdiff : DifferentiableOn ℂ F U := by
    apply (hf.mono (show U ⊆ closedBall (0:ℂ) 1 from inter_subset_left)).mul
    unfold g
    fun_prop
  have hbd (z : ℂ) (hz : z ∈ frontier U) : ‖F z‖ ≤ M * a := by
    have hu : z ∈ U := hU.frontier_subset hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hu.1
    rw [hF]
    rcases frontier_inter_subset _ _ hz with ha | ha
    · have he := ha.1
      rw [frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right] at he
      have hlin : 0 ≤ s*z.im := hu.2
      have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz1)
      have hl : z.im^2 ≤ s*z.im := by
        rcases hs with rfl | rfl <;> nlinarith [hi.1,hi.2]
      have hg : (g z).re ≤ -1 := by
        rw [hG]
        have hn := Complex.sq_norm_sub_sq_re z
        rw [he] at hn
        linarith
      refine (mul_le_mul_of_nonneg_right (hb z hz1) (Real.exp_pos _).le).trans ?_
      have hh : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
      calc
        _ ≤ Real.exp T * M * Real.exp T * Real.exp (t * (g z).re) := by
          gcongr
        _ = M * Real.exp (T + T + t * (g z).re) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ M * a := by
          apply mul_le_mul_of_nonneg_left _ hM.le
          apply le_trans _ he0
          rw [Real.exp_le_exp]
          unfold t
          nlinarith
    · have he := hp.frontier_preimage_subset (Ici 0) ha.2
      rw [frontier_Ici] at he
      have hi : z.im = 0 := (mul_eq_zero.mp (show s*z.im = 0 from he)).resolve_left
        (by rcases hs with rfl | rfl <;> norm_num)
      refine (mul_le_mul_of_nonneg_right (hd z hz1 hi) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add, hG, hi]
      apply mul_le_of_le_one_right (by positivity)
      apply Real.exp_le_one_iff.mpr
      unfold t
      nlinarith [mul_nonneg ht.le (sq_nonneg z.re)]
  have hw1 : ‖w‖ ≤ 1 := hw.trans (div_le_self zero_le_one hT)
  have hwU : w ∈ U := ⟨mem_closedBall_zero_iff.mpr hw1,hw'⟩
  have hc : DiffContOnCl ℂ F U :=
    ⟨hdiff,by rw [hU.closure_eq]; exact hdiff.continuousOn⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset inter_subset_left) hc hbd (subset_closure hwU)
  rw [hF] at h
  have hlow : -9 ≤ t * (g w).re := by
    have hr : w.re ^ 2 ≤ ‖w‖ := (sq_le_sq.mpr ((Complex.abs_re_le_norm w).trans
      (le_abs_self _))).trans (by nlinarith [norm_nonneg w])
    have hi : s * w.im ≤ ‖w‖ := by
      rcases hs with rfl | rfl <;> linarith [(abs_le.mp (Complex.abs_im_le_norm w)).1,
        (abs_le.mp (Complex.abs_im_le_norm w)).2]
    have ha' : -(3 * ‖w‖) ≤ (g w).re := by rw [hG]; linarith [sq_nonneg w.im]
    have hb' := (le_div_iff₀ ht).mp hw
    unfold t
    nlinarith [mul_le_mul_of_nonneg_left ha' ht.le]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * (g w).re))
  rw [mul_assoc (M * a), ← Real.exp_add]
  exact h.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))

/-- Squaring the argument places the centre of the complex estimate
at the right endpoint of the real interval. -/
private theorem endpoint {F : ℂ → ℂ} {b r M a T : ℝ} (hr : 0 < r)
    (hM : 0 < M) (ha : 0 < a) (hT : 1 ≤ T) (he : Real.exp (-T) ≤ a)
    (hf : Differentiable ℂ F)
    (hb : ∀ z ∈ closedBall (b : ℂ) r, ‖F z‖ ≤ 2 * M * Real.exp T)
    (hd : ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 →
      ‖F ((b - r * x ^ 2 : ℝ) : ℂ)‖ ≤ M * a * Real.exp (T * x ^ 2)) :
    ‖iteratedDeriv 2 F (b : ℂ)‖ ≤ 2 * (M * a * Real.exp 9) / (r / T ^ 2) ^ 2 := by
  let φ := fun z : ℂ ↦ (b : ℂ) - (r : ℂ) * z ^ 2
  have ht := zero_lt_one.trans_le hT
  have hφ : Differentiable ℂ φ := by unfold φ; fun_prop
  have h1 (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(F ∘ φ) z‖ ≤ 2 * M * Real.exp T := by
    apply hb
    rw [mem_closedBall,dist_eq_norm]
    unfold φ
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ (norm_nonneg _) hz)
  have h2 (z : ℂ) (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
      ‖(F ∘ φ) z‖ ≤ M * a * Real.exp (T * z.re ^ 2) := by
    have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    have h := hd z.re (abs_le.mp ((Complex.abs_re_le_norm z).trans hz))
    simpa only [Function.comp_apply,φ,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_pow,hzr] using h
  have h3 (w : ℂ) (hw : w ∈ sphere (b : ℂ) (r / T ^ 2)) :
      ‖F w‖ ≤ M * a * Real.exp 9 := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (((b : ℂ) - w) / r) (by decide : 0 < 2)
    have hnorm := congrArg norm hz
    rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      ← dist_eq_norm, dist_comm,mem_sphere.mp hw] at hnorm
    have hle : ‖z‖ ≤ 1 / T := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hnorm]
      exact le_of_eq (by field_simp)
    have hh := barrier hM ha hT he (hf.comp hφ).differentiableOn h1 h2 z hle
    have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simpa only [Function.comp_apply,φ,hz,mul_div_cancel₀ _ hc,sub_sub_cancel] using hh
  have h4 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (show 0 < r / T ^ 2 by positivity) hf.diffContOnCl h3
  simpa using h4

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "Z" => wilsonPartition4D G χ
local notation "Zc" => complexPartition G χ
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

private theorem shift (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] {B : ℝ}
    (hp : ∀ U : Link4D P → G, |plaqSum χ U| ≤ B) (x b : ℝ) :
    Z x P ≤ Z b P * Real.exp (|x - b| * B) := by
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  unfold wilsonPartition4D
  rw [← integral_mul_const]
  refine integral_mono
    (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := P) hs x))
    ((integrable_continuous_linkHaar4D G
      (continuous_wilsonBoltzmann4D G (N := P) hs b)).mul_const _) ?_
  intro U
  change wilsonBoltzmann4D χ x U ≤ wilsonBoltzmann4D χ b U * Real.exp (|x - b| * B)
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum,
    ← Real.exp_add, Real.exp_le_exp]
  have hu := mul_le_mul_of_nonneg_left (hp U) (abs_nonneg (x - b))
  rw [← abs_mul] at hu
  linarith only [(le_abs_self _).trans hu]

variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "S" => slope N
local notation "Y" => fun t : ℝ ↦ A t (2 * N)
local notation "c" => (7680 * (N : ℝ) ^ 4)
local notation "V" => (12288 * (N : ℝ) ^ 4)

def numerator (z : ℂ) := Zc H z ^ 2 - Zc F z

private theorem entire : Differentiable ℂ (numerator N) :=
  ((differentiable_complexPartition G su2GaugeCarrier.continuous_wilsonPlaq H).pow 2).sub
    (differentiable_complexPartition G su2GaugeCarrier.continuous_wilsonPlaq F)

private theorem a_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt Y (S x) x :=
  hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq hx (NeZero.pos _)

private theorem totals {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (A x (2 * N)) * Z x F = Z x H ^ 2 := by
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  rw [swapDefect4D_of_nonneg G χ hx (NeZero.pos _), Real.exp_sub, two_mul, Real.exp_add,
    Real.exp_log (wilsonPartition4D_pos G hs x H), Real.exp_log (wilsonPartition4D_pos G hs x F),
    div_mul_cancel₀ _ (wilsonPartition4D_pos G hs x F).ne', sq]

private theorem ratio {x : ℝ} (hx : 0 ≤ x) :
    Z x F = Real.exp (-A x (2 * N)) * Z x H ^ 2 := by
  rw [← totals N hx, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The probability deficit on a short interval ending at b is controlled
by its endpoint. No sign of the slope is assumed on the interval. -/
theorem backward {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    1 - Real.exp (-A x (2 * N)) ≤ A b (2 * N) * Real.exp (c * (b - x)) := by
  let D := fun t : ℝ ↦ 1 - Real.exp (-A t (2 * N))
  let f := fun t : ℝ ↦ Real.exp (c * t) * D t
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (Real.exp (c * t) * (c * D t + Real.exp (-A t (2 * N)) * S t)) t := by
    refine ((((hasDerivAt_id' t).const_mul c).exp).mul
      ((a_deriv N ht).neg.exp.const_sub 1)).congr_deriv ?_
    simp only [Pi.neg_apply, D]
    ring
  rcases hb.eq_or_lt with rfl | h
  · rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith [Real.add_one_le_exp (-A x (2 * N))]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f _ h
    (fun t ht ↦ (hf t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t (hx.trans ht.1))
  have hn : -(c * (Real.exp (A t (2 * N)) - 1)) ≤ S t := by
    have hl := neg_le_defectSlope_of_half_box G su2FundRep (hx.trans ht.1) N
    obtain ⟨h₁,h₂⟩ := card_link3D_and_plaquette3D_slice4 N
    rw [Fintype.card_sum,h₁,h₂] at hl
    push_cast at hl
    rw [show 4 * (N : ℝ) * (2 * 2 + 1) * (192 * (N : ℝ)^3 + 192 * (N : ℝ)^3) = c by
      ring] at hl
    exact hl
  have hm : 0 ≤ c * D t + Real.exp (-A t (2 * N)) * S t := by
    have hh := mul_le_mul_of_nonneg_left hn (Real.exp_pos (-A t (2 * N))).le
    have h1 : Real.exp (-A t (2 * N)) * Real.exp (A t (2 * N)) = 1 := by
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    unfold D
    linear_combination hh + c * h1
  have hpos := mul_nonneg (Real.exp_pos (c * t)).le hm
  rw [he] at hpos
  have hstep : f x ≤ f b := by
    rw [le_div_iff₀ (sub_pos.mpr h), zero_mul] at hpos
    exact sub_nonneg.mp hpos
  apply le_of_mul_le_mul_left _ (Real.exp_pos (c * x))
  refine hstep.trans ?_
  unfold f D
  rw [mul_left_comm (Real.exp (c * x)), ← Real.exp_add, show c * x + c * (b - x) = c * b by ring,
    mul_comm (A b (2 * N))]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-A b (2 * N))])
    (Real.exp_pos _).le

private theorem half_growth (x b : ℝ) :
    Z x H ^ 2 ≤ Z b H ^ 2 * Real.exp (3072 * (N : ℝ) ^ 4 * |x - b|) := by
  have h := shift H (abs_plaqSum_half_le (s := χ)
    (abs_charPlaq_le_dim G su2FundRep) (2 * N)) x b
  refine (pow_le_pow_left₀ (wilsonPartition4D_pos G
    su2GaugeCarrier.continuous_wilsonPlaq x H).le h 2).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  push_cast
  congr 2
  ring

private theorem disk {b r T : ℝ} (hr : 0 < r) (hrb : r < b)
    (hrT : V * r ≤ T) (z : ℂ) (hz : z ∈ closedBall (b : ℂ) r) :
    ‖numerator N z‖ ≤ 2 * (Z b H ^ 2) * Real.exp T := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hx : |z.re - b| ≤ r := by simpa using (Complex.abs_re_le_norm _).trans hz
  have hp : 0 ≤ z.re := by linarith [(abs_le.mp hx).1]
  have hZ := norm_complexPartition_le G (s := χ) H z
  have hZ' : ‖Zc F z‖ ≤ Z z.re H ^ 2 := by
    refine (norm_complexPartition_le G F z).trans ?_
    rw [ratio N hp]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  have hx' : 3072 * (N : ℝ) ^ 4 * |z.re - b| ≤ T := by
    refine le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) (le_trans ?_ hrT)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hr.le
  unfold numerator
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, mul_assoc 2, two_mul (Z b H ^ 2 * Real.exp T)]
  have h2 := (half_growth N z.re b).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx') (sq_nonneg _))
  exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hZ 2).trans h2) (hZ'.trans h2)

private theorem real_num (x : ℝ) :
    numerator N x = ((Z x H ^ 2 - Z x F : ℝ) : ℂ) := by
  simp only [numerator,complexPartition_ofReal,Complex.ofReal_sub,Complex.ofReal_pow]

private theorem left_segment {b r T : ℝ} (hr : 0 < r) (hrb : r < b)
    (hrT : V * r ≤ T) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    ‖numerator N ((b - r * z ^ 2 : ℝ) : ℂ)‖ ≤
      Z b H ^ 2 * A b (2 * N) * Real.exp (T * z ^ 2) := by
  let x := b - r * z ^ 2
  have hx : 0 < x := sub_pos.mpr <|
    (mul_le_of_le_one_right hr.le (by nlinarith [hz.1,hz.2])).trans_lt hrb
  have hxb : x ≤ b := sub_le_self _ (by positivity)
  have hnn : 0 ≤ 1 - Real.exp (-A x (2 * N)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  rw [real_num, Complex.norm_real, Real.norm_eq_abs, ratio N hx.le,
    ← one_sub_mul, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),mul_comm]
  refine (mul_le_mul (half_growth N x b) (backward N hx hxb) hnn
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,abs_of_nonpos (sub_nonpos.mpr hxb)]
  have hh : 0 ≤ A b (2 * N) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hh)
  apply Real.exp_le_exp.mpr
  have h1 : 10752 * (N : ℝ)^4 * r ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hr.le) hrT
  unfold x
  linear_combination z ^ 2 * h1

local notation "W" => fun t : ℝ ↦ Z t F
local notation "P" => fun t : ℝ ↦ Real.exp (A t (2 * N)) - 1

private theorem full_deriv (x : ℝ) :
    HasDerivAt W (Z x F * meanActionFull χ x (2 * N)) x := by
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  have ht := (hasDerivAt_log_wilsonPartition4D hs x F).exp
  have hh : (fun b : ℝ ↦ Real.exp (Real.log (Z b F))) = W :=
    funext fun b ↦ Real.exp_log (wilsonPartition4D_pos G hs b F)
  rw [hh,Real.exp_log (wilsonPartition4D_pos G hs x F)] at ht
  rw [meanActionFull_of_pos χ x (NeZero.pos _)]
  exact ht

private theorem p_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt P (Real.exp (A x (2 * N)) * S x) x :=
  (a_deriv N hx).exp.sub_const 1


/-- Center the two interacting totals by the same linear term. -/
def centred (b m : ℝ) (z : ℂ) := Complex.exp ((m : ℂ) * (b - z)) * numerator N z

private theorem entire_centred (b m : ℝ) : Differentiable ℂ (centred N b m) :=
  (show Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((m : ℂ) * (b - z))) by
    fun_prop).mul (entire N)

/-- The second derivative of the centred difference dominates the signed
curvature when the cross term is nonnegative. At the full-box mean the
cross term vanishes for either sign of the slope. -/
theorem second_dominates {b m : ℝ} (hb : 0 < b)
    (hs : 0 ≤ (meanActionFull χ b (2 * N) - m) * S b) :
    Z b H ^ 2 * weightedShift N b ≤
      (iteratedDeriv 2 (centred N b m) (b : ℂ)).re := by
  let a (x : ℝ) := A x (2 * N)
  let u (x : ℝ) := meanActionFull χ x (2 * N) - m
  let e (x : ℝ) := Real.exp (m * (b - x)) * Z x F
  let v := actionVarianceFull χ b (2 * N)
  have he' (x : ℝ) : HasDerivAt e (e x * u x) x := by
    refine ((((hasDerivAt_id' x).const_sub b).const_mul m).exp.mul
      (full_deriv N x)).congr_deriv ?_
    unfold e u
    ring
  let f (x : ℝ) := e x * (Real.exp (a x) - 1)
  let g (x : ℝ) := e x * u x * (Real.exp (a x) - 1) +
    e x * (Real.exp (a x) * S x)
  have hf : ∀ᶠ x in 𝓝 b, f x = (centred N b m x).re := by
    filter_upwards [lt_mem_nhds hb] with x hx
    rw [centred,real_num,← Complex.ofReal_sub,← Complex.ofReal_mul,
      ← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.ofReal_re,← totals N hx.le]
    unfold f e a
    ring
  have hg : deriv f =ᶠ[𝓝 b] g := by
    filter_upwards [lt_mem_nhds hb] with x hx
    exact ((he' x).mul (p_deriv N hx)).deriv
  have hn := (hasDerivAt_meanActionFull su2GaugeCarrier.continuous_wilsonPlaq b
    (2 * N)).sub_const m
  have hw := he' b
  have hd : HasDerivAt g
      ((e b * u b * u b + e b * v) * (Real.exp (a b) - 1) +
        e b * u b * (Real.exp (a b) * S b) +
        (e b * u b * (Real.exp (a b) * S b) +
          e b * (Real.exp (a b) * S b * S b + Real.exp (a b) * weightedShift N b))) b :=
    ((hw.mul hn).mul (p_deriv N hb)).add
      (hw.mul ((a_deriv N hb).exp.mul (derivative N b)))
  have hv : 0 ≤ v := by
    unfold v
    rw [actionVarianceFull_of_pos χ b (NeZero.pos _)]
    exact actionVariance_nonneg G su2GaugeCarrier.continuous_wilsonPlaq _ _
  have ha : 0 ≤ a b := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have he := sub_nonneg.mpr (Real.one_le_exp ha)
  have hE : e b = Z b F := by simp [e]
  have hw0 : 0 < e b := by
    rw [hE]
    exact wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b F
  have hEq : Real.exp (a b) * e b = Z b H ^ 2 := by rw [hE]; exact totals N hb.le
  rw [← EveryOrderOnColdSets.real_jet isOpen_univ (entire_centred N b m).differentiableOn 2
    (mem_univ _) hf, iteratedDeriv_succ, iteratedDeriv_one, hg.deriv_eq, hd.deriv, ← hEq]
  have h1 := mul_nonneg (show 0 ≤ e b * u b ^ 2 + e b * v by positivity) he
  have h2 := mul_nonneg (show 0 ≤ e b * Real.exp (a b) by positivity)
    (show 0 ≤ u b * S b from hs)
  have h3 : 0 ≤ e b * Real.exp (a b) * S b ^ 2 := by positivity
  linear_combination h1 + 2 * h2 + h3

def height (a : ℝ) := 1 - Real.log a

/-- Rising slope on the actual two boxes. The right side uses only
the side and the current defect. -/
theorem signed_curvature {b : ℝ} (hb : 1 / 10 ≤ b) (hs : 0 ≤ S b)
    (ha : 0 < A b (2 * N)) (hu : A b (2 * N) ≤ 1) :
    weightedShift N b ≤ 2 * Real.exp 9 * A b (2 * N) *
      ((V + 16 * height (A b (2 * N))) * height (A b (2 * N))) ^ 2 := by
  let a := A b (2 * N)
  let T := height a
  let r := T / (V + 16 * T)
  have hT : 1 ≤ T := by
    change 1 ≤ 1 - Real.log (A b (2 * N))
    linarith only [Real.log_nonpos ha.le hu]
  have ht := zero_lt_one.trans_le hT
  have hp : 0 < V + 16 * T := by positivity
  have hr : 0 < r := div_pos ht hp
  have hrb : r < b := by
    apply lt_of_lt_of_le _ hb
    rw [show r = T / (V + 16 * T) from rfl,div_lt_iff₀ hp]
    linarith only [ht,show 0 ≤ V by positivity]
  have hvr : V * r ≤ T := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [sq_nonneg T]
  have he : Real.exp (-T) ≤ a := by
    rw [← Real.le_log_iff_exp_le ha]
    unfold T height
    linarith
  have hM := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  have h := endpoint hr hM ha hT he (entire N) (disk N hr hrb hvr) (left_segment N hr hrb hvr)
  have hp' : 0 < b := by linarith
  have hd := second_dominates N (m := 0) hp'
    (by rw [sub_zero]; exact mul_nonneg (carrier_meanActionFull_nonneg su2GaugeCarrier hp'.le _) hs)
  rw [show centred N b 0 = numerator N by funext z; simp [centred]] at hd
  have h1 := hd.trans ((Complex.re_le_norm _).trans h)
  apply le_of_mul_le_mul_left _ hM
  refine h1.trans_eq ?_
  change 2 * (Z b H ^ 2 * a * Real.exp 9) / (r / T ^ 2) ^ 2 =
    Z b H ^ 2 * (2 * Real.exp 9 * a * ((V + 16 * T) * T) ^ 2)
  unfold r
  field_simp

private theorem height_cube {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    a * height a ^ 3 ≤ 6 * Real.exp 1 := by
  have ht : 0 ≤ height a := by unfold height; linarith [Real.log_nonpos ha.le hu]
  have h := Real.pow_div_factorial_le_exp _ ht 3
  rw [show Real.exp (height a) = Real.exp 1 / a by
    rw [height,Real.exp_sub,Real.exp_log ha]] at h
  norm_num at h
  linarith only [(le_div_iff₀ ha).mp h]

/-- Uniform in b and N, with no coldness premise on a second box.
B can be any nonnegative constant. -/
theorem uniform_weighted {b B : ℝ} (hb : 1 / 10 ≤ b) (hs : 0 ≤ S b)
    (ha : 0 < A b (2 * N)) (hu : A b (2 * N) ≤ 1)
    (hsmall : (N : ℝ) ^ 4 * A b (2 * N) * height (A b (2 * N)) ^ 2 ≤ B) :
    factor (A b (2 * N)) * weightedShift N b ≤
      2 * Real.exp 9 * (12288 * B + 96 * Real.exp 1) ^ 2 := by
  let a := A b (2 * N)
  let T := height a
  have ha' : 0 < a := ha
  have ht : 1 ≤ T := by
    change 1 ≤ 1 - Real.log (A b (2 * N))
    linarith only [Real.log_nonpos ha.le hu]
  have hT := zero_lt_one.trans_le ht
  have h1 : factor a ≤ a * T ^ 2 := by
    unfold factor
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold T height
    nlinarith [Real.log_nonpos ha'.le (show a ≤ 1 from hu)]
  have h2 : a * (V + 16 * T) * T ^ 2 ≤ 12288 * B + 96 * Real.exp 1 := by
    change (N : ℝ) ^ 4 * a * T ^ 2 ≤ B at hsmall
    have h3 : a * T ^ 3 ≤ 6 * Real.exp 1 := height_cube ha hu
    linear_combination 12288 * hsmall + 16 * h3
  have h0 : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  have h4 : 0 ≤ 2 * Real.exp 9 * a * ((V + 16 * T) * T) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left (signed_curvature N hb hs ha hu) h0).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 h4).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h2 2) (by positivity : 0 ≤ 2 * Real.exp 9))
  ring

local notation "μ" => fun x : ℝ ↦ ymExpect4D G χ x H (Klitys.plaqSum χ)
local notation "m₀" => fun x : ℝ ↦ meanActionFull χ x (2 * N)

/-- Two real readings of the mean action, relative to the full-box mean
at the central coupling. -/
def spread (b r : ℝ) :=
  max |2 * μ (b - r) - m₀ b| |2 * μ (b + r) - m₀ b|

/-- Largest defect on the interval to the left. -/
def peak (b r : ℝ) := sSup ((fun x ↦ A x (2 * N)) '' Icc (b - r) b)

omit [NeZero N] in
private theorem le_peak {x b r : ℝ} (hx : x ∈ Icc (b - r) b) :
    A x (2 * N) ≤ peak N b r := by
  have hc := Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)
  exact le_csSup (isCompact_Icc.image hc).bddAbove (mem_image_of_mem _ hx)

private theorem growth {x b r : ℝ} (hx : |x - b| ≤ r) :
    Real.exp (m₀ b * (b - x)) * Z x H ^ 2 ≤
      Z b H ^ 2 * Real.exp (spread N b r * |x - b|) := by
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hmin : μ (b - r) ≤ μ x :=
    Klitys.ymExpect4D_plaqSum_mono hs (by linarith) _
  have hmax : μ x ≤ μ (b + r) :=
    Klitys.ymExpect4D_plaqSum_mono hs (by linarith) _
  have hu : |2 * μ x - m₀ b| ≤ spread N b r := by
    have hl := (abs_le.mp (le_max_left |2 * μ (b-r) - m₀ b| |2 * μ (b+r) - m₀ b|)).1
    have hh := (abs_le.mp (le_max_right |2 * μ (b-r) - m₀ b| |2 * μ (b+r) - m₀ b|)).2
    unfold spread
    exact abs_le.mpr ⟨by linarith only [hl,hmin], by linarith only [hh,hmax]⟩
  have hv := mul_le_mul_of_nonneg_right hu (abs_nonneg (x - b))
  rw [← abs_mul] at hv
  have ht := Klitys.log_wilsonPartition4D_tangent hs x b H
  have hp (t : ℝ) : Z t H ^ 2 = Real.exp (2 * Real.log (Z t H)) := by
    rw [two_mul (Real.log (Z t H)),Real.exp_add,Real.exp_log (wilsonPartition4D_pos G hs t H),sq]
  rw [hp x,hp b,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [ht,(le_abs_self _).trans hv]

private theorem centred_disk {b r T : ℝ} (hrb : r < b)
    (hT : spread N b r * r ≤ T) (z : ℂ) (hz : z ∈ closedBall (b : ℂ) r) :
    ‖centred N b (m₀ b) z‖ ≤ 2 * Z b H ^ 2 * Real.exp T := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hx : |z.re - b| ≤ r := by simpa using (Complex.abs_re_le_norm _).trans hz
  have hp : 0 ≤ z.re := by linarith [(abs_le.mp hx).1]
  have hZ := norm_complexPartition_le G (s := χ) H z
  have hZ' : ‖Zc F z‖ ≤ Z z.re H ^ 2 := by
    refine (norm_complexPartition_le G F z).trans ?_
    rw [ratio N hp]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  have hu : ‖numerator N z‖ ≤ 2 * Z z.re H ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,two_mul (Z z.re H ^ 2)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hZ 2) hZ'
  have hn : 0 ≤ spread N b r := (abs_nonneg _).trans (le_max_left _ _)
  have hi := (mul_le_mul_of_nonneg_left hx hn).trans hT
  have hg := (growth N hx).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) (sq_nonneg _))
  rw [centred,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm _ (2 : ℝ),mul_assoc 2 (Z b H ^ 2)]
  exact mul_le_mul_of_nonneg_left hg (by norm_num)

private theorem centred_segment {b r T : ℝ} (hr : 0 < r) (hrb : r < b)
    (hT : spread N b r * r ≤ T) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    ‖centred N b (m₀ b) ((b - r * z ^ 2 : ℝ) : ℂ)‖ ≤
      Z b H ^ 2 * peak N b r * Real.exp (T * z ^ 2) := by
  let x := b - r * z ^ 2
  have hzr : r * z ^ 2 ≤ r := mul_le_of_le_one_right hr.le (by nlinarith [hz.1,hz.2])
  have hx : 0 < x := sub_pos.mpr (hzr.trans_lt hrb)
  have hxb : x ≤ b := sub_le_self _ (by positivity)
  have hu : |x - b| = r * z ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxb)]
    unfold x
    ring
  have hg := growth N (hu.le.trans hzr)
  rw [hu,← mul_assoc] at hg
  have hnn : 0 ≤ 1 - Real.exp (-A x (2 * N)) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)))
  have hP : 1 - Real.exp (-A x (2 * N)) ≤ peak N b r := by
    apply le_trans _ (le_peak N (x := x) ⟨sub_le_sub_left hzr _,hxb⟩)
    linarith only [Real.add_one_le_exp (-A x (2 * N))]
  have hU := hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hT (sq_nonneg z))) (sq_nonneg _))
  change ‖centred N b (m₀ b) x‖ ≤ _
  rw [centred,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re,real_num, Complex.norm_real, Real.norm_eq_abs, ratio N hx.le,
    ← one_sub_mul, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),mul_comm (1 - _),
    ← mul_assoc,mul_right_comm (Z b H ^ 2)]
  exact mul_le_mul hU hP hnn (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- The real mean action controls the complex growth after centring.
The bound uses the same two circles, at any radius contained in the
positive axis. The sign of the slope is unrestricted. -/
theorem measured {b r T : ℝ} (hr : 0 < r) (hrb : r < b)
    (ha : 0 < A b (2 * N)) (hT : 1 ≤ T) (hl : height (A b (2 * N)) ≤ T)
    (hm : spread N b r * r ≤ T) :
    weightedShift N b ≤ 2 * Real.exp 9 * peak N b r / (r / T ^ 2) ^ 2 := by
  have hp : A b (2 * N) ≤ peak N b r := le_peak N ⟨sub_le_self _ hr.le,le_rfl⟩
  have he : Real.exp (-T) ≤ peak N b r := by
    apply le_trans _ hp
    rw [← Real.le_log_iff_exp_le ha]
    unfold height at hl
    linarith
  have hM := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq b H) 2
  have h := endpoint hr hM (ha.trans_le hp) hT he (entire_centred N b (m₀ b))
    (centred_disk N hrb hm) (centred_segment N hr hrb hm)
  have hd := second_dominates N (m := m₀ b) (hr.trans hrb) (by simp)
  apply le_of_mul_le_mul_left _ hM
  refine (hd.trans ((Complex.re_le_norm _).trans h)).trans_eq ?_
  ring

/-- On a backward interval of length a (1 - log a)^3 with peak at most K a,
the uniform coefficient is 2 exp(9) K provided that the measured variation
times the radius is at most 1 - log a. -/
theorem measured_weighted {b r K : ℝ} (hr : 0 < r) (hrb : r < b)
    (ha : 0 < A b (2 * N)) (hu : A b (2 * N) ≤ 1)
    (hsize : A b (2 * N) * height (A b (2 * N)) ^ 3 ≤ r)
    (hpeak : peak N b r ≤ K * A b (2 * N))
    (hm : spread N b r * r ≤ height (A b (2 * N))) :
    factor (A b (2 * N)) * weightedShift N b ≤ 2 * Real.exp 9 * K := by
  let a := A b (2 * N)
  let T := height a
  have hp : 0 < a := ha
  have ht : 1 ≤ T := by
    change 1 ≤ 1 - Real.log a
    linarith only [Real.log_nonpos hp.le (show a ≤ 1 from hu)]
  have ht' := zero_lt_one.trans_le ht
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((ha.le.trans (le_peak N ⟨sub_le_self _ hr.le,le_rfl⟩)).trans hpeak) ha
  have h1 : factor a ≤ a * T ^ 2 := by
    unfold factor
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold T height
    nlinarith [Real.log_nonpos hp.le (show a ≤ 1 from hu)]
  have h0 : 0 ≤ factor a := mul_nonneg hp.le (sq_nonneg _)
  have h2 := (measured N hr hrb ha ht le_rfl hm).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpeak (by positivity)) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left h2 h0).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  change a * T ^ 2 * (2 * Real.exp 9 * (K * a) / (r / T ^ 2) ^ 2) ≤ _
  field_simp
  have hs : (a * T ^ 3) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hsize 2
  linarith only [mul_le_mul_of_nonneg_left hs hK,hs]

/-- Largest downward slope in the preceding interval, clipped at zero. -/
def down (b r : ℝ) :=
  max 0 (sSup ((fun x ↦ -S x) '' Icc (b - r) b))

private theorem peak_le {b r : ℝ} (hr : 0 < r) (hrb : r < b) :
    peak N b r ≤ A b (2 * N) + down N b r * r := by
  have h0 : 0 ≤ down N b r := le_max_left _ _
  have hI : (Icc (b - r) b).Nonempty := ⟨b,sub_le_self _ hr.le,le_rfl⟩
  apply csSup_le (hI.image _)
  rintro _ ⟨x,hx,rfl⟩
  rcases hx.2.eq_or_lt with rfl | h
  · exact le_add_of_nonneg_right (mul_nonneg h0 hr.le)
  have hpos := (sub_pos.mpr hrb).trans_le hx.1
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope Y S h
    (Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * N)).continuousOn
    (fun t ht ↦ a_deriv N (hpos.trans ht.1))
  have hc := SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D.slope_cont N
  have h1 : -S t ≤ down N b r := by
    have hmem : t ∈ Icc (b - r) b := ⟨hx.1.trans ht.1.le,ht.2.le⟩
    exact le_trans (le_csSup (isCompact_Icc.image hc.neg).bddAbove
      (mem_image_of_mem _ hmem)) (le_max_right _ _)
  rw [ht',← neg_div,div_le_iff₀ (sub_pos.mpr h)] at h1
  have h2 := mul_le_mul_of_nonneg_left (show b - x ≤ r by linarith [hx.1]) h0
  linarith only [h1,h2]

/-- The radius fits inside the positive axis even at the bottom of the
coupling window. Its definition uses only the central defect. -/
def radius (a : ℝ) := a * height a ^ 6 / 32768

private theorem radius_small {a : ℝ} (ha : 0 < a) (ht : 1 ≤ height a) :
    radius a < 1 / 10 := by
  have h := Real.pow_div_factorial_le_exp _ (zero_le_one.trans ht) 6
  rw [show Real.exp (height a) = Real.exp 1 / a by
    rw [height,Real.exp_sub,Real.exp_log ha]] at h
  norm_num at h
  unfold radius
  linarith only [(le_div_iff₀ ha).mp h,Real.exp_one_lt_three]

/-- An estimate using just first derivatives on a neighbourhood fixed by
the current defect. There is no condition on the growth of the box, on
the sign of its slope or on its slope at any earlier coupling. -/
theorem local_readings {b : ℝ} (hb : 1 / 10 ≤ b)
    (ha : 0 < A b (2 * N)) (hu : A b (2 * N) ≤ 1) :
    let a := A b (2 * N)
    let T := height a
    let r := radius a
    factor a * weightedShift N b ≤
      2 * Real.exp 9 * 32768 * (32768 + down N b r) *
        max 1 (spread N b r * r / T) ^ 4 := by
  intro a T r
  let D := 32768 + down N b r
  let J := max 1 (spread N b r * r / T)
  have hp : 0 < a := ha
  have ht : 1 ≤ T := by
    change 1 ≤ 1 - Real.log a
    linarith only [Real.log_nonpos hp.le (show a ≤ 1 from hu)]
  have ht' := zero_lt_one.trans_le ht
  have hr0 : r = a * T ^ 6 / 32768 := rfl
  have hr : 0 < r := by rw [hr0]; positivity
  have hrb : r < b := (radius_small hp ht).trans_le hb
  have hJ : 1 ≤ J := le_max_left _ _
  have hj := zero_lt_one.trans_le hJ
  have hTJ := le_mul_of_one_le_right ht'.le hJ
  have hd : 0 ≤ down N b r := le_max_left _ _
  have hD : 0 ≤ D := by unfold D; positivity
  have hg : spread N b r * r ≤ T * J := by
    rw [mul_comm T]
    exact (div_le_iff₀ ht').mp (le_max_right _ _)
  have hq := measured N hr hrb ha (ht.trans hTJ) hTJ hg
  have hP : peak N b r ≤ D * r := by
    refine (peak_le N hr hrb).trans ?_
    have hh : a ≤ 32768 * r := by
      rw [hr0]
      linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 6)) hp.le]
    change a + down N b r * r ≤ (32768 + down N b r) * r
    linarith only [hh]
  have h2 := hq.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (sq_nonneg _))
  have h1 : factor a ≤ a * T ^ 2 := by
    unfold factor
    apply mul_le_mul_of_nonneg_left _ hp.le
    change Real.log a ^ 2 ≤ (1 - Real.log a) ^ 2
    nlinarith [Real.log_nonpos hp.le (show a ≤ 1 from hu)]
  have h0 : 0 ≤ factor a := mul_nonneg hp.le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h2 h0).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  change a * T ^ 2 * (2 * Real.exp 9 * (D * r) / (r / (T * J) ^ 2) ^ 2) =
    2 * Real.exp 9 * 32768 * D * J ^ 4
  rw [hr0]
  field_simp

/-- On the small-slope band, exceeding the displayed constant forces
a preceding negative slope below -K or a nearby half-box variance
of order at least 1 / (a² (1 - log a)^11). -/
theorem spike {b K : ℝ} (hb : 1 / 10 ≤ b) (hK : 0 ≤ K)
    (ha : 0 < A b (2 * N)) (hu : A b (2 * N) ≤ 1) (hs : |S b| ≤ 1)
    (hq : 2 * Real.exp 9 * 32768 * (32768 + K) <
      factor (A b (2 * N)) * weightedShift N b) :
    let a := A b (2 * N)
    let r := radius a
    (∃ x ∈ Icc (b - r) b, S x < -K) ∨
      ∃ x ∈ Ioo (b - r) (b + r),
        134217728 < a ^ 2 * height a ^ 11 * Klitys.actionVariance χ x H := by
  intro a r
  let T := height a
  have hp : 0 < a := ha
  have ht : 1 ≤ T := by
    change 1 ≤ 1 - Real.log a
    linarith only [Real.log_nonpos hp.le (show a ≤ 1 from hu)]
  have ht' := zero_lt_one.trans_le ht
  have hr0 : r = a * T ^ 6 / 32768 := rfl
  have hr : 0 < r := by rw [hr0]; positivity
  have hsmall : r < 1 / 10 := radius_small hp ht
  by_cases hd : K < down N b r
  · left
    by_contra! h
    apply hd.not_ge
    apply max_le hK
    apply csSup_le
    · exact ⟨-S b,b,⟨sub_le_self _ hr.le,le_rfl⟩,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    linarith only [h x hx]
  right
  have hw : T < spread N b r * r := by
    by_contra! hh
    have h := local_readings N hb ha hu
    change factor a * weightedShift N b ≤ 2 * Real.exp 9 * 32768 * (32768 + down N b r) *
      max 1 (spread N b r * r / T) ^ 4 at h
    rw [max_eq_left ((div_le_one ht').mpr hh),one_pow,mul_one] at h
    exact hq.not_ge (h.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hd]) (by positivity)))
  have hc := su2GaugeCarrier.continuous_wilsonPlaq
  have hm : μ (b - r) ≤ μ b := Klitys.ymExpect4D_plaqSum_mono hc (by linarith) _
  have hn : μ b ≤ μ (b + r) := Klitys.ymExpect4D_plaqSum_mono hc (by linarith) _
  have hf : |2 * μ b - m₀ b| ≤ 1 := by
    change |Klitys.defectSlope χ b (2 * N)| ≤ 1 at hs
    rw [Klitys.defectSlope,Klitys.meanActionHalf_of_pos χ b (NeZero.pos _)] at hs
    exact hs
  have hd' : spread N b r ≤ 2 * (μ (b + r) - μ (b - r)) + 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hf
    unfold spread
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [hl,hu,hm,hn]
  have hv := hw.trans_le (mul_le_mul_of_nonneg_right hd' hr.le)
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope μ (fun t ↦ Klitys.actionVariance χ t H)
    (show b - r < b + r by linarith)
    (fun t _ ↦ (Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H).continuousAt.continuousWithinAt)
    (fun t _ ↦ Klitys.hasDerivAt_ymExpect4D_plaqSum hc t H)
  refine ⟨x,hx,?_⟩
  rw [eq_div_iff (by linarith : b + r - (b - r) ≠ 0)] at hx'
  have ht2 : T < 8 * r ^ 2 * Klitys.actionVariance χ x H := by
    linarith only [hv,ht,hsmall,congrArg (fun y : ℝ ↦ y * r) hx']
  rw [hr0] at ht2
  change 134217728 < a ^ 2 * T ^ 11 * Klitys.actionVariance χ x H
  apply lt_of_mul_lt_mul_left _ ht'.le
  linarith only [ht2]

open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_floor)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (nonlinear)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
local notation "M" => dyadicConfBase N
local notation "base" => ((187 : ℝ) / 1000)

/-- Apply the centred estimate at the small-response points of root 2719.
The two alternatives refer to the same box and to a radius determined by
its defect at the point supplied by that root. -/
theorem on_failure (hs : A base N ≤ 1 / 80) {β : ℝ} (hb : base ≤ β)
    (hf : ¬ ColdCoupling A β) (j : ℕ) {ε K : ℝ} (hε : 0 < ε) (hu : ε ≤ 1)
    (hk : 0 ≤ K) :
    ∀ᶠ k : ℕ in atTop, ∃ b ∈ Ioo (start N j) (start N (k + 1)),
      b < β ∧ A b (2 * M k) ∈ Ioo (0 : ℝ) ε ∧
      slope (M k) b ∈ Icc (ε / 4) (ε / 2) ∧
      nonlinear (2 * M k) k b ∈ Ioo (0 : ℝ) ε ∧
      (let a := A b (2 * M k)
       let r := radius a
       (∃ x ∈ Icc (b - r) b, slope (M k) x < -K) ∨
         ∃ x ∈ Ioo (b - r) (b + r),
           134217728 < a ^ 2 * height a ^ 11 *
             Klitys.actionVariance χ x (boxHalf4D (2 * M k))) := by
  have hc : 0 < 2 * Real.exp 9 * 32768 * (32768 + K) := by positivity
  filter_upwards [WilsonSmallSlope.unbounded_at_zero_slope N hs hb hf j hε hc] with k h
  obtain ⟨b,hb',hb'',ha,hS,hR,hq,_⟩ := h
  refine ⟨b,hb',hb'',ha,hS,hR,?_⟩
  have h0 : 1 / 10 ≤ b := by linarith only [start_floor N j,hb'.1]
  have h1 : |slope (M k) b| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hε,hS.1], by linarith only [hu,hS.2]⟩
  exact spike (M k) h0 hk ha.1 (ha.2.le.trans hu) h1 hq

end
end Aperanton.WilsonEndDisc
