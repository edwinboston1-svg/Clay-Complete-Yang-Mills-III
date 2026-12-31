/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdBoundaryOfTheWilsonHierarchyFromBothTransverseDirectionsOfSU24D
import Aperanton.EachZoomOfTheHierarchyMayLoseAnythingUnderSevenFiftieths4D
import Aperanton.PlaquetteLargeFieldRate4D
import Aperanton.OneLinkDobrushinColdWindow4D

/-!
# Recovering the fine comparison from the next SU(2) Wilson weight

For a normalized fourth power W of the fine weight, the value of its fourfold
Haar convolution at the identity measures a square. Integrating the centred
kernel on two copies of an angular ball gives a lower bound for that square.
This estimates the size of a fine fluctuation from the *next* weight.

The resulting bound on the signed move holds for every later blocking level,
with one starting side shared by the whole region. Independently, the range
of the log weight falls by a fourth-power estimate after the stiffness
bound reaches 1/34. This gives the cutoff 8β + 8 log(34β) + 2.

All box comparisons below are the signed expressions on the periodic lattices.
The cancellation of a constant shift is used before applying the one-link
estimate to the difference of the two boxes.
-/

set_option autoImplicit false

open MeasureTheory Real Filter Topology Set
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv)
open Aperanton.EachZoom4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (su2Angle su2Angle_nonneg su2Angle_inv su2_angle_mul_le continuous_su2Angle
    su2HalfTrace_eq_re_00)
open Aperanton.PlaquetteLargeFieldRate4D (su2_ball_mass_ge su2Angle_le_pi)
open Aperanton.WilsonZoomStiffness
open Aperanton.WilsonTransverseBoundary (nextBound zoom_stiff)
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D
  (zoomLog continuous_zoomLog zoomLog_conj secondDiff)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (convLog conv4)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (hconv_eq_one_add_of_integral_one conv4_const_mul integral_comp_mul_inv abs_hconv_self_le)
open Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D
  (integral_hconv_eq_mul)
open Aperanton.WilsonSeamAndBulkInvariance4D (swapDefect4D_add_const_eq)
open Aperanton.OneLinkDobrushinColdWindow4D (exists_oneLinkBound_le swapDefect4D_le_oneLink)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelDefect)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open private depth_drop next_pos from
  Aperanton.ColdBoundaryOfTheWilsonHierarchyFromBothTransverseDirectionsOfSU24D
open private bound_of_trace from
  Aperanton.TransverseVarianceAndTheLossOfStiffnessAlongTheWilsonHierarchyOfSU24D

namespace Aperanton.WilsonInverseStep

noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

private lemma itg {ν : Measure G} [IsFiniteMeasure ν] {f : G → ℝ} (h : Continuous f) :
    Integrable f ν := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma pair_ct (ν : Measure G) [IsFiniteMeasure ν] {f : G → G → ℝ}
    (h : Continuous (Function.uncurry f)) : Continuous fun x ↦ ∫ y, f x y ∂ν :=
  continuous_integral_compact ν f h

private lemma change_order (ν ρ : Measure G) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {f : G → G → ℝ} (h : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂ρ ∂ν) = ∫ y, ∫ x, f x y ∂ν ∂ρ :=
  integral_integral_swap (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma kernel_sq {a : G → ℝ} (hi : ∀ x, a x⁻¹ = a x)
    (x y : G) :
    (∫ z, a (x * z⁻¹) * a (y * z⁻¹) ∂μ₀) = hconv G a a (x * y⁻¹) := by
  unfold hconv
  rw [← integral_mul_right_eq_self (fun z ↦ a (x * z⁻¹) * a (y * z⁻¹)) y]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, hi]

/-- The square of the signal averaged on a set of middle links. -/
private lemma kernel_energy {a : G → ℝ} (ha : Continuous a) (hi : ∀ x, a x⁻¹ = a x)
    (ν : Measure G) [IsFiniteMeasure ν] :
    (∫ z, (∫ x, a (x * z⁻¹) ∂ν) ^ 2 ∂μ₀) =
      ∫ x, ∫ y, hconv G a a (x * y⁻¹) ∂ν ∂ν := by
  let F (x z : G) := a (x * z⁻¹)
  have hf : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have ht : Continuous fun z ↦ ∫ x, F x z ∂ν :=
    pair_ct ν (f := fun z x ↦ F x z) (hf.comp (continuous_snd.prodMk continuous_fst))
  have h := change_order μ₀ ν (f := fun z x ↦ F x z * (∫ y, F y z ∂ν))
    (by exact (hf.comp (continuous_snd.prodMk continuous_fst)).mul (ht.comp continuous_fst))
  simp_rw [integral_mul_const, ← sq] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  have h' := change_order μ₀ ν (f := fun z y ↦ F x z * F y z)
    (by unfold F Function.uncurry; fun_prop)
  simp_rw [integral_const_mul] at h'
  exact h'.trans (integral_congr_ae (Eventually.of_forall fun y ↦ kernel_sq hi x y))

private lemma cap_bound {a : G → ℝ} (ha : Continuous a) (hi : ∀ x, a x⁻¹ = a x)
    {S : Set G} (hS : MeasurableSet S) (hm : 0 < (μ₀).real S)
    (h : ∀ x ∈ S, ∀ z ∈ S, 1 / 10 ≤ a (x * z⁻¹)) :
    ((μ₀).real S) ^ 3 / 10000 ≤ ∫ x, hconv G a a x ^ 2 ∂μ₀ := by
  let m := (μ₀).real S
  let A := hconv G a a
  let F (z : G) := ∫ x in S, a (x * z⁻¹) ∂μ₀
  have hm0 : 0 < m := hm
  have hc : Continuous A := continuous_hconv G ha ha
  have hf : Continuous F := pair_ct _ (f := fun z x ↦ a (x * z⁻¹))
    (by unfold Function.uncurry; fun_prop)
  have hu (z : G) (hz : z ∈ S) : m / 10 ≤ F z := by
    have hl := setIntegral_mono_on (μ := μ₀) (integrable_const (1 / 10 : ℝ))
      (itg (show Continuous fun x ↦ a (x * z⁻¹) by fun_prop)) hS (fun x hx ↦ h x hx z hz)
    rw [setIntegral_const, smul_eq_mul] at hl
    unfold F m
    linarith only [hl]
  have hl : m ^ 3 / 100 ≤ ∫ x in S, ∫ y in S, A (x * y⁻¹) ∂μ₀ ∂μ₀ := by
    have hl := setIntegral_mono_on (μ := μ₀) (integrable_const ((m / 10) ^ 2))
      (itg (hf.pow 2)) hS (fun z hz ↦ pow_le_pow_left₀ (by positivity) (hu z hz) 2)
    have hu := setIntegral_le_integral (s := S) (μ := μ₀) (itg (hf.pow 2))
      (Eventually.of_forall fun z ↦ sq_nonneg (F z))
    rw [setIntegral_const, smul_eq_mul] at hl
    unfold A
    rw [← kernel_energy ha hi]
    change m ^ 3 / 100 ≤ ∫ z, F z ^ 2 ∂μ₀
    change m * (m / 10) ^ 2 ≤ _ at hl
    simp only [Pi.pow_apply] at hl hu
    linarith only [hl, hu]
  let d := m / 100
  let E := ∫ x, A x ^ 2 ∂μ₀
  have hu (x : G) :
      2 * d * (∫ y in S, A (x * y⁻¹) ∂μ₀) ≤ E + m * d ^ 2 := by
    have hx : Continuous fun y : G ↦ A (x * y⁻¹) := by fun_prop
    have hp := integral_mono (μ := (μ₀).restrict S) (itg (hx.const_mul (2*d)))
      (itg ((hx.pow 2).add (continuous_const (y := d ^ 2))))
      (fun y ↦ by dsimp; linarith only [sq_nonneg (A (x * y⁻¹) - d)])
    have hs := setIntegral_le_integral (s := S) (μ := μ₀) (itg (hx.pow 2))
      (Eventually.of_forall fun y ↦ sq_nonneg (A (x * y⁻¹)))
    simp only [Pi.add_apply, Pi.pow_apply] at hp hs
    rw [integral_const_mul, integral_add (f := fun y ↦ A (x * y⁻¹) ^ 2)
        (itg (hx.pow 2)) (integrable_const _),
      setIntegral_const, smul_eq_mul] at hp
    have he := integral_comp_mul_inv
      (fun y ↦ A y ^ 2) x
    unfold E m
    linarith only [hp, hs, he]
  have hg := pair_ct ((μ₀).restrict S) (f := fun x y ↦ A (x * y⁻¹))
    (by unfold Function.uncurry; fun_prop)
  have ht := integral_mono (μ := (μ₀).restrict S) (itg (hg.const_mul (2*d)))
    (integrable_const _) hu
  rw [integral_const_mul, setIntegral_const, smul_eq_mul] at ht
  change _ ≤ m * (E + m * d ^ 2) at ht
  have hm' : 0 < m := hm
  have hr := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * d by unfold d; positivity)
  change m ^ 3 / 10000 ≤ E
  apply le_of_mul_le_mul_left _ hm'
  unfold d at ht hr
  linarith only [hr, ht]

private lemma finite_peak (W : Ways G) (x : G) :
    |W.wt x - (∫ y, W.wt y ∂μ₀)| ≤ W.wt 1 - (∫ y, W.wt y ∂μ₀) := by
  let m (i : W.way) := ∫ y, W.fn i y ∂μ₀
  let v (z : G) (i : W.way) := W.fn i z - m i
  let M := ∫ y, W.wt y ∂μ₀
  have hi (z : G) : ∑ i, W.fn i z * m i = M := by
    unfold M m
    rw [← integral_comp_mul_inv W.wt z]
    simp_rw [W.split]
    rw [integral_finsetSum _ fun i _ ↦ itg
      (show Continuous (fun y ↦ W.fn i z * W.fn i y) from continuous_const.mul (W.cont i))]
    simp_rw [integral_const_mul]
  have hh : ∑ i, m i * m i = M := by
    have h : (∫ z, ∑ i, W.fn i z * m i ∂μ₀) = M := by simp_rw [hi]; simp
    rw [integral_finsetSum _ fun i _ ↦ itg
      (show Continuous (fun z ↦ W.fn i z * m i) from (W.cont i).mul continuous_const)] at h
    simp_rw [integral_mul_const] at h
    exact h
  have hv (z y : G) : ∑ i, v z i * v y i = W.wt (z * y⁻¹) - M := by
    simp_rw [show ∀ i, v z i * v y i = W.fn i z * W.fn i y - W.fn i z * m i -
      W.fn i y * m i + m i * m i from fun _ ↦ by unfold v; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hi, hi, hh, ← W.split]
    ring
  have h (z : G) : ∑ i, (v z i) ^ 2 = W.wt 1 - M := by
    simp_rw [sq]; rw [hv, mul_inv_cancel]
  have eq := hv x 1
  rw [inv_one, mul_one] at eq
  change |W.wt x - M| ≤ W.wt 1 - M
  rw [← eq]
  have h1 := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (v x i - v 1 i))
  have h2 := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (v x i + v 1 i))
  simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h] at h1
  simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h] at h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

private lemma normalized_peak {f : G → ℝ} (hf : Reached f) (hm : ∫ y, f y ∂μ₀ = 1) (x : G) :
    |f x - 1| ≤ f 1 - 1 := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  have hl : Tendsto (fun i ↦ ∫ y, (W i).wt y ∂μ₀) atTop (𝓝 1) := by
    rw [← hm]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun i ↦ (W i).cont_wt.aestronglyMeasurable) (integrable_const _)
      (fun i ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall hW)
    rw [Real.norm_of_nonneg ((W i).pos y).le]
    exact hB i y
  exact le_of_tendsto_of_tendsto' ((hW x).sub hl).abs ((hW 1).sub hl) fun i ↦ finite_peak (W i) x

/-- The actual normalized coarse peak minus one. -/
def excess (V : G → ℝ) :=
  exp (V 1) / (∫ x, exp (V x) ∂μ₀) - 1

/-- The fourth power of the plaquette weight divided by its Haar mean. -/
def thick (V : G → ℝ) (x : G) :=
  (∫ y, exp (4 * V y) ∂μ₀)⁻¹ * exp (4 * V x)

private lemma thick_facts {V : G → ℝ} (hr : Reached fun x ↦ exp (V x)) :
    Reached (thick V) ∧ (∫ x, thick V x ∂μ₀) = 1 := by
  have hp := integral_exp_pos (itg (ν := μ₀) hr.four.cont)
  refine ⟨hr.four.scale (inv_pos.mpr hp), ?_⟩
  unfold thick
  rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

private lemma conv4_excess {V : G → ℝ} (hr : Reached fun x ↦ exp (V x)) :
    excess (convLog V 4 0) = ∫ x, (hconv G (thick V) (thick V) x - 1) ^ 2 ∂μ₀ := by
  let w := fun x ↦ exp (4 * V x)
  let C := ∫ y, w y ∂μ₀
  have h : Reached w := hr.four
  have hc : Continuous (hconv G w w) := h.conv.cont
  have he (x : G) : exp (convLog V 4 0 x) = conv4 w x := by
    simp only [convLog, zero_mul, add_zero, w]
    exact exp_log (h.conv.conv.pos x)
  have hm : (∫ x, conv4 w x ∂μ₀) = C ^ 4 := by
    unfold conv4
    rw [integral_hconv_eq_mul hc hc, integral_hconv_eq_mul h.cont h.cont]
    unfold C
    ring
  have hx : excess (convLog V 4 0) = conv4 (thick V) 1 - 1 := by
    unfold excess
    simp_rw [he]
    change _ = conv4 (fun y ↦ C⁻¹ * w y) 1 - 1
    rw [hm, conv4_const_mul, inv_pow, div_eq_mul_inv, mul_comm]
  obtain ⟨ht, hu⟩ := thick_facts hr
  have h1 : (∫ y, hconv G (thick V) (thick V) y ∂μ₀) = 1 := by
    rw [integral_hconv_eq_mul ht.cont ht.cont, hu, one_mul]
  rw [hx, conv4, hconv_eq_one_add_of_integral_one ht.conv.cont ht.conv.cont h1 h1,
    add_sub_cancel_left]
  unfold hconv
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change (hconv G (thick V) (thick V) (1 * y⁻¹) - 1) * (hconv G (thick V) (thick V) y - 1) =
    (hconv G (thick V) (thick V) y - 1) ^ 2
  rw [one_mul, ht.conv.back, sq]

variable {V : G → ℝ} {b : ℝ}

private lemma identity_loss (hr : Reached fun x ↦ exp (V x)) (hs : Stiff V b) (x : G) :
    V 1 - V x ≤ b * su2Angle x ^ 2 := by
  have e : (x.1.1 0 0).re = cos (su2Angle x) := by
    have hx := su2HalfTrace_sq_le_one x
    change (x.1.1 0 0).re ^ 2 ≤ 1 at hx
    rw [su2Angle, su2HalfTrace_eq_re_00, cos_arccos (by nlinarith) (by nlinarith)]
  have h := bound_of_trace hr.conj_energy x e (hs (arccos (cos (su2Angle x)))) 1
  have hi : V x⁻¹ = V x := exp_injective (hr.back x)
  rw [secondDiff, one_mul, one_mul, hi, arccos_cos (su2Angle_nonneg _) (su2Angle_le_pi _)] at h
  linarith only [h]

/-- A ball on which two fine links still sample the excess at the identity. -/
def radius (b : ℝ) := 1 / (14 * √(1 + b))

/-- A positive lower bound for the normalized peak left after one blocking.
The cube of the ball mass is the cost of the two averaging inequalities. -/
def threshold (b : ℝ) := (radius b ^ 3 / (6 * π ^ 3)) ^ 3 / 10000

theorem threshold_pos (hb : 0 ≤ b) : 0 < threshold b := by
  unfold threshold radius
  positivity

private lemma ball_high (hr : Reached fun x ↦ exp (V x)) (hs : Stiff V b) (hb : 0 ≤ b)
    (hp : 6 / 5 ≤ thick V 1) (x : G) (hx : su2Angle x ≤ 2 * radius b) :
    1 / 10 ≤ thick V x - 1 := by
  have hq : b * (2 * radius b) ^ 2 ≤ 1 / 49 := by
    have ht : 0 < 1 + b := by positivity
    unfold radius
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt ht.le]
    field_simp
    linarith
  have h1 := (identity_loss hr hs x).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (su2Angle_nonneg x) hx 2) hb).trans hq)
  have h2 : (1 - 4 / 49 : ℝ) ≤ exp (4 * V x - 4 * V 1) :=
    le_trans (by linarith only [h1]) (add_one_le_exp _)
  have eq : thick V x = exp (4 * V x - 4 * V 1) * thick V 1 := by
    unfold thick
    rw [exp_sub]
    field_simp
  rw [eq]
  linarith only [mul_le_mul h2 hp (by norm_num) (exp_pos _).le]

/-- Inverse estimate on the genuine fourth power followed by four Haar convolutions.
It holds without a premise on any lattice partition function. -/
theorem peak_survives_blocking (hr : Reached fun x ↦ exp (V x)) (hs : Stiff V b)
    (hb : 0 ≤ b) (hp : 6 / 5 ≤ thick V 1) :
    threshold b ≤ excess (convLog V 4 0) := by
  let S := {x : G | su2Angle x < radius b}
  have hS : MeasurableSet S := (isOpen_lt continuous_su2Angle continuous_const).measurableSet
  have hrad : 0 < radius b := by unfold radius; positivity
  have hle : radius b ≤ π := by
    have h : 1 ≤ √(1 + b) := Real.one_le_sqrt.mpr (by linarith)
    exact le_trans (div_le_self (by norm_num) (by linarith : 1 ≤ 14 * √(1 + b)))
      (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π)
  have hm : radius b ^ 3 / (6 * π ^ 3) ≤ (μ₀).real S := su2_ball_mass_ge hrad hle
  obtain ⟨ht, hu⟩ := thick_facts hr
  have he := cap_bound (a := fun y ↦ thick V y - 1) (ht.cont.sub continuous_const)
    (fun y ↦ by rw [ht.back]) hS (lt_of_lt_of_le (by positivity) hm)
    (fun x hx z hz ↦ ball_high hr hs hb hp _ (by
      have h := su2_angle_mul_le x z⁻¹
      rw [su2Angle_inv] at h
      change su2Angle x < radius b at hx
      change su2Angle z < radius b at hz
      linarith only [hx, hz, h]))
  rw [conv4_excess hr]
  simp_rw [hconv_eq_one_add_of_integral_one ht.cont ht.cont hu hu, add_sub_cancel_left]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 3) (by norm_num)).trans he

private lemma common_side :
    ∃ M : ℕ, 0 < M ∧ ∀ V : G → ℝ, Continuous V →
      (∀ x y, V x - V y ≤ 11 / 100) → swapDefect4D G V 1 M ≤ 1 / 80 := by
  obtain ⟨j, hj, hl⟩ := exists_oneLinkBound_le (r := 11 / 200) (by norm_num) (by norm_num)
  refine ⟨2 * j + 1, by omega, fun V hv h ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  let c := 11 / 200 - V z
  have hr (x : G) : |V x + c| ≤ 11 / 200 := by
    unfold c
    exact abs_le.mpr ⟨by linarith only [h z x],
      by linarith only [show V x ≤ V z from hz (mem_univ x)]⟩
  have hx := swapDefect4D_le_oneLink (s := fun x ↦ V x + c) (hv.add continuous_const)
    hr (β := 1) zero_le_one hj (by norm_num)
  rw [swapDefect4D_add_const_eq G hv, mul_one] at hx
  exact hx.trans hl

private lemma range_of_thick (hr : Reached fun x ↦ exp (V x)) (hp : thick V 1 ≤ 6 / 5) :
    ∀ x y, V x - V y ≤ 11 / 100 := by
  obtain ⟨ht, hu⟩ := thick_facts hr
  intro x y
  have h1 := (abs_le.mp (normalized_peak ht hu x)).2
  have h2 := (abs_le.mp (normalized_peak ht hu y)).1
  have h3 : exp (4 * (V x - V y)) * thick V y = thick V x := by
    unfold thick
    rw [mul_sub, exp_sub]
    field_simp
  have h4 : exp (4 * (V x - V y)) ≤ 3 / 2 := by
    apply le_of_mul_le_mul_right _ (ht.pos y)
    rw [h3]
    linarith only [h1, h2, hp]
  have h5 : (3 : ℝ) / 2 ≤ exp (4 * (11 / 100)) := by
    rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (3 : ℝ) / 2 ≤ (11 / 100 + 1) ^ 4)
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  linarith only [exp_le_exp.mp (h4.trans h5)]

private lemma square_compare (a d D : ℝ) (h : |a - d| ≤ D) :
    exp a ^ 2 + exp d ^ 2 ≤ 2 * exp (D ^ 2 / 2) * (exp a * exp d) := by
  have hh : cosh (a - d) ≤ exp (D ^ 2 / 2) := by
    refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
    have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at ht
    linarith only [ht]
  have h1 : exp (a - d) * (exp a * exp d) = exp a ^ 2 := by
    rw [← exp_add, ← exp_add, sq, ← exp_add]
    congr 1
    ring
  have h2 : exp (-(a - d)) * (exp a * exp d) = exp d ^ 2 := by
    rw [← exp_add, ← exp_add, sq, ← exp_add]
    congr 1
    ring
  have hs := mul_le_mul_of_nonneg_right hh (show 0 ≤ exp a * exp d by positivity)
  rw [Real.cosh_eq] at hs
  linarith only [hs, h1, h2]

private lemma half_range {D : ℝ} (hr : Reached fun x ↦ exp (V x))
    (hd : ∀ x y, V x - V y ≤ D) (x y : G) :
    WilsonTransverseBoundary.halfLog V x - WilsonTransverseBoundary.halfLog V y ≤ D ^ 2 / 2 := by
  let f (z : G) := exp (V z)
  have hf : Continuous f := hr.cont
  have hy : Continuous fun z : G ↦ f (y * z⁻¹) := hf.comp (continuous_const.mul continuous_inv)
  let C := 2 * exp (D ^ 2 / 2)
  have hle := integral_mono (μ := μ₀)
    (itg (show Continuous fun z ↦ f (y * z⁻¹) ^ 2 + f z ^ 2 from (hy.pow 2).add (hf.pow 2)))
    (itg (show Continuous fun z ↦ C * (f (y * z⁻¹) * f z) from continuous_const.mul (hy.mul hf)))
    (fun z ↦ square_compare (V (y * z⁻¹)) (V z) D
      (abs_le.mpr ⟨by linarith only [hd z (y * z⁻¹)], hd _ _⟩))
  rw [integral_add (f := fun z ↦ f (y * z⁻¹) ^ 2) (g := fun z ↦ f z ^ 2)
    (itg (hy.pow 2)) (itg (hf.pow 2)), integral_const_mul,
    integral_comp_mul_inv
      (fun z ↦ f z ^ 2) y] at hle
  have hx := (le_abs_self _).trans
    (abs_hconv_self_le hf x)
  have h0 : 0 < hconv G f f y := hr.conv.pos _
  have ht : hconv G f f x ≤ exp (D ^ 2 / 2) * hconv G f f y := by
    unfold C at hle
    unfold hconv at hx ⊢
    linarith only [hx, hle]
  have hlog := log_le_log (show 0 < hconv G f f x from hr.conv.pos x) ht
  rw [log_mul (exp_pos _).ne' h0.ne', log_exp] at hlog
  change log (hconv G f f x) - log (hconv G f f y) ≤ _
  linarith only [hlog]

/-- The log oscillation of a blocked weight is at most 32 times the fourth power
of the input log oscillation. The two squarings use the same Haar normalization. -/
theorem blocking_range {D : ℝ} (hr : Reached fun x ↦ exp (V x))
    (hd : ∀ x y, V x - V y ≤ D) (x y : G) :
    convLog V 4 0 x - convLog V 4 0 y ≤ 32 * D ^ 4 := by
  let W := fun z ↦ 4 * V z
  let U := WilsonTransverseBoundary.halfLog W
  have hw : Reached fun z ↦ exp (W z) := hr.four
  have he : (fun z ↦ exp (U z)) = hconv G (fun z ↦ exp (W z)) (fun z ↦ exp (W z)) := by
    funext z
    exact exp_log (hw.conv.pos z)
  have hu : Reached fun z ↦ exp (U z) := by rw [he]; exact hw.conv
  have hd' : ∀ p q, W p - W q ≤ 4 * D := fun p q ↦ by unfold W; linarith only [hd p q]
  have eq (p : G) : WilsonTransverseBoundary.halfLog U p = convLog V 4 0 p := by
    rw [WilsonTransverseBoundary.halfLog, he]
    simp only [convLog, conv4, W, zero_mul, add_zero]
  rw [← eq, ← eq]
  exact (half_range hu (half_range hw hd') x y).trans_eq (by ring)

/-- The actual log weight at level k, including the initial coupling. -/
def energy (β : ℝ) := zoomLog (fun x ↦ β * χ x)

/-- A stiffness bound at each individual level. -/
def budget (β : ℝ) : ℕ → ℝ
  | 0 => β
  | k+1 => nextBound (budget β k)

variable {β : ℝ}

private lemma actual (hβ : 0 ≤ β) (k : ℕ) : Reached fun x ↦ exp (energy β k x) :=
  reached_zoomLog (reached_wilson su2FundRep hβ) _

private lemma follow (hβ : 0 ≤ β) (k : ℕ) :
    0 ≤ budget β k ∧ Stiff (energy β k) (budget β k) := by
  induction k with
  | zero => exact ⟨hβ, wilson_stiff hβ⟩
  | succ k ih =>
    have hr := actual hβ k
    rw [budget]
    rcases ih.1.eq_or_lt with hz|hp
    · have h := ih.2
      rw [← hz] at h ⊢
      have hx := zoom_loss hr.cont_energy hr.conj_energy h le_rfl
      simp only [remaining, nextBound, zero_div, sub_zero] at hx ⊢
      exact ⟨le_rfl, hx⟩
    exact ⟨(next_pos hp).le,
      zoom_stiff hr.cont_energy hr.conj_energy ih.2 hp⟩

private lemma budget_small (hβ : 0 ≤ β) (k : ℕ)
    (h : 8 * β + 8 * log (34 * β) ≤ k) : budget β k ≤ 1 / 34 := by
  by_contra! he
  have hk : ∀ n, 1 / 34 < budget β n →
      8 * budget β n + 8 * log (34 * budget β n) + n ≤ 8 * β + 8 * log (34 * β) := by
    intro n
    induction n with
    | zero => intro _; simp [budget]
    | succ n ih =>
      intro hn
      rw [budget] at hn ⊢
      have hh := (follow hβ n).1
      have hp : 1 / 34 < budget β n := hn.trans_le (by
        unfold nextBound
        exact sub_le_self _ (by positivity))
      have hx : 0 < budget β n := by linarith
      have hy : 0 < nextBound (budget β n) := by linarith
      have hd := depth_drop hx
      unfold WilsonTransverseBoundary.depth at hd
      have hj := ih hp
      rw [log_mul (by norm_num) hy.ne', log_mul (by norm_num) hx.ne'] at hd
      rw [log_mul (by norm_num) hx.ne'] at hj
      rw [log_mul (by norm_num) hy.ne', Nat.cast_succ]
      linarith only [hd, hj]
  have hg := log_nonneg (show 1 ≤ 34 * budget β k by linarith)
  linarith only [he, hg, hk k he, h]

private lemma range_two_later (hβ : 0 ≤ β) (k : ℕ)
    (h : budget β k ≤ 1 / 34) (x y : G) :
    energy β (k+2) x - energy β (k+2) y ≤ 11 / 100 := by
  have hr := actual hβ k
  have h0 := follow hβ k
  have hd (u v : G) : energy β k u - energy β k v ≤ 10 / 34 := by
    have hu : energy β k u ≤ energy β k 1 := by
      have ht := normalized_peak (thick_facts hr).1 (thick_facts hr).2 u
      have hl : thick (energy β k) u ≤ thick (energy β k) 1 := by
        linarith only [(abs_le.mp ht).2]
      have hi := integral_exp_pos (itg (ν := μ₀) hr.four.cont)
      have hh := exp_le_exp.mp (le_of_mul_le_mul_left hl (inv_pos.mpr hi))
      linarith only [hh]
    have hpi : su2Angle v ^ 2 ≤ 10 := by
      have h1 := (su2Angle_le_pi v).trans pi_lt_d2.le
      exact (pow_le_pow_left₀ (su2Angle_nonneg v) h1 2).trans (by norm_num)
    have he := (identity_loss hr h0.2 v).trans
      (mul_le_mul h hpi (sq_nonneg _) (by norm_num))
    linarith only [hu, he]
  have hm (u v : G) : energy β (k+1) u - energy β (k+1) v ≤ 6 / 25 :=
    (blocking_range hr hd u v).trans (by norm_num)
  exact (blocking_range (actual hβ (k+1)) hm x y).trans (by norm_num)

private lemma to_all_sides (hβ : 0 ≤ β) (k : ℕ) {M : ℕ} (hM : 0 < M)
    (h : levelDefect χ β k M ≤ 1 / 80) (j N : ℕ) (hn : 2 ^ j * M ≤ N) :
    0 ≤ levelDefect χ β k N ∧ levelDefect χ β k N ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) := by
  have h0 (n : ℕ) : 0 ≤ levelDefect χ β k n := by
    rw [levelDefect_eq χ hβ]
    exact defect_nonneg (actual hβ k) n
  have hd (n : ℕ) :
      levelDefect χ β k (2 ^ n * M) ≤ 7 / 50 * (1 / 11) ^ (2 ^ n : ℕ) := by
    induction n with
    | zero => norm_num; linarith
    | succ n ih =>
      let w := (1 / 11 : ℝ) ^ (2 ^ n : ℕ)
      have hw : w < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      have ht : levelDefect χ β k (2 ^ n * M) < 7 / 50 := ih.trans_lt (by
        change 7 / 50 * w < 7 / 50; linarith only [hw])
      rw [pow_succ' 2 n, mul_assoc, mul_comm 2 (2 ^ n), pow_mul]
      refine ((ZoomSevenFiftieths4D.levelDefect_double_pairs su2FundRep hβ k _).1 ht).trans ?_
      have hsq := pow_le_pow_left₀ (h0 _) ih 2
      change 71 / 10 * _ ≤ 7 / 50 * w ^ 2
      change _ ≤ (7 / 50 * w) ^ 2 at hsq
      linarith only [hsq, sq_nonneg w]
  obtain ⟨i, hi, hi'⟩ := SwapDefectEverySide.exists_dyadic_bracket hM
    ((Nat.le_mul_of_pos_left M (by positivity : 0 < 2 ^ j)).trans hn)
  have hji : j ≤ i := by
    by_contra! hlt
    have hx := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (show i + 1 ≤ j by omega))
    omega
  have hh : levelDefect χ β k N ≤ 176 * levelDefect χ β k (2 ^ i * M) := by
    rw [levelDefect_eq χ hβ, levelDefect_eq χ hβ]
    exact defect_le_176 (actual hβ k) (by positivity) hi
      (by rw [pow_succ', mul_assoc] at hi'; exact hi'.le)
  have hp : (1 / 11 : ℝ) ^ (2 ^ i : ℕ) ≤ (1 / 11) ^ (2 ^ j : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by norm_num) hji)
  refine ⟨h0 N, ?_⟩
  linarith only [hh, hd i, hp, show (0 : ℝ) ≤ (1 / 11 : ℝ) ^ (2 ^ j : ℕ) by positivity]

/-- The actual fourth power enters the interval of signed decay if its next
normalized weight is below the inverse threshold. The second alternative
follows directly from the two transverse rotations, without a coarse test. -/
private lemma range_at (hβ : 0 ≤ β) (k : ℕ)
    (h : excess (energy β (k + 1)) < threshold (budget β k) ∨
      8 * β + 8 * log (34 * β) + 2 ≤ k) :
    ∀ x y, energy β k x - energy β k y ≤ 11 / 100 := by
  rcases h with h|h
  · have hs := follow hβ k
    exact range_of_thick (actual hβ k) (le_of_not_ge fun hp ↦
      h.not_ge (peak_survives_blocking (actual hβ k) hs.2 hs.1 hp))
  by_cases hk : 2 ≤ k
  · have he := budget_small hβ (k-2) (by rw [Nat.cast_sub hk]; push_cast; linarith)
    have hh := range_two_later hβ (k-2) he
    rwa [Nat.sub_add_cancel hk] at hh
  have hsmall : β ≤ 1 / 34 := by
    by_contra! hgt
    have hl := Real.log_nonneg (show 1 ≤ 34 * β by linarith)
    have hk' : (k : ℝ) < 2 := by exact_mod_cast Nat.lt_of_not_ge hk
    linarith
  have hk1 : k ≤ 1 := by omega
  interval_cases k
  · intro x y
    change β * χ x - β * χ y ≤ _
    have hu := OneLinkDobrushinColdWindow4D.su2_abs_charPlaq_le
    have ht : β ≤ 11 / 400 := by
      by_contra! he
      have hl := Real.log_le_sub_one_of_pos (show 0 < (34 * β)⁻¹ by positivity)
      rw [Real.log_inv] at hl
      have hi : (34 * β)⁻¹ ≤ 6 / 5 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      norm_num at h
      linarith
    linarith only [ht, mul_le_mul_of_nonneg_left (abs_le.mp (hu x)).2 hβ,
      mul_le_mul_of_nonneg_left (abs_le.mp (hu y)).1 hβ]
  · have hd (x y : G) : energy β 0 x - energy β 0 y ≤ 4 / 34 := by
      change β * χ x - β * χ y ≤ _
      have hu := OneLinkDobrushinColdWindow4D.su2_abs_charPlaq_le
      linarith only [hsmall, mul_le_mul_of_nonneg_left (abs_le.mp (hu x)).2 hβ,
        mul_le_mul_of_nonneg_left (abs_le.mp (hu y)).1 hβ]
    exact fun x y ↦ (blocking_range (actual hβ 0) hd x y).trans (by norm_num)

/-- The same side M works for all couplings and all levels covered by either
test. The integral on the left uses twice the half variance minus the full
variance before taking its absolute value. -/
theorem signed_decay :
    ∃ M : ℕ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → ∀ k : ℕ,
      (excess (energy β (k+1)) < threshold (budget β k) ∨
        8 * β + 8 * log (34 * β) + 2 ≤ k) →
      ∀ l : ℕ, k ≤ l → ∀ j N : ℕ, ∀ [NeZero N], 2 ^ j * M ≤ N →
        |weightedMove χ β l N| ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) ∧
        levelDefect χ β l N ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) := by
  obtain ⟨M, hM, hside⟩ := common_side
  refine ⟨M, hM, fun β hβ k hk ↦ ?_⟩
  have hd (l : ℕ) (hl : k ≤ l) : ∀ x y, energy β l x - energy β l y ≤ 11 / 100 := by
    induction l, hl using Nat.le_induction with
    | base => exact range_at hβ k hk
    | succ l _ ih =>
      exact fun x y ↦ (blocking_range (actual hβ l) ih x y).trans (by norm_num)
  have hle (l : ℕ) (hl : k ≤ l) : levelDefect χ β l M ≤ 1 / 80 := by
    rw [levelDefect_eq χ hβ]
    exact hside _ (actual hβ l).cont_energy (hd l hl)
  intro l hl j N _ hn
  have hp := to_all_sides hβ l hM (hle l hl) j (2 * N) (by omega)
  have hq := to_all_sides hβ (l+1) hM (hle _ (by omega)) j N hn
  rw [weightedMove_eq (continuous_charPlaq G su2FundRep) (charPlaq_conj G su2FundRep) hβ]
  exact ⟨abs_le.mpr ⟨by linarith only [hp.2, hq.1], by linarith only [hp.1, hq.2]⟩,
    (to_all_sides hβ l hM (hle l hl) j N hn).2⟩

/-- A lower bound of 21/200 on every fine box forces a visible excess in the
next plaquette weight. This conclusion uses no coarse comparison premise. -/
theorem hot_forces_coarse_excess (hβ : 0 ≤ β) (k : ℕ)
    (hh : ∀ M : ℕ, 0 < M → 21 / 200 ≤ levelDefect χ β k M) :
    threshold (budget β k) ≤ excess (energy β (k+1)) ∧
      (k : ℝ) < 8 * β + 8 * log (34 * β) + 2 := by
  obtain ⟨M, hM, h⟩ := signed_decay
  have hx : ¬ (excess (energy β (k+1)) < threshold (budget β k) ∨
      8 * β + 8 * log (34 * β) + 2 ≤ k) := by
    intro he
    have hn : 0 < 2 ^ 2 * M := by positivity
    let _ : NeZero (2 ^ 2 * M) := ⟨hn.ne'⟩
    have h0 := (h β hβ k he k le_rfl 2 _ le_rfl).2
    exact (hh _ hn).not_gt (h0.trans_lt (by norm_num))
  exact ⟨le_of_not_gt (fun h ↦ hx (.inl h)), lt_of_not_ge (fun h ↦ hx (.inr h))⟩

end
end Aperanton.WilsonInverseStep
