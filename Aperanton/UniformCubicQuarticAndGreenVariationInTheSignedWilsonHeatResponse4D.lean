/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheNonlinearHeatContributionToBothSignedWilsonExcessBounds4D
import Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D

/-!
# Cubic, quartic and Green variation estimates at a common heat scale

The magnetic Green bound on the four dimensional box controls both the
pairing against the quadratic source and the sum along the differentiated
heat path. Neither estimate requires a factor growing with the heat scale
after rescaling by four to that scale and taking t at least 64 to that scale.

Subtract the half and full action identities at this time. The leading
action and the leading trace cancel. The result bounds the signed nonlinear
response at its coupling dependent depth, including the cost of the change
of depth. The bound on the remaining densities still carries a site count.
-/

namespace Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D (pairing)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (pairing_cont)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
  (EvenPeriods even_lower)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
  (quadraticSource quadratic_cont magnetic magnetic_cont)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (fourthPart cubicPart bareHigher mean_split residue nonlinear signed_uniform)
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (potential potential_cont correction correction_cont extra directions response)
open Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D (response_mass)
open Aperanton.SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D
  (quadratic_mass fourth_bound bracket_scale powers fourth_pos fourth_cont cubic_cont residue_pos)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
  (magneticPath path_sq path_cont scale_cost average_square allowance baseSize initial_size
   base_cont allowance_cont extra_bound)
open Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D
  (uniform_green uniform_six_planes)
open Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D (mean_principal)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D (dominate)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (traceError)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (radius)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.Peristrophe (ymExpect4D_sum)
open Aperanton.Klitys (plaqSum defectSlope meanActionHalf_of_pos meanActionFull_of_pos)

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ

section Box
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "V" => (Fintype.card (Site4D N) : ℝ)
local notation "Ω" => (Link4D N → G)

theorem cubic_green_bound (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {r : ℕ} (hl : ∀ a, 2 * 2 ^ r ≤ N a)
    {p : ℕ} (hp : p ≤ 16 * 4 ^ r) :
    t * Real.sqrt t * |E t N (cubicPart i j p)| ≤ 4704 * 2^r * V := by
  have hr := (mul_le_mul_of_nonneg_left (response_mass (N := N) t i j hp) ht.le)
  rw [mul_left_comm] at hr
  have hh := hr.trans (mul_le_mul_of_nonneg_left (uniform_green he ht h hl hp) (by positivity))
  have hd : ((2:ℝ)^r)^2 = 4^r := by
    rw [← pow_mul,mul_comm r,pow_mul (2:ℝ) 2 r]
    norm_num
  have hmass := hh.trans (show 4^r * (547 * V) ≤ (14 * (2:ℝ)^r)^2 * (3 * V) by
    rw [mul_pow,hd]
    linarith only [show 0 ≤ (4:ℝ)^r * V by positivity])
  refine (bracket_scale (X := fun U ↦ quadraticSource U i j) (Z := potential i j p)
    (quadratic_cont _ _) (potential_cont _ _ _) ht (by norm_num : (0:ℝ) ≤ 192)
    (by positivity : (0:ℝ) ≤ 14 * 2^r) (quadratic_mass he ht i j) hmass).trans ?_
  · have hs : Real.sqrt 3 ≤ 7/4 := by rw [Real.sqrt_le_iff]; norm_num
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 192 * (14 * 2^r)))
      (by positivity)).trans_eq (by ring)

theorem plane_green_bound (he : EvenPeriods N) {t : ℝ} {r : ℕ} (ht : 64 ^ r ≤ t)
    {i j : Fin 4} (h : i ≠ j) (hl : ∀ a, 2 * 2 ^ r ≤ N a) {p : ℕ} (hp : p ≤ 16 * 4 ^ r) :
    4^r * t * |E t N (fun U ↦ fourthPart i j U + cubicPart i j p U)| ≤ 4707 * V := by
  have hpos := lt_of_lt_of_le (by positivity) ht
  obtain ⟨ha,hb⟩ := powers ht
  have hq : 4^r * t * |E t N (fourthPart i j)| ≤ 9/4 * V := by
    rw [abs_of_nonneg (fourth_pos i j t)]
    refine le_trans ?_ (fourth_bound he hpos i j)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hpos.le)
      (fourth_pos _ _ _)
  have hc : 4^r * t * |E t N (cubicPart i j p)| ≤ 4704 * V := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt t by positivity)
    linear_combination (4:ℝ)^r * cubic_green_bound he hpos h hl hp + 4704 * V * hb
  rw [ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N (fourth_cont _ _)
    (cubic_cont _ _ _)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  linarith only [hq,hc,show 0 ≤ V by positivity]

theorem bare_green_bound (he : EvenPeriods N) {t : ℝ} {r : ℕ} (ht : 64 ^ r ≤ t)
    (hl : ∀ a, 2 * 2 ^ r ≤ N a) {p : ℕ} (hp : p ≤ 16 * 4 ^ r) :
    4^r * t * |E t N (bareHigher p)| ≤ 28242 * V := by
  let f (s : Plane) (U : Ω) :=
    fourthPart s.val.1 s.val.2 U + cubicPart s.val.1 s.val.2 p U
  have hc (s : Plane) (_ : s ∈ univ) : Continuous (f s) :=
    (fourth_cont _ _).add (cubic_cont _ _ _)
  have hpos := lt_of_lt_of_le (by positivity) ht
  unfold bareHigher
  rw [ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hc]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  have hh (s : Plane) : 4^r * t * |E t N (f s)| ≤ 4707 * V :=
    plane_green_bound he ht s.property.ne hl hp
  refine (sum_le_sum fun s _ ↦ hh s).trans_eq ?_
  rw [sum_planes]
  ring

theorem green_path_bound (he : EvenPeriods N) {r : ℕ} {t : ℝ} (ht : 64 ^ r ≤ t)
    {i j : Fin 4} (h : i ≠ j) (hl : ∀ a, 2 * 2 ^ r ≤ N a) {p : ℕ} (hp : p ≤ 16 * 4 ^ r) :
    4^r * E t N (magneticPath i j p) ≤ 375 * V := by
  let g (U : Ω) := pairing (magnetic U i j) (potential i j p U)
  have hg : Continuous g := pairing_cont (X := fun U ↦ magnetic U i j)
    (Z := potential i j p) (magnetic_cont _ _) (potential_cont _ _ _)
  have hh (U : Ω) : magneticPath i j p U ^ 2 ≤ (p*V*16) * g U := by
    rw [mul_assoc (p*V)]
    exact path_sq U _ _
  have ht' := lt_of_lt_of_le (by positivity) ht
  have hu : t * E t N g ≤ 547 * V := uniform_green he ht' h hl hp
  apply scale_cost ht (by positivity)
  refine (mul_le_mul_of_nonneg_left (average_square t (path_cont i j p) hg hh) ht'.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  have hn : (p:ℝ) ≤ 16 * 4^r := by exact_mod_cast hp
  have hz : 0 ≤ (4:ℝ)^r * V^2 := by positivity
  linear_combination 8752 * V^2 * hn + 593 * hz

private theorem green_allowance (he : EvenPeriods N) {r : ℕ} {t : ℝ} (ht : 64 ^ r ≤ t)
    {i j : Fin 4} (h : i ≠ j) (hl : ∀ a, 2 * 2 ^ r ≤ N a) :
    4^r * E t N (allowance i j (16*4^r)) ≤ 16848 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have hb : Continuous (fun U : Ω ↦ 174 * baseSize i j U) :=
    continuous_const.mul (base_cont _ _)
  have hd : Continuous (fun U : Ω ↦ 44 * magneticPath i j (16*4^r) U) :=
    continuous_const.mul (path_cont _ _ _)
  unfold allowance
  rw [ymExpect4D_add G hc t N hb hd,ymExpect4D_const_mul,ymExpect4D_const_mul]
  linear_combination 174 * initial_size he ht i j + 44 * green_path_bound he ht h hl le_rfl

theorem variation_bound (he : EvenPeriods N) {r : ℕ} {t : ℝ} (ht : 64 ^ r ≤ t)
    (hl : ∀ a, 2 * 2 ^ r ≤ N a) :
    4^r * |E t N (correction (16*4^r))| ≤ 202176 * V := by
  let f (s : Plane) (U : Ω) := allowance s.val.1 s.val.2 (16*4^r) U +
    allowance s.val.2 s.val.1 (16*4^r) U
  have hc := continuous_charPlaq G su2FundRep
  have hf (s : Plane) (_ : s ∈ univ) : Continuous (f s) :=
    (allowance_cont _ _ _).add (allowance_cont _ _ _)
  have hg : Continuous (fun U ↦ ∑ s, f s U) := continuous_finsetSum _ hf
  have h' (i : Fin 4) : 2 ^ r ≤ N i := by have := hl i; omega
  have h (U : Ω) : |correction (16*4^r) U| ≤ ∑ s, f s U := by
    unfold correction
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
    exact (abs_add_le _ _).trans (add_le_add
      (extra_bound U h' le_rfl _ _) (extra_bound U h' le_rfl _ _))
  refine (mul_le_mul_of_nonneg_left (dominate t (correction_cont _) hg h)
    (by positivity)).trans ?_
  rw [ymExpect4D_sum hc t univ f hf,mul_sum]
  have hh (s : Plane) : 4^r * E t N (f s) ≤ 2 * (16848 * V) := by
    unfold f
    rw [ymExpect4D_add G hc t N (allowance_cont _ _ _) (allowance_cont _ _ _),
      mul_add,two_mul]
    exact add_le_add (green_allowance he ht s.property.ne hl)
      (green_allowance he ht s.property.ne' hl)
  refine (sum_le_sum fun s _ ↦ hh s).trans_eq ?_
  rw [sum_planes]
  ring

theorem constant_action_error (he : EvenPeriods N) {r : ℕ} {t : ℝ} (ht : 64 ^ r ≤ t)
    (hl : ∀ i, 2 * 2 ^ r ≤ N i) :
    4^r * |2*t * (12 * V - E t N (plaqSum χ)) - 9 * V| ≤ 272793 * V := by
  have hp := lt_of_lt_of_le (by positivity) ht
  have h' (i : Fin 4) : 2 ^ r ≤ N i := by have := hl i; omega
  have ha : 4^r * |2*t * E t N (directions (16*4^r)) - 9 * V| ≤ 209745 * V := by
    rw [response (even_lower he) _ hp,add_sub_right_comm]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    linarith only [mean_principal t h',variation_bound he ht hl]
  have hb := bare_green_bound he ht hl le_rfl
  have hc := uniform_six_planes he hp hl le_rfl
  have hd := residue_pos (N := N) t (8*4^r)
  have hm := mean_split (N := N) (8*4^r) t
  rw [show 8*4^r + 8*4^r = 16*4^r by omega] at hm
  rw [hm]
  rw [← abs_of_pos (by positivity : (0:ℝ) < 4 ^ r),← abs_mul,abs_le] at ha ⊢
  rw [← abs_of_pos (by positivity : 0 < 4 ^ r * t),← abs_mul,abs_le] at hb
  have hz : 0 ≤ V := by positivity
  constructor
  · linear_combination ha.1 + 2 * hb.1 + 2 * mul_nonneg
      (show 0 ≤ (4:ℝ)^r * t by positivity) hd + 6564 * hz
  linear_combination ha.2 + 2 * hb.2 + 2 * hc

end Box

/-- At every available dyadic time the extensive leading coefficient
cancels. The numerator on the right is independent of the time index. -/
theorem signed_thermal_bound {l j : ℕ} (hl : 2 ≤ l) (hj : 2 ^ j ≤ l)
    {t : ℝ} (ht : 64 ^ j ≤ t) :
    4 ^ j * t * |defectSlope χ t (2 * l)| ≤ 256 * 272793 * (l:ℝ)^4 := by
  let _ : NeZero l := ⟨by omega⟩
  have hh : EvenPeriods (boxHalf4D (2 * l)) := by
    intro i
    fin_cases i
    · exact ⟨l,rfl,hl⟩
    all_goals exact ⟨2 * l,rfl,by omega⟩
  have hf : EvenPeriods (boxFull4D (2 * l)) :=
    fun i ↦ ⟨2 * l,by fin_cases i <;> rfl,by omega⟩
  have ha := constant_action_error hh ht (by
    intro i; fin_cases i <;> simp [boxHalf4D] <;> omega)
  have hb := constant_action_error hf ht (by
    intro i; fin_cases i <;> simp [boxFull4D] <;> omega)
  rw [card_site4D_half] at ha
  rw [card_site4D_full] at hb
  push_cast at ha hb
  have ht' := lt_of_lt_of_le (by positivity) ht
  rw [defectSlope,meanActionHalf_of_pos χ t (by omega),meanActionFull_of_pos χ t (by omega)]
  rw [← abs_of_pos (by positivity : (0:ℝ) < 4 ^ j),← abs_mul,abs_le] at ha hb
  rw [← abs_of_pos (by positivity : 0 < 4 ^ j * t),← abs_mul,abs_le]
  constructor
  · linear_combination ha.2 + hb.1 / 2
  linear_combination ha.1 + hb.2 / 2


/-- The estimate on the actual nonlinear heat response uses an independent
comparison time. The error of the principal trace is taken only once. -/
theorem nonlinear_bound {l m j B : ℕ} [NeZero l] (hl : 2 ≤ l) (hm : 2 ^ m ≤ l)
    {t : ℝ} (ht : 64 ^ m ≤ t) (hr : radius j ≤ 2 * l) (hv : 2 * (2 * l) ≤ 2 ^ j * B) :
    |nonlinear (2 * l) j t| ≤
      256 * 272793 * (l:ℝ)^4 / (4^m * t) + 207 * traceError B j := by
  have ht' : 1 ≤ t := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64)).trans ht
  have hp := zero_lt_one.trans_le ht'
  have h₁ := (le_div_iff₀' (by positivity : 0 < 4^m * t)).mpr
    (signed_thermal_bound hl hm ht)
  have h₂ := signed_uniform (by omega : 2 ≤ 2 * l) hr hv
    (by linarith only [ht'] : 1/10 ≤ t)
  rw [abs_le] at h₁ h₂ ⊢
  constructor
  · linear_combination h₁.1 + h₂.2
  linear_combination h₁.2 + h₂.1

end
end Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D
