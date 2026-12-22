/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
import Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D

/-!
# Cancellation of the contact in the covariant curvature equation

Pair the curvature with the curl of the centered Wilson current.
Each orientation contributes exactly three times the volume divided
by the coupling. The adjoint difference on the face is the contribution
of one axis to the link current. Its diagonal block is twice the
identity, so the three tangent derivatives in the Wilson law fix the
answer independently of every link.

The remaining term in the mean covariant Dirichlet energy of the
curvature is its pairing with the nonlinear source. The contact
cancels exactly in the signed full-box and half-box difference.
-/

namespace Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep loss)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos defectSlope)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont square diagonal Plane as_loss)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
  (EvenPeriods even_lower product_price)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (Exterior response traceAt column divAt one tangent_length)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

theorem left_transport {q : ℍ} (h : ‖q‖ = 1) (x y : ℍ) :
    D (q*x) y = D x (q⁻¹*y) := by
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have he : ‖q*x - y‖ = ‖x - q⁻¹*y‖ := by
    have hz := norm_mul q (x - q⁻¹*y)
    rw [h,one_mul,mul_sub,← mul_assoc,mul_inv_cancel₀ hn,one_mul] at hz
    exact hz
  have hs := congrArg (fun a : ℝ ↦ a^2) he
  simp only [norm_sub_sq_real,norm_mul,norm_inv,h,inv_one,one_mul] at hs
  linarith only [hs]

theorem right_transport {q : ℍ} (h : ‖q‖ = 1) (x y : ℍ) :
    D (x*q) y = D x (y*q⁻¹) := by
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have he : ‖x*q - y‖ = ‖x - y*q⁻¹‖ := by
    have hz := norm_mul (x - y*q⁻¹) q
    rw [h,mul_one,sub_mul,mul_assoc,inv_mul_cancel₀ hn,mul_one] at hz
    exact hz
  have hs := congrArg (fun a : ℝ ↦ a^2) he
  simp only [norm_sub_sq_real,norm_mul,norm_inv,h,inv_one,mul_one] at hs
  linarith only [hs]

variable [∀ i, NeZero (N i)]

theorem dual (U : Ω) (i : Fin 4) (d : Λ) (X Z : Y) :
    pairing (up U i d X) Z = pairing X (down U i (unitStep i + d) Z) := by
  have hf (x : Λ) : D (u U i x * X (x + unitStep i)) (Z x) =
      D (X (x + unitStep i)) (back U i (x + unitStep i) * Z (x + unitStep i + -unitStep i)) := by
    rw [back,add_sub_cancel_right,← sub_eq_add_neg,add_sub_cancel_right,
      left_transport (length_u U i x)]
  have hb (x : Λ) : D (X x * u U i (x+d)) (Z x) =
      D (X x) (Z x * back U i (x + (unitStep i + d))) := by
    rw [back,← add_assoc,add_right_comm,add_sub_cancel_right,right_transport (length_u U i _)]
  simp only [pairing,up,down,comm_val,inner_sub_left,hf,hb,inner_sub_right,sum_sub_distrib]
  rw [sum_add_right_eq (fun x ↦ D (X x) (back U i x * Z (x + -unitStep i))) (unitStep i)]

theorem square_form (U : Ω) (d : Λ) (X Z : Y) :
    pairing X (lap4 U d Z) = ∑ i, pairing (up U i d X) (up U i d Z) := by
  simp_rw [lap4_val,pairing_sum,dual]

theorem lap4_energy (U : Ω) (d : Λ) (X : Y) :
    pairing X (lap4 U d X) = energy U d X := by
  rw [square_form]
  simp only [energy,along,mass,pairing,real_inner_self_eq_norm_sq,up_grad]

def axis (i j : Fin 4) (U : Ω) : Module.End ℝ Y :=
  (down U i (unitStep i + unitStep j)).comp (up U i (unitStep j))

omit [∀ i, NeZero (N i)] in
theorem axis_part (U : Ω) (i j : Fin 4) (X : Y) : axis i j U X = part U j i X :=
  lap4_part U i j X

omit [∀ i, NeZero (N i)] in
theorem axis_exterior {i j : Fin 4} (h : i ≠ j) :
    Exterior j (axis (N := N) i j) where
  off U W he := by
    ext X x : 2
    simp only [axis_part,part,fw,bw,u,he _ i h]
  cont X hx x := by
    simp_rw [axis_part]
    have hp : Continuous (fun U ↦ fw U j i (X U) x) :=
      ((u_cont i x).mul (hx _)).mul (inv_cont_u i _)
    have hm : Continuous (fun U ↦ bw U j i (X U) x) :=
      ((inv_cont_u i _).mul (hx _)).mul (u_cont i _)
    exact ((hx x).sub hp).add ((hx x).sub hm)

omit [∀ i, NeZero (N i)] in
theorem axis_diag (hN : ∀ i, 2 ≤ N i) (U : Ω) (i j : Fin 4) (x : Λ) (q : ℍ) :
    axis i j U (spike x q) x = (2 : ℝ) • q := by
  have hp : x + unitStep i ≠ x := fun he ↦ unit_not_zero hN i (add_eq_left.mp he)
  have hm : x - unitStep i ≠ x := fun he ↦ unit_not_zero hN i (sub_eq_self.mp he)
  simp [axis_part,part,fw,bw,spike,hp,hm,two_smul]

theorem axis_trace (hN : ∀ i, 2 ≤ N i) (i j : Fin 4) (U : Ω) :
    traceAt j (axis i j) U = V * 6 := by
  have he (x : Λ) (a : Fin 3) : one j x a (column j (axis i j) x) U = 2 := by
    rw [one,column,WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,
      axis_diag hN,real_inner_smul_right,real_inner_self_eq_norm_sq,tangent_length]
    norm_num
  simp only [traceAt,divAt,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem axis_response (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    t * E t N (response j (axis i j) t) = 3 * V := by
  have he := (axis_exterior h).ward hN ht
  rw [show traceAt (N := N) j (axis i j) = _ from funext (axis_trace hN i j),
    ymExpect4D_const G (continuous_charPlaq G su2FundRep)] at he
  linarith only [he]

theorem axis_pair (U : Ω) (i j : Fin 4) (t : ℝ) :
    pairing (face U i j) (up U i (unitStep j) (noise t U j)) =
      response j (axis i j) t U := by
  rw [pairing_symm,dual]
  rfl

def contact (i j : Fin 4) (t : ℝ) (U : Ω) := pairing (face U i j) (curl U (noise t U) i j)

theorem contact_split (i j : Fin 4) (t : ℝ) (U : Ω) :
    contact i j t U = response j (axis i j) t U + response i (axis j i) t U := by
  have hh : pairing (face U i j) (up U j (unitStep i) (noise t U i)) =
      -response i (axis j i) t U := by
    rw [face_anti,← axis_pair]
    simp only [pairing,Pi.neg_apply,inner_neg_left,sum_neg_distrib]
  rw [contact,curl,pairing_sub_right,axis_pair,hh,sub_neg_eq_add]

theorem contact_cont {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    Continuous (contact (N := N) i j t) := by
  rw [show contact (N := N) i j t = _ from funext (contact_split i j t)]
  exact ((axis_exterior h).response_cont t).add ((axis_exterior h.symm).response_cont t)

theorem exact_contact (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    t * E t N (contact i j t) = 6 * V := by
  rw [show contact (N := N) i j t = _ from funext (contact_split i j t),
    ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N
      ((axis_exterior h).response_cont t) ((axis_exterior h.symm).response_cont t)]
  linarith only [axis_response hN h ht,axis_response hN h.symm ht]

def recoil (i j : Fin 4) (t : ℝ) (U : Ω) := pairing (face U i j) (source t U i j)

def covEnergy (i j : Fin 4) (U : Ω) := energy U (unitStep i + unitStep j) (face U i j)

theorem recoil_cont (i j : Fin 4) (t : ℝ) : Continuous (recoil (N := N) i j t) :=
  pairing_cont (X := fun U ↦ face U i j) (Z := fun U ↦ source t U i j)
    (continuous_face i j) (source_cont t i j)

theorem energy_split (i j : Fin 4) (t : ℝ) (U : Ω) :
    covEnergy i j U = contact i j t U + recoil i j t U := by
  rw [covEnergy,← lap4_energy,centered_equation t,pairing_add_right,contact,recoil]

theorem energy_response (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    t * E t N (covEnergy i j) = 6 * V + t * E t N (recoil i j t) := by
  rw [show covEnergy (N := N) i j = _ from funext (energy_split i j t),
    ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N (contact_cont h t)
      (recoil_cont i j t),mul_add,exact_contact hN h ht]

theorem signed_response {L : ℕ} [NeZero L] (hL : 2 ≤ L) {i j : Fin 4} (h : i ≠ j)
    {t : ℝ} (ht : 0 < t) :
    E t (boxFull4D L) (covEnergy i j) - 2 * E t (boxHalf4D L) (covEnergy i j) =
      E t (boxFull4D L) (recoil i j t) - 2 * E t (boxHalf4D L) (recoil i j t) := by
  have hh (a : Fin 4) : 2 ≤ boxHalf4D L a := by
    fin_cases a <;> simp [boxHalf4D] <;> omega
  have hf (a : Fin 4) : 2 ≤ boxFull4D L a := by
    fin_cases a <;> simp [boxFull4D] <;> omega
  apply mul_left_cancel₀ ht.ne'
  have ha := energy_response hh h ht
  have hb := energy_response hf h ht
  rw [card_site4D_half] at ha
  rw [card_site4D_full] at hb
  push_cast at ha hb
  linarith only [ha,hb]

theorem face_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) (x : Λ) :
    t * E t N (fun U ↦ ‖face U i j x‖^2) ≤ 3 := by
  have hc := continuous_charPlaq G su2FundRep
  let f := fun U : Ω ↦ face U i j x
  have hf := continuous_face (N := N) i j x
  have ha : Continuous (fun U ↦ (6*t) * ‖f U‖^2) :=
    continuous_const.mul (hf.norm.pow 2)
  have hb : Continuous (fun _ : Ω ↦ (9 : ℝ)) := continuous_const
  have hu (U : Ω) : (6*t) * ‖f U‖^2 ≤ fourth t f U + 9 := by
    rw [fourth]
    linarith only [sq_nonneg (t * ‖f U‖^2 - 3)]
  have h := ymExpect4D_mono G hc t N ha
    (F' := fun U ↦ fourth t f U + 9) ((fourth_cont t hf).add hb) hu
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N (fourth_cont t hf) hb,
    ymExpect4D_const G hc] at h
  unfold f at h
  linarith only [h,face_fourth he ht i j x]

theorem faces_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t * E t N (fun U ↦ mass (face U i j)) ≤ 3 * V := by
  let f (x : Λ) (U : Ω) := ‖face U i j x‖^2
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) := (continuous_face i j x).norm.pow 2
  unfold mass
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ f hf,mul_sum]
  refine (sum_le_sum fun x _ ↦ face_mean he ht i j x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem recoil_price (i j : Fin 4) {t : ℝ} (ht : 0 ≤ t) (U : Ω) :
    |(116 * t * Real.sqrt t) * recoil i j t U| ≤
      (3364 * t) * mass (face U i j) + t^2 * mass (source t U i j) := by
  have h := product_price ((58 : ℝ) • face U i j) (source t U i j) ht
  have hm (X : Y) : mass ((58 : ℝ) • X) = 3364 * mass X := by
    simp only [mass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]
    norm_num
  rw [hm,pairing_symm,pairing_smul,pairing_symm (source t U i j)] at h
  rw [recoil,show (116 : ℝ)*t*Real.sqrt t = 2*t*Real.sqrt t*58 by ring,mul_assoc]
  linarith only [h]

theorem recoil_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t * Real.sqrt t * |E t N (recoil i j t)| ≤ 173 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun U : Ω ↦ (3364 * t) * mass (face U i j)) :=
    continuous_const.mul (mass_cont (X := fun U ↦ face U i j) (continuous_face i j))
  have hb : Continuous (fun U : Ω ↦ t^2 * mass (source t U i j)) :=
    continuous_const.mul (mass_cont (X := fun U ↦ source t U i j) (source_cont t i j))
  have h := dominate t
    (f := fun U : Ω ↦ (116 * t * Real.sqrt t) * recoil i j t U)
    (g := fun U ↦ (3364 * t) * mass (face U i j) + t^2 * mass (source t U i j))
    (continuous_const.mul (recoil_cont i j t)) (ha.add hb) (recoil_price i j ht.le)
  rw [ymExpect4D_const_mul,abs_mul,abs_of_pos (by positivity : 0 < 116 * t * Real.sqrt t),
    ymExpect4D_add G hc t N ha hb,ymExpect4D_const_mul,ymExpect4D_const_mul] at h
  linarith only [h,faces_mean he ht i j,integrated_source he ht i j,
    Nat.cast_nonneg (α := ℝ) (Fintype.card Λ)]

theorem curvature_energy (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) :
    |t * E t N (covEnergy i j) / V - 6| ≤ 173 / Real.sqrt t := by
  have hp : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  rw [energy_response (even_lower he) h ht,add_div,mul_div_cancel_right₀ _ hp.ne',
    add_sub_cancel_left,abs_div,abs_of_pos hp,abs_mul,abs_of_pos ht,
    div_le_div_iff₀ hp (by positivity)]
  linarith only [recoil_estimate he ht i j]

def heatStep (U : Ω) (d : Λ) : Module.End ℝ Y :=
  LinearMap.id - (1/16 : ℝ) • lap4 U d

def leftOver (i j : Fin 4) (U : Ω) :=
  pairing (face U i j) (heatStep U (unitStep i + unitStep j) (face U i j))

theorem left_over (U : Ω) (i j : Fin 4) :
    leftOver i j U = mass (face U i j) - (1/16 : ℝ) * covEnergy i j U := by
  rw [leftOver,heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
    pairing_sub_right,pairing_smul,lap4_energy,covEnergy]
  simp only [pairing,mass,real_inner_self_eq_norm_sq]

def kept (i j : Fin 4) (t : ℝ) (U : Ω) :=
  leftOver i j U + (1/16 : ℝ) * recoil i j t U

theorem keep_contact (i j : Fin 4) (t : ℝ) (U : Ω) :
    kept i j t U = mass (face U i j) - (1/16 : ℝ) * contact i j t U := by
  rw [kept,left_over,energy_split i j t]
  ring

theorem face_mass_cont (i j : Fin 4) :
    Continuous (fun U : Ω ↦ mass (face U i j)) :=
  mass_cont (X := fun U ↦ face U i j) (continuous_face i j)

theorem keep_mean (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    E t N (fun U ↦ mass (face U i j)) = 3/(8*t) * V + E t N (kept i j t) := by
  have hb : Continuous (fun U : Ω ↦ (1/16 : ℝ) * contact i j t U) :=
    continuous_const.mul (contact_cont h t)
  rw [show kept (N := N) i j t = _ from funext (keep_contact i j t)]
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N (face_mass_cont i j) hb,
    ymExpect4D_const_mul]
  field_simp
  linarith only [exact_contact hN h ht]

theorem sum_faces (U : Ω) :
    ∑ p : Plane, mass (face U p.val.1 p.val.2) = 12 * V - plaqSum χ U := by
  unfold mass
  rw [sum_comm]
  have hf (x : Λ) (p : Plane) :
      ‖face U p.val.1 p.val.2 x‖^2 = loss U (x,p) := (as_loss U p.property x).symm
  simp_rw [hf]
  rw [plaqSum,Fintype.sum_prod_type]
  simp only [loss,sum_sub_distrib]
  have h : (∑ _ : Plane, (2 : ℝ)) = 12 := by rw [sum_planes]; norm_num
  rw [h,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (12 : ℝ)]

def delayed (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  ∑ p : Plane, E t N (kept p.val.1 p.val.2 t)

theorem action_mean (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t) :
    E t N (plaqSum χ) = (12 - 9/(4*t)) * V - delayed N t := by
  have hc := continuous_charPlaq G su2FundRep
  let f (p : Plane) (U : Ω) := mass (face U p.val.1 p.val.2)
  have h := Peristrophe.ymExpect4D_sum hc t univ f (fun p _ ↦ face_mass_cont _ _)
  have he (p : Plane) : E t N (f p) =
      3/(8*t) * V + E t N (kept p.val.1 p.val.2 t) :=
    keep_mean hN p.property.ne ht
  have hs (U : Ω) : ∑ p, f p U = 12 * V - plaqSum χ U := sum_faces U
  simp_rw [hs,he] at h
  have hv : Continuous (fun _ : Ω ↦ 12 * V) := continuous_const
  rw [ymExpect4D_sub G hc t N hv (Klitys.continuous_plaqSum hc),ymExpect4D_const G hc,
    sum_add_distrib,← delayed] at h
  have hp : ∑ _ : Plane, (3/(8*t) * V) = (9/(4*t))*V := by
    rw [sum_planes]
    ring
  rw [hp] at h
  linarith only [h]

/-- The unnormalized slope after one covariant transport step in all four directions. -/
theorem slope_after_heat {L : ℕ} [NeZero L] (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t) :
    defectSlope χ t L = delayed (boxFull4D L) t - 2 * delayed (boxHalf4D L) t := by
  have hh (i : Fin 4) : 2 ≤ boxHalf4D L i := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) : 2 ≤ boxFull4D L i := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  rw [defectSlope,meanActionHalf_of_pos χ t (NeZero.pos L),
    meanActionFull_of_pos χ t (NeZero.pos L),action_mean hh ht,action_mean hf ht,
    card_site4D_half,card_site4D_full]
  push_cast
  ring

end
end Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
