/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D

/-!
# The first transport correction for two periodic Wilson boxes

A link variation enters two faces. At the first heat step the direct
overlap with its transported variation is exactly 7/8 per rotation.
The derivative of the transports also contributes. Its two surviving
paths meet the two orders of traversal of a translated square. The
unit lengths make their signed sum a negative multiple of the square
of the curvature.

Sum these identities under the Wilson law before taking the difference
of the two boxes. The direct contributions cancel, and the transport
derivatives give the original unnormalized slope with negative sign.
Moving that term to the left gives the coefficient 32t + 3/8.
-/

namespace Aperanton.TheFirstTransportCorrectionDampsTheUnnormalizedWilsonSlope4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont Plane)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (tangent_length)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (initial_mass identity)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos defectSlope)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)

set_option autoImplicit false
noncomputable section

local notation "bump" => WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

variable [∀ i, NeZero (N i)]

omit [∀ i, NeZero (N i)] in
theorem two_of_three (hN : ∀ i, 3 ≤ N i) (i : Fin 4) : 2 ≤ N i :=
  le_trans (by decide) (hN i)

omit [∀ i, NeZero (N i)] in
theorem separate (hN : ∀ i, 3 ≤ N i) (i k : Fin 4) :
    unitStep (N := N) k + unitStep i ≠ 0 := by
  by_cases h : k = i
  · subst k
    intro he
    have hx := congrFun he i
    simp only [Pi.add_apply,Pi.zero_apply,unit_val,ite_true] at hx
    have hz : ((2 : ℕ) : ZMod (N i)) = 0 := by
      simpa only [Nat.cast_ofNat,one_add_one_eq_two] using hx
    have hd := (ZMod.natCast_eq_zero_iff 2 (N i)).mp hz
    exact (not_le_of_gt (hN i)) (Nat.le_of_dvd (by decide) hd)
  exact offset_ne (two_of_three hN) h

omit [∀ i, NeZero (N i)] in
theorem steps_distinct {k i : Fin 4} (h : k ≠ i) (hN : ∀ i, 2 ≤ N i) :
    unitStep (N := N) k ≠ unitStep i := by
  intro he
  refine unit_not_zero hN k (funext fun l ↦ ?_)
  by_cases hl : l = k
  · subst l
    rw [he,unit_val,ite_eq_right h,Pi.zero_apply]
  rw [unit_val,ite_eq_right hl,Pi.zero_apply]

theorem endpoints (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (Z : Y) :
    pairing (initial i j x a U) Z =
      D (u U i (x-unitStep i) * rotationTangent j x a U) (Z (x-unitStep i)) -
      D (rotationTangent j x a U * u U i (x+unitStep j)) (Z x) := by
  rw [initial,dual,WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,
    spike_pair,down,comm_val,back,back,← sub_eq_add_neg,← add_assoc,
    add_right_comm x (unitStep i),add_sub_cancel_right,inner_sub_right,
    left_transport (length_u U i _),right_transport (length_u U i _)]

def forwardAt (U : Ω) (d : Λ) (k : Fin 4) (X : Y) (y : Λ) :=
  u U k y * X (y + unitStep k) * (u U k (y + d))⁻¹

theorem forward_energy (U : Ω) (d : Λ) (k : Fin 4) (X : Y) :
    along U d k X = 2 * mass X - 2 * pairing X (forwardAt U d k X) := by
  have he (y : Λ) : ‖grad U d k X y‖^2 =
      ‖X (y + unitStep k)‖^2 + ‖X y‖^2 - 2 * D (X y) (forwardAt U d k X y) := by
    rw [grad,norm_sub_sq_real,norm_mul,norm_mul,length_u,length_u,one_mul,mul_one,
      real_inner_comm,right_transport (length_u U k _),forwardAt]
    ring
  rw [along,mass]
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_add_right_eq (fun y ↦ ‖X y‖^2) (unitStep k),pairing,mass]
  ring

omit [∀ i, NeZero (N i)] in
theorem forward_at_base (hN : ∀ i, 3 ≤ N i) (i j k : Fin 4)
    (x : Λ) (a : Fin 3) (U : Ω) :
    forwardAt U (unitStep i + unitStep j) k (initial i j x a U) x = 0 := by
  have h₁ : x + unitStep k ≠ x :=
    fun he ↦ unit_not_zero (two_of_three hN) k (add_eq_left.mp he)
  have h₂ : x + unitStep k + unitStep i ≠ x := by
    rw [add_assoc]
    exact fun he ↦ separate hN i k (add_eq_left.mp he)
  simp only [forwardAt,initial,up,comm_val,
    WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike,
    ite_eq_right h₁,ite_eq_right h₂,mul_zero,zero_mul,sub_zero]

omit [∀ i, NeZero (N i)] in
theorem forward_at_other (hN : ∀ i, 3 ≤ N i) (i j k : Fin 4)
    (x : Λ) (a : Fin 3) (U : Ω) :
    forwardAt U (unitStep i + unitStep j) k (initial i j x a U) (x-unitStep i) =
      if k = i then -(u U i (x-unitStep i) * rotationTangent j x a U) else 0 := by
  have h₁ : x - unitStep i + unitStep k + unitStep i ≠ x := by
    rw [add_right_comm,sub_add_cancel]
    exact fun he ↦ unit_not_zero (two_of_three hN) k (add_eq_left.mp he)
  by_cases h : k = i
  · subst k
    have hp : x + unitStep i ≠ x :=
      fun he ↦ unit_not_zero (two_of_three hN) i (add_eq_left.mp he)
    rw [forwardAt,← add_assoc,sub_add_cancel,initial,up,comm_val]
    simp only [WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike,
      ite_eq_right hp,ite_true,mul_zero,zero_sub,mul_neg,neg_mul,← mul_assoc,
      mul_inv_cancel_right₀ (u_ne _ _ _)]
  have h₂ : x - unitStep i + unitStep k ≠ x := by
    rw [sub_add_eq_add_sub,Ne,sub_eq_iff_eq_add]
    exact fun he ↦ steps_distinct h (two_of_three hN) (add_left_cancel he)
  simp only [forwardAt,initial,up,comm_val,
    WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike,
    ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h,mul_zero,zero_mul,sub_zero]

theorem direct_axis (hN : ∀ i, 3 ≤ N i) (i j k : Fin 4)
    (x : Λ) (a : Fin 3) (U : Ω) :
    along U (unitStep i + unitStep j) k (initial i j x a U) =
      4 + if k = i then 2 else 0 := by
  rw [forward_energy,initial_mass (two_of_three hN),endpoints,forward_at_base hN,
    forward_at_other hN]
  by_cases h : k = i
  · rw [ite_eq_left h,ite_eq_left h,inner_neg_right,real_inner_self_eq_norm_sq,
      norm_mul,length_u,tangent_length,inner_zero_right]
    norm_num
  rw [ite_eq_right h,ite_eq_right h,inner_zero_right,inner_zero_right]
  norm_num

theorem direct_one (hN : ∀ i, 3 ≤ N i) (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :
    pairing (initial i j x a U) (direct i j x 1 a U) = 7/8 := by
  rw [direct,show (1 : ℕ) = 0+1 by rfl,evolve_succ,evolve_zero,
    heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
    pairing_sub_right,pairing_smul,identity,initial_mass (two_of_three hN),lap4_energy,
    energy]
  simp_rw [direct_axis hN]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem fixed_first (hN : ∀ i, 3 ≤ N i) (i j : Fin 4) (U : Ω) :
    fixedTrace i j 1 U = (21/8) * V := by
  simp only [fixedTrace,direct_one hN,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

omit [∀ i, NeZero (N i)] in
theorem insertion_at (j : Fin 4) (x d : Λ) (a : Fin 3) (U : Ω) (X : Y) (y : Λ)
    (h₁ : y - unitStep j ≠ x) (h₂ : y + d ≠ x) :
    insertion j x d a U X y =
      (1/16 : ℝ) • ((u U j (y-unitStep j))⁻¹ * (X (y-unitStep j) *
        bump j x a U (y-unitStep j+d)) +
        bump j x a U y * X (y+unitStep j) * (u U j (y+d))⁻¹) := by
  have hz (z : Λ) (h : z ≠ x) : bump j x a U z = 0 := by
    rw [WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,
      spike,ite_eq_right h]
  have hy : y + (unitStep j + d) - unitStep j = y + d := by abel
  rw [insertion,LinearMap.smul_apply,Pi.smul_apply,changePart,LinearMap.add_apply,
    Pi.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,changeDown,comm_val,
    down,comm_val,changeUp,comm_val,comm_val]
  simp only [changeBack,changeLink,ite_true,back,hy,← sub_eq_add_neg,hz _ h₁,hz _ h₂,
    star_zero,zero_mul,mul_zero,zero_sub,sub_zero,zero_add,mul_neg]
  rw [neg_div,neg_smul,← smul_neg,neg_sub,sub_neg_eq_add,add_comm]

omit [∀ i, NeZero (N i)] in
theorem first_travel (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :
    through i j x 1 a U =
      insertion j x (unitStep i + unitStep j) a U (face U i j) := by
  rw [show (1 : ℕ) = 0+1 by rfl,through_succ,through_zero,map_zero,add_zero,
    transported,evolve_zero]

omit [∀ i, NeZero (N i)] in
theorem through_at_base (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (x : Λ) (a : Fin 3) (U : Ω) :
    through i j x 1 a U x =
      (1/16 : ℝ) • (rotationTangent j x a U * face U i j (x+unitStep j) *
        (u U j (x+(unitStep i+unitStep j)))⁻¹) := by
  have h₁ : x-unitStep j ≠ x := fun he ↦ unit_not_zero hN j (sub_eq_self.mp he)
  have h₂ : x+(unitStep i+unitStep j) ≠ x := fun he ↦ offset_ne hN h (add_eq_left.mp he)
  have h₃ : x-unitStep j+(unitStep i+unitStep j) ≠ x := by
    rw [add_comm (unitStep i),← add_assoc,sub_add_cancel]
    exact fun he ↦ unit_not_zero hN i (add_eq_left.mp he)
  rw [first_travel,insertion_at _ _ _ _ _ _ _ h₁ h₂]
  simp only [WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,
    spike,ite_eq_right h₃,ite_true,mul_zero,zero_add]

omit [∀ i, NeZero (N i)] in
theorem through_at_other (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (x : Λ) (a : Fin 3) (U : Ω) :
    through i j x 1 a U (x-unitStep i) =
      (1/16 : ℝ) • ((u U j (x-(unitStep i+unitStep j)))⁻¹ *
        (face U i j (x-(unitStep i+unitStep j)) * rotationTangent j x a U)) := by
  have h₁ : x-unitStep i-unitStep j ≠ x := by
    rw [sub_sub]
    exact fun he ↦ offset_ne hN h (sub_eq_self.mp he)
  have h₂ : x-unitStep i+(unitStep i+unitStep j) ≠ x := by
    rw [← add_assoc,sub_add_cancel]
    exact fun he ↦ unit_not_zero hN j (add_eq_left.mp he)
  have h₃ : x-unitStep i ≠ x := fun he ↦ unit_not_zero hN i (sub_eq_self.mp he)
  rw [first_travel,insertion_at _ _ _ _ _ _ _ h₁ h₂,sub_sub,sub_add_cancel]
  simp only [WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,
    spike,ite_eq_right h₃,ite_true,zero_mul,add_zero]

omit [∀ i, NeZero (N i)] in
theorem first_side (U : Ω) (i j : Fin 4) (y : Λ) :
    D (u U i y * u U j (y+unitStep i)) (face U i j y) = ‖face U i j y‖^2 / 2 := by
  rw [face,up,comm_val,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    norm_mul,norm_mul,length_u,length_u,length_u,length_u]
  ring

omit [∀ i, NeZero (N i)] in
theorem second_side (U : Ω) (i j : Fin 4) (y : Λ) :
    D (u U j y * u U i (y+unitStep j)) (face U i j y) = -(‖face U i j y‖^2 / 2) := by
  rw [face_anti,Pi.neg_apply,inner_neg_right,norm_neg,first_side]

omit [∀ i, NeZero (N i)] in
theorem base_product (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (x : Λ) (a : Fin 3) (U : Ω) :
    D (rotationTangent j x a U * u U i (x+unitStep j)) (through i j x 1 a U x) =
      ‖face U i j (x+unitStep j)‖^2 / 32 := by
  have hv := tangent_length j x a U
  have hn := norm_ne_zero_iff.mp (show ‖rotationTangent j x a U‖ ≠ 0 by rw [hv]; norm_num)
  rw [through_at_base hN h,real_inner_smul_right,left_transport hv,
    ← mul_assoc,← mul_assoc,inv_mul_cancel₀ hn,one_mul,
    ← right_transport (length_u U j _),add_comm (unitStep i),← add_assoc,first_side]
  ring

omit [∀ i, NeZero (N i)] in
theorem other_product (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (x : Λ) (a : Fin 3) (U : Ω) :
    D (u U i (x-unitStep i) * rotationTangent j x a U)
        (through i j x 1 a U (x-unitStep i)) =
      -(‖face U i j (x-(unitStep i+unitStep j))‖^2 / 32) := by
  have hv := tangent_length j x a U
  have hn := norm_ne_zero_iff.mp (show ‖rotationTangent j x a U‖ ≠ 0 by rw [hv]; norm_num)
  have he : x - (unitStep i+unitStep j) + unitStep j = x-unitStep i := by abel
  have hs := second_side U i j (x-(unitStep i+unitStep j))
  rw [he] at hs
  rw [through_at_other hN h,real_inner_smul_right,right_transport hv,mul_assoc,
    mul_assoc,mul_inv_cancel₀ hn,mul_one,← left_transport (length_u U j _),hs]
  ring

theorem travel_one (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (x : Λ) (a : Fin 3) (U : Ω) :
    pairing (initial i j x a U) (through i j x 1 a U) =
      (-1/32) * (‖face U i j (x-(unitStep i+unitStep j))‖^2 +
        ‖face U i j (x+unitStep j)‖^2) := by
  rw [endpoints,base_product hN h,other_product hN h]
  ring

theorem travel_first (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) (U : Ω) :
    travelTrace i j 1 U = (-3/16) * mass (face U i j) := by
  simp only [travelTrace,travel_one hN h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum,← mul_sum,sum_add_distrib,
    shift_left (fun x ↦ ‖face U i j x‖^2) (unitStep i + unitStep j),
    sum_add_right_eq (fun x ↦ ‖face U i j x‖^2) (unitStep j),mass]
  push_cast
  ring

theorem item_one (hN : ∀ i, 3 ≤ N i) {i j : Fin 4} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    32*t * E t N (item i j t 1) =
      21/4 * V - 3/8 * E t N (fun U ↦ mass (face U i j)) +
      2*t * E t N (nonlinearAt i j t 1) := by
  have hc := continuous_charPlaq G su2FundRep
  have ht₂ := two_of_three hN
  have he (U : Ω) : mass (face U j i) = mass (face U i j) := by
    rw [face_anti]
    simp only [mass,Pi.neg_apply,norm_neg]
  rw [item_response ht₂ h 1 ht]
  simp_rw [show fixedTrace (N := N) i j 1 = _ from funext (fixed_first hN i j),
    show fixedTrace (N := N) j i 1 = _ from funext (fixed_first hN j i),
    show travelTrace (N := N) i j 1 = _ from funext (travel_first ht₂ h),
    show travelTrace (N := N) j i 1 = _ from funext (travel_first ht₂ h.symm),
    he,ymExpect4D_const G hc,ymExpect4D_const_mul]
  ring

/-- The force pairings at the first two times and the mass after one step. -/
def secondTerm (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (i j : Fin 4) (t : ℝ) :=
  2*t * (E t N (recoil i j t) + E t N (nonlinearAt i j t 1)) +
  32*t * E t N (remainder i j 1)

def secondBox (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  ∑ p : Plane, secondTerm N p.val.1 p.val.2 t

theorem second_face (hN : ∀ i, 3 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    {t : ℝ} (ht : 0 < t) :
    (32*t + 3/8) * E t N (kept i j t) =
      (21/4 - 3/8 * (3/(8*t))) * V + secondTerm N i j t := by
  have h₁ := item_one hN h ht
  rw [keep_mean (two_of_three hN) h ht] at h₁
  have h₂ := partial_mean (N := N) i j t (show 0 < (1 : ℕ) by decide)
  rw [partialEnergy,show (1 : ℕ)+1-1 = 1 by rfl,sum_range_one,Nat.zero_add] at h₂
  unfold secondTerm
  linear_combination h₁ + (32*t) * h₂

theorem second_mean (hN : ∀ i, 3 ≤ N i) {t : ℝ} (ht : 0 < t) :
    (32*t + 3/8) * delayed N t =
      6 * ((21/4 - 3/8 * (3/(8*t))) * V) + secondBox N t := by
  rw [delayed,mul_sum]
  have he (p : Plane) := second_face hN p.property.ne ht
  simp_rw [he]
  rw [sum_add_distrib,← secondBox,sum_planes]
  ring

/-- The exact signed equation, with the change in the transport on the left. -/
theorem damped_slope {L : ℕ} [NeZero L] (hL : 3 ≤ L) {t : ℝ} (ht : 0 < t) :
    (32*t + 3/8) * defectSlope χ t L =
      secondBox (boxFull4D L) t - 2 * secondBox (boxHalf4D L) t := by
  have hh (i : Fin 4) : 3 ≤ boxHalf4D L i := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) : 3 ≤ boxFull4D L i := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  rw [slope_after_heat (show 2 ≤ L by omega) ht,mul_sub,mul_left_comm _ (2 : ℝ),
    second_mean hf ht,second_mean hh ht,card_site4D_half,card_site4D_full]
  push_cast
  ring

end
end Aperanton.TheFirstTransportCorrectionDampsTheUnnormalizedWilsonSlope4D
