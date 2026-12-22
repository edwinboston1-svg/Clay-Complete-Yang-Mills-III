/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D

/-!
# The Wilson curvature and force in a common adjoint frame

Close each oriented square at its initial site. The imaginary part
is antisymmetric and its squared norm differs from the action loss
by exactly a quarter of the squared loss. Its adjoint divergence is
the traceless part of the original Wilson current.

The two reorderings of three consecutive steps give the cube
identity. Subtract their linear terms to write the Bianchi remainder
as sums of products of two open curvatures with unit transports.
The commutator of two covariant shifts is conjugation by a single
plaquette. These identities give the quadratic source in the
adjoint curl equation at the actual links.
-/

namespace Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont Plane quat_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (basis_length)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (identity)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)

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

def loop (U : Ω) (i j : Fin 4) (x : Λ) := path U i j x * (path U j i x)⁻¹

def squareQ (U : Ω) (i j : Fin 4) (x : Λ) := quat (loop U i j x)

def magnetic (U : Ω) (i j : Fin 4) (x : Λ) := (squareQ U i j x).im

def lossAt (U : Ω) (i j : Fin 4) (x : Λ) := ‖face U i j x‖^2

theorem square_formula (U : Ω) (i j : Fin 4) (x : Λ) :
    squareQ U i j x =
      (u U i x * u U j (x+unitStep i)) * (u U j x * u U i (x+unitStep j))⁻¹ := by
  simp only [squareQ,loop,path,quat_mul,quat_inv,u]

theorem square_unit (U : Ω) (i j : Fin 4) (x : Λ) : ‖squareQ U i j x‖ = 1 :=
  quat_unit _

theorem square_nonzero (U : Ω) (i j : Fin 4) (x : Λ) : squareQ U i j x ≠ 0 :=
  quat_ne _

theorem unit_star {q : ℍ} (h : ‖q‖ = 1) : q⁻¹ = star q := by
  rw [Quaternion.inv_def,Quaternion.normSq_eq_norm_mul_self,h,one_mul,inv_one,one_smul]

theorem square_reverse (U : Ω) (i j : Fin 4) (x : Λ) :
    squareQ U i j x = star (squareQ U j i x) := by
  rw [← unit_star (square_unit U j i x),squareQ,squareQ,← quat_inv,loop,loop,
    mul_inv_rev,inv_inv]

theorem magnetic_anti (U : Ω) (i j : Fin 4) : magnetic U i j = -magnetic U j i := by
  funext x
  rw [magnetic,Pi.neg_apply,magnetic,square_reverse,Quaternion.im_star]

theorem magnetic_pure (U : Ω) (i j : Fin 4) : Traceless (magnetic U i j) :=
  fun _ ↦ Quaternion.re_im _

theorem close_right (U : Ω) (i j : Fin 4) (x : Λ) :
    face U i j x * (u U j x * u U i (x+unitStep j))⁻¹ = squareQ U i j x - 1 := by
  rw [face,up,comm_val,sub_mul,mul_inv_cancel₀ (mul_ne_zero (u_ne _ _ _) (u_ne _ _ _)),
    square_formula]

theorem loss_norm (U : Ω) (i j : Fin 4) (x : Λ) :
    ‖squareQ U i j x - 1‖ = ‖face U i j x‖ := by
  rw [← close_right,norm_mul,norm_inv,norm_mul,length_u,length_u,
    one_mul,inv_one,mul_one]

theorem loss_real (U : Ω) (i j : Fin 4) (x : Λ) :
    lossAt U i j x = 2 - 2 * (squareQ U i j x).re := by
  rw [lossAt,← loss_norm,norm_sub_sq_real,square_unit,norm_one,
    Quaternion.inner_def,star_one,mul_one]
  ring

theorem magnetic_square (U : Ω) (i j : Fin 4) (x : Λ) :
    lossAt U i j x = ‖magnetic U i j x‖^2 + (lossAt U i j x)^2 / 4 := by
  have h := norm_split (squareQ U i j x)
  rw [square_unit] at h
  rw [loss_real,magnetic]
  linarith only [h]

theorem magnetic_bound (U : Ω) (i j : Fin 4) (x : Λ) :
    ‖magnetic U i j x‖ ≤ ‖face U i j x‖ := by
  have h := magnetic_square U i j x
  unfold lossAt at h
  nlinarith only [h,norm_nonneg (face U i j x),sq_nonneg (‖face U i j x‖^2)]

theorem square_cont (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ squareQ U i j x) := by
  simp_rw [square_formula]
  exact ((u_cont _ _).mul (u_cont _ _)).mul (((u_cont _ _).mul
    (u_cont _ _)).inv₀ (fun _ ↦ mul_ne_zero (u_ne _ _ _) (u_ne _ _ _)))

theorem magnetic_cont (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ magnetic U i j x) :=
  Quaternion.continuous_im.comp (square_cont i j x)

theorem rotate_im {q : ℍ} (hq : q ≠ 0) (v : ℍ) :
    (rotate q v).im = rotate q v.im := by
  have h : rotate q (↑v.re) = (v.re : ℍ) := by
    rw [rotate_val,Quaternion.mul_coe_eq_smul,smul_mul_assoc,mul_inv_cancel₀ hq,
      ← Quaternion.coe_mul_eq_smul,mul_one]
  have he := congrArg (rotate q) (Quaternion.re_add_im v)
  rw [map_add,h] at he
  have hd := Quaternion.re_add_im (rotate q v)
  rw [rotate_re hq] at hd
  exact add_left_cancel (hd.trans he.symm)

theorem close_left (U : Ω) (i j : Fin 4) (x : Λ) :
    (u U i x)⁻¹ * face U i j x * (u U j (x+unitStep i))⁻¹ =
      -rotate (u U i x)⁻¹ (squareQ U j i x - 1) := by
  rw [← close_right,face_anti U j i,Pi.neg_apply,rotate_val,inv_inv,mul_inv_rev,
    neg_mul,mul_neg,neg_mul,neg_neg]
  simp only [mul_assoc,inv_mul_cancel₀ (u_ne U i x),mul_one]

theorem local_div (U : Ω) (i j : Fin 4) (x : Λ) :
    (down U i (unitStep i+unitStep j) (face U i j) x * (u U j x)⁻¹).im =
      fall U i (magnetic U i j) x := by
  have hl := close_left U i j (x-unitStep i)
  rw [sub_add_cancel] at hl
  have hr := close_right U i j x
  rw [mul_inv_rev,← mul_assoc] at hr
  rw [down,comm_val,back,back,← sub_eq_add_neg,← add_assoc,
    add_right_comm x (unitStep i),add_sub_cancel_right,sub_mul,hl,hr,Quaternion.im_sub,
    Quaternion.im_neg,rotate_im (inv_ne_zero (u_ne _ _ _)),Quaternion.im_sub,
    Quaternion.im_sub,Quaternion.im_one,sub_zero,sub_zero,
    square_reverse U j i,Quaternion.im_star,map_neg,neg_neg,fall_apply,Pi.sub_apply,
    retreat_at,magnetic,magnetic]

def imaginary : ℍ →ₗ[ℝ] ℍ where
  toFun v := v.im
  map_add' _ _ := Quaternion.im_add _ _
  map_smul' _ _ := Quaternion.im_smul _ _

theorem imaginary_val (v : ℍ) : imaginary v = v.im := rfl

def force (U : Ω) (j : Fin 4) (x : Λ) :=
  (current U j x * (u U j x)⁻¹).im

theorem force_div (U : Ω) (j : Fin 4) :
    force U j = ∑ k, fall U k (magnetic U k j) := by
  funext x
  rw [force,← divergence,Finset.sum_apply,Finset.sum_apply,sum_mul,← imaginary_val,map_sum]
  exact sum_congr rfl fun k _ ↦ local_div U k j x

theorem force_cont (j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ force U j x) :=
  Quaternion.continuous_im.comp ((current_cont j x).mul (inv_cont_u j x))

theorem inner_pure {v : ℍ} (hv : v.re = 0) (w : ℍ) : D w v = D w.im v := by
  simp [Quaternion.inner_def,hv]

theorem adjoint_noise (U : Ω) (t : ℝ) (j : Fin 4) {X : Y} (hx : Traceless X) (x : Λ) :
    D (noise t U j x) (X x * u U j x) = D (force U j x) (X x) := by
  rw [real_inner_comm,right_transport (length_u U j x),real_inner_comm,inner_pure (hx x),
    noise,Pi.sub_apply,drift,sub_mul,smul_mul_assoc,mul_inv_cancel₀ (u_ne _ _ _),
    Quaternion.im_sub,Quaternion.im_smul,Quaternion.im_one,smul_zero,sub_zero,force]

def shifted (U : Ω) (k i j : Fin 4) (x : Λ) :=
  U (x,k) * loop U i j (x+unitStep k) * (U (x,k))⁻¹

/-- Compare the two sequences of three adjacent transpositions of k,i,j. -/
theorem cube (U : Ω) (k i j : Fin 4) (x : Λ) :
    loop U k i x * shifted U i k j x * loop U i j x =
      shifted U k i j x * loop U k j x * shifted U j k i x := by
  unfold shifted loop path
  rw [add_right_comm x (unitStep j) (unitStep i),
    add_right_comm x (unitStep j) (unitStep k),
    add_right_comm x (unitStep i) (unitStep k)]
  group

theorem advanced_square (U : Ω) (k i j : Fin 4) (x : Λ) :
    advance U k (squareQ U i j) x = quat (shifted U k i j x) := by
  rw [advance_at,rotate_val,shifted,quat_mul,quat_mul,quat_inv,u,squareQ]

theorem advanced_magnetic (U : Ω) (k i j : Fin 4) (x : Λ) :
    advance U k (magnetic U i j) x = (quat (shifted U k i j x)).im := by
  rw [← advanced_square,advance_at,advance_at,rotate_im (u_ne _ _ _),magnetic]

def secondOrder (A B C : ℍ) :=
  (A-1)*(B-1)*C + (A-1)*(C-1) + (B-1)*(C-1)

theorem triple (A B C : ℍ) :
    A*B*C = A+B+C-2+secondOrder A B C := by
  simp only [secondOrder,mul_sub,sub_mul,mul_one,one_mul,← one_add_one_eq_two]
  abel

theorem cube_linear (A B C D' E' F : ℍ) (h : A * B * C = D' * E' * F) :
    D'.im - C.im - (B.im - E'.im) + (F.im - A.im) =
      (secondOrder A B C - secondOrder D' E' F).im := by
  have he : A+B+C-2+secondOrder A B C = D'+E'+F-2+secondOrder D' E' F := by
    rw [← triple,← triple,h]
  have hl : secondOrder A B C - secondOrder D' E' F = D'+E'+F - (A+B+C) := by
    calc
      _ = (A+B+C-2+secondOrder A B C) - secondOrder D' E' F - (A+B+C-2) := by abel
      _ = _ := by rw [he]; abel
  rw [hl,Quaternion.im_sub,Quaternion.im_add,Quaternion.im_add,
    Quaternion.im_add,Quaternion.im_add]
  abel

def cubeTerm (U : Ω) (k i j : Fin 4) (x : Λ) :=
  (secondOrder (squareQ U k i x) (quat (shifted U i k j x)) (squareQ U i j x) -
    secondOrder (quat (shifted U k i j x)) (squareQ U k j x) (quat (shifted U j k i x))).im

theorem cube_identity (U : Ω) (k i j : Fin 4) :
    rise U k (magnetic U i j) - rise U i (magnetic U k j) +
      rise U j (magnetic U k i) = cubeTerm U k i j := by
  funext x
  have h := congrArg quat (cube U k i j x)
  simp only [quat_mul] at h
  simp only [rise_apply,Pi.add_apply,Pi.sub_apply,advanced_magnetic,cubeTerm,magnetic,squareQ]
  exact cube_linear _ _ _ _ _ _ h

theorem two_squares (U : Ω) (i k : Fin 4) (X : Y) (x : Λ) :
    advance U i (advance U k X) x =
      rotate (squareQ U i k x) (advance U k (advance U i X) x) := by
  have ht (a b : Fin 4) :
      advance U a (advance U b X) x =
        rotate (quat (path U a b x)) (X (x+unitStep a+unitStep b)) := by
    rw [advance_at,advance_at,path,quat_mul,rotate_val,rotate_val,rotate_val,
      mul_inv_rev,u,u]
    simp only [mul_assoc]
  rw [ht,ht,add_right_comm x (unitStep k) (unitStep i),squareQ,loop,quat_mul,quat_inv]
  rw [rotate_val,rotate_val,rotate_val,mul_inv_rev,inv_inv]
  simp only [mul_assoc,inv_mul_cancel_left₀ (quat_ne _)]

def skew (U : Ω) (k i : Fin 4) (X : Y) :=
  fall U k (rise U i X) - rise U i (fall U k X)

theorem skew_formula (U : Ω) (k i : Fin 4) (X : Y) :
    skew U k i X = retreat U k
      (advance U i (advance U k (retreat U k X)) -
        advance U k (advance U i (retreat U k X))) := by
  simp only [skew,fall_apply,rise_apply,map_sub,advance_retreat,retreat_advance]
  abel

theorem rotate_cost {q : ℍ} (h : ‖q‖ = 1) (v : ℍ) :
    ‖rotate q v - v‖ ≤ 2 * ‖q - 1‖ * ‖v‖ := by
  have hn := norm_ne_zero_iff.mp (show ‖q‖ ≠ 0 by rw [h]; norm_num)
  have he : (rotate q v - v) * q = (q-1)*v - v*(q-1) := by
    rw [rotate_val,sub_mul,mul_assoc,inv_mul_cancel₀ hn,mul_one,
      sub_mul,mul_sub,one_mul,mul_one]
    abel
  have hz := congrArg norm he
  rw [norm_mul,h,mul_one] at hz
  rw [hz]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul]
  ring

theorem skew_cost (U : Ω) (k i j : Fin 4) (x : Λ) :
    ‖skew U k i (magnetic U k j) x‖ ≤
      lossAt U i k (x-unitStep k) + lossAt U k j (x-unitStep k+unitStep i) := by
  rw [skew_formula,advance_retreat,retreat_at,
    rotate_unit (show ‖(u U k (x-unitStep k))⁻¹‖ = 1 by rw [norm_inv,length_u,inv_one]),
    Pi.sub_apply]
  have he := two_squares U i k (retreat U k (magnetic U k j)) (x-unitStep k)
  rw [advance_retreat] at he
  rw [he]
  refine (rotate_cost (square_unit _ _ _ _) _).trans ?_
  rw [loss_norm,advance_at,rotate_unit (length_u _ _ _),advance_at,
    rotate_unit (length_u _ _ _),retreat_at,
    rotate_unit (show ‖(u U k (x-unitStep k+unitStep k+unitStep i-unitStep k))⁻¹‖ = 1 by
      rw [norm_inv,length_u,inv_one]),
    add_right_comm (x-unitStep k) (unitStep k),add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left (magnetic_bound _ _ _ _) (by positivity)).trans ?_
  unfold lossAt
  linarith only [sq_nonneg (‖face U i k (x-unitStep k)‖ -
    ‖face U k j (x-unitStep k+unitStep i)‖)]

theorem second_cost (A B C : ℍ) (hc : ‖C‖ = 1) :
    ‖secondOrder A B C‖ ≤ ‖A-1‖^2 + ‖B-1‖^2 + ‖C-1‖^2 := by
  unfold secondOrder
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,hc,mul_one]
  linarith only [sq_nonneg (‖A-1‖-‖B-1‖),sq_nonneg (‖A-1‖-‖C-1‖),sq_nonneg (‖B-1‖-‖C-1‖)]

def cubeBudget (U : Ω) (k i j : Fin 4) (x : Λ) :=
  lossAt U k i x + lossAt U k j (x+unitStep i) + lossAt U i j x +
  (lossAt U i j (x+unitStep k) + lossAt U k j x + lossAt U k i (x+unitStep j))

theorem shift_distance (U : Ω) (k i j : Fin 4) (x : Λ) :
    ‖quat (shifted U k i j x) - 1‖ = ‖face U i j (x+unitStep k)‖ := by
  have he : rotate (u U k x) 1 = 1 := by
    rw [rotate_val,mul_one,mul_inv_cancel₀ (u_ne _ _ _)]
  rw [← advanced_square,advance_at,← he,← map_sub,rotate_unit (length_u _ _ _),loss_norm]

theorem cube_cost (U : Ω) (k i j : Fin 4) (x : Λ) :
    ‖cubeTerm U k i j x‖ ≤ cubeBudget U k i j x := by
  rw [cubeTerm]
  refine (projected _).2.trans ((norm_sub_le _ _).trans ?_)
  refine (add_le_add (second_cost _ _ _ (square_unit U i j x))
    (second_cost _ _ _ (quat_unit (shifted U j k i x)))).trans_eq ?_
  simp only [loss_norm,shift_distance,cubeBudget,lossAt]

def oneSource (U : Ω) (k i j : Fin 4) :=
  fall U k (cubeTerm U k i j) +
    skew U k i (magnetic U k j) - skew U k j (magnetic U k i)

def quadraticSource (U : Ω) (i j : Fin 4) := ∑ k, oneSource U k i j

theorem single_equation (U : Ω) (k i j : Fin 4) :
    rise U k (fall U k (magnetic U i j)) =
      rise U i (fall U k (magnetic U k j)) - rise U j (fall U k (magnetic U k i)) +
        oneSource U k i j := by
  have hn (X : Y) : rise U k (fall U k X) = fall U k (rise U k X) := by
    simp only [rise_apply,fall_apply,map_sub,advance_retreat,retreat_advance]
    abel
  rw [hn,oneSource,← cube_identity,skew,skew,map_add,map_sub]
  abel

theorem adjoint_curl (U : Ω) (i j : Fin 4) :
    lap4 U 0 (magnetic U i j) =
      rise U i (force U j) - rise U j (force U i) + quadraticSource U i j := by
  rw [← adjoint_sum]
  simp_rw [single_equation]
  rw [sum_add_distrib,sum_sub_distrib,← map_sum,← map_sum,← force_div,← force_div,
    quadraticSource]

theorem source_bound (U : Ω) (k i j : Fin 4) (x : Λ) :
    ‖oneSource U k i j x‖ ≤
      (cubeBudget U k i j (x-unitStep k) + cubeBudget U k i j x) +
      (lossAt U i k (x-unitStep k) + lossAt U k j (x-unitStep k+unitStep i)) +
      (lossAt U j k (x-unitStep k) + lossAt U k i (x-unitStep k+unitStep j)) := by
  rw [oneSource,Pi.sub_apply,Pi.add_apply]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (skew_cost U k i j x))) (skew_cost U k j i x))
  rw [fall_apply,Pi.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (cube_cost _ _ _ _ _))
  rw [retreat_at,rotate_unit (show ‖(u U k (x-unitStep k))⁻¹‖ = 1 by
    rw [norm_inv,length_u,inv_one])]
  exact cube_cost _ _ _ _ _

theorem adv_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (k : Fin 4) (x : Λ) :
    Continuous (fun U ↦ advance U k (X U) x) :=
  ((u_cont _ _).mul (h _)).mul (inv_cont_u _ _)

theorem rise_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (k : Fin 4) (x : Λ) :
    Continuous (fun U ↦ rise U k (X U) x) :=
  (adv_cont h k x).sub (h x)

theorem fall_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (k : Fin 4) (x : Λ) :
    Continuous (fun U ↦ fall U k (X U) x) := by
  simp only [fall_apply,Pi.sub_apply,retreat_at,rotate_val,inv_inv]
  exact (((inv_cont_u _ _).mul (h _)).mul (u_cont _ _)).sub (h x)

theorem quadratic_cont (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ quadraticSource U i j x) := by
  have he (U : Ω) : quadraticSource U i j x =
      lap4 U 0 (magnetic U i j) x -
        (rise U i (force U j) x - rise U j (force U i) x) := by
    rw [adjoint_curl,Pi.add_apply,Pi.sub_apply]
    abel
  simp_rw [he]
  exact (lap4_cont (X := fun U ↦ magnetic U i j) (magnetic_cont i j) 0 x).sub
    ((rise_cont (X := fun U ↦ force U j) (force_cont j) i x).sub
      (rise_cont (X := fun U ↦ force U i) (force_cont i) j x))

end
end Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
