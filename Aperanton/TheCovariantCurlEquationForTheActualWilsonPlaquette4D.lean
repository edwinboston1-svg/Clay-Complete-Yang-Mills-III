/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D

/-!
# The four-dimensional covariant equation for the Wilson curvature

Use the difference between the two ordered transports across a face.
The shifts do not commute. The Jacobi identity for their commutator
is the exact Bianchi identity with the offsets kept in the products.

Apply the backwards derivative in the remaining direction and sum.
The full covariant Laplacian of the curvature is the curl of the
centered current plus a source. The source consists of the radial
loads and a commutator of two curvatures. Bound its second moment
at each face in the original Wilson law, uniformly over the periods.
-/

namespace Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont square diagonal)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
  (EvenPeriods facePower face_cont face_moment loadPower load_moment power_cont)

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

/-- A is a field on paths of displacement a. The argument has displacement d. -/
def comm (A : Y) (a d : Λ) : Module.End ℝ Y where
  toFun X x := A x * X (x+a) - X x * A (x+d)
  map_add' X Z := by
    funext x
    simp only [Pi.add_apply,mul_add,add_mul]
    abel
  map_smul' c X := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem comm_val (A : Y) (a d : Λ) (X : Y) (x : Λ) :
    comm A a d X x = A x * X (x+a) - X x * A (x+d) := rfl

theorem anti (A B : Y) (a b : Λ) : comm A a b B = -comm B b a A := by
  funext x
  rw [comm_val,Pi.neg_apply,comm_val,neg_sub]

set_option maxHeartbeats 900000 in
-- Normalize all six translated quaternion products in the Jacobi identity together.
theorem jacobi (A B X : Y) (a b d : Λ) :
    comm A a (b+d) (comm B b d X) =
      comm B b (a+d) (comm A a d X) + comm (comm A a b B) (a+b) d X := by
  funext x
  simp only [comm_val,Pi.add_apply,mul_sub,sub_mul,mul_assoc,add_assoc]
  rw [add_comm b a,add_comm d a,add_comm d b]
  abel

def back (U : Ω) (i : Fin 4) (x : Λ) := (u U i (x - unitStep i))⁻¹

def up (U : Ω) (i : Fin 4) (d : Λ) := comm (u U i) (unitStep i) d

def down (U : Ω) (i : Fin 4) (d : Λ) := comm (back U i) (-unitStep i) d

theorem up_grad (U : Ω) (i : Fin 4) (d : Λ) (X : Y) : up U i d X = grad U d i X := rfl

def face (U : Ω) (i j : Fin 4) := up U i (unitStep j) (u U j)

def reversed (U : Ω) (k i : Fin 4) := down U k (unitStep i) (u U i)

theorem face_anti (U : Ω) (i j : Fin 4) : face U i j = -face U j i :=
  anti _ _ _ _

theorem face_self (U : Ω) (i : Fin 4) : face U i i = 0 := by
  funext x
  rw [face,up,comm_val,sub_self,Pi.zero_apply]

theorem face_norm (U : Ω) (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖^2 = square U i j x := rfl

theorem reversed_identity (U : Ω) (k i : Fin 4) (x : Λ) :
    u U k (x - unitStep k) * reversed U k i x * u U k (x - unitStep k + unitStep i) =
      -face U k i (x - unitStep k) := by
  rw [reversed,down,comm_val,back,back,face,up,comm_val,
    ← sub_eq_add_neg,add_sub_right_comm,sub_add_cancel,mul_sub,
    ← mul_assoc,mul_inv_cancel₀ (u_ne _ _ _),one_mul,sub_mul,mul_assoc (u U k _)
      (u U i _ * _) _,mul_assoc (u U i _),inv_mul_cancel₀ (u_ne _ _ _),mul_one,neg_sub]

theorem reversed_norm (U : Ω) (k i : Fin 4) (x : Λ) :
    ‖reversed U k i x‖ = ‖face U k i (x - unitStep k)‖ := by
  have h := congrArg norm (reversed_identity U k i x)
  simpa only [norm_mul,length_u,one_mul,mul_one,norm_neg] using h

/-- Three forward derivatives on the edges of a cube. -/
theorem bianchi (U : Ω) (k i j : Fin 4) :
    up U k (unitStep i + unitStep j) (face U i j) =
      up U i (unitStep k + unitStep j) (face U k j) -
      up U j (unitStep k + unitStep i) (face U k i) := by
  have h := jacobi (u U k) (u U i) (u U j)
    (unitStep k) (unitStep i) (unitStep j)
  rw [anti (comm _ _ _ _),← sub_eq_add_neg] at h
  exact h

def lap4 (U : Ω) (d : Λ) : Module.End ℝ Y :=
  ∑ k, (down U k (unitStep k + d)).comp (up U k d)

theorem lap4_val (U : Ω) (d : Λ) (X : Y) :
    lap4 U d X = ∑ k, down U k (unitStep k + d) (up U k d X) := by
  rw [lap4,LinearMap.sum_apply]
  rfl

theorem lap4_part (U : Ω) (k j : Fin 4) (X : Y) :
    down U k (unitStep k + unitStep j) (up U k (unitStep j) X) = part U j k X := by
  funext x
  rw [down,comm_val,back,back,up,comm_val,comm_val,
    ← sub_eq_add_neg,sub_add_cancel,← add_assoc,add_right_comm x (unitStep k),
    add_sub_cancel_right,mul_sub,← mul_assoc,inv_mul_cancel₀ (u_ne _ _ _),one_mul,
    sub_mul,mul_assoc (X x),mul_inv_cancel₀ (u_ne _ _ _),mul_one]
  unfold part bw fw
  rw [mul_assoc (u U k _)⁻¹]
  abel

theorem divergence (U : Ω) (j : Fin 4) :
    ∑ k, down U k (unitStep k + unitStep j) (face U k j) = current U j := by
  rw [← add_sum_erase _ _ (mem_univ j),face_self,map_zero,zero_add]
  funext x
  rw [Finset.sum_apply,current,lap_val]
  exact sum_congr rfl fun k _ ↦ congrFun (lap4_part U k j (u U j)) x

theorem lap4_link (U : Ω) (j : Fin 4) :
    lap4 U (unitStep j) (u U j) = current U j := by
  rw [lap4_val,← divergence]
  rfl

def curvatureProduct (U : Ω) (k i j : Fin 4) :=
  comm (reversed U k i) (-unitStep k + unitStep i)
    (unitStep k + unitStep j) (face U k j)

theorem commute (U : Ω) (k i j : Fin 4) :
    down U k (unitStep k + (unitStep i + unitStep j))
        (up U i (unitStep k + unitStep j) (face U k j)) =
      up U i (unitStep j) (down U k (unitStep k + unitStep j) (face U k j)) +
        curvatureProduct U k i j := by
  have h := jacobi (back U k) (u U i) (face U k j)
    (-unitStep k) (unitStep i) (unitStep k + unitStep j)
  rw [neg_add_cancel_left,add_left_comm (unitStep i) (unitStep k)] at h
  exact h

def branch (U : Ω) (i j : Fin 4) :=
  up U i (unitStep j) (current U j) + ∑ k, curvatureProduct U k i j

theorem branch_sum (U : Ω) (i j : Fin 4) :
    ∑ k, down U k (unitStep k + (unitStep i + unitStep j))
      (up U i (unitStep k + unitStep j) (face U k j)) = branch U i j := by
  simp_rw [commute]
  rw [sum_add_distrib,← map_sum,divergence,branch]

theorem curvature_equation (U : Ω) (i j : Fin 4) :
    lap4 U (unitStep i + unitStep j) (face U i j) = branch U i j - branch U j i := by
  rw [lap4_val]
  simp_rw [bianchi U _ i j,map_sub]
  rw [sum_sub_distrib,branch_sum,← branch_sum U j i,add_comm (unitStep j) (unitStep i)]

def curl (U : Ω) (X : Fin 4 → Y) (i j : Fin 4) :=
  up U i (unitStep j) (X j) - up U j (unitStep i) (X i)

def sourceHalf (t : ℝ) (U : Ω) (i j : Fin 4) :=
  up U i (unitStep j) (drift t U j) + ∑ k, curvatureProduct U k i j

def source (t : ℝ) (U : Ω) (i j : Fin 4) :=
  sourceHalf t U i j - sourceHalf t U j i

theorem centered_equation (t : ℝ) (U : Ω) (i j : Fin 4) :
    lap4 U (unitStep i + unitStep j) (face U i j) =
      curl U (noise t U) i j + source t U i j := by
  rw [curvature_equation,curl,source,sourceHalf,sourceHalf,branch,branch,noise,noise,
    map_sub,map_sub]
  abel

theorem up_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (i : Fin 4) (d x : Λ) :
    Continuous (fun U ↦ up U i d (X U) x) :=
  ((u_cont i x).mul (h _)).sub ((h x).mul (u_cont i _))

theorem continuous_face (i j : Fin 4) (x : Λ) : Continuous (fun U : Ω ↦ face U i j x) :=
  up_cont (X := fun U ↦ u U j) (u_cont j) i (unitStep j) x

theorem continuous_reverse (k i : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ reversed U k i x) := by
  have h (y : Λ) : Continuous (fun U : Ω ↦ back U k y) :=
    (u_cont k _).inv₀ (fun U ↦ u_ne U _ _)
  exact ((h x).mul (u_cont i _)).sub ((u_cont i x).mul (h _))

theorem product_cont (k i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ curvatureProduct U k i j x) :=
  ((continuous_reverse k i x).mul (continuous_face k j _)).sub
    ((continuous_face k j x).mul (continuous_reverse k i _))

def second (t : ℝ) (X : Ω → ℍ) (U : Ω) := t^2 * ‖X U‖^2

def fourth (t : ℝ) (X : Ω → ℍ) (U : Ω) := (t * ‖X U‖^2)^2

theorem second_cont (t : ℝ) {X : Ω → ℍ} (h : Continuous X) :
    Continuous (second t X) := continuous_const.mul (h.norm.pow 2)

theorem fourth_cont (t : ℝ) {X : Ω → ℍ} (h : Continuous X) :
    Continuous (fourth t X) := (continuous_const.mul (h.norm.pow 2)).pow 2

variable [∀ i, NeZero (N i)]

theorem two_terms (t : ℝ) {X Y' Z : Ω → ℍ} (hx : Continuous X) (hy : Continuous Y')
    (hz : Continuous Z) (h : ∀ U, ‖Z U‖ ≤ ‖X U‖ + ‖Y' U‖) :
    E t N (second t Z) ≤ 2 * (E t N (second t X) + E t N (second t Y')) := by
  have hc := continuous_charPlaq G su2FundRep
  have hu (U : Ω) : second t Z U ≤ 2 * (second t X U + second t Y' U) := by
    rw [second,second,second,← mul_add,mul_left_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (h U) 2).trans ?_
    linarith only [sq_nonneg (‖X U‖ - ‖Y' U‖)]
  have hf : Continuous (fun U ↦ 2 * (second t X U + second t Y' U)) :=
    continuous_const.mul ((second_cont t hx).add (second_cont t hy))
  refine (ymExpect4D_mono G hc t N (second_cont t hz) hf hu).trans_eq ?_
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N (second_cont t hx) (second_cont t hy)]

theorem two_factors (t : ℝ) {X Y' : Ω → ℍ} (hx : Continuous X) (hy : Continuous Y') :
    E t N (second t (X * Y')) ≤
      1/2 * (E t N (fourth t X) + E t N (fourth t Y')) := by
  have hc := continuous_charPlaq G su2FundRep
  have hu (U : Ω) : second t (fun W ↦ X W * Y' W) U ≤
      1/2 * (fourth t X U + fourth t Y' U) := by
    rw [second,norm_mul,fourth,fourth]
    linarith only [sq_nonneg (t * ‖X U‖^2 - t * ‖Y' U‖^2)]
  have hf : Continuous (fun U ↦ 1/2 * (fourth t X U + fourth t Y' U)) :=
    continuous_const.mul ((fourth_cont t hx).add (fourth_cont t hy))
  refine (ymExpect4D_mono G hc t N (second_cont t (hx.mul hy)) hf hu).trans_eq ?_
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N (fourth_cont t hx) (fourth_cont t hy)]

theorem face_fourth (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) (x : Λ) :
    E t N (fourth t (fun U ↦ face U i j x)) ≤ 9 := by
  change E t N (facePower t j i x) ≤ _
  by_cases h : i = j
  · subst i
    rw [show facePower (N := N) t j j x = (fun _ ↦ 0) by
      funext U
      simp [facePower,diagonal],ymExpect4D_const G (continuous_charPlaq G su2FundRep)]
    norm_num
  exact face_moment he ht j h x

theorem reversed_fourth (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (k i : Fin 4) (x : Λ) :
    E t N (fourth t (fun U ↦ reversed U k i x)) ≤ 9 := by
  refine le_trans (le_of_eq ?_) (face_fourth he ht k i (x - unitStep k))
  congr 1
  funext U
  rw [fourth,reversed_norm,fourth]

theorem product_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (k i j : Fin 4) (x : Λ) :
    E t N (second t (fun U ↦ curvatureProduct U k i j x)) ≤ 36 := by
  let y := x + (-unitStep k + unitStep i)
  let z := x + (unitStep k + unitStep j)
  have ha := continuous_reverse (N := N) k i x
  have hb := continuous_face (N := N) k j y
  have hc := continuous_face (N := N) k j x
  have hd := continuous_reverse (N := N) k i z
  refine (two_terms t (ha.mul hb) (hc.mul hd) (product_cont k i j x)
    (fun _ ↦ norm_sub_le _ _)).trans ?_
  linarith only [two_factors t ha hb,two_factors t hc hd,reversed_fourth he ht k i x,
    face_fourth he ht k j y,face_fourth he ht k j x,reversed_fourth he ht k i z]

def nonlinear (U : Ω) (i j : Fin 4) (x : Λ) := ∑ k, curvatureProduct U k i j x

omit [∀ i, NeZero (N i)] in
theorem nonlinear_cont (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ nonlinear U i j x) :=
  continuous_finsetSum _ fun k _ ↦ product_cont k i j x

theorem nonlinear_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (i j : Fin 4) (x : Λ) :
    E t N (second t (fun U ↦ nonlinear U i j x)) ≤ 576 := by
  let f (k : Fin 4) := second t (fun U : Ω ↦ curvatureProduct U k i j x)
  have h (U : Ω) : second t (fun W ↦ nonlinear W i j x) U ≤ 4 * ∑ k, f k U := by
    have hb := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k ↦ ‖curvatureProduct U k i j x‖)
    rw [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hb
    simp only [f,second,nonlinear,← mul_sum]
    rw [mul_left_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hb) (sq_nonneg t)
  have hc := continuous_charPlaq G su2FundRep
  have hf (k : Fin 4) (_ : k ∈ univ) : Continuous (f k) := second_cont _ (product_cont _ _ _ _)
  have hg : Continuous (fun U ↦ 4 * ∑ k, f k U) :=
    continuous_const.mul (continuous_finsetSum _ hf)
  refine (ymExpect4D_mono G hc t N (second_cont t (nonlinear_cont i j x)) hg h).trans ?_
  rw [ymExpect4D_const_mul,Peristrophe.ymExpect4D_sum hc t univ f hf]
  have hs : ∑ k, E t N (f k) ≤ ∑ _ : Fin 4, (36 : ℝ) :=
    sum_le_sum fun k _ ↦ product_estimate he ht k i j x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [hs]

theorem radial_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (j : Fin 4) (x : Λ) :
    E t N (second t (fun U ↦ drift t U j x)) ≤ 167 := by
  have hc := continuous_charPlaq G su2FundRep
  have h (U : Ω) : second t (fun W ↦ drift t W j x) U ≤ 2 * loadPower j x t U + 5 := by
    rw [second,drift,norm_smul,Real.norm_eq_abs,length_u,mul_one,
      sq_abs,loadPower,← mul_pow]
    have ha : t * (loadAt U j x - 3 / (2*t)) = t * loadAt U j x - 3 / 2 := by
      field_simp
    rw [ha]
    linarith only [sq_nonneg (t * loadAt U j x + 3/2)]
  have ha : Continuous (fun U : Ω ↦ 2 * loadPower j x t U) :=
    continuous_const.mul (power_cont j x t)
  have hb : Continuous (fun _ : Ω ↦ (5 : ℝ)) := continuous_const
  refine (ymExpect4D_mono G hc t N (second_cont t (drift_cont t j x))
    (F' := fun U ↦ 2 * loadPower j x t U + 5) (ha.add hb) h).trans ?_
  rw [ymExpect4D_add G hc t N ha hb,ymExpect4D_const_mul,ymExpect4D_const G hc]
  linarith only [load_moment he ht j x]

omit [∀ i, NeZero (N i)] in
theorem radial_up_cont (t : ℝ) (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ up U i (unitStep j) (drift t U j) x) :=
  up_cont (X := fun U ↦ drift t U j) (drift_cont t j) i _ _

theorem radial_up_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (i j : Fin 4) (x : Λ) :
    E t N (second t (fun U ↦ up U i (unitStep j) (drift t U j) x)) ≤ 668 := by
  refine (two_terms t (drift_cont t j (x+unitStep i)) (drift_cont t j x)
    (radial_up_cont t i j x) ?_).trans ?_
  · intro U
    rw [up,comm_val]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,norm_mul,length_u,length_u,one_mul,mul_one])
  · linarith only [radial_estimate he ht j (x+unitStep i),radial_estimate he ht j x]

omit [∀ i, NeZero (N i)] in
theorem half_value (t : ℝ) (U : Ω) (i j : Fin 4) (x : Λ) :
    sourceHalf t U i j x = up U i (unitStep j) (drift t U j) x + nonlinear U i j x := by
  rw [sourceHalf,Pi.add_apply,Finset.sum_apply,nonlinear]

omit [∀ i, NeZero (N i)] in
theorem half_cont (t : ℝ) (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ sourceHalf t U i j x) := by
  simp_rw [half_value]
  exact (radial_up_cont t i j x).add (nonlinear_cont i j x)

omit [∀ i, NeZero (N i)] in
theorem source_cont (t : ℝ) (i j : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ source t U i j x) :=
  (half_cont t i j x).sub (half_cont t j i x)

theorem half_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (i j : Fin 4) (x : Λ) :
    E t N (second t (fun U ↦ sourceHalf t U i j x)) ≤ 2488 := by
  refine (two_terms t (radial_up_cont t i j x) (nonlinear_cont i j x)
    (half_cont t i j x) (fun U ↦ by rw [half_value]; exact norm_add_le _ _)).trans ?_
  linarith only [radial_up_estimate he ht i j x,nonlinear_estimate he ht i j x]

theorem source_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    (i j : Fin 4) (x : Λ) :
    E t N (second t (fun U ↦ source t U i j x)) ≤ 9952 := by
  refine (two_terms t (half_cont t i j x) (half_cont t j i x)
    (source_cont t i j x) (fun U ↦ norm_sub_le _ _)).trans ?_
  linarith only [half_estimate he ht i j x,half_estimate he ht j i x]

theorem integrated_source (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t^2 * E t N (fun U ↦ mass (source t U i j)) ≤ 9952 * V := by
  let f (x : Λ) := second t (fun U : Ω ↦ source t U i j x)
  have hc := continuous_charPlaq G su2FundRep
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) := second_cont t (source_cont t i j x)
  rw [← ymExpect4D_const_mul]
  simp only [mass,mul_sum]
  change E t N (fun U ↦ ∑ x, f x U) ≤ _
  rw [Peristrophe.ymExpect4D_sum hc t univ f hf]
  refine (sum_le_sum fun x _ ↦ source_estimate he ht i j x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem wilson_plaquette_equation (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4) :
    t^2 * E t N (fun U ↦ mass (lap4 U (unitStep i + unitStep j) (face U i j) -
      curl U (noise t U) i j)) ≤ 9952 * V := by
  simp_rw [centered_equation t,add_sub_cancel_left]
  exact integrated_source he ht i j

end
end Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
