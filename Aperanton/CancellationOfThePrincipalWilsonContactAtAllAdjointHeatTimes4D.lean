/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
import Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D

/-!
# Exact sum of the principal contact for the adjoint Wilson differences

Bring all six oriented squares back to their common base point.
A variation of a link on a square has principal part the forward
adjoint difference of a local Pauli vector. Sum the responses over
the three rotations, the links of the torus and both directions
of every coordinate plane.

Completeness on the traceless subspace and cyclicity turn this sum
into three times the trace of the full covariant Laplacian against
the finite Green sum. Hence the complete principal contact is nine
times the volume less three times the remaining adjoint heat trace.
The identity holds for every background.
-/

namespace Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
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
  (basis_length)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless price price_pos adjoint_bound Exceptional exception exception_nn exception_cont
    radius radius_pos small_exception)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (volume_le)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (primitive primitive_pair lap_primitive identity even_overlap)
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

def rotate (q : ℍ) : Module.End ℝ ℍ where
  toFun v := q * v * q⁻¹
  map_add' v w := by rw [mul_add,add_mul]
  map_smul' c v := by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem rotate_val (q v : ℍ) : rotate q v = q * v * q⁻¹ := rfl

theorem rotate_re {q : ℍ} (hq : q ≠ 0) (v : ℍ) :
    (rotate q v).re = v.re := by
  rw [rotate_val,re_comm,← mul_assoc,inv_mul_cancel₀ hq,one_mul]

theorem rotate_inv {q : ℍ} (hq : q ≠ 0) (v : ℍ) :
    rotate q (rotate q⁻¹ v) = v := by
  rw [rotate_val,rotate_val,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hq,one_mul,
    mul_assoc,mul_inv_cancel₀ hq,mul_one]

theorem rotate_dual {q : ℍ} (hq : ‖q‖ = 1) (v w : ℍ) :
    D (rotate q v) w = D v (rotate q⁻¹ w) := by
  have hh : ‖q⁻¹‖ = 1 := by rw [norm_inv,hq,inv_one]
  rw [rotate_val,right_transport hh,left_transport hq,rotate_val,mul_assoc]

theorem rotate_unit {q : ℍ} (hq : ‖q‖ = 1) (v : ℍ) : ‖rotate q v‖ = ‖v‖ := by
  rw [rotate_val,norm_mul,norm_mul,norm_inv,hq,inv_one,mul_one,one_mul]

theorem basis_pure (a : Fin 3) : (basis a).re = 0 := by fin_cases a <;> rfl

theorem expand_pure {v : ℍ} (hv : v.re = 0) :
    ∑ a, D (basis a) v • basis a = v := by
  rw [Fin.sum_univ_three]
  apply Quaternion.ext <;> simp [basis,Quaternion.inner_def,hv]

theorem expand_rotated {q : ℍ} (hq : ‖q‖ = 1) {v : ℍ} (hv : v.re = 0) :
    ∑ a, D (rotate q (basis a)) v • rotate q (basis a) = v := by
  have hn := norm_ne_zero_iff.mp (show ‖q‖ ≠ 0 by rw [hq]; norm_num)
  have hz : (rotate q⁻¹ v).re = 0 := (rotate_re (inv_ne_zero hn) v).trans hv
  simp_rw [rotate_dual hq,← map_smul]
  rw [← map_sum,expand_pure hz,rotate_inv hn]

def advance (U : Ω) (i : Fin 4) : Module.End ℝ Y where
  toFun X x := rotate (u U i x) (X (x+unitStep i))
  map_add' X Z := by funext x; rw [Pi.add_apply,map_add,Pi.add_apply]
  map_smul' c X := by funext x; rw [Pi.smul_apply,map_smul,RingHom.id_apply,Pi.smul_apply]

def retreat (U : Ω) (i : Fin 4) : Module.End ℝ Y where
  toFun X x := rotate (u U i (x-unitStep i))⁻¹ (X (x-unitStep i))
  map_add' X Z := by funext x; rw [Pi.add_apply,map_add,Pi.add_apply]
  map_smul' c X := by funext x; rw [Pi.smul_apply,map_smul,RingHom.id_apply,Pi.smul_apply]

theorem advance_at (U : Ω) (i : Fin 4) (X : Y) (x : Λ) :
    advance U i X x = rotate (u U i x) (X (x+unitStep i)) := rfl

theorem retreat_at (U : Ω) (i : Fin 4) (X : Y) (x : Λ) :
    retreat U i X x = rotate (u U i (x-unitStep i))⁻¹ (X (x-unitStep i)) := rfl

theorem advance_retreat (U : Ω) (i : Fin 4) (X : Y) :
    advance U i (retreat U i X) = X := by
  funext x
  rw [advance_at,retreat_at,add_sub_cancel_right,rotate_inv (u_ne _ _ _)]

theorem retreat_advance (U : Ω) (i : Fin 4) (X : Y) :
    retreat U i (advance U i X) = X := by
  funext x
  rw [retreat_at,advance_at,sub_add_cancel]
  simpa only [inv_inv] using rotate_inv (inv_ne_zero (u_ne U i (x-unitStep i))) (X x)

def rise (U : Ω) (i : Fin 4) := advance U i - LinearMap.id
def fall (U : Ω) (i : Fin 4) := retreat U i - LinearMap.id

theorem rise_apply (U : Ω) (i : Fin 4) (X : Y) : rise U i X = advance U i X - X := rfl

theorem fall_apply (U : Ω) (i : Fin 4) (X : Y) : fall U i X = retreat U i X - X := rfl

theorem rise_fall (U : Ω) (i : Fin 4) (X : Y) :
    rise U i (fall U i X) = down U i (unitStep i + 0) (up U i 0 X) := by
  rw [rise_apply,fall_apply,map_sub,advance_retreat]
  funext x
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,advance_at,retreat_at,rotate_val,rotate_val,
    inv_inv,down,comm_val,back,back,up,comm_val,comm_val]
  simp only [add_zero,add_sub_cancel_right,← sub_eq_add_neg,sub_add_cancel]
  rw [mul_sub,← mul_assoc (u U i _)⁻¹,
    inv_mul_cancel₀ (u_ne _ _ _),one_mul,sub_mul,mul_assoc (X x),
    mul_inv_cancel₀ (u_ne _ _ _),mul_one]
  rw [mul_assoc (u U i _)⁻¹]
  abel

theorem adjoint_sum (U : Ω) (X : Y) :
    ∑ i, rise U i (fall U i X) = lap4 U 0 X := by
  simp_rw [rise_fall,lap4_val]

theorem pure_sub {X Z : Y} (hx : Traceless X) (hz : Traceless Z) : Traceless (X-Z) := by
  intro x
  rw [Pi.sub_apply,Quaternion.re_sub,hx x,hz x,sub_zero]

theorem pure_smul {X : Y} (hx : Traceless X) (c : ℝ) : Traceless (c • X) := by
  intro x
  rw [Pi.smul_apply,Quaternion.re_smul,hx x,smul_zero]

theorem pure_sum {ι : Type*} {f : ι → Y} (s : Finset ι) (hf : ∀ i, Traceless (f i)) :
    Traceless (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x; rw [sum_empty,Pi.zero_apply,Quaternion.re_zero]
  | @insert i s hi ih =>
    intro x
    rw [sum_insert hi,Pi.add_apply,Quaternion.re_add,hf i x,ih x,add_zero]

theorem pure_rise (U : Ω) (i : Fin 4) {X : Y} (hx : Traceless X) :
    Traceless (rise U i X) := by
  rw [rise_apply]
  refine pure_sub ?_ hx
  intro x
  rw [advance_at,rotate_re (u_ne _ _ _),hx _]

theorem pure_fall (U : Ω) (i : Fin 4) {X : Y} (hx : Traceless X) :
    Traceless (fall U i X) := by
  rw [fall_apply]
  refine pure_sub ?_ hx
  intro x
  rw [retreat_at,rotate_re (inv_ne_zero (u_ne _ _ _)),hx _]

theorem pure_step (U : Ω) {X : Y} (hx : Traceless X) :
    Traceless (heatStep U 0 X) := by
  rw [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,← adjoint_sum]
  exact pure_sub hx (pure_smul (pure_sum _ fun i ↦ pure_rise U i (pure_fall U i hx)) _)

theorem pure_evolve (U : Ω) (n : ℕ) {X : Y} (hx : Traceless X) :
    Traceless (evolve U 0 n X) := by
  induction n with
  | zero => rw [evolve_zero]; exact hx
  | succ n ih => rw [evolve_succ]; exact pure_step U ih

def resolver (U : Ω) (n : ℕ) : Module.End ℝ Y :=
  (1/16 : ℝ) • ∑ m ∈ range n, evolve U 0 m

theorem resolver_val (U : Ω) (n : ℕ) (X : Y) :
    resolver U n X = primitive U 0 n X := by
  rw [resolver,LinearMap.smul_apply,LinearMap.sum_apply,primitive]

theorem pure_resolver (U : Ω) (n : ℕ) {X : Y} (hx : Traceless X) :
    Traceless (resolver U n X) := by
  rw [resolver_val,primitive]
  exact pure_smul (pure_sum _ fun m ↦ pure_evolve U m hx) _

theorem step_right (U : Ω) (n : ℕ) (X : Y) :
    evolve U 0 n (heatStep U 0 X) = evolve U 0 (n+1) X := by
  rw [evolve,evolve,pow_succ]
  rfl

theorem resolver_lap (U : Ω) (n : ℕ) (X : Y) :
    resolver U n (lap4 U 0 X) = X - evolve U 0 n X := by
  induction n with
  | zero => simp [resolver_val,primitive,evolve_zero]
  | succ n ih =>
    have he := step_right U n X
    rw [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
      map_sub,map_smul] at he
    rw [resolver_val,primitive,sum_range_succ,smul_add,← primitive,← resolver_val,ih,← he]
    abel

def unitVector (f : Λ → G) (x : Λ) (a : Fin 3) :=
  spike x (rotate (quat (f x)) (basis a))

theorem vector_pure (f : Λ → G) (x : Λ) (a : Fin 3) :
    Traceless (unitVector f x a) := by
  intro y
  by_cases h : y = x
  · subst y
    rw [unitVector,spike_at,rotate_re (quat_ne _),basis_pure]
  rw [unitVector,spike,ite_eq_right h,Quaternion.re_zero]

variable [∀ i, NeZero (N i)]

theorem vector_mass (f : Λ → G) (x : Λ) (a : Fin 3) :
    mass (unitVector f x a) = 1 := by
  rw [← identity,unitVector,spike_pair,spike_at,real_inner_self_eq_norm_sq,
    rotate_unit (quat_unit _),basis_length,one_pow]

theorem rise_dual (U : Ω) (i : Fin 4) (X Z : Y) :
    pairing (rise U i X) Z = pairing X (fall U i Z) := by
  have he (x : Λ) : D (advance U i X x) (Z x) =
      D (X (x+unitStep i)) (retreat U i Z (x+unitStep i)) := by
    rw [advance_at,rotate_dual (length_u _ _ _),retreat_at,add_sub_cancel_right]
  simp only [rise_apply,fall_apply,pairing,Pi.sub_apply,inner_sub_left,inner_sub_right,
    he,sum_sub_distrib]
  rw [sum_add_right_eq (fun y ↦ D (X y) (retreat U i Z y)) (unitStep i)]

abbrev Index (N : Fin 4 → ℕ) := Site4D N × Fin 3

def vec (f : Λ → G) (z : Index N) := unitVector f z.1 z.2

theorem complete (f : Λ → G) {X : Y} (hx : Traceless X) :
    ∑ z : Index N, pairing (vec f z) X • vec f z = X := by
  funext y
  rw [Fintype.sum_prod_type,Finset.sum_apply,sum_eq_single y]
  · simp only [Finset.sum_apply,vec,unitVector,spike_pair,Pi.smul_apply,spike_at]
    exact expand_rotated (quat_unit _) (hx y)
  · intro x _ h
    simp only [Finset.sum_apply,vec,unitVector,Pi.smul_apply,spike,ite_eq_right (Ne.symm h),
      smul_zero,sum_const_zero]
  · simp

theorem pairing_expand (f : Λ → G) {X : Y} (hx : Traceless X) (Z : Y) :
    pairing X Z = ∑ z : Index N, pairing (vec f z) X * pairing (vec f z) Z := by
  conv_lhs => rw [pairing_symm,← complete f hx,pairing_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pairing_smul,pairing_symm Z]

theorem reconstruct (f : Λ → G) {X : Y} (hx : Traceless X) (Z : Y)
    (K : Module.End ℝ Y) :
    ∑ z : Index N, pairing (vec f z) X * pairing Z (K (vec f z)) = pairing Z (K X) := by
  conv_rhs => rw [← complete f hx,map_sum,pairing_sum]
  exact sum_congr rfl fun z _ ↦ by rw [map_smul,pairing_smul]

def axisContact (U : Ω) (K : Module.End ℝ Y) (i : Fin 4) (f : Λ → G) :=
  ∑ z : Index N, pairing (rise U i (vec f z)) (K (rise U i (vec f z)))

theorem cycle (U : Ω) (K : Module.End ℝ Y) (i : Fin 4) (f g : Λ → G) :
    axisContact U K i f =
      ∑ z : Index N, pairing (vec g z) (K (rise U i (fall U i (vec g z)))) := by
  have he (z w : Index N) : pairing (vec g w) (rise U i (vec f z)) =
      pairing (vec f z) (fall U i (vec g w)) := by rw [pairing_symm,rise_dual]
  have hz (z : Index N) : Traceless (rise U i (vec f z)) :=
    pure_rise U i (vector_pure f _ _)
  unfold axisContact
  simp_rw [fun z ↦ pairing_expand g (hz z) (K (rise U i (vec f z))),he]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  exact reconstruct f (pure_fall U i (vector_pure g _ _)) (vec g w) (K.comp (rise U i))

def pauli (z : Index N) := vec (fun _ ↦ 1) z

def heatTrace (U : Ω) (n : ℕ) :=
  ∑ z : Index N, pairing (pauli z) (evolve U 0 n (pauli z))

def principal (U : Ω) (K : Module.End ℝ Y) :=
  ∑ p : Plane,
    (axisContact U K p.val.1 (fun x ↦ U (x,p.val.2)) +
      axisContact U K p.val.2 (fun x ↦ U (x,p.val.1)))

theorem plane_sum (f : Fin 4 → ℝ) :
    (∑ p : Plane, (f p.val.1 + f p.val.2)) = 3 * ∑ i, f i := by
  rw [sum_planes,Fin.sum_univ_four]
  ring

theorem principal_lap (U : Ω) (K : Module.End ℝ Y) :
    principal U K = 3 * ∑ z : Index N, pairing (pauli z) (K (lap4 U 0 (pauli z))) := by
  let f (i : Fin 4) :=
    ∑ z : Index N, pairing (pauli z) (K (rise U i (fall U i (pauli z))))
  have he (i : Fin 4) (g : Λ → G) : axisContact U K i g = f i :=
    cycle U K i g (fun _ ↦ 1)
  unfold principal
  simp_rw [he]
  rw [plane_sum]
  unfold f
  rw [sum_comm]
  simp_rw [← pairing_sum,← map_sum,adjoint_sum]

theorem unit_diagonal :
    ∑ z : Index N, pairing (pauli z) (pauli z) = 3 * V := by
  simp only [identity,pauli,vec,vector_mass,sum_const,card_univ,nsmul_eq_mul,Index,
    Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

theorem principal_exact (U : Ω) (n : ℕ) :
    principal U (resolver U n) = 9 * V - 3 * heatTrace U n := by
  rw [principal_lap]
  simp_rw [resolver_lap,pairing_sub_right]
  rw [sum_sub_distrib,unit_diagonal,heatTrace]
  ring

def depth (j : ℕ) (t : ℝ) := ⌈480 * price (radius j) t * j⌉₊

def rateAt (j : ℕ) (t : ℝ) := 1 / (16 * price (radius j) t)

theorem adjoint_step {U : Ω} {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : U ∉ Exceptional N (radius j) t) {X : Y} (hx : Traceless X) :
    mass (heatStep U 0 X) ≤ Real.exp (-rateAt j t) * mass X := by
  have hc := price_pos (radius j) ht
  have he : rateAt j t * mass X ≤ energy U 0 X / 16 := by
    rw [rateAt,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [adjoint_bound ht (radius_pos j) hu hx]
  linarith only [dissipation4 U 0 X,he,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-rateAt j t)) (mass_nn X)]

theorem adjoint_decay {U : Ω} {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : U ∉ Exceptional N (radius j) t) {X : Y} (hx : Traceless X) (n : ℕ) :
    mass (evolve U 0 n X) ≤ Real.exp (-rateAt j t * n) * mass X := by
  induction n with
  | zero => simp [evolve_zero]
  | succ n ih =>
    rw [evolve_succ]
    refine (adjoint_step ht hu (pure_evolve U n hx)).trans ?_
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

theorem deep {j : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    -rateAt j t * depth j t ≤ -30 * j := by
  have hc := price_pos (radius j) ht
  rw [neg_mul,neg_mul,neg_le_neg_iff,rateAt,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold depth
  linarith only [Nat.le_ceil (480 * price (radius j) t * j)]

theorem adjoint_all (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) {X : Y} (hx : Traceless X) :
    mass (evolve U 0 (depth j t) X) ≤
      (Real.exp (-30 * j) + exception (radius j) t U) * mass X := by
  by_cases h : U ∈ Exceptional N (radius j) t
  · have hu : 1 ≤ exception (radius j) t U := h
    exact (evolve_mass _ _ _ _).trans (le_mul_of_one_le_left (mass_nn _)
      (hu.trans (le_add_of_nonneg_left (Real.exp_pos _).le)))
  exact (adjoint_decay ht h hx _).trans (mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (deep ht)).trans (le_add_of_nonneg_right (exception_nn _ _ _)))
    (mass_nn X))

theorem heatTrace_cont (n : ℕ) : Continuous (fun U : Ω ↦ heatTrace U n) := by
  unfold heatTrace
  refine continuous_finsetSum _ fun z _ ↦ ?_
  exact pairing_cont (X := fun _ ↦ pauli z) (Z := fun U ↦ evolve U 0 n (pauli z))
    (fun _ ↦ continuous_const)
    (evolve_cont (X := fun _ ↦ pauli z) (fun _ ↦ continuous_const) 0 n)

theorem principal_cont (n : ℕ) : Continuous (fun U : Ω ↦ principal U (resolver U n)) := by
  simp_rw [principal_exact]
  exact continuous_const.sub (continuous_const.mul (heatTrace_cont n))

theorem heatTrace_nn (U : Ω) (n : ℕ) : 0 ≤ heatTrace U (n+n) :=
  sum_nonneg fun _ _ ↦ by rw [even_overlap]; exact mass_nn _

set_option maxHeartbeats 650000 in
-- The index contains both the Pauli basis vector and its site.
theorem terminal (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    heatTrace U (depth j t + depth j t) ≤
      3 * V * (Real.exp (-30 * j) + exception (radius j) t U) := by
  have hz (z : Index N) : Traceless (pauli z) :=
    vector_pure (N := N) (fun _ ↦ 1) z.1 z.2
  unfold heatTrace
  simp_rw [even_overlap]
  refine (sum_le_sum fun z _ ↦ adjoint_all U j ht (hz z)).trans_eq ?_
  rw [← mul_sum,mul_comm,← unit_diagonal]
  simp_rw [identity]

def traceError (B j : ℕ) :=
  (B : ℝ)^4 * (1 + (B : ℝ)^4) * Real.exp (j * (-27 : ℝ))

theorem trace_saving (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    |E t N (fun U ↦ heatTrace U (depth j t + depth j t))| ≤ 3 * traceError B j := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Ω ↦ Real.exp (-30 * j)) := continuous_const
  have hb := exception_cont (N := N) (radius j) ht
  have hg : Continuous (fun U : Ω ↦ 3 * V * (Real.exp (-30 * j) + exception (radius j) t U)) :=
    continuous_const.mul (ha.add hb)
  refine (dominate t (heatTrace_cont _) hg (fun U ↦ ?_)).trans ?_
  · rw [abs_of_nonneg (heatTrace_nn _ _)]
    exact terminal U j ht
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N ha hb,ymExpect4D_const G hc]
  have he : Real.exp (-30 * j) + E t N (exception (radius j) t) ≤
      (1 + (B : ℝ)^4) * Real.exp (j * (-30 : ℝ)) := by
    rw [add_mul,one_mul,mul_comm (-30 : ℝ)]
    exact add_le_add le_rfl (small_exception hN hk hv ht)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3 * V)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume_le hv) (by norm_num : (0 : ℝ) ≤ 3))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (3 : ℝ),mul_mul_mul_comm ((B : ℝ)^4),← Real.exp_add,traceError]
  ring_nf

def mainContact (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) (t : ℝ) :=
  E t N (fun U ↦ principal U (resolver U (depth j t + depth j t)))

theorem principal_bound (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    |mainContact N j t - 9 * V| ≤ 9 * traceError B j := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Ω ↦ 9 * V) := continuous_const
  have hb : Continuous (fun U : Ω ↦ 3 * heatTrace U (depth j t + depth j t)) :=
    continuous_const.mul (heatTrace_cont _)
  unfold mainContact
  simp_rw [principal_exact]
  rw [ymExpect4D_sub G hc t N ha hb,ymExpect4D_const G hc,ymExpect4D_const_mul,
    sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith only [trace_saving hN hk hv ht]

theorem signed_bound {L j B : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    |mainContact (boxFull4D L) j t - 2 * mainContact (boxHalf4D L) j t| ≤
      27 * traceError B j := by
  have hh (i : Fin 4) :
      2 ≤ boxHalf4D L i ∧ radius j ≤ boxHalf4D L i ∧ boxHalf4D L i ≤ 2 ^ j * B := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) :
      2 ≤ boxFull4D L i ∧ radius j ≤ boxFull4D L i ∧ boxFull4D L i ≤ 2 ^ j * B := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  have h₁ := principal_bound (N := boxHalf4D L) (j := j) (B := B)
    (fun i ↦ (hh i).1) (fun i ↦ (hh i).2.1) (fun i ↦ (hh i).2.2) ht
  have h₂ := principal_bound (N := boxFull4D L) (j := j) (B := B)
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2) ht
  rw [card_site4D_half] at h₁
  rw [card_site4D_full] at h₂
  push_cast at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem summable_traceError (B : ℕ) : Summable (traceError B) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-27 : ℝ) < 0)).mul_left _

end
end Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
