/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
import Aperanton.VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D

/-!
# Spin and scalar terms in the first variation of the plaquette

Cycle the trace in the moving Pauli frame before taking absolute values.
The symmetric part is proportional to the exact plaquette loss. The
antisymmetric part couples the magnetic field to one current which is
independent of the other axis of the plaquette. Reflect in that axis
and sum. This gives the Wilson force, so the entire term is open to a
further integration by parts.
-/

namespace Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D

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
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D hiding contact
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (basis_length tangent_length Test one divAt)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless exception exception_nn exception_cont radius small_exception)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (volume_le)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos defectSlope)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (identity primitive lap_primitive even_overlap)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)

open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
  (pin contact first)
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
  (kernel_symm diagonal)
open Aperanton.LatticeGroup4D
open Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D
  (reflect_forward reflect_other reversed_axis reversed_transverse reversed_magnetic)
open Aperanton.Peristrophe (ymExpect4D_sum)
open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D
  (mirror mirror_front mirror_rear other_front other_rear front rear mirror_second raw)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (primitive_pair)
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
local notation "F" => ((Link4D N → G) → Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

def comm (v w : ℍ) := v * w - w * v

theorem comm_pure (v w : ℍ) : (comm v w).re = 0 := by
  simp [comm]
  ring

theorem tangent_split {v w : ℍ} (hv : v.re = 0) (hw : w.re = 0) (q e : ℍ) :
    2 * D e (v * (q-1) - (q-1) * w).im =
      -(2 - 2 * q.re) * D e (v-w) + D (comm e (v+w)) q.im := by
  simp [Quaternion.inner_def,comm,hv,hw]
  ring

def tangentPart (U : Ω) (i j : Fin 4) : Module.End ℝ Y where
  toFun X x := (advance U i X x * (squareQ U i j x - 1) -
    (squareQ U i j x - 1) * X x).im
  map_add' X Z := by
    funext x
    simp only [map_add,Pi.add_apply,add_mul,mul_add,Quaternion.im_sub,Quaternion.im_add]
    abel
  map_smul' c X := by
    funext x
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_mul_assoc,mul_smul_comm,
      ← smul_sub,Quaternion.im_smul]

variable [∀ i, NeZero (N i)]

theorem in_basis (U : Ω) (i : Fin 4) (n : ℕ) (L : Module.End ℝ Y) (f : Λ → G) :
    (∑ d : Index N, pairing (rise U i (vec f d)) (resolver U n (L (vec f d)))) =
      ∑ p : Index N, pairing (pauli p) (L (fall U i (resolver U n (pauli p)))) := by
  have he (d p : Index N) :
      pairing (pauli p) (resolver U n (rise U i (vec f d))) =
      pairing (vec f d) (fall U i (resolver U n (pauli p))) := by
    rw [kernel_symm,pairing_symm,rise_dual]
  have hx (d : Index N) : Traceless (resolver U n (rise U i (vec f d))) :=
    pure_resolver U n (pure_rise U i (vector_pure f _ _))
  have hq (d : Index N) :
      pairing (rise U i (vec f d)) (resolver U n (L (vec f d))) =
      ∑ p : Index N, pairing (vec f d) (fall U i (resolver U n (pauli p))) *
        pairing (pauli p) (L (vec f d)) := by
    rw [kernel_symm,pairing_expand (fun _ ↦ 1) (hx d)]
    exact sum_congr rfl fun p _ ↦ congrArg (· * _) (he d p)
  simp_rw [hq]
  rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ reconstruct f
    (pure_fall U i (pure_resolver U n (vector_pure (fun _ ↦ 1) p.1 p.2))) (pauli p) L

def response (U : Ω) (i : Fin 4) (n : ℕ) (d : Index N) :=
  fall U i (resolver U n (pauli d))

def stream (i : Fin 4) (n : ℕ) (U : Ω) (x : Λ) :=
  ∑ a : Fin 3, comm (pauli (x,a) x)
    (retreat U i (resolver U n (pauli (x,a))) x -
      advance U i (resolver U n (pauli (x,a))) x)

omit [∀ i, NeZero (N i)] in
theorem stream_pure (i : Fin 4) (n : ℕ) (U : Ω) :
    Traceless (stream i n U) := by
  intro x
  rw [stream,Fin.sum_univ_three,Quaternion.re_add,Quaternion.re_add]
  simp only [comm_pure,add_zero]

theorem at_site (U : Ω) (i : Fin 4) (n : ℕ) (L : Module.End ℝ Y) (f : Λ → G)
    (z : Λ) :
    (∑ d : Index N, pairing (rise U i (vec f d)) (resolver U n (pin z (L (vec f d))))) =
      ∑ a, pairing (pauli (z,a)) (L (response U i n (z,a))) :=
  (in_basis U i n ((pin z).comp L) f).trans
    (diagonal z (fun p ↦ L (response U i n p)))

theorem scalar_at (U : Ω) (z : Λ) (i j : Fin 4) (n : ℕ) :
    contact z i j n U =
      ∑ a, pairing (pauli (z,a)) (rise U i (response U i n (z,a))) :=
  at_site U i n (rise U i) (fun x ↦ U (x,j)) z

theorem spin_at (U : Ω) (z : Λ) (i j : Fin 4) (n : ℕ) :
    first z i j n U =
      ∑ a, pairing (pauli (z,a)) (tangentPart U i j (response U i n (z,a))) := by
  have h := at_site U i n (tangentPart U i j) (fun x ↦ U (x,j)) z
  rw [Fintype.sum_prod_type] at h
  exact h

theorem at_basis (x : Λ) (a : Fin 3) (X : Y) :
    pairing (pauli (x,a)) X = D (pauli (x,a) x) (X x) := by
  simp only [pauli,vec,unitVector,spike_at,spike_pair]

omit [∀ i, NeZero (N i)] in
theorem difference (U : Ω) (i : Fin 4) (X : Y) :
    advance U i (fall U i X) + fall U i X = retreat U i X - advance U i X := by
  rw [fall_apply,map_sub,advance_retreat]
  abel

theorem spin_entry (U : Ω) (z : Λ) (i j : Fin 4) (n : ℕ) (a : Fin 3) :
    2 * pairing (pauli (z,a)) (tangentPart U i j (response U i n (z,a))) =
      -lossAt U i j z * pairing (pauli (z,a)) (rise U i (response U i n (z,a))) +
      D (comm (pauli (z,a) z)
        (retreat U i (resolver U n (pauli (z,a))) z -
          advance U i (resolver U n (pauli (z,a))) z)) (magnetic U i j z) := by
  let X := response U i n (z,a)
  have hx : Traceless X :=
    pure_fall U i (pure_resolver U n (vector_pure (fun _ ↦ 1) z a))
  have ha : (advance U i X z).re = 0 := by
    rw [advance_at,rotate_re (u_ne _ _ _),hx]
  have he := congrFun (difference U i (resolver U n (pauli (z,a)))) z
  rw [Pi.add_apply,Pi.sub_apply] at he
  rw [at_basis,at_basis,loss_real,← he]
  exact tangent_split ha (hx z) (squareQ U i j z) (pauli (z,a) z)

theorem first_split (U : Ω) (z : Λ) (i j : Fin 4) (n : ℕ) :
    2 * first z i j n U =
      -lossAt U i j z * contact z i j n U + D (stream i n U z) (magnetic U i j z) := by
  rw [spin_at,scalar_at,mul_sum,mul_sum,stream,sum_inner,← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ spin_entry U z i j n a

def scalar (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ z, lossAt U i j z * contact z i j n U

def polarized (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (stream i n U) (magnetic U i j)

theorem initial_sum (U : Ω) (i j : Fin 4) (n : ℕ) :
    initialCorrection i j n U = ∑ z, first z i j n U := by
  have h := in_basis U i n (tangentPart U i j) (fun x ↦ U (x,j))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp_rw [spin_at]
  exact h

theorem initial_split (U : Ω) (i j : Fin 4) (n : ℕ) :
    2 * initialCorrection i j n U + scalar i j n U = polarized i j n U := by
  rw [initial_sum,scalar,mul_sum,← sum_add_distrib,polarized,pairing]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [first_split]
  ring

def reflect (j : Fin 4) : Module.End ℝ Y where
  toFun X x := X (reflSiteAxis j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ i, NeZero (N i)] in
theorem reflect_at (j : Fin 4) (X : Y) (x : Λ) :
    reflect j X x = X (reflSiteAxis j x) := rfl

omit [∀ i, NeZero (N i)] in
theorem reflect_spike (j : Fin 4) (x : Λ) (q : ℍ) :
    reflect j (spike (reflSiteAxis j x) q) = spike x q := by
  funext y
  simp only [reflect_at,spike,(Function.Involutive.injective (reflSiteAxis_involutive j)).eq_iff]

omit [∀ i, NeZero (N i)] in
theorem reflect_pauli (j : Fin 4) (x : Λ) (a : Fin 3) :
    reflect j (pauli (reflSiteAxis j x,a)) = pauli (x,a) :=
  reflect_spike j x _

omit [∀ i, NeZero (N i)] in
theorem reflect_advance (U : Ω) {j i : Fin 4} (h : j ≠ i) (X : Y) :
    reflect j (advance (reflLinkConfigAxis j U) i X) = advance U i (reflect j X) :=
  congrFun (other_front h (fun _ ↦ X)) U

omit [∀ i, NeZero (N i)] in
theorem reflect_retreat (U : Ω) {j i : Fin 4} (h : j ≠ i) (X : Y) :
    reflect j (retreat (reflLinkConfigAxis j U) i X) = retreat U i (reflect j X) :=
  congrFun (other_rear h (fun _ ↦ X)) U

omit [∀ i, NeZero (N i)] in
theorem reflect_axis (U : Ω) (j i : Fin 4) (X : Y) :
    reflect j (rise (reflLinkConfigAxis j U) i (fall (reflLinkConfigAxis j U) i X)) =
      rise U i (fall U i (reflect j X)) := by
  simp only [rise_apply,fall_apply,map_sub,advance_retreat]
  by_cases h : j = i
  · subst i
    have h₁ : reflect j (advance (reflLinkConfigAxis j U) j X) = retreat U j (reflect j X) :=
      congrFun (mirror_front j (fun _ ↦ X)) U
    have h₂ : reflect j (retreat (reflLinkConfigAxis j U) j X) = advance U j (reflect j X) :=
      congrFun (mirror_rear j (fun _ ↦ X)) U
    rw [h₁,h₂]
    abel
  rw [reflect_advance U h,reflect_retreat U h]

omit [∀ i, NeZero (N i)] in
theorem reflect_heat (U : Ω) (j : Fin 4) (X : Y) :
    reflect j (heatStep (reflLinkConfigAxis j U) 0 X) = heatStep U 0 (reflect j X) := by
  simp only [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,← adjoint_sum,
    map_sub,map_smul,map_sum,reflect_axis]

omit [∀ i, NeZero (N i)] in
theorem reflect_evolve (U : Ω) (j : Fin 4) (n : ℕ) (X : Y) :
    reflect j (evolve (reflLinkConfigAxis j U) 0 n X) = evolve U 0 n (reflect j X) := by
  induction n with
  | zero => rw [evolve_zero,evolve_zero]
  | succ n ih => rw [evolve_succ,evolve_succ,reflect_heat,ih]

omit [∀ i, NeZero (N i)] in
theorem reflect_green (U : Ω) (j : Fin 4) (n : ℕ) (X : Y) :
    reflect j (resolver (reflLinkConfigAxis j U) n X) = resolver U n (reflect j X) := by
  simp only [resolver_val,primitive,map_smul,map_sum,reflect_evolve]

omit [∀ i, NeZero (N i)] in
theorem reflect_stream (U : Ω) {i j : Fin 4} (h : i ≠ j) (n : ℕ) :
    reflect j (stream i n (reflLinkConfigAxis j U)) = stream i n U := by
  funext x
  rw [reflect_at,stream,stream]
  refine sum_congr rfl fun a _ ↦ ?_
  let v := pauli (N := N) (reflSiteAxis j x,a)
  let W := reflLinkConfigAxis j U
  let X := resolver W n v
  change comm (reflect j v x)
    (reflect j (retreat W i X) x - reflect j (advance W i X) x) = _
  unfold X W v
  rw [reflect_retreat U h.symm,reflect_advance U h.symm,reflect_green,reflect_pauli]

theorem reflect_pairing (j : Fin 4) (X Z : Y) :
    pairing (reflect j X) (reflect j Z) = pairing X Z := by
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (reflSiteAxis_involutive j))
    (fun y ↦ D (X y) (Z y))

def component (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (stream i n U) (fall U j (magnetic U j i))

theorem polar_pair (U : Ω) (i j : Fin 4) (n : ℕ) :
    polarized i j n U + polarized i j n (reflLinkConfigAxis j U) = component i j n U := by
  by_cases h : i = j
  · subst j
    have he (W : Ω) : magnetic W i i = 0 := by
      funext x
      rw [magnetic,squareQ,loop,mul_inv_cancel,quat_one]
      rfl
    simp [polarized,component,he,pairing]
  have hh : reflect j (magnetic (reflLinkConfigAxis j U) i j) =
      -retreat U j (magnetic U i j) := congrFun (mirror_second h) U
  rw [polarized,polarized,← reflect_pairing j (stream i n (reflLinkConfigAxis j U)),
    reflect_stream U h,hh,component,magnetic_anti U j i,map_neg,fall_apply]
  simp only [pairing,Pi.neg_apply,Pi.sub_apply,inner_neg_right,inner_sub_right,
    sum_neg_distrib,sum_sub_distrib]
  ring

omit [∀ i, NeZero (N i)] in
theorem green_cont (d : Index N) (n : ℕ) (x : Λ) :
    Continuous (fun U : Ω ↦ resolver U n (pauli d) x) := by
  simp only [resolver_val,primitive,Pi.smul_apply,Finset.sum_apply]
  exact (continuous_finsetSum _ fun m _ ↦
    evolve_cont (X := fun _ ↦ pauli d) (fun _ ↦ continuous_const) 0 m x).const_smul
      (1/16 : ℝ)

omit [∀ i, NeZero (N i)] in
theorem stream_cont (i : Fin 4) (n : ℕ) (x : Λ) :
    Continuous (fun U : Ω ↦ stream i n U x) := by
  unfold stream
  refine continuous_finsetSum _ fun a _ ↦ ?_
  let X := fun U : Ω ↦ resolver U n (pauli (x,a))
  have hh : Continuous (fun U : Ω ↦ retreat U i (X U) x) := by
    simp only [retreat_at,rotate_val,inv_inv]
    exact ((inv_cont_u _ _).mul (green_cont _ _ _)).mul (u_cont _ _)
  have hk : Continuous (fun U : Ω ↦ retreat U i (X U) x - advance U i (X U) x) :=
    hh.sub (adv_cont (X := X) (green_cont _ _) i x)
  exact (continuous_const.mul hk).sub (hk.mul continuous_const)

theorem polarized_cont (i j : Fin 4) (n : ℕ) :
    Continuous (polarized (N := N) i j n) :=
  pairing_cont (X := stream i n) (Z := fun U ↦ magnetic U i j)
    (stream_cont i n) (magnetic_cont i j)

theorem component_cont (i j : Fin 4) (n : ℕ) :
    Continuous (component (N := N) i j n) :=
  pairing_cont (X := stream i n) (Z := fun U ↦ fall U j (magnetic U j i))
    (stream_cont i n) (fall_cont (X := fun U ↦ magnetic U j i) (magnetic_cont j i) j)

def Reflects (H : Ω → ℝ) := ∀ i U, H (reflLinkConfigAxis i U) = H U

theorem mean_component (i j : Fin 4) (n : ℕ) (t : ℝ)
    {H : Ω → ℝ} (hc : Continuous H) (he : Reflects H) :
    E t N (fun U ↦ H U * component i j n U) =
      2 * E t N (fun U ↦ H U * polarized i j n U) := by
  let f := fun U : Ω ↦ H U * polarized i j n U
  have hf : Continuous f := hc.mul (polarized_cont _ _ _)
  have hg : Continuous (fun U : Ω ↦ f (reflLinkConfigAxis j U)) :=
    hf.comp (continuous_actConf G _ (reflAxisCompat _ _))
  have hd (U : Ω) : H U * component i j n U = f U + f (reflLinkConfigAxis j U) := by
    unfold f
    rw [he,← mul_add,polar_pair]
  simp_rw [hd]
  rw [ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N hf hg,two_mul]
  exact congrArg (_ + ·) (ymExpect4D_actConf G (SignedPerm4.reflAxis j) (reflAxisCompat j N)
    (charPlaq_conj G su2FundRep) (charPlaq_inv G su2FundRep) t f).symm

def torque (i : Fin 4) (n : ℕ) (U : Ω) := pairing (stream i n U) (force U i)

theorem torque_cont (i : Fin 4) (n : ℕ) :
    Continuous (torque (N := N) i n) :=
  pairing_cont (X := stream i n) (Z := fun U ↦ force U i)
    (stream_cont i n) (force_cont i)

theorem torque_sum (U : Ω) (i : Fin 4) (n : ℕ) :
    torque i n U = ∑ j, component i j n U := by
  rw [torque,force_div,pairing_sum]
  rfl

theorem mean_torque (i : Fin 4) (n : ℕ) (t : ℝ)
    {H : Ω → ℝ} (hc : Continuous H) (he : Reflects H) :
    E t N (fun U ↦ H U * torque i n U) =
      2 * E t N (fun U ↦ H U * ∑ j, polarized i j n U) := by
  have ha (j : Fin 4) (_ : j ∈ univ) :
      Continuous (fun U ↦ H U * component i j n U) := hc.mul (component_cont _ _ _)
  have hb (j : Fin 4) (_ : j ∈ univ) :
      Continuous (fun U ↦ H U * polarized i j n U) := hc.mul (polarized_cont _ _ _)
  simp_rw [torque_sum,mul_sum]
  have hχ := continuous_charPlaq G su2FundRep
  rw [ymExpect4D_sum hχ t univ (fun j U ↦ H U * component i j n U) ha,
    ymExpect4D_sum hχ t univ (fun j U ↦ H U * polarized i j n U) hb,mul_sum]
  exact sum_congr rfl fun j _ ↦ mean_component i j n t hc he

def residual (n : ℕ) (U : Ω) :=
  ∑ p : Plane, ((walkCorrection p.val.1 p.val.2 n U - scalar p.val.1 p.val.2 n U / 2) +
    (walkCorrection p.val.2 p.val.1 n U - scalar p.val.2 p.val.1 n U / 2))

def angular (n : ℕ) (U : Ω) := ∑ i, ∑ j, polarized i j n U

def work (n : ℕ) (U : Ω) := ∑ i, torque i n U

omit [∀ i, NeZero (N i)] in
theorem pair_sum (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ p : Plane, (f p.val.1 p.val.2 + f p.val.2 p.val.1) = ∑ i, ∑ j, f i j := by
  rw [sum_planes]
  simp only [Fin.sum_univ_four,hf]
  ring

theorem correction_split (n : ℕ) (U : Ω) :
    correction n U = residual n U + (1/2:ℝ) * angular n U := by
  have hz (i : Fin 4) : polarized i i n U = 0 := by
    have hx : magnetic U i i = 0 := by
      funext x
      rw [magnetic,squareQ,loop,mul_inv_cancel,quat_one]
      rfl
    simp [polarized,hx,pairing]
  unfold correction residual angular
  rw [← pair_sum _ hz,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold extra
  rw [← initial_split,← initial_split]
  ring

theorem angular_cont (n : ℕ) : Continuous (angular (N := N) n) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ polarized_cont i j n

theorem work_cont (n : ℕ) : Continuous (work (N := N) n) :=
  continuous_finsetSum _ fun i _ ↦ torque_cont i n

theorem residual_cont (n : ℕ) : Continuous (residual (N := N) n) := by
  have he : residual (N := N) n = fun U ↦ correction n U - (1/2:ℝ) * angular n U :=
    funext fun U ↦ by rw [correction_split,add_sub_cancel_right]
  rw [he]
  exact (correction_cont n).sub (continuous_const.mul (angular_cont n))

theorem spin_force (n : ℕ) (t : ℝ) {H : Ω → ℝ} (hc : Continuous H) (he : Reflects H) :
    E t N (fun U ↦ H U * work n U) = 2 * E t N (fun U ↦ H U * angular n U) := by
  have ha (i : Fin 4) (_ : i ∈ univ) :
      Continuous (fun U ↦ H U * torque i n U) := hc.mul (torque_cont i n)
  have hb (i : Fin 4) (_ : i ∈ univ) :
      Continuous (fun U ↦ H U * ∑ j, polarized i j n U) :=
    hc.mul (continuous_finsetSum _ fun j _ ↦ polarized_cont i j n)
  unfold work angular
  have hmul (U : Ω) :
      H U * (∑ i, ∑ j, polarized i j n U) = ∑ i, H U * ∑ j, polarized i j n U :=
    mul_sum _ _ _
  have ht (U : Ω) : H U * (∑ i, torque i n U) = ∑ i, H U * torque i n U :=
    mul_sum _ _ _
  simp_rw [hmul,ht]
  have hχ := continuous_charPlaq G su2FundRep
  rw [ymExpect4D_sum hχ t univ (fun i U ↦ H U * torque i n U) ha,
    ymExpect4D_sum hχ t univ (fun i U ↦ H U * ∑ j, polarized i j n U) hb,mul_sum]
  exact sum_congr rfl fun i _ ↦ mean_torque i n t hc he

theorem mean_correction (n : ℕ) (t : ℝ) :
    E t N (correction n) = E t N (residual n) + (1/4:ℝ) * E t N (work n) := by
  have hh := spin_force (N := N) n t (H := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp only [one_mul] at hh
  have he : correction (N := N) n = fun U ↦ residual n U + (1/2:ℝ) * angular n U :=
    funext (correction_split n)
  have hc : Continuous (fun U : Ω ↦ (1/2:ℝ) * angular n U) :=
    continuous_const.mul (angular_cont n)
  rw [he,ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N (residual_cont n) hc,
    ymExpect4D_const_mul,hh]
  ring

end
end Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D
