/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D

/-!
# Cancellation between opposite orientations in the Wilson heat derivative

Move both link insertions into one fixed Pauli basis. The terms
with an undifferentiated field then multiply the alternating
second difference of the Green matrix. Commute one difference
across the heat steps. Every remaining term contains an actual
plaquette or a first difference of the magnetic field.
-/

namespace Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D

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
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D hiding nonlinear comm
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (basis_length tangent_length Test one divAt)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (identity primitive)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)

open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (size size_nn)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
  (even_overlap primitive_pair)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (decreasing green_pos)
open Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D
  (mean_principal localized)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D
  (log_square_wilson)
open Aperanton.SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D
  (action_estimate powers)
open Aperanton.Peristrophe (ymExpect4D_sum)
open Aperanton.Klitys (plaqSum)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (even_lower)
open Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D (kernel_bound)
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D (kernel_symm)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
  (size_plus size_scale down_size changeSum change_succ peel testTrace trace_add)
open Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D
  (in_basis)
open Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D renaming comm → qcomm
open Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D
  (symmetric differentiated spike_bound)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D (fall_green)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D
  (walk_formula)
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

def spin (X : Y) : Module.End ℝ Y where
  toFun A x := qcomm (A x) (X x)
  map_add' A B := by
    funext x
    simp only [qcomm,Pi.add_apply,add_mul,mul_add]
    abel
  map_smul' c A := by
    funext x
    simp only [qcomm,Pi.smul_apply,RingHom.id_apply,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem spin_at (X A : Y) (x : Λ) : spin X A x = qcomm (A x) (X x) := rfl

theorem spin_neg (X : Y) : spin (-X) = -spin X := by
  ext A x : 2
  simp only [spin_at,qcomm,Pi.neg_apply,LinearMap.neg_apply,mul_neg,neg_mul]
  abel

def drift (U : Ω) (j : Fin 4) (X : Y) :=
  spin (rise U j X) - (fall U j).comp (spin X)

theorem drift_neg (U : Ω) (j : Fin 4) (X : Y) : drift U j (-X) = -drift U j X := by
  rw [drift,map_neg,spin_neg,spin_neg,LinearMap.comp_neg,drift,neg_sub_neg,neg_sub]

theorem insertion_drift (U : Ω) (j : Fin 4) (x : Λ) (a : Fin 3) (X : Y) :
    insertion j x 0 a U X = (1/16 : ℝ) • drift U j X (vector j x a U) := by
  funext y
  rw [insertion,LinearMap.smul_apply,Pi.smul_apply,changePart,LinearMap.add_apply,
    Pi.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,changeDown,comm_val,
    down,comm_val,changeUp,comm_val,comm_val,neg_div,neg_smul,← smul_neg,Pi.smul_apply]
  congr 1
  simp only [changeBack,back_dot]
  simp only [link_dot,back,up,comm_val,drift,LinearMap.sub_apply,Pi.sub_apply,
    LinearMap.comp_apply,spin_at,rise_apply,fall_apply,advance_at,retreat_at,
    qcomm,rotate_val,← sub_eq_add_neg,add_zero,add_sub_cancel_right,sub_add_cancel,
    neg_mul,mul_neg,mul_sub,sub_mul,mul_assoc,inv_inv,
    mul_inv_cancel_left₀ (u_ne _ _ _),mul_inv_cancel₀ (u_ne _ _ _),mul_one]
  abel

variable [∀ i, NeZero (N i)]

def term (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :=
  ∑ z : Index N, pairing (resolver U p (rise U i (pauli z))) (drift U j X (pauli z))

theorem term_neg (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :
    term U i j p (-X) = -term U i j p X := by
  simp only [term,drift_neg,LinearMap.neg_apply,pairing,Pi.neg_apply,inner_neg_right,
    sum_neg_distrib]

theorem fixed_basis (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :
    16 * testTrace U i j (fun x a ↦ resolver U p (insertion j x 0 a U X)) =
      term U i j p X := by
  have he := (in_basis U i p (drift U j X) (fun y ↦ U (y,j))).trans
    (in_basis U i p (drift U j X) (fun _ ↦ 1)).symm
  unfold term
  simp_rw [← kernel_symm]
  rw [show (∑ z : Index N, pairing (rise U i (pauli z))
    (resolver U p (drift U j X (pauli z)))) = _ from he.symm]
  simp only [testTrace,insertion_drift,map_smul,pairing_smul,Fintype.sum_prod_type,vec,vector,
    ← mul_sum]
  ring

def alternating (U : Ω) (i j : Fin 4) (p : ℕ) (v : Y) :=
  rise U j (resolver U p (rise U i v)) - rise U i (resolver U p (rise U j v))

def gradientTerm (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :=
  ∑ z : Index N, pairing (resolver U p (rise U i (pauli z))) (spin (rise U j X) (pauli z))

def curlTerm (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :=
  ∑ z : Index N, pairing (alternating U i j p (pauli z)) (spin X (pauli z))

def difference (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :=
  gradientTerm U i j p X - gradientTerm U j i p X - curlTerm U i j p X

theorem term_sub (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :
    term U i j p X - term U j i p X = difference U i j p X := by
  have pairing_sub_left (A B C : Y) : pairing (A - B) C = pairing A C - pairing B C := by
    simp only [pairing,Pi.sub_apply,inner_sub_left,sum_sub_distrib]
  simp only [term,drift,LinearMap.sub_apply,LinearMap.comp_apply,pairing_sub_right,
    ← rise_dual,difference,gradientTerm,curlTerm,alternating,pairing_sub_left,
    sum_sub_distrib]
  ring

theorem paired (U : Ω) (i j : Fin 4) (p : ℕ) (X : Y) :
    16 * (testTrace U i j (fun x a ↦ changeSum j x a U X p) +
      testTrace U j i (fun x a ↦ changeSum i x a U (-X) p)) =
      ∑ s ∈ range p, difference U i j (p-1-s) (evolve U 0 s X) := by
  induction p generalizing X with
  | zero => simp [testTrace,changeSum,pairing]
  | succ p ih =>
    simp_rw [change_succ,map_neg (heatStep U 0) X]
    rw [trace_add,trace_add,add_add_add_comm,mul_add,ih,mul_add,
      fixed_basis,fixed_basis,term_neg,← sub_eq_add_neg,term_sub,
      sum_range_succ',evolve_zero]
    simp only [peel,Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_sub,Nat.add_comm]

theorem walk_pair (U : Ω) (i j : Fin 4) (n : ℕ) :
    16 * (walkCorrection i j n U + walkCorrection j i n U) =
      ∑ s ∈ range n, difference U i j (n-1-s) (evolve U 0 s (magnetic U i j)) := by
  have he := paired U i j n (magnetic U i j)
  rw [← magnetic_anti U j i] at he
  exact he

def bendSquare (U : Ω) (i j : Fin 4) (Z : Y) :=
  rise U i (rise U j Z) - rise U j (rise U i Z)

def stepError (U : Ω) (i : Fin 4) (Z : Y) :=
  rise U i (heatStep U 0 Z) - heatStep U 0 (rise U i Z)

def sourceAt (U : Ω) (i j : Fin 4) (p : ℕ) (v : Y) :=
  (1/16:ℝ) • bendSquare U j i v + stepError U j (resolver U p (rise U i v)) -
    stepError U i (resolver U p (rise U j v))

omit [∀ i, NeZero (N i)] in
theorem green_step (U : Ω) (p : ℕ) (Z : Y) :
    resolver U (p+1) Z = (1/16 : ℝ) • Z + heatStep U 0 (resolver U p Z) := by
  rw [resolver_val,resolver_val,primitive,primitive,sum_range_succ',map_smul,map_sum]
  simp only [evolve_zero,evolve_succ,smul_add,add_comm]

omit [∀ i, NeZero (N i)] in
theorem alternating_step (U : Ω) (i j : Fin 4) (p : ℕ) (v : Y) :
    alternating U i j (p+1) v =
      heatStep U 0 (alternating U i j p v) + sourceAt U i j p v := by
  simp only [alternating,green_step,sourceAt,bendSquare,stepError,map_add,map_sub,
    map_smul,smul_sub]
  abel

omit [∀ i, NeZero (N i)] in
theorem alternating_sum (U : Ω) (i j : Fin 4) (p : ℕ) (v : Y) :
    alternating U i j p v =
      ∑ r ∈ range p, evolve U 0 r (sourceAt U i j (p-1-r) v) := by
  induction p with
  | zero => simp [alternating,resolver_val,primitive]
  | succ p ih =>
    rw [alternating_step,ih,map_sum,sum_range_succ']
    simp only [evolve_succ,evolve_zero,Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_sub,
      Nat.add_comm]

omit [∀ i, NeZero (N i)] in
theorem square_size (U : Ω) (i j : Fin 4) (Z : Y) (x : Λ) :
    ‖bendSquare U i j Z x‖ ≤ 2 * ‖face U i j x‖ * ‖Z (x+unitStep j+unitStep i)‖ := by
  have he : bendSquare U i j Z =
      advance U i (advance U j Z) - advance U j (advance U i Z) := by
    simp only [bendSquare,rise_apply,map_sub]
    abel
  rw [he,Pi.sub_apply,two_squares]
  refine (rotate_cost (square_unit _ _ _ _) _).trans_eq ?_
  rw [loss_norm,advance_at,rotate_unit (length_u _ _ _),advance_at,
    rotate_unit (length_u _ _ _)]

omit [∀ i, NeZero (N i)] in
theorem skew_size (U : Ω) (i j : Fin 4) (Z : Y) (x : Λ) :
    ‖skew U i j Z x‖ ≤ 2 * ‖face U j i (x-unitStep i)‖ *
      ‖Z (x-unitStep i+unitStep j)‖ := by
  rw [skew_formula,advance_retreat,retreat_at,
    rotate_unit (show ‖(u U i (x-unitStep i))⁻¹‖ = 1 by rw [norm_inv,length_u,inv_one]),
    Pi.sub_apply]
  have he := two_squares U j i (retreat U i Z) (x-unitStep i)
  rw [advance_retreat] at he
  rw [he]
  refine (rotate_cost (square_unit _ _ _ _) _).trans_eq ?_
  rw [loss_norm,advance_at,rotate_unit (length_u _ _ _),advance_at,
    rotate_unit (length_u _ _ _),retreat_at,
    rotate_unit (show ‖(u U i (x-unitStep i+unitStep i+unitStep j-unitStep i))⁻¹‖ = 1 by
      rw [norm_inv,length_u,inv_one]),
    add_right_comm (x-unitStep i) (unitStep i),add_sub_cancel_right]

omit [∀ i, NeZero (N i)] in
theorem step_error_formula (U : Ω) (j : Fin 4) (Z : Y) :
    stepError U j Z = (1/16:ℝ) • ∑ a, (bendSquare U j a Z - skew U a j Z) := by
  have walk (X : Y) : heatStep U 0 X = (1/2:ℝ) • X +
      (1/16:ℝ) • ∑ a, (advance U a X + retreat U a X) := by
    funext x
    simp only [walk_formula,Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
  have he (a : Fin 4) : rise U j (advance U a Z + retreat U a Z) -
      (advance U a (rise U j Z) + retreat U a (rise U j Z)) =
      bendSquare U j a Z - skew U a j Z := by
    simp only [bendSquare,skew,rise_apply,fall_apply,map_add,map_sub]
    abel
  rw [stepError,walk,walk,map_add,map_smul,map_smul,map_sum,add_sub_add_left_eq_sub,
    ← smul_sub,← sum_sub_distrib]
  simp_rw [he]

def Rows (A : Index N → Y) := ∀ x, ∑ z, ‖A z x‖ ^ 2 ≤ 2523

theorem read_pauli (x : Λ) (X : Y) (hx : Traceless X) :
    ‖X x‖ ^ 2 = ∑ a, pairing (pauli (x,a)) X ^ 2 := by
  have he := congrArg (fun v : ℍ ↦ D v (X x))
    (expand_rotated (quat_unit (1:G)) (hx x))
  simp only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  simpa only [pauli,vec,unitVector,spike_pair,sq] using he.symm

theorem pauli_rows : Rows (pauli (N := N)) := by
  intro x
  have he (z : Index N) : ‖pauli z x‖ ^ 2 ≤ if x = z.1 then 1 else (0:ℝ) := by
    simp only [pauli,vec,unitVector,spike]
    split
    · rw [rotate_unit (quat_unit _),basis_length,one_pow]
    · simp
  refine (sum_le_sum fun z _ ↦ he z).trans ?_
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  norm_num [sum_const]

omit [∀ i, NeZero (N i)] in
theorem pauli_pure (z : Index N) : Traceless (pauli z) := vector_pure (fun _ ↦ 1) z.1 z.2

set_option maxHeartbeats 540000 in
-- Expand the two finite Pauli sums and commute the two adjoints in this one proof.
theorem green_rows (U : Ω) (i : Fin 4) {p k : ℕ}
    (hk : ∀ i, 2 ^ k ≤ N i) (hp : p ≤ 16 * 4 ^ k) :
    Rows (fun z ↦ resolver U p (rise U i (pauli z))) := by
  intro x
  have he (z : Index N) : ‖resolver U p (rise U i (pauli z)) x‖ ^ 2 =
      ∑ a, pairing (pauli z) (fall U i (resolver U p (pauli (x,a)))) ^ 2 := by
    rw [read_pauli x _ (pure_resolver U p (pure_rise U i (pauli_pure z)))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [kernel_symm,pairing_symm,rise_dual]
  simp_rw [he]
  rw [sum_comm]
  have ha (a : Fin 3) : ∑ z, pairing (pauli z)
      (fall U i (resolver U p (pauli (x,a)))) ^ 2 ≤ 841 := by
    let X := fall U i (resolver U p (pauli (x,a)))
    have hx : Traceless X := pure_fall U i (pure_resolver U p (pauli_pure (x,a)))
    have hq := pairing_expand (fun _ ↦ 1) hx X
    rw [identity] at hq
    change ∑ z : Index N, pairing (vec (fun _ ↦ 1) z) X ^ 2 ≤ 841
    simp only [sq,← hq]
    refine (fall_green U (pauli (x,a)) p i).trans ?_
    unfold pauli vec unitVector
    refine spike_bound U x _ ?_ hk hp
    rw [rotate_unit (quat_unit _),basis_length]
  refine (sum_le_sum fun a _ ↦ ha a).trans ?_
  norm_num [sum_const]

def squareMass (A : Index N → Y) := ∑ z, mass (A z)

def testRows (A B : Index N → Y) := ∑ z, pairing (A z) (B z)

theorem row_cauchy (A B : Index N → Y) :
    |testRows A B| ≤ Real.sqrt (squareMass A) * Real.sqrt (squareMass B) := by
  have he (z : Index N) : |pairing (A z) (B z)| ≤
      Real.sqrt (mass (A z)) * Real.sqrt (mass (B z)) := by
    rw [← Real.sqrt_mul (mass_nn _),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (cauchy _ _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ ↦ he z)).trans ?_)
  have hs := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun z ↦ Real.sqrt (mass (A z))) (fun z ↦ Real.sqrt (mass (B z)))
  simpa only [Real.sq_sqrt (mass_nn _),squareMass] using hs

theorem square_price {A : Index N → Y} (ha : Rows A) (f : Λ → ℝ)
    (g : Λ → Λ) {B : Index N → Y}
    (h : ∀ z x, ‖B z x‖ ≤ 2 * f x * ‖A z (g x)‖) :
    squareMass B ≤ 10092 * ∑ x, f x ^ 2 := by
  rw [squareMass]
  simp only [mass]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  refine (sum_le_sum fun z _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h z x) 2).trans ?_
  simp only [mul_pow,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (ha (g x)) (by positivity)).trans_eq ?_
  ring

def Budget (U : Ω) (L : ℝ) :=
  ∀ i j, ∑ x, lossAt U i j x ≤ L ^ 2

theorem one_square (U : Ω) (i j : Fin 4) {A : Index N → Y} (ha : Rows A)
    {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L) (B : Index N → Y) :
    |testRows (fun z ↦ bendSquare U i j (A z)) B| ≤ 101 * L * Real.sqrt (squareMass B) := by
  refine (row_cauchy _ B).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(square_price ha (fun x ↦ ‖face U i j x‖)
    (fun x ↦ x+unitStep j+unitStep i) (fun z x ↦ square_size _ _ _ _ _)).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hb i j) (by norm_num : (0:ℝ) ≤ 10092)).trans ?_
  nlinarith only [sq_nonneg L]

theorem reverse_square (U : Ω) (i j : Fin 4) {A : Index N → Y} (ha : Rows A)
    {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L) (B : Index N → Y) :
    |testRows (fun z ↦ skew U i j (A z)) B| ≤ 101 * L * Real.sqrt (squareMass B) := by
  refine (row_cauchy _ B).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(square_price ha (fun x ↦ ‖face U j i (x-unitStep i)‖)
    (fun x ↦ x-unitStep i+unitStep j) (fun z x ↦ skew_size _ _ _ _ _)).trans ?_⟩
  have he := sum_add_right_eq (lossAt U j i) (-unitStep i)
  simp only [← sub_eq_add_neg,lossAt] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hb j i) (by norm_num : (0:ℝ) ≤ 10092)).trans ?_
  nlinarith only [sq_nonneg L]

theorem test_add (A C B : Index N → Y) :
    testRows (fun z ↦ A z + C z) B = testRows A B + testRows C B := by
  simp only [testRows,pairing,Pi.add_apply,inner_add_left,sum_add_distrib]

theorem test_sub (A C B : Index N → Y) :
    testRows (fun z ↦ A z - C z) B = testRows A B - testRows C B := by
  simp only [testRows,pairing,Pi.sub_apply,inner_sub_left,sum_sub_distrib]

theorem test_scale (A B : Index N → Y) (c : ℝ) :
    testRows (fun z ↦ c • A z) B = c * testRows A B := by
  simp only [testRows,pairing,Pi.smul_apply,real_inner_smul_left,mul_sum]

theorem test_sum {ι : Type} (s : Finset ι) (A : ι → Index N → Y) (B : Index N → Y) :
    testRows (fun z ↦ ∑ a ∈ s, A a z) B = ∑ a ∈ s, testRows (A a) B := by
  unfold testRows
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [pairing_symm,pairing_sum]
  exact sum_congr rfl fun a _ ↦ pairing_symm _ _

theorem step_price (U : Ω) (j : Fin 4) {A : Index N → Y} (ha : Rows A)
    {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L) (B : Index N → Y) :
    |testRows (fun z ↦ stepError U j (A z)) B| ≤ 51 * L * Real.sqrt (squareMass B) := by
  simp_rw [step_error_formula]
  rw [test_scale,test_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1 / 16)]
  have h (a : Fin 4) :
      |testRows (fun z ↦ bendSquare U j a (A z) - skew U a j (A z)) B| ≤
        202 * L * Real.sqrt (squareMass B) := by
    rw [test_sub]
    refine (abs_sub _ _).trans ((add_le_add (one_square U j a ha hl hb B)
      (reverse_square U a j ha hl hb B)).trans_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ h a)) (by norm_num :
      (0:ℝ) ≤ 1/16)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [mul_nonneg hl (Real.sqrt_nonneg (squareMass B))]

theorem source_price (U : Ω) (i j : Fin 4) {p k : ℕ}
    (hk : ∀ r, 2 ^ k ≤ N r) (hp : p ≤ 16 * 4 ^ k)
    {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L) (B : Index N → Y) :
    |testRows (fun z ↦ sourceAt U i j p (pauli z)) B| ≤
      109 * L * Real.sqrt (squareMass B) := by
  unfold sourceAt
  rw [test_sub,test_add,test_scale]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _)
    (step_price U i (green_rows U j hk hp) hl hb B)).trans ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
  linarith only [one_square U j i pauli_rows hl hb B,
    step_price U j (green_rows U i hk hp) hl hb B,
    mul_nonneg hl (Real.sqrt_nonneg (squareMass B))]

def Spreads (U : Ω) (p : ℕ) (q : ℕ → ℝ) :=
  ∀ r < p, 0 ≤ q r ∧ ∀ (x : Λ) (v : ℍ), mass (evolve U 0 r (spike x v)) ≤
    (q r) ^ 2 * ‖v‖ ^ 2

omit [∀ i, NeZero (N i)] in
theorem spin_pauli (X : Y) (z : Index N) :
    spin X (pauli z) = spike z.1 (qcomm (pauli z z.1) (X z.1)) := by
  funext x
  rw [spin_at]
  by_cases h : x = z.1
  · rw [h,spike_at]
  simp only [qcomm,pauli,vec,unitVector,spike,ite_eq_right h,mul_zero,zero_mul,sub_zero]

omit [∀ i, NeZero (N i)] in
theorem spin_size (X : Y) (z : Index N) :
    ‖qcomm (pauli z z.1) (X z.1)‖ ≤ 2 * ‖X z.1‖ := by
  unfold qcomm
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,pauli,vec,unitVector,spike_at,rotate_unit (quat_unit _),
    basis_length,one_mul,mul_one,two_mul]

theorem spin_price (U : Ω) {q : ℕ → ℝ} {p r : ℕ} (hq : Spreads U p q)
    (hr : r < p) (X : Y) :
    Real.sqrt (squareMass (fun z ↦ evolve U 0 r (spin X (pauli z)))) ≤
      4 * q r * Real.sqrt (mass X) := by
  obtain ⟨hn,hd⟩ := hq r hr
  have he (z : Index N) : mass (evolve U 0 r (spin X (pauli z))) ≤
      (q r) ^ 2 * (2 * ‖X z.1‖)^2 := by
    rw [spin_pauli]
    exact (hd _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (spin_size X z) 2) (sq_nonneg _))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(sum_le_sum fun z _ ↦ he z).trans ?_⟩
  rw [mul_pow,Real.sq_sqrt (mass_nn _),Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  simp only [mul_pow,← mul_sum]
  have ht := mul_nonneg (sq_nonneg (q r)) (mass_nn X)
  unfold mass at ht ⊢
  linarith only [ht]

theorem curl_price (U : Ω) (i j : Fin 4) {p k : ℕ} (hk : ∀ r, 2 ^ k ≤ N r)
    (hp : p ≤ 16 * 4 ^ k) {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L)
    {q : ℕ → ℝ} (hq : Spreads U p q) (X : Y) :
    |curlTerm U i j p X| ≤
      436 * L * Real.sqrt (mass X) * ∑ r ∈ range p, q r := by
  have he (z : Index N) : pairing (alternating U i j p (pauli z)) (spin X (pauli z)) =
      ∑ r ∈ range p, pairing (sourceAt U i j (p-1-r) (pauli z))
        (evolve U 0 r (spin X (pauli z))) := by
    rw [alternating_sum,pairing_symm,pairing_sum]
    exact sum_congr rfl fun r _ ↦ by rw [evolve_symm,pairing_symm]
  simp only [curlTerm,he]
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)
  refine (source_price U i j hk (show p-1-r ≤ 16 * 4 ^ k by omega) hl hb
    (fun z ↦ evolve U 0 r (spin X (pauli z)))).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (spin_price U hq (mem_range.mp hr) X) (by positivity : 0 ≤ 109 * L)).trans_eq ?_
  ring

theorem gradient_price (U : Ω) (i j : Fin 4) {p k : ℕ} (hk : ∀ r, 2 ^ k ≤ N r)
    (hp : p ≤ 16 * 4 ^ k) (X : Y) :
    |gradientTerm U i j p X| ≤ 174 * size (rise U j X) := by
  let Z := rise U j X
  have h (z : Index N) :
      |pairing (resolver U p (rise U i (pauli z))) (spin Z (pauli z))| ≤
        58 * ‖Z z.1‖ := by
    rw [spin_pauli,pairing_symm,spike_pair]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (spin_size Z z) (differentiated U i (pauli z)
      (vector_mass (fun _ ↦ 1) z.1 z.2).le hk hp z.1) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ ↦ h z).trans_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [← mul_sum,← mul_sum,size]
  unfold Z
  ring

theorem difference_price (U : Ω) (i j : Fin 4) {p k : ℕ} (hk : ∀ r, 2 ^ k ≤ N r)
    (hp : p ≤ 16 * 4 ^ k) {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L)
    {q : ℕ → ℝ} (hq : Spreads U p q) (X : Y) :
    |difference U i j p X| ≤ 174 * (size (rise U i X) + size (rise U j X)) +
      436 * L * Real.sqrt (mass X) * ∑ r ∈ range p, q r := by
  unfold difference
  refine (abs_sub _ _).trans (add_le_add ?_ (curl_price U i j hk hp hl hb hq X))
  rw [add_comm (size _),mul_add]
  exact (abs_sub _ _).trans (add_le_add
    (gradient_price U i j hk hp X) (gradient_price U j i hk hp X))

open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (Index3 block shift block_injective block_card overlap shift_cost spike_size mass_le)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (Axes axes_of nat_eq)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (incSq)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unit_val)

def box (m : ℕ) := range m ×ˢ block m

def offset (A : Axes) (v : ℕ × Index3) : Λ :=
  v.1 • unitStep A.r + shift A v.2

theorem box_size (A : Axes) {m : ℕ} (hm : ∀ i, m ≤ N i) (X : Y) (x : Λ) :
    (∑ v ∈ box m, ‖X (x + offset A v)‖) ≤ size X := by
  have h (v : ℕ × Index3) : offset (N := N) A v A.r = (v.1 : ZMod (N A.r)) := by
    simp [offset,shift,unit_val,A.ra,A.rb,A.rc,nsmul_eq_mul]
  have hj : Set.InjOn (fun v ↦ x + offset A v) (↑(box m)) := by
    intro v hv w hw he
    obtain ⟨hv₁,hv₂⟩ := mem_product.mp hv
    obtain ⟨hw₁,hw₂⟩ := mem_product.mp hw
    have hh := congrFun (add_left_cancel he) A.r
    rw [h,h] at hh
    have hr := nat_eq (hm _) (mem_range.mp hv₁) (mem_range.mp hw₁) hh
    simp only [offset,hr,← add_assoc] at he
    exact Prod.ext hr (block_injective hm A _ hv₂ hw₂ he)
  rw [← sum_image (f := fun y ↦ ‖X y‖) hj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ norm_nonneg _)

theorem box_move (U : Ω) (A : Axes) (X : Y) {m : ℕ} {v : ℕ × Index3} (hv : v ∈ box m) :
    incSq (fun x ↦ ‖X x‖) (offset A v) ≤ 22 * (m : ℝ)^2 * energy U 0 X := by
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  let b : Λ := v.1 • unitStep A.r
  let g (x : Λ) := ‖X x‖
  have h (x : Λ) : (g (x + offset A v) - g x)^2 ≤
      2 * (g (x+b+shift A v.2) - g (x+b))^2 + 2 * (g (x+b) - g x)^2 := by
    rw [show x + offset A v = x+b+shift A v.2 by rw [add_assoc]; rfl]
    linarith only [sq_nonneg (g (x+b+shift A v.2) - 2 * g (x+b) + g x)]
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,
    sum_add_right_eq (fun y ↦ (g (y+shift A v.2) - g y)^2) b]
  have h₁ := (shift_cost U A 0 X hb).trans (mul_le_mul_of_nonneg_left
    (transverse_le U 0 A.r X) (by positivity))
  have h₂ : incSq g b ≤ (m : ℝ)^2 * energy U 0 X :=
    (inc_le U 0 A.ra.symm X (mem_range.mp ha).le).trans
      (mul_le_mul_of_nonneg_left (transverse_le U 0 A.a X) (by positivity))
  unfold incSq at h₁ h₂
  unfold g at h₂ ⊢
  linarith only [h₁,h₂]

theorem nash4 (U : Ω) (X : Y) {m : ℕ} (hp : 0 < m) (hm : ∀ i, m ≤ N i) :
    mass X ≤ size X ^ 2 / (m : ℝ)^4 + 11 * (m : ℝ)^2 * energy U 0 X := by
  obtain ⟨A,_⟩ := axes_of 0
  have h (v : ℕ × Index3) (hv : v ∈ box m) :
      mass X - 11 * (m : ℝ)^2 * energy U 0 X ≤ ∑ x, ‖X x‖ * ‖X (x+offset A v)‖ := by
    linarith only [overlap X (offset A v),box_move U A X hv]
  have ho : (∑ v ∈ box m, ∑ x, ‖X x‖ * ‖X (x + offset A v)‖) ≤ size X ^ 2 := by
    rw [sum_comm,sq]
    conv_rhs => lhs; unfold size
    rw [sum_mul]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (box_size A hm X x) (norm_nonneg _)
  have he := (sum_le_sum h).trans ho
  have hc : (box m).card = m ^ 4 := by
    rw [box,card_product,card_range,block_card]
    ring
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow,mul_comm] at he
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity)).mpr he)

theorem step_size (U : Ω) (X : Y) : size (heatStep U 0 X) ≤ size X := by
  have h (x : Λ) : ‖heatStep U 0 X x‖ ≤ (1/2 : ℝ) * ‖X x‖ +
      (1/16 : ℝ) * ∑ i, (‖X (x + unitStep i)‖ + ‖X (x - unitStep i)‖) := by
    rw [walk_formula]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/2),abs_of_pos (by norm_num : (0 : ℝ) < 1/16)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
      (by norm_num))
    refine sum_le_sum fun i _ ↦ ?_
    refine (norm_add_le _ _).trans_eq ?_
    rw [advance_at,rotate_unit (length_u _ _ _),retreat_at,
      rotate_unit (show ‖(u U i (x-unitStep i))⁻¹‖ = 1 by rw [norm_inv,length_u,inv_one])]
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm]
  have hs (i : Fin 4) : ∑ x, (‖X (x + unitStep i)‖ + ‖X (x - unitStep i)‖) =
      size X + size X := by
    rw [sum_add_distrib,sum_add_right_eq (fun y ↦ ‖X y‖) (unitStep i),
      shift_left (fun y ↦ ‖X y‖) (unitStep i)]
    rfl
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold size
  exact le_of_eq (by ring)

theorem evolve_size (U : Ω) (n : ℕ) (X : Y) : size (evolve U 0 n X) ≤ size X := by
  induction n with
  | zero => rw [evolve_zero]
  | succ n ih =>
    rw [evolve_succ]
    exact (step_size _ _).trans ih

theorem smoothed (U : Ω) (X : Y) {m : ℕ}
    (hp : 0 < m) (hm : ∀ i, m ≤ N i) (n : ℕ) :
    (n : ℝ) * (mass (evolve U 0 n X) - size X ^ 2 / (m : ℝ) ^ 4) ≤
      176 * (m : ℝ)^2 * (mass X - mass (evolve U 0 n X)) := by
  induction n with
  | zero => simp [evolve_zero]
  | succ n ih =>
    let Z := evolve U 0 n X
    have hn := nash4 U Z hp hm
    have hd := dissipation4 U 0 Z
    have hs : size Z ^ 2 / (m : ℝ) ^ 4 ≤ size X ^ 2 / (m : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (size_nn Z) (evolve_size U n X) 2)
        (by positivity)
    have hl : mass (heatStep U 0 Z) ≤ mass Z := by
      linarith only [hd,energy_nn U 0 Z]
    rw [Nat.cast_succ,evolve_succ]
    change (n + 1 : ℝ) * (mass (heatStep U 0 Z) - size X ^ 2 / (m : ℝ) ^ 4) ≤
      176 * (m : ℝ)^2 * (mass X - mass (heatStep U 0 Z))
    change (n : ℝ) * (mass Z - _) ≤ 176 * (m : ℝ)^2 * (mass X - mass Z) at ih
    linarith only [ih,hn,hs,hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hd (sq_nonneg (m : ℝ))]

def waitTime (m : ℕ) := 8192 * m ^ 2

theorem from_double (U : Ω) (X : Y) {m : ℕ}
    (hp : 0 < m) (hm : ∀ i, 2 * m ≤ N i)
    (h : mass (evolve U 0 (waitTime m) X) ≤ 2 * size X ^ 2 / (m : ℝ) ^ 4) :
    mass (evolve U 0 (waitTime (2*m)) X) ≤ 2 * size X ^ 2 / (↑(2*m) : ℝ) ^ 4 := by
  let Z := evolve U 0 (waitTime m) X
  rw [show waitTime (2*m) = 24576*m^2 + waitTime m by unfold waitTime; ring,evolve_add]
  let W := evolve U 0 (24576*m^2) Z
  have ht := smoothed U Z (by omega) hm (24576*m^2)
  push_cast at ht ⊢
  have hu : size Z^2 ≤ size X ^ 2 := pow_le_pow_left₀ (size_nn Z) (evolve_size U _ X) _
  change mass Z ≤ _ at h
  change mass W ≤ _
  have hz : 0 < (m : ℝ) := by positivity
  field_simp at ht h ⊢
  unfold W
  linarith only [h,ht,hu,mul_nonneg (mass_nn W) (pow_nonneg hz.le 4),sq_nonneg (size X)]

theorem later (U : Ω) (X : Y) {n m : ℕ} (hn : n ≤ m) :
    mass (evolve U 0 m X) ≤ mass (evolve U 0 n X) := by
  rw [← even_overlap,← even_overlap]
  exact decreasing U X (Nat.add_le_add hn hn)

theorem dyadic_nash (U : Ω) (X : Y) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i)
    {n : ℕ} (hn : waitTime (2 ^ k) ≤ n) :
    mass (evolve U 0 n X) ≤ 2 * size X ^ 2 / ((2:ℝ)^k)^4 := by
  refine (later U X hn).trans ?_
  clear hn
  induction k with
  | zero =>
    have h := later U X (Nat.zero_le (waitTime (2 ^ 0)))
    rw [evolve_zero] at h
    rw [pow_zero (2:ℝ),one_pow,div_one]
    linarith only [h,mass_le X,sq_nonneg (size X)]
  | succ k ih =>
    simp only [pow_succ' (2:ℕ),pow_succ' (2:ℝ)] at hk ⊢
    have hl (i : Fin 4) : 2 ^ k ≤ N i := by have := hk i; omega
    have he := from_double U X (by positivity) hk
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ih hl)
    push_cast at he
    exact he

theorem spreads_mono {U : Ω} {q : ℕ → ℝ} {p n : ℕ} (hq : Spreads U n q) (hp : p ≤ n) :
    Spreads U p q ∧ ∑ r ∈ range p, q r ≤ ∑ r ∈ range n, q r := by
  refine ⟨fun r hr ↦ hq r (hr.trans_le hp),?_⟩
  exact sum_le_sum_of_subset_of_nonneg (range_mono hp)
    (fun r hr _ ↦ (hq r (mem_range.mp hr)).1)

theorem spreads_nash (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) :
    ∃ q, Spreads U (waitTime (2 ^ k)) q ∧
      ∑ r ∈ range (waitTime (2 ^ k)), q r ≤ 8192 + 49152 * (k : ℝ) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 1,fun r _ ↦ ⟨zero_le_one,fun x v ↦ ?_⟩,?_⟩
    · have hl := later U (spike x v) (Nat.zero_le r)
      rw [evolve_zero] at hl
      rw [one_pow,one_mul,← spike_size x v]
      exact hl.trans (mass_le _)
    · rw [sum_const,card_range,nsmul_eq_mul]
      norm_num [waitTime]
  | succ k ih =>
    have hl (i : Fin 4) : 2 ^ k ≤ N i :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)).trans (hk i)
    obtain ⟨q,hq,hs⟩ := ih hl
    let w := waitTime (2 ^ k)
    let c : ℝ := 2 / ((2:ℝ)^k)^2
    let f (r : ℕ) := if r < w then q r else c
    have hw : waitTime (2 ^ (k+1)) = w + 24576 * (2 ^ k) ^ 2 := by
      unfold w waitTime
      rw [pow_succ]
      ring
    refine ⟨f,?_,?_⟩
    · intro r _
      by_cases hr : r < w
      · simpa only [f,ite_eq_left hr] using hq r hr
      simp only [f,ite_eq_right hr]
      refine ⟨by unfold c; positivity,fun x v ↦ ?_⟩
      have he := dyadic_nash U (spike x v) hl (le_of_not_gt hr)
      rw [spike_size] at he
      refine he.trans ?_
      unfold c
      field_simp
      nlinarith only [sq_nonneg ‖v‖]
    · rw [hw,sum_range_add]
      have he : ∑ r ∈ range w, f r = ∑ r ∈ range w, q r :=
        sum_congr rfl fun r hr ↦ ite_eq_left (mem_range.mp hr)
      have hf (r : ℕ) : f (w+r) = c := ite_eq_right (by omega)
      rw [he]
      simp only [hf,sum_const,card_range,nsmul_eq_mul]
      push_cast
      have hc : 24576 * ((2:ℝ)^k)^2 * c = 49152 := by unfold c; field_simp; norm_num
      rw [hc]
      unfold w
      linarith only [hs]

theorem spreads_bound (U : Ω) {p k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hp : p ≤ 16 * 4 ^ k) :
    ∃ q, Spreads U p q ∧ ∑ r ∈ range p, q r ≤ 8192 + 49152 * (k : ℝ) := by
  have h : p ≤ waitTime (2 ^ k) := by
    unfold waitTime
    rw [← pow_mul,mul_comm k 2,pow_mul]
    exact hp.trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 8192))
  obtain ⟨q,hq,hs⟩ := spreads_nash U hk
  exact ⟨q,(spreads_mono hq h).1,(spreads_mono hq h).2.trans hs⟩

open Aperanton.SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D (rise_mass)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D (fall_cost)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D (size_sq)

theorem gradient_size (U : Ω) (i : Fin 4) (X : Y) :
    size (rise U i X) ≤ Real.sqrt V * Real.sqrt (energy U 0 X) := by
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq (size_nn (rise U i X))]
  refine Real.sqrt_le_sqrt ((size_sq _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [rise_mass]
  exact fall_cost _ _ _

def gradientPath (U : Ω) (X : Y) (p : ℕ) :=
  ∑ s ∈ range p, Real.sqrt (energy U 0 (evolve U 0 s X))

def fieldPath (U : Ω) (X : Y) (p : ℕ) :=
  ∑ s ∈ range p, Real.sqrt (mass (evolve U 0 s X))

def factor (k : ℕ) := 28 * (8192 + 49152 * (k : ℝ))

theorem paired_transport (U : Ω) (i j : Fin 4) {n k : ℕ}
    (hk : ∀ r, 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) {L : ℝ} (hl : 0 ≤ L) (hb : Budget U L) :
    |walkCorrection i j n U + walkCorrection j i n U| ≤
      22 * Real.sqrt V * gradientPath U (magnetic U i j) n +
        factor k * L * fieldPath U (magnetic U i j) n := by
  let X := magnetic U i j
  obtain ⟨q,hq,hs⟩ := spreads_bound U hk hn
  have he (s : ℕ) : |difference U i j (n-1-s) (evolve U 0 s X)| ≤
      16 * (22 * Real.sqrt V * Real.sqrt (energy U 0 (evolve U 0 s X)) +
        factor k * L * Real.sqrt (mass (evolve U 0 s X))) := by
    have h₁ := spreads_mono hq (show n-1-s ≤ n by omega)
    refine (difference_price U i j hk (by omega) hl hb h₁.1 _).trans ?_
    have h₂ := mul_le_mul_of_nonneg_left (h₁.2.trans hs)
      (show 0 ≤ 436 * L * Real.sqrt (mass (evolve U 0 s X)) by positivity)
    have h₃ : 0 ≤ (8192 + 49152 * (k:ℝ)) * L * Real.sqrt (mass (evolve U 0 s X)) :=
      by positivity
    unfold factor
    linarith only [gradient_size U i (evolve U 0 s X),gradient_size U j (evolve U 0 s X),h₂,h₃,
      show 0 ≤ Real.sqrt V * Real.sqrt (energy U 0 (evolve U 0 s X)) by positivity]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 16)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 16),← abs_mul,walk_pair]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ ↦ he s).trans_eq ?_)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  rfl

end
end Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D
