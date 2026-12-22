/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D

/-!
# Cancellation of the full contact before averaging over sites

The point projection and the Green map need not commute. Transpose
their product in the contact before cycling the trace. This gives
a diagonal heat kernel at the one selected site. Subtract two
exterior readings, cancel the constant exactly, and control the
two terminal fields uniformly on the entire two-loop range.
-/

namespace Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D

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
local notation "V" => (Fintype.card (Site4D N) : ℝ)

variable [∀ i, NeZero (N i)]

theorem pin_symm (z : Λ) (X Z : Y) : pairing X (pin z Z) = pairing (pin z X) Z := by
  rw [pin_val,pin_val,pairing_symm,spike_pair,spike_pair,real_inner_comm]

theorem kernel_symm (U : Ω) (n : ℕ) (X Z : Y) :
    pairing X (resolver U n Z) = pairing (resolver U n X) Z := by
  rw [pairing_symm _ Z,resolver_val,resolver_val,primitive_pair,primitive_pair]
  refine congrArg _ (sum_congr rfl fun s _ ↦ ?_)
  rw [evolve_symm,pairing_symm]

theorem transpose_axis (z : Λ) (i j : Fin 4) (n : ℕ) (U : Ω) :
    contact z i j n U =
      axisContact U ((pin z).comp (resolver U n)) i (fun x ↦ U (x,j)) := by
  unfold contact axisContact
  refine sum_congr rfl fun d _ ↦ ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,kernel_symm,pin_symm,pairing_symm]

variable (z : Site4D N)

theorem diagonal (f : Index N → Y) :
    ∑ d : Index N, pairing (pauli d) (pin z (f d)) =
      ∑ a, pairing (pauli (z,a)) (f (z,a)) := by
  simp_rw [pin_symm]
  rw [Fintype.sum_prod_type,sum_eq_single z]
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [pin_val]
    simp only [pauli,vec,unitVector,spike_at]
  · intro x _ hx
    refine sum_eq_zero fun a _ ↦ ?_
    simp [pin_val,pauli,vec,unitVector,spike,pairing,Ne.symm hx]
  simp

def returns (n : ℕ) (U : Ω) :=
  ∑ a : Fin 3, pairing (pauli (z,a)) (evolve U 0 n (pauli (z,a)))

theorem principal_at (U : Ω) (n : ℕ) :
    (∑ p : Plane, (contact z p.val.1 p.val.2 n U + contact z p.val.2 p.val.1 n U)) =
      9 - 3 * returns z n U := by
  simp_rw [transpose_axis]
  change principal U ((pin z).comp (resolver U n)) = _
  rw [principal_lap]
  simp only [LinearMap.comp_apply,resolver_lap]
  rw [diagonal z (fun d ↦ pauli d - evolve U 0 n (pauli d))]
  simp_rw [pairing_sub_right,identity]
  rw [sum_sub_distrib,returns]
  have ha (a : Fin 3) : mass (pauli (z,a)) = 1 := vector_mass (fun _ ↦ 1) z a
  simp_rw [ha]
  simp
  ring

theorem returns_cont (n : ℕ) : Continuous (returns z n) := by
  refine continuous_finsetSum _ fun a _ ↦ ?_
  exact pairing_cont (X := fun _ ↦ pauli (z,a))
    (Z := fun U ↦ evolve U 0 n (pauli (z,a))) (fun _ ↦ continuous_const)
    (evolve_cont (X := fun _ ↦ pauli (z,a)) (fun _ ↦ continuous_const) 0 n)

theorem returns_bound (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |returns z (depth j t + depth j t) U| ≤
      3 * (Real.exp (-30 * j) + exception (radius j) t U) := by
  unfold returns
  simp_rw [even_overlap]
  rw [abs_of_nonneg (sum_nonneg (fun _ _ ↦ mass_nn _))]
  have he (a : Fin 3) : Traceless (pauli (z,a)) := vector_pure (fun _ ↦ 1) z a
  refine (sum_le_sum fun a _ ↦ adjoint_all U j ht (he a)).trans_eq ?_
  have ha (a : Fin 3) : mass (pauli (z,a)) = 1 := vector_mass (fun _ ↦ 1) z a
  simp_rw [ha,mul_one]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem even_pair (U : Ω) (X Z : Y) (n : ℕ) :
    pairing X (evolve U 0 (n+n) Z) = pairing (evolve U 0 n X) (evolve U 0 n Z) := by
  rw [evolve_add,evolve_symm]

theorem overlap (U : Ω) (X Z : Y) (n : ℕ) :
    2 * |pairing X (evolve U 0 (n+n) Z)| ≤
      mass (evolve U 0 n X) + mass (evolve U 0 n Z) := by
  rw [even_pair]
  have hx := cauchy (evolve U 0 n X) (evolve U 0 n Z)
  have hz := add_nonneg (mass_nn (evolve U 0 n X)) (mass_nn (evolve U 0 n Z))
  nlinarith only [hx,hz,sq_abs (pairing (evolve U 0 n X) (evolve U 0 n Z)),
    sq_nonneg (mass (evolve U 0 n X) - mass (evolve U 0 n Z))]

theorem pin_mass (X : Y) : mass (pin z X) ≤ mass X := by
  unfold mass
  refine sum_le_sum fun x _ ↦ ?_
  by_cases h : x = z
  · rw [pin_val,h,spike_at]
  rw [pin_val,spike,ite_eq_right h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem boundary_bound (U : Ω) (i l : Fin 4) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |boundary z i l (depth j t + depth j t) U| ≤
      4 * V * (Real.exp (-30 * j) + exception (radius j) t U) := by
  let X := magnetic U i l
  have he : mass X ≤ 4 * V :=
    (sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (magnetic_bound U i l x) 2).trans
      (face_size U i l)
  have hp := add_nonneg (Real.exp_pos (-30 * (j:ℝ))).le (exception_nn (radius j) t U)
  have hx : Traceless X := magnetic_pure _ _ _
  have ha := (adjoint_all U j ht hx).trans (mul_le_mul_of_nonneg_left he hp)
  have hb := (adjoint_all U j ht (pin_pure z hx)).trans
    (mul_le_mul_of_nonneg_left ((pin_mass z X).trans he) hp)
  have hh := (overlap U (pin z X) X (depth j t)).trans (add_le_add hb ha)
  rw [pin_val,spike_pair] at hh
  change |D (X z) (evolve U 0 (depth j t + depth j t) X z)| ≤ _
  linarith only [hh]

def sumLoss (U : Ω) := ∑ p : Plane, lossAt U p.val.1 p.val.2 z

def sumRead (n : ℕ) (t : ℝ) (U : Ω) := ∑ p : Plane, reading z p.val.1 p.val.2 n t U

def fluct (i j : Fin 4) (n : ℕ) (t : ℝ) (U : Ω) :=
  (2*t)⁻¹ * (first z i j n U + along z i j n U + first z j i n U + along z j i n U) +
    high z i j n U

def interaction (n : ℕ) (t : ℝ) (U : Ω) := ∑ p : Plane, fluct z p.val.1 p.val.2 n t U

def remnant (n : ℕ) (t : ℝ) (U : Ω) :=
  (∑ p : Plane, boundary z p.val.1 p.val.2 n U) - (2*t)⁻¹ * (3 * returns z n U)

theorem site_split (n : ℕ) (t : ℝ) (U : Ω) :
    sumRead z n t U = (2*t)⁻¹ * 9 + interaction z n t U + remnant z n t U := by
  unfold sumRead interaction fluct remnant
  simp_rw [reading_split]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,principal_at]
  ring

omit [∀ i, NeZero (N i)] in
theorem sumLoss_cont : Continuous (sumLoss z) :=
  continuous_finsetSum _ fun p _ ↦ (continuous_face p.val.1 p.val.2 z).norm.pow 2

theorem sumRead_cont (n : ℕ) (t : ℝ) : Continuous (sumRead z n t) :=
  continuous_finsetSum _ fun p _ ↦ reading_cont z p.property.ne n t

theorem remnant_cont (n : ℕ) (t : ℝ) : Continuous (remnant z n t) := by
  refine Continuous.sub (continuous_finsetSum _ fun p _ ↦ ?_)
    (continuous_const.mul (continuous_const.mul (returns_cont z n)))
  exact (magnetic_cont p.val.1 p.val.2 z).inner
    (evolve_cont (X := fun U ↦ magnetic U p.val.1 p.val.2) (magnetic_cont _ _) 0 n z)

theorem interaction_cont (n : ℕ) (t : ℝ) : Continuous (interaction z n t) := by
  have he : interaction z n t = fun U ↦ sumRead z n t U - remnant z n t U - (2*t)⁻¹ * 9 := by
    funext U
    rw [site_split,add_sub_cancel_right,add_sub_cancel_left]
  rw [he]
  exact ((sumRead_cont z n t).sub (remnant_cont z n t)).sub continuous_const

theorem remnant_bound (U : Ω) (j : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    |remnant z (depth j t + depth j t) t U| ≤
      33 * V * (Real.exp (-30 * j) + exception (radius j) t U) := by
  have ht' : 0 ≤ t := by linarith
  have hv : 1 ≤ V := by exact_mod_cast Fintype.card_pos (α := Λ)
  let b := Real.exp (-30 * j) + exception (radius j) t U
  have hb : 0 ≤ b := add_nonneg (Real.exp_pos _).le (exception_nn _ _ _)
  have ha : |(2*t)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  unfold remnant
  refine (abs_sub _ _).trans ?_
  let n := depth j t + depth j t
  have hx : |∑ p : Plane, boundary z p.val.1 p.val.2 n U| ≤ 24 * V * b := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
      boundary_bound z U p.val.1 p.val.2 j ht').trans_eq ?_)
    rw [sum_planes]
    unfold b
    ring
  have hy : |(2*t)⁻¹ * (3 * returns z n U)| ≤ 9 * b := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    refine (mul_le_mul ha (mul_le_mul_of_nonneg_left (returns_bound z U j ht')
      (by norm_num)) (by positivity) (by norm_num)).trans_eq ?_
    unfold b
    ring
  refine (add_le_add hx hy).trans ?_
  change _ ≤ 33 * V * b
  linarith only [mul_le_mul_of_nonneg_right hv hb]

theorem remnant_mean (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 2 ≤ t) :
    E t N (fun U ↦ |remnant z (depth j t + depth j t) t U|) ≤ 33 * traceError B j := by
  have ht' : 0 ≤ t := by linarith
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Ω ↦ Real.exp (-30 * j)) := continuous_const
  have hb := exception_cont (N := N) (radius j) ht'
  have hg : Continuous (fun U : Ω ↦ 33 * V * (Real.exp (-30 * j) + exception (radius j) t U)) :=
    continuous_const.mul (ha.add hb)
  refine (ymExpect4D_mono G hc t N (remnant_cont z _ _).abs hg
    (fun U ↦ remnant_bound z U j ht)).trans ?_
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N ha hb,ymExpect4D_const G hc]
  have he : Real.exp (-30 * j) + E t N (exception (radius j) t) ≤
      (1 + (B : ℝ)^4) * Real.exp (j * (-30 : ℝ)) := by
    rw [add_mul,one_mul,mul_comm (-30 : ℝ)]
    linarith only [small_exception hN hk hv ht']
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume_le hv) (by norm_num : (0 : ℝ) ≤ 33))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (33 : ℝ),mul_mul_mul_comm ((B : ℝ)^4),← Real.exp_add,traceError]
  ring_nf

theorem against_exterior (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (n : ℕ) {r : Λ → ℕ} (hr : Radius r) {H : Ω → ℝ}
    (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    E t N (fun U ↦ H U * sumLoss z U) = E t N (fun U ↦ H U * sumRead z n t U) := by
  have hχ := continuous_charPlaq G su2FundRep
  let f (p : Plane) (U : Ω) := H U * lossAt U p.val.1 p.val.2 z
  let g (p : Plane) (U : Ω) := H U * reading z p.val.1 p.val.2 n t U
  have hf (p : Plane) (_ : p ∈ univ) : Continuous (f p) :=
    hc.mul ((continuous_face _ _ _).norm.pow 2)
  have hg (p : Plane) (_ : p ∈ univ) : Continuous (g p) :=
    hc.mul (reading_cont z p.property.ne _ _)
  simp_rw [sumLoss,sumRead,mul_sum]
  rw [Peristrophe.ymExpect4D_sum hχ t univ f hf,Peristrophe.ymExpect4D_sum hχ t univ g hg]
  exact sum_congr rfl fun p _ ↦ exterior_loss z hN ht p.property.ne n hr hc hh

theorem cancel (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (n : ℕ) {r : Λ → ℕ} (hr : Radius r) {H : Ω → ℝ}
    (hc : Continuous H) (hh : Beyond r (r z + n) H) (hz : E t N H = 0) :
    E t N (fun U ↦ H U * sumLoss z U) - E t N (fun U ↦ H U * interaction z n t U) =
      E t N (fun U ↦ H U * remnant z n t U) := by
  have hχ := continuous_charPlaq G su2FundRep
  have hf : Continuous (fun U ↦ (2*t)⁻¹ * 9 * H U) := continuous_const.mul hc
  have hg : Continuous (fun U ↦ H U * interaction z n t U) := hc.mul (interaction_cont z n t)
  have hl : Continuous (fun U ↦ H U * remnant z n t U) := hc.mul (remnant_cont z n t)
  have he (U : Ω) : H U * sumRead z n t U =
      (2*t)⁻¹ * 9 * H U + H U * interaction z n t U + H U * remnant z n t U := by
    rw [site_split]
    ring
  rw [against_exterior z hN ht n hr hc hh]
  simp_rw [he]
  have ha : Continuous (fun U ↦ (2*t)⁻¹ * 9 * H U + H U * interaction z n t U) := hf.add hg
  rw [ymExpect4D_add G hχ t N ha hl,ymExpect4D_add G hχ t N hf hg,
    ymExpect4D_const_mul,hz,mul_zero,zero_add,add_sub_cancel_left]

theorem uniform_exterior (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 2 ≤ t)
    {r : Λ → ℕ} (hr : Radius r) {H : Ω → ℝ} (hc : Continuous H)
    (hh : Beyond r (r z + (depth j t + depth j t)) H) (hz : E t N H = 0)
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ U, |H U| ≤ C) :
    |E t N (fun U ↦ H U * sumLoss z U) -
      E t N (fun U ↦ H U * interaction z (depth j t + depth j t) t U)| ≤
      C * (33 * traceError B j) := by
  rw [cancel z hN (by linarith) _ hr hc hh hz]
  let f := remnant z (depth j t + depth j t) t
  have hf : Continuous f := remnant_cont _ _ _
  have ha : Continuous (fun U ↦ H U * f U) := hc.mul hf
  have hb : Continuous (fun U ↦ C * |f U|) := continuous_const.mul hf.abs
  have he (U : Ω) : |H U * f U| ≤ C * |f U| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hm U) (abs_nonneg _)
  refine (dominate t ha hb he).trans ?_
  rw [ymExpect4D_const_mul]
  exact mul_le_mul_of_nonneg_left (remnant_mean z hN hk hv ht) hC

end
end Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
