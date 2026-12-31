/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFullWilsonTransportResponseAtLogarithmicCostInTheHeatTime4D

/-!
# Removing the radial part of the Wilson plaquette response

Use y equal to one quarter of the plaquette loss, between zero and
one. A polynomial weight on the pinned magnetic insertion changes
both the trace and the field. Choose its coefficients by backward
elimination. The entire radial contribution then reduces to a
constant, a positive multiple of y and one controlled last power.

Split the sum of two directional differences into half the full
Laplacian and a difference which changes sign on the complementary
plane. This isolates the trace direction before integration.
All identities hold with an arbitrary continuous exterior test.
-/

namespace Aperanton.RadialCancellationAtTheWilsonPlaquetteWithEveryExteriorTest4D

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
  (basis_length tangent_length Test one divAt)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless exception exception_nn exception_cont radius small_exception)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (hit magneticChange magnetic_varies vector pure_orthogonal bend squareChange square_varies)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (lap_symmetric)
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
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
  (returns diagonal transpose_axis kernel_symm pin_symm sumLoss sumLoss_cont returns_cont)
open Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D (stream first_split)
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

/-- Backward ratio of successive coefficients. -/
def ratio (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, s => 8*t / (8*t + (s+1:ℕ) + 3 - ((s+1:ℕ) + (5/2:ℝ)) * ratio t m (s+1))

def weight (t : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | m+1, s, y => 1 + ratio t (m+1) s * y * weight t m (s+1) y

def derivWeight (t : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | m+1, s, y =>
    ratio t (m+1) s * (weight t m (s+1) y + y * derivWeight t m (s+1) y)

def lastCoeff (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, s => ratio t (m+1) s * lastCoeff t m (s+1)

def damping (t : ℝ) (m s : ℕ) := 8*t + s + 3 - (s + (5/2:ℝ)) * ratio t m s

theorem ratio_bounds {t : ℝ} (ht : 0 ≤ t) (m s : ℕ) :
    0 ≤ ratio t m s ∧ ratio t m s ≤ 16*t/(16*t+1) := by
  induction m generalizing s with
  | zero => rw [ratio]; exact ⟨le_rfl,by positivity⟩
  | succ m ih =>
    have hl : ratio t m (s+1) ≤ 1 :=
      (ih (s+1)).2.trans ((div_le_one (by positivity)).mpr (by linarith))
    have he : 8*t + 1/2 ≤ damping t m (s+1) := by
      unfold damping
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (↑(s+1:ℕ):ℝ) + 5/2 by positivity)]
    change 0 ≤ 8*t / damping t m (s+1) ∧ 8*t / damping t m (s+1) ≤ _
    have hp : 0 < damping t m (s+1) := lt_of_lt_of_le (by positivity) he
    refine ⟨by positivity,(div_le_div_of_nonneg_left (by positivity)
      (by positivity) he).trans_eq ?_⟩
    field_simp
    ring

theorem ratio_unit {t : ℝ} (ht : 0 ≤ t) (m s : ℕ) : ratio t m s ≤ 1 :=
  (ratio_bounds ht m s).2.trans ((div_le_one (by positivity)).mpr (by linarith))

theorem damping_lower {t : ℝ} (ht : 0 ≤ t) (m s : ℕ) : 8*t + 1/2 ≤ damping t m s := by
  unfold damping
  linarith only [mul_le_mul_of_nonneg_left (ratio_unit ht m s)
    (show 0 ≤ (s:ℝ) + 5/2 by positivity)]

theorem eliminate {t : ℝ} (ht : 0 ≤ t) (m s : ℕ) :
    ratio t (m+1) s * damping t m (s+1) = 8*t := by
  have h : 0 < damping t m (s+1) := lt_of_lt_of_le (by positivity) (damping_lower ht _ _)
  exact div_mul_cancel₀ _ h.ne'

theorem weight_deriv (t : ℝ) (m s : ℕ) (y : ℝ) :
    HasDerivAt (weight t m s) (derivWeight t m s y) y := by
  induction m generalizing s with
  | zero =>
    change HasDerivAt (fun _ : ℝ ↦ (1:ℝ)) 0 y
    exact hasDerivAt_const _ _
  | succ m ih =>
    have hd := (((hasDerivAt_id' y).const_mul (ratio t (m+1) s)).mul
      (ih (s+1))).const_add 1
    rw [derivWeight]
    apply hd.congr_deriv
    ring

theorem weight_bounds {t y : ℝ} (ht : 0 ≤ t) (hy : y ∈ Set.Icc 0 1) (m s : ℕ) :
    1 ≤ weight t m s y ∧ weight t m s y ≤ 16*t+1 ∧
      0 ≤ derivWeight t m s y ∧ derivWeight t m s y ≤ 16*t*(16*t+1) := by
  induction m generalizing s with
  | zero =>
    rw [weight,derivWeight]
    exact ⟨le_rfl,by linarith,le_rfl,by positivity⟩
  | succ m ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (s+1)
    obtain ⟨ha,hb⟩ := ratio_bounds ht (m+1) s
    have hw := zero_le_one.trans h₁
    obtain ⟨hy₁,hy₂⟩ := hy
    rw [weight,derivWeight]
    have he := mul_le_mul_of_nonneg_left hy₂ ha
    rw [mul_one] at he
    have hg := div_mul_cancel₀ (16*t) (show (16:ℝ)*t+1 ≠ 0 by positivity)
    refine ⟨le_add_of_nonneg_right (by positivity),?_,by positivity,?_⟩
    · linarith only [mul_le_mul (he.trans hb) h₂ hw
        (show 0 ≤ 16*t/(16*t+1) by positivity),hg]
    have hh := mul_le_of_le_one_left h₃ hy₂
    refine (mul_le_mul hb (add_le_add h₂ (hh.trans h₄)) (by positivity)
      (by positivity)).trans_eq ?_
    field_simp
    ring

theorem last_bound {t : ℝ} (ht : 0 ≤ t) (m s : ℕ) :
    0 ≤ lastCoeff t m s ∧ lastCoeff t m s ≤ Real.exp (-(m:ℝ)/(16*t+1)) := by
  induction m generalizing s with
  | zero => simp [lastCoeff]
  | succ m ih =>
    obtain ⟨h₁,h₂⟩ := ih (s+1)
    obtain ⟨ha,hb⟩ := ratio_bounds ht (m+1) s
    have he : 16*t/(16*t+1) ≤ Real.exp (-1/(16*t+1)) := by
      rw [show 16*t/(16*t+1) = -1/(16*t+1)+1 by field_simp; ring]
      exact Real.add_one_le_exp _
    rw [lastCoeff]
    refine ⟨mul_nonneg ha h₁,(mul_le_mul (hb.trans he) h₂ h₁ (Real.exp_pos _).le).trans_eq ?_⟩
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

def radial (t : ℝ) (m s : ℕ) (y : ℝ) :=
  (8*t*y*(1-y) - 3/2 * (1-2*y) - s*(1-y)) * weight t m s y -
    y*(1-y) * derivWeight t m s y

theorem radial_exact {t : ℝ} (ht : 0 ≤ t) (m s : ℕ) (y : ℝ) :
    radial t m s y = damping t m s * y - (s + (3/2:ℝ)) -
      8*t * lastCoeff t m s * y^(m+2) := by
  induction m generalizing s with
  | zero =>
    rw [radial,damping,lastCoeff,weight,derivWeight,ratio]
    norm_num
    ring
  | succ m ih =>
    have he : radial t (m+1) s y = radial t 0 s y +
        ratio t (m+1) s * y * radial t m (s+1) y := by
      simp only [radial,weight,derivWeight]
      push_cast
      ring
    rw [he,ih,radial,weight,derivWeight,lastCoeff,
      show m+1+2 = m+2+1 by omega,pow_succ y (m+2)]
    conv_rhs => lhs; lhs; lhs; rw [damping]
    have hh := eliminate ht m s
    rw [Nat.cast_succ]
    linear_combination y^2 * hh

variable (z : Site4D N)

def fraction (i j : Fin 4) (U : Ω) := lossAt U i j z / 4

theorem fraction_cont (i j : Fin 4) : Continuous (fraction z i j) :=
  ((continuous_face _ _ z).norm.pow 2).div_const _

theorem fraction_re (i j : Fin 4) (U : Ω) :
    fraction z i j U = (1 - (squareQ U i j z).re)/2 := by
  rw [fraction,loss_real]
  ring

theorem fraction_flip (i j : Fin 4) (U : Ω) :
    fraction z i j U = fraction z j i U := by
  rw [fraction_re,fraction_re,square_reverse,Quaternion.re_star]

theorem fraction_range (i j : Fin 4) (U : Ω) : fraction z i j U ∈ Set.Icc 0 1 := by
  have h := magnetic_square U i j z
  rw [fraction]
  refine ⟨?_,?_⟩
  · rw [lossAt]
    positivity
  nlinarith only [h,sq_nonneg (‖magnetic U i j z‖),sq_nonneg (lossAt U i j z - 4)]

theorem fraction_product (i j : Fin 4) (U : Ω) :
    4 * fraction z i j U * (1 - fraction z i j U) = ‖magnetic U i j z‖^2 := by
  rw [fraction]
  linarith only [magnetic_square U i j z]

variable [∀ i, NeZero (N i)]

def slope (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :=
  pairing (rise U i (vector j x a U)) (seed z i j U) / 2

theorem slope_cont (i j : Fin 4) (x : Λ) (a : Fin 3) :
    Continuous (slope z i j x a) :=
  (pairing_cont (X := fun U ↦ rise U i (vector j x a U)) (Z := seed z i j)
    (rise_cont (X := vector j x a)
      (TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D.vector_cont j x a) i)
    (seed_cont z i j)).div_const _

theorem slope_eq (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :
    slope z i j x a U = -(squareChange i j x a U z).re / 2 := by
  have hv := vector_pure (fun y ↦ U (y,j)) x a
  have hv' : (vector j x a U z).re = 0 := hv z
  have hw : (advance U i (vector j x a U) z).re = 0 := by
    rw [advance_at,rotate_re (u_ne _ _ _)]
    exact hv _
  rw [slope,pairing_symm,seed,pin_val,spike_pair,magnetic,squareChange,rise_apply,
    Pi.sub_apply]
  simp [Quaternion.inner_def,hv',hw]
  ring

theorem fraction_deriv {i j : Fin 4} (h : i ≠ j) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :
    HasDerivAt (fun b ↦ fraction z i j (moved j x a b U))
      (slope z i j x a (moved j x a s U)) s := by
  have hd := (hasDerivAt_const s (1:ℍ)).inner ℝ ((square_varies h x).deriv a s U z)
  simp only [inner_zero_left,add_zero,Quaternion.inner_def,Quaternion.re_star,one_mul] at hd
  simp only [fraction_re,slope_eq]
  exact (hd.const_sub _).div_const _

theorem weight_cont (t : ℝ) (m s : ℕ) : Continuous (weight t m s) :=
  continuous_iff_continuousAt.mpr fun y ↦ (weight_deriv t m s y).continuousAt

theorem derivWeight_cont (t : ℝ) (m s : ℕ) : Continuous (derivWeight t m s) := by
  induction m generalizing s with
  | zero => exact continuous_const
  | succ m ih =>
    exact continuous_const.mul ((weight_cont _ _ _).add (continuous_id.mul (ih (s+1))))

def radialProbe (i j : Fin 4) (x : Λ) (n m : ℕ) (t : ℝ) (U : Ω) :=
  weight t m 0 (fraction z i j U) • probe z i j x n U

def radialChange (i j : Fin 4) (x : Λ) (n m : ℕ) (t : ℝ) (a : Fin 3) (U : Ω) :=
  weight t m 0 (fraction z i j U) • probeChange z i j x n a U +
    (derivWeight t m 0 (fraction z i j U) * slope z i j x a U) • probe z i j x n U

theorem radial_test {i j : Fin 4} (h : i ≠ j) (x : Λ) (n m : ℕ) (t : ℝ) :
    Test j x (radialProbe z i j x n m t) (radialChange z i j x n m t) where
  cont := ((weight_cont t m 0).comp (fraction_cont z i j)).smul (test_probe z h x n).cont
  deriv_cont a :=
    (((weight_cont t m 0).comp (fraction_cont z i j)).smul
      ((test_probe z h x n).deriv_cont a)).add
      ((((derivWeight_cont t m 0).comp (fraction_cont z i j)).mul
        (slope_cont z i j x a)).smul (test_probe z h x n).cont)
  deriv a s U :=
    ((weight_deriv t m 0 _).comp s (fraction_deriv z h x a s U)).smul
      ((test_probe z h x n).deriv a s U)

def axisForm (i : Fin 4) (n : ℕ) (U : Ω) (X : Y) :=
  pairing X (resolver U n (rise U i (fall U i X)))

def flux (i j : Fin 4) (n : ℕ) (U : Ω) := axisForm i n U (seed z i j U) / 2

theorem probe_dot (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :
    D (rotationTangent j x a U) (probe z i j x n U) =
      pairing (vector j x a U) (fall U i (field z i j n U)) := by
  rw [probe,real_inner_comm,right_transport (length_u U j x),real_inner_comm,
    vector,unitVector,spike_pair,cotest,rotationTangent,rotate_val,u]

theorem flux_sum (i j : Fin 4) (n : ℕ) (U : Ω) :
    (∑ x, ∑ a, slope z i j x a U * D (rotationTangent j x a U) (probe z i j x n U)) =
      flux z i j n U := by
  rw [flux,axisForm,kernel_symm,pairing_symm,rise_dual,
    pairing_expand (fun y ↦ U (y,j)) (pure_fall U i (seed_pure z i j U)),
    Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [slope,rise_dual,probe_dot,div_mul_eq_mul_div]
  rfl

def radialTrace (i j : Fin 4) (n m : ℕ) (t : ℝ) (U : Ω) :=
  weight t m 0 (fraction z i j U) * traceAt z i j n U +
    derivWeight t m 0 (fraction z i j U) * flux z i j n U

theorem radial_trace (i j : Fin 4) (n m : ℕ) (t : ℝ) (U : Ω) :
    radialTrace z i j n m t U =
      ∑ x, divAt j x (radialChange z i j x n m t) U := by
  rw [radialTrace,traceAt,← flux_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [divAt,divAt,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [one,one,radialChange,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    mul_assoc]

theorem radial_trace_cont {i j : Fin 4} (h : i ≠ j) (n m : ℕ) (t : ℝ) :
    Continuous (radialTrace z i j n m t) := by
  simp_rw [show radialTrace z i j n m t =
      fun U ↦ ∑ x, divAt j x (radialChange z i j x n m t) U by funext U; rw [radial_trace]]
  exact continuous_finsetSum _ fun x _ ↦ (radial_test z h x n m t).div_cont

theorem radial_link (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) (x : Λ) (n m : ℕ) {r : Λ → ℕ} (hr : Radius r)
    {H : Ω → ℝ} (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    2*t * E t N (fun U ↦ H U * D (noise t U j x) (radialProbe z i j x n m t U)) =
      E t N (fun U ↦ H U * divAt j x (radialChange z i j x n m t) U) := by
  have hb := multiply (radial_test z h x n m t) hc (by
    rcases le_or_gt (r x) (r z + n) with ha|ha
    · exact Or.inl (hh j x ha)
    exact Or.inr (fun U ↦ by rw [radialProbe,probe_zero z hr i j n U ha,smul_zero]))
  have he := hb.ward hN ht
  simp only [real_inner_smul_right] at he
  rw [he]
  refine congrArg (E t N) (funext fun U ↦ ?_)
  simp only [divAt,one,real_inner_smul_right,mul_sum]

def radialDirection (i j : Fin 4) (n m : ℕ) (t : ℝ) (U : Ω) :=
  weight t m 0 (fraction z i j U) * direction z i j n U

theorem radial_direction_cont (i j : Fin 4) (n m : ℕ) (t : ℝ) :
    Continuous (radialDirection z i j n m t) :=
  ((weight_cont t m 0).comp (fraction_cont z i j)).mul (direction_cont z i j n)

theorem radial_ward (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) (n m : ℕ) {r : Λ → ℕ} (hr : Radius r)
    {H : Ω → ℝ} (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    2*t * E t N (fun U ↦ H U * radialDirection z i j n m t U) =
      E t N (fun U ↦ H U * radialTrace z i j n m t U) := by
  have hχ := continuous_charPlaq G su2FundRep
  let f (x : Λ) (U : Ω) := H U * D (noise t U j x) (radialProbe z i j x n m t U)
  let g (x : Λ) (U : Ω) := H U * divAt j x (radialChange z i j x n m t) U
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    hc.mul ((noise_cont t j x).inner (radial_test z h x n m t).cont)
  have hg (x : Λ) (_ : x ∈ univ) : Continuous (g x) :=
    hc.mul (radial_test z h x n m t).div_cont
  have he (U : Ω) : H U * radialDirection z i j n m t U = ∑ x, f x U := by
    rw [radialDirection,direction,rise_dual,pairing,mul_sum,mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold f
    rw [radialProbe,real_inner_smul_right]
    exact congrArg (fun y ↦ H U * (weight t m 0 (fraction z i j U) * y))
      (adjoint_noise U t j (cotest_pure z i j n U) x).symm
  simp_rw [he,radial_trace,mul_sum]
  rw [Peristrophe.ymExpect4D_sum hχ t univ f hf,mul_sum,
    Peristrophe.ymExpect4D_sum hχ t univ g hg]
  exact sum_congr rfl fun x _ ↦ radial_link z hN ht h x n m hr hc hh

/-- The difference between a plane and half the full response. -/
def shear (i j : Fin 4) (n : ℕ) (U : Ω) (X : Y) :=
  axisForm i n U X + axisForm j n U X -
    (mass X - pairing X (evolve U 0 n X)) / 2

def shearTrace (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ a : Fin 3, shear i j n U (pauli (z,a))

theorem axis_sum (n : ℕ) (U : Ω) (X : Y) :
    ∑ i, axisForm i n U X = mass X - pairing X (evolve U 0 n X) := by
  unfold axisForm
  rw [← pairing_sum,← map_sum,adjoint_sum,resolver_lap,pairing_sub_right,identity]

theorem shear_complement (p : Equiv.Perm (Fin 4)) (n : ℕ) (U : Ω) (X : Y) :
    shear (p 0) (p 1) n U X + shear (p 2) (p 3) n U X = 0 := by
  have he := (Equiv.sum_comp p (fun i ↦ axisForm i n U X)).trans (axis_sum n U X)
  rw [Fin.sum_univ_four] at he
  unfold shear
  linarith only [he]

theorem shear_trace_zero (n : ℕ) (U : Ω) :
    ∑ p : Plane, shearTrace z p.val.1 p.val.2 n U = 0 := by
  unfold shearTrace
  rw [sum_comm]
  refine sum_eq_zero fun a _ ↦ ?_
  unfold shear
  rw [sum_sub_distrib,plane_sum (fun i ↦ axisForm i n U (pauli (z,a))),
    axis_sum,sum_planes]
  ring

theorem contact_axis (i j : Fin 4) (n : ℕ) (U : Ω) :
    contact z i j n U = ∑ a : Fin 3, axisForm i n U (pauli (z,a)) := by
  rw [transpose_axis,cycle U _ i _ (fun _ ↦ 1)]
  exact diagonal z (fun d ↦ resolver U n (rise U i (fall U i (pauli d))))

theorem contact_split (i j : Fin 4) (n : ℕ) (U : Ω) :
    contact z i j n U + contact z j i n U =
      3/2 + shearTrace z i j n U - returns z n U / 2 := by
  have ha (a : Fin 3) : mass (pauli (z,a)) = 1 := vector_mass (fun _ ↦ 1) z a
  rw [contact_axis,contact_axis,shearTrace]
  simp only [shear,ha,sum_sub_distrib,sum_add_distrib,← sum_div,returns]
  simp
  ring

def localReturn (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (seed z i j U) (evolve U 0 n (seed z i j U))

theorem seed_mass (i j : Fin 4) (U : Ω) : mass (seed z i j U) =
    4 * fraction z i j U * (1 - fraction z i j U) := by
  rw [fraction_product,← identity,seed,pin_val,spike_pair,spike_at,real_inner_self_eq_norm_sq]

theorem axis_neg (i : Fin 4) (n : ℕ) (U : Ω) (X : Y) :
    axisForm i n U (-X) = axisForm i n U X := by
  simp only [axisForm,map_neg,pairing,Pi.neg_apply,inner_neg_left,inner_neg_right,neg_neg]

theorem flux_split (i j : Fin 4) (n : ℕ) (U : Ω) :
    flux z i j n U + flux z j i n U =
      fraction z i j U * (1 - fraction z i j U) +
      shear i j n U (seed z i j U) / 2 - localReturn z i j n U / 4 := by
  have hr : seed z j i U = -seed z i j U := by
    rw [seed,seed,magnetic_anti U j i,map_neg]
  rw [flux,flux,hr,axis_neg,shear,localReturn,seed_mass]
  ring

def spin (i j : Fin 4) (n : ℕ) (U : Ω) :=
  D (stream i n U z - stream j n U z) (magnetic U i j z) / 2

theorem trace_split (i j : Fin 4) (n : ℕ) (U : Ω) :
    traceAt z i j n U + traceAt z j i n U =
      (1-2*fraction z i j U) * (3/2 + shearTrace z i j n U - returns z n U / 2) +
        spin z i j n U + along z i j n U + along z j i n U := by
  have he : lossAt U j i z = lossAt U i j z := by
    have hf := fraction_flip z j i U
    unfold fraction at hf
    linarith only [hf]
  have ha := first_split U z i j n
  have hb := first_split U z j i n
  rw [he,magnetic_anti U j i,Pi.neg_apply,inner_neg_right] at hb
  rw [split,split,← contact_split,spin,inner_sub_left,fraction]
  linarith only [ha,hb]

theorem direction_split (i j : Fin 4) (n : ℕ) (U : Ω) :
    direction z i j n U + direction z j i n U =
      4*fraction z i j U * (1 - fraction z i j U) -
      cubic z i j n U - boundary z i j n U := by
  have he := point_equation z i j n U
  rw [high] at he
  rw [fraction]
  linarith only [he]

/-- The directional terms. The trace has had its common coefficient removed
because the six bare traces add to zero at every field. -/
def angular (i j : Fin 4) (n m : ℕ) (t : ℝ) (U : Ω) :=
  let y := fraction z i j U
  let w := weight t m 0 y
  ((1-2*y)*w - 1) * shearTrace z i j n U +
    w * (spin z i j n U + along z i j n U + along z j i n U + 2*t*cubic z i j n U) +
    derivWeight t m 0 y * shear i j n U (seed z i j U) / 2

/-- A last power and three terms with a terminal heat factor. -/
def terminal (i j : Fin 4) (n m : ℕ) (t : ℝ) (U : Ω) :=
  let y := fraction z i j U
  8*t * lastCoeff t m 0 * y^(m+2) +
    weight t m 0 y * (2*t * boundary z i j n U - (1-2*y) * returns z n U / 2) -
    derivWeight t m 0 y * localReturn z i j n U / 4

def scalarResponse (i j : Fin 4) (n m : ℕ) (t : ℝ) (U : Ω) :=
  3/2 + shearTrace z i j n U + angular z i j n m t U + terminal z i j n m t U

theorem point_balance (i j : Fin 4) (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) (U : Ω) :
    damping t m 0 * fraction z i j U - scalarResponse z i j n m t U =
      2*t * (radialDirection z i j n m t U + radialDirection z j i n m t U) -
      (radialTrace z i j n m t U + radialTrace z j i n m t U) := by
  have he := radial_exact ht m 0 (fraction z i j U)
  rw [radial,Nat.cast_zero] at he
  rw [radialDirection,radialDirection,radialTrace,radialTrace,fraction_flip z j i,
    ← mul_add,direction_split,add_add_add_comm (_ * traceAt _ _ _ _ _) _ _ _,
    ← mul_add,← mul_add,trace_split,flux_split]
  unfold scalarResponse angular terminal
  dsimp only
  linear_combination -he

theorem scalar_cont {i j : Fin 4} (h : i ≠ j) (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (scalarResponse z i j n m t) := by
  have he : scalarResponse z i j n m t = fun U ↦
      damping t m 0 * fraction z i j U -
        (2*t * (radialDirection z i j n m t U + radialDirection z j i n m t U) -
          (radialTrace z i j n m t U + radialTrace z j i n m t U)) := by
    funext U
    rw [← point_balance z i j n m ht,sub_sub_cancel]
  rw [he]
  exact (continuous_const.mul (fraction_cont z i j)).sub
    ((continuous_const.mul ((radial_direction_cont z i j n m t).add
      (radial_direction_cont z j i n m t))).sub
        ((radial_trace_cont z h n m t).add (radial_trace_cont z h.symm n m t)))

theorem exterior_fraction (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) (n m : ℕ) {r : Λ → ℕ} (hr : Radius r)
    {H : Ω → ℝ} (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    damping t m 0 * E t N (fun U ↦ H U * fraction z i j U) =
      E t N (fun U ↦ H U * scalarResponse z i j n m t U) := by
  have hχ := continuous_charPlaq G su2FundRep
  let d (a b : Fin 4) (U : Ω) := H U * radialDirection z a b n m t U
  let v (a b : Fin 4) (U : Ω) := H U * radialTrace z a b n m t U
  have hd (a b : Fin 4) : Continuous (d a b) :=
    hc.mul (radial_direction_cont z a b n m t)
  have hv {a b : Fin 4} (ha : a ≠ b) : Continuous (v a b) :=
    hc.mul (radial_trace_cont z ha n m t)
  have hl : Continuous (fun U ↦ damping t m 0 * (H U * fraction z i j U)) :=
    continuous_const.mul (hc.mul (fraction_cont z i j))
  have hs : Continuous (fun U ↦ H U * scalarResponse z i j n m t U) :=
    hc.mul (scalar_cont z h n m ht.le)
  have he (U : Ω) : damping t m 0 * (H U * fraction z i j U) -
      H U * scalarResponse z i j n m t U =
        2*t * (d i j U + d j i U) - (v i j U + v j i U) := by
    unfold d v
    linear_combination H U * point_balance z i j n m ht.le U
  have hg : Continuous (fun U ↦ 2*t * (d i j U + d j i U)) :=
    continuous_const.mul ((hd i j).add (hd j i))
  have ha : Continuous (fun U ↦ v i j U + v j i U) := (hv h).add (hv h.symm)
  have hu := congrArg (E t N) (funext he)
  rw [ymExpect4D_sub G hχ t N hl hs,ymExpect4D_sub G hχ t N hg ha,
    ymExpect4D_const_mul,ymExpect4D_const_mul,ymExpect4D_add G hχ t N (hd i j) (hd j i),
    ymExpect4D_add G hχ t N (hv h) (hv h.symm)] at hu
  have hw {a b : Fin 4} (ha : a ≠ b) : 2*t * E t N (d a b) = E t N (v a b) :=
    radial_ward z hN ht ha n m hr hc hh
  rw [mul_add,hw h,hw h.symm,sub_self] at hu
  exact sub_eq_zero.mp hu

def angularSum (n m : ℕ) (t : ℝ) (U : Ω) :=
  ∑ p : Plane, angular z p.val.1 p.val.2 n m t U

def terminalSum (n m : ℕ) (t : ℝ) (U : Ω) :=
  ∑ p : Plane, terminal z p.val.1 p.val.2 n m t U

theorem scalar_sum (n m : ℕ) (t : ℝ) (U : Ω) :
    (∑ p : Plane, scalarResponse z p.val.1 p.val.2 n m t U) =
      9 + angularSum z n m t U + terminalSum z n m t U := by
  unfold scalarResponse angularSum terminalSum
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,shear_trace_zero,sum_planes]
  ring

theorem terminal_cont (i j : Fin 4) (n m : ℕ) (t : ℝ) :
    Continuous (terminal z i j n m t) := by
  have hy := fraction_cont z i j
  have hb : Continuous (boundary z i j n) := (magnetic_cont i j z).inner
    (evolve_cont (X := fun U ↦ magnetic U i j) (magnetic_cont _ _) 0 n z)
  have hl : Continuous (localReturn z i j n) :=
    pairing_cont (X := seed z i j) (Z := fun U ↦ evolve U 0 n (seed z i j U))
      (seed_cont z i j) (evolve_cont (X := seed z i j) (seed_cont z i j) 0 n)
  exact ((continuous_const.mul (hy.pow (m+2))).add
    (((weight_cont t m 0).comp hy).mul ((continuous_const.mul hb).sub
      ((((continuous_const.sub (continuous_const.mul hy)).mul
        (returns_cont z n))).div_const 2)))).sub
    ((((derivWeight_cont t m 0).comp hy).mul hl).div_const 4)

theorem terminal_sum_cont (n m : ℕ) (t : ℝ) : Continuous (terminalSum z n m t) :=
  continuous_finsetSum _ fun p _ ↦ terminal_cont z p.val.1 p.val.2 n m t

theorem angular_sum_cont (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) : Continuous (angularSum z n m t) := by
  have he : angularSum z n m t = fun U ↦
      (∑ p : Plane, scalarResponse z p.val.1 p.val.2 n m t U) -
        terminalSum z n m t U - 9 := by
    funext U
    rw [scalar_sum,add_sub_cancel_right,add_sub_cancel_left]
  rw [he]
  exact ((continuous_finsetSum _ fun p _ ↦ scalar_cont z p.property.ne n m ht).sub
    (terminal_sum_cont z n m t)).sub continuous_const

/-- The six-plane identity holds against the whole exterior sigma algebra tested
by continuous functions. The constant disappears at every centred test. -/
theorem exterior_angular (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (n m : ℕ) {r : Λ → ℕ} (hr : Radius r) {H : Ω → ℝ}
    (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    damping t m 0 * E t N (fun U ↦ H U * sumLoss z U) =
      4 * (9 * E t N H + E t N (fun U ↦ H U * angularSum z n m t U) +
        E t N (fun U ↦ H U * terminalSum z n m t U)) := by
  have hχ := continuous_charPlaq G su2FundRep
  let f (p : Plane) (U : Ω) := H U * fraction z p.val.1 p.val.2 U
  let g (p : Plane) (U : Ω) := H U * scalarResponse z p.val.1 p.val.2 n m t U
  have hf (p : Plane) (_ : p ∈ univ) : Continuous (f p) :=
    hc.mul (fraction_cont z _ _)
  have hg (p : Plane) (_ : p ∈ univ) : Continuous (g p) :=
    hc.mul (scalar_cont z p.property.ne n m ht.le)
  have he : damping t m 0 * E t N (fun U ↦ ∑ p, f p U) = E t N (fun U ↦ ∑ p, g p U) := by
    rw [Peristrophe.ymExpect4D_sum hχ t univ f hf,mul_sum,Peristrophe.ymExpect4D_sum hχ t univ g hg]
    exact sum_congr rfl fun p _ ↦ exterior_fraction z hN ht p.property.ne n m hr hc hh
  have hl (U : Ω) : H U * sumLoss z U = 4 * ∑ p, f p U := by
    rw [sumLoss,mul_sum,mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    unfold f fraction
    ring
  have hs (U : Ω) : (∑ p, g p U) = 9 * H U + H U * angularSum z n m t U +
      H U * terminalSum z n m t U := by
    unfold g
    rw [← mul_sum,scalar_sum]
    ring
  have ha : Continuous (fun U ↦ H U * angularSum z n m t U) :=
    hc.mul (angular_sum_cont z n m ht.le)
  have hb : Continuous (fun U ↦ H U * terminalSum z n m t U) :=
    hc.mul (terminal_sum_cont z n m t)
  have hp : Continuous (fun U ↦ 9 * H U) := continuous_const.mul hc
  have hpa : Continuous (fun U ↦ 9 * H U + H U * angularSum z n m t U) := hp.add ha
  simp_rw [hl]
  rw [ymExpect4D_const_mul,mul_left_comm,he]
  simp_rw [hs]
  rw [ymExpect4D_add G hχ t N hpa hb,ymExpect4D_add G hχ t N hp ha,
    ymExpect4D_const_mul]

end
end Aperanton.RadialCancellationAtTheWilsonPlaquetteWithEveryExteriorTest4D
