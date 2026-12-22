/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D
import Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D

/-!
# A uniform first derivative of the adjoint Green matrix and the spin trace

Dominate each norm before summing heat times by evolving a scalar
point source in the trivial connection. The diagonal estimate for the
finite Green operator then bounds the absolute occupation at any
chosen site. In a link derivative the insertion only charges the two
endpoints. Apply the occupation bound on one side and the pointwise
Green bound on the other.

Use a second rotation of the link in the Wilson integral. The whole
spin trace is controlled by this one-link derivative.
-/

namespace Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D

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
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D hiding nonlinear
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
  (size_plus size_scale down_size changeSum change_succ peel)
open Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D
  (stream stream_pure work torque spin_force mean_correction work_cont torque_cont)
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

theorem walk_formula (U : Ω) (X : Y) (x : Λ) :
    heatStep U 0 X x = (1/2:ℝ) • X x +
      (1/16:ℝ) • ∑ i, (advance U i X x + retreat U i X x) := by
  have he (i : Fin 4) : rise U i (fall U i X) x =
      X x + X x - (advance U i X x + retreat U i X x) := by
    rw [rise_apply,fall_apply,map_sub,advance_retreat]
    simp only [Pi.sub_apply]
    abel
  rw [step_at,← adjoint_sum,Finset.sum_apply]
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

theorem scalar_walk (Z : Y) (x : Λ) :
    D 1 (heatStep 1 0 Z x) = (1/2:ℝ) * D 1 (Z x) +
      (1/16:ℝ) * ∑ i, (D 1 (Z (x + unitStep i)) + D 1 (Z (x - unitStep i))) := by
  rw [walk_formula,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sum]
  simp only [advance_at,retreat_at,rotate_val,u,Pi.one_apply,quat_one,
    inv_one,one_mul,mul_one,inner_add_right]

theorem compare_step (U : Ω) {X Z : Y} (h : ∀ y, ‖X y‖ ≤ D 1 (Z y)) (x : Λ) :
    ‖heatStep U 0 X x‖ ≤ D 1 (heatStep 1 0 Z x) := by
  rw [walk_formula,scalar_walk]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
  refine add_le_add (mul_le_mul_of_nonneg_left (h x) (by norm_num))
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_))
      (by norm_num))
  refine (norm_add_le _ _).trans ?_
  have he : ‖(u U i (x-unitStep i))⁻¹‖ = 1 := by rw [norm_inv,length_u,inv_one]
  rw [advance_at,retreat_at,rotate_unit (length_u _ _ _),rotate_unit he]
  exact add_le_add (h _) (h _)

theorem spike_diamagnetic (U : Ω) (z : Λ) {q : ℍ} (hq : ‖q‖ = 1) (n : ℕ) (x : Λ) :
    ‖evolve U 0 n (spike z q) x‖ ≤ D 1 (evolve 1 0 n (spike z 1) x) := by
  induction n generalizing x with
  | zero =>
    rw [evolve_zero,evolve_zero]
    by_cases hx : x = z
    · rw [hx,spike_at,spike_at,hq,real_inner_self_eq_norm_sq,norm_one,one_pow]
    simp [spike,hx]
  | succ n ih =>
    rw [evolve_succ,evolve_succ]
    exact compare_step U ih x

def occupation (U : Ω) (X : Y) (n : ℕ) (x : Λ) :=
  ∑ m ∈ range n, ‖evolve U 0 m X x‖

theorem occupation_next (U : Ω) (X : Y) (n : ℕ) (x : Λ) :
    occupation U X (n+1) x = occupation U (heatStep U 0 X) n x + ‖X x‖ := by
  unfold occupation
  rw [sum_range_succ',evolve_zero]
  simp_rw [peel]

section Estimates

variable [∀ i, NeZero (N i)]

theorem occupation_bound (U : Ω) (z : Λ) {q : ℍ} (hq : ‖q‖ = 1)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (x : Λ) :
    occupation U (spike z q) n x ≤ 16 * 841 := by
  have hh := (abs_real_inner_le_norm (1:ℍ)
    (resolver 1 n (spike z 1) x)).trans (mul_le_mul_of_nonneg_left
      (kernel_bound 1 z 1 norm_one hk hn x) (norm_nonneg _))
  rw [norm_one,one_mul] at hh
  have hp := (le_abs_self _).trans hh
  rw [resolver_val,primitive,Pi.smul_apply,Finset.sum_apply,real_inner_smul_right,
    inner_sum] at hp
  refine (sum_le_sum (s := range n) fun m _ ↦ spike_diamagnetic U z hq m x).trans ?_
  linarith only [hp]

theorem kernel_size (U : Ω) {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j)
    (hn : n ≤ 16 * 4 ^ k) (X : Y) (x : Λ) :
    ‖resolver U n X x‖ ≤ 841 * size X := by
  let z := resolver U n X x
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg (by norm_num) (size_nn _)
  let q := ‖z‖⁻¹ • z
  have hp := norm_ne_zero_iff.mpr hz
  have hq : ‖q‖ = 1 := by
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hp]
  have hh : ‖z‖ = pairing (spike x q) (resolver U n X) := by
    rw [spike_pair]
    change ‖z‖ = D (‖z‖⁻¹ • z) z
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ hp,one_mul]
  change ‖z‖ ≤ _
  rw [hh,kernel_symm,pairing,size,mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (kernel_bound U x q hq hk hn y) (norm_nonneg _)))

theorem change_size (U : Ω) (i : Fin 4) (x : Λ) (a : Fin 3) (X : Y) :
    size (changeUp i x i 0 a U X) ≤ ‖X (x + unitStep i)‖ + ‖X x‖ := by
  have hl : ‖changeLink i x i a U x‖ = 1 := by
    rw [changeLink,ite_eq_left rfl,
      WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike_at,
      tangent_length]
  unfold size
  rw [sum_eq_single x]
  · rw [changeUp,comm_val,add_zero]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul,norm_mul,hl,one_mul,mul_one]
  · intro y _ hy
    simp [changeUp,comm_val,changeLink,
      WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike,hy]
  simp

theorem change_back_size (U : Ω) (i : Fin 4) (x : Λ) (a : Fin 3) (X : Y) :
    size (changeDown i x i (unitStep i) a U X) ≤ 2 * ‖X x‖ := by
  let L := changeLink i x i a U
  have hl : ‖L x‖ = 1 := by
    unfold L
    rw [changeLink,ite_eq_left rfl,
      WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike_at,
      tangent_length]
  have hs : (∑ y, ‖X y‖ * ‖L y‖) = ‖X x‖ := by
    rw [sum_eq_single x]
    · rw [hl,mul_one]
    · intro y _ hy
      simp [L,changeLink,WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,
        spike,hy]
    simp
  unfold size
  simp only [changeDown,comm_val,changeBack,add_sub_cancel_right,← sub_eq_add_neg]
  refine (sum_le_sum fun y _ ↦ norm_sub_le _ _).trans ?_
  simp only [norm_mul,norm_star,sum_add_distrib]
  have hh := sum_add_right_eq (fun y ↦ ‖X y‖ * ‖L y‖) (-unitStep i)
  simp only [← sub_eq_add_neg] at hh
  simp_rw [mul_comm ‖changeLink i x i a U (_ - unitStep i)‖]
  rw [hh,hs,two_mul]

theorem local_insertion (U : Ω) (i : Fin 4) (x : Λ) (a : Fin 3) (X : Y) :
    size (insertion i x 0 a U X) ≤ (1/4:ℝ) * (‖X (x + unitStep i)‖ + ‖X x‖) := by
  have hu : ‖up U i 0 X x‖ ≤ ‖X (x+unitStep i)‖ + ‖X x‖ := by
    rw [up,comm_val,add_zero]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul,norm_mul,length_u,one_mul,mul_one]
  simp only [insertion,changePart,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.comp_apply,add_zero,size_scale]
  rw [abs_of_neg (by norm_num : (-1/16:ℝ) < 0),neg_div,neg_neg]
  refine (mul_le_mul_of_nonneg_left
    ((size_plus _ _).trans (add_le_add (change_back_size U i x a (up U i 0 X))
      (down_size U i (changeUp i x i 0 a U X)))) (by norm_num : (0:ℝ) ≤ 1/16)).trans ?_
  linarith only [hu,change_size U i x a X]

theorem local_change (U : Ω) (i : Fin 4) (x : Λ) (a : Fin 3)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (X : Y) (y : Λ) :
    ‖changeSum i x a U X n y‖ ≤
      (841/4:ℝ) * (occupation U X n (x + unitStep i) + occupation U X n x) := by
  induction n generalizing X with
  | zero => simp [changeSum,occupation]
  | succ n ih =>
    rw [change_succ,Pi.add_apply,occupation_next,occupation_next]
    have hp := Nat.le_of_succ_le hn
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (ih hp (heatStep U 0 X))
      ((kernel_size U hk hp (insertion i x 0 a U X) y).trans
        (mul_le_mul_of_nonneg_left (local_insertion U i x a X) (by norm_num)))).trans_eq ?_
    ring

theorem derivative_bound (U : Ω) (i : Fin 4) (x : Λ) (a : Fin 3)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k)
    (z : Λ) {q : ℍ} (hq : ‖q‖ = 1) (y : Λ) :
    ‖changeSum i x a U (spike z q) n y‖ ≤ 5658248 := by
  refine (local_change U i x a hk hn _ y).trans ?_
  linarith only [occupation_bound U z hq hk hn (x + unitStep i),occupation_bound U z hq hk hn x]

end Estimates

theorem constant_evolve (i : Fin 4) (x : Λ) (X : Y) (n : ℕ) :
    Variation i x (fun U ↦ evolve U 0 n X) (fun a U ↦ hit i x a U X n) := by
  induction n with
  | zero =>
    simp only [evolve_zero,hit]
    exact ⟨fun _ ↦ continuous_const,fun _ _ ↦ continuous_const,
      fun _ _ _ _ ↦ hasDerivAt_const _ _⟩
  | succ n ih =>
    simp only [evolve_succ,hit]
    exact ih.step 0

theorem constant_green (i : Fin 4) (x : Λ) (X : Y) (n : ℕ) :
    Variation i x (fun U ↦ resolver U n X) (fun a U ↦ changeSum i x a U X n) where
  cont y := by
    simp only [resolver_val,primitive,Pi.smul_apply,Finset.sum_apply]
    exact (continuous_finsetSum _ fun m _ ↦ (constant_evolve i x X m).cont y).const_smul
      (1/16:ℝ)
  dot a y := by
    simp only [changeSum,Pi.smul_apply,Finset.sum_apply]
    exact (continuous_finsetSum _ fun m _ ↦ (constant_evolve i x X m).dot a y).const_smul
      (1/16:ℝ)
  deriv a s U y := by
    simp only [resolver_val,primitive,changeSum,Pi.smul_apply,Finset.sum_apply]
    have hd := HasDerivAt.fun_sum (u := range n)
      (A := fun m z ↦ evolve (moved i x a z U) 0 m X y)
      (fun m _ ↦ (constant_evolve i x X m).deriv a s U y)
    exact hd.const_smul (1/16:ℝ)

def BoundedTest (i : Fin 4) (x : Λ) (b c : ℝ) (f : Ω → ℍ) :=
  ∃ df : Fin 3 → Ω → ℍ, Test i x f df ∧ (∀ U, ‖f U‖ ≤ b) ∧ (∀ a U, ‖df a U‖ ≤ c)

section Algebra

variable {i : Fin 4} {x : Site4D N} {b c p q : ℝ}
variable {f g : (Link4D N → SU2Group) → ℍ}

theorem BoundedTest.fixed (v : ℍ) (hv : ‖v‖ = 1) :
    BoundedTest i x 1 0 (fun _ ↦ v) :=
  ⟨fun _ _ ↦ 0,⟨continuous_const,fun _ ↦ continuous_const,
    fun _ _ _ ↦ hasDerivAt_const _ _⟩,fun _ ↦ hv.le,fun _ _ ↦ (norm_zero).le⟩

theorem BoundedTest.sub (hf : BoundedTest i x b c f) (hg : BoundedTest i x p q g) :
    BoundedTest i x (b+p) (c+q) (fun U ↦ f U - g U) := by
  obtain ⟨df,ht,hb,hc⟩ := hf
  obtain ⟨dg,hs,hp,hq⟩ := hg
  refine ⟨fun a U ↦ df a U - dg a U,⟨ht.cont.sub hs.cont,fun a ↦
    (ht.deriv_cont a).sub (hs.deriv_cont a),fun a s U ↦
      (ht.deriv a s U).sub (hs.deriv a s U)⟩,?_,?_⟩
  · exact fun U ↦ (norm_sub_le _ _).trans (add_le_add (hb U) (hp U))
  exact fun a U ↦ (norm_sub_le _ _).trans (add_le_add (hc a U) (hq a U))

theorem BoundedTest.mul (hf : BoundedTest i x b c f) (hg : BoundedTest i x p q g) :
    BoundedTest i x (b*p) (c*p+b*q) (fun U ↦ f U * g U) := by
  obtain ⟨df,ht,hb,hc⟩ := hf
  obtain ⟨dg,hs,hp,hq⟩ := hg
  refine ⟨fun a U ↦ df a U * g U + f U * dg a U,⟨ht.cont.mul hs.cont,fun a ↦
    ((ht.deriv_cont a).mul hs.cont).add (ht.cont.mul (hs.deriv_cont a)),fun a s U ↦
      (ht.deriv a s U).mul (hs.deriv a s U)⟩,?_,?_⟩
  · exact fun U ↦ (norm_mul _ _).le.trans
      (mul_le_mul (hb U) (hp U) (norm_nonneg _) ((norm_nonneg _).trans (hb U)))
  intro a U
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add
    (mul_le_mul (hc a U) (hp U) (norm_nonneg _) ((norm_nonneg _).trans (hc a U)))
    (mul_le_mul (hb U) (hq a U) (norm_nonneg _) ((norm_nonneg _).trans (hb U)))

theorem BoundedTest.sum_three (F : Fin 3 → Ω → ℍ)
    (hF : ∀ a, BoundedTest i x b c (F a)) :
    BoundedTest i x (3*b) (3*c) (fun U ↦ ∑ a, F a U) := by
  choose d ht hb hc using hF
  refine ⟨fun a U ↦ ∑ w, d w a U,⟨continuous_finsetSum _ fun w _ ↦ (ht w).cont,
    fun a ↦ continuous_finsetSum _ fun w _ ↦ (ht w).deriv_cont a,?_⟩,?_,?_⟩
  · intro a s U
    exact HasDerivAt.fun_sum (u := univ) (A := fun w z ↦ F w (moved i x a z U))
      (fun w _ ↦ (ht w).deriv a s U)
  · intro U
    refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ ↦ hb w U).trans_eq ?_)
    simp
  intro a U
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ ↦ hc w a U).trans_eq ?_)
  simp

end Algebra

theorem change_unit (i : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :
    ‖changeLink i x i a U y‖ ≤ 1 := by
  rw [changeLink,ite_eq_left rfl,
    WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike]
  split
  · exact (tangent_length _ _ _ _).le
  rw [norm_zero]
  norm_num

theorem link_price (i : Fin 4) (x y : Λ) : BoundedTest i x 1 1 (fun U ↦ u U i y) :=
  ⟨_,(link_varies i x i).test y,fun U ↦ (length_u U i y).le,fun a U ↦ change_unit i x a U y⟩

theorem inverse_price (i : Fin 4) (x y : Λ) :
    BoundedTest i x 1 1 (fun U ↦ (u U i y)⁻¹) := by
  have he : (fun U : Ω ↦ (u U i y)⁻¹) = fun U ↦ back U i (y + unitStep i) := by
    funext U
    rw [back,add_sub_cancel_right]
  rw [he]
  refine ⟨_,(back_varies i x i).test _,?_,?_⟩
  · intro U
    change ‖(u U i (y + unitStep i - unitStep i))⁻¹‖ ≤ 1
    rw [norm_inv,length_u,inv_one]
  intro a U
  rw [changeBack,norm_star]
  exact change_unit _ _ _ _ _

variable [∀ i, NeZero (N i)]

theorem pauli_price (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k)
    (z : Λ) (a : Fin 3) (y : Λ) :
    BoundedTest i x 841 5658248 (fun U ↦ resolver U n (pauli (z,a)) y) := by
  refine ⟨_,(constant_green i x (pauli (z,a)) n).test y,?_,?_⟩
  · intro U
    refine kernel_bound U z _ ?_ hk hn y
    rw [rotate_unit (quat_unit _),basis_length]
  intro b U
  refine derivative_bound U i x b hk hn z ?_ y
  rw [rotate_unit (quat_unit _),basis_length]

theorem stream_price (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    BoundedTest i x 10092 67919160 (fun U ↦ stream i n U x) := by
  let P (a : Fin 3) := pauli (N := N) (x,a)
  let f (a : Fin 3) (U : Ω) := retreat U i (resolver U n (P a)) x -
    advance U i (resolver U n (P a)) x
  have hf (a : Fin 3) : BoundedTest i x 1682 11319860 (f a) := by
    have hb := ((inverse_price i x (x - unitStep i)).mul
      (pauli_price i x hk hn x a (x - unitStep i))).mul (link_price i x (x - unitStep i))
    have hp := ((link_price i x x).mul
      (pauli_price i x hk hn x a (x + unitStep i))).mul (inverse_price i x x)
    have h := hb.sub hp
    norm_num at h
    simp only [f,retreat_at,advance_at,rotate_val,inv_inv]
    exact h
  have hp (a : Fin 3) : ‖P a x‖ = 1 := by
    rw [show P a = pauli (x,a) from rfl,pauli,vec,unitVector,spike_at,
      rotate_unit (quat_unit _),basis_length]
  let g (a : Fin 3) (U : Ω) := P a x * f a U - f a U * P a x
  have hg (a : Fin 3) : BoundedTest i x 3364 22639720 (g a) := by
    have hq := BoundedTest.fixed (i := i) (x := x) _ (hp a)
    have h := (hq.mul (hf a)).sub ((hf a).mul hq)
    norm_num at h
    exact h
  have hh := BoundedTest.sum_three g hg
  norm_num at hh
  exact hh

theorem spin_price (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    BoundedTest i x 10092 67929252 (fun U ↦ stream i n U x * u U i x) := by
  have h := (stream_price i x hk hn).mul (link_price i x x)
  norm_num at h
  exact h

open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D (multiply)

def responseAt (i : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  deriv (fun s ↦ stream i n (moved i x a s U) x * u (moved i x a s U) i x) 0

def spinDerivative (i : Fin 4) (x : Λ) (n : ℕ) :=
  divAt i x (responseAt i x n)

theorem spin_test (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    Test i x (fun U ↦ stream i n U x * u U i x) (responseAt i x n) ∧
      ∀ a U, ‖responseAt i x n a U‖ ≤ 67929252 := by
  obtain ⟨df,ht,_,hd⟩ := spin_price i x hk hn
  have he : responseAt i x n = df := by
    funext a U
    have hf := (ht.deriv a 0 U).deriv
    rw [move_zero] at hf
    exact hf
  rw [he]
  exact ⟨ht,hd⟩

theorem derivative_cont (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    Continuous (spinDerivative i x n) := (spin_test i x hk hn).1.div_cont

theorem derivative_price (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (U : Ω) :
    |spinDerivative i x n U| ≤ 203787756 := by
  have hh (a : Fin 3) : |one i x a (responseAt i x n) U| ≤ 67929252 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [tangent_length,one_mul]
    exact (spin_test i x hk hn).2 a U
  unfold spinDerivative divAt
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ ↦ hh a).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem weighted_second_rotation (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 < t)
    (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k)
    {H : Ω → ℝ} (hc : Continuous H) (he : ∀ a s U, H (moved i x a s U) = H U) :
    (2*t) * E t N (fun U ↦ H U * D (stream i n U x) (force U i x)) =
      E t N (fun U ↦ H U * spinDerivative i x n U) := by
  have hb := multiply (spin_test i x hk hn).1 hc (Or.inl he)
  have hh := hb.ward hN ht
  have hq (U : Ω) : D (noise t U i x) (stream i n U x * u U i x) =
      D (stream i n U x) (force U i x) := by
    rw [adjoint_noise U t i (stream_pure i n U),real_inner_comm]
  simp only [real_inner_smul_right,hq] at hh
  rw [hh]
  refine congrArg (E t N) (funext fun U ↦ ?_)
  simp only [spinDerivative,divAt,one,real_inner_smul_right,mul_sum]

theorem weighted_site_bound (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 < t)
    (i : Fin 4) (x : Λ) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k)
    {H : Ω → ℝ} (hc : Continuous H) (he : ∀ a s U, H (moved i x a s U) = H U) :
    (2*t) * |E t N (fun U ↦ H U * D (stream i n U x) (force U i x))| ≤
      203787756 * E t N (fun U ↦ |H U|) := by
  rw [← abs_of_pos (show 0 < 2*t by positivity),← abs_mul,
    weighted_second_rotation hN ht i x hk hn hc he,← ymExpect4D_const_mul]
  refine dominate t (hc.mul (derivative_cont i x hk hn)) (continuous_const.mul hc.abs) ?_
  intro U
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (derivative_price i x hk hn U) (abs_nonneg _)

def axisDerivative (i : Fin 4) (n : ℕ) (U : Ω) := ∑ x, spinDerivative i x n U
def totalDerivative (n : ℕ) (U : Ω) := ∑ i, axisDerivative i n U

theorem axis_cont (i : Fin 4) {k n : ℕ}
    (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    Continuous (axisDerivative (N := N) i n) :=
  continuous_finsetSum _ fun x _ ↦ derivative_cont i x hk hn

theorem total_cont {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    Continuous (totalDerivative (N := N) n) :=
  continuous_finsetSum _ fun i _ ↦ axis_cont i hk hn

theorem total_price {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) (U : Ω) :
    |totalDerivative n U| ≤ 815151024 * V := by
  have he (i : Fin 4) : |axisDerivative i n U| ≤ 203787756 * V := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦
      derivative_price i x hk hn U).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ he i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem torque_identity (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 < t)
    (i : Fin 4) {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    2*t * E t N (torque i n) = E t N (axisDerivative i n) := by
  let f (x : Λ) (U : Ω) := D (stream i n U x) (force U i x)
  have hc := continuous_charPlaq G su2FundRep
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    (TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D.stream_cont i n x).inner
      (force_cont i x)
  unfold torque pairing axisDerivative
  rw [ymExpect4D_sum hc t univ f hf,mul_sum,
    ymExpect4D_sum hc t univ (fun x ↦ spinDerivative i x n)
      (fun x _ ↦ derivative_cont i x hk hn)]
  refine sum_congr rfl fun x _ ↦ ?_
  simpa only [one_mul] using weighted_second_rotation hN ht i x hk hn
    (H := fun _ ↦ 1) continuous_const (fun _ _ _ ↦ rfl)

theorem work_identity (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 < t)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    2*t * E t N (work n) = E t N (totalDerivative n) := by
  have hc := continuous_charPlaq G su2FundRep
  unfold work totalDerivative
  rw [ymExpect4D_sum hc t univ (fun i ↦ torque i n) (fun i _ ↦ torque_cont i n),
    ymExpect4D_sum hc t univ (fun i ↦ axisDerivative i n) (fun i _ ↦ axis_cont i hk hn),mul_sum]
  exact sum_congr rfl fun i _ ↦ torque_identity hN ht i hk hn

theorem work_bound (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 < t)
    {k n : ℕ} (hk : ∀ j, 2 ^ k ≤ N j) (hn : n ≤ 16 * 4 ^ k) :
    2*t * |E t N (work n)| ≤ 815151024 * V := by
  rw [← abs_of_pos (show 0 < 2*t by positivity),← abs_mul,work_identity hN ht hk hn]
  refine (dominate t (total_cont hk hn) (g := fun _ ↦ 815151024 * V)
    continuous_const (total_price hk hn)).trans_eq ?_
  exact ymExpect4D_const G (continuous_charPlaq G su2FundRep) _ _ _

open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
  (pin pin_val)
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
  renaming contact → siteContact
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
  (trace_green vector_sum)
open Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D
  (scalar_at scalar initial_split green_cont polarized angular angular_cont residual)

theorem contact_bound (U : Ω) (z : Λ) (i j : Fin 4) {k n : ℕ}
    (hk : ∀ r, 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) :
    |siteContact z i j n U| ≤ 174 := by
  let T := fun x a ↦ pin z (rise U i (vector j x a U))
  have hh (a : Fin 3) : ∑ x, size (T x a) ≤ 2 := by
    have hx (x : Λ) : size (T x a) ≤
        ‖vector j x a U (z+unitStep i)‖ + ‖vector j x a U z‖ := by
      unfold T
      rw [pin_val,
        HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D.spike_size,
        rise_apply,Pi.sub_apply]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [advance_at,rotate_unit (length_u _ _ _)]
    refine (sum_le_sum fun x _ ↦ hx x).trans_eq ?_
    rw [sum_add_distrib,vector_sum,vector_sum,one_add_one_eq_two]
  unfold siteContact axisContact
  rw [Fintype.sum_prod_type]
  exact (trace_green U i j hk hn T hh).trans_eq (by norm_num)

theorem contact_regular (z : Λ) (i j : Fin 4) (n : ℕ) :
    Continuous (siteContact z i j n) := by
  have he := funext (fun U : Ω ↦ scalar_at U z i j n)
  rw [he]
  refine continuous_finsetSum _ fun a _ ↦ ?_
  let X := fun U : Ω ↦ resolver U n (pauli (z,a))
  let Z := fun U : Ω ↦ fall U i (X U)
  exact pairing_cont (X := fun _ ↦ pauli (z,a)) (Z := fun U ↦ rise U i (Z U))
    (fun _ ↦ continuous_const) (rise_cont (X := Z)
      (fall_cont (X := X) (green_cont _ _) i) i)

theorem scalar_cont (i j : Fin 4) (n : ℕ) : Continuous (scalar (N := N) i j n) :=
  continuous_finsetSum _ fun z _ ↦
    ((continuous_face i j z).norm.pow 2).mul (contact_regular z i j n)

theorem scalar_price (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i j : Fin 4)
    {k n : ℕ} (hk : ∀ r, 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) :
    t * |E t N (scalar i j n)| ≤ 522 * V := by
  have hc : Continuous (fun U : Ω ↦ 174 * mass (face U i j)) :=
    continuous_const.mul (face_mass_cont i j)
  have hb (U : Ω) : |scalar i j n U| ≤ 174 * mass (face U i j) := by
    rw [scalar,mass,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [lossAt,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right (contact_bound U z i j hk hn) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (dominate t (scalar_cont _ _ _) hc hb) ht.le).trans ?_
  rw [ymExpect4D_const_mul,mul_left_comm]
  linarith only [faces_mean he ht i j]

def lossContact (n : ℕ) (U : Ω) :=
  ∑ s : Plane, (scalar s.val.1 s.val.2 n U + scalar s.val.2 s.val.1 n U)

def initial (n : ℕ) (U : Ω) :=
  ∑ s : Plane,
    (initialCorrection s.val.1 s.val.2 n U + initialCorrection s.val.2 s.val.1 n U)

theorem lossContact_cont (n : ℕ) : Continuous (lossContact (N := N) n) :=
  continuous_finsetSum _ fun _ _ ↦ (scalar_cont _ _ _).add (scalar_cont _ _ _)

theorem lossContact_bound (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {k n : ℕ} (hk : ∀ r, 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) :
    t * |E t N (lossContact n)| ≤ 6264 * V := by
  let f (s : Plane) (U : Ω) := scalar s.val.1 s.val.2 n U + scalar s.val.2 s.val.1 n U
  have hf (s : Plane) (_ : s ∈ univ) : Continuous (f s) :=
    (scalar_cont _ _ _).add (scalar_cont _ _ _)
  have hc := continuous_charPlaq G su2FundRep
  have hh (s : Plane) : t * |E t N (f s)| ≤ 1044 * V := by
    unfold f
    rw [ymExpect4D_add G hc t N (scalar_cont _ _ _) (scalar_cont _ _ _)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht.le).trans ?_
    rw [mul_add]
    exact (add_le_add (scalar_price he ht _ _ hk hn)
      (scalar_price he ht _ _ hk hn)).trans_eq (by ring)
  unfold lossContact
  rw [ymExpect4D_sum hc t univ f hf]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun s _ ↦ hh s).trans_eq ?_
  rw [sum_planes]
  ring

theorem first_identity (n : ℕ) (U : Ω) :
    initial n U = (1/2:ℝ) * (angular n U - lossContact n U) := by
  have hh := TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D.correction_split n U
  have he : correction n U = initial n U + residual n U + (1/2:ℝ) * lossContact n U := by
    unfold correction initial TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D.residual
      lossContact
    rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    unfold extra
    ring
  linarith only [hh,he]

theorem first_mean (n : ℕ) (t : ℝ) :
    E t N (initial n) = E t N (work n) / 4 - E t N (lossContact n) / 2 := by
  have hh := spin_force (N := N) n t (H := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp only [one_mul] at hh
  have h : initial (N := N) n = fun U ↦ (1/2:ℝ) * (angular n U - lossContact n U) :=
    funext (first_identity n)
  rw [h,ymExpect4D_const_mul,ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N
    (angular_cont n) (lossContact_cont n),hh]
  ring

theorem first_bound (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {k n : ℕ} (hk : ∀ r, 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) :
    t * |E t N (initial n)| ≤ 101897010 * V := by
  rw [first_mean]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le).trans ?_
  rw [abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [work_bound (even_lower he) ht hk hn,lossContact_bound he ht hk hn]

open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (higher nonlinear bareHigher)

def rotated (N : Fin 4 → ℕ) [∀ r, NeZero (N r)] (n : ℕ) (t : ℝ) :=
  E t N (bareHigher n) + E t N (residual n) / (2*t) +
    E t N (totalDerivative n) / (16*t^2)

theorem higher_rotated (hN : ∀ r, 2 ≤ N r) {t : ℝ} (ht : 0 < t)
    {k j : ℕ} (hk : ∀ r, 2 ^ k ≤ N r) (hn : depth j t + depth j t ≤ 16 * 4 ^ k) :
    higher N j t = rotated N (depth j t + depth j t) t := by
  dsimp only [higher,rotated]
  rw [mean_correction,← work_identity hN ht hk hn]
  field_simp
  ring

theorem signed_rotation {L j k : ℕ} [NeZero L] (hL : 2 ≤ L)
    {t : ℝ} (ht : 0 < t) (hk : 2 ^ k ≤ L) (hn : depth j t + depth j t ≤ 16 * 4 ^ k) :
    nonlinear L j t = rotated (boxFull4D L) (depth j t + depth j t) t -
      2 * rotated (boxHalf4D L) (depth j t + depth j t) t := by
  have hh (i : Fin 4) : 2 ≤ boxHalf4D L i ∧ 2 ^ k ≤ boxHalf4D L i := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) : 2 ≤ boxFull4D L i ∧ 2 ^ k ≤ boxFull4D L i := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  rw [nonlinear,higher_rotated (N := boxFull4D L) (fun i ↦ (hf i).1)
    ht (fun i ↦ (hf i).2) hn,higher_rotated (N := boxHalf4D L)
      (fun i ↦ (hh i).1) ht (fun i ↦ (hh i).2) hn]

end
end Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D
