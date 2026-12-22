/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D

/-!
# The full time sum for a transverse tangent insertion

Use normality in a single direction. The squared mass of the
backwards difference of a transported field equals that of its
forward difference. Thus each source made by one derivative is
bounded by the square root of the full covariant Dirichlet energy.

For the time sum of responses this gives a bound for every
background and every truncation. It holds separately for each
Pauli rotation, including fields with a singular covariant
Laplacian. The trace contribution left after time zero is bounded
uniformly per site.
-/

namespace Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (tangent_length)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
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

theorem reversed_step (U : Ω) (d : Λ) (i : Fin 4) (X : Y) (x : Λ) :
    ‖down U i d X x‖ = ‖grad U d i X (x - unitStep i)‖ := by
  have he : u U i (x - unitStep i) * down U i d X x * u U i (x - unitStep i + d) =
      -grad U d i X (x - unitStep i) := by
    rw [down,comm_val,back,back,grad,← sub_eq_add_neg,add_sub_right_comm,
      sub_add_cancel,mul_sub,← mul_assoc,mul_inv_cancel₀ (u_ne _ _ _),one_mul,
      sub_mul,mul_assoc (u U i _) (X _ * _) _,mul_assoc (X _),inv_mul_cancel₀ (u_ne _ _ _),
      mul_one,neg_sub]
  simpa only [norm_mul,length_u,one_mul,mul_one,norm_neg] using congrArg norm he

variable [∀ i, NeZero (N i)]

theorem normal (U : Ω) (d : Λ) (i : Fin 4) (X : Y) :
    mass (down U i d X) = along U d i X := by
  simp only [mass,reversed_step,along]
  exact shift_left (fun y ↦ ‖grad U d i X y‖^2) (unitStep i)

theorem against_source (U : Ω) (d : Λ) (i : Fin 4) (X Z : Y) :
    pairing (up U i d Z) X ^ 2 ≤ mass Z * energy U (unitStep i + d) X := by
  rw [dual]
  refine (cauchy _ _).trans (mul_le_mul_of_nonneg_left ?_ (mass_nn Z))
  rw [normal,energy]
  exact single_le_sum (f := fun k ↦ along U (unitStep i + d) k X)
    (fun _ _ ↦ mass_nn _) (mem_univ i)

theorem identity (X : Y) : pairing X X = mass X := by
  simp only [mass,pairing,real_inner_self_eq_norm_sq]

theorem step_nonneg (U : Ω) (d : Λ) (X : Y) :
    0 ≤ pairing X (heatStep U d X) := by
  rw [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,pairing_sub_right,
    pairing_smul,identity,lap4_energy]
  have h := sum_le_sum (s := univ) fun i _ ↦ component_bound U d i X
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold energy
  linarith only [h]

theorem even_overlap (U : Ω) (d : Λ) (X : Y) (n : ℕ) :
    pairing X (evolve U d (n+n) X) = mass (evolve U d n X) := by
  rw [evolve_add,evolve_symm,identity]

theorem odd_overlap (U : Ω) (d : Λ) (X : Y) (n : ℕ) :
    pairing X (evolve U d (n+n+1) X) =
      pairing (evolve U d n X) (heatStep U d (evolve U d n X)) := by
  rw [Nat.add_assoc,evolve_add,evolve_symm,evolve_succ]

theorem heat_nonneg (U : Ω) (d : Λ) (X : Y) (n : ℕ) :
    0 ≤ pairing X (evolve U d n X) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [even_overlap]
    exact mass_nn _
  · rw [two_mul,odd_overlap]
    exact step_nonneg _ _ _

theorem heat_decreases (U : Ω) (d : Λ) (X : Y) (n : ℕ) :
    pairing X (evolve U d (n+1) X) ≤ pairing X (evolve U d n X) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [odd_overlap,even_overlap,heatStep,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.smul_apply,pairing_sub_right,pairing_smul,identity,lap4_energy]
    exact sub_le_self _ (mul_nonneg (by norm_num) (energy_nn _ _ _))
  · rw [two_mul,show k+k+1+1 = (k+1)+(k+1) by omega,even_overlap,odd_overlap,evolve_succ]
    have h := dissipation4 U d (evolve U d k X)
    have he (W : Y) : pairing W (heatStep U d W) = mass W - (1/16 : ℝ) * energy U d W := by
      rw [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
        pairing_sub_right,pairing_smul,identity,lap4_energy]
    rw [he]
    linarith only [h]

def primitive (U : Ω) (d : Λ) (n : ℕ) (X : Y) :=
  (1/16 : ℝ) • ∑ k ∈ range n, evolve U d k X

omit [∀ i, NeZero (N i)] in
theorem lap_primitive (U : Ω) (d : Λ) (n : ℕ) (X : Y) :
    lap4 U d (primitive U d n X) = X - evolve U d n X := by
  induction n with
  | zero => simp [primitive,evolve_zero]
  | succ n ih =>
    rw [primitive,sum_range_succ,smul_add,← primitive,map_add,ih,map_smul,evolve_succ]
    simp only [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply]
    abel

theorem primitive_pair (U : Ω) (d : Λ) (n : ℕ) (X Z : Y) :
    pairing Z (primitive U d n X) =
      (1/16 : ℝ) * ∑ k ∈ range n, pairing Z (evolve U d k X) := by
  rw [primitive,pairing_smul,pairing_sum]

theorem primitive_energy (U : Ω) (d : Λ) (n : ℕ) (X : Y) :
    energy U d (primitive U d n X) ≤ pairing X (primitive U d n X) := by
  have he : 0 ≤ pairing (primitive U d n X) (evolve U d n X) := by
    rw [pairing_symm,primitive_pair]
    refine mul_nonneg (by norm_num) (sum_nonneg fun m _ ↦ ?_)
    rw [← evolve_symm,← evolve_add]
    exact heat_nonneg _ _ _ _
  rw [← lap4_energy,lap_primitive,pairing_sub_right,pairing_symm _ X]
  exact sub_le_self _ he

theorem gradient_primitive (U : Ω) (d : Λ) (i : Fin 4) (n : ℕ) (Z : Y) :
    pairing (up U i d Z) (primitive U (unitStep i + d) n (up U i d Z)) ≤ mass Z := by
  have h₁ := primitive_energy U (unitStep i + d) n (up U i d Z)
  have h₂ := against_source U d i (primitive U (unitStep i + d) n (up U i d Z)) Z
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (mass_nn _))
  by_contra! h
  have hp := lt_of_le_of_lt (mass_nn _) h
  exact (not_lt_of_ge h₃) (by rw [sq]; exact mul_lt_mul_of_pos_right h hp)

theorem bump_unit (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) : mass (bump j x a U) = 1 := by
  rw [← identity]
  change pairing (spike x (rotationTangent j x a U)) (spike x (rotationTangent j x a U)) = 1
  rw [spike_pair,spike_at,real_inner_self_eq_norm_sq,tangent_length,one_pow]

theorem single_trace (U : Ω) (i j : Fin 4) (x : Λ) (a : Fin 3) (n : ℕ) :
    ∑ m ∈ range n, pairing (initial i j x a U) (direct i j x m a U) ≤ 16 := by
  have h := gradient_primitive U (unitStep j) i n (bump j x a U)
  rw [primitive_pair,bump_unit] at h
  unfold direct initial
  linarith only [h]

theorem trace_nn (U : Ω) (i j : Fin 4) (m : ℕ) : 0 ≤ fixedTrace i j m U :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ heat_nonneg _ _ _ _

theorem trace_decrease (U : Ω) (i j : Fin 4) :
    Antitone (fun m ↦ fixedTrace i j m U) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ heat_decreases _ _ _ _

theorem trace_sum (U : Ω) (i j : Fin 4) (n : ℕ) :
    ∑ m ∈ range n, fixedTrace i j m U ≤ 48 * V := by
  unfold fixedTrace
  rw [sum_comm]
  have h (x : Λ) :
      ∑ m ∈ range n, ∑ a, pairing (initial i j x a U) (direct i j x m a U) ≤ 48 := by
    rw [sum_comm]
    refine (sum_le_sum fun a _ ↦ single_trace U i j x a n).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  refine (sum_le_sum fun x _ ↦ h x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem trace_at_time (U : Ω) (i j : Fin 4) (m : ℕ) :
    ((m : ℝ) + 1) * fixedTrace i j m U ≤ 48 * V := by
  have h := sum_le_sum (s := range (m+1)) fun k hk ↦
    trace_decrease U i j (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at h
  exact h.trans (trace_sum _ _ _ _)

theorem initial_mass (hN : ∀ i, 2 ≤ N i) (U : Ω) (i j : Fin 4) (x : Λ) (a : Fin 3) :
    mass (initial i j x a U) = 2 := by
  rw [← identity,initial,dual]
  change pairing (spike x (rotationTangent j x a U))
    (axis i j U (spike x (rotationTangent j x a U))) = 2
  rw [spike_pair,axis_diag hN,real_inner_smul_right,real_inner_self_eq_norm_sq,tangent_length]
  norm_num

theorem trace_zero (hN : ∀ i, 2 ≤ N i) (U : Ω) (i j : Fin 4) :
    fixedTrace i j 0 U = 6 * V := by
  simp only [fixedTrace,direct,evolve_zero,identity,initial_mass hN,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem trace_after_zero (hN : ∀ i, 2 ≤ N i) (U : Ω) (i j : Fin 4) (n : ℕ) :
    ∑ m ∈ range n, fixedTrace i j (m+1) U ≤ 42 * V := by
  have h := trace_sum U i j (n+1)
  rw [sum_range_succ',trace_zero hN] at h
  linarith only [h]

theorem integrated_trace (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (t : ℝ) (n : ℕ) :
    ∑ m ∈ range n, E t N (fixedTrace i j (m+1)) ≤ 42 * V := by
  have hc := continuous_charPlaq G su2FundRep
  let f := fun m ↦ fixedTrace (N := N) i j (m+1)
  have hf (m : ℕ) (_ : m ∈ range n) : Continuous (f m) := fixed_cont h _
  have he := ymExpect4D_mono G hc t N
    (F := fun U ↦ ∑ m ∈ range n, f m U) (F' := fun _ ↦ 42 * V)
    (continuous_finsetSum _ hf) continuous_const (fun U ↦ trace_after_zero hN U i j n)
  rw [ymExpect4D_const G hc,Peristrophe.ymExpect4D_sum hc t (range n) f hf] at he
  exact he

theorem trace_summable (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    Summable (fun m ↦ E t N (fixedTrace i j (m+1))) := by
  refine summable_of_sum_range_le (c := 42 * V) (fun m ↦ ?_) (integrated_trace hN h t)
  have hc := continuous_charPlaq G su2FundRep
  have he := ymExpect4D_mono G hc t N (F := fun _ ↦ (0 : ℝ))
    continuous_const (fixed_cont h (m+1)) (fun U ↦ trace_nn U i j _)
  rwa [ymExpect4D_const G hc] at he

end
end Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D
