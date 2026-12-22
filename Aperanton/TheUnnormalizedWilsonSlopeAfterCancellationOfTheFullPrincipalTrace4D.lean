/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D

/-!
# The signed Wilson slope after the adjoint Green sum

Use the same adjoint potential in the curvature equation and in the
link variation under the Wilson law. This yields the exact action
on a single box. Its first term is 9V/(2t). The terminal trace and
the terminal magnetic energy have summable bounds including the
exceptional configurations and the entire volume.

Take the comparison of the two periodic boxes. What remains inside
the integral is the square of the plaquette loss, the pairing with
the quadratic source, the change in the initial magnetic insertion
and the change in the covariant transport.
-/

namespace Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D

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

def fourthPart (i j : Fin 4) (U : Ω) := ∑ x, lossAt U i j x ^ 2 / 4

def cubicPart (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (quadraticSource U i j) (potential i j n U)

def terminalPart (i j : Fin 4) (n : ℕ) (U : Ω) :=
  mass (evolve U 0 n (magnetic U i j))

theorem loss_identity (U : Ω) (i j : Fin 4) :
    mass (face U i j) = mass (magnetic U i j) + fourthPart i j U := by
  unfold mass fourthPart
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ magnetic_square U i j x

omit [∀ i, NeZero (N i)] in
theorem reverse_potential (i j : Fin 4) (n : ℕ) (U : Ω) :
    potential j i n U = -potential i j n U := by
  rw [potential,magnetic_anti,map_neg,potential]

theorem lap_symmetric (U : Ω) (X Z : Y) :
    pairing (lap4 U 0 X) Z = pairing X (lap4 U 0 Z) := by
  rw [pairing_symm,square_form,square_form]
  exact sum_congr rfl fun _ _ ↦ pairing_symm _ _

theorem test_lap (U : Ω) (i j : Fin 4) (n : ℕ) :
    pairing (lap4 U 0 (magnetic U i j)) (potential i j (n+n) U) =
      mass (magnetic U i j) - terminalPart i j n U := by
  rw [lap_symmetric,potential,resolver_val,lap_primitive,pairing_sub_right,
    identity,even_overlap,terminalPart]

theorem test_rhs (U : Ω) (i j : Fin 4) (n : ℕ) :
    pairing (lap4 U 0 (magnetic U i j)) (potential i j n U) =
      directional i j n U + directional j i n U + cubicPart i j n U := by
  rw [adjoint_curl,pairing_symm,pairing_add_right,pairing_sub_right,
    pairing_symm _ (rise U i _),pairing_symm _ (rise U j _),pairing_symm _ (quadraticSource _ _ _),
    directional,directional,cubicPart,reverse_potential i j]
  simp only [pairing,Pi.neg_apply,inner_neg_right,sum_neg_distrib,sub_eq_add_neg]

theorem one_plane (U : Ω) (i j : Fin 4) (n : ℕ) :
    mass (face U i j) = (directional i j (n+n) U + directional j i (n+n) U) +
      (fourthPart i j U + cubicPart i j (n+n) U) + terminalPart i j n U := by
  linarith only [test_lap U i j n,test_rhs U i j (n+n),loss_identity U i j]

def bareHigher (n : ℕ) (U : Ω) :=
  ∑ p : Plane, (fourthPart p.val.1 p.val.2 U + cubicPart p.val.1 p.val.2 n U)

def residue (n : ℕ) (U : Ω) :=
  ∑ p : Plane, terminalPart p.val.1 p.val.2 n U

theorem action_split (n : ℕ) (U : Ω) :
    12 * V - plaqSum χ U =
      directions (n+n) U + bareHigher (n+n) U + residue n U := by
  rw [← sum_faces,directions,bareHigher,residue,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ one_plane U p.val.1 p.val.2 n

theorem higher_cont (n : ℕ) : Continuous (bareHigher (N := N) n) := by
  refine continuous_finsetSum _ fun p _ ↦ Continuous.add ?_ ?_
  · exact continuous_finsetSum _ fun x _ ↦
      ((((continuous_face _ _ x).norm.pow 2).pow 2).div_const 4)
  · exact pairing_cont (X := fun U ↦ quadraticSource U p.val.1 p.val.2)
      (Z := potential p.val.1 p.val.2 n) (quadratic_cont _ _) (potential_cont _ _ _)

theorem residue_cont (n : ℕ) : Continuous (residue (N := N) n) :=
  continuous_finsetSum _ fun p _ ↦
    mass_cont (X := fun U ↦ evolve U 0 n (magnetic U p.val.1 p.val.2))
      (evolve_cont (X := fun U ↦ magnetic U p.val.1 p.val.2) (magnetic_cont _ _) _ _)

theorem residue_bound (U : Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |residue (depth j t) U| ≤
      24 * V * (Real.exp (-30 * j) + exception (radius j) t U) := by
  have hb (i k : Fin 4) : mass (magnetic U i k) ≤ 4 * V :=
    (sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (magnetic_bound U i k x) 2).trans
      (face_size U i k)
  have he (p : Plane) : |terminalPart p.val.1 p.val.2 (depth j t) U| ≤
      4 * V * (Real.exp (-30 * j) + exception (radius j) t U) := by
    rw [terminalPart,abs_of_nonneg (mass_nn _),mul_comm (4 * V)]
    exact (adjoint_all U j ht (magnetic_pure U _ _)).trans
      (mul_le_mul_of_nonneg_left (hb _ _)
        (add_nonneg (Real.exp_pos _).le (exception_nn _ _ _)))
  unfold residue
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦ he p).trans_eq ?_)
  rw [sum_planes]
  ring

theorem residue_saving (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    |E t N (residue (depth j t))| ≤ 24 * traceError B j := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Ω ↦ Real.exp (-30 * j)) := continuous_const
  have hb := exception_cont (N := N) (radius j) ht
  have hg : Continuous (fun U : Ω ↦ 24 * V * (Real.exp (-30 * j) + exception (radius j) t U)) :=
    continuous_const.mul (ha.add hb)
  refine (dominate t (residue_cont _) hg (fun U ↦ residue_bound U j ht)).trans ?_
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N ha hb,ymExpect4D_const G hc]
  have he : Real.exp (-30 * j) + E t N (exception (radius j) t) ≤
      (1 + (B : ℝ)^4) * Real.exp (j * (-30 : ℝ)) := by
    rw [add_mul,one_mul,mul_comm (-30 : ℝ)]
    exact add_le_add le_rfl (small_exception hN hk hv ht)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 24 * V)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume_le hv) (by norm_num : (0 : ℝ) ≤ 24))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (24 : ℝ),mul_mul_mul_comm ((B : ℝ)^4),← Real.exp_add,traceError]
  ring_nf


theorem mean_split (n : ℕ) (t : ℝ) :
    12 * V - E t N (plaqSum χ) =
      E t N (directions (n+n)) + E t N (bareHigher (n+n)) + E t N (residue n) := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Ω ↦ 12 * V) := continuous_const
  have hb : Continuous (fun U : Ω ↦ directions (n+n) U + bareHigher (n+n) U) :=
    (directions_cont _).add (higher_cont _)
  have he := congrArg (E t N) (funext (action_split (N := N) n))
  rw [ymExpect4D_sub G hc t N ha (Klitys.continuous_plaqSum hc),ymExpect4D_const G hc,
    ymExpect4D_add G hc t N hb (residue_cont n),
    ymExpect4D_add G hc t N (directions_cont _) (higher_cont _)] at he
  exact he

def higher (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) (t : ℝ) :=
  let n := depth j t
  E t N (bareHigher (n+n)) + E t N (correction (n+n)) / (2*t)

theorem mean_action (hN : ∀ i, 2 ≤ N i) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    E t N (plaqSum χ) =
      12 * V - mainContact N j t / (2*t) - higher N j t - E t N (residue (depth j t)) := by
  let n := depth j t
  have hw : E t N (directions (n+n)) =
      (mainContact N j t + E t N (correction (n+n))) / (2*t) := by
    rw [eq_div_iff (by positivity),mul_comm]
    exact response hN _ ht
  have he := mean_split (N := N) n t
  rw [hw,add_div] at he
  unfold higher
  change _ = 12 * V - mainContact N j t / (2*t) -
    (E t N (bareHigher (n+n)) + E t N (correction (n+n)) / (2*t)) - E t N (residue n)
  linarith only [he]

def nonlinear (L j : ℕ) [NeZero L] (t : ℝ) :=
  higher (boxFull4D L) j t - 2 * higher (boxHalf4D L) j t

theorem signed_exact {L : ℕ} [NeZero L] (hL : 2 ≤ L) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    defectSlope χ t L - nonlinear L j t =
      (mainContact (boxFull4D L) j t - 2 * mainContact (boxHalf4D L) j t) / (2*t) +
        E t (boxFull4D L) (residue (depth j t)) -
          2 * E t (boxHalf4D L) (residue (depth j t)) := by
  have hh (i : Fin 4) : 2 ≤ boxHalf4D L i := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) : 2 ≤ boxFull4D L i := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  rw [defectSlope,nonlinear,meanActionHalf_of_pos χ t (NeZero.pos L),
    meanActionFull_of_pos χ t (NeZero.pos L),mean_action hh j ht,mean_action hf j ht,
    card_site4D_half,card_site4D_full]
  push_cast
  ring

theorem signed_residue {L j B : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    |E t (boxFull4D L) (residue (depth j t)) - 2 * E t (boxHalf4D L) (residue (depth j t))| ≤
      72 * traceError B j := by
  have hh (i : Fin 4) :
      2 ≤ boxHalf4D L i ∧ radius j ≤ boxHalf4D L i ∧ boxHalf4D L i ≤ 2 ^ j * B := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) :
      2 ≤ boxFull4D L i ∧ radius j ≤ boxFull4D L i ∧ boxFull4D L i ≤ 2 ^ j * B := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  have h₁ := residue_saving (N := boxHalf4D L) (j := j) (B := B)
    (fun i ↦ (hh i).1) (fun i ↦ (hh i).2.1) (fun i ↦ (hh i).2.2) ht
  have h₂ := residue_saving (N := boxFull4D L) (j := j) (B := B)
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2) ht
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]


theorem signed_error {L j B : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : 0 < t) :
    |defectSlope χ t L - nonlinear L j t| ≤ (27 / (2*t) + 72) * traceError B j := by
  rw [signed_exact hL j ht,add_sub_assoc,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (signed_residue hL hk hv ht.le))
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*t),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (signed_bound hL hk hv ht.le) (by positivity)

/-- Uniform, with the entire box volume included. -/
theorem signed_uniform {L j B : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 10 ≤ t) :
    |defectSlope χ t L - nonlinear L j t| ≤ 207 * traceError B j := by
  have ht' : 0 < t := by linarith
  refine (signed_error hL hk hv ht').trans (mul_le_mul_of_nonneg_right ?_
    (by unfold traceError; positivity))
  have he : 27 / (2*t) ≤ 135 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith only [he]

theorem signed_summable {L : ℕ → ℕ} [∀ j, NeZero (L j)] {t : ℕ → ℝ} {B : ℕ}
    (h : ∀ᶠ j in Filter.atTop, 2 ≤ L j ∧ radius j ≤ L j ∧
      2 * L j ≤ 2 ^ j * B ∧ 1 / 10 ≤ t j) :
    Summable (fun j ↦ |defectSlope χ (t j) (L j) - nonlinear (L j) j (t j)|) := by
  apply Summable.of_norm_bounded_eventually ((summable_traceError B).mul_left 207)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with j hj
  rw [Real.norm_eq_abs,abs_abs]
  exact signed_uniform hj.1 hj.2.1 hj.2.2.1 hj.2.2.2

end
end Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
