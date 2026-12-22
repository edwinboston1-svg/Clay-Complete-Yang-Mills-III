/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D

/-!
# Exact link response of the Wilson magnetic field in the adjoint frame

Take the three right Pauli derivatives at one link. In the frame
at the starting site the infinitesimal generator is conjugated by
that link. Its contribution to the curvature is the ordinary
adjoint difference plus a term containing the plaquette minus one.

Differentiate the entire finite Green sum as well as the magnetic
field. The integration by parts on the Wilson law gives three
terms. The principal trace is the one computed for all adjoint
heat times, the initial correction sees the closed plaquette, and
the transport correction contains one differentiated heat step at
each possible place.
-/

namespace Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D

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

def vector (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :=
  unitVector (fun y ↦ U (y,j)) x a

theorem vector_at (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :
    vector j x a U x = rotate (u U j x) (basis a) := spike_at _ _

theorem vector_dot (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :
    vector j x a U y = changeLink j x j a U y * (u U j y)⁻¹ := by
  rw [changeLink,ite_eq_left rfl,
    WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source]
  by_cases h : y = x
  · subst y
    rw [spike_at,vector_at,rotationTangent,rotate_val]
  rw [vector,unitVector,spike,ite_eq_right h,spike,ite_eq_right h,zero_mul]

theorem vector_cont (j : Fin 4) (x : Λ) (a : Fin 3) (y : Λ) :
    Continuous (fun U : Ω ↦ vector j x a U y) := by
  simp_rw [vector_dot]
  exact ((link_varies j x j).dot a y).mul (inv_cont_u j y)

theorem link_dot (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :
    changeLink j x j a U y = vector j x a U y * u U j y := by
  rw [vector_dot,mul_assoc,inv_mul_cancel₀ (u_ne _ _ _),mul_one]

theorem back_dot (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :
    star (changeLink j x j a U y) = -((u U j y)⁻¹ * vector j x a U y) := by
  have hs : star (basis a) = -basis a := by
    fin_cases a <;> apply Quaternion.ext <;> norm_num [basis]
  rw [changeLink,ite_eq_left rfl,
    WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source]
  by_cases h : y = x
  · subst y
    rw [spike_at,vector_at,rotationTangent,star_mul,hs,rotate_val,
      ← mul_assoc,← mul_assoc,inv_mul_cancel₀ (u_ne _ _ _),one_mul,
      unit_star (length_u _ _ _),neg_mul]
  rw [vector,unitVector,spike,ite_eq_right h,star_zero,spike,ite_eq_right h,mul_zero,neg_zero]

theorem inverse_derivative (j : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) (y : Λ) :
    HasDerivAt (fun z ↦ (u (moved j x a z U) j y)⁻¹)
      (-((u (moved j x a s U) j y)⁻¹ * vector j x a (moved j x a s U) y)) s := by
  have he := (back_varies j x j).deriv a s U (y+unitStep j)
  simpa only [back,changeBack,add_sub_cancel_right,back_dot] using he

def squareChange (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :=
  advance U i (vector j x a U) y * squareQ U i j y -
    squareQ U i j y * vector j x a U y

theorem square_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    Variation j x (fun U ↦ squareQ U i j) (squareChange i j x) where
  cont := square_cont i j
  dot a y :=
    ((adv_cont (X := vector j x a) (vector_cont j x a) i y).mul
      (square_cont i j y)).sub ((square_cont i j y).mul (vector_cont j x a y))
  deriv a s U y := by
    have hi (z : ℝ) (w : Λ) : u (moved j x a z U) i w = u U i w := by
      rw [u,← off_move j x a z U w i h]
      rfl
    have hd := (link_varies j x j).deriv a s U (y+unitStep i)
    have hf := inverse_derivative j x a s U y
    have he := ((hasDerivAt_const s (u U i y)).mul hd).mul
      ((hasDerivAt_const s (u U i (y+unitStep j))⁻¹).mul hf)
    simp only [squareChange,square_formula,mul_inv_rev,advance_at,rotate_val,hi]
    refine he.congr_deriv ?_
    simp only [Pi.mul_apply,zero_mul,zero_add,link_dot,mul_neg,mul_assoc,
      inv_mul_cancel_left₀ (u_ne U i y),sub_eq_add_neg]

def bend (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :=
  (advance U i (vector j x a U) y * (squareQ U i j y - 1) -
    (squareQ U i j y - 1) * vector j x a U y).im

def magneticChange (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :=
  rise U i (vector j x a U) + bend i j x a U

theorem magnetic_change_at (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :
    magneticChange i j x a U y = imaginary (squareChange i j x a U y) := by
  have hv : Traceless (vector j x a U) := vector_pure _ _ _
  have hr := pure_rise U i hv y
  have hi : (rise U i (vector j x a U) y).im = rise U i (vector j x a U) y := by
    simpa only [hr,Quaternion.coe_zero,zero_add] using
      Quaternion.re_add_im (rise U i (vector j x a U) y)
  have he : squareChange i j x a U y =
      rise U i (vector j x a U) y +
      (advance U i (vector j x a U) y * (squareQ U i j y - 1) -
        (squareQ U i j y - 1) * vector j x a U y) := by
    rw [squareChange,rise_apply,Pi.sub_apply,mul_sub,sub_mul,mul_one,one_mul]
    abel
  rw [he,imaginary_val,Quaternion.im_add,hi,magneticChange,Pi.add_apply,bend]

theorem magnetic_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    Variation j x (fun U ↦ magnetic U i j) (magneticChange i j x) where
  cont := magnetic_cont _ _
  dot a y := by
    simp_rw [magnetic_change_at,imaginary_val]
    exact Quaternion.continuous_im.comp ((square_varies h x).dot a y)
  deriv a s U y := by
    rw [magnetic_change_at]
    let L := imaginary.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt s ((square_varies h x).deriv a s U y)

theorem bend_cost (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (y : Λ) :
    ‖bend i j x a U y‖ ≤
      (‖vector j x a U (y+unitStep i)‖ + ‖vector j x a U y‖) * ‖face U i j y‖ := by
  rw [bend]
  refine (projected _).2.trans ((norm_sub_le _ _).trans_eq ?_)
  rw [norm_mul,norm_mul,loss_norm,advance_at,rotate_unit (length_u _ _ _),add_mul,mul_comm
    ‖face U i j y‖]

/-- Dependence of the walk alone on the varied link. -/
def hit (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (X : Y) : ℕ → Y
  | 0 => 0
  | n+1 => insertion j x 0 a U (evolve U 0 n X) + heatStep U 0 (hit j x a U X n)

def touched (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  evolve U 0 n (magneticChange i j x a U) + hit j x a U (magnetic U i j) n

theorem vary_evolve {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Variation j x (fun U ↦ evolve U 0 n (magnetic U i j)) (touched i j x n) := by
  induction n with
  | zero =>
    have he : touched (N := N) i j x 0 = magneticChange i j x := by
      funext a U
      rw [touched,evolve_zero,hit,add_zero]
    simp_rw [evolve_zero,he]
    exact magnetic_varies h x
  | succ n ih =>
    have he (a : Fin 3) (U : Ω) : touched i j x (n+1) a U =
        insertion j x 0 a U (evolve U 0 n (magnetic U i j)) +
        heatStep U 0 (touched i j x n a U) := by
      rw [touched,touched,evolve_succ,hit,map_add]
      abel
    have hi := ih.step 0
    simp only [← he,← evolve_succ] at hi
    exact hi

def potential (i j : Fin 4) (n : ℕ) (U : Ω) := resolver U n (magnetic U i j)

def transportedChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  (1/16 : ℝ) • ∑ m ∈ range n, hit j x a U (magnetic U i j) m

def potentialChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  resolver U n (magneticChange i j x a U) + transportedChange i j x n a U

theorem potential_change (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :
    potentialChange i j x n a U = (1/16 : ℝ) • ∑ m ∈ range n, touched i j x m a U := by
  simp only [potentialChange,resolver_val,primitive,transportedChange,touched,
    sum_add_distrib,smul_add]

theorem potential_cont (i j : Fin 4) (n : ℕ) (x : Λ) :
    Continuous (fun U : Ω ↦ potential i j n U x) := by
  simp only [potential,resolver_val,primitive,Pi.smul_apply,Finset.sum_apply]
  exact (continuous_finsetSum _ fun m _ ↦
    evolve_cont (X := fun U ↦ magnetic U i j) (magnetic_cont i j) 0 m x).const_smul (1/16 : ℝ)

theorem potential_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Variation j x (potential i j n) (potentialChange i j x n) where
  cont := potential_cont _ _ _
  dot a y := by
    simp only [potential_change,Pi.smul_apply,Finset.sum_apply]
    exact (continuous_finsetSum _ fun m _ ↦ (vary_evolve h x m).dot a y).const_smul (1/16 : ℝ)
  deriv a s U y := by
    simp only [potential,resolver_val,primitive,potential_change,Pi.smul_apply,Finset.sum_apply]
    have hd := HasDerivAt.fun_sum (u := range n)
      (A := fun m z ↦ evolve (moved j x a z U) 0 m (magnetic (moved j x a z U) i j) y)
      (fun m _ ↦ (vary_evolve h x m).deriv a s U y)
    exact hd.const_smul (1/16 : ℝ)

def cotest (i j : Fin 4) (n : ℕ) (U : Ω) := fall U i (potential i j n U)
def cotestChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  fall U i (potentialChange i j x n a U)

theorem cotest_pure (i j : Fin 4) (n : ℕ) (U : Ω) : Traceless (cotest i j n U) :=
  pure_fall U i (pure_resolver U n (magnetic_pure U i j))

theorem cotest_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Variation j x (cotest i j n) (cotestChange i j x n) where
  cont := fall_cont (X := potential i j n) (potential_cont i j n) i
  dot a := fall_cont (X := potentialChange i j x n a) ((potential_varies h x n).dot a) i
  deriv a s U y := by
    have hi (z : ℝ) (w : Λ) : u (moved j x a z U) i w = u U i w := by
      rw [u,← off_move j x a z U w i h]
      rfl
    have hd := (potential_varies h x n).deriv a s U
    simp only [cotest,cotestChange,fall_apply,Pi.sub_apply,retreat_at,hi]
    let L := LinearMap.toContinuousLinearMap (rotate (u U i (y-unitStep i))⁻¹)
    exact (L.hasFDerivAt.comp_hasDerivAt s (hd (y-unitStep i))).sub (hd y)

def probe (i j : Fin 4) (x : Λ) (n : ℕ) (U : Ω) :=
  cotest i j n U x * u U j x

def probeChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  cotestChange i j x n a U x * u U j x + cotest i j n U x * rotationTangent j x a U

theorem test_probe {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Test j x (probe i j x n) (probeChange i j x n) where
  cont := ((cotest_varies h x n).cont x).mul (u_cont _ _)
  deriv_cont a := (((cotest_varies h x n).dot a x).mul (u_cont _ _)).add
    (((cotest_varies h x n).cont x).mul (tangent_cont j x a))
  deriv a s U := by
    have hd := ((cotest_varies h x n).deriv a s U x).mul ((link_varies j x j).deriv a s U x)
    refine hd.congr_deriv ?_
    simp only [probeChange,changeLink,ite_true,
      WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike_at]

theorem pure_orthogonal {v : ℍ} (hv : ‖v‖ = 1) {w : ℍ} (hw : w.re = 0) :
    D v (w*v) = 0 := by
  rw [real_inner_comm,right_transport hv,mul_inv_cancel₀ (norm_ne_zero_iff.mp (by
    rw [hv]; norm_num)),Quaternion.inner_def,star_one,mul_one,hw]

variable [∀ i, NeZero (N i)]

theorem test_value (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :
    one j x a (probeChange i j x n) U =
      pairing (rise U i (vector j x a U)) (potentialChange i j x n a U) := by
  rw [one,probeChange,inner_add_right,pure_orthogonal (tangent_length j x a U)
    (cotest_pure i j n U x),add_zero,real_inner_comm,right_transport (length_u U j x),
    real_inner_comm,rise_dual,vector,unitVector,spike_pair,cotestChange,
    rotationTangent,rotate_val,u]

def initialCorrection (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ x, ∑ a, pairing (rise U i (vector j x a U)) (resolver U n (bend i j x a U))

def walkCorrection (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ x, ∑ a, pairing (rise U i (vector j x a U)) (transportedChange i j x n a U)

def whole (i j : Fin 4) (n : ℕ) (U : Ω) := ∑ x, divAt j x (probeChange i j x n) U

theorem split (i j : Fin 4) (n : ℕ) (U : Ω) :
    whole i j n U = axisContact U (resolver U n) i (fun y ↦ U (y,j)) +
      initialCorrection i j n U + walkCorrection i j n U := by
  rw [whole,initialCorrection,walkCorrection,axisContact,Fintype.sum_prod_type,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [divAt,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [test_value,potentialChange,magneticChange,map_add,pairing_add_right,pairing_add_right]
  rfl

def directional (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (rise U i (force U j)) (potential i j n U)

theorem directional_cont (i j : Fin 4) (n : ℕ) :
    Continuous (directional (N := N) i j n) :=
  pairing_cont (X := fun U ↦ rise U i (force U j)) (Z := potential i j n)
    (rise_cont (X := fun U ↦ force U j) (force_cont j) i) (potential_cont i j n)

theorem whole_cont {i j : Fin 4} (h : i ≠ j) (n : ℕ) :
    Continuous (whole (N := N) i j n) :=
  continuous_finsetSum _ fun x _ ↦ (test_probe h x n).div_cont

theorem adjoint_ward (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    2*t * E t N (directional i j n) = E t N (whole i j n) := by
  have hc := continuous_charPlaq G su2FundRep
  let f (x : Λ) (U : Ω) := D (noise t U j x) (probe i j x n U)
  let g (x : Λ) := divAt j x (probeChange i j x n)
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    (noise_cont t j x).inner (test_probe h x n).cont
  have hg (x : Λ) (_ : x ∈ univ) : Continuous (g x) := (test_probe h x n).div_cont
  have he : directional (N := N) i j n = fun U ↦ ∑ x, f x U := by
    funext U
    rw [directional,rise_dual,pairing]
    exact sum_congr rfl fun x _ ↦ (adjoint_noise U t j (cotest_pure i j n U) x).symm
  rw [he,Peristrophe.ymExpect4D_sum hc t univ f hf,mul_sum]
  unfold whole
  rw [Peristrophe.ymExpect4D_sum hc t univ g hg]
  exact sum_congr rfl fun x _ ↦ (test_probe h x n).ward hN ht

def directions (n : ℕ) (U : Ω) :=
  ∑ p : Plane, (directional p.val.1 p.val.2 n U + directional p.val.2 p.val.1 n U)

def totalTrace (n : ℕ) (U : Ω) :=
  ∑ p : Plane, (whole p.val.1 p.val.2 n U + whole p.val.2 p.val.1 n U)

def extra (i j : Fin 4) (n : ℕ) (U : Ω) :=
  initialCorrection i j n U + walkCorrection i j n U

def correction (n : ℕ) (U : Ω) :=
  ∑ p : Plane, (extra p.val.1 p.val.2 n U + extra p.val.2 p.val.1 n U)

theorem total_split (n : ℕ) (U : Ω) :
    totalTrace n U = principal U (resolver U n) + correction n U := by
  rw [totalTrace,principal,correction,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [extra,extra,split,split]
  ring

theorem totalTrace_cont (n : ℕ) : Continuous (totalTrace (N := N) n) :=
  continuous_finsetSum _ fun p _ ↦
    (whole_cont p.property.ne n).add (whole_cont p.property.ne' n)

theorem correction_cont (n : ℕ) : Continuous (correction (N := N) n) := by
  have he : correction (N := N) n = fun U ↦ totalTrace n U - principal U (resolver U n) := by
    funext U
    rw [total_split,add_sub_cancel_left]
  rw [he]
  exact (totalTrace_cont n).sub (principal_cont n)

theorem directions_cont (n : ℕ) : Continuous (directions (N := N) n) :=
  continuous_finsetSum _ fun _ _ ↦ (directional_cont _ _ n).add (directional_cont _ _ n)

theorem response (hN : ∀ i, 2 ≤ N i) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    2*t * E t N (directions n) =
      E t N (fun U ↦ principal U (resolver U n)) + E t N (correction n) := by
  have hc := continuous_charPlaq G su2FundRep
  let f (p : Plane) (U : Ω) := directional p.val.1 p.val.2 n U + directional p.val.2 p.val.1 n U
  let g (p : Plane) (U : Ω) := whole p.val.1 p.val.2 n U + whole p.val.2 p.val.1 n U
  have hf (p : Plane) (_ : p ∈ univ) : Continuous (f p) :=
    (directional_cont _ _ n).add (directional_cont _ _ n)
  have hg (p : Plane) (_ : p ∈ univ) : Continuous (g p) :=
    (whole_cont p.property.ne n).add (whole_cont p.property.ne' n)
  have he : totalTrace (N := N) n = fun U ↦ principal U (resolver U n) + correction n U :=
    funext (total_split n)
  rw [← ymExpect4D_add G hc t N (principal_cont n) (correction_cont n),← he]
  unfold directions totalTrace
  rw [Peristrophe.ymExpect4D_sum hc t univ f hf,mul_sum,Peristrophe.ymExpect4D_sum hc t univ g hg]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold f g
  rw [ymExpect4D_add G hc t N (directional_cont _ _ _) (directional_cont _ _ _),mul_add,
    adjoint_ward hN p.property.ne _ ht,adjoint_ward hN p.property.ne' _ ht,
    ymExpect4D_add G hc t N (whole_cont p.property.ne _) (whole_cont p.property.ne' _)]

end
end Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
