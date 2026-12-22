/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D

/-!
# The magnetic equation at one plaquette tested against the exterior

Keep the initial insertion at a single site. Vary the transport as
well as the insertion. A link outside the range of the cotest does
not see the variation, even for a continuous exterior multiplier
with no derivatives. The resulting identity applies against all
exterior readings at once and keeps each of the three trace terms.
-/

namespace Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D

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
  (hit magneticChange magnetic_varies vector pure_orthogonal bend)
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

def pin (z : Λ) : Module.End ℝ Y where
  toFun X := spike z (X z)
  map_add' X Z := by funext y; by_cases h : y = z <;> simp [spike,h]
  map_smul' c X := by funext y; by_cases h : y = z <;> simp [spike,h]

theorem pin_val (z : Λ) (X : Y) : pin z X = spike z (X z) := rfl

theorem pin_cont (z : Λ) {X : Ω → Y} (hx : ∀ y, Continuous (fun U ↦ X U y)) (y : Λ) :
    Continuous (fun U ↦ pin z (X U) y) := by
  by_cases h : y = z
  · simpa only [pin_val,h,spike_at] using hx z
  simp only [pin_val,spike,ite_eq_right h]
  exact continuous_const

theorem pin_pure (z : Λ) {X : Y} (hx : Traceless X) : Traceless (pin z X) := by
  intro y
  by_cases h : y = z <;> simp [pin_val,spike,h,hx z]

theorem pin_field (z : Λ) {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    Variation j x (fun U ↦ pin z (magnetic U i j))
      (fun a U ↦ pin z (magneticChange i j x a U)) where
  cont := pin_cont z (X := fun U ↦ magnetic U i j) (magnetic_cont _ _)
  dot a := pin_cont z (X := magneticChange i j x a) ((magnetic_varies h x).dot a)
  deriv a s U y := by
    by_cases hy : y = z
    · simp only [pin_val,hy,spike_at]
      exact (magnetic_varies h x).deriv a s U z
    simp only [pin_val,spike,ite_eq_right hy]
    exact hasDerivAt_const _ _

variable (z : Site4D N)

def seed (i j : Fin 4) (U : Ω) := pin z (magnetic U i j)
def derivSeed (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) := pin z (magneticChange i j x a U)

theorem seed_cont (i j : Fin 4) (y : Λ) : Continuous (fun U : Ω ↦ seed z i j U y) :=
  pin_cont z (X := fun U ↦ magnetic U i j) (magnetic_cont _ _) y

theorem seed_pure (i j : Fin 4) (U : Ω) : Traceless (seed z i j U) :=
  pin_pure z (magnetic_pure U i j)

def touched (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  evolve U 0 n (derivSeed z i j x a U) + hit j x a U (seed z i j U) n

theorem vary_evolve {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Variation j x (fun U ↦ evolve U 0 n (seed z i j U)) (touched z i j x n) := by
  induction n with
  | zero =>
    have he : touched z i j x 0 = derivSeed z i j x := by
      funext a U
      rw [touched,evolve_zero,hit,add_zero]
    simp_rw [evolve_zero,he]
    exact pin_field z h x
  | succ n ih =>
    have he (a : Fin 3) (U : Ω) : touched z i j x (n+1) a U =
        insertion j x 0 a U (evolve U 0 n (seed z i j U)) +
        heatStep U 0 (touched z i j x n a U) := by
      rw [touched,touched,evolve_succ,hit,map_add]
      abel
    have hi := ih.step 0
    simp only [← he,← evolve_succ] at hi
    exact hi

def field (i j : Fin 4) (n : ℕ) (U : Ω) := resolver U n (seed z i j U)

def routeChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  (1/16 : ℝ) • ∑ m ∈ range n, hit j x a U (seed z i j U) m

def fieldChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  resolver U n (derivSeed z i j x a U) + routeChange z i j x n a U

theorem field_change (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :
    fieldChange z i j x n a U = (1/16 : ℝ) • ∑ m ∈ range n, touched z i j x m a U := by
  simp only [fieldChange,resolver_val,primitive,routeChange,touched,
    sum_add_distrib,smul_add]

theorem field_cont (i j : Fin 4) (n : ℕ) (x : Λ) :
    Continuous (fun U : Ω ↦ field z i j n U x) := by
  simp only [field,resolver_val,primitive,Pi.smul_apply,Finset.sum_apply]
  exact (continuous_finsetSum _ fun m _ ↦
    evolve_cont (X := seed z i j) (seed_cont z i j) 0 m x).const_smul (1/16 : ℝ)

theorem field_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Variation j x (field z i j n) (fieldChange z i j x n) where
  cont := field_cont z _ _ _
  dot a y := by
    simp only [field_change,Pi.smul_apply,Finset.sum_apply]
    exact (continuous_finsetSum _ fun m _ ↦ (vary_evolve z h x m).dot a y).const_smul (1/16 : ℝ)
  deriv a s U y := by
    simp only [field,resolver_val,primitive,field_change,Pi.smul_apply,Finset.sum_apply]
    have hd := HasDerivAt.fun_sum (u := range n)
      (A := fun m v ↦ evolve (moved j x a v U) 0 m (seed z i j (moved j x a v U)) y)
      (fun m _ ↦ (vary_evolve z h x m).deriv a s U y)
    exact hd.const_smul (1/16 : ℝ)

def cotest (i j : Fin 4) (n : ℕ) (U : Ω) := fall U i (field z i j n U)
def cotestChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  fall U i (fieldChange z i j x n a U)

theorem cotest_pure (i j : Fin 4) (n : ℕ) (U : Ω) : Traceless (cotest z i j n U) :=
  pure_fall U i (pure_resolver U n (seed_pure z i j U))

theorem cotest_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Variation j x (cotest z i j n) (cotestChange z i j x n) where
  cont := fall_cont (X := field z i j n) (field_cont z i j n) i
  dot a := fall_cont (X := fieldChange z i j x n a) ((field_varies z h x n).dot a) i
  deriv a s U y := by
    have hi (v : ℝ) (w : Λ) : u (moved j x a v U) i w = u U i w := by
      rw [u,← off_move j x a v U w i h]
      rfl
    have hd := (field_varies z h x n).deriv a s U
    simp only [cotest,cotestChange,fall_apply,Pi.sub_apply,retreat_at,hi]
    let L := LinearMap.toContinuousLinearMap (rotate (u U i (y-unitStep i))⁻¹)
    exact (L.hasFDerivAt.comp_hasDerivAt s (hd (y-unitStep i))).sub (hd y)

def probe (i j : Fin 4) (x : Λ) (n : ℕ) (U : Ω) :=
  cotest z i j n U x * u U j x

def probeChange (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :=
  cotestChange z i j x n a U x * u U j x + cotest z i j n U x * rotationTangent j x a U

theorem test_probe {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) :
    Test j x (probe z i j x n) (probeChange z i j x n) where
  cont := ((cotest_varies z h x n).cont x).mul (u_cont _ _)
  deriv_cont a := (((cotest_varies z h x n).dot a x).mul (u_cont _ _)).add
    (((cotest_varies z h x n).cont x).mul (tangent_cont j x a))
  deriv a s U := by
    have hd := ((cotest_varies z h x n).deriv a s U x).mul ((link_varies j x j).deriv a s U x)
    refine hd.congr_deriv ?_
    simp only [probeChange,changeLink,ite_true,
      WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike_at]

variable [∀ i, NeZero (N i)]

theorem test_value (i j : Fin 4) (x : Λ) (n : ℕ) (a : Fin 3) (U : Ω) :
    one j x a (probeChange z i j x n) U =
      pairing (rise U i (vector j x a U)) (fieldChange z i j x n a U) := by
  rw [one,probeChange,inner_add_right,pure_orthogonal (tangent_length j x a U)
    (cotest_pure z i j n U x),add_zero,real_inner_comm,right_transport (length_u U j x),
    real_inner_comm,rise_dual,vector,unitVector,spike_pair,cotestChange,
    rotationTangent,rotate_val,u]

def first (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ x, ∑ a, pairing (rise U i (vector j x a U)) (resolver U n (pin z (bend i j x a U)))

def along (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ x, ∑ a, pairing (rise U i (vector j x a U)) (routeChange z i j x n a U)

def traceAt (i j : Fin 4) (n : ℕ) (U : Ω) :=
  ∑ x, divAt j x (probeChange z i j x n) U

def contact (i j : Fin 4) (n : ℕ) (U : Ω) :=
  axisContact U ((resolver U n).comp (pin z)) i (fun y ↦ U (y,j))

theorem split (i j : Fin 4) (n : ℕ) (U : Ω) :
    traceAt z i j n U = contact z i j n U + first z i j n U + along z i j n U := by
  rw [traceAt,first,along,contact,axisContact,Fintype.sum_prod_type,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [divAt,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [test_value,fieldChange,derivSeed,magneticChange,map_add,map_add,
    pairing_add_right,pairing_add_right]
  rfl

def direction (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (rise U i (force U j)) (field z i j n U)

theorem direction_cont (i j : Fin 4) (n : ℕ) :
    Continuous (direction z i j n) :=
  pairing_cont (X := fun U ↦ rise U i (force U j)) (Z := field z i j n)
    (rise_cont (X := fun U ↦ force U j) (force_cont j) i) (field_cont z i j n)

theorem trace_cont {i j : Fin 4} (h : i ≠ j) (n : ℕ) :
    Continuous (traceAt z i j n) :=
  continuous_finsetSum _ fun x _ ↦ (test_probe z h x n).div_cont

structure Radius (r : Λ → ℕ) : Prop where
  pos : ∀ x i, r x ≤ r (x + unitStep i) + 1
  neg : ∀ x i, r x ≤ r (x - unitStep i) + 1

omit [∀ i, NeZero (N i)] in
theorem step_zero (U : Ω) {X : Y} (x : Λ) (h : X x = 0)
    (hl : ∀ i, X (x + unitStep i) = 0) (hr : ∀ i, X (x - unitStep i) = 0) :
    heatStep U 0 X x = 0 := by
  have hd (i : Fin 4) : rise U i (fall U i X) x = 0 := by
    rw [rise_apply,fall_apply,map_sub,advance_retreat]
    simp [advance_at,retreat_at,h,hl,hr]
  rw [step_at,← adjoint_sum,Finset.sum_apply,h,sum_eq_zero (fun i _ ↦ hd i),smul_zero,sub_zero]

omit [∀ i, NeZero (N i)] in
theorem light_cone {r : Λ → ℕ} (hr : Radius r) (U : Ω) (X : Y) (n : ℕ) {x : Λ}
    (hx : r z + n < r x) : evolve U 0 n (pin z X) x = 0 := by
  induction n generalizing x with
  | zero =>
    have h : x ≠ z := by intro he; subst x; omega
    simp [evolve_zero,pin_val,spike,h]
  | succ n ih =>
    rw [evolve_succ]
    exact step_zero U x (ih (by omega)) (fun i ↦ ih (by have := hr.pos x i; omega))
      (fun i ↦ ih (by have := hr.neg x i; omega))

omit [∀ i, NeZero (N i)] in
theorem field_zero {r : Λ → ℕ} (hr : Radius r) (i j : Fin 4) (n : ℕ) (U : Ω)
    {x : Λ} (hx : r z + n ≤ r x) : field z i j n U x = 0 := by
  rw [field,resolver_val,primitive,Pi.smul_apply,Finset.sum_apply]
  refine (congrArg _ (sum_eq_zero ?_)).trans (smul_zero _)
  intro k hk
  rw [mem_range] at hk
  exact light_cone z hr U _ k (by omega)

omit [∀ i, NeZero (N i)] in
theorem probe_zero {r : Λ → ℕ} (hr : Radius r) (i j : Fin 4) (n : ℕ) (U : Ω)
    {x : Λ} (hx : r z + n < r x) : probe z i j x n U = 0 := by
  rw [probe,cotest,fall_apply,Pi.sub_apply,retreat_at,field_zero z hr i j n U hx.le,
    field_zero z hr i j n U (by have := hr.neg x i; omega),map_zero,sub_zero,zero_mul]

def Beyond (r : Λ → ℕ) (R : ℕ) (H : Ω → ℝ) :=
  ∀ j x, r x ≤ R → ∀ a s U, H (moved j x a s U) = H U

omit [∀ i, NeZero (N i)] in
theorem multiply {j : Fin 4} {x : Λ} {f : Ω → ℍ} {g : Fin 3 → Ω → ℍ}
    (hf : Test j x f g) {H : Ω → ℝ} (hc : Continuous H)
    (hh : (∀ a s U, H (moved j x a s U) = H U) ∨ (∀ U, f U = 0)) :
    Test j x (fun U ↦ H U • f U) (fun a U ↦ H U • g a U) where
  cont := hc.smul hf.cont
  deriv_cont a := hc.smul (hf.deriv_cont a)
  deriv a s U := by
    have hd := hf.deriv a s U
    rcases hh with hi|hz
    · simp_rw [hi]
      exact hd.const_smul (H U)
    simp only [hz,smul_zero] at hd ⊢
    rw [hd.unique (hasDerivAt_const _ _),smul_zero]
    exact hasDerivAt_const _ _

theorem single_ward (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) (x : Λ) (n : ℕ) {r : Λ → ℕ} (hr : Radius r)
    {H : Ω → ℝ} (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    2*t * E t N (fun U ↦ H U * D (noise t U j x) (probe z i j x n U)) =
      E t N (fun U ↦ H U * divAt j x (probeChange z i j x n) U) := by
  have hb := multiply (test_probe z h x n) hc (by
    rcases le_or_gt (r x) (r z + n) with ha|ha
    · exact Or.inl (hh j x ha)
    exact Or.inr (fun U ↦ probe_zero z hr i j n U ha))
  have he := hb.ward hN ht
  simp only [real_inner_smul_right] at he
  rw [he]
  refine congrArg (E t N) (funext fun U ↦ ?_)
  simp only [divAt,one,real_inner_smul_right,mul_sum]

theorem exterior_ward (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) (n : ℕ) {r : Λ → ℕ} (hr : Radius r)
    {H : Ω → ℝ} (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    2*t * E t N (fun U ↦ H U * direction z i j n U) =
      E t N (fun U ↦ H U * traceAt z i j n U) := by
  have hχ := continuous_charPlaq G su2FundRep
  let f (x : Λ) (U : Ω) := H U * D (noise t U j x) (probe z i j x n U)
  let g (x : Λ) (U : Ω) := H U * divAt j x (probeChange z i j x n) U
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    hc.mul ((noise_cont t j x).inner (test_probe z h x n).cont)
  have hg (x : Λ) (_ : x ∈ univ) : Continuous (g x) :=
    hc.mul (test_probe z h x n).div_cont
  have he (U : Ω) : H U * direction z i j n U = ∑ x, f x U := by
    rw [direction,rise_dual,pairing,mul_sum]
    exact sum_congr rfl fun x _ ↦ congrArg (H U * ·)
      (adjoint_noise U t j (cotest_pure z i j n U) x).symm
  simp_rw [he,traceAt,mul_sum]
  rw [Peristrophe.ymExpect4D_sum hχ t univ f hf,mul_sum,
    Peristrophe.ymExpect4D_sum hχ t univ g hg]
  exact sum_congr rfl fun x _ ↦ single_ward z hN ht h x n hr hc hh

def boundary (i j : Fin 4) (n : ℕ) (U : Ω) :=
  D (magnetic U i j z) (evolve U 0 n (magnetic U i j) z)

def cubic (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (quadraticSource U i j) (field z i j n U)

def high (i j : Fin 4) (n : ℕ) (U : Ω) :=
  lossAt U i j z ^ 2 / 4 + cubic z i j n U

omit [∀ i, NeZero (N i)] in
theorem reverse_field (i j : Fin 4) (n : ℕ) (U : Ω) :
    field z j i n U = -field z i j n U := by
  rw [field,seed,magnetic_anti,map_neg,map_neg,field,seed]

theorem invert (i j : Fin 4) (n : ℕ) (U : Ω) :
    pairing (lap4 U 0 (magnetic U i j)) (field z i j n U) =
      ‖magnetic U i j z‖^2 - boundary z i j n U := by
  rw [lap_symmetric,field,resolver_val,lap_primitive,pairing_sub_right,evolve_symm,
    pairing_symm _ (seed _ _ _ _),pairing_symm _ (seed _ _ _ _),seed,pin_val,
    spike_pair,spike_pair,real_inner_self_eq_norm_sq]
  rfl

theorem point_equation (i j : Fin 4) (n : ℕ) (U : Ω) :
    lossAt U i j z = direction z i j n U + direction z j i n U +
      high z i j n U + boundary z i j n U := by
  have hh := invert z i j n U
  rw [adjoint_curl,pairing_symm,pairing_add_right,pairing_sub_right,
    pairing_symm _ (rise U i _),pairing_symm _ (rise U j _),pairing_symm _ (quadraticSource _ _ _)]
    at hh
  rw [direction,direction,reverse_field z i j,high,cubic]
  have he (X Z : Y) : pairing X (-Z) = -pairing X Z := by
    simp only [pairing,Pi.neg_apply,inner_neg_right,sum_neg_distrib]
  rw [he]
  linarith only [hh,magnetic_square U i j z]

/-- The value replacing one deficit when paired with an exterior function. -/
def reading (i j : Fin 4) (n : ℕ) (t : ℝ) (U : Ω) :=
  (2*t)⁻¹ * (traceAt z i j n U + traceAt z j i n U) + high z i j n U + boundary z i j n U

theorem reading_cont {i j : Fin 4} (h : i ≠ j) (n : ℕ) (t : ℝ) :
    Continuous (reading z i j n t) := by
  have hf : Continuous (fun U : Ω ↦ lossAt U i j z ^ 2 / 4) :=
    (((continuous_face _ _ z).norm.pow 2).pow 2).div_const 4
  have hg : Continuous (cubic z i j n) :=
    pairing_cont (X := fun U ↦ quadraticSource U i j) (Z := field z i j n)
      (quadratic_cont _ _) (field_cont z i j n)
  have hb : Continuous (boundary z i j n) :=
    (magnetic_cont i j z).inner
      (evolve_cont (X := fun U ↦ magnetic U i j) (magnetic_cont i j) 0 n z)
  exact ((continuous_const.mul ((trace_cont z h n).add (trace_cont z h.symm n))).add
    (hf.add hg)).add hb

theorem reading_split (i j : Fin 4) (n : ℕ) (t : ℝ) (U : Ω) :
    reading z i j n t U = (2*t)⁻¹ * (contact z i j n U + contact z j i n U) +
      ((2*t)⁻¹ * (first z i j n U + along z i j n U + first z j i n U + along z j i n U) +
        high z i j n U) + boundary z i j n U := by
  rw [reading,split,split]
  ring

theorem exterior_loss (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) (n : ℕ) {r : Λ → ℕ} (hr : Radius r)
    {H : Ω → ℝ} (hc : Continuous H) (hh : Beyond r (r z + n) H) :
    E t N (fun U ↦ H U * lossAt U i j z) = E t N (fun U ↦ H U * reading z i j n t U) := by
  have hχ := continuous_charPlaq G su2FundRep
  let D₁ (a b : Fin 4) (U : Ω) := H U * direction z a b n U
  let T₁ (a b : Fin 4) (U : Ω) := H U * traceAt z a b n U
  have hd (a b : Fin 4) : Continuous (D₁ a b) := hc.mul (direction_cont z _ _ _)
  have hv {a b : Fin 4} (ha : a ≠ b) : Continuous (T₁ a b) := hc.mul (trace_cont z ha n)
  have hl : Continuous (fun U : Ω ↦ H U * lossAt U i j z) :=
    hc.mul ((continuous_face _ _ z).norm.pow 2)
  have hm : Continuous (fun U : Ω ↦ H U * reading z i j n t U) :=
    hc.mul (reading_cont z h n t)
  have he (U : Ω) : H U * lossAt U i j z - H U * reading z i j n t U =
      D₁ i j U + D₁ j i U - (2*t)⁻¹ * (T₁ i j U + T₁ j i U) := by
    rw [point_equation z i j n U]
    unfold D₁ T₁ reading
    ring
  have hg : Continuous (fun U : Ω ↦ (2*t)⁻¹ * (T₁ i j U + T₁ j i U)) :=
    continuous_const.mul ((hv h).add (hv h.symm))
  have hd' : Continuous (fun U ↦ D₁ i j U + D₁ j i U) := (hd i j).add (hd j i)
  have hu := congrArg (E t N) (funext he)
  rw [ymExpect4D_sub G hχ t N hl hm,ymExpect4D_sub G hχ t N hd' hg,
    ymExpect4D_add G hχ t N (hd i j) (hd j i),ymExpect4D_const_mul,
    ymExpect4D_add G hχ t N (hv h) (hv h.symm)] at hu
  have hw {a b : Fin 4} (ha : a ≠ b) : 2*t * E t N (D₁ a b) = E t N (T₁ a b) :=
    exterior_ward z hN ht ha n hr hc hh
  rw [← hw h,← hw h.symm,← mul_add,inv_mul_cancel_left₀ (by positivity),sub_self] at hu
  exact sub_eq_zero.mp hu

end
end Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
