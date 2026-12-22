/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMomentsAndTheDivergenceTermInTheWilsonMagneticSource4D
import Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# The leading coefficient of the SU(2) action in the interacting box

Vary the heat sum by separating at its first step. Sum all
locations of the varied link before estimating. The insertion
costs a fixed multiple of the total length of the remaining heat
field. Its time sum is controlled by the magnetic Green pairing.

Together with the nonlinear source estimate this determines the
coefficient of the action on the full periodic lattice uniformly
in all periods large enough for the dyadic scale.
-/

namespace Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D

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

omit [∀ i, NeZero (N i)] in
theorem peel (U : Ω) (n : ℕ) (X : Y) :
    evolve U 0 (n+1) X = evolve U 0 n (heatStep U 0 X) := by
  rw [evolve,pow_succ]
  rfl

omit [∀ i, NeZero (N i)] in
theorem hit_peel (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (X : Y) (m : ℕ) :
    hit j x a U X (m+1) =
      hit j x a U (heatStep U 0 X) m + evolve U 0 m (insertion j x 0 a U X) := by
  induction m with
  | zero => simp only [hit,evolve_zero,map_zero,add_zero,zero_add]
  | succ m ih =>
    rw [hit,ih,hit,peel U m X,evolve_succ,map_add,add_assoc]

def changeSum (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (X : Y) (p : ℕ) :=
  (1/16 : ℝ) • ∑ m ∈ range p, hit j x a U X m

omit [∀ i, NeZero (N i)] in
theorem change_succ (j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) (X : Y) (p : ℕ) :
    changeSum j x a U X (p+1) = changeSum j x a U (heatStep U 0 X) p +
      resolver U p (insertion j x 0 a U X) := by
  unfold changeSum
  rw [sum_range_succ',hit,add_zero]
  simp_rw [hit_peel]
  rw [sum_add_distrib,smul_add,resolver_val,primitive]

theorem vector_sum (U : Ω) (j : Fin 4) (a : Fin 3) (y : Λ) :
    ∑ x, ‖vector j x a U y‖ = 1 := by
  rw [sum_eq_single y]
  · rw [vector_at,rotate_unit (length_u _ _ _),basis_length]
  · intro z _ hz
    simp [vector,unitVector,spike,Ne.symm hz]
  · simp

theorem change_sum (U : Ω) (j : Fin 4) (a : Fin 3) (y : Λ) :
    ∑ x, ‖changeLink j x j a U y‖ = 1 := by
  refine Eq.trans ?_ (vector_sum U j a y)
  refine sum_congr rfl fun x _ ↦ ?_
  rw [vector_dot,norm_mul,norm_inv,length_u,inv_one,mul_one]

theorem change_back_sum (U : Ω) (j : Fin 4) (a : Fin 3) (y : Λ) :
    ∑ x, ‖changeBack j x j a U y‖ = 1 := by
  simp only [changeBack,norm_star]
  exact change_sum _ _ _ _

theorem change_up_sum (U : Ω) (j : Fin 4) (a : Fin 3) (X : Y) (y : Λ) :
    ∑ x, ‖changeUp j x j 0 a U X y‖ ≤ ‖X (y+unitStep j)‖ + ‖X y‖ := by
  simp only [changeUp,comm_val,add_zero]
  refine (sum_le_sum fun x _ ↦ norm_sub_le _ _).trans ?_
  simp only [norm_mul,sum_add_distrib,← sum_mul,← mul_sum,change_sum,mul_one,one_mul,le_refl]

theorem change_down_sum (U : Ω) (j : Fin 4) (a : Fin 3) (X : Y) (y : Λ) :
    ∑ x, ‖changeDown j x j (unitStep j) a U X y‖ ≤ ‖X (y-unitStep j)‖ + ‖X y‖ := by
  simp only [changeDown,comm_val,← sub_eq_add_neg]
  refine (sum_le_sum fun x _ ↦ norm_sub_le _ _).trans ?_
  simp only [norm_mul,sum_add_distrib,← sum_mul,← mul_sum,change_back_sum,mul_one,one_mul,le_refl]

theorem up_size (U : Ω) (j : Fin 4) (X : Y) :
    size (up U j 0 X) ≤ 2 * size X := by
  unfold size
  simp only [up,comm_val,add_zero]
  refine (sum_le_sum fun y _ ↦ norm_sub_le _ _).trans ?_
  simp only [norm_mul,length_u,mul_one,one_mul,sum_add_distrib]
  rw [sum_add_right_eq (fun y ↦ ‖X y‖) (unitStep j),two_mul]

theorem down_size (U : Ω) (j : Fin 4) (X : Y) :
    size (down U j (unitStep j) X) ≤ 2 * size X := by
  unfold size
  simp only [down,comm_val]
  refine (sum_le_sum fun y _ ↦ norm_sub_le _ _).trans ?_
  simp only [norm_mul,back,norm_inv,length_u,inv_one,mul_one,one_mul,sum_add_distrib]
  rw [sum_add_right_eq (fun y ↦ ‖X y‖) (-unitStep j),two_mul]

theorem up_total (U : Ω) (j : Fin 4) (a : Fin 3) (X : Y) :
    ∑ x, size (changeUp j x j 0 a U X) ≤ 2 * size X := by
  unfold size
  rw [sum_comm]
  refine (sum_le_sum fun y _ ↦ change_up_sum U j a X y).trans_eq ?_
  rw [sum_add_distrib,sum_add_right_eq (fun y ↦ ‖X y‖) (unitStep j),two_mul]

theorem down_total (U : Ω) (j : Fin 4) (a : Fin 3) (X : Y) :
    ∑ x, size (changeDown j x j (unitStep j) a U X) ≤ 2 * size X := by
  unfold size
  rw [sum_comm]
  refine (sum_le_sum fun y _ ↦ change_down_sum U j a X y).trans_eq ?_
  simp_rw [sub_eq_add_neg]
  rw [sum_add_distrib,sum_add_right_eq (fun y ↦ ‖X y‖) (-unitStep j),two_mul]

theorem size_plus (X Z : Y) :
    size (X+Z) ≤ size X + size Z := by
  unfold size
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ ↦ norm_add_le _ _

theorem size_scale (c : ℝ) (X : Y) :
    size (c • X) = |c| * size X := by
  simp only [size,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_sum]

theorem insertion_size (U : Ω) (j : Fin 4) (a : Fin 3) (X : Y) :
    ∑ x, size (insertion j x 0 a U X) ≤ 1/2 * size X := by
  have h (x : Λ) : size (insertion j x 0 a U X) ≤
      1/16 * (size (changeDown j x j (unitStep j) a U (up U j 0 X)) +
        2 * size (changeUp j x j 0 a U X)) := by
    simp only [insertion,changePart,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.comp_apply,add_zero,size_scale]
    rw [abs_of_neg (by norm_num : (-1/16:ℝ) < 0),neg_div,neg_neg]
    exact mul_le_mul_of_nonneg_left ((size_plus _ _).trans
      (add_le_add le_rfl (down_size U j _))) (by norm_num)
  refine (sum_le_sum fun x _ ↦ h x).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  linarith only [down_total U j a (up U j 0 X),up_size U j X,up_total U j a X]

theorem bend_size (U : Ω) (i j : Fin 4) (a : Fin 3) :
    ∑ x, size (bend i j x a U) ≤ 2 * size (face U i j) := by
  unfold size
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ ↦ (sum_le_sum fun x _ ↦ bend_cost i j x a U y).trans ?_
  rw [← sum_mul,sum_add_distrib,vector_sum,vector_sum,one_add_one_eq_two]

def testTrace (U : Ω) (i j : Fin 4) (T : Λ → Fin 3 → Y) :=
  ∑ x, ∑ a, pairing (rise U i (vector j x a U)) (T x a)

theorem trace_add (U : Ω) (i j : Fin 4) (T W : Λ → Fin 3 → Y) :
    testTrace U i j (fun x a ↦ T x a + W x a) = testTrace U i j T + testTrace U i j W := by
  simp only [testTrace,pairing_add_right,sum_add_distrib]

theorem trace_green (U : Ω) (i j : Fin 4) {p k : ℕ} (hl : ∀ r, 2 ^ k ≤ N r)
    (hp : p ≤ 16 * 4 ^ k) (T : Λ → Fin 3 → Y)
    {c : ℝ} (hc : ∀ a, ∑ x, size (T x a) ≤ c) :
    |testTrace U i j (fun x a ↦ resolver U p (T x a))| ≤ 87 * c := by
  rw [testTrace,sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (a : Fin 3) : |∑ x, pairing (rise U i (vector j x a U))
      (resolver U p (T x a))| ≤ 29 * c := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hx (x : Λ) : mass (vector j x a U) ≤ 1 := (vector_mass _ _ _).le
    refine (sum_le_sum fun x _ ↦ localized U i (vector j x a U) (hx x) hl hp (T x a)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc a) (by norm_num)
  refine (sum_le_sum fun a _ ↦ h a).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem initial_bound (U : Ω) (i j : Fin 4) {p k : ℕ} (hl : ∀ r, 2 ^ k ≤ N r)
    (hp : p ≤ 16 * 4 ^ k) :
    |initialCorrection i j p U| ≤ 174 * size (face U i j) := by
  refine (trace_green U i j hl hp (fun x a ↦ bend i j x a U) (bend_size U i j)).trans_eq ?_
  ring

def pathSize (U : Ω) (X : Y) (p : ℕ) := ∑ m ∈ range p, size (evolve U 0 m X)

theorem path_succ (U : Ω) (X : Y) (p : ℕ) :
    pathSize U X (p+1) = pathSize U (heatStep U 0 X) p + size X := by
  unfold pathSize
  rw [sum_range_succ',evolve_zero]
  simp_rw [peel]

theorem change_trace (U : Ω) (i j : Fin 4) (X : Y) {p k : ℕ}
    (hl : ∀ r, 2 ^ k ≤ N r) (hp : p ≤ 16 * 4 ^ k) :
    |testTrace U i j (fun x a ↦ changeSum j x a U X p)| ≤ 44 * pathSize U X p := by
  induction p generalizing X with
  | zero => simp [changeSum,testTrace,pairing,pathSize]
  | succ p ih =>
    simp_rw [change_succ]
    rw [trace_add,path_succ,mul_add]
    refine (abs_add_le _ _).trans (add_le_add (ih _ (by omega)) ?_)
    refine (trace_green U i j hl (p := p) (by omega) (fun x a ↦ insertion j x 0 a U X)
      (fun a ↦ insertion_size U j a X)).trans ?_
    linarith only [size_nn X]

theorem walk_bound (U : Ω) (i j : Fin 4) {p k : ℕ}
    (hl : ∀ r, 2 ^ k ≤ N r) (hp : p ≤ 16 * 4 ^ k) :
    |walkCorrection i j p U| ≤ 44 * pathSize U (magnetic U i j) p :=
  change_trace U i j _ hl hp

theorem path_nn (U : Ω) (X : Y) (p : ℕ) : 0 ≤ pathSize U X p :=
  sum_nonneg fun _ _ ↦ size_nn _

theorem size_sq (X : Y) : size X ^ 2 ≤ V * mass X := by
  simpa only [card_univ,size,mass] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x ↦ ‖X x‖)

theorem path_sq (U : Ω) (X : Y) (p : ℕ) :
    pathSize U X p ^ 2 ≤ p * V * (16 * pairing X (resolver U p X)) := by
  have h (m : ℕ) : size (evolve U 0 m X) ^ 2 ≤ V * pairing X (evolve U 0 m X) := by
    refine (size_sq _).trans ?_
    rw [← even_overlap]
    exact mul_le_mul_of_nonneg_left (decreasing U X (by omega : m ≤ m+m)) (by positivity)
  refine (sq_sum_le_card_mul_sum_sq (s := range p)
    (f := fun m ↦ size (evolve U 0 m X))).trans ?_
  rw [card_range]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ ↦ h m) (by positivity)).trans_eq ?_
  rw [← mul_sum,resolver_val,primitive_pair]
  ring

theorem average_square (t : ℝ) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a : ℝ} (ha : ∀ U, f U ^ 2 ≤ a * g U) :
    E t N f ^ 2 ≤ a * E t N g := by
  have hc := continuous_charPlaq G su2FundRep
  have hh := ymExpect4D_cauchy_schwarz_sq hc t (B := fun _ ↦ 1) hf continuous_const
  simp only [mul_one,one_pow,ymExpect4D_const G hc] at hh
  have hh' : Continuous (fun U ↦ a * g U) := continuous_const.mul hg
  rw [← ymExpect4D_const_mul]
  exact hh.trans (ymExpect4D_mono G hc t N (hf.pow 2) hh' ha)

theorem scale_cost {k : ℕ} {t b u : ℝ} (hk : 64 ^ k ≤ t) (hb : 0 ≤ b)
    (h : t * u ^ 2 ≤ 4 ^ k * b ^ 2) :
    4^k * u ≤ b := by
  have hh : (4:ℝ)^k * (4^k * u)^2 = 64^k * u^2 := by
    rw [mul_pow,← mul_assoc,← pow_succ',← pow_mul,mul_comm k,pow_mul]
    norm_num
  apply le_of_sq_le_sq _ hb
  apply le_of_mul_le_mul_left _ (show 0 < (4:ℝ)^k by positivity)
  rw [hh]
  exact (mul_le_mul_of_nonneg_right hk (sq_nonneg u)).trans h

def baseSize (i j : Fin 4) (U : Ω) := size (face U i j)

def magneticPath (i j : Fin 4) (p : ℕ) (U : Ω) := pathSize U (magnetic U i j) p

theorem base_cont (i j : Fin 4) : Continuous (baseSize (N := N) i j) :=
  continuous_finsetSum _ fun x _ ↦ (continuous_face i j x).norm

theorem path_cont (i j : Fin 4) (p : ℕ) : Continuous (magneticPath (N := N) i j p) :=
  continuous_finsetSum (range p) fun m _ ↦ continuous_finsetSum univ fun x _ ↦
    (evolve_cont (X := fun U ↦ magnetic U i j) (magnetic_cont i j) 0 m x).norm

theorem initial_size (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    (i j : Fin 4) :
    4^k * E t N (baseSize i j) ≤ 2 * V := by
  have ht := lt_of_lt_of_le (by positivity) hk
  apply scale_cost hk (by positivity)
  have h := average_square t (base_cont i j) (face_mass_cont i j) (a := V)
    (fun U ↦ size_sq (face U i j))
  refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (faces_mean he ht i j) (by positivity)).trans ?_
  have hp : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) hp)
  nlinarith only [sq_nonneg V]

theorem path_estimate (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {k : ℕ}
    (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j) {p : ℕ} (hp : p ≤ 16 * 4 ^ k) :
    t * E t N (magneticPath i j p) ^ 2 ≤ p * 48 * (2*k+2)^2 * V^2 := by
  let g (U : Ω) := pairing (magnetic U i j) (potential i j p U)
  have hg : Continuous g := pairing_cont (X := fun U ↦ magnetic U i j)
    (Z := potential i j p) (magnetic_cont _ _) (potential_cont _ _ _)
  have hh (U : Ω) : magneticPath i j p U ^ 2 ≤ (p*V*16) * g U := by
    rw [mul_assoc (p*V)]
    exact path_sq U _ _
  refine (mul_le_mul_of_nonneg_left (average_square t (path_cont i j p) hg hh) ht.le).trans ?_
  rw [mul_left_comm]
  have hb : t * E t N g ≤ (2*k+2 : ℝ)^2 * (3*V) := log_square_wilson he ht h hl hr hp
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  ring

theorem path_budget (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    {i j : Fin 4} (h : i ≠ j) (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j) :
    4^k * E t N (magneticPath i j (16*4^k)) ≤ 28 * (2*k+2) * V := by
  have ht := lt_of_lt_of_le (by positivity) hk
  apply scale_cost hk (by positivity)
  refine (path_estimate he ht h hl hr le_rfl).trans ?_
  push_cast
  have hp : 0 ≤ (4:ℝ)^k * (2*k+2 : ℝ)^2 * V^2 := by positivity
  linarith only [hp]

def allowance (i j : Fin 4) (p : ℕ) (U : Ω) :=
  174 * baseSize i j U + 44 * magneticPath i j p U

theorem allowance_cont (i j : Fin 4) (p : ℕ) : Continuous (allowance (N := N) i j p) :=
  (continuous_const.mul (base_cont i j)).add (continuous_const.mul (path_cont i j p))

theorem extra_bound (U : Ω) {k p : ℕ} (hl : ∀ r, 2 ^ k ≤ N r)
    (hp : p ≤ 16 * 4 ^ k) (i j : Fin 4) :
    |extra i j p U| ≤ allowance i j p U :=
  (abs_add_le _ _).trans (add_le_add (initial_bound U i j hl hp) (walk_bound U i j hl hp))

theorem mean_allowance (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    {i j : Fin 4} (h : i ≠ j) (hl : 2 * 2 ^ k ≤ N i) (hr : 2 * 2 ^ k ≤ N j) :
    4^k * E t N (allowance i j (16*4^k)) ≤ (348 + 1232 * (2*k+2)) * V := by
  have hc := continuous_charPlaq G su2FundRep
  have hb : Continuous (fun U : Ω ↦ 174 * baseSize i j U) :=
    continuous_const.mul (base_cont _ _)
  have hd : Continuous (fun U : Ω ↦ 44 * magneticPath i j (16*4^k) U) :=
    continuous_const.mul (path_cont _ _ _)
  unfold allowance
  rw [ymExpect4D_add G hc t N hb hd,ymExpect4D_const_mul,ymExpect4D_const_mul]
  linarith only [initial_size he hk i j,path_budget he hk h hl hr]

theorem full_change (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    (hl : ∀ i, 2 * 2 ^ k ≤ N i) :
    4^k * |E t N (correction (16*4^k))| ≤ 12 * (348 + 1232 * (2*k+2)) * V := by
  let f (s : Plane) (U : Ω) := allowance s.val.1 s.val.2 (16*4^k) U +
    allowance s.val.2 s.val.1 (16*4^k) U
  have hc := continuous_charPlaq G su2FundRep
  have hf (s : Plane) (_ : s ∈ univ) : Continuous (f s) :=
    (allowance_cont _ _ _).add (allowance_cont _ _ _)
  have hg : Continuous (fun U ↦ ∑ s, f s U) := continuous_finsetSum _ hf
  have h' (i : Fin 4) : 2 ^ k ≤ N i := by have := hl i; omega
  have h (U : Ω) : |correction (16*4^k) U| ≤ ∑ s, f s U := by
    unfold correction
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
    exact (abs_add_le _ _).trans (add_le_add
      (extra_bound U h' le_rfl _ _) (extra_bound U h' le_rfl _ _))
  refine (mul_le_mul_of_nonneg_left (dominate t (correction_cont _) hg h)
    (by positivity)).trans ?_
  rw [ymExpect4D_sum hc t univ f hf,mul_sum]
  have hh (s : Plane) :
      4^k * E t N (f s) ≤ 2 * ((348 + 1232 * (2*k+2)) * V) := by
    unfold f
    rw [ymExpect4D_add G hc t N (allowance_cont _ _ _) (allowance_cont _ _ _),
      mul_add,two_mul]
    exact add_le_add (mean_allowance he hk s.property.ne (hl _) (hl _))
      (mean_allowance he hk s.property.ne' (hl _) (hl _))
  refine (sum_le_sum fun s _ ↦ hh s).trans_eq ?_
  rw [sum_planes]
  ring

theorem signed_correction (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    (hl : ∀ i, 2 * 2 ^ k ≤ N i) :
    4^k * |2*t * E t N (directions (16*4^k)) - 9 * V| ≤
      (11745 + 14784 * (2*k+2)) * V := by
  have ht := lt_of_lt_of_le (by positivity) hk
  have h' (i : Fin 4) : 2 ^ k ≤ N i := by have := hl i; omega
  rw [response (even_lower he) _ ht,add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add (mean_principal t h') (full_change he hk hl)).trans_eq ?_
  ring

theorem action_coefficient (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    (hl : ∀ i, 2 * 2 ^ k ≤ N i) :
    4^k * |2*t * (12 * V - E t N (plaqSum χ)) - 9 * V| ≤
      (11745 + 18864 * (2*k+2) + 36 * (2*k+2)^2) * V := by
  have ht := lt_of_lt_of_le (by positivity) hk
  have h := action_estimate he hk hl
  have hy : ∀ u v c : ℝ, |2*t*u - c| ≤ 2*t * |u-v| + |2*t*v - c| := by
    intro u v c
    have hx := abs_add_le (2*t*(u-v)) (2*t*v-c)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*t),
      show 2*t*(u-v)+(2*t*v-c) = 2*t*u-c by ring] at hx
    exact hx
  refine (mul_le_mul_of_nonneg_left
    (hy _ (E t N (directions (16*4^k))) _) (by positivity)).trans ?_
  rw [mul_add]
  linarith only [h,signed_correction he hk hl]

open Filter Topology

def errorFactor (k : ℕ) := (11745 + 18864 * (2 * k + 2) + 36 * (2 * k + 2)^2 : ℝ)

theorem factor_small {ε : ℝ} (hε : 0 < ε) : ∃ k, errorFactor k < 4^k * ε := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (by norm_num : |(4:ℝ)⁻¹| < 1)
  have hu : Tendsto (fun k : ℕ ↦ 88000 * ((k:ℝ)^2 * ((4:ℝ)⁻¹)^k)) atTop (𝓝 0) := by
    simpa using ht.const_mul 88000
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop 1).and (hu.eventually (gt_mem_nhds hε))).exists
  refine ⟨k,?_⟩
  change 88000 * ((k:ℝ)^2 * ((4:ℝ)⁻¹)^k) < ε at he
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm ε] at he
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact lt_of_le_of_lt (by unfold errorFactor; nlinarith only [hp,sq_nonneg ((k:ℝ)-1)]) he

theorem density_error (he : EvenPeriods N) {k : ℕ} {t : ℝ} (hk : 64 ^ k ≤ t)
    (hl : ∀ i, 2 * 2 ^ k ≤ N i) {ε : ℝ} (hε : errorFactor k < 4 ^ k * ε) :
    |t * (12 * V - E t N (plaqSum χ)) / V - 9/2| < ε / 2 := by
  have hv : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hh := lt_of_le_of_lt (action_coefficient he hk hl) (mul_lt_mul_of_pos_right hε hv)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4^k * (2 * V) by positivity)
  have ha : (2 * V) * |t * (12 * V - E t N (plaqSum χ)) / V - 9/2| =
      |2*t * (12 * V - E t N (plaqSum χ)) - 9 * V| := by
    rw [← abs_of_pos (show 0 < 2 * V by positivity),← abs_mul]
    congr 1
    field_simp
  rw [mul_assoc,ha]
  exact hh.trans_eq (by ring)

/-- Joint limit in all four periods and the coupling. There is no upper bound on
the volume and no dependence of the lower coupling threshold on the volume. -/
theorem equipartition {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (R : ℕ), 0 < T ∧ 0 < R ∧
      ∀ (M : Fin 4 → ℕ) [∀ i, NeZero (M i)], EvenPeriods M → (∀ i, R ≤ M i) →
        ∀ t : ℝ, T ≤ t →
          let v := (Fintype.card (Site4D M) : ℝ)
          |t * (12 * v - E t M (plaqSum χ)) / v - 9/2| < ε := by
  obtain ⟨k,hk⟩ := factor_small hε
  refine ⟨64^k,2 * 2^k,by positivity,by positivity,?_⟩
  intro M _ he hl t ht
  exact (density_error he ht hl hk).trans (half_lt_self hε)

end
end Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
