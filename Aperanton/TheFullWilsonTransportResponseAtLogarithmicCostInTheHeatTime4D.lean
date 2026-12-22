/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D
import Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D
import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

/-!
# The transport response on the four-dimensional Wilson measure

Use the small density of pairs of almost commuting plaquettes in
a square to control the entire sequence of traceless adjoint heat
fields. Leave the exceptional contribution at the site where it
arises. Its expectation is proportional to volume even for tori
with no upper bound on their periods.

Combine this estimate with the magnetic Green inequality and
the cancellation between the two orientations.
-/

namespace Aperanton.TheFullWilsonTransportResponseAtLogarithmicCostInTheHeatTime4D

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
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D hiding initial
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
open Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D
  (walk_formula first_bound initial first_identity lossContact_cont)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (patch patch_nn localPair row exception exception_cont expectation exception_nn
    cell_weight radius radius_pos price price_pos)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (grid Cell grid_card side_lower side_upper atCell)
open Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D (score_nn)
open Aperanton.CancellationBetweenTheTwoWilsonTransportDerivativesAtEveryHeatStep4D
  (fieldPath gradientPath Budget paired_transport factor)
open Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D
  (integrated_residual)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (terminalPart)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D (terminal_cont)
open Aperanton.TheAdjointSpinTraceAndTheWilsonForceAtEveryHeatTime4D (angular_cont)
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

theorem unit_step (U : Ω) {X : Y} (h : ∀ x, ‖X x‖ ≤ 1) (x : Λ) :
    ‖heatStep U 0 X x‖ ≤ 1 := by
  rw [walk_formula]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
  have hi (i : Fin 4) : ‖advance U i X x + retreat U i X x‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [advance_at,rotate_unit (length_u _ _ _),retreat_at,
      rotate_unit (show ‖(u U i (x-unitStep i))⁻¹‖ = 1 by rw [norm_inv,length_u,inv_one])]
    linarith only [h (x+unitStep i),h (x-unitStep i)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h x) (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hi i))
      (by norm_num : (0:ℝ) ≤ 1/16))).trans ?_
  norm_num

theorem magnetic_unit (U : Ω) (i j : Fin 4) (x : Λ) : ‖magnetic U i j x‖ ≤ 1 := by
  have h := norm_split (squareQ U i j x)
  rw [square_unit] at h
  unfold magnetic
  nlinarith only [h,sq_nonneg (squareQ U i j x).re]

variable [∀ i, NeZero (N i)]

theorem charged_sites (U : Ω) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m)
    {X : Y} (hx : Traceless X) (h : ∀ x, ‖X x‖ ≤ 1) :
    mass X ≤ price m t * energy U 0 X + exception m t U := by
  let W (i : Cell) (x : Λ) := localPair U t (atCell row x i) * ‖X x‖ ^ 2
  have he (x : Λ) : (m : ℝ)^2 * ‖X x‖^2 ≤
      6084 * (∑ i ∈ grid m, W i x) + (m:ℝ)^2 * patch m t x U := by
    by_cases hp : patch m t x U < 1
    · have hn := mul_nonneg (sq_nonneg (m:ℝ)) (patch_nn m t x U)
      rw [patch,← Real.exp_add,Real.exp_lt_one_iff] at hp
      have hl : (m : ℝ)^2 ≤ 6084 * ∑ i ∈ grid m, localPair U t (atCell row x i) := by
        linarith only [hp]
      have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖X x‖)
      rw [mul_assoc,sum_mul] at hh
      exact hh.trans (le_add_of_nonneg_right hn)
    · have ha : 0 ≤ ∑ i ∈ grid m, W i x :=
        sum_nonneg fun i _ ↦ mul_nonneg (score_nn ht _ _) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (m : ℝ))).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 6084) ha))
      exact (pow_le_one₀ (norm_nonneg _) (h x)).trans (le_of_not_gt hp)
  have h₁ := sum_le_sum (s := univ) fun x _ ↦ he x
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm (s := univ) (t := grid m)] at h₁
  have h₂ := sum_le_sum (s := grid m) fun i hi ↦ cell_weight U hx ht hi
  rw [sum_const,grid_card,nsmul_eq_mul,Nat.cast_pow] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)^2 by positivity)
  refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num :
    (0:ℝ) ≤ 6084)) le_rfl).trans_eq ?_)
  unfold price exception
  ring

def excess (U : Ω) (m : ℕ) (t : ℝ) (X : Y) :=
  Real.sqrt (mass X - exception m t U)

theorem shortfall {a b u P : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ P)
    (hd : b + u / 16 ≤ a)
    (δ : ℝ) (he : a ≤ P * u + δ) :
    32 * P * Real.sqrt (b - δ) + Real.sqrt (a - δ) ≤ 32 * P * Real.sqrt (a - δ) := by
  have hz : 0 < P := by linarith only [hp]
  by_cases hb : b ≤ δ
  · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hb),mul_zero,zero_add]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [hp])
  have h₁ : 0 < a - δ := by linarith only [hb,hd,hu]
  have h₂ : 0 < b - δ := by linarith only [hb]
  have h : 32 * P * Real.sqrt (b - δ) ≤ (32 * P - 1) * Real.sqrt (a - δ) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith only [hp]) (Real.sqrt_nonneg _))
    simp only [mul_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg P),
      mul_le_mul_of_nonneg_left he hz.le,h₁]
  linarith only [h]

theorem price_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ price m t := by
  unfold price
  linarith only [sq_nonneg (m:ℝ),ht]

theorem excess_step (U : Ω) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m)
    {X : Y} (hx : Traceless X) (h : ∀ x, ‖X x‖ ≤ 1) :
    32 * price m t * excess U m t (heatStep U 0 X) + excess U m t X ≤
      32 * price m t * excess U m t X := by
  exact shortfall (energy_nn U 0 X) (price_one m ht)
    (by linarith only [dissipation4 U 0 X]) _ (charged_sites U ht hm hx h)

def pathAbove (U : Ω) (m : ℕ) (t : ℝ) (X : Y) (n : ℕ) :=
  ∑ s ∈ range n, excess U m t (evolve U 0 s X)

def integrated (U : Ω) (X : Y) (n : ℕ) := ∑ s ∈ range n, mass (evolve U 0 s X)

theorem path_nn (U : Ω) (m : ℕ) (t : ℝ) (X : Y) (n : ℕ) :
    0 ≤ pathAbove U m t X n := sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem path_excess (U : Ω) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m)
    {X : Y} (hx : Traceless X) (h : ∀ x, ‖X x‖ ≤ 1) (n : ℕ) :
    pathAbove U m t X n ≤ 32 * price m t * excess U m t X ∧
    pathAbove U m t X n ^ 2 ≤ 64 * price m t * integrated U X n := by
  induction n generalizing X with
  | zero =>
    simp only [pathAbove,integrated,range_zero,sum_empty,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,le_refl,and_true]
    exact mul_nonneg (mul_nonneg (by norm_num) (price_pos m ht).le) (Real.sqrt_nonneg _)
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (pure_step U hx) (unit_step U h)
    have he : pathAbove U m t X (n+1) =
        pathAbove U m t (heatStep U 0 X) n + excess U m t X := by
      unfold pathAbove
      rw [sum_range_succ',evolve_zero]
      simp_rw [peel]
    have hi : integrated U X (n+1) = integrated U (heatStep U 0 X) n + mass X := by
      unfold integrated
      rw [sum_range_succ',evolve_zero]
      simp_rw [peel]
    have hp := (add_le_add_left h₁ (excess U m t X)).trans
      (excess_step U ht hm hx h)
    refine ⟨he.le.trans hp,?_⟩
    have hn : 0 ≤ excess U m t X := Real.sqrt_nonneg _
    have hs : excess U m t X ^ 2 ≤ mass X := by
      unfold excess
      by_cases hh : 0 ≤ mass X - exception m t U
      · rw [Real.sq_sqrt hh]
        exact sub_le_self _ (exception_nn _ _ _)
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hh),zero_pow (by decide : 2 ≠ 0)]
      exact mass_nn X
    rw [he,hi]
    linarith only [h₂,mul_le_mul_of_nonneg_right hp hn,
      mul_le_mul_of_nonneg_left hs (price_pos m ht).le,sq_nonneg (excess U m t X)]

theorem field_path_sq (U : Ω) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m)
    {X : Y} (hx : Traceless X) (h : ∀ x, ‖X x‖ ≤ 1) (n : ℕ) :
    fieldPath U X n ^ 2 ≤ 128 * price m t * integrated U X n +
      2 * (n:ℝ)^2 * exception m t U := by
  have he (s : ℕ) : Real.sqrt (mass (evolve U 0 s X)) ≤
      excess U m t (evolve U 0 s X) + Real.sqrt (exception m t U) := by
    unfold excess
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h₁ (y : ℝ) : y ≤ Real.sqrt y ^ 2 := by
      rcases le_total 0 y with hy | hy
      · exact (Real.sq_sqrt hy).symm.le
      · exact hy.trans (sq_nonneg _)
    specialize h₁ (mass (evolve U 0 s X) - exception m t U)
    rw [add_sq,Real.sq_sqrt (exception_nn _ _ _)]
    linarith only [h₁,mul_nonneg (Real.sqrt_nonneg (mass (evolve U 0 s X) - exception m t U))
      (Real.sqrt_nonneg (exception m t U))]
  have hs := sum_le_sum (s := range n) fun s _ ↦ he s
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hs 2).trans ?_
  change (pathAbove U m t X n + (n:ℝ) * Real.sqrt (exception m t U)) ^ 2 ≤ _
  have hh : ((n:ℝ) * Real.sqrt (exception m t U)) ^ 2 =
      (n:ℝ)^2 * exception m t U := by rw [mul_pow,Real.sq_sqrt (exception_nn _ _ _)]
  linarith only [(path_excess U ht hm hx h n).2,hh,
    sq_nonneg (pathAbove U m t X n - (n:ℝ) * Real.sqrt (exception m t U))]

def harmonic (n : ℕ) := ∑ s ∈ range n, ((s:ℝ)+1)⁻¹

theorem harmonic_nn (n : ℕ) : 0 ≤ harmonic n := sum_nonneg fun _ _ ↦ by positivity

theorem harmonic_pow (k : ℕ) : harmonic (2 ^ k) ≤ (k:ℝ) + 1 := by
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
    rw [pow_succ,mul_two,harmonic,sum_range_add]
    have h (s : ℕ) : ((↑(2 ^ k + s : ℕ) : ℝ) + 1)⁻¹ ≤ ((2:ℝ)^k)⁻¹ := by
      push_cast
      exact inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    refine (add_le_add ih (sum_le_sum (s := range (2^k)) fun s _ ↦ h s)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_inv_cancel₀ (by positivity),Nat.cast_succ]

theorem harmonic_bound {n k : ℕ} (hn : n ≤ 16 * 4 ^ k) :
    harmonic n ≤ 2 * (k:ℝ) + 5 := by
  have he : n ≤ 2 ^ (4 + 2*k) := by rw [pow_add,pow_mul]; exact hn
  have hx : harmonic n ≤ harmonic (2 ^ (4 + 2*k)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono he) (fun x _ _ ↦ by positivity)
  refine (hx.trans (harmonic_pow _)).trans ?_
  push_cast
  linarith

theorem weighted_dissipation (U : Ω) (X : Y) (n : ℕ) :
    (∑ s ∈ range n, ((s:ℝ)+1) * energy U 0 (evolve U 0 s X)) +
      16 * n * mass (evolve U 0 n X) ≤ 16 * integrated U X n := by
  unfold integrated
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,evolve_succ,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left (dissipation4 U 0 (evolve U 0 n X))
      (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem gradient_path_sq (U : Ω) (X : Y) {n k : ℕ} (hn : n ≤ 16 * 4 ^ k) :
    gradientPath U X n ^ 2 ≤ 16 * (2*(k:ℝ)+5) * integrated U X n := by
  let f (s : ℕ) := Real.sqrt (((s:ℝ)+1)⁻¹)
  let g (s : ℕ) := Real.sqrt ((s:ℝ)+1) * Real.sqrt (energy U 0 (evolve U 0 s X))
  have hf : ∑ s ∈ range n, f s ^ 2 = harmonic n := by
    unfold harmonic f
    exact sum_congr rfl fun s _ ↦ Real.sq_sqrt (by positivity)
  have hg : ∑ s ∈ range n, g s ^ 2 ≤ 16 * integrated U X n := by
    have he (s : ℕ) : g s ^ 2 = ((s:ℝ)+1) * energy U 0 (evolve U 0 s X) := by
      unfold g
      rw [mul_pow,Real.sq_sqrt (energy_nn _ _ _),
        Real.sq_sqrt (by positivity)]
    simp_rw [he]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (mass_nn _))).trans
      (weighted_dissipation U X n)
  have he (s : ℕ) : f s * g s = Real.sqrt (energy U 0 (evolve U 0 s X)) := by
    unfold f g
    rw [Real.sqrt_inv,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hs := sum_mul_sq_le_sq_mul_sq (range n) f g
  simp_rw [he,hf] at hs
  refine hs.trans ((mul_le_mul (harmonic_bound hn) hg
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq ?_)
  ring

def totalFace (U : Ω) := ∑ i, ∑ j, mass (face U i j)

theorem total_nn (U : Ω) : 0 ≤ totalFace U :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mass_nn _

theorem total_budget (U : Ω) : Budget U (Real.sqrt (totalFace U)) := by
  intro i j
  rw [Real.sq_sqrt (total_nn U)]
  refine (single_le_sum (f := fun k ↦ mass (face U i k))
    (fun _ _ ↦ mass_nn _) (mem_univ j)).trans ?_
  exact single_le_sum (f := fun r ↦ ∑ k, mass (face U r k))
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ mass_nn _) (mem_univ i)

theorem total_cont : Continuous (totalFace (N := N)) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun i _ ↦ face_mass_cont _ i

theorem total_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) :
    t * E t N totalFace ≤ 48 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have hi (i : Fin 4) : t * E t N (fun U ↦ ∑ j, mass (face U i j)) ≤ 12 * V := by
    rw [ymExpect4D_sum hc t univ (fun j U ↦ mass (face U i j))
      (fun j _ ↦ face_mass_cont i j),mul_sum]
    refine (sum_le_sum fun j _ ↦ faces_mean he ht i j).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  unfold totalFace
  rw [ymExpect4D_sum hc t univ (fun i U ↦ ∑ j, mass (face U i j))
    (fun i _ ↦ continuous_finsetSum _ fun j _ ↦ face_mass_cont i j),mul_sum]
  refine (sum_le_sum fun i _ ↦ hi i).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def integratedPlane (i j : Fin 4) (n : ℕ) (U : Ω) :=
  integrated U (magnetic U i j) n

theorem plane_cont (i j : Fin 4) (n : ℕ) :
    Continuous (integratedPlane (N := N) i j n) :=
  continuous_finsetSum (range n) fun s _ ↦ terminal_cont i j s

theorem plane_mean (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) {i j : Fin 4} (h : i ≠ j)
    {n k : ℕ} (hk : ∀ r, 2 * 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) :
    t * E t N (integratedPlane i j n) ≤ 8752 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have heq : integratedPlane (N := N) i j n =
      fun U ↦ ∑ s ∈ range n, terminalPart i j s U := rfl
  rw [heq,ymExpect4D_sum hc t (range n) (terminalPart i j) (fun s _ ↦ terminal_cont i j s)]
  exact integrated_residual he ht h hk hn

theorem exceptional_cost (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t)
    {n k : ℕ} (hr : ∀ i, radius k ≤ N i) (hn : n ≤ 16 * 4 ^ k) :
    (n:ℝ)^2 * E t N (exception (radius k) t) ≤ 256 * V := by
  refine (mul_le_mul_of_nonneg_left (expectation hN hr ht) (sq_nonneg (n:ℝ))).trans ?_
  have hb : (n:ℝ)^2 ≤ 256 * Real.exp (16 * (k:ℝ)) := by
    have hl : (n:ℝ) ≤ 16 * 4 ^ k := by exact_mod_cast hn
    refine (pow_le_pow_left₀ (by positivity) hl 2).trans ?_
    rw [mul_pow,← pow_mul,mul_comm k,pow_mul,mul_comm (16:ℝ) (k:ℝ),Real.exp_nat_mul]
    have hx : (4:ℝ)^2 ≤ Real.exp 16 := by linarith only [Real.add_one_le_exp 16]
    rw [show (16:ℝ)^2 = 256 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx k)
      (by norm_num : 0 ≤ (256:ℝ))
  have hc : 16 * (k:ℝ) + (-(↑(radius k):ℝ)^2 / 6084) ≤ 0 := by
    unfold radius
    push_cast
    linarith only [side_lower k,Nat.cast_nonneg (α := ℝ) k]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hc)

theorem price_bound {t : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 ≤ t) :
    price (radius k) t ≤ 50000000000 * t := by
  unfold price radius
  push_cast
  linarith only [hk,side_upper k,Nat.cast_nonneg (α := ℝ) k]

def cost (k n : ℕ) (t : ℝ) (i j : Fin 4) (U : Ω) :=
  22 * (V + (16 * (2 * k + 5) * t) * integratedPlane i j n U) +
    factor k * (100000000 * (t * totalFace U) +
      (1/100000000:ℝ) * (128 * price (radius k) t * integratedPlane i j n U +
        (2 * (n:ℝ)^2) * exception (radius k) t U))

theorem factor_nn (k : ℕ) : 0 ≤ factor k := by unfold factor; positivity

theorem cost_cont (k n : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin 4) :
    Continuous (cost (N := N) k n t i j) :=
  (continuous_const.mul (continuous_const.add (continuous_const.mul (plane_cont i j n)))).add
    (continuous_const.mul ((continuous_const.mul (continuous_const.mul total_cont)).add
      (continuous_const.mul ((continuous_const.mul (plane_cont i j n)).add
        (continuous_const.mul (exception_cont (radius k) ht))))))

theorem cost_at (U : Ω) (i j : Fin 4) {t : ℝ} (ht : 0 ≤ t)
    {n k : ℕ} (hk : ∀ r, 2 ^ k ≤ N r) (hn : n ≤ 16 * 4 ^ k) :
    2 * Real.sqrt t * |walkCorrection i j n U + walkCorrection j i n U| ≤ cost k n t i j U := by
  let X := magnetic U i j
  have hi : 2 * Real.sqrt t * (Real.sqrt V * gradientPath U X n) ≤
      V + 16 * (2 * k + 5) * t * integratedPlane i j n U := by
    have he := sq_nonneg (Real.sqrt V - Real.sqrt t * gradientPath U X n)
    rw [sub_sq,Real.sq_sqrt (show 0 ≤ V by positivity),mul_pow,Real.sq_sqrt ht] at he
    change _ ≤ V + 16 * (2 * k + 5) * t * integrated U X n
    linarith only [he,mul_le_mul_of_nonneg_left (gradient_path_sq U X hn) ht]
  have hj : 2 * Real.sqrt t * (Real.sqrt (totalFace U) * fieldPath U X n) ≤
      100000000 * (t * totalFace U) +
        (1/100000000:ℝ) * (128 * price (radius k) t * integratedPlane i j n U +
          (2 * (n:ℝ)^2) * exception (radius k) t U) := by
    have he := sq_nonneg (100000000 * (Real.sqrt t * Real.sqrt (totalFace U)) -
      fieldPath U X n)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (total_nn U),Real.sq_sqrt ht] at he
    have hp := field_path_sq U ht (radius_pos k) (magnetic_pure U i j) (magnetic_unit U i j) n
    change fieldPath U X n ^ 2 ≤ 128 * price (radius k) t * integratedPlane i j n U + _ at hp
    linarith only [he,hp]
  refine (mul_le_mul_of_nonneg_left (paired_transport U i j hk hn (Real.sqrt_nonneg _)
    (total_budget U)) (by positivity : 0 ≤ 2 * Real.sqrt t)).trans ?_
  unfold cost
  unfold X at hi hj
  linarith only [hi,mul_le_mul_of_nonneg_left hj (factor_nn k)]

theorem cost_mean (he : EvenPeriods N) {t : ℝ} {n k : ℕ} (ht : (k : ℝ) + 1 ≤ t)
    (hk : ∀ r, 2 * 2 ^ k ≤ N r) (hr : ∀ r, radius k ≤ N r) (hn : n ≤ 16 * 4 ^ k)
    {i j : Fin 4} (h : i ≠ j) :
    E t N (cost k n t i j) ≤ 10^16 * ((k:ℝ)+1) * V := by
  have h₀ : 0 < t := by linarith only [ht,Nat.cast_nonneg (α := ℝ) k]
  have hc := continuous_charPlaq G su2FundRep
  let X := integratedPlane (N := N) i j n
  let P := price (radius k) t
  let A := exception (N := N) (radius k) t
  have hx : Continuous X := plane_cont _ _ _
  have ha : Continuous A := exception_cont _ h₀.le
  have hg : Continuous (fun U ↦ V + (16 * (2 * k + 5) * t) * X U) :=
    continuous_const.add (continuous_const.mul hx)
  have hy : Continuous (fun U ↦ 128 * P * X U + (2 * (n:ℝ)^2) * A U) :=
    (continuous_const.mul hx).add (continuous_const.mul ha)
  have hb : Continuous (fun U ↦ 100000000 * (t * totalFace U) +
      (1/100000000:ℝ) * (128 * P * X U + (2 * (n:ℝ)^2) * A U)) :=
    (continuous_const.mul (continuous_const.mul total_cont)).add (continuous_const.mul hy)
  have hs : 0 ≤ E t N X :=
    ymExpect4D_nonneg G hc t N fun U ↦ sum_nonneg (s := range n)
      (fun s _ ↦ mass_nn (evolve U 0 s (magnetic U i j)))
  have he₁ : t * E t N X ≤ 8752 * V := plane_mean he h₀ h hk hn
  have he₂ : P * E t N X ≤ 50000000000 * (8752 * V) :=
    (mul_le_mul_of_nonneg_right (price_bound ht) hs).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he₁ (by norm_num))
  have he₃ : (n:ℝ)^2 * E t N A ≤ 256 * V :=
    exceptional_cost (even_lower he) h₀.le hr hn
  have he₄ : 100000000 * (t * E t N totalFace) + (1/100000000:ℝ) *
      (128 * P * E t N X + (2 * (n:ℝ)^2) * E t N A) ≤ 6000000000 * V := by
    linarith only [total_mean he h₀,he₂,he₃,show 0 ≤ V by positivity]
  have he₅ : 16 * (2 * k + 5) * t * E t N X ≤ 16 * (2 * k + 5) * (8752 * V) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he₁ (by positivity)
  have cm (c : ℝ) {f : Ω → ℝ} (h : Continuous f) :
      Continuous (fun U ↦ c * f U) := continuous_const.mul h
  unfold cost
  rw [ymExpect4D_add G hc t N (cm 22 hg) (cm (factor k) hb),
    ymExpect4D_const_mul,ymExpect4D_const_mul,
    ymExpect4D_add G hc t N (continuous_const (y := V)) (cm (16*(2*k+5)*t) hx),
    ymExpect4D_const G hc,ymExpect4D_const_mul,
    ymExpect4D_add G hc t N (cm 100000000 (cm t total_cont)) (cm (1/100000000) hy),
    ymExpect4D_const_mul,ymExpect4D_const_mul,ymExpect4D_const_mul,
    ymExpect4D_add G hc t N (cm (128 * P) hx) (cm (2 * (n:ℝ)^2) ha),
    ymExpect4D_const_mul,ymExpect4D_const_mul]
  have he₆ := mul_le_mul_of_nonneg_left he₄ (factor_nn k)
  unfold factor at he₆ ⊢
  unfold P X A at he₆
  unfold X at he₅
  linarith only [he₅,he₆,show 0 ≤ V by positivity,show 0 ≤ (k:ℝ) * V by positivity]

def transport (n : ℕ) (U : Ω) :=
  ∑ p : Plane, (walkCorrection p.val.1 p.val.2 n U + walkCorrection p.val.2 p.val.1 n U)

theorem split_correction (n : ℕ) (U : Ω) :
    correction n U = initial n U + transport n U := by
  unfold correction initial transport
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [extra,extra,add_add_add_comm]

theorem initial_cont (n : ℕ) : Continuous (initial (N := N) n) := by
  simp_rw [show initial (N := N) n = _ from funext (first_identity (N := N) n)]
  exact continuous_const.mul ((angular_cont _).sub (lossContact_cont _))

theorem transport_cont (n : ℕ) : Continuous (transport (N := N) n) := by
  have he : transport (N := N) n = fun U ↦ correction n U - initial n U :=
    funext fun U ↦ by rw [split_correction,add_sub_cancel_left]
  rw [he]
  exact (correction_cont n).sub (initial_cont n)

theorem transport_mean (he : EvenPeriods N) {t : ℝ} {n k : ℕ}
    (ht : (k : ℝ) + 1 ≤ t) (hk : ∀ r, 2 * 2 ^ k ≤ N r) (hr : ∀ r, radius k ≤ N r)
    (hn : n ≤ 16 * 4 ^ k) :
    Real.sqrt t * E t N (fun U ↦ |transport n U|) ≤ 3 * 10^16 * ((k:ℝ)+1) * V := by
  have hc := continuous_charPlaq G su2FundRep
  have h₀ : 0 ≤ t := by linarith only [ht,Nat.cast_nonneg (α := ℝ) k]
  have hl (i : Fin 4) : 2 ^ k ≤ N i := by have := hk i; omega
  let f (p : Plane) (U : Ω) := cost k n t p.val.1 p.val.2 U
  have hf (p : Plane) (_ : p ∈ univ) : Continuous (f p) := cost_cont k n h₀ _ _
  have hs (U : Ω) : 2 * Real.sqrt t * |transport n U| ≤ ∑ p : Plane, f p U := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
      0 ≤ 2 * Real.sqrt t)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun p _ ↦ cost_at U _ _ h₀ hl hn
  have hb := ymExpect4D_mono G hc t N (F := fun U ↦ 2 * Real.sqrt t * |transport n U|)
    (continuous_const.mul (transport_cont n).abs)
    (continuous_finsetSum _ hf) hs
  rw [ymExpect4D_const_mul,ymExpect4D_sum hc t univ f hf] at hb
  have h (p : Plane) : E t N (f p) ≤ 10^16 * ((k:ℝ)+1) * V :=
    cost_mean he ht hk hr hn p.property.ne
  have hq := hb.trans (sum_le_sum fun p _ ↦ h p)
  rw [sum_planes] at hq
  linarith only [hq]

theorem correction_mean (he : EvenPeriods N) {t : ℝ} {n k : ℕ}
    (ht : (k : ℝ) + 1 ≤ t) (hk : ∀ r, 2 * 2 ^ k ≤ N r) (hr : ∀ r, radius k ≤ N r)
    (hn : n ≤ 16 * 4 ^ k) :
    Real.sqrt t * |E t N (correction n)| ≤ 4 * 10^16 * ((k:ℝ)+1) * V := by
  have hc := continuous_charPlaq G su2FundRep
  have hl (i : Fin 4) : 2 ^ k ≤ N i := by have := hk i; omega
  have h₀ : 1 ≤ t := by linarith only [ht,Nat.cast_nonneg (α := ℝ) k]
  have ht' := lt_of_lt_of_le zero_lt_one h₀
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨ht'.le,by nlinarith only [h₀]⟩
  have hb := (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
    (first_bound he ht' hl hn)
  have ha := dominate t (transport_cont (N := N) n) (transport_cont n).abs (fun _ ↦ le_rfl)
  have heq : correction (N := N) n = fun U ↦ initial n U + transport n U :=
    funext (split_correction n)
  rw [heq,ymExpect4D_add G hc t N (initial_cont n) (transport_cont n)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  linarith only [hb,mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg t),
    transport_mean he ht hk hr hn,show 0 ≤ V by positivity,show 0 ≤ (k:ℝ)*V by positivity]

open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (side)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

def covering (j : ℕ) := Nat.log 2 j + 24

theorem covering_small {j : ℕ} (hj : 4096 ≤ j) : 8 * (covering j + 1) ≤ j := by
  have he (r : ℕ) (hr : 12 ≤ r) : 8 * (r + 24 + 1) ≤ 2 ^ r := by
    induction r,hr using Nat.le_induction with
    | base => decide
    | succ r hr ih => rw [pow_succ]; omega
  have hl : 12 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) hj
  exact (he _ hl).trans (Nat.pow_log_le_self _ (by omega))

theorem covering_periods {j : ℕ} (hj : 4096 ≤ j) :
    2 * 2 ^ covering j ≤ 2 ^ j ∧ radius (covering j) ≤ 2 ^ j := by
  have hs := covering_small hj
  have hp : 2 ^ (16 + covering j) ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have he : radius (covering j) ≤ 32776 * (covering j) := by
    unfold radius side
    have ha := Nat.sqrt_le_self (4096 * covering j)
    have hb : 24 ≤ covering j := Nat.le_add_left _ _
    omega
  have ht := Nat.lt_two_pow_self (n := covering j)
  rw [pow_add] at hp
  norm_num at hp
  constructor <;> omega

theorem covering_time {j : ℕ} (hj : 4096 ≤ j) {t : ℝ} (ht : t ≤ j) :
    depth j t + depth j t ≤ 16 * 4 ^ covering j := by
  have h₀ : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have he : price (radius j) t ≤ 100000000000 * j := by
    unfold price radius
    push_cast
    linarith only [h₀,ht,side_upper j]
  have hd : depth j t ≤ 50000000000000 * j ^ 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg (j:ℝ)]
  have hz : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by decide) j
  have hs := Nat.pow_le_pow_left hz.le 2
  rw [← pow_mul,mul_comm _ 2,pow_mul,pow_succ] at hs
  unfold covering
  rw [pow_add]
  norm_num at hs ⊢
  rw [sq] at hd
  omega

theorem at_adjoint_depth (he : EvenPeriods N) {j : ℕ} (hj : 4096 ≤ j)
    (hl : ∀ r, 2 ^ j ≤ N r) {t : ℝ} (ht : t ∈ band j) :
    let n := depth j t + depth j t
    Real.sqrt t * E t N (fun U ↦ |transport n U|) ≤
      3 * 10^16 * ((covering j : ℝ) + 1) * V ∧
    Real.sqrt t * |E t N (correction n)| ≤ 4 * 10^16 * ((covering j : ℝ) + 1) * V := by
  have ht₁ : (covering j : ℝ) + 1 ≤ t := by
    have hh : 8 * ((covering j : ℝ) + 1) ≤ j := by exact_mod_cast covering_small hj
    linarith only [hh,lower_speed ht]
  have ht₂ : t ≤ j := by
    linarith only [(band_bound (by omega) ht).2,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨h₁,h₂⟩ := covering_periods hj
  have hn := covering_time hj ht₂
  exact ⟨transport_mean he ht₁ (fun r ↦ h₁.trans (hl r)) (fun r ↦ h₂.trans (hl r)) hn,
    correction_mean he ht₁ (fun r ↦ h₁.trans (hl r)) (fun r ↦ h₂.trans (hl r)) hn⟩

end
end Aperanton.TheFullWilsonTransportResponseAtLogarithmicCostInTheHeatTime4D
