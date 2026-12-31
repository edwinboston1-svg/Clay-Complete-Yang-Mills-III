/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D
import Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D

/-!
# The conditional angular moment in the Wilson slope

Use the contrast of the two interior cuts as the exterior test in
the radial Ward identity. Its variance pays for the angular term.
Its positive density pays for the terminal terms, with the original
summable allowance. Both estimates use the physical half box.
-/

namespace Aperanton.TheConditionalAngularMomentOfTheUnnormalizedWilsonSlope4D

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
open Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D

open Aperanton.Psychrotes (linkMul)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D hiding terminal
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D hiding reading
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (even_overlap)

open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (heatStep)
open Filter
open Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D
open Aperanton.RadialCancellationAtTheWilsonPlaquetteWithEveryExteriorTest4D hiding radial
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
open Aperanton.SliceInsertionTrace4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.Klitys (defectSlope)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D (dominate)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ

open Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.SlabPolynomialCluster4D (continuous_shift0Conf)
open Aperanton.RegionConditionalExpectation4D
  (regionCondExpect continuous_regionCondExpect ymExpect4D_mul_regionCondExpect_eq)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
  (slab_pos wilsonLayer_continuous wilsonLayer_pos)

local notation "C" => su2GaugeCarrier
variable {m : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S
local notation "Ω" => (Link4D P → G)
local notation "Λ" => Site4D P

def test (m a n : ℕ) (t : ℝ) (U : Link4D (cons4 (m + 1) (spaceSides m)) → G) :=
  contrast C t (spaceSides m) n (m+1) (shift0Conf (a : ℤ) U)

theorem test_cont (a n : ℕ) (t : ℝ) : Continuous (test m a n t) :=
  (contrast_cont C t S n (m+1)).comp (continuous_shift0Conf G a)

theorem test_mean {n : ℕ} (hm : m = n + n + 1) (a : ℕ) (t : ℝ) :
    E t P (test m a n t) = 0 := by
  unfold test
  rw [ymExpect4D_shift0Conf]
  exact contrast_mean C t S n (m+1) (by omega)

def gain (m : ℕ) (t : ℝ) :=
  Real.exp ((swapDefect4D G χ t (m+1) - axisLoss C t (spaceSides m) (2*(m+1))) / 2) - 1

theorem test_norm {n : ℕ} (hm : m = n + n + 1) (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    E t P (fun U ↦ test m a n t U ^ 2) ≤ gain m t := by
  unfold test gain
  rw [ymExpect4D_shift0Conf G χ t P a (fun U ↦ contrast C t S n (m+1) U ^ 2),
    ← axisLoss_eq_defect (m := m) ht]
  exact contrast_bound C t S n (m+1) (by omega)

theorem test_domination (a n : ℕ) (t : ℝ) (U : Ω) :
    |test m a n t U| ≤ test m a n t U + 2 := by
  have h : -1 ≤ test m a n t U := by
    unfold test contrast
    rw [← zero_sub (1 : ℝ)]
    apply sub_le_sub_right
    have hP := slab_pos (sliceHaar3D G S) (wilsonLayer_continuous C t S)
      (wilsonLayer_pos C t S)
    unfold SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D.tilt
    exact (mul_pos (div_pos (circle_pos C t S (m+1)) (circle_pos C t S (2*(m+1))))
      (div_pos (hP _ _ _) (hP _ _ _))).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def onCut (a n : ℕ) (e : Link4D P) : Prop :=
  e.2 ≠ 0 ∧ (linkTime e = (a : ZMod (m+1)) ∨
    linkTime e = ((a+(n+1) : ℕ) : ZMod (m+1)))

theorem test_congr (a n : ℕ) (t : ℝ) {U V : Ω}
    (h : ∀ e : Link4D P, onCut a n e → U e = V e) :
    test m a n t U = test m a n t V := by
  unfold test contrast
  rw [moved_cuts, moved_cuts]
  refine congrArg (· - 1) (congrArg
    (SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D.tilt C t S n (m+1)) ?_)
  exact Prod.ext (funext fun e ↦ h _ ⟨Fin.succ_ne_zero e.2, Or.inl rfl⟩)
    (funext fun e ↦ h _ ⟨Fin.succ_ne_zero e.2, Or.inr rfl⟩)

theorem cut_outside {n a : ℕ} (hw : a + (n + 1) ≤ m) (e : Link4D P)
    (he : onCut a n e) : ¬ slabInterior (a : ZMod (m+1)) (n+1) e := by
  rintro (⟨h,_⟩ | ⟨_, k, hk, h⟩)
  · exact he.1 h
  have e' : linkTime e = ((a + 1 + k : ℕ) : ZMod (m+1)) := by
    rw [h, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rcases he.2 with h₁ | h₂
  · have hv := congrArg ZMod.val (h₁.symm.trans e')
    rw [ZMod.val_natCast_of_lt (by omega : a < m+1),
      ZMod.val_natCast_of_lt (by omega : a+1+k < m+1)] at hv
    omega
  · have hv := congrArg ZMod.val (h₂.symm.trans e')
    rw [ZMod.val_natCast_of_lt (by omega : a+(n + 1) < m+1),
      ZMod.val_natCast_of_lt (by omega : a+1+k < m+1)] at hv
    omega

theorem cut_distance {n a : ℕ} (hm : m = n + n + 1) (ha : a ≤ n)
    (e : Link4D P) (he : onCut a n e) :
    min a (n - a) ≤ radial e.1 := by
  change min a (n - a) ≤ m / 2 - min (linkTime e).val (m - (linkTime e).val)
  rcases he.2 with h | h
  · rw [h, ZMod.val_natCast_of_lt (by omega : a < m+1)]
    omega
  · rw [h, ZMod.val_natCast_of_lt (by omega : a+(n + 1) < m+1)]
    omega

theorem test_free {n a b : ℕ} (hm : m = n + n + 1) (ha : a ≤ n)
    (hb : b < min a (n - a)) (t : ℝ) (x : Λ) (hx : radial x ≤ b) (i : Fin 4)
    {U V : Ω} (h : ∀ e : Link4D P, e ≠ (x,i) → U e = V e) :
    test m a n t U = test m a n t V := by
  apply test_congr
  intro e he
  apply h
  rintro rfl
  exact (not_le_of_gt (hx.trans_lt hb)) (cut_distance hm ha _ he)

set_option maxHeartbeats 800000 in
-- The two slab integrals require unfolding dependent link types under the time shift.
theorem test_exchange {n a : ℕ} (hm : m = n + n + 1) (ha : 0 < a) (ha' : a ≤ n)
    {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : Continuous f)
    (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed (a : ZMod (m+1)) (n+1) e → U e = V e) →
      f U = f V) :
    E t P (fun U ↦ test m a n t U * f U) = E t P (fun U ↦ seam m t U * f U) := by
  have hw : a + (n + 1) ≤ m := by omega
  have hc := continuous_charPlaq G su2FundRep
  have hext (U V : Ω)
      (h : ∀ e : Link4D P, ¬ slabInterior (a : ZMod (m+1)) (n+1) e → U e = V e) :
      test m a n t U = test m a n t V :=
    test_congr a n t fun e he ↦ h e (cut_outside hw e he)
  rw [projected_seam ht hm ha hw hf hl,
    ymExpect4D_mul_slab_eq G hc t (a : ZMod (m+1)) (w := n+1) (by omega)
      (by omega) (test_cont a n t) hf hext hl]
  refine Eq.trans ?_ (ymExpect4D_shift0Conf G χ t P a (fun U ↦
    contrast C t S n (m+1) U * reading t a n f U))
  apply congrArg (E t P)
  funext U
  unfold test
  refine congrArg (contrast C t S n (m+1) (shift0Conf (a : ℤ) U) * ·) ?_
  simp only [reading, moved_cuts, Nat.cast_add]

private theorem time_step {N : Fin 4 → ℕ} (x : Site4D N) (i : Fin 4) :
    x + unitStep i = shiftSite4D x i := by
  funext l
  by_cases h : l = i
  · subst l
    simp [unitStep,shiftSite4D]
  · simp [unitStep,shiftSite4D,Function.update_of_ne h,Pi.single_eq_of_ne h]

private theorem time_loop {N : Fin 4 → ℕ} (U : Link4D N → G) (x : Site4D N)
    {i j : Fin 4} (hij : i < j) :
    loop U i j x = plaquetteHolonomy4D U (x,⟨(i,j),hij⟩) := by
  simp only [loop,path,time_step,plaquetteHolonomy4D,mul_inv_rev,mul_assoc]

private theorem loss_midpoint (hm : 0 < m) (U : Ω) :
    sumLoss (mid m hm) U = 12 - midpointPlaqSum G χ m hm U := by
  have he (p : Plane) : lossAt U p.val.1 p.val.2 (mid m hm) =
      2 - χ (plaquetteHolonomy4D U (mid m hm,p)) := by
    rw [loss_real,char_quat,squareQ,time_loop _ _ p.property]
  change (∑ p : Plane, lossAt U p.val.1 p.val.2 (mid m hm)) =
    12 - ∑ p : Plane, χ (plaquetteHolonomy4D U (mid m hm,p))
  simp_rw [he]
  rw [sum_sub_distrib,sum_planes (fun _ ↦ 2)]
  norm_num

theorem projected_balance {n a k : ℕ} (hm : m = n + n + 1) (hp : 0 < m)
    (ha : a ≤ n) (hk : k < min a (n - a)) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    defectSlope χ t (m+1) = 64 * ((m+1 : ℕ) : ℝ)^4 / damping t d 0 *
      (E t P (fun U ↦ test m a n t U * angularSum (mid m hp) k d t U) +
        E t P (fun U ↦ test m a n t U * terminalSum (mid m hp) k d t U)) := by
  have hh : Beyond radial (radial (mid m hp) + k) (test m a n t) := by
    rw [radial_mid, zero_add]
    intro i x hx q s U
    exact test_free hm ha hk t x hx i fun _ h ↦ Function.update_of_ne h _ _
  have he := exterior_angular (mid m hp) (fun i ↦ (side_bounds hp i).1) ht k d
    (radial_radius hp) (test_cont a n t) hh
  have hl : ∀ U V : Ω,
      (∀ e : Link4D P, slabClosed (a : ZMod (m+1)) (n+1) e → U e = V e) →
        sumLoss (mid m hp) U = sumLoss (mid m hp) V := by
    intro U V h
    rw [loss_midpoint, loss_midpoint, midpoint_local hm hp (by omega) ha U V h]
  rw [test_mean hm, mul_zero, zero_add,
    test_exchange hm (by omega) ha ht.le (sumLoss_cont _) hl] at he
  have hd : 0 < damping t d 0 := lt_of_lt_of_le (by positivity) (damping_lower ht.le d 0)
  rw [seam_loss hp ht.le]
  apply mul_right_cancel₀ hd.ne'
  rw [mul_right_comm (_ / _) _ (damping t d 0),div_mul_cancel₀ _ hd.ne']
  linear_combination 16 * ((m + 1 : ℕ) : ℝ)^4 * he

theorem projected_terminal {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : a ≤ n)
    {j B : ℕ} (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) (hj : t ≤ j)
    (hn : 3 * depth j t + 2 * radius j < min a (n - a)) :
    |E t P (fun U ↦ test m a n t U *
      terminalSum (mid m hp) (runLength j t) (degree j) t U)| ≤
        768 * (1+(B:ℝ)^4)^2 * Real.exp (-22 * j) := by
  have hc := test_cont (m := m) a n t
  have hw : Continuous (fun U ↦ test m a n t U + 2) := hc.add continuous_const
  have he : E t P (fun U ↦ test m a n t U + 2) = 2 := by
    have hs := continuous_charPlaq G su2FundRep
    rw [ymExpect4D_add G hs t P hc continuous_const, ymExpect4D_const G hs, test_mean hm,zero_add]
  have hf := hc.mul (terminal_sum_cont (mid m hp) (runLength j t) (degree j) t)
  refine (dominate t hf hf.abs (fun _ ↦ le_rfl)).trans ?_
  refine terminal_scale (mid m hp) (fun i ↦ (side_bounds hp i).1)
    (fun i ↦ hk.trans (side_bounds hp i).2.1) (fun i ↦ (side_bounds hp i).2.2.trans hv)
    ht hj hc hw (test_domination a n t) he (radial_radius hp)
    (b := 3 * depth j t) (by rw [radial_mid,zero_add]) ?_
  intro x hx i g U
  refine congrArg (· + 2) (test_free hm ha hn t x hx i ?_)
  intro e hne
  simp only [linkMul,ite_eq_right hne]

/-- Conditional angular second moment for the chosen set of integrated links. -/
def angularMoment (hp : 0 < m) (j : ℕ) (t : ℝ) (T : Link4D P → Prop) [DecidablePred T]
    (c : ℝ) :=
  E t P (fun U ↦ (regionCondExpect G χ t T
    (angularSum (mid m hp) (runLength j t) (degree j) t) U - c) ^ 2)

theorem angular_bound {n : ℕ} (hm : m = n + n + 1) (hp : 0 < m)
    (a j : ℕ) {t : ℝ} (ht : 0 ≤ t) (T : Link4D P → Prop) [DecidablePred T]
    (hT : ∀ e : Link4D P, onCut a n e → ¬ T e) (c : ℝ) :
    |E t P (fun U ↦ test m a n t U * angularSum (mid m hp) (runLength j t) (degree j) t U)| ≤
      Real.sqrt (gain m t * angularMoment hp j t T c) := by
  let F := angularSum (mid m hp) (runLength j t) (degree j) t
  let R := regionCondExpect G χ t T F
  have hs := continuous_charPlaq G su2FundRep
  have hf : Continuous F := angular_sum_cont (mid m hp) _ _ ht
  have hr : Continuous R := (continuous_regionCondExpect G hs t T hf).2
  have hu := test_cont (m := m) a n t
  have hw : Continuous (fun U ↦ R U - c) := hr.sub continuous_const
  have h₁ : Continuous (fun U ↦ test m a n t U * R U) := hu.mul hr
  have h₂ : Continuous (fun U ↦ c * test m a n t U) := continuous_const.mul hu
  have he (U : Ω) : test m a n t U * (R U - c) =
      test m a n t U * R U - c * test m a n t U := by ring
  have hcs := ymExpect4D_cauchy_schwarz_sq hs t hu hw
  simp_rw [he] at hcs
  rw [ymExpect4D_sub G hs t P h₁ h₂, ymExpect4D_const_mul, test_mean hm, mul_zero,
    sub_zero] at hcs
  have ho (U V : Ω) (h : ∀ e, ¬ T e → U e = V e) : test m a n t U = test m a n t V :=
    test_congr a n t fun e he' ↦ h e (hT e he')
  rw [ymExpect4D_mul_regionCondExpect_eq G hs t T hu hf ho]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right (test_norm hm a ht)
    (ymExpect4D_nonneg G hs t P fun _ ↦ sq_nonneg _)))

theorem conditional_slope {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : a ≤ n)
    {j B : ℕ} (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 < t) (hj : t ≤ j)
    (hn : 3 * depth j t + 2 * radius j < min a (n - a))
    (T : Link4D P → Prop) [DecidablePred T]
    (hT : ∀ e : Link4D P, onCut a n e → ¬ T e) (c : ℝ) :
    |defectSlope χ t (m+1)| ≤ 64 * ((m+1 : ℕ) : ℝ)^4 / damping t (degree j) 0 *
      (Real.sqrt (gain m t * angularMoment hp j t T c) +
        768 * (1+(B:ℝ)^4)^2 * Real.exp (-22 * j)) := by
  have hd : 0 < damping t (degree j) 0 :=
    lt_of_lt_of_le (by positivity) (damping_lower ht.le _ _)
  have hr : runLength j t < min a (n - a) := by unfold runLength; omega
  rw [projected_balance hm hp ha hr (degree j) ht,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 64 * ((m+1 : ℕ) : ℝ)^4 / damping t (degree j) 0)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (angular_bound hm hp a j ht.le T hT c)
      (projected_terminal hm hp ha hk hv ht.le hj hn))) (by positivity)

private theorem terminal_charge (hm : 0 < m) {j B : ℕ}
    (hv : 2 * (m + 1) ≤ 2 ^ j * B) {t : ℝ} (ht : 0 < t) :
    64 * ((m + 1 : ℕ) : ℝ)^4 / damping t (degree j) 0 *
      (768 * (1+(B:ℝ)^4)^2 * Real.exp (-22 * j)) ≤ allowance B j := by
  have hp : 1/2 ≤ damping t (degree j) 0 :=
    (le_add_of_nonneg_left (by positivity)).trans (damping_lower ht.le _ _)
  have hd : 0 < damping t (degree j) 0 := lt_of_lt_of_le (by norm_num) hp
  have hV : 8 * ((m+1:ℕ):ℝ)^4 ≤ (B:ℝ)^4 * Real.exp (3*j) := by
    have hu := volume_le (N := P) (fun i ↦ (side_bounds hm i).2.2.trans hv)
    have hcard : Fintype.card (Site4D P) = 8 * (m+1)^4 := by
      rw [Fintype.card_pi]
      simp_rw [ZMod.card]
      rw [Fin.prod_univ_four]
      change (m+1) * (2*(m+1)) * (2*(m+1)) * (2*(m+1)) = _
      ring
    rw [hcard,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hu
    exact hu
  have ha : 64 * ((m+1:ℕ):ℝ)^4 / damping t (degree j) 0 ≤
      16 * ((B:ℝ)^4 * Real.exp (3*j)) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp).trans ?_
    linarith only [hV]
  refine (mul_le_mul_of_nonneg_right ha (by positivity :
    0 ≤ 768 * (1+(B:ℝ)^4)^2 * Real.exp (-22 * j))).trans_eq ?_
  unfold allowance
  rw [show (j:ℝ)*(-19) = 3*j + -22*j by ring, Real.exp_add]
  ring

/-- On every sufficiently late dyadic scale, the integrated region may be
chosen arbitrarily off the two cuts, including all links off the cuts. -/
theorem uniform_conditional_slope (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (m n : ℕ) (hp : 0 < m), m = n + n + 1 →
      2 ^ (j + 1) ≤ m + 1 → 2 * (m + 1) ≤ 2 ^ j * B → ∀ t : ℝ, 0 < t → t ≤ j →
      ∀ (T : Link4D (cons4 (m+1) (spaceSides m)) → Prop) [DecidablePred T],
        (∀ e, onCut (n/2) n e → ¬ T e) → ∀ c : ℝ,
        |defectSlope χ t (m+1)| ≤ 64 * ((m+1 : ℕ) : ℝ)^4 / damping t (degree j) 0 *
          Real.sqrt (gain m t * angularMoment hp j t T c) + allowance B j := by
  filter_upwards [eventually_inside_collar] with j h
  intro m n hp hm hL hv t ht hj T _ hT c
  rw [pow_succ] at hL
  obtain ⟨hk,hr⟩ := h n (by omega) t hj
  have hu := conditional_slope hm hp (by omega : n/2 ≤ n) (by omega : radius j ≤ m+1) hv
    ht hj (by omega) T hT c
  rw [mul_add] at hu
  exact hu.trans (add_le_add le_rfl (terminal_charge hp hv ht))

end
end Aperanton.TheConditionalAngularMomentOfTheUnnormalizedWilsonSlope4D
