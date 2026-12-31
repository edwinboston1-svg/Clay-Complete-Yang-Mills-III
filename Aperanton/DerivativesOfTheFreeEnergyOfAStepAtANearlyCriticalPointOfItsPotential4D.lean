/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
import Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
import Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
import Aperanton.PathHomotopyUniversalCover4D
/-!
# The derivatives of the free energy of a step at a nearly critical point of its potential

Namespace `Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`potMean`, `BddMeas` (root 2680): means under a weight `exp (-Φ)`; `rightDer`, `rightDers`,
`hasDerivAt_rightMove` (root 2684): derivatives along right moves; `paramFree`, `paramMean`,
`unitOn`, `lawInvariant_haar` (root 2694): the free energy of a potential with a parameter, the
matrices of a configuration with a set of links at the unit; `LiftRule`, `liftRule_lin`
(root 2704); `SmallWeight`, `NearTo`, `abs_linDer_paramFree_two_sub_le`,
`abs_linDer_paramFree_three_sub_le` (root 2717): the derivatives of a free energy from bounds on
an event; `haarBall_lower_regular`, `lieTangent`, `carrierRange` (the module
SimpleLieMatrixReduction4D): the Haar measure of a small ball; `expSurjDelta_spec` (root 533):
the logarithm near the unit; `fieldRoot` (root 2724);
`matrixHom` (root 2741).

## What it proves

1. `potMean_indicator_le`: THE COMPARISON OF TWO EVENTS UNDER ONE WEIGHT: if the potential is at
   least `m + h` on `A` and at most `m + u` on `B`, the mean of the indicator of `A` is at most
   `exp (u - h)` divided by the measure of `B`. It takes no convexity, no chart and no Jacobian.
2. `exists_segment`: two configurations of a compact connected simple Lie group whose links off a
   set `S` are within `b` of each other are joined by one exponential segment
   `t ↦ U₀ exp (t x)`, `x` a direction of the links off `S` with the square norm between the
   distance and twice the distance. `measure_freeBall`, `smallBallLog_le`: the measure of the
   configurations within `r` of `U₀` at every free link.
3. `NearMinimum`: a point where the slope of a potential along the free links is at most `g`,
   its second derivative within `2 b` of it lies between `lam` and `Lam`, and the potential at
   every configuration with a free link farther than `b` is larger by `h`.
   `smallWeight_of_sharp`: AT THE SHARPNESS `k`, with `n` free links, the slope at most `Γ √k`
   and the second derivative between `c k` and `Λ k`: the mean of the configurations farther
   than `s` from the point, `s² = (4 / (c k)) (W + Γ² / c)`,
   `W = n (C (1 + log k + log (1 / b)) + 2 Γ + 2 Λ) + p log (1 / e)`, is at most `e ^ p`, `C`
   a constant of the group.
4. `liftRule_right`: every direction `Y` of the free links is a lift of every direction `X` of the
   parameter. `NearLift`: the force of the pair `(X, Y)` has the slope `ρ` along the free links at
   the point. `abs_second_sub_le`, `abs_third_sub_le`: THE SECOND AND THE THIRD DERIVATIVE OF THE
   FREE ENERGY ARE THOSE OF THE POTENTIAL AT THE POINT ALONG THE LIFTS, up to the changes of the
   functions within `s` of it.
5. `abs_second_sub_mean_le`, `abs_third_sub_mean_le`, `sum_abs_mean_le`: the same against the MEANS
   of the derivatives of the potential along the lifts. The third derivative of the free energy
   then reads the changes of the forces and of the second functions alone: a bound of the third
   derivatives of the fine potential near the point passes to the coarse one, in every norm that is
   a sum of absolute values, WITH NO DERIVATIVE OF THE FOURTH ORDER.

## The row

Root 2717 has the derivatives of a free energy from an event of large probability and bounds on
it; the event itself and the bounds are its hypotheses. This module has the event for a potential of
a compact connected simple Lie group with a set of links at the unit, from the second derivatives
near one point, and the bounds on it from the derivatives of the potential of the next order.

## The constants at the values the hypotheses force

At the sharpness `κ`, `n` free links, `e = κ^(-10)`, `p = 3`:
`W = n (C (1 + log κ + log (1 / b)) + 2 Γ + 2 Λ) + 30 log κ` and
`s² = (4 / (c κ)) (W + Γ² / c)`, of the order `n log κ / κ`. AGAINST THE QUANTITY `W` IS
COMPARED WITH: `h`, of the order `κ b²` for a potential of the sharpness `κ`, so `n log κ` has
to stay below a multiple of `κ b²`: this holds for `n` a power of `log κ` and `b` fixed. With
`ρ ≤ √κ` and `K, K₂` of the order `κ` the forces change by `2 ρ s + 2 K s²`, a power of
`log κ` times `n`, and the second functions by `2 K₂ s`, of the order `√κ`: AGAINST THE
DERIVATIVES THEMSELVES, of the order `κ`, the errors of 4 and 5 are smaller by `√κ` up to
powers of `n` and of `log κ`.

## The controls

`S` = all the links: `n = 0`, every configuration is at the distance zero, and the far event is
empty. One free link and the potential `(κ / 2) |x|²`: the far event has the mean of a Gaussian
tail `exp (-κ s² / 2)`, below the bound `exp (-κ s² / 4)` times the inverse measure of a ball of
the radius `κ^(-1/2)`. The zero lift `Y = 0`: its slope `ρ` is the mixed second derivative, of the
order `κ`, the forces change by `√κ`, and the bound of 4 is of the order `κ`, the size of the second
derivative: the lifts make the errors small.

## The field it works towards

The members near of the orders two and three, and the form, of the class of a level at the next
level (the plan page of the wall, section 24.80), for the chart modulus of the weight of every
level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727),
for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`indicator_one_mem`; `bddMeas_indicator`; `potMean_le_of_le`; `potMean_indicator_le`;
`bddMeas_abs`; `sum_abs_potMean_le`; `abs_sub_le_twice`; `le_of_deriv_nonneg_unit`;
`taylor_lower`; `taylor_upper`; `expMove`; `expMove_zero`; `expSegment_lower`;
`expSegment_upper`; `expSegment_osc_two`; `expSegment_osc_one`; `contDiff_slice`;
`rightDer_slice`; `rightDers_slice`; `freeDirs`; `offDist`; `offDist_nonneg`; `frob_le_offDist`;
`offDist_le`; `expMove_at`; `exists_segment`; `smallBallLog`; `exists_smallBallLog_le`;
`measure_freeBall`; `measurable_offDist`; `smallBallConst`; `smallBallConst_nonneg`;
`smallBallLog_le`; `NearMinimum`; `bddMeas_potential`; `potential_far_ge`; `potential_ball_le`;
`measurableSet_near`; `mean_far_le`; `smallWeight_far`; `smallWeight_of_sharp`; `liftRule_right`;
`slice_osc_one`; `slice_osc_two`; `NearLift`; `NearFlat`; `nearTo_flat`; `nearTo_lift`;
`abs_second_sub_le`; `abs_third_sub_le`; `abs_second_sub_mean_le`; `abs_third_sub_mean_le`;
`sum_abs_mean_le`.

## The domain of the statements

Section 1: every probability space, bounded measurable potentials. Section 2: every complete real
normed algebra. Section 3: products of two real normed algebras. Sections 4 to 6: every compact
connected simple Lie group with its carrier, every finite set of links, every set `S` of links at
the unit, every smooth potential; Section 6: every finite-dimensional real normed algebra of
parameters.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section


open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer hasFDerivAt_of_smooth rightField leftField rightDer rightDer_apply rightDers
    contDiff_rightDer contDiff_rightDers hasDerivAt_rightMove)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_add bddMeas_mul bddMeas_const bddMeas_exp_neg integrable_of_bddMeas potMean
    potCov potCum3 potInt_pos potMean_add potMean_nonneg)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (LawInvariant paramFree paramMean paramCov paramCumThree bddMeas_param rightField_prod unitOn
    continuous_unitOn lawInvariant_haar)
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
  (LiftRule liftRule_lin liftRule_two liftRule_three)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
  (NearTo nearTo_of_event SmallWeight smallWeight_mono abs_potMean_le_of_abs_le_add
    abs_potCov_le_of_nearTo abs_potCum3_le_of_nearTo abs_linDer_paramFree_two_sub_le
    abs_linDer_paramFree_three_sub_le)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (fieldRoot fieldRoot_nonneg fieldRoot_mul_self)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (frobNorm_exp_sub_one_le_of_mem)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_spec)

/-! ## Section 1. The mean of an event on which the potential is large -/

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem indicator_one_mem (A : Set Ω) (ξ : Ω) :
    0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) ξ ∧ A.indicator (fun _ ↦ (1 : ℝ)) ξ ≤ 1 := by
  by_cases h : ξ ∈ A
  · rw [Set.indicator_of_mem h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

theorem bddMeas_indicator {A : Set Ω} (hA : MeasurableSet A) :
    BddMeas (A.indicator fun _ ↦ (1 : ℝ)) :=
  ⟨measurable_const.indicator hA, 1, fun ξ ↦ by
    rw [abs_of_nonneg (indicator_one_mem A ξ).1]
    exact (indicator_one_mem A ξ).2⟩

/-- The mean under a weight is monotone. -/
theorem potMean_le_of_le (hΦ : BddMeas Φ) {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g)
    (h : ∀ ξ, f ξ ≤ g ξ) : potMean μ Φ f ≤ potMean μ Φ g := by
  have hE := bddMeas_exp_neg hΦ
  unfold potMean
  refine div_le_div_of_nonneg_right ?_ (potInt_pos μ hΦ).le
  exact integral_mono (integrable_of_bddMeas μ (bddMeas_mul hE hf))
    (integrable_of_bddMeas μ (bddMeas_mul hE hg)) fun ξ ↦
      mul_le_mul_of_nonneg_left (h ξ) (Real.exp_pos _).le

/-- **THE COMPARISON OF TWO EVENTS UNDER ONE WEIGHT**: if the potential is at least `m + h` on `A`
    and at most `m + u` on `B`, the mean of the indicator of `A` is at most `exp (u - h)` divided by
    the measure of `B`. -/
theorem potMean_indicator_le (hΦ : BddMeas Φ) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {m h u : ℝ} (h1 : ∀ ξ ∈ A, m + h ≤ Φ ξ) (h2 : ∀ ξ ∈ B, Φ ξ ≤ m + u)
    (hq : 0 < μ.real B) :
    potMean μ Φ (A.indicator fun _ ↦ (1 : ℝ)) ≤ Real.exp (u - h) / μ.real B := by
  have hE := bddMeas_exp_neg hΦ
  have hnum : ∫ ξ, Real.exp (-Φ ξ) * A.indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ ≤
      Real.exp (-(m + h)) := by
    have k : ∀ ξ, Real.exp (-Φ ξ) * A.indicator (fun _ ↦ (1 : ℝ)) ξ ≤ Real.exp (-(m + h)) :=
      fun ξ ↦ by
        by_cases hξ : ξ ∈ A
        · rw [Set.indicator_of_mem hξ, mul_one]
          exact Real.exp_le_exp.mpr (neg_le_neg (h1 ξ hξ))
        · rw [Set.indicator_of_notMem hξ, mul_zero]
          exact (Real.exp_pos _).le
    refine (integral_mono (integrable_of_bddMeas μ (bddMeas_mul hE (bddMeas_indicator hA)))
      (integrable_const _) k).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  have hden : Real.exp (-(m + u)) * μ.real B ≤ ∫ ξ, Real.exp (-Φ ξ) ∂μ := by
    have k : ∀ ξ, Real.exp (-(m + u)) * B.indicator (fun _ ↦ (1 : ℝ)) ξ ≤ Real.exp (-Φ ξ) :=
      fun ξ ↦ by
        by_cases hξ : ξ ∈ B
        · rw [Set.indicator_of_mem hξ, mul_one]
          exact Real.exp_le_exp.mpr (neg_le_neg (h2 ξ hξ))
        · rw [Set.indicator_of_notMem hξ, mul_zero]
          exact (Real.exp_pos _).le
    have e : ∫ ξ, Real.exp (-(m + u)) * B.indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ =
        Real.exp (-(m + u)) * μ.real B := by
      rw [integral_const_mul, integral_indicator_const _ hB, smul_eq_mul, mul_one]
    rw [← e]
    exact integral_mono (integrable_of_bddMeas μ (bddMeas_mul (bddMeas_const _)
      (bddMeas_indicator hB))) (integrable_of_bddMeas μ hE) k
  have hB0 : 0 < Real.exp (-(m + u)) * μ.real B := mul_pos (Real.exp_pos _) hq
  unfold potMean
  refine (div_le_div₀ (Real.exp_pos _).le hnum hB0 hden).trans (le_of_eq ?_)
  have e2 : Real.exp (-(m + h)) = Real.exp (-(m + u)) * Real.exp (u - h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e2, mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem bddMeas_abs {A : Ω → ℝ} (hA : BddMeas A) : BddMeas fun ξ ↦ |A ξ| := by
  obtain ⟨hm, C, hC⟩ := hA
  exact ⟨continuous_abs.measurable.comp hm, C, fun ξ ↦ by
    rw [abs_abs]
    exact hC ξ⟩

/-- **The sum of the absolute values of the means** of a finite family is at most the mean of the
    sum of the absolute values. -/
theorem sum_abs_potMean_le (hΦ : BddMeas Φ) {I : Type*} (A : Finset I) {T : I → Ω → ℝ}
    (hT : ∀ i ∈ A, BddMeas (T i)) :
    BddMeas (fun ξ ↦ ∑ i ∈ A, |T i ξ|) ∧
      ∑ i ∈ A, |potMean μ Φ (T i)| ≤ potMean μ Φ fun ξ ↦ ∑ i ∈ A, |T i ξ| := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨bddMeas_const 0, potMean_nonneg μ Φ fun _ ↦ le_rfl⟩
  | insert a A ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    have h3 := hT a (Finset.mem_insert_self a A)
    have h4 : |potMean μ Φ (T a)| ≤ 0 + 1 * potMean μ Φ fun ξ ↦ |T a ξ| :=
      abs_potMean_le_of_abs_le_add μ hΦ h3 (bddMeas_abs h3) fun ξ ↦ by linarith
    simp only [Finset.sum_insert ha]
    refine ⟨bddMeas_add (bddMeas_abs h3) h1, ?_⟩
    rw [potMean_add μ hΦ (bddMeas_abs h3) h1]
    linarith

end Laplace

/-! ## Section 2. A function along a segment -/

section Segment

theorem abs_sub_le_twice {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M := by
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem le_of_deriv_nonneg_unit {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (h0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (h s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(h s).deriv]
        exact h0 s (interior_subset hs))
  exact hm ⟨le_rfl, zero_le_one⟩ ht ht.1

/-- A function on `[0, 1]` from below by its value and slope at `0` and a bound of its second
    derivative from below. -/
theorem taylor_lower {f f₁ f₂ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f₁ t) t)
    (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t) {c : ℝ} (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ f₂ t) :
    f 0 + f₁ 0 + c / 2 ≤ f 1 := by
  have hd1 : ∀ s, HasDerivAt (fun s ↦ f₁ s - c * s) (f₂ s - c) s := fun s ↦ by
    have h := (hasDerivAt_id s).const_mul c
    rw [mul_one] at h
    exact (h2 s).sub h
  have k1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f₁ 0 + c * t ≤ f₁ t := fun t ht ↦ by
    have h : f₁ 0 - c * 0 ≤ f₁ t - c * t :=
      le_of_deriv_nonneg_unit hd1 (fun s hs ↦ sub_nonneg.mpr (hc s hs)) ht
    linarith
  have hd2 : ∀ s, HasDerivAt (fun s ↦ f s - (f₁ 0 * s + c / 2 * s ^ 2))
      (f₁ s - (f₁ 0 + c * s)) s := fun s ↦ by
    have h3 := (hasDerivAt_id s).const_mul (f₁ 0)
    have h4 := (hasDerivAt_pow 2 s).const_mul (c / 2)
    have h5 : HasDerivAt (fun s ↦ f₁ 0 * s + c / 2 * s ^ 2) (f₁ 0 + c * s) s := by
      refine (h3.add h4).congr_deriv ?_
      norm_num
      ring
    exact (h1 s).sub h5
  have k2 : f 0 - (f₁ 0 * 0 + c / 2 * 0 ^ 2) ≤ f 1 - (f₁ 0 * 1 + c / 2 * 1 ^ 2) :=
    le_of_deriv_nonneg_unit hd2 (fun s hs ↦ sub_nonneg.mpr (k1 s hs)) ⟨zero_le_one, le_rfl⟩
  norm_num at k2
  linarith

theorem taylor_upper {f f₁ f₂ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f₁ t) t)
    (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t) {c : ℝ} (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, f₂ t ≤ c) :
    f 1 ≤ f 0 + f₁ 0 + c / 2 := by
  have k : -f 0 + -f₁ 0 + -c / 2 ≤ -f 1 :=
    taylor_lower (f := fun t ↦ -f t) (f₁ := fun t ↦ -f₁ t) (f₂ := fun t ↦ -f₂ t)
      (fun t ↦ (h1 t).neg) (fun t ↦ (h2 t).neg) fun t ht ↦ neg_le_neg (hc t ht)
  linarith

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **The move of `u` along the direction `x` for the time `t`**: `u exp (t x)`. -/
def expMove (u x : A) (t : ℝ) : A := u * NormedSpace.exp (t • x)

omit [CompleteSpace A] in
theorem expMove_zero (u x : A) : expMove u x 0 = u := by
  unfold expMove
  rw [zero_smul, NormedSpace.exp_zero, mul_one]

/-- **From below along an exponential segment.** -/
theorem expSegment_lower {Q : A → ℝ} (hQ : ContDiff ℝ ∞ Q) (u x : A) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ rightDers [x, x] Q (expMove u x t)) :
    Q u + rightDer x Q u + c / 2 ≤ Q (expMove u x 1) := by
  have k : Q (expMove u x 0) + rightDer x Q (expMove u x 0) + c / 2 ≤ Q (expMove u x 1) :=
    taylor_lower (f := fun t ↦ Q (expMove u x t)) (f₁ := fun t ↦ rightDer x Q (expMove u x t))
      (f₂ := fun t ↦ rightDers [x, x] Q (expMove u x t)) (hasDerivAt_rightMove hQ u x)
      (hasDerivAt_rightMove (contDiff_rightDer hQ x) u x) hc
  rwa [expMove_zero] at k

/-- From above along an exponential segment. -/
theorem expSegment_upper {Q : A → ℝ} (hQ : ContDiff ℝ ∞ Q) (u x : A) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, rightDers [x, x] Q (expMove u x t) ≤ c) :
    Q (expMove u x 1) ≤ Q u + rightDer x Q u + c / 2 := by
  have k : Q (expMove u x 1) ≤ Q (expMove u x 0) + rightDer x Q (expMove u x 0) + c / 2 :=
    taylor_upper (f := fun t ↦ Q (expMove u x t)) (f₁ := fun t ↦ rightDer x Q (expMove u x t))
      (f₂ := fun t ↦ rightDers [x, x] Q (expMove u x t)) (hasDerivAt_rightMove hQ u x)
      (hasDerivAt_rightMove (contDiff_rightDer hQ x) u x) hc
  rwa [expMove_zero] at k

/-- **The change along an exponential segment** from the slope at its start and a bound of the
    second derivative. -/
theorem expSegment_osc_two {Q : A → ℝ} (hQ : ContDiff ℝ ∞ Q) (u x : A) {r K : ℝ}
    (h0 : |rightDer x Q u| ≤ r)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDers [x, x] Q (expMove u x t)| ≤ K) :
    |Q (expMove u x 1) - Q u| ≤ r + K / 2 := by
  have k1 := expSegment_lower hQ u x fun t ht ↦ (abs_le.mp (hK t ht)).1
  have k2 := expSegment_upper hQ u x fun t ht ↦ (abs_le.mp (hK t ht)).2
  have k3 := abs_le.mp h0
  exact abs_le.mpr ⟨by linarith [k3.1], by linarith [k3.2]⟩

/-- The change along an exponential segment from a bound of the first derivative. -/
theorem expSegment_osc_one {Q : A → ℝ} (hQ : ContDiff ℝ ∞ Q) (u x : A) {K : ℝ}
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDer x Q (expMove u x t)| ≤ K) :
    |Q (expMove u x 1) - Q u| ≤ K := by
  have k : ‖Q (expMove u x 1) - Q (expMove u x 0)‖ ≤ K :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ ↦ Q (expMove u x t))
      (f' := fun t ↦ rightDer x Q (expMove u x t))
      (fun t _ ↦ (hasDerivAt_rightMove hQ u x t).hasDerivWithinAt)
      (fun t ht ↦ hK t (Set.Ico_subset_Icc_self ht))
  rwa [expMove_zero, Real.norm_eq_abs] at k

end Segment

/-! ## Section 3. The derivatives along the second factor of a product -/

section Slice

variable {E F : Type*} [NormedRing E] [NormedAlgebra ℝ E] [NormedRing F] [NormedAlgebra ℝ F]

theorem contDiff_slice {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (v : E) :
    ContDiff ℝ ∞ fun U ↦ Q (v, U) := hQ.comp (contDiff_const.prodMk contDiff_id)

/-- **The derivative of a slice along a right move** is the derivative of the function of the pair
    along the right move of the pair `(0, x)`. -/
theorem rightDer_slice {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (v : E) (x : F) :
    rightDer x (fun U ↦ Q (v, U)) = fun U ↦ rightDer ((0 : E), x) Q (v, U) := by
  funext U
  have h : HasFDerivAt (fun U ↦ Q (v, U))
      ((fderiv ℝ Q (v, U)).comp (ContinuousLinearMap.inr ℝ E F)) U :=
    (hasFDerivAt_of_smooth hQ (v, U)).comp U (hasFDerivAt_prodMk_right v U)
  rw [rightDer_apply, rightDer_apply, h.fderiv]
  change fderiv ℝ Q (v, U) (0, U * x) = fderiv ℝ Q (v, U) (v * 0, U * x)
  rw [mul_zero]

theorem rightDers_slice {Q : E × F → ℝ} (hQ : ContDiff ℝ ∞ Q) (v : E) (x U : F) :
    rightDers [x, x] (fun U ↦ Q (v, U)) U = rightDers [((0 : E), x), (0, x)] Q (v, U) := by
  change rightDer x (rightDer x fun U ↦ Q (v, U)) U = _
  rw [rightDer_slice hQ, rightDer_slice (contDiff_rightDer hQ _)]
  rfl

end Slice

/-! ## Section 4. Configurations of the group with a frozen set of links -/

section Point

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J] [DecidableEq J]

/-- **The directions of the links off the set `S`**: the fields with values in the Lie algebra of
    the carrier that vanish on `S`. -/
def freeDirs (S : Finset J) : Submodule ℝ (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) where
  carrier := {x | (∀ j, x j ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) ∧
    ∀ j ∈ S, x j = 0}
  add_mem' := fun {a b} ha hb ↦ ⟨fun j ↦ Submodule.add_mem _ (ha.1 j) (hb.1 j), fun j hj ↦ by
    change a j + b j = 0
    rw [ha.2 j hj, hb.2 j hj, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' := fun c x hx ↦ ⟨fun j ↦ Submodule.smul_mem _ c (hx.1 j), fun j hj ↦ by
    change c • x j = 0
    rw [hx.2 j hj, smul_zero]⟩

/-- The distance of two configurations over the links off `S`, in the square norm. -/
def offDist (S : Finset J) (U V : J → carrierRange L) : ℝ :=
  Real.sqrt (∑ j ∈ Sᶜ, frobNorm ((V j).1.1 - (U j).1.1) ^ 2)

theorem offDist_nonneg (S : Finset J) (U V : J → carrierRange L) : 0 ≤ offDist L S U V :=
  Real.sqrt_nonneg _

theorem frob_le_offDist {S : Finset J} (U V : J → carrierRange L) {j : J} (hj : j ∉ S) :
    frobNorm ((V j).1.1 - (U j).1.1) ≤ offDist L S U V := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j ↦ frobNorm ((V j).1.1 - (U j).1.1) ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_compl.mpr hj)

/-- A configuration within `r` of another at every free link is within `r √n` of it, `n` the number
    of the free links. -/
theorem offDist_le {S : Finset J} {U V : J → carrierRange L} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j ∉ S, frobNorm ((V j).1.1 - (U j).1.1) ≤ r) :
    offDist L S U V ≤ r * Real.sqrt (Sᶜ.card : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (Finset.sum_le_card_nsmul Sᶜ _ (r ^ 2) fun j hj ↦ ?_).trans (le_of_eq ?_)
  · exact pow_le_pow_left₀ (frobNorm_nonneg _) (h j (Finset.mem_compl.mp hj)) 2
  · rw [nsmul_eq_mul, mul_comm]

omit [DecidableEq J] in
/-- The move of a field is taken link by link. -/
theorem expMove_at (u x : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (t : ℝ) (j : J) :
    expMove u x t j = u j * NormedSpace.exp (t • x j) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h : NormedSpace.exp (t • x) j = NormedSpace.exp ((t • x) j) := Pi.coe_exp (t • x) j
  change u j * NormedSpace.exp (t • x) j = _
  rw [h]
  rfl

/-- **THE SEGMENT FROM ONE CONFIGURATION TO A NEAR ONE.** With the distance at every free link at
    most `b`, below the radius of the logarithm: the matrices of `U` are those of `U₀` times the
    exponential of a direction `x` of the free links, whose root of squares lies between the
    distance and twice the distance, and every field of the segment is that of a configuration
    within `2 b` of `U₀`. -/
theorem exists_segment (S : Finset J) {U₀ U : J → carrierRange L} {b : ℝ}
    (hbL : b < expSurjDelta L) (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ b) :
    ∃ x ∈ freeDirs L S, offDist L S U₀ U ≤ fieldRoot x ∧ fieldRoot x ≤ 2 * offDist L S U₀ U ∧
      unitOn S (matrixHom L) U = expMove (unitOn S (matrixHom L) U₀) x 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ V : J → carrierRange L,
        unitOn S (matrixHom L) V = expMove (unitOn S (matrixHom L) U₀) x t ∧
        ∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b := by
  have hdist : ∀ j, frobNorm (((U₀ j)⁻¹ * U j).1.1 - 1) = frobNorm ((U j).1.1 - (U₀ j).1.1) :=
    fun j ↦ by
      have hid : ((U₀ j)⁻¹ * U j).1.1 - 1 = ((U₀ j)⁻¹).1.1 * ((U j).1.1 - (U₀ j).1.1) := by
        have h1 : ((U₀ j)⁻¹).1.1 * (U₀ j).1.1 = 1 :=
          congrArg (fun u : carrierRange L ↦ u.1.1) (inv_mul_cancel (U₀ j))
        rw [Matrix.mul_sub, h1]
        rfl
      rw [hid]
      exact frobNorm_unitary_mul_left ((U₀ j)⁻¹).1 _
  have hP : ∀ j, ∃ P ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      (j ∈ S → P = 0) ∧ (j ∉ S → frobNorm P ≤ 2 * frobNorm ((U j).1.1 - (U₀ j).1.1) ∧
        (U j).1.1 = (U₀ j).1.1 * NormedSpace.exp P) := fun j ↦ by
    by_cases hj : j ∈ S
    · exact ⟨0, Submodule.zero_mem _, fun _ ↦ rfl, fun h ↦ absurd hj h⟩
    · obtain ⟨P, hP, h1, h2⟩ := expSurjDelta_spec L ((U₀ j)⁻¹ * U j)
        ((hdist j).trans_lt ((hU j hj).trans_lt hbL))
      refine ⟨P, hP, fun h ↦ absurd h hj, fun _ ↦ ⟨h1.trans_eq (by rw [hdist j]), ?_⟩⟩
      have h3 : ((U₀ j)⁻¹ * U j).1.1 = NormedSpace.exp P := congrArg Subtype.val h2
      rw [← h3]
      have h4 : U j = U₀ j * ((U₀ j)⁻¹ * U j) := (mul_inv_cancel_left _ _).symm
      exact congrArg (fun u : carrierRange L ↦ u.1.1) h4
  choose x hx hx0 hx1 using hP
  have hsum : ∑ j, frobNorm (x j) ^ 2 = ∑ j ∈ Sᶜ, frobNorm (x j) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ Sᶜ) fun j _ hj ↦ ?_).symm
    rw [hx0 j (not_not.mp fun h ↦ hj (Finset.mem_compl.mpr h)), frobNorm_zero]
    exact zero_pow two_ne_zero
  have hnorm : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ j,
      frobNorm ((U₀ j).1.1 * NormedSpace.exp (t • x j) - (U₀ j).1.1) ≤ frobNorm (x j) :=
    fun t ht j ↦ by
      have hid : (U₀ j).1.1 * NormedSpace.exp (t • x j) - (U₀ j).1.1 =
          (U₀ j).1.1 * (NormedSpace.exp (t • x j) - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [hid]
      refine (frobNorm_unitary_mul_left (U₀ j).1 _).le.trans ?_
      refine (frobNorm_exp_sub_one_le_of_mem L (Submodule.smul_mem _ t (hx j))).trans ?_
      rw [frobNorm_smul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (frobNorm_nonneg _) ht.2
  refine ⟨x, ⟨hx, hx0⟩, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · unfold offDist fieldRoot
    rw [hsum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j hj ↦ ?_)
    refine pow_le_pow_left₀ (frobNorm_nonneg _) ?_ 2
    have k := hnorm 1 ⟨zero_le_one, le_rfl⟩ j
    rw [one_smul, ← (hx1 j (Finset.mem_compl.mp hj)).2] at k
    exact k
  · unfold offDist fieldRoot
    rw [hsum]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (hx1 j (Finset.mem_compl.mp hj)).1 2
  · funext j
    rw [expMove_at, one_smul]
    unfold unitOn
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      rw [hx0 j hj, NormedSpace.exp_zero, mul_one]
    · simp only [hj, ↓reduceIte]
      exact (hx1 j hj).2
  · have hg : ∀ j, ∃ g : carrierRange L, g.1.1 = NormedSpace.exp (t • x j) := fun j ↦
      ⟨⟨expUnitary (t • x j) (Submodule.smul_mem _ t (hx j)).1,
        lieTangent_exp_one_mem (Submodule.smul_mem _ t (hx j))⟩, rfl⟩
    choose g hg using hg
    refine ⟨fun j ↦ U₀ j * g j, ?_, fun j hj ↦ ?_⟩
    · funext j
      rw [expMove_at]
      unfold unitOn
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        rw [hx0 j hj, smul_zero, NormedSpace.exp_zero, mul_one]
      · simp only [hj, ↓reduceIte]
        change (U₀ j).1.1 * (g j).1.1 = (U₀ j).1.1 * NormedSpace.exp (t • x j)
        rw [hg j]
    · change frobNorm ((U₀ j).1.1 * (g j).1.1 - (U₀ j).1.1) ≤ 2 * b
      rw [hg j]
      exact (hnorm t ht j).trans ((hx1 j hj).1.trans (by linarith [hU j hj]))

/-- Minus the logarithm of the Haar measure of the ball of the radius `r` about the unit. -/
def smallBallLog (r : ℝ) : ℝ :=
  -Real.log ((probHaar (carrierRange L)).real (haarBall (carrierRange L) r))

/-- It grows at most like the dimension of the group times `log (1 / r)`. -/
theorem exists_smallBallLog_le : ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → smallBallLog L r ≤
    C + (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ) *
      Real.log (1 / r) := by
  obtain ⟨c, hc, h⟩ := haarBall_lower_regular (carrierRange L) (isClosed_carrierRange L)
  refine ⟨-Real.log c, fun r hr hr1 ↦ ?_⟩
  have h1 : 0 < c * r ^ Module.finrank ℝ (lieTangent (carrierRange L)
      (isClosed_carrierRange L)) := by positivity
  have h2 := Real.log_le_log h1 (h r hr hr1)
  rw [Real.log_mul hc.ne' (pow_pos hr _).ne', Real.log_pow] at h2
  unfold smallBallLog
  rw [one_div, Real.log_inv]
  linarith

/-- **The measure of the configurations within `r` of `U₀` at every free link.** -/
theorem measure_freeBall (S : Finset J) (U₀ : J → carrierRange L) {r : ℝ} (hr : 0 < r) :
    MeasurableSet {U : J → carrierRange L | ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ r} ∧
    (Measure.pi fun _ : J ↦ probHaar (carrierRange L)).real
      {U : J → carrierRange L | ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ r} =
      Real.exp (-((Sᶜ.card : ℝ) * smallBallLog L r)) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : J → Set (carrierRange L), s = fun j ↦
    if j ∈ S then Set.univ else haarBallAt (carrierRange L) (U₀ j) r := ⟨_, rfl⟩
  have e : {U : J → carrierRange L | ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ r} =
      Set.univ.pi s := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' fun j ↦ ?_
    rw [hs]
    by_cases hj : j ∈ S
    · simp only [hj, not_true_eq_false, IsEmpty.forall_iff, ↓reduceIte, Set.mem_univ]
    · simp only [hj, not_false_eq_true, forall_const, ↓reduceIte]
      rfl
  have hsm : ∀ j, MeasurableSet (s j) := fun j ↦ by
    rw [hs]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, MeasurableSet.univ]
    · simp only [hj, ↓reduceIte]
      exact measurableSet_haarBallAt _ _ _
  have hv : 0 < (probHaar (carrierRange L)).real (haarBall (carrierRange L) r) :=
    probHaar_haarBall_pos _ hr
  rw [e]
  refine ⟨MeasurableSet.univ_pi hsm, ?_⟩
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have h1 : ∀ j, ((probHaar (carrierRange L)) (s j)).toReal =
      if j ∈ S then 1 else (probHaar (carrierRange L)).real (haarBall (carrierRange L) r) :=
    fun j ↦ by
      rw [hs]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, measure_univ, ENNReal.toReal_one]
      · simp only [hj, ↓reduceIte]
        exact probHaar_haarBallAt (carrierRange L) (U₀ j) r
  rw [Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  have h2 : (Finset.univ.filter fun j ↦ j ∉ S) = Sᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  rw [h2]
  unfold smallBallLog
  rw [mul_neg, neg_neg, mul_comm, Real.exp_mul, Real.exp_log hv, Real.rpow_natCast]

theorem measurable_offDist (S : Finset J) (U₀ : J → carrierRange L) :
    Measurable fun U : J → carrierRange L ↦ offDist L S U₀ U := by
  have hc : ∀ j, Continuous fun U : J → carrierRange L ↦
      frobNorm ((U j).1.1 - (U₀ j).1.1) := fun j ↦
    continuous_frobNorm.comp ((continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_apply j))).sub continuous_const)
  exact (Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ ↦ (hc j).pow 2)).measurable

end Point

/-! ## Section 5. The mean of the configurations far from a point near a minimum -/

section Far

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type*} [Fintype J] [DecidableEq J]

/-- A constant of the group for the logarithm of the measure of a small ball. -/
def smallBallConst : ℝ := |Classical.choose (exists_smallBallLog_le L)| +
  (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ)

theorem smallBallConst_nonneg : 0 ≤ smallBallConst L :=
  add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem smallBallLog_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    smallBallLog L r ≤ smallBallConst L * (1 + Real.log (1 / r)) := by
  have h := Classical.choose_spec (exists_smallBallLog_le L) r hr hr1
  have h0 : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have h1 := le_abs_self (Classical.choose (exists_smallBallLog_le L))
  have h2 := mul_nonneg (abs_nonneg (Classical.choose (exists_smallBallLog_le L))) h0
  have h3 : (0 : ℝ) ≤ (Module.finrank ℝ (lieTangent (carrierRange L)
    (isClosed_carrierRange L)) : ℝ) := Nat.cast_nonneg _
  refine h.trans ?_
  unfold smallBallConst
  linarith

/-- **A POINT NEAR A MINIMUM OF A POTENTIAL ALONG THE FREE LINKS.** At the configuration `U₀` the
    slope along the directions of the links off `S` is at most `g`; at every configuration within
    `2 b` of it the second derivative along these directions lies between `lam` and `Lam`; at every
    configuration with a free link farther than `b` the potential is larger than at `U₀` by `h` or
    more. The links of `S` stand at the unit. -/
structure NearMinimum (S : Finset J) (Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (U₀ : J → carrierRange L) (b g lam Lam h : ℝ) : Prop where
  slope : ∀ x ∈ freeDirs L S, |rightDer x Q (unitOn S (matrixHom L) U₀)| ≤ g * fieldRoot x
  lower : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S, lam * fieldRoot x ^ 2 ≤ rightDers [x, x] Q (unitOn S (matrixHom L) V)
  upper : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S, rightDers [x, x] Q (unitOn S (matrixHom L) V) ≤ Lam * fieldRoot x ^ 2
  far : ∀ V : J → carrierRange L, (∃ j ∉ S, b < frobNorm ((V j).1.1 - (U₀ j).1.1)) →
    Q (unitOn S (matrixHom L) U₀) + h ≤ Q (unitOn S (matrixHom L) V)

theorem bddMeas_potential (S : Finset J)
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    BddMeas fun U : J → carrierRange L ↦ Q (unitOn S (matrixHom L) U) :=
  bddMeas_param (E := ℝ) (Q := fun z : ℝ × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ↦ Q z.2)
    (continuous_unitOn S (unitaryHom_matrixHom L).cont) (hQ.continuous.comp continuous_snd) 0

/-- **The potential from below at a configuration farther than `s`.** -/
theorem potential_far_ge {S : Finset J} {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) {U₀ : J → carrierRange L} {b g lam Lam h : ℝ}
    (H : NearMinimum L S Q U₀ b g lam Lam h) (hlam : 0 < lam) (hbL : b < expSurjDelta L)
    {s D : ℝ} (hs : 0 ≤ s) (hD : D ≤ h) (hD' : D ≤ lam / 4 * s ^ 2 - g ^ 2 / lam)
    {U : J → carrierRange L} (hU : s < offDist L S U₀ U) :
    Q (unitOn S (matrixHom L) U₀) + D ≤ Q (unitOn S (matrixHom L) U) := by
  by_cases hn : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ b
  · obtain ⟨x, hx, h1, -, h3, h4⟩ := exists_segment L S hbL hn
    have k := expSegment_lower hQ (unitOn S (matrixHom L) U₀) x (c := lam * fieldRoot x ^ 2)
      fun t ht ↦ by
        obtain ⟨V, hV1, hV2⟩ := h4 t ht
        rw [← hV1]
        exact H.lower V hV2 x hx
    have k2 := (abs_le.mp (H.slope x hx)).1
    have k3 : g * fieldRoot x - lam / 4 * fieldRoot x ^ 2 ≤ g ^ 2 / lam := by
      rw [le_div_iff₀ hlam]
      nlinarith [sq_nonneg (g - lam / 2 * fieldRoot x)]
    have k5 : lam / 4 * s ^ 2 ≤ lam / 4 * fieldRoot x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (hU.le.trans h1) 2) (by positivity)
    rw [h3]
    linarith
  · obtain ⟨j, hj⟩ := not_forall.mp hn
    obtain ⟨hj1, hj2⟩ := Classical.not_imp.mp hj
    have k := H.far U ⟨j, hj1, not_le.mp hj2⟩
    linarith

/-- **The potential from above within `r` of the point at every free link.** -/
theorem potential_ball_le {S : Finset J} {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) {U₀ : J → carrierRange L} {b g lam Lam h : ℝ}
    (H : NearMinimum L S Q U₀ b g lam Lam h) (hg : 0 ≤ g) (hLam : 0 ≤ Lam)
    (hbL : b < expSurjDelta L) {r : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) {U : J → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ r) :
    Q (unitOn S (matrixHom L) U) ≤ Q (unitOn S (matrixHom L) U₀) +
      (2 * g * (r * Real.sqrt (Sᶜ.card : ℝ)) +
        2 * Lam * (r * Real.sqrt (Sᶜ.card : ℝ)) ^ 2) := by
  obtain ⟨x, hx, -, h2, h3, h4⟩ := exists_segment L S hbL fun j hj ↦ (hU j hj).trans hrb
  have k := expSegment_upper hQ (unitOn S (matrixHom L) U₀) x (c := Lam * fieldRoot x ^ 2)
    fun t ht ↦ by
      obtain ⟨V, hV1, hV2⟩ := h4 t ht
      rw [← hV1]
      exact H.upper V hV2 x hx
  have k2 := (abs_le.mp (H.slope x hx)).2
  have k3 : fieldRoot x ≤ 2 * (r * Real.sqrt (Sᶜ.card : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_left (offDist_le L hr hU) zero_le_two)
  have k4 := mul_le_mul_of_nonneg_left k3 hg
  have k5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fieldRoot_nonneg x) k3 2) hLam
  rw [h3]
  linarith

theorem measurableSet_near (S : Finset J) (U₀ : J → carrierRange L) (s : ℝ) :
    MeasurableSet {U : J → carrierRange L | offDist L S U₀ U ≤ s} :=
  measurableSet_le (measurable_offDist L S U₀) measurable_const

/-- **THE MEAN OF THE CONFIGURATIONS FARTHER THAN `s` FROM A POINT NEAR A MINIMUM**, by the
    comparison with the ball of the radius `r`: with `n` free links it is at most the exponential
    of `2 g r √n + 2 Lam r² n - D + n smallBallLog r`, for every `D` below `h` and below
    `lam s² / 4 - g² / lam`. -/
theorem mean_far_le {S : Finset J} {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) {U₀ : J → carrierRange L} {b g lam Lam h : ℝ}
    (H : NearMinimum L S Q U₀ b g lam Lam h) (hlam : 0 < lam) (hg : 0 ≤ g) (hLam : 0 ≤ Lam)
    (hbL : b < expSurjDelta L) {r : ℝ} (hr : 0 < r) (hrb : r ≤ b) {s D : ℝ} (hs : 0 ≤ s)
    (hD : D ≤ h) (hD' : D ≤ lam / 4 * s ^ 2 - g ^ 2 / lam) :
    potMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (fun U ↦ Q (unitOn S (matrixHom L) U))
        ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      Real.exp (2 * g * (r * Real.sqrt (Sᶜ.card : ℝ)) +
        2 * Lam * (r * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 - D + (Sᶜ.card : ℝ) * smallBallLog L r) := by
  obtain ⟨hm, hv⟩ := measure_freeBall L S U₀ hr
  have hpos : 0 < (Measure.pi fun _ : J ↦ probHaar (carrierRange L)).real
      {U : J → carrierRange L | ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ r} := by
    rw [hv]
    exact Real.exp_pos _
  have h1 : ∀ U ∈ {U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ,
      Q (unitOn S (matrixHom L) U₀) + D ≤ Q (unitOn S (matrixHom L) U) := fun U hU ↦ by
    have hU' : ¬offDist L S U₀ U ≤ s := hU
    exact potential_far_ge L hQ H hlam hbL hs hD hD' (not_le.mp hU')
  refine (potMean_indicator_le (bddMeas_potential L S hQ) (measurableSet_near L S U₀ s).compl hm
    h1 (fun U hU ↦ potential_ball_le L hQ H hg hLam hbL hr.le hrb hU) hpos).trans (le_of_eq ?_)
  rw [hv, ← Real.exp_sub]
  congr 1
  ring

/-- The complement of the near configurations as a weight of small mean. -/
theorem smallWeight_far {S : Finset J} {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) {U₀ : J → carrierRange L} {b g lam Lam h : ℝ}
    (H : NearMinimum L S Q U₀ b g lam Lam h) (hlam : 0 < lam) (hg : 0 ≤ g) (hLam : 0 ≤ Lam)
    (hbL : b < expSurjDelta L) {r : ℝ} (hr : 0 < r) (hrb : r ≤ b) {s D : ℝ} (hs : 0 ≤ s)
    (hD : D ≤ h) (hD' : D ≤ lam / 4 * s ^ 2 - g ^ 2 / lam) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    {p : ℕ} (hp : 2 * g * (r * Real.sqrt (Sᶜ.card : ℝ)) +
      2 * Lam * (r * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 - D + (Sᶜ.card : ℝ) * smallBallLog L r ≤
        (p : ℝ) * Real.log e) :
    SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ Q (unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e p where
  meas := bddMeas_indicator (measurableSet_near L S U₀ s).compl
  nonneg := fun U ↦ (indicator_one_mem _ U).1
  le_one := fun U ↦ (indicator_one_mem _ U).2
  pos := he
  small := he1
  mean := by
    refine (mean_far_le L hQ H hlam hg hLam hbL hr hrb hs hD hD').trans ?_
    rw [← Real.exp_log (pow_pos he p), Real.log_pow]
    exact Real.exp_le_exp.mpr hp

/-- **THE CONFIGURATIONS FAR FROM A POINT NEAR A MINIMUM AT THE SHARPNESS `k`.** With the slope at
    most `Γ √k`, the second derivative between `c k` and `Λ k`, `n` free links, and
    `W = n (C (1 + log k + log (1 / b)) + 2 Γ + 2 Λ) + p log (1 / e)`, `C` a constant of the
    group: if `W ≤ h`, the mean of the configurations farther than `s` from the point,
    `s² = (4 / (c k)) (W + Γ² / c)`, is at most `e ^ p`. -/
theorem smallWeight_of_sharp {S : Finset J}
    {Q : (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {U₀ : J → carrierRange L} {b Γ c Λ k h : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbL : b < expSurjDelta L) (hΓ : 0 ≤ Γ) (hc : 0 < c) (hΛ : 0 ≤ Λ) (hk : 1 ≤ k)
    (H : NearMinimum L S Q U₀ b (Γ * Real.sqrt k) (c * k) (Λ * k) h) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (p : ℕ) {s W : ℝ}
    (hW : (Sᶜ.card : ℝ) * (smallBallConst L * (1 + Real.log k + Real.log (1 / b)) + 2 * Γ + 2 * Λ) +
      (p : ℝ) * Real.log (1 / e) ≤ W) (hWh : W ≤ h) (hs : 0 ≤ s)
    (hs2 : 4 / (c * k) * (W + Γ ^ 2 / c) ≤ s ^ 2) :
    SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ Q (unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e p := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hq : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr hk
  have hq0 : 0 < Real.sqrt k := zero_lt_one.trans_le hq
  have hqq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hr0 : 0 < b / Real.sqrt k := div_pos hb hq0
  have hrb : b / Real.sqrt k ≤ b := div_le_self hb.le hq
  have hn0 : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := Nat.cast_nonneg _
  have hsn : Real.sqrt (Sᶜ.card : ℝ) ≤ (Sᶜ.card : ℝ) := by
    rcases Nat.eq_zero_or_pos Sᶜ.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.sqrt_zero]
    · have h1 : (1 : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast h0
      exact Real.sqrt_le_iff.mpr ⟨hn0, by nlinarith⟩
  have hsq : Real.sqrt (Sᶜ.card : ℝ) ^ 2 = (Sᶜ.card : ℝ) := Real.sq_sqrt hn0
  have hlogr : Real.log (1 / (b / Real.sqrt k)) ≤ Real.log k + Real.log (1 / b) := by
    have h1 : 1 / (b / Real.sqrt k) = Real.sqrt k * (1 / b) := by
      field_simp
    rw [h1, Real.log_mul hq0.ne' (one_div_pos.mpr hb).ne', Real.log_sqrt hk0.le]
    have := Real.log_nonneg hk
    linarith
  have hball : (Sᶜ.card : ℝ) * smallBallLog L (b / Real.sqrt k) ≤
      (Sᶜ.card : ℝ) * (smallBallConst L * (1 + Real.log k + Real.log (1 / b))) := by
    refine mul_le_mul_of_nonneg_left ((smallBallLog_le L hr0 (hrb.trans hb1)).trans ?_) hn0
    refine mul_le_mul_of_nonneg_left ?_ (smallBallConst_nonneg L)
    linarith
  have h1 : 2 * (Γ * Real.sqrt k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) ≤
      (Sᶜ.card : ℝ) * (2 * Γ) := by
    have e1 : 2 * (Γ * Real.sqrt k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) =
        2 * Γ * (b * Real.sqrt (Sᶜ.card : ℝ)) := by
      field_simp
    rw [e1, mul_comm (Sᶜ.card : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hb1).trans hsn
  have h2 : 2 * (Λ * k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 ≤
      (Sᶜ.card : ℝ) * (2 * Λ) := by
    have e1 : 2 * (Λ * k) * (b / Real.sqrt k * Real.sqrt (Sᶜ.card : ℝ)) ^ 2 =
        2 * Λ * (b ^ 2 * (Sᶜ.card : ℝ)) := by
      rw [mul_pow, hsq, div_pow, Real.sq_sqrt hk0.le]
      field_simp
    rw [e1, mul_comm (Sᶜ.card : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_left hn0 (pow_le_one₀ hb.le hb1)
  have h3 : (Γ * Real.sqrt k) ^ 2 / (c * k) = Γ ^ 2 / c := by
    rw [mul_pow, Real.sq_sqrt hk0.le]
    field_simp
  have h4 : W ≤ c * k / 4 * s ^ 2 - (Γ * Real.sqrt k) ^ 2 / (c * k) := by
    have h5 := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ c * k / 4)
    have h6 : c * k / 4 * (4 / (c * k) * (W + Γ ^ 2 / c)) = W + Γ ^ 2 / c := by
      field_simp
    rw [h6] at h5
    rw [h3]
    linarith
  refine smallWeight_far L hQ H (mul_pos hc hk0) (by positivity) (by positivity) hbL hr0 hrb hs
    hWh h4 he he1 ?_
  have h7 : Real.log (1 / e) = -Real.log e := by rw [one_div, Real.log_inv]
  rw [h7] at hW
  linarith

end Far

/-! ## Section 6. The derivatives of the free energy at a point near a minimum -/

section Derivatives

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
  {J : Type} [Fintype J] [DecidableEq J]
  {E : Type} [NormedRing E] [NormedAlgebra ℝ E]

/-- **The right moves of the links off `S`** are lifts of the right moves of the parameter, with the
    joint derivative for their rule. -/
theorem liftRule_right [FiniteDimensional ℝ E] (S : Finset J)
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) (X : E)
    {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (hY : Y ∈ freeDirs L S) :
    LiftRule (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
      (rightField X) (rightDer (X, Y)) (rightDer (X, Y) P) := by
  have hc := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have h1 : LawInvariant (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L))
      (leftField (0 : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + rightField Y) :=
    lawInvariant_haar S (unitaryHom_matrixHom L).cont
      (lam := fun _ _ ↦ 1)
      (gam := fun t j ↦ ⟨expUnitary (t • Y j) (Submodule.smul_mem _ t (hY.1 j)).1,
        lieTangent_exp_one_mem (Submodule.smul_mem _ t (hY.1 j))⟩)
      (fun j hj ↦ by rw [hY.2 j hj, Pi.zero_apply, add_zero])
      (fun t j ↦ by rw [map_one, Pi.zero_apply, smul_zero, NormedSpace.exp_zero])
      (fun t j ↦ rfl)
  have e : leftField (0 : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) + rightField Y =
      rightField Y := by
    ext1 U
    change 0 * U + U * Y = U * Y
    rw [zero_mul, zero_add]
  rw [e] at h1
  have k := liftRule_lin hc h1 (rightField X) hP
  rw [rightField_prod] at k
  exact k

/-- **The change of a function of the pair along the free links**, from a bound of its first
    derivative near the point. -/
theorem slice_osc_one (S : Finset J)
    {T : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hT : ContDiff ℝ ∞ T) (v : E)
    {U₀ : J → carrierRange L} {b K s : ℝ} (hbL : b < expSurjDelta L) (hK0 : 0 ≤ K) (hsb : s ≤ b)
    (hK : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
      ∀ x ∈ freeDirs L S,
        |rightDer ((0 : E), x) T (v, unitOn S (matrixHom L) V)| ≤ K * fieldRoot x)
    {U : J → carrierRange L} (hU : offDist L S U₀ U ≤ s) :
    |T (v, unitOn S (matrixHom L) U) - T (v, unitOn S (matrixHom L) U₀)| ≤ 2 * K * s := by
  obtain ⟨x, hx, -, h2, h3, h4⟩ := exists_segment L S hbL
    fun j hj ↦ (frob_le_offDist L U₀ U hj).trans (hU.trans hsb)
  have k := expSegment_osc_one (contDiff_slice hT v) (unitOn S (matrixHom L) U₀) x
    (K := K * fieldRoot x) fun t ht ↦ by
      obtain ⟨V, hV1, hV2⟩ := h4 t ht
      rw [← hV1, rightDer_slice hT]
      exact hK V hV2 x hx
  rw [← h3] at k
  refine k.trans ?_
  have h5 : fieldRoot x ≤ 2 * s := h2.trans (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 hK0
  linarith

/-- The change of a function of the pair along the free links, from its slope at the point and a
    bound of its second derivative near it. -/
theorem slice_osc_two (S : Finset J)
    {T : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hT : ContDiff ℝ ∞ T) (v : E)
    {U₀ : J → carrierRange L} {b ρ K s : ℝ} (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ) (hK0 : 0 ≤ K)
    (hsb : s ≤ b)
    (hr : ∀ x ∈ freeDirs L S,
      |rightDer ((0 : E), x) T (v, unitOn S (matrixHom L) U₀)| ≤ ρ * fieldRoot x)
    (hK : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
      ∀ x ∈ freeDirs L S,
        |rightDers [((0 : E), x), (0, x)] T (v, unitOn S (matrixHom L) V)| ≤
          K * fieldRoot x ^ 2)
    {U : J → carrierRange L} (hU : offDist L S U₀ U ≤ s) :
    |T (v, unitOn S (matrixHom L) U) - T (v, unitOn S (matrixHom L) U₀)| ≤
      2 * ρ * s + 2 * K * s ^ 2 := by
  obtain ⟨x, hx, -, h2, h3, h4⟩ := exists_segment L S hbL
    fun j hj ↦ (frob_le_offDist L U₀ U hj).trans (hU.trans hsb)
  have k := expSegment_osc_two (contDiff_slice hT v) (unitOn S (matrixHom L) U₀) x
    (r := ρ * fieldRoot x) (K := K * fieldRoot x ^ 2)
    (by rw [rightDer_slice hT]; exact hr x hx) fun t ht ↦ by
      obtain ⟨V, hV1, hV2⟩ := h4 t ht
      rw [← hV1, rightDers_slice hT]
      exact hK V hV2 x hx
  rw [← h3] at k
  refine k.trans ?_
  have h5 : fieldRoot x ≤ 2 * s := h2.trans (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 hρ
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fieldRoot_nonneg x) h5 2) hK0
  linarith

/-- **A LIFT NEARLY EXACT AT THE POINT `(v, U₀)`.** The direction `Y` of the free links lifts the
    direction `X` of the parameter: at the point the derivative of the force of the pair `(X, Y)`
    along every direction `x` of the free links is at most `ρ` times the norm of `x`; near the point
    its second derivative is at most `K` times the square; the force is at most `M` everywhere. -/
structure NearLift (S : Finset J) (P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (v : E) (U₀ : J → carrierRange L) (b ρ K M : ℝ) (X : E)
    (Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) : Prop where
  free : Y ∈ freeDirs L S
  residual : ∀ x ∈ freeDirs L S,
    |rightDers [((0 : E), x), (X, Y)] P (v, unitOn S (matrixHom L) U₀)| ≤ ρ * fieldRoot x
  near : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S,
      |rightDers [((0 : E), x), (0, x), (X, Y)] P (v, unitOn S (matrixHom L) V)| ≤
        K * fieldRoot x ^ 2
  crude : ∀ V : J → carrierRange L, |rightDer (X, Y) P (v, unitOn S (matrixHom L) V)| ≤ M

/-- A function of the pair with a bounded derivative along the free links near the point, and a
    bound everywhere. -/
structure NearFlat (S : Finset J) (T : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (v : E) (U₀ : J → carrierRange L) (b K M : ℝ) : Prop where
  near : ∀ V : J → carrierRange L, (∀ j ∉ S, frobNorm ((V j).1.1 - (U₀ j).1.1) ≤ 2 * b) →
    ∀ x ∈ freeDirs L S,
      |rightDer ((0 : E), x) T (v, unitOn S (matrixHom L) V)| ≤ K * fieldRoot x
  crude : ∀ V : J → carrierRange L, |T (v, unitOn S (matrixHom L) V)| ≤ M

theorem nearTo_flat {S : Finset J}
    {T : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hT : ContDiff ℝ ∞ T) {v : E}
    {U₀ : J → carrierRange L} {b K M s : ℝ} (H : NearFlat L S T v U₀ b K M)
    (hbL : b < expSurjDelta L) (hK : 0 ≤ K) (hs : 0 ≤ s) (hsb : s ≤ b) :
    NearTo ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) (2 * M)
      (2 * K * s) (T (v, unitOn S (matrixHom L) U₀))
      fun U ↦ T (v, unitOn S (matrixHom L) U) :=
  nearTo_of_event (by positivity)
    (fun U hU ↦ slice_osc_one L S hT v hbL hK hsb H.near hU)
    fun U ↦ abs_sub_le_twice (H.crude U) (H.crude U₀)

theorem nearTo_lift {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {b ρ K M s : ℝ} {X : E}
    {Y : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (H : NearLift L S P v U₀ b ρ K M X Y)
    (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hs : 0 ≤ s) (hsb : s ≤ b) :
    NearTo ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) (2 * M)
      (2 * ρ * s + 2 * K * s ^ 2) (rightDer (X, Y) P (v, unitOn S (matrixHom L) U₀))
      fun U ↦ rightDer (X, Y) P (v, unitOn S (matrixHom L) U) :=
  nearTo_of_event (by positivity)
    (fun U hU ↦ slice_osc_two L S (contDiff_rightDer hP _) v hbL hρ hK hsb H.residual H.near hU)
    fun U ↦ abs_sub_le_twice (H.crude U) (H.crude U₀)

variable [FiniteDimensional ℝ E]

/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY OF A STEP AT A POINT NEAR A MINIMUM** is the second
    derivative of the potential at that point along the lifts, up to the changes of the forces and
    of the second function within `s` of the point, and `2 e M` for the farther configurations. -/
theorem abs_second_sub_le {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {b ρ K K₂ M s e : ℝ} (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ P (v, unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e 2)
    {X₁ X₂ : E} {Y₁ Y₂ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (l₁ : NearLift L S P v U₀ b ρ K M X₁ Y₁) (l₂ : NearLift L S P v U₀ b ρ K M X₂ Y₂)
    (t₁₂ : NearFlat L S (rightDers [(X₂, Y₂), (X₁, Y₁)] P) v U₀ b K₂ M) :
    |rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (unitOn S (matrixHom L)) P) v -
      rightDers [(X₂, Y₂), (X₁, Y₁)] P (v, unitOn S (matrixHom L) U₀)| ≤
      (2 * K₂ * s + e * (2 * M)) + 2 * ((2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M)) ^ 2 :=
  abs_linDer_paramFree_two_sub_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP
    (liftRule_right L S hP X₁ l₁.free) (liftRule_right L S hP X₂ l₂.free) v hw (by positivity)
    (by positivity) (by positivity) ⟨_, nearTo_lift L hP l₁ hbL hρ hK hs hsb⟩
    ⟨_, nearTo_lift L hP l₂ hbL hρ hK hs hsb⟩
    (nearTo_flat L (contDiff_rightDers hP _) t₁₂ hbL hK₂ hs hsb)

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY OF A STEP AT A POINT NEAR A MINIMUM** is the third
    derivative of the potential at that point along the lifts, up to the changes of the functions
    within `s` of the point, and `2 e M` for the farther configurations. -/
theorem abs_third_sub_le {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {b ρ K K₂ K₃ M s e : ℝ} (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ P (v, unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e 3)
    {X₁ X₂ X₃ : E} {Y₁ Y₂ Y₃ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (l₁ : NearLift L S P v U₀ b ρ K M X₁ Y₁) (l₂ : NearLift L S P v U₀ b ρ K M X₂ Y₂)
    (l₃ : NearLift L S P v U₀ b ρ K M X₃ Y₃)
    (t₁₂ : NearFlat L S (rightDers [(X₂, Y₂), (X₁, Y₁)] P) v U₀ b K₂ M)
    (t₁₃ : NearFlat L S (rightDers [(X₃, Y₃), (X₁, Y₁)] P) v U₀ b K₂ M)
    (t₂₃ : NearFlat L S (rightDers [(X₃, Y₃), (X₂, Y₂)] P) v U₀ b K₂ M)
    (t₁₂₃ : NearFlat L S (rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] P) v U₀ b K₃ M) :
    |rightDers [X₃, X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (unitOn S (matrixHom L)) P) v -
      rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] P (v, unitOn S (matrixHom L) U₀)| ≤
      (2 * K₃ * s + e * (2 * M)) +
        6 * ((2 * K₂ * s + e * (2 * M)) * ((2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M))) +
        6 * ((2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M)) ^ 3 :=
  abs_linDer_paramFree_three_sub_le (continuous_unitOn S (unitaryHom_matrixHom L).cont) hP
    (liftRule_right L S hP X₁ l₁.free) (liftRule_right L S hP X₂ l₂.free)
    (liftRule_right L S hP X₃ l₃.free) v hw (by positivity) (by positivity) (by positivity)
    (by positivity) ⟨_, nearTo_lift L hP l₁ hbL hρ hK hs hsb⟩
    ⟨_, nearTo_lift L hP l₂ hbL hρ hK hs hsb⟩ ⟨_, nearTo_lift L hP l₃ hbL hρ hK hs hsb⟩
    ⟨_, nearTo_flat L (contDiff_rightDers hP _) t₁₂ hbL hK₂ hs hsb⟩
    ⟨_, nearTo_flat L (contDiff_rightDers hP _) t₁₃ hbL hK₂ hs hsb⟩
    ⟨_, nearTo_flat L (contDiff_rightDers hP _) t₂₃ hbL hK₂ hs hsb⟩
    (nearTo_flat L (contDiff_rightDers hP _) t₁₂₃ hbL hK₃ hs hsb)

/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY AGAINST THE MEAN OF THE SECOND DERIVATIVE OF THE
    POTENTIAL ALONG THE LIFTS**: the difference is the covariance of the two forces, and it reads
    their changes near the point alone. -/
theorem abs_second_sub_mean_le {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {b ρ K M s e : ℝ} (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ P (v, unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e 2)
    {X₁ X₂ : E} {Y₁ Y₂ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (l₁ : NearLift L S P v U₀ b ρ K M X₁ Y₁) (l₂ : NearLift L S P v U₀ b ρ K M X₂ Y₂) :
    |rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (unitOn S (matrixHom L)) P) v -
      paramMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
        (rightDers [(X₂, Y₂), (X₁, Y₁)] P) v| ≤
      2 * ((2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M)) ^ 2 := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have h₁ := liftRule_right L S hP X₁ l₁.free
  have h₂ := liftRule_right L S hP X₂ l₂.free
  have ha : 0 ≤ 2 * ρ * s + 2 * K * s ^ 2 := by positivity
  have k := abs_potCov_le_of_nearTo _ (bddMeas_param hι hP.continuous v)
    (bddMeas_param hι h₁.force.continuous v) (bddMeas_param hι h₂.force.continuous v) hw
    (by positivity : 0 ≤ 2 * M) ha ha ⟨_, nearTo_lift L hP l₁ hbL hρ hK hs hsb⟩
    ⟨_, nearTo_lift L hP l₂ hbL hρ hK hs hsb⟩
  have e₁ : rightDers [X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) P) v =
      paramMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
        (rightDers [(X₂, Y₂), (X₁, Y₁)] P) v -
      paramCov (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
        (rightDer (X₁, Y₁) P) (rightDer (X₂, Y₂) P) v := liftRule_two h₁ h₂ v
  rw [e₁, sub_sub_cancel_left, abs_neg]
  refine le_trans (le_of_eq ?_) (k.trans (le_of_eq ?_))
  · rfl
  · ring

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY AGAINST THE MEAN OF THE THIRD DERIVATIVE OF THE
    POTENTIAL ALONG THE LIFTS**: the difference reads the changes of the forces and of the second
    functions near the point alone, so a bound of the third derivatives of the potential at the
    configurations near the point passes to the free energy with no derivative of the fourth
    order. -/
theorem abs_third_sub_mean_le {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {b ρ K K₂ M s e : ℝ} (hbL : b < expSurjDelta L) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hw : SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ P (v, unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e 3)
    {X₁ X₂ X₃ : E} {Y₁ Y₂ Y₃ : J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (l₁ : NearLift L S P v U₀ b ρ K M X₁ Y₁) (l₂ : NearLift L S P v U₀ b ρ K M X₂ Y₂)
    (l₃ : NearLift L S P v U₀ b ρ K M X₃ Y₃)
    (t₁₂ : NearFlat L S (rightDers [(X₂, Y₂), (X₁, Y₁)] P) v U₀ b K₂ M)
    (t₁₃ : NearFlat L S (rightDers [(X₃, Y₃), (X₁, Y₁)] P) v U₀ b K₂ M)
    (t₂₃ : NearFlat L S (rightDers [(X₃, Y₃), (X₂, Y₂)] P) v U₀ b K₂ M) :
    |rightDers [X₃, X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
        (unitOn S (matrixHom L)) P) v -
      paramMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) (unitOn S (matrixHom L)) P
        (rightDers [(X₃, Y₃), (X₂, Y₂), (X₁, Y₁)] P) v| ≤
      6 * ((2 * K₂ * s + e * (2 * M)) * ((2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M))) +
        6 * ((2 * ρ * s + 2 * K * s ^ 2) + e * (2 * M)) ^ 3 := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have h₁ := liftRule_right L S hP X₁ l₁.free
  have h₂ := liftRule_right L S hP X₂ l₂.free
  have h₃ := liftRule_right L S hP X₃ l₃.free
  have hΦ := bddMeas_param hι hP.continuous v
  have m {Q : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hQ : ContDiff ℝ ∞ Q) :=
    bddMeas_param hι hQ.continuous v
  have ha : 0 ≤ 2 * ρ * s + 2 * K * s ^ 2 := by positivity
  have hb : 0 ≤ 2 * K₂ * s := by positivity
  have hM2 : 0 ≤ 2 * M := by positivity
  have b2 := smallWeight_mono hw (by norm_num : 2 ≤ 3)
  have n₁ := nearTo_lift L hP l₁ hbL hρ hK hs hsb
  have n₂ := nearTo_lift L hP l₂ hbL hρ hK hs hsb
  have n₃ := nearTo_lift L hP l₃ hbL hρ hK hs hsb
  have k₁ := abs_potCov_le_of_nearTo _ hΦ (m (contDiff_rightDers hP [(X₂, Y₂), (X₁, Y₁)]))
    (m h₃.force) b2 hM2 hb ha ⟨_, nearTo_flat L (contDiff_rightDers hP _) t₁₂ hbL hK₂ hs hsb⟩
    ⟨_, n₃⟩
  have k₂ := abs_potCov_le_of_nearTo _ hΦ (m (contDiff_rightDers hP [(X₃, Y₃), (X₁, Y₁)]))
    (m h₂.force) b2 hM2 hb ha ⟨_, nearTo_flat L (contDiff_rightDers hP _) t₁₃ hbL hK₂ hs hsb⟩
    ⟨_, n₂⟩
  have k₃ := abs_potCov_le_of_nearTo _ hΦ (m h₁.force)
    (m (contDiff_rightDers hP [(X₃, Y₃), (X₂, Y₂)])) b2 hM2 ha hb ⟨_, n₁⟩
    ⟨_, nearTo_flat L (contDiff_rightDers hP _) t₂₃ hbL hK₂ hs hsb⟩
  have k₄ := abs_potCum3_le_of_nearTo _ hΦ (m h₁.force) (m h₂.force) (m h₃.force) hw hM2 ha ha ha
    ⟨_, n₁⟩ ⟨_, n₂⟩ ⟨_, n₃⟩
  have e₁ : rightDers [X₃, X₂, X₁] (paramFree (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) P) v = _ := liftRule_three hι hP h₁ h₂ h₃ v
  rw [e₁]
  obtain ⟨l₁', u₁⟩ := abs_le.mp k₁
  obtain ⟨l₂', u₂⟩ := abs_le.mp k₂
  obtain ⟨l₃', u₃⟩ := abs_le.mp k₃
  obtain ⟨l₄, u₄⟩ := abs_le.mp k₄
  have fin : ∀ x c₁ c₂ c₃ c₄ a b : ℝ, -(2 * (b * a)) ≤ c₁ → c₁ ≤ 2 * (b * a) →
      -(2 * (b * a)) ≤ c₂ → c₂ ≤ 2 * (b * a) → -(2 * (a * b)) ≤ c₃ → c₃ ≤ 2 * (a * b) →
      -(6 * (a * a * a)) ≤ c₄ → c₄ ≤ 6 * (a * a * a) →
      |x - c₁ - (c₂ + c₃ - c₄) - x| ≤ 6 * (b * a) + 6 * a ^ 3 := by
    intro x c₁ c₂ c₃ c₄ a b i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact fin _ _ _ _ _ _ _ l₁' u₁ l₂' u₂ l₃' u₃ l₄ u₄

omit [FiniteDimensional ℝ E] in
/-- **A SUM OF ABSOLUTE VALUES OF MEANS** of functions of the pair is at most the bound of the sum
    at the configurations near the point, plus a bound of the sum everywhere times the mean of the
    farther configurations. -/
theorem sum_abs_mean_le {S : Finset J}
    {P : E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ} (hP : ContDiff ℝ ∞ P) {v : E}
    {U₀ : J → carrierRange L} {s e : ℝ} {p : ℕ}
    (hw : SmallWeight (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (fun U ↦ P (v, unitOn S (matrixHom L) U))
      ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ.indicator fun _ ↦ (1 : ℝ)) e p)
    {I : Type*} (A : Finset I) {T : I → E × (J → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
    (hT : ∀ i ∈ A, ContDiff ℝ ∞ (T i)) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h1 : ∀ U : J → carrierRange L, offDist L S U₀ U ≤ s →
      ∑ i ∈ A, |T i (v, unitOn S (matrixHom L) U)| ≤ B)
    (h2 : ∀ U : J → carrierRange L, ∑ i ∈ A, |T i (v, unitOn S (matrixHom L) U)| ≤ M) :
    ∑ i ∈ A, |paramMean (Measure.pi fun _ : J ↦ probHaar (carrierRange L))
      (unitOn S (matrixHom L)) P (T i) v| ≤ B + M * e ^ p := by
  have hι := continuous_unitOn S (unitaryHom_matrixHom L).cont
  have hΦ := bddMeas_param hι hP.continuous v
  obtain ⟨k1, k2⟩ := sum_abs_potMean_le (μ := Measure.pi fun _ : J ↦ probHaar (carrierRange L))
    hΦ A (T := fun i U ↦ T i (v, unitOn S (matrixHom L) U))
    fun i hi ↦ bddMeas_param hι (hT i hi).continuous v
  have k3 := abs_potMean_le_of_abs_le_add (Measure.pi fun _ : J ↦ probHaar (carrierRange L)) hΦ k1
    hw.meas (p := B) (c := M) fun U ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      by_cases hU : offDist L S U₀ U ≤ s
      · have hm : U ∈ {U : J → carrierRange L | offDist L S U₀ U ≤ s} := hU
        have e0 : ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ).indicator
            (fun _ ↦ (1 : ℝ)) U = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm) _
        rw [e0, mul_zero, add_zero]
        exact h1 U hU
      · have e1 : ({U : J → carrierRange L | offDist L S U₀ U ≤ s}ᶜ).indicator
            (fun _ ↦ (1 : ℝ)) U = 1 := Set.indicator_of_mem hU _
        rw [e1, mul_one]
        linarith [h2 U]
  refine k2.trans ((le_abs_self _).trans (k3.trans ?_))
  have k4 := mul_le_mul_of_nonneg_left hw.mean hM
  linarith

end Derivatives

end

end Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
