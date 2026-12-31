/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CouplingsOfThePlaquettesInTheChartModulusOfAStepAndInTheThirdNumberOfARung4D
import Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D

/-!
# The third cumulant from two pair covariances and fourth moments along a dial

Namespace `Aperanton.ThirdCumulantFromTwoPairCovariancesAndFourthMomentsAlongADial4D`.

## What it binds

The mean, the covariance and the cumulants of the orders three and four of functions of a
lattice field under a weight `exp S` (`expMean`, root 804; `expCov`, root 817; `expCum3`,
`expCum4`, `hasDerivAt_expCov_tilt`, `hasDerivAt_expCum3_tilt`, `expCum4_eq_of_mean_zero`, root
1257); the mean of a level of a ladder of block steps (`levelMean`, root 2589); the third number
of a rung and the couplings of its smeared stress field (`rungStressThird`, root 2451;
`rungStressCoupling`, `rungStress_eq_couplingAction`, `hasDerivAt_expCov_rungStressThird`, the
module on the couplings of the plaquettes that it imports).

## What it holds

1. `expMean_sub_mul`, `expMean_sub_const`, `expMean_mono`: the mean under `exp S` is linear and
   monotone on continuous functions.
2. `expCov_sub_mul_left`, `expCov_const_left`, `expCov_comm`, `expCov_shift`,
   `expCov_prod_shift`, `expCum3_shift`, `expCum3_sub_mul_left`, `expCum3_prod_shift`,
   `expCum4_shift`: the covariance and the cumulants of the orders three and four do not change
   when a constant is subtracted from each function.
3. `centredFourth` (the fourth moment of a function about its mean), `abs_prod_four_le`,
   `abs_expMean_prod_four_le_one`, `abs_expMean_prod_four_le`, `abs_expMean_prod_two_le`,
   `abs_expCum4_le`: THE FOURTH CUMULANT FROM FOURTH MOMENTS: for continuous functions whose
   fourth moments about their means are at most `A₁⁴`, `A₂⁴`, `A₃⁴`, `A₄⁴`, the fourth joint
   cumulant has the size at most `4 A₁ A₂ A₃ A₄`.
4. `abs_sub_sub_mul_le_of_second_deriv`: `|φ h - φ 0 - h φ' 0| ≤ B h² / 2` for `|φ''| ≤ B` on
   `[0, h]`. `abs_expCov_dial_sub_le`: THE CHANGE OF A PAIR COVARIANCE ALONG A DIAL: if the
   fourth moments of `F`, `H`, `R` about their means under every weight `exp (S + t R)`,
   `0 ≤ t ≤ h`, are at most `A_F⁴`, `A_H⁴`, `A_R⁴`, then
   `|Cov_h (F, H) - Cov_0 (F, H) - h κ₃ (F, H, R)| ≤ 2 h² A_F A_H A_R²`, `Cov_t` the covariance
   under `exp (S + t R)` and `κ₃` the third cumulant under `exp S`.
   `abs_expCum3_sub_le_of_two_values`: from the covariances at the two ends of the dial within
   `ε` of `g₀`, `g₁`: `|κ₃ - (g₁ - g₀) / h| ≤ 2 ε / h + 2 h A_F A_H A_R²`.
   `abs_expCum3_sub_deriv_le`: THE THIRD CUMULANT IS THE SLOPE OF THE PAIR LAW: from a function
   `g` with `|g''| ≤ B` on `[0, h]` and the covariances within `ε` of `g 0`, `g h`:
   `|κ₃ - g' 0| ≤ 2 ε / h + 2 h A_F A_H A_R² + B h / 2`.
5. `levelMean_eq_expMean`: the mean of a level of a ladder is `expMean` at
   `S = log (towerLevelWeight … r k)`: the statements of 2 to 4 hold for the law of every level.
   `rungStressThird_eq_expCum3`, `abs_rungStressThird_sub_le`: THE THIRD NUMBER OF A RUNG FROM
   TWO PAIR NUMBERS IN THE COUPLINGS: `h rungStressThird` is the covariance of the two reflected
   smeared cube fields under Wilson's law with the couplings `β + h rungStressCoupling p` less
   the one at the coupling `β`, within `2 h² A₀ A₁ A₂²`.

## From which hypotheses

Continuous functions on the configurations of a compact group; in (3) and (4) bounds of fourth
moments about the mean, in (4) and (5) uniform along the dial `0 ≤ t ≤ h`; in the last two
statements of (4) the values of the pair covariance at the two ends of the dial. No smallness of
`h` is asked.

## The constants at the values the hypotheses force

At the law of a level of the stiffness `κ` with functions whose fourth moments about their means
are at most `(C / κ)⁴` along the dial, a pair law `Cov_t = g (t / κ) / κ²` within `ε / κ²` and
`h = δ κ`: the bound of `abs_expCum3_sub_deriv_le` is
`(2 ε / δ + 2 δ C⁴ + δ B' / 2) / κ³`, `B'` a bound of `g''`, against the third cumulant
`g' (0) / κ³`. It is at most half of it for `δ ≤ |g' (0)| / (8 C⁴ + 2 B')` and
`ε ≤ δ |g' (0)| / 8`: three numbers that hold no `κ`. The length `δ κ` of the dial is a fixed
fraction of the stiffness, the size of the window of the couplings in which the module on the
couplings of the plaquettes holds the chart modulus and the moments of a step.

## The controls

`R` a constant: both covariances are equal, `κ₃ = 0`, the left side of (4) is zero. `F` the
function with the two values `1`, `-1` of the weight one half each, four times: the fourth
moments are one, the fourth cumulant is `1 - 3 = -2`, below the bound `4`. `φ t = t²`, `B = 2`:
`|φ h - φ 0| = h² = B h² / 2`, attained. `x = y = z = w`: `abs_prod_four_le` is attained.

## The row

Root 1257 holds the two derivatives: of a tilted covariance, a third cumulant, and of a tilted
third cumulant, a fourth cumulant. Root 2243 holds a coupling between two values at which a third
cumulant has the slope of the pair covariance (`exists_deriv_between_of_two_values`); here the
slope is read at the end of the dial. Root 963 holds the constant four for the cube field at four
sites under Wilson's mean on the torus (`abs_connSiteCumulant4_le_four_fourth_moment`), by the
shifts of the torus; here the four functions are any continuous functions and the weight is any
continuous weight. Searched on 2026-12-25 over 356371 statements
(`hand_20261210b/tools/allsearch/sg.mjs`): one statement bounds `expCum3` (`cum_bound`, by the
supremum of one function times a variance), none bounds `expCum4`, none holds a shift rule of
`expCov`, `expCum3` or `wCum3`.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489): its third number
`rungStressThird` is read from the pair number at two values of the couplings, with the fourth
moments of the three fields along the dial; at a level of a ladder the third cumulant of two
cubes with the stress cube of the level is the slope of the law of the pair at the tilted weights
of the level.

## The names it supplies

`expMean_sub_mul`; `expMean_sub_const`; `expMean_mono`; `expCov_sub_mul_left`;
`expCov_const_left`; `expCov_comm`; `expCov_shift`; `expCov_prod_shift`; `expCum3_shift`;
`expCum3_sub_mul_left`; `expCum3_prod_shift`; `expCum4_shift`; `centredFourth`;
`abs_prod_four_le`; `abs_expMean_prod_four_le_one`; `abs_expMean_prod_four_le`;
`abs_expMean_prod_two_le`; `abs_expCum4_le`; `abs_sub_sub_mul_le_of_second_deriv`;
`abs_expCov_dial_sub_le`; `abs_expCum3_sub_le_of_two_values`; `abs_expCum3_sub_deriv_le`;
`levelMean_eq_expMean`; `rungStressThird_eq_expCum3`; `abs_rungStressThird_sub_le`.

## The domain of the statement

Statements 1 to 4: every compact group with its Haar measure, every box, every continuous `S`.
Statement 5: every ladder of block steps with a continuous class function, every level; every
compact group with a faithful carrier, every rung of the two-loop schedule, every three symbols.
-/

set_option autoImplicit false

namespace Aperanton.ThirdCumulantFromTwoPairCovariancesAndFourthMomentsAlongADial4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D (expMean expZ)
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D (expCov expMean_const expMean_nonneg)
open Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D (expCum3 expCum4
  hasDerivAt_expCov_tilt hasDerivAt_expCum3_tilt expCum4_eq_of_mean_zero)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (towerLevelWeight towerLevelWeight_props)
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D (levelMean)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.ClaySpecFieldAlgebra4D (Sym)
open Aperanton.ContinuumRungBridge4D (reflLinkConfig0)
open Aperanton.TwoLoopRescaledSchedule4D (twoLoopTorusSide)
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D (rungSmeared)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStress rungStressThird)
open Aperanton.NumbersOfTheExcessAtARungAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
  (continuous_rungSmeared)
open Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
  (couplingAction couplingAction_add_mul couplingAction_const)
open Aperanton.CouplingsOfThePlaquettesInTheChartModulusOfAStepAndInTheThirdNumberOfARung4D
  (continuous_couplingAction rungStressCoupling rungStress_eq_couplingAction
  hasDerivAt_expCov_rungStressThird)

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Section 1. The mean under an exponential weight is linear and monotone -/

/-- **(1) `expMean_sub_mul`.** The mean of `X - c Y`. -/
theorem expMean_sub_mul {S X Y : (Link4D N → G) → ℝ} (hS : Continuous S) (hX : Continuous X)
    (hY : Continuous Y) (c : ℝ) :
    expMean G S (fun V ↦ X V - c * Y V) = expMean G S X - c * expMean G S Y := by
  have he : Continuous fun V : Link4D N → G ↦ Real.exp (S V) := Real.continuous_exp.comp hS
  have i1 : Integrable (fun V ↦ Real.exp (S V) * X V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (he.mul hX)
  have i2 : Integrable (fun V ↦ c * (Real.exp (S V) * Y V)) (linkHaar4D G N) :=
    (integrable_continuous_linkHaar4D G (he.mul hY)).const_mul c
  unfold expMean
  have hdist : (fun V : Link4D N → G ↦ Real.exp (S V) * (X V - c * Y V)) =
      fun V ↦ Real.exp (S V) * X V - c * (Real.exp (S V) * Y V) := funext fun _ ↦ by ring
  rw [hdist, integral_sub i1 i2, integral_const_mul, sub_div, mul_div_assoc]

/-- **(1) `expMean_sub_const`.** The mean of `X - c`. -/
theorem expMean_sub_const {S X : (Link4D N → G) → ℝ} (hS : Continuous S) (hX : Continuous X)
    (c : ℝ) : expMean G S (fun V ↦ X V - c) = expMean G S X - c := by
  have h := expMean_sub_mul hS hX (continuous_const : Continuous fun _ : Link4D N → G ↦ (1 : ℝ)) c
  simp only [mul_one] at h
  rw [h, expMean_const G hS, mul_one]

/-- **(1) `expMean_mono`.** The mean is monotone. -/
theorem expMean_mono {S X Y : (Link4D N → G) → ℝ} (hS : Continuous S) (hX : Continuous X)
    (hY : Continuous Y) (hXY : ∀ V, X V ≤ Y V) : expMean G S X ≤ expMean G S Y := by
  have h := expMean_nonneg G hS (F := fun V ↦ Y V - 1 * X V)
    (fun V ↦ by linarith [hXY V])
  rw [expMean_sub_mul hS hY hX 1] at h
  linarith

/-! ## Section 2. Cumulants do not read constants -/

/-- **(2) `expCov_sub_mul_left`.** The covariance is linear in its first function. -/
theorem expCov_sub_mul_left {S X Y R : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hX : Continuous X) (hY : Continuous Y) (hR : Continuous R) (c : ℝ) :
    expCov G S (fun V ↦ X V - c * Y V) R = expCov G S X R - c * expCov G S Y R := by
  have hXR : Continuous fun V : Link4D N → G ↦ X V * R V := hX.mul hR
  have hYR : Continuous fun V : Link4D N → G ↦ Y V * R V := hY.mul hR
  have e : (fun V : Link4D N → G ↦ (X V - c * Y V) * R V) =
      fun V ↦ X V * R V - c * (Y V * R V) := funext fun _ ↦ by ring
  unfold expCov
  rw [e, expMean_sub_mul hS hXR hYR, expMean_sub_mul hS hX hY]
  ring

/-- **(2) `expCov_const_left`.** The covariance of a constant with any function is zero. -/
theorem expCov_const_left {S : (Link4D N → G) → ℝ} (R : (Link4D N → G) → ℝ)
    (hS : Continuous S) (hR : Continuous R) (c : ℝ) : expCov G S (fun _ ↦ c) R = 0 := by
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  have e : (fun V : Link4D N → G ↦ c * R V) = fun V ↦ 0 - (-c) * R V := funext fun _ ↦ by ring
  unfold expCov
  rw [e, expMean_sub_mul hS h0 hR, expMean_const G hS, expMean_const G hS]
  ring

omit [T2Space G] [SecondCountableTopology G] in
/-- **(2) `expCov_comm`.** The covariance is symmetric. -/
theorem expCov_comm (S X R : (Link4D N → G) → ℝ) : expCov G S X R = expCov G S R X := by
  have e : (fun V : Link4D N → G ↦ X V * R V) = fun V ↦ R V * X V :=
    funext fun _ ↦ mul_comm _ _
  unfold expCov
  rw [e, mul_comm (expMean G S X)]

/-- **(2) `expCov_shift`.** The covariance of two functions does not read constants. -/
theorem expCov_shift {S X R : (Link4D N → G) → ℝ} (hS : Continuous S) (hX : Continuous X)
    (hR : Continuous R) (a c : ℝ) :
    expCov G S (fun V ↦ X V - a) (fun V ↦ R V - c) = expCov G S X R := by
  have h1 : Continuous fun _ : Link4D N → G ↦ (1 : ℝ) := continuous_const
  have key : ∀ {Y T : (Link4D N → G) → ℝ}, Continuous Y → Continuous T → ∀ b : ℝ,
      expCov G S (fun V ↦ Y V - b) T = expCov G S Y T := by
    intro Y T hY hT b
    have h := expCov_sub_mul_left hS hY h1 hT b
    simp only [mul_one] at h
    rw [h, expCov_const_left T hS hT, mul_zero, sub_zero]
  have hR' : Continuous fun V : Link4D N → G ↦ R V - c := hR.sub continuous_const
  rw [key hX hR' a, expCov_comm S X, key hR hX c, expCov_comm S R]

/-- **(2) `expCov_prod_shift`.** The covariance of a product of two shifted functions. -/
theorem expCov_prod_shift {S F H R : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hF : Continuous F) (hH : Continuous H) (hR : Continuous R) (a b c : ℝ) :
    expCov G S (fun V ↦ (F V - a) * (H V - b)) (fun V ↦ R V - c) =
      expCov G S (fun V ↦ F V * H V) R - b * expCov G S F R - a * expCov G S H R := by
  have hFH : Continuous fun V : Link4D N → G ↦ F V * H V := hF.mul hH
  have hX : Continuous fun V : Link4D N → G ↦ F V * H V - b * F V :=
    hFH.sub (continuous_const.mul hF)
  have hY : Continuous fun V : Link4D N → G ↦ H V - b := hH.sub continuous_const
  have hXY : Continuous fun V : Link4D N → G ↦ (F V * H V - b * F V) - a * (H V - b) :=
    hX.sub (continuous_const.mul hY)
  have e : (fun V : Link4D N → G ↦ (F V - a) * (H V - b)) =
      fun V ↦ (F V * H V - b * F V) - a * (H V - b) := funext fun _ ↦ by ring
  have h0 := expCov_shift hS hXY hR 0 c
  simp only [sub_zero] at h0
  have h2 := expCov_shift hS hH hR b 0
  simp only [sub_zero] at h2
  rw [e, h0, expCov_sub_mul_left hS hX hY hR, expCov_sub_mul_left hS hFH hF hR, h2]

/-- **(2) `expCum3_shift`.** The third cumulant does not read constants. -/
theorem expCum3_shift {S F H R : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hF : Continuous F) (hH : Continuous H) (hR : Continuous R) (a b c : ℝ) :
    expCum3 G S (fun V ↦ F V - a) (fun V ↦ H V - b) (fun V ↦ R V - c) = expCum3 G S F H R := by
  unfold expCum3
  rw [expCov_prod_shift hS hF hH hR, expCov_shift hS hH hR, expCov_shift hS hF hR,
    expMean_sub_const hS hF, expMean_sub_const hS hH]
  ring

/-- **(2) `expCum3_sub_mul_left`.** The third cumulant is linear in its first function. -/
theorem expCum3_sub_mul_left {S X Y H R : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hX : Continuous X) (hY : Continuous Y) (hH : Continuous H) (hR : Continuous R) (c : ℝ) :
    expCum3 G S (fun V ↦ X V - c * Y V) H R = expCum3 G S X H R - c * expCum3 G S Y H R := by
  have hXH : Continuous fun V : Link4D N → G ↦ X V * H V := hX.mul hH
  have hYH : Continuous fun V : Link4D N → G ↦ Y V * H V := hY.mul hH
  have e : (fun V : Link4D N → G ↦ (X V - c * Y V) * H V) =
      fun V ↦ X V * H V - c * (Y V * H V) := funext fun _ ↦ by ring
  unfold expCum3
  rw [e, expCov_sub_mul_left hS hXH hYH hR, expCov_sub_mul_left hS hX hY hR,
    expMean_sub_mul hS hX hY]
  ring

/-- **(2) `expCum3_prod_shift`.** The third cumulant of a product of two shifted functions with
    two shifted functions. -/
theorem expCum3_prod_shift {S F H R T : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hF : Continuous F) (hH : Continuous H) (hR : Continuous R) (hT : Continuous T)
    (a b c d : ℝ) :
    expCum3 G S (fun V ↦ (F V - a) * (H V - b)) (fun V ↦ R V - c) (fun V ↦ T V - d) =
      expCum3 G S (fun V ↦ F V * H V) R T - b * expCum3 G S F R T - a * expCum3 G S H R T := by
  have hFH : Continuous fun V : Link4D N → G ↦ F V * H V := hF.mul hH
  have hX : Continuous fun V : Link4D N → G ↦ F V * H V - b * F V :=
    hFH.sub (continuous_const.mul hF)
  have hY : Continuous fun V : Link4D N → G ↦ H V - b := hH.sub continuous_const
  have hXY : Continuous fun V : Link4D N → G ↦ (F V * H V - b * F V) - a * (H V - b) :=
    hX.sub (continuous_const.mul hY)
  have e : (fun V : Link4D N → G ↦ (F V - a) * (H V - b)) =
      fun V ↦ (F V * H V - b * F V) - a * (H V - b) := funext fun _ ↦ by ring
  have h0 := expCum3_shift hS hXY hR hT 0 c d
  simp only [sub_zero] at h0
  have h2 := expCum3_shift hS hH hR hT b 0 0
  simp only [sub_zero] at h2
  rw [e, h0, expCum3_sub_mul_left hS hX hY hR hT, expCum3_sub_mul_left hS hFH hF hR hT, h2]

/-- **(2) `expCum4_shift`.** THE FOURTH CUMULANT DOES NOT READ CONSTANTS. -/
theorem expCum4_shift {S F H R T : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hF : Continuous F) (hH : Continuous H) (hR : Continuous R) (hT : Continuous T)
    (a b c d : ℝ) :
    expCum4 G S (fun V ↦ F V - a) (fun V ↦ H V - b) (fun V ↦ R V - c) (fun V ↦ T V - d) =
      expCum4 G S F H R T := by
  unfold expCum4
  rw [expCum3_prod_shift hS hF hH hR hT, expCum3_shift hS hH hR hT, expCum3_shift hS hF hR hT,
    expCov_shift hS hF hT, expCov_shift hS hH hR, expCov_shift hS hH hT, expCov_shift hS hF hR,
    expMean_sub_const hS hF, expMean_sub_const hS hH]
  ring

/-! ## Section 3. The fourth cumulant from fourth moments -/

/-- The fourth moment of a function about its mean, under the weight `exp S`. -/
def centredFourth (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S F : (Link4D N → G) → ℝ) : ℝ :=
  expMean G S (fun V ↦ (F V - expMean G S F) ^ 4)

/-- **(3) `abs_prod_four_le`.** The product of four real numbers is at most a quarter of the sum
    of their fourth powers. -/
theorem abs_prod_four_le (x y z w : ℝ) :
    |x * y * z * w| ≤ 1 / 4 * (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) := by
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (x * y - z * w), sq_nonneg (x * y + z * w), sq_nonneg (x ^ 2 - y ^ 2),
      sq_nonneg (z ^ 2 - w ^ 2)]

/-- **(3) `abs_expMean_prod_four_le_one`.** The mean of a product of four functions whose fourth
    moments are at most one is at most one. -/
theorem abs_expMean_prod_four_le_one {S F₁ F₂ F₃ F₄ : (Link4D N → G) → ℝ} (hS : Continuous S)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h₃ : Continuous F₃) (h₄ : Continuous F₄)
    (m₁ : expMean G S (fun V ↦ F₁ V ^ 4) ≤ 1) (m₂ : expMean G S (fun V ↦ F₂ V ^ 4) ≤ 1)
    (m₃ : expMean G S (fun V ↦ F₃ V ^ 4) ≤ 1) (m₄ : expMean G S (fun V ↦ F₄ V ^ 4) ≤ 1) :
    |expMean G S (fun V ↦ F₁ V * F₂ V * F₃ V * F₄ V)| ≤ 1 := by
  have hP : Continuous fun V : Link4D N → G ↦ F₁ V * F₂ V * F₃ V * F₄ V :=
    ((h₁.mul h₂).mul h₃).mul h₄
  have p₁ : Continuous fun V : Link4D N → G ↦ F₁ V ^ 4 := h₁.pow 4
  have p₂ : Continuous fun V : Link4D N → G ↦ F₂ V ^ 4 := h₂.pow 4
  have p₃ : Continuous fun V : Link4D N → G ↦ F₃ V ^ 4 := h₃.pow 4
  have p₄ : Continuous fun V : Link4D N → G ↦ F₄ V ^ 4 := h₄.pow 4
  -- the majorant and its mean
  have q₁ : Continuous fun V : Link4D N → G ↦ F₁ V ^ 4 - (-1) * F₂ V ^ 4 :=
    p₁.sub (continuous_const.mul p₂)
  have q₂ : Continuous fun V : Link4D N → G ↦
      (F₁ V ^ 4 - (-1) * F₂ V ^ 4) - (-1) * F₃ V ^ 4 := q₁.sub (continuous_const.mul p₃)
  have q₃ : Continuous fun V : Link4D N → G ↦
      ((F₁ V ^ 4 - (-1) * F₂ V ^ 4) - (-1) * F₃ V ^ 4) - (-1) * F₄ V ^ 4 :=
    q₂.sub (continuous_const.mul p₄)
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  have q₄ : Continuous fun V : Link4D N → G ↦ 0 - (-(1 / 4 : ℝ)) *
      (((F₁ V ^ 4 - (-1) * F₂ V ^ 4) - (-1) * F₃ V ^ 4) - (-1) * F₄ V ^ 4) :=
    h0.sub (continuous_const.mul q₃)
  have hM : expMean G S (fun V ↦ 0 - (-(1 / 4 : ℝ)) *
      (((F₁ V ^ 4 - (-1) * F₂ V ^ 4) - (-1) * F₃ V ^ 4) - (-1) * F₄ V ^ 4)) ≤ 1 := by
    rw [expMean_sub_mul hS h0 q₃, expMean_sub_mul hS q₂ p₄, expMean_sub_mul hS q₁ p₃,
      expMean_sub_mul hS p₁ p₂, expMean_const G hS]
    linarith
  have hle : ∀ V : Link4D N → G, |F₁ V * F₂ V * F₃ V * F₄ V| ≤ 0 - (-(1 / 4 : ℝ)) *
      (((F₁ V ^ 4 - (-1) * F₂ V ^ 4) - (-1) * F₃ V ^ 4) - (-1) * F₄ V ^ 4) := fun V ↦
    (abs_prod_four_le (F₁ V) (F₂ V) (F₃ V) (F₄ V)).trans (le_of_eq (by ring))
  have hN : Continuous fun V : Link4D N → G ↦ 0 - 1 * (F₁ V * F₂ V * F₃ V * F₄ V) :=
    h0.sub (continuous_const.mul hP)
  have h5 := expMean_mono hS hP q₄ fun V ↦ (le_abs_self _).trans (hle V)
  have h6 := expMean_mono hS hN q₄ fun V ↦ by
    have h7 := (neg_le_abs (F₁ V * F₂ V * F₃ V * F₄ V)).trans (hle V)
    linarith
  rw [expMean_sub_mul hS h0 hP, expMean_const G hS] at h6
  rw [abs_le]
  constructor <;> linarith

/-- **(3) `abs_expMean_prod_four_le`.** The mean of a product of four functions is at most the
    product of four numbers whose fourth powers bound the fourth moments. -/
theorem abs_expMean_prod_four_le {S F₁ F₂ F₃ F₄ : (Link4D N → G) → ℝ} (hS : Continuous S)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h₃ : Continuous F₃) (h₄ : Continuous F₄)
    {A₁ A₂ A₃ A₄ : ℝ} (a₁ : 0 < A₁) (a₂ : 0 < A₂) (a₃ : 0 < A₃) (a₄ : 0 < A₄)
    (m₁ : expMean G S (fun V ↦ F₁ V ^ 4) ≤ A₁ ^ 4)
    (m₂ : expMean G S (fun V ↦ F₂ V ^ 4) ≤ A₂ ^ 4)
    (m₃ : expMean G S (fun V ↦ F₃ V ^ 4) ≤ A₃ ^ 4)
    (m₄ : expMean G S (fun V ↦ F₄ V ^ 4) ≤ A₄ ^ 4) :
    |expMean G S (fun V ↦ F₁ V * F₂ V * F₃ V * F₄ V)| ≤ A₁ * A₂ * A₃ * A₄ := by
  have h0 : Continuous fun _ : Link4D N → G ↦ (0 : ℝ) := continuous_const
  -- one normalised function
  have key : ∀ {F : (Link4D N → G) → ℝ} {A : ℝ}, Continuous F → 0 < A →
      expMean G S (fun V ↦ F V ^ 4) ≤ A ^ 4 →
      expMean G S (fun V ↦ (A⁻¹ * F V) ^ 4) ≤ 1 := by
    intro F A hF hA hm
    have hF4 : Continuous fun V : Link4D N → G ↦ F V ^ 4 := hF.pow 4
    have e : (fun V : Link4D N → G ↦ (A⁻¹ * F V) ^ 4) = fun V ↦ 0 - (-(A⁻¹ ^ 4)) * F V ^ 4 :=
      funext fun _ ↦ by ring
    rw [e, expMean_sub_mul hS h0 hF4, expMean_const G hS]
    have h1 : A⁻¹ ^ 4 * expMean G S (fun V ↦ F V ^ 4) ≤ A⁻¹ ^ 4 * A ^ 4 :=
      mul_le_mul_of_nonneg_left hm (pow_nonneg (inv_nonneg.mpr hA.le) 4)
    have h2 : A⁻¹ ^ 4 * A ^ 4 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    linarith
  have hu := abs_expMean_prod_four_le_one hS (continuous_const.mul h₁ : Continuous fun V ↦
      A₁⁻¹ * F₁ V) (continuous_const.mul h₂ : Continuous fun V ↦ A₂⁻¹ * F₂ V)
    (continuous_const.mul h₃ : Continuous fun V ↦ A₃⁻¹ * F₃ V)
    (continuous_const.mul h₄ : Continuous fun V ↦ A₄⁻¹ * F₄ V)
    (key h₁ a₁ m₁) (key h₂ a₂ m₂) (key h₃ a₃ m₃) (key h₄ a₄ m₄)
  have hP : Continuous fun V : Link4D N → G ↦
      A₁⁻¹ * F₁ V * (A₂⁻¹ * F₂ V) * (A₃⁻¹ * F₃ V) * (A₄⁻¹ * F₄ V) :=
    (((continuous_const.mul h₁).mul (continuous_const.mul h₂)).mul
      (continuous_const.mul h₃)).mul (continuous_const.mul h₄)
  have e : (fun V : Link4D N → G ↦ F₁ V * F₂ V * F₃ V * F₄ V) = fun V ↦
      0 - (-(A₁ * A₂ * A₃ * A₄)) *
        (A₁⁻¹ * F₁ V * (A₂⁻¹ * F₂ V) * (A₃⁻¹ * F₃ V) * (A₄⁻¹ * F₄ V)) := by
    funext V
    have e1 : A₁ * A₁⁻¹ = 1 := mul_inv_cancel₀ a₁.ne'
    have e2 : A₂ * A₂⁻¹ = 1 := mul_inv_cancel₀ a₂.ne'
    have e3 : A₃ * A₃⁻¹ = 1 := mul_inv_cancel₀ a₃.ne'
    have e4 : A₄ * A₄⁻¹ = 1 := mul_inv_cancel₀ a₄.ne'
    calc F₁ V * F₂ V * F₃ V * F₄ V
        = (A₁ * A₁⁻¹) * (A₂ * A₂⁻¹) * (A₃ * A₃⁻¹) * (A₄ * A₄⁻¹) *
            (F₁ V * F₂ V * F₃ V * F₄ V) := by rw [e1, e2, e3, e4]; ring
      _ = 0 - (-(A₁ * A₂ * A₃ * A₄)) *
            (A₁⁻¹ * F₁ V * (A₂⁻¹ * F₂ V) * (A₃⁻¹ * F₃ V) * (A₄⁻¹ * F₄ V)) := by ring
  have hA : 0 < A₁ * A₂ * A₃ * A₄ := mul_pos (mul_pos (mul_pos a₁ a₂) a₃) a₄
  rw [e, expMean_sub_mul hS h0 hP, expMean_const G hS, zero_sub, neg_mul, neg_neg, abs_mul,
    abs_of_pos hA]
  exact (mul_le_mul_of_nonneg_left hu hA.le).trans (le_of_eq (mul_one _))

/-- **(3) `abs_expMean_prod_two_le`.** The mean of a product of two functions from their fourth
    moments. -/
theorem abs_expMean_prod_two_le {S F₁ F₂ : (Link4D N → G) → ℝ} (hS : Continuous S)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) {A₁ A₂ : ℝ} (a₁ : 0 < A₁) (a₂ : 0 < A₂)
    (m₁ : expMean G S (fun V ↦ F₁ V ^ 4) ≤ A₁ ^ 4)
    (m₂ : expMean G S (fun V ↦ F₂ V ^ 4) ≤ A₂ ^ 4) :
    |expMean G S (fun V ↦ F₁ V * F₂ V)| ≤ A₁ * A₂ := by
  have h1 : Continuous fun _ : Link4D N → G ↦ (1 : ℝ) := continuous_const
  have m : expMean G S (fun _ : Link4D N → G ↦ (1 : ℝ) ^ 4) ≤ 1 ^ 4 :=
    le_of_eq (expMean_const G hS _)
  have h := abs_expMean_prod_four_le hS h₁ h₂ h1 h1 a₁ a₂ one_pos one_pos m₁ m₂ m m
  simp only [mul_one] at h
  exact h

/-- **(3) `abs_expCum4_le`.** THE FOURTH CUMULANT FROM FOURTH MOMENTS: if the fourth moments of
    four continuous functions about their means are at most `A₁⁴`, `A₂⁴`, `A₃⁴`, `A₄⁴`, their
    fourth joint cumulant has the size at most `4 A₁ A₂ A₃ A₄`. -/
theorem abs_expCum4_le {S F₁ F₂ F₃ F₄ : (Link4D N → G) → ℝ} (hS : Continuous S)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h₃ : Continuous F₃) (h₄ : Continuous F₄)
    {A₁ A₂ A₃ A₄ : ℝ} (a₁ : 0 < A₁) (a₂ : 0 < A₂) (a₃ : 0 < A₃) (a₄ : 0 < A₄)
    (m₁ : centredFourth G S F₁ ≤ A₁ ^ 4) (m₂ : centredFourth G S F₂ ≤ A₂ ^ 4)
    (m₃ : centredFourth G S F₃ ≤ A₃ ^ 4) (m₄ : centredFourth G S F₄ ≤ A₄ ^ 4) :
    |expCum4 G S F₁ F₂ F₃ F₄| ≤ 4 * (A₁ * A₂ * A₃ * A₄) := by
  -- the centred functions
  have key : ∀ {F : (Link4D N → G) → ℝ}, Continuous F →
      ∃ f : (Link4D N → G) → ℝ, Continuous f ∧ (f = fun V ↦ F V - expMean G S F) ∧
        expMean G S f = 0 ∧ expMean G S (fun V ↦ f V ^ 4) = centredFourth G S F := by
    intro F hF
    refine ⟨fun V ↦ F V - expMean G S F, hF.sub continuous_const, rfl, ?_, rfl⟩
    rw [expMean_sub_const hS hF, sub_self]
  obtain ⟨f₁, c₁, e₁, z₁, n₁⟩ := key h₁
  obtain ⟨f₂, c₂, e₂, z₂, n₂⟩ := key h₂
  obtain ⟨f₃, c₃, e₃, z₃, n₃⟩ := key h₃
  obtain ⟨f₄, c₄, e₄, z₄, n₄⟩ := key h₄
  rw [← n₁] at m₁
  rw [← n₂] at m₂
  rw [← n₃] at m₃
  rw [← n₄] at m₄
  have hs := expCum4_shift hS h₁ h₂ h₃ h₄ (expMean G S F₁) (expMean G S F₂) (expMean G S F₃)
    (expMean G S F₄)
  rw [← e₁, ← e₂, ← e₃, ← e₄] at hs
  rw [← hs, expCum4_eq_of_mean_zero S f₁ f₂ f₃ f₄ z₁ z₂ z₃ z₄]
  have b := abs_expMean_prod_four_le hS c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ m₁ m₂ m₃ m₄
  have two : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → 0 ≤ A → |x * y| ≤ A * B := by
    intro x y A B hx hy hA
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hA
  have b₁ := two (abs_expMean_prod_two_le hS c₁ c₂ a₁ a₂ m₁ m₂)
    (abs_expMean_prod_two_le hS c₃ c₄ a₃ a₄ m₃ m₄) (mul_pos a₁ a₂).le
  have b₂ := two (abs_expMean_prod_two_le hS c₁ c₄ a₁ a₄ m₁ m₄)
    (abs_expMean_prod_two_le hS c₂ c₃ a₂ a₃ m₂ m₃) (mul_pos a₁ a₄).le
  have b₃ := two (abs_expMean_prod_two_le hS c₂ c₄ a₂ a₄ m₂ m₄)
    (abs_expMean_prod_two_le hS c₁ c₃ a₁ a₃ m₁ m₃) (mul_pos a₂ a₄).le
  have r₁ : A₁ * A₂ * (A₃ * A₄) = A₁ * A₂ * A₃ * A₄ := by ring
  have r₂ : A₁ * A₄ * (A₂ * A₃) = A₁ * A₂ * A₃ * A₄ := by ring
  have r₃ : A₂ * A₄ * (A₁ * A₃) = A₁ * A₂ * A₃ * A₄ := by ring
  rw [r₁] at b₁
  rw [r₂] at b₂
  rw [r₃] at b₃
  rw [abs_le] at b b₁ b₂ b₃ ⊢
  constructor <;> linarith [b.1, b.2, b₁.1, b₁.2, b₂.1, b₂.2, b₃.1, b₃.2]

/-! ## Section 4. The third cumulant from two pair covariances along a dial -/

/-- **(4) `abs_sub_sub_mul_le_of_second_deriv`.** THE FIRST ORDER WITH THE REMAINDER OF THE SECOND:
    if `φ` has the derivative `φ₁` and `φ₁` the derivative `φ₂` on `[0, h]`, `h > 0`, with
    `|φ₂| ≤ B`, then `|φ h - φ 0 - h φ₁ 0| ≤ B h² / 2`. -/
theorem abs_sub_sub_mul_le_of_second_deriv {φ φ₁ φ₂ : ℝ → ℝ} {h B : ℝ} (hh : 0 < h)
    (d₁ : ∀ t ∈ Set.Icc 0 h, HasDerivAt φ (φ₁ t) t)
    (d₂ : ∀ t ∈ Set.Icc 0 h, HasDerivAt φ₁ (φ₂ t) t) (hB : ∀ t ∈ Set.Icc 0 h, |φ₂ t| ≤ B) :
    |φ h - φ 0 - h * φ₁ 0| ≤ B * h ^ 2 / 2 := by
  -- the function less its tangent, against the square
  have hg : ∀ t ∈ Set.Icc 0 h, HasDerivAt (fun t ↦ φ t - t * φ₁ 0) (φ₁ t - φ₁ 0) t := by
    intro t ht
    have h1 := (d₁ t ht).sub ((hasDerivAt_id t).mul_const (φ₁ 0))
    simp only [one_mul, id_eq] at h1
    exact h1
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := by
    intro t
    have h1 := hasDerivAt_pow 2 t
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1
    exact h1
  obtain ⟨c, hc, hcE⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t ↦ φ t - t * φ₁ 0) (fun t ↦ φ₁ t - φ₁ 0) hh
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg t (Set.Ioo_subset_Icc_self ht)) (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t)
    (fun t _ ↦ (hsq t).continuousAt.continuousWithinAt) (fun t _ ↦ hsq t)
  have hc0 : 0 < c := hc.1
  have hsub : Set.Icc 0 c ⊆ Set.Icc 0 h := Set.Icc_subset_Icc le_rfl hc.2.le
  obtain ⟨e, he, heE⟩ := exists_hasDerivAt_eq_slope φ₁ φ₂ hc0
    (fun t ht ↦ (d₂ t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ d₂ t (hsub (Set.Ioo_subset_Icc_self ht)))
  rw [sub_zero, eq_div_iff hc0.ne'] at heE
  have hφ : |φ₁ c - φ₁ 0| ≤ B * c := by
    rw [← heE, abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_right (hB e (hsub (Set.Ioo_subset_Icc_self he))) hc0.le
  have hE : h ^ 2 * (φ₁ c - φ₁ 0) = (φ h - φ 0 - h * φ₁ 0) * (2 * c) := by
    linear_combination hcE
  have h2 : |φ h - φ 0 - h * φ₁ 0| * (2 * c) ≤ h ^ 2 * (B * c) := by
    have h3 : |φ h - φ 0 - h * φ₁ 0| * (2 * c) = h ^ 2 * |φ₁ c - φ₁ 0| := by
      rw [← abs_of_pos (mul_pos two_pos hc0), ← abs_mul, ← hE, abs_mul,
        abs_of_nonneg (sq_nonneg h)]
    rw [h3]
    exact mul_le_mul_of_nonneg_left hφ (sq_nonneg h)
  have h4 : |φ h - φ 0 - h * φ₁ 0| * (2 * c) ≤ B * h ^ 2 / 2 * (2 * c) :=
    h2.trans (le_of_eq (by ring))
  exact le_of_mul_le_mul_right h4 (mul_pos two_pos hc0)

/-- **(4) `abs_expCov_dial_sub_le`.** THE CHANGE OF A PAIR COVARIANCE ALONG A DIAL IS THE THIRD
    CUMULANT TO THE FIRST ORDER. For continuous `S`, `R`, `F`, `H`, a length `h > 0` and numbers
    `A_F`, `A_H`, `A_R` whose fourth powers bound the fourth moments of `F`, `H`, `R` about their
    means under every weight `exp (S + t R)`, `0 ≤ t ≤ h`: the covariance of `F` and `H` under
    `exp (S + h R)` less the one under `exp S` is `h` times the third cumulant of `F`, `H`, `R`
    under `exp S` within `2 h² A_F A_H A_R²`. -/
theorem abs_expCov_dial_sub_le {S R F H : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hR : Continuous R) (hF : Continuous F) (hH : Continuous H) {h : ℝ} (hh : 0 < h)
    {A_F A_H A_R : ℝ} (hAF : 0 < A_F) (hAH : 0 < A_H) (hAR : 0 < A_R)
    (mF : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) F ≤ A_F ^ 4)
    (mH : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) H ≤ A_H ^ 4)
    (mR : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) R ≤ A_R ^ 4) :
    |expCov G (fun V ↦ S V + h * R V) F H - expCov G S F H - h * expCum3 G S F H R| ≤
      2 * h ^ 2 * (A_F * A_H * A_R ^ 2) := by
  have hSt : ∀ t : ℝ, Continuous fun V : Link4D N → G ↦ S V + t * R V := fun t ↦
    hS.add (continuous_const.mul hR)
  have h0 : (fun V : Link4D N → G ↦ S V + 0 * R V) = S := funext fun V ↦ by ring
  have h1 := abs_sub_sub_mul_le_of_second_deriv (B := 4 * (A_F * A_H * A_R * A_R)) hh
    (fun t _ ↦ hasDerivAt_expCov_tilt hS hR hF hH t)
    (fun t _ ↦ hasDerivAt_expCum3_tilt hS hR hF hH hR t)
    (fun t ht ↦ abs_expCum4_le (hSt t) hF hH hR hR hAF hAH hAR hAR (mF t ht) (mH t ht)
      (mR t ht) (mR t ht))
  rw [h0] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **(4) `abs_expCum3_sub_le_of_two_values`.** THE THIRD CUMULANT FROM A PAIR LAW AT TWO VALUES
    OF THE DIAL: if the covariances of `F` and `H` under `exp S` and under `exp (S + h R)` are
    within `ε` of the numbers `g₀` and `g₁`, then the third cumulant of `F`, `H`, `R` under
    `exp S` is within `2 ε / h + 2 h A_F A_H A_R²` of `(g₁ - g₀) / h`. -/
theorem abs_expCum3_sub_le_of_two_values {S R F H : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hR : Continuous R) (hF : Continuous F) (hH : Continuous H) {h : ℝ} (hh : 0 < h)
    {A_F A_H A_R : ℝ} (hAF : 0 < A_F) (hAH : 0 < A_H) (hAR : 0 < A_R)
    (mF : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) F ≤ A_F ^ 4)
    (mH : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) H ≤ A_H ^ 4)
    (mR : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) R ≤ A_R ^ 4)
    {ε g₀ g₁ : ℝ} (h₀ : |expCov G S F H - g₀| ≤ ε)
    (h₁ : |expCov G (fun V ↦ S V + h * R V) F H - g₁| ≤ ε) :
    |expCum3 G S F H R - (g₁ - g₀) / h| ≤
      2 * ε / h + 2 * h * (A_F * A_H * A_R ^ 2) := by
  have hd := abs_expCov_dial_sub_le hS hR hF hH hh hAF hAH hAR mF mH mR
  rw [abs_le] at hd h₀ h₁
  have e : |expCum3 G S F H R - (g₁ - g₀) / h| * h =
      |h * expCum3 G S F H R - (g₁ - g₀)| := by
    rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, sub_mul, div_mul_cancel₀ _ hh.ne', mul_comm]
  have h2 : |h * expCum3 G S F H R - (g₁ - g₀)| ≤
      2 * ε + 2 * h ^ 2 * (A_F * A_H * A_R ^ 2) := by
    rw [abs_le]
    constructor <;> linarith [hd.1, hd.2, h₀.1, h₀.2, h₁.1, h₁.2]
  have h3 : (2 * ε / h + 2 * h * (A_F * A_H * A_R ^ 2)) * h =
      2 * ε + 2 * h ^ 2 * (A_F * A_H * A_R ^ 2) := by
    rw [add_mul, div_mul_cancel₀ _ hh.ne']
    ring
  refine le_of_mul_le_mul_right ?_ hh
  rw [e, h3]
  exact h2

/-- **(4) `abs_expCum3_sub_deriv_le`.** THE THIRD CUMULANT IS THE SLOPE OF THE PAIR LAW: if the
    covariances at the two ends of the dial are within `ε` of a function `g` whose derivative is
    `g₁` and whose second derivative `g₂` has the size at most `B` on `[0, h]`, then the third
    cumulant is within `2 ε / h + 2 h A_F A_H A_R² + B h / 2` of `g₁ 0`. -/
theorem abs_expCum3_sub_deriv_le {S R F H : (Link4D N → G) → ℝ} (hS : Continuous S)
    (hR : Continuous R) (hF : Continuous F) (hH : Continuous H) {h : ℝ} (hh : 0 < h)
    {A_F A_H A_R : ℝ} (hAF : 0 < A_F) (hAH : 0 < A_H) (hAR : 0 < A_R)
    (mF : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) F ≤ A_F ^ 4)
    (mH : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) H ≤ A_H ^ 4)
    (mR : ∀ t ∈ Set.Icc 0 h, centredFourth G (fun V ↦ S V + t * R V) R ≤ A_R ^ 4)
    {ε B : ℝ} {g g₁ g₂ : ℝ → ℝ} (d₁ : ∀ t ∈ Set.Icc 0 h, HasDerivAt g (g₁ t) t)
    (d₂ : ∀ t ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ t) t) (hB : ∀ t ∈ Set.Icc 0 h, |g₂ t| ≤ B)
    (h₀ : |expCov G S F H - g 0| ≤ ε)
    (h₁ : |expCov G (fun V ↦ S V + h * R V) F H - g h| ≤ ε) :
    |expCum3 G S F H R - g₁ 0| ≤
      2 * ε / h + 2 * h * (A_F * A_H * A_R ^ 2) + B * h / 2 := by
  have h2 := abs_expCum3_sub_le_of_two_values hS hR hF hH hh hAF hAH hAR mF mH mR h₀ h₁
  have h3 := abs_sub_sub_mul_le_of_second_deriv hh d₁ d₂ hB
  have h4 : |(g h - g 0) / h - g₁ 0| ≤ B * h / 2 := by
    have e : |(g h - g 0) / h - g₁ 0| * h = |g h - g 0 - h * g₁ 0| := by
      rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, sub_mul, div_mul_cancel₀ _ hh.ne',
        mul_comm (g₁ 0)]
    refine le_of_mul_le_mul_right ?_ hh
    rw [e]
    exact h3.trans (le_of_eq (by ring))
  have h5 := abs_sub_le (expCum3 G S F H R) ((g h - g 0) / h) (g₁ 0)
  linarith

/-! ## Section 5. At the weight of a level of a ladder, and at a rung -/

/-- **(5) `levelMean_eq_expMean`.** The mean of a level of a ladder is the mean under the
    exponential of the logarithm of the weight of the level: the statements of Sections 2 to 4
    hold for the law of every level with `S = log (towerLevelWeight … r k)`. -/
theorem levelMean_eq_expMean {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) (f : (Link4D (scaleBox4D k Nc) → G) → ℝ) :
    levelMean s aSeq β₀ Nc r k f =
      expMean G (fun X ↦ Real.log (towerLevelWeight G s aSeq β₀ Nc r k X)) f := by
  have hpos := (towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k).2.1
  unfold levelMean expMean expZ
  simp only [Real.exp_log (hpos _)]

section Rung

variable {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- **(5) `rungStressThird_eq_expCum3`.** THE THIRD NUMBER OF A RUNG IS A THIRD CUMULANT UNDER
    WILSON'S LAW WITH COUPLINGS: `rungStressThird` is the third cumulant of the two reflected
    smeared cube fields with the action whose couplings are those of the smeared stress field. -/
theorem rungStressThird_eq_expCum3 (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) (m : ℕ) (x₀ x₁ x₂ : Sym) :
    rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m =
      expCum3 G (couplingAction F.wilsonPlaq fun _ ↦ β_sc m)
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U))
        (couplingAction F.wilsonPlaq (rungStressCoupling F ℓ_conf M₁ K m x₂)) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hA := (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₀).comp
    (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hB := (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₁).comp
    (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have h1 := hasDerivAt_expCov_rungStressThird F ℓ_conf M₁ K β_sc m x₀ x₁ x₂
  have h2 := hasDerivAt_expCov_tilt (continuous_couplingAction hs fun _ ↦ β_sc m)
    (continuous_couplingAction hs (rungStressCoupling F ℓ_conf M₁ K m x₂)) hA hB 0
  have e : ∀ lam : ℝ, (couplingAction F.wilsonPlaq fun p ↦
      β_sc m + lam * rungStressCoupling F ℓ_conf M₁ K m x₂ p) = fun U ↦
        couplingAction F.wilsonPlaq (fun _ ↦ β_sc m) U +
          lam * couplingAction F.wilsonPlaq (rungStressCoupling F ℓ_conf M₁ K m x₂) U := by
    intro lam
    funext U
    rw [couplingAction_add_mul, couplingAction_const]
  simp only [e] at h1
  have h3 := h1.unique h2
  rw [h3]
  congr 1
  funext U
  ring

/-- **(5) `abs_rungStressThird_sub_le`.** THE THIRD NUMBER OF A RUNG FROM TWO PAIR NUMBERS IN THE
    COUPLINGS. For `h > 0` and numbers `A₀`, `A₁`, `A₂` whose fourth powers bound the fourth
    moments, about their means, of the two reflected smeared cube fields and of the smeared
    stress field under Wilson's law with the couplings `β + t rungStressCoupling p`,
    `0 ≤ t ≤ h`: the covariance of the two reflected fields at `t = h` less the one at `t = 0` is
    `h rungStressThird` within `2 h² A₀ A₁ A₂²`. -/
theorem abs_rungStressThird_sub_le (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_sc : ℕ → ℝ) (m : ℕ) (x₀ x₁ x₂ : Sym) {h : ℝ} (hh : 0 < h) {A₀ A₁ A₂ : ℝ}
    (a₀ : 0 < A₀) (a₁ : 0 < A₁) (a₂ : 0 < A₂)
    (m₀ : ∀ t ∈ Set.Icc 0 h, centredFourth G (couplingAction F.wilsonPlaq fun p ↦
        β_sc m + t * rungStressCoupling F ℓ_conf M₁ K m x₂ p)
      (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U)) ≤ A₀ ^ 4)
    (m₁ : ∀ t ∈ Set.Icc 0 h, centredFourth G (couplingAction F.wilsonPlaq fun p ↦
        β_sc m + t * rungStressCoupling F ℓ_conf M₁ K m x₂ p)
      (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) ≤ A₁ ^ 4)
    (m₂ : ∀ t ∈ Set.Icc 0 h, centredFourth G (couplingAction F.wilsonPlaq fun p ↦
        β_sc m + t * rungStressCoupling F ℓ_conf M₁ K m x₂ p)
      (rungStress F ℓ_conf M₁ K m x₂) ≤ A₂ ^ 4) :
    |expCov G (couplingAction F.wilsonPlaq fun p ↦
          β_sc m + h * rungStressCoupling F ℓ_conf M₁ K m x₂ p)
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) -
      expCov G (couplingAction F.wilsonPlaq fun _ ↦ β_sc m)
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) -
      h * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m| ≤
      2 * h ^ 2 * (A₀ * A₁ * A₂ ^ 2) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hA := (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₀).comp
    (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hB := (continuous_rungSmeared F ℓ_conf M₁ K β_sc m x₁).comp
    (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have e : ∀ lam : ℝ, (couplingAction F.wilsonPlaq fun p ↦
      β_sc m + lam * rungStressCoupling F ℓ_conf M₁ K m x₂ p) = fun U ↦
        couplingAction F.wilsonPlaq (fun _ ↦ β_sc m) U +
          lam * couplingAction F.wilsonPlaq (rungStressCoupling F ℓ_conf M₁ K m x₂) U := by
    intro lam
    funext U
    rw [couplingAction_add_mul, couplingAction_const]
  have eD : rungStress F ℓ_conf M₁ K m x₂ =
      couplingAction F.wilsonPlaq (rungStressCoupling F ℓ_conf M₁ K m x₂) :=
    funext fun U ↦ rungStress_eq_couplingAction F ℓ_conf M₁ K m x₂ U
  rw [eD] at m₂
  simp only [e] at m₀ m₁ m₂
  rw [e h, rungStressThird_eq_expCum3]
  exact abs_expCov_dial_sub_le (continuous_couplingAction hs fun _ ↦ β_sc m)
    (continuous_couplingAction hs (rungStressCoupling F ℓ_conf M₁ K m x₂)) hA hB hh a₀ a₁ a₂
    m₀ m₁ m₂

end Rung

end

end Aperanton.ThirdCumulantFromTwoPairCovariancesAndFourthMomentsAlongADial4D
