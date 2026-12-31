/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
import Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
/-!
# The second difference of a step weight from both sides by the mean over the outsides

Namespace
`Aperanton.SecondDifferenceOfAStepWeightFromBothSidesByTheMeanOverTheOutsides4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stepLaw`, `stepLaw_isProbabilityMeasure`, `setKernelRatio`, `measurable_setKernelRatio`,
`setKernelRatio_bounds_of_kernel_bounds`, `integral_stepLaw_setKernelRatio` (root 2604);
`setKernelRatio_wilson_regNonTree_eq`, `setKernelRatio_wilson_regNonTree_mul_eq` (root
2613); `regNonTreeLinkSet`, `regOutProj`, `regTreeGaugePartition` (root 898);
`regFreeSecondDiff` (root 2253); `stepStapledWeight` (root 491); `stapledBlockKer` (root
469); `exp_le_one_add_id_add_half_sq_exp_abs` (root 729);
`integrable_of_measurable_of_abs_le` (root 2638).

## What it proves

`μ` is a probability measure; `Z V = stepStapledWeight G s a W V` is the weight of one block
step at the fine weight `W` and the coarse field `V`; the law of the fine field of the step
at `V0` is `stepLaw G s a W V0` (root 2604).

1. `exp_neg_integral_le_integral_exp_neg`, `neg_log_integral_exp_neg_le_integral`: for an
   integrable `D` with `exp (-D)` integrable: `exp (-∫ D) ≤ ∫ exp (-D)` and
   `-log ∫ exp (-D) ≤ ∫ D`.
2. `sub_half_exp_mul_variance_le_neg_log_integral_exp_neg`: THE CUMULANT FROM BELOW UNDER A
   PROBABILITY MEASURE. For `D` of mean `m` with `|D - m| ≤ c`:
   `m - (exp c / 2) ∫ (D - m)² ≤ -log ∫ exp (-D)`.
3. `neg_log_integral_two_sided`: for a measurable `A` with values between `exp (-k)` and
   `exp k` and `l` the mean of `log A`:
   `-l - (exp (2 k) / 2) ∫ (log A - l)² ≤ -log ∫ A ≤ -l`.
   `neg_log_add_neg_log_two_sided`: for two such functions:
   `∫ -log (A B) - (exp (2 k) / 2) (∫ (log A - lA)² + ∫ (log B - lB)²)
     ≤ -log ∫ A - log ∫ B ≤ ∫ -log (A B)`.
4. `log_sub_log_le_of_oscillation`, `abs_log_sub_log_le_of_oscillation`: if `A ≥ exp (-k)` and
   the values of `A` at any two points differ by at most `osc`, the logarithms at any two
   points differ by at most `osc exp k`. `integral_sq_log_sub_le_of_oscillation`:
   `∫ (log A - l)² ≤ (osc exp k)²`. `abs_integral_sub_le_of_abs_sub_le`: a mean is within `B`
   of a number that every value is within `B` of.
   `abs_neg_log_add_neg_log_sub_le_of_oscillation`: for every point `ω₀`:
   `|(-log ∫ A - log ∫ B) - (-log (A ω₀ B ω₀))|
     ≤ (oscA + oscB) exp k + (exp (2 k) / 2) ((oscA exp k)² + (oscB exp k)²)`.
5. `setKernelRatio_exp_bounds`: if at every fine field the kernel at `V` lies between
   `exp (-K₁)` and `exp K₁` times the kernel at `V0`, the quotient of a set from `V0` to `V`
   lies between `exp (-K₁)` and `exp K₁` at every fine field.
6. `neg_log_stepStapledWeight_secondDifference_two_sided`: THE WEIGHT OF A STEP AT ANY FINE
   WEIGHT. For a continuous positive `W`, a set `S` of fine links and three coarse fields
   with `exp (-K₁) ker (·, V0) ≤ ker (·, V) ≤ exp K₁ ker (·, V0)` at every fine field for
   `V = Vp` and `V = Vm`: with `Rp`, `Rm` the quotients of the set from `V0` to `Vp` and to
   `Vm` (functions of the fine links off `S`) and `lp`, `lm` the means of their logarithms
   under the law of the step at `V0`:

       ∫ -log (Rp Rm) - (exp (2 K₁) / 2) (∫ (log Rp - lp)² + ∫ (log Rm - lm)²)
         ≤ -log Z Vp - log Z Vm + 2 log Z V0 ≤ ∫ -log (Rp Rm).

   The upper side holds with no error term.
   `neg_log_stepStapledWeight_secondDifference_two_sided_of_oscillation`: the same with
   `(oscp exp K₁)² + (oscm exp K₁)²` in the place of the two variances, `oscp`, `oscm` bounds
   of the differences of `Rp` and of `Rm` at any two fine fields.
7. `abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_oscillation`: THE VALUE AT ANY
   ONE OUTSIDE. For every fine field `U₀`:

       |(-log Z Vp - log Z Vm + 2 log Z V0) - (-log (Rp U₀ Rm U₀))|
         ≤ (oscp + oscm) exp K₁ + (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²).

8. `neg_log_firstBlockWeight_secondDifference_two_sided`,
   `abs_neg_log_firstBlockWeight_secondDifference_sub_le`: THE WEIGHT OF THE FIRST BLOCK LEVEL
   AND A REGION. At Wilson's weight and the set of the non-tree links of a region `Λ`:
   `-log (Rp Rm)` at a fine field is `regFreeSecondDiff` at its outside, and `Rp`, `Rm` are
   the quotients of the partition integrals of the region. With `oscp`, `oscm` bounds of the
   differences of those quotients at the outsides of any two fine fields:

       ∫ regFreeSecondDiff - (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²)
         ≤ -log Z Vp - log Z Vm + 2 log Z V0 ≤ ∫ regFreeSecondDiff,

   and for every fine field `U₀`:

       |(-log Z Vp - log Z Vm + 2 log Z V0) - regFreeSecondDiff at the outside of U₀|
         ≤ (oscp + oscm) exp K₁ + (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²):

   THE STIFFNESS OF THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL IS THE STIFFNESS OF THE FREE ENERGY
   OF THE REGION AT ANY ONE OUTSIDE, WITHIN THE OSCILLATIONS OF THE TWO QUOTIENTS.
   Also `sq_le_sq_of_abs_le`, `abs_log_le_of_exp_bounds`, `neg_log_eq_of_eq_exp_neg`,
   `integrable_log_of_exp_bounds`.

## The row

Root 2604 passes from the quotients of a set of fine links at the outsides to the logarithm
of the weight of a step with the least value of `-log (Rp Rm)` over a good set, the square
of the range of `Rp` over four and a term in the weight of the other outsides (through the
product of two means of root 2381); root 2613 reads it at Wilson's weight on a region. Root
2300 holds `E D - (exp (2 δ) / 2) Var D ≤ -log E exp (-D)` for the Gibbs means of a product
space and the second difference of the weight of every depth along moves of the trajectory.
Here the same cumulant is stated under any probability measure and read under the law of
the fine field of a step: the second difference of minus the logarithm of the weight of the
step is the MEAN over the outsides of the second difference at the outside, from above with
no error and from below within the variances of the logarithms of the two quotients; and
where the two quotients have small oscillations over the outsides the mean is the value at
any one outside. Root 2618 bounds the difference of the quotient of a region at two outsides
by `8 (1/2)^J (exp K₁ - exp (-K₁))` under the relative mixing of root 1704: statements 6 to
8 read that bound.

## The constants at the values the hypotheses force

With `osc = 8 (1/2)^J (exp K₁ - exp (-K₁))` (root 2618) and `K₁ ≤ 1/2`: `osc ≤ 17 (1/2)^J K₁`;
the term subtracted in statements 6 and 8 is at most
`exp (4 K₁) (17 (1/2)^J K₁)² ≤ 2136 (1/4)^J K₁²`, and the bound of statements 7 and 8 at one
outside is at most `57 (1/2)^J K₁ + 2136 (1/4)^J K₁²`. `K₁` is of the first order in the move
of the coarse field (root 2617: `2 |a| ‖1‖` times the sum of the half differences): the bound
at one outside is of the first order in the move with the factor `(1/2)^J`; against a second
difference of the order `κ t²` it is small once `a n (1/2)^J` is small against `κ t`, `n` the
number of the moved links: `J` of the order `log₂ (a n / (κ t))`.

## The controls

`Vp = Vm = V0`: `Rp = Rm = 1`, `K₁ = 0`, `osc = 0`; every member of statements 6 to 8 is
zero. `D` constant: statements 1 and 2 read `m ≤ m`. A function `A` with the two values
`exp k`, `exp (-k)` of equal weight: `l = 0`, `∫ (log A - l)² = k²`, `-log ∫ A = -log cosh k`,
and statement 3 reads `-(exp (2 k) / 2) k² ≤ -log cosh k ≤ 0`, true since
`log cosh k ≤ k² / 2`; its oscillation is `osc = exp k - exp (-k)`, and statement 4 with
`B = 1` at the point of the value `exp k` reads
`|-log cosh k + k| ≤ osc exp k + (exp (2 k) / 2) (osc exp k)²`, true since
`k - log cosh k = log ((1 + x) / (1 + x / 2)) ≤ log (1 + x) ≤ x` at
`x = exp (2 k) - 1 = osc exp k`.

## The field it works towards

The stiffness of the whole weight of the first block level with its leading coefficient (the
plan page of the wall, sections 24.71, 24.74, 24.75): root 2654 holds, for SU(2) along a
curve of exact frames, the second difference of the free energy of a region at one outside
within a number that holds no dial of the dial times the classical stiffness less the peaks;
statement 8 carries it from ONE outside to the weight of the first block level within the
oscillations of the two quotients (root 2618): a bound of the first order in the move, which
serves the pairs whose move `t` has `a n (1/2)^J` small against `κ t`. The lower sides of
statements 6 and 8 hold their error at the second order in the move (the squares of the two
oscillations). The form at one outside at the second order in the move reads the oscillation
of the PRODUCT `Rp Rm` over the outsides in the place of the two oscillations: it is derived
on the plan page of the wall (section 24.75) and is the text after this one. Root 2627 gives
the fine fields with a clean collar and a small share off the chart, and the weight of the
others.
Statements 6 and 7 are stated at any fine weight: they are the same passage at the weight of
a level. For the chart modulus of the weight of every level (the ingredient (iii-a) of root
845; parts (d1), (d2) of the rung theorem, the plan of the seven statements, section 3), the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`log_sub_log_le_of_oscillation`; `abs_log_sub_log_le_of_oscillation`; `sq_le_sq_of_abs_le`;
`abs_log_le_of_exp_bounds`; `neg_log_eq_of_eq_exp_neg`;
`exp_neg_integral_le_integral_exp_neg`; `neg_log_integral_exp_neg_le_integral`;
`sub_half_exp_mul_variance_le_neg_log_integral_exp_neg`; `integrable_log_of_exp_bounds`;
`neg_log_integral_two_sided`; `neg_log_add_neg_log_two_sided`;
`integral_sq_log_sub_le_of_oscillation`; `abs_integral_sub_le_of_abs_sub_le`;
`abs_neg_log_add_neg_log_sub_le_of_oscillation`; `setKernelRatio_exp_bounds`;
`neg_log_stepStapledWeight_secondDifference_two_sided`;
`neg_log_stepStapledWeight_secondDifference_two_sided_of_oscillation`;
`abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_oscillation`;
`neg_log_firstBlockWeight_secondDifference_two_sided`;
`abs_neg_log_firstBlockWeight_secondDifference_sub_le`.

## The proofs

(1) `exp (-D) = exp (-m) exp (-(D - m)) ≥ exp (-m) (1 - (D - m))` and the mean. (2)
`exp u ≤ 1 + u + (u² / 2) exp |u|` (root 729) at `u = -(D - m)` under the mean, then
`1 + y ≤ exp y`. (3) (1) and (2) at `D = -log A`, whose mean is `-l` and whose distance to
its mean is at most `2 k`; the sum of two. (4) `log x - log y ≤ (x - y) / y`, so the
logarithm at any point is within `osc exp k` of the logarithm at any other and of its mean;
then (3). (5) `setKernelRatio_bounds_of_kernel_bounds` of root 2604 with the same coarse
field in its two places. (6) the means of `Rp`, `Rm` under the law of the step are
`Z Vp / Z V0`, `Z Vm / Z V0` (root 2604); then (3) and (4). (7) the same with the last
statement of (4). (8) (6) and (7) with the two identities of root 2613.

## The domain of the statements

Statements 1 to 4: every probability measure on every measurable space (the two first of 4:
every function on every type). Statements 5 to 7: every compact second countable Hausdorff
group with its Haar probability, every continuous plaquette function, every sharpness, every
continuous positive fine weight, every pair of lattices, every set of fine links. Statement
8: Wilson's weight at every coupling, a plaquette function invariant under conjugation,
`Nf = 2 Nc`, every region.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfAStepWeightFromBothSidesByTheMeanOverTheOutsides4D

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
open Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D

noncomputable section

open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D
  (exp_le_one_add_id_add_half_sq_exp_abs)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet regOutProj
  regTreeGaugePartition)
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
  (regFreeSecondDiff regTreeGaugePartition_pos)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
  (integrable_of_measurable_of_abs_le)

/-! ## Section 1. The logarithm of a mean under a probability measure, from both sides -/

/-- **THE LOGARITHM UNDER AN OSCILLATION.** For a function `A` with values at least `exp (-k)`
    whose values at any two points differ by at most `osc`:
    `log (A ω) - log (A ω') ≤ osc exp k`. -/
theorem log_sub_log_le_of_oscillation {Ω : Type*} {A : Ω → ℝ} {k osc : ℝ}
    (hA : ∀ ω, Real.exp (-k) ≤ A ω) (hosc0 : 0 ≤ osc)
    (hosc : ∀ ω ω', |A ω - A ω'| ≤ osc) (ω ω' : Ω) :
    Real.log (A ω) - Real.log (A ω') ≤ osc * Real.exp k := by
  have hx : 0 < A ω := lt_of_lt_of_le (Real.exp_pos _) (hA ω)
  have hy : 0 < A ω' := lt_of_lt_of_le (Real.exp_pos _) (hA ω')
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h4 : A ω - A ω' ≤ osc := (le_abs_self _).trans (hosc ω ω')
  have h5 : 1 ≤ Real.exp k * A ω' := by
    have h6 := mul_le_mul_of_nonneg_left (hA ω') (Real.exp_pos k).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
    exact h6
  have h7 : osc ≤ osc * Real.exp k * A ω' := by
    have h8 := mul_le_mul_of_nonneg_left h5 hosc0
    rw [mul_one, ← mul_assoc] at h8
    exact h8
  have h3 : A ω / A ω' - 1 ≤ osc * Real.exp k := by
    rw [div_sub_one hy.ne', div_le_iff₀ hy]
    linarith
  linarith

/-- The same for the absolute value of the difference of the two logarithms. -/
theorem abs_log_sub_log_le_of_oscillation {Ω : Type*} {A : Ω → ℝ} {k osc : ℝ}
    (hA : ∀ ω, Real.exp (-k) ≤ A ω) (hosc0 : 0 ≤ osc)
    (hosc : ∀ ω ω', |A ω - A ω'| ≤ osc) (ω ω' : Ω) :
    |Real.log (A ω) - Real.log (A ω')| ≤ osc * Real.exp k :=
  abs_le.mpr ⟨by linarith [log_sub_log_le_of_oscillation hA hosc0 hosc ω' ω],
    log_sub_log_le_of_oscillation hA hosc0 hosc ω ω'⟩

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A square is at most the square of a bound of the absolute value. -/
theorem sq_le_sq_of_abs_le {x c : ℝ} (h : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg x) h 2
  rwa [sq_abs] at h1

/-- A number between `exp (-k)` and `exp k` has a logarithm of absolute value at most `k`. -/
theorem abs_log_le_of_exp_bounds {x k : ℝ} (h1 : Real.exp (-k) ≤ x) (h2 : x ≤ Real.exp k) :
    |Real.log x| ≤ k := by
  have hx : 0 < x := lt_of_lt_of_le (Real.exp_pos _) h1
  have a1 := Real.log_le_log (Real.exp_pos (-k)) h1
  have a2 := Real.log_le_log hx h2
  rw [Real.log_exp] at a1 a2
  exact abs_le.mpr ⟨a1, a2⟩

/-- A number `x` that is `exp (-r)` has `-log x = r`. -/
theorem neg_log_eq_of_eq_exp_neg {x r : ℝ} (h : x = Real.exp (-r)) : -Real.log x = r := by
  rw [h, Real.log_exp, neg_neg]

/-- **THE EXPONENTIAL OF MINUS THE MEAN IS AT MOST THE MEAN OF THE EXPONENTIAL OF MINUS**
    (Jensen's inequality for the exponential, under a probability measure). -/
theorem exp_neg_integral_le_integral_exp_neg {D : Ω → ℝ} (hD : Integrable D μ)
    (hE : Integrable (fun ω ↦ Real.exp (-D ω)) μ) :
    Real.exp (-∫ ω, D ω ∂μ) ≤ ∫ ω, Real.exp (-D ω) ∂μ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ ω, D ω ∂μ := ⟨_, rfl⟩
  rw [← hm]
  have hc1 : ∀ c' : ℝ, ∫ _ω : Ω, c' ∂μ = c' := fun c' ↦ by simp
  have hi0 : Integrable (fun ω ↦ D ω - m) μ := hD.sub (integrable_const m)
  have hi1 : Integrable (fun ω ↦ 1 - (D ω - m)) μ := (integrable_const (1 : ℝ)).sub hi0
  have e0 : ∫ ω, (D ω - m) ∂μ = 0 := by
    rw [integral_sub hD (integrable_const m), hc1 m, ← hm, sub_self]
  have e1 : ∫ ω, (1 - (D ω - m)) ∂μ = 1 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hi0, hc1 1, e0, sub_zero]
  have hpt : ∀ ω, Real.exp (-m) * (1 - (D ω - m)) ≤ Real.exp (-D ω) := fun ω ↦ by
    have h := Real.add_one_le_exp (-(D ω - m))
    have e : Real.exp (-D ω) = Real.exp (-m) * Real.exp (-(D ω - m)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h := integral_mono (hi1.const_mul (Real.exp (-m))) hE hpt
  rw [integral_const_mul, e1, mul_one] at h
  exact h

/-- **MINUS THE LOGARITHM OF THE MEAN OF AN EXPONENTIAL OF MINUS IS AT MOST THE MEAN.** -/
theorem neg_log_integral_exp_neg_le_integral {D : Ω → ℝ} (hD : Integrable D μ)
    (hE : Integrable (fun ω ↦ Real.exp (-D ω)) μ) :
    -Real.log (∫ ω, Real.exp (-D ω) ∂μ) ≤ ∫ ω, D ω ∂μ := by
  have h := exp_neg_integral_le_integral_exp_neg μ hD hE
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hlog
  linarith

/-- **THE CUMULANT FROM BELOW UNDER A PROBABILITY MEASURE.** For a function `D` of mean `m`
    with `|D - m| ≤ c`: `m - (exp c / 2) ∫ (D - m)² ≤ -log ∫ exp (-D)`. -/
theorem sub_half_exp_mul_variance_le_neg_log_integral_exp_neg {D : Ω → ℝ}
    (hD : Integrable D μ) {m c : ℝ} (hm : ∫ ω, D ω ∂μ = m) (hDc : ∀ ω, |D ω - m| ≤ c)
    (hD2 : Integrable (fun ω ↦ (D ω - m) ^ 2) μ)
    (hE : Integrable (fun ω ↦ Real.exp (-D ω)) μ) :
    m - Real.exp c / 2 * ∫ ω, (D ω - m) ^ 2 ∂μ ≤ -Real.log (∫ ω, Real.exp (-D ω) ∂μ) := by
  have hc1 : ∀ c' : ℝ, ∫ _ω : Ω, c' ∂μ = c' := fun c' ↦ by simp
  have hi0 : Integrable (fun ω ↦ D ω - m) μ := hD.sub (integrable_const m)
  have e0 : ∫ ω, (D ω - m) ∂μ = 0 := by
    rw [integral_sub hD (integrable_const m), hc1 m, hm, sub_self]
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ∫ ω, (D ω - m) ^ 2 ∂μ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hpt : ∀ ω, Real.exp (-D ω) ≤
      Real.exp (-m) * (1 - (D ω - m) + Real.exp c / 2 * (D ω - m) ^ 2) := fun ω ↦ by
    have h := exp_le_one_add_id_add_half_sq_exp_abs (-(D ω - m))
    have habs : Real.exp |-(D ω - m)| ≤ Real.exp c := by
      rw [abs_neg]
      exact Real.exp_le_exp.mpr (hDc ω)
    have h2 : (-(D ω - m)) ^ 2 / 2 * Real.exp |-(D ω - m)| ≤
        (-(D ω - m)) ^ 2 / 2 * Real.exp c :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have e : Real.exp (-D ω) = Real.exp (-m) * Real.exp (-(D ω - m)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have e2 : (-(D ω - m)) ^ 2 / 2 * Real.exp c = Real.exp c / 2 * (D ω - m) ^ 2 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  have hi1 : Integrable (fun ω ↦ 1 - (D ω - m)) μ := (integrable_const (1 : ℝ)).sub hi0
  have hi2 : Integrable (fun ω ↦ Real.exp c / 2 * (D ω - m) ^ 2) μ := hD2.const_mul _
  have hi3 : Integrable (fun ω ↦ 1 - (D ω - m) + Real.exp c / 2 * (D ω - m) ^ 2) μ :=
    hi1.add hi2
  have e1 : ∫ ω, (1 - (D ω - m) + Real.exp c / 2 * (D ω - m) ^ 2) ∂μ =
      1 + Real.exp c / 2 * v := by
    rw [integral_add hi1 hi2, integral_sub (integrable_const (1 : ℝ)) hi0, hc1 1, e0,
      sub_zero, integral_const_mul, ← hv]
  have h := integral_mono hE (hi3.const_mul (Real.exp (-m))) hpt
  rw [integral_const_mul, e1] at h
  have hlow := exp_neg_integral_le_integral_exp_neg μ hD hE
  rw [hm] at hlow
  have hIpos : 0 < ∫ ω, Real.exp (-D ω) ∂μ := lt_of_lt_of_le (Real.exp_pos _) hlow
  have hy0 : 0 ≤ Real.exp c / 2 * v := mul_nonneg (by positivity) hv0
  have h1 : 1 + Real.exp c / 2 * v ≤ Real.exp (Real.exp c / 2 * v) := by
    have h3 := Real.add_one_le_exp (Real.exp c / 2 * v)
    linarith
  have h2 : ∫ ω, Real.exp (-D ω) ∂μ ≤ Real.exp (-m + Real.exp c / 2 * v) := by
    rw [Real.exp_add]
    exact h.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  have hlog := Real.log_le_log hIpos h2
  rw [Real.log_exp] at hlog
  rw [← hv]
  linarith

/-- The logarithm of a measurable function with values between `exp (-k)` and `exp k` is
    integrable under a probability measure. -/
theorem integrable_log_of_exp_bounds {A : Ω → ℝ} (hAm : Measurable A) {k : ℝ}
    (hA : ∀ ω, Real.exp (-k) ≤ A ω ∧ A ω ≤ Real.exp k) :
    Integrable (fun ω ↦ Real.log (A ω)) μ :=
  integrable_of_measurable_of_abs_le μ (Real.measurable_log.comp hAm)
    fun ω ↦ abs_log_le_of_exp_bounds (hA ω).1 (hA ω).2

/-- **MINUS THE LOGARITHM OF THE MEAN OF A POSITIVE FUNCTION, FROM BOTH SIDES.** For a
    measurable `A` with values between `exp (-k)` and `exp k`, and `l` the mean of `log A`:

        -l - (exp (2 k) / 2) ∫ (log A - l)² ≤ -log ∫ A ≤ -l. -/
theorem neg_log_integral_two_sided {A : Ω → ℝ} (hAm : Measurable A) {k l : ℝ}
    (hA : ∀ ω, Real.exp (-k) ≤ A ω ∧ A ω ≤ Real.exp k)
    (hl : ∫ ω, Real.log (A ω) ∂μ = l) :
    -l - Real.exp (2 * k) / 2 * ∫ ω, (Real.log (A ω) - l) ^ 2 ∂μ ≤
        -Real.log (∫ ω, A ω ∂μ) ∧
      -Real.log (∫ ω, A ω ∂μ) ≤ -l := by
  have hApos : ∀ ω, 0 < A ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hA ω).1
  have hlogb : ∀ ω, |Real.log (A ω)| ≤ k := fun ω ↦
    abs_log_le_of_exp_bounds (hA ω).1 (hA ω).2
  have hL := integrable_log_of_exp_bounds μ hAm hA
  have hc1 : ∀ c' : ℝ, ∫ _ω : Ω, c' ∂μ = c' := fun c' ↦ by simp
  have hlo_pt : ∀ ω, -k ≤ Real.log (A ω) := fun ω ↦ (abs_le.mp (hlogb ω)).1
  have hhi_pt : ∀ ω, Real.log (A ω) ≤ k := fun ω ↦ (abs_le.mp (hlogb ω)).2
  have hl_lo : -k ≤ l := by
    have h := integral_mono (integrable_const (-k)) hL hlo_pt
    rw [hc1, hl] at h
    exact h
  have hl_hi : l ≤ k := by
    have h := integral_mono hL (integrable_const k) hhi_pt
    rw [hc1, hl] at h
    exact h
  have hDm : Measurable fun ω ↦ -Real.log (A ω) := (Real.measurable_log.comp hAm).neg
  have hD : Integrable (fun ω ↦ -Real.log (A ω)) μ := hL.neg
  have hmean : ∫ ω, -Real.log (A ω) ∂μ = -l := by
    rw [integral_neg, hl]
  have hDc : ∀ ω, |-Real.log (A ω) - -l| ≤ 2 * k := fun ω ↦
    abs_le.mpr ⟨by linarith [hhi_pt ω], by linarith [hlo_pt ω]⟩
  have hsq_b : ∀ ω, |(-Real.log (A ω) - -l) ^ 2| ≤ (2 * k) ^ 2 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq_of_abs_le (hDc ω)
  have hD2 : Integrable (fun ω ↦ (-Real.log (A ω) - -l) ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ ((hDm.sub measurable_const).pow_const 2) hsq_b
  have hexp : ∀ ω, Real.exp (-(-Real.log (A ω))) = A ω := fun ω ↦ by
    rw [neg_neg, Real.exp_log (hApos ω)]
  have hA_b : ∀ ω, |A ω| ≤ Real.exp k := fun ω ↦ by
    rw [abs_of_pos (hApos ω)]
    exact (hA ω).2
  have hAi : Integrable A μ := integrable_of_measurable_of_abs_le μ hAm hA_b
  have hexp' : ∀ ω, A ω = Real.exp (-(-Real.log (A ω))) := fun ω ↦ (hexp ω).symm
  have hE : Integrable (fun ω ↦ Real.exp (-(-Real.log (A ω)))) μ :=
    hAi.congr (Filter.Eventually.of_forall hexp')
  have hIe : ∫ ω, Real.exp (-(-Real.log (A ω))) ∂μ = ∫ ω, A ω ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hexp)
  have hsq_pt : ∀ ω, (-Real.log (A ω) - -l) ^ 2 = (Real.log (A ω) - l) ^ 2 := fun ω ↦ by
    ring
  have hsq : ∫ ω, (-Real.log (A ω) - -l) ^ 2 ∂μ = ∫ ω, (Real.log (A ω) - l) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hsq_pt)
  have h1 := sub_half_exp_mul_variance_le_neg_log_integral_exp_neg μ hD hmean hDc hD2 hE
  have h2 := neg_log_integral_exp_neg_le_integral μ hD hE
  rw [hIe, hsq] at h1
  rw [hIe, hmean] at h2
  exact ⟨h1, h2⟩

/-- **THE SUM OF TWO SUCH LOGARITHMS, FROM BOTH SIDES.** For measurable `A`, `B` with values
    between `exp (-k)` and `exp k` and `lA`, `lB` the means of their logarithms:

        ∫ -log (A B) - (exp (2 k) / 2) (∫ (log A - lA)² + ∫ (log B - lB)²)
          ≤ -log ∫ A - log ∫ B ≤ ∫ -log (A B). -/
theorem neg_log_add_neg_log_two_sided {A B : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    {k lA lB : ℝ} (hA : ∀ ω, Real.exp (-k) ≤ A ω ∧ A ω ≤ Real.exp k)
    (hB : ∀ ω, Real.exp (-k) ≤ B ω ∧ B ω ≤ Real.exp k)
    (hlA : ∫ ω, Real.log (A ω) ∂μ = lA) (hlB : ∫ ω, Real.log (B ω) ∂μ = lB) :
    (∫ ω, -Real.log (A ω * B ω) ∂μ) -
          Real.exp (2 * k) / 2 *
            ((∫ ω, (Real.log (A ω) - lA) ^ 2 ∂μ) + ∫ ω, (Real.log (B ω) - lB) ^ 2 ∂μ) ≤
        -Real.log (∫ ω, A ω ∂μ) + -Real.log (∫ ω, B ω ∂μ) ∧
      -Real.log (∫ ω, A ω ∂μ) + -Real.log (∫ ω, B ω ∂μ) ≤ ∫ ω, -Real.log (A ω * B ω) ∂μ := by
  have hApos : ∀ ω, 0 < A ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hA ω).1
  have hBpos : ∀ ω, 0 < B ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hB ω).1
  have hLA := integrable_log_of_exp_bounds μ hAm hA
  have hLB := integrable_log_of_exp_bounds μ hBm hB
  have hpt : ∀ ω, -Real.log (A ω * B ω) = -(Real.log (A ω) + Real.log (B ω)) := fun ω ↦ by
    rw [Real.log_mul (hApos ω).ne' (hBpos ω).ne']
  have hmean : ∫ ω, -Real.log (A ω * B ω) ∂μ = -lA + -lB := by
    have e : ∫ ω, -Real.log (A ω * B ω) ∂μ =
        ∫ ω, -(Real.log (A ω) + Real.log (B ω)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [e, integral_neg, integral_add hLA hLB, hlA, hlB, neg_add]
  have hA2 := neg_log_integral_two_sided μ hAm hA hlA
  have hB2 := neg_log_integral_two_sided μ hBm hB hlB
  rw [hmean]
  constructor
  · linarith [hA2.1, hB2.1]
  · linarith [hA2.2, hB2.2]

/-- **THE VARIANCE OF THE LOGARITHM FROM AN OSCILLATION.** For a measurable `A` with values
    between `exp (-k)` and `exp k` whose values at any two points differ by at most `osc`,
    and `l` the mean of `log A`: `∫ (log A - l)² ≤ (osc exp k)²`. -/
theorem integral_sq_log_sub_le_of_oscillation {A : Ω → ℝ} (hAm : Measurable A)
    {k l osc : ℝ} (hA : ∀ ω, Real.exp (-k) ≤ A ω ∧ A ω ≤ Real.exp k)
    (hl : ∫ ω, Real.log (A ω) ∂μ = l) (hosc0 : 0 ≤ osc)
    (hosc : ∀ ω ω', |A ω - A ω'| ≤ osc) :
    ∫ ω, (Real.log (A ω) - l) ^ 2 ∂μ ≤ (osc * Real.exp k) ^ 2 := by
  have hL := integrable_log_of_exp_bounds μ hAm hA
  have hc1 : ∀ c' : ℝ, ∫ _ω : Ω, c' ∂μ = c' := fun c' ↦ by simp
  have hA1 : ∀ ω, Real.exp (-k) ≤ A ω := fun ω ↦ (hA ω).1
  have hstep : ∀ ω ω', Real.log (A ω) - Real.log (A ω') ≤ osc * Real.exp k := fun ω ω' ↦
    log_sub_log_le_of_oscillation hA1 hosc0 hosc ω ω'
  have hdev : ∀ ω, |Real.log (A ω) - l| ≤ osc * Real.exp k := fun ω ↦ by
    have hup_pt : ∀ x, Real.log (A x) ≤ Real.log (A ω) + osc * Real.exp k := fun x ↦ by
      linarith [hstep x ω]
    have hlo_pt : ∀ x, Real.log (A ω) - osc * Real.exp k ≤ Real.log (A x) := fun x ↦ by
      linarith [hstep ω x]
    have hup : l ≤ Real.log (A ω) + osc * Real.exp k := by
      have h := integral_mono hL (integrable_const (Real.log (A ω) + osc * Real.exp k)) hup_pt
      rw [hc1, hl] at h
      exact h
    have hlo : Real.log (A ω) - osc * Real.exp k ≤ l := by
      have h := integral_mono (integrable_const (Real.log (A ω) - osc * Real.exp k)) hL hlo_pt
      rw [hc1, hl] at h
      exact h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq_pt : ∀ ω, (Real.log (A ω) - l) ^ 2 ≤ (osc * Real.exp k) ^ 2 := fun ω ↦
    sq_le_sq_of_abs_le (hdev ω)
  have hsq_b : ∀ ω, |(Real.log (A ω) - l) ^ 2| ≤ (osc * Real.exp k) ^ 2 := fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq_pt ω
  have hsq_i : Integrable (fun ω ↦ (Real.log (A ω) - l) ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ
      (((Real.measurable_log.comp hAm).sub measurable_const).pow_const 2) hsq_b
  have h := integral_mono hsq_i (integrable_const ((osc * Real.exp k) ^ 2)) hsq_pt
  rw [hc1] at h
  exact h

/-- A mean is within `B` of a number that every value is within `B` of. -/
theorem abs_integral_sub_le_of_abs_sub_le {f : Ω → ℝ} (hf : Integrable f μ) {c B : ℝ}
    (h : ∀ ω, |f ω - c| ≤ B) : |(∫ ω, f ω ∂μ) - c| ≤ B := by
  have hc1 : ∀ c' : ℝ, ∫ _ω : Ω, c' ∂μ = c' := fun c' ↦ by simp
  have hup_pt : ∀ ω, f ω ≤ c + B := fun ω ↦ by linarith [(abs_le.mp (h ω)).2]
  have hlo_pt : ∀ ω, c - B ≤ f ω := fun ω ↦ by linarith [(abs_le.mp (h ω)).1]
  have hup := integral_mono hf (integrable_const (c + B)) hup_pt
  have hlo := integral_mono (integrable_const (c - B)) hf hlo_pt
  rw [hc1] at hup hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **THE TWO LOGARITHMS AGAINST THE VALUES AT ONE POINT.** For measurable `A`, `B` with values
    between `exp (-k)` and `exp k` whose values at any two points differ by at most `oscA`,
    `oscB`, and every point `ω₀`:

        |(-log ∫ A - log ∫ B) - (-log (A ω₀ B ω₀))|
          ≤ (oscA + oscB) exp k + (exp (2 k) / 2) ((oscA exp k)² + (oscB exp k)²). -/
theorem abs_neg_log_add_neg_log_sub_le_of_oscillation {A B : Ω → ℝ} (hAm : Measurable A)
    (hBm : Measurable B) {k oscA oscB : ℝ}
    (hA : ∀ ω, Real.exp (-k) ≤ A ω ∧ A ω ≤ Real.exp k)
    (hB : ∀ ω, Real.exp (-k) ≤ B ω ∧ B ω ≤ Real.exp k)
    (hoA : 0 ≤ oscA) (hoB : 0 ≤ oscB)
    (hoscA : ∀ ω ω', |A ω - A ω'| ≤ oscA) (hoscB : ∀ ω ω', |B ω - B ω'| ≤ oscB) (ω₀ : Ω) :
    |(-Real.log (∫ ω, A ω ∂μ) + -Real.log (∫ ω, B ω ∂μ)) - -Real.log (A ω₀ * B ω₀)| ≤
      (oscA + oscB) * Real.exp k +
        Real.exp (2 * k) / 2 * ((oscA * Real.exp k) ^ 2 + (oscB * Real.exp k) ^ 2) := by
  have hApos : ∀ ω, 0 < A ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hA ω).1
  have hBpos : ∀ ω, 0 < B ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hB ω).1
  have hLA := integrable_log_of_exp_bounds μ hAm hA
  have hLB := integrable_log_of_exp_bounds μ hBm hB
  have hA1 : ∀ ω, Real.exp (-k) ≤ A ω := fun ω ↦ (hA ω).1
  have hB1 : ∀ ω, Real.exp (-k) ≤ B ω := fun ω ↦ (hB ω).1
  have hdA : ∀ ω, |Real.log (A ω) - Real.log (A ω₀)| ≤ oscA * Real.exp k := fun ω ↦
    abs_log_sub_log_le_of_oscillation hA1 hoA hoscA ω ω₀
  have hdB : ∀ ω, |Real.log (B ω) - Real.log (B ω₀)| ≤ oscB * Real.exp k := fun ω ↦
    abs_log_sub_log_le_of_oscillation hB1 hoB hoscB ω ω₀
  have hmA := abs_le.mp (abs_integral_sub_le_of_abs_sub_le μ hLA hdA)
  have hmB := abs_le.mp (abs_integral_sub_le_of_abs_sub_le μ hLB hdB)
  have hA2 := neg_log_integral_two_sided μ hAm hA rfl
  have hB2 := neg_log_integral_two_sided μ hBm hB rfl
  have hvA := integral_sq_log_sub_le_of_oscillation μ hAm hA rfl hoA hoscA
  have hvB := integral_sq_log_sub_le_of_oscillation μ hBm hB rfl hoB hoscB
  have hc0 : 0 ≤ Real.exp (2 * k) / 2 := by positivity
  have hsA := mul_le_mul_of_nonneg_left hvA hc0
  have hsB := mul_le_mul_of_nonneg_left hvB hc0
  have hnn : 0 ≤ Real.exp (2 * k) / 2 *
      ((oscA * Real.exp k) ^ 2 + (oscB * Real.exp k) ^ 2) := by positivity
  have hlog : Real.log (A ω₀ * B ω₀) = Real.log (A ω₀) + Real.log (B ω₀) :=
    Real.log_mul (hApos ω₀).ne' (hBpos ω₀).ne'
  rw [hlog]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [hA2.1, hB2.1, hmA.1, hmA.2, hmB.1, hmB.2]
  · linarith [hA2.2, hB2.2, hmA.1, hmA.2, hmB.1, hmB.2]

end Abstract

/-! ## Section 2. The weight of a step at any fine weight -/

/-- **THE QUOTIENT OF A SET BETWEEN `exp (-K₁)` AND `exp K₁`.** If at every fine field the kernel
    at `V` lies between `exp (-K₁)` and `exp K₁` times the kernel at `V0`, the quotient of
    the set from `V0` to `V` lies between `exp (-K₁)` and `exp K₁` at every fine field. -/
theorem setKernelRatio_exp_bounds (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V V0 : Link4D Nc → G) {K₁ : ℝ}
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (U : Link4D Nf → G) :
    Real.exp (-K₁) ≤ setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 V U ∧
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 V U ≤ Real.exp K₁ := by
  have hkpos : ∀ (V' : Link4D Nc → G) (U' : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' := fun V' U' ↦
    stapledBlockKer_pos G hs a U' V'
  have hE2 : ∀ x : ℝ, Real.exp (2 * K₁) * x ^ 2 = Real.exp K₁ * x * (Real.exp K₁ * x) :=
    fun x ↦ by
      rw [two_mul, Real.exp_add]
      ring
  have hker : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V ≤
          Real.exp (2 * K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2 :=
    fun U' ↦ ⟨(hk U').1, (hk U').2, by
      rw [hE2]
      exact mul_le_mul (hk U').2 (hk U').2 (hkpos V U').le
        (mul_pos (Real.exp_pos K₁) (hkpos V0 U')).le⟩
  have h := setKernelRatio_bounds_of_kernel_bounds G hs a hW hWpos S V0 V V hker U
  exact ⟨h.1, h.2.1⟩

/-- **THE SECOND DIFFERENCE OF MINUS THE LOGARITHM OF THE WEIGHT OF A STEP LIES BETWEEN THE MEAN
    OVER THE OUTSIDES AND THAT MEAN LESS THE VARIANCES OF THE LOGARITHMS OF THE TWO QUOTIENTS.**
    A continuous positive fine weight `W`, a set `S` of fine links, three coarse fields with
    `exp (-K₁) ker (·, V0) ≤ ker (·, V) ≤ exp K₁ ker (·, V0)` at every fine field for
    `V = Vp` and `V = Vm`. With `Rp`, `Rm` the quotients of the set from `V0` to `Vp` and to
    `Vm` (functions of the fine links off `S`), `lp`, `lm` the means of their logarithms under
    the law of the fine field of the step at `V0`, and `Z` the weight of the step:

        ∫ -log (Rp Rm) - (exp (2 K₁) / 2) (∫ (log Rp - lp)² + ∫ (log Rm - lm)²)
          ≤ -log Z Vp - log Z Vm + 2 log Z V0 ≤ ∫ -log (Rp Rm). -/
theorem neg_log_stepStapledWeight_secondDifference_two_sided (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vp Vm V0 : Link4D Nc → G) {K₁ lp lm : ℝ}
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hlp : ∫ U, Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U)
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) = lp)
    (hlm : ∫ U, Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U)
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) = lm) :
    (∫ U, -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
            setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U)
          ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)) -
        Real.exp (2 * K₁) / 2 *
          ((∫ U, (Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U) - lp) ^ 2
              ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)) +
            ∫ U, (Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U) - lm) ^ 2
              ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)) ≤
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) ∧
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) ≤
        ∫ U, -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
            setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U)
          ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have h := neg_log_add_neg_log_two_sided (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)
    (measurable_setKernelRatio G hs a hW S V0 Vp) (measurable_setKernelRatio G hs a hW S V0 Vm)
    (fun U ↦ setKernelRatio_exp_bounds G hs a hW hWpos S Vp V0 hkp U)
    (fun U ↦ setKernelRatio_exp_bounds G hs a hW hWpos S Vm V0 hkm U) hlp hlm
  have hZ0 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have hZp := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vp
  have hZm := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vm
  rw [integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vp,
    integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vm,
    Real.log_div hZp.ne' hZ0.ne', Real.log_div hZm.ne' hZ0.ne'] at h
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- **THE SAME WITH THE VARIANCES TAKEN FROM OSCILLATIONS OF THE TWO QUOTIENTS.** If the quotient
    of the set from `V0` to `Vp` takes at any two fine fields values that differ by at most
    `oscp`, and the quotient from `V0` to `Vm` by at most `oscm`, then

        ∫ -log (Rp Rm) - (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²)
          ≤ -log Z Vp - log Z Vm + 2 log Z V0 ≤ ∫ -log (Rp Rm). -/
theorem neg_log_stepStapledWeight_secondDifference_two_sided_of_oscillation (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vp Vm V0 : Link4D Nc → G)
    {K₁ oscp oscm : ℝ} (hop : 0 ≤ oscp) (hom : 0 ≤ oscm)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hoscp : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U'| ≤ oscp)
    (hoscm : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U'| ≤ oscm) :
    (∫ U, -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
            setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U)
          ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)) -
        Real.exp (2 * K₁) / 2 *
          ((oscp * Real.exp K₁) ^ 2 + (oscm * Real.exp K₁) ^ 2) ≤
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) ∧
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) ≤
        ∫ U, -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
            setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U)
          ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have h := neg_log_stepStapledWeight_secondDifference_two_sided G hs a hW hWpos S Vp Vm V0
    hkp hkm rfl rfl
  have hvp := integral_sq_log_sub_le_of_oscillation
    (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) (measurable_setKernelRatio G hs a hW S V0 Vp)
    (fun U ↦ setKernelRatio_exp_bounds G hs a hW hWpos S Vp V0 hkp U) rfl hop hoscp
  have hvm := integral_sq_log_sub_le_of_oscillation
    (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0) (measurable_setKernelRatio G hs a hW S V0 Vm)
    (fun U ↦ setKernelRatio_exp_bounds G hs a hW hWpos S Vm V0 hkm U) rfl hom hoscm
  have hc0 : 0 ≤ Real.exp (2 * K₁) / 2 := by positivity
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hvp hvm) hc0
  constructor
  · linarith [h.1]
  · exact h.2

/-- **THE SECOND DIFFERENCE OF MINUS THE LOGARITHM OF THE WEIGHT OF A STEP IS THE VALUE AT ANY ONE
    OUTSIDE, WITHIN THE OSCILLATIONS OF THE TWO QUOTIENTS.** With the hypotheses of the statement
    before and any fine field `U₀`:

        |(-log Z Vp - log Z Vm + 2 log Z V0) - (-log (Rp U₀ Rm U₀))|
          ≤ (oscp + oscm) exp K₁ + (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²). -/
theorem abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_oscillation (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vp Vm V0 : Link4D Nc → G)
    {K₁ oscp oscm : ℝ} (hop : 0 ≤ oscp) (hom : 0 ≤ oscm)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hoscp : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U'| ≤ oscp)
    (hoscm : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U'| ≤ oscm)
    (U₀ : Link4D Nf → G) :
    |(-Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0)) -
        -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U₀ *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U₀)| ≤
      (oscp + oscm) * Real.exp K₁ +
        Real.exp (2 * K₁) / 2 *
          ((oscp * Real.exp K₁) ^ 2 + (oscm * Real.exp K₁) ^ 2) := by
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have h := abs_neg_log_add_neg_log_sub_le_of_oscillation (stepLaw G (Nf := Nf) (Nc := Nc) s a W V0)
    (measurable_setKernelRatio G hs a hW S V0 Vp) (measurable_setKernelRatio G hs a hW S V0 Vm)
    (fun U ↦ setKernelRatio_exp_bounds G hs a hW hWpos S Vp V0 hkp U)
    (fun U ↦ setKernelRatio_exp_bounds G hs a hW hWpos S Vm V0 hkm U)
    hop hom hoscp hoscm U₀
  have hZ0 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos V0
  have hZp := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vp
  have hZm := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs a hW hWpos Vm
  rw [integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vp,
    integral_stepLaw_setKernelRatio G hs a hW hWpos S V0 Vm,
    Real.log_div hZp.ne' hZ0.ne', Real.log_div hZm.ne' hZ0.ne'] at h
  have e : -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
        2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0) =
      -(Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vp) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0)) +
        -(Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W Vm) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V0)) := by
    ring
  rw [e]
  exact h

/-! ## Section 3. The weight of the first block level and the regions of the coarse lattice -/

/-- **THE STIFFNESS OF THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL IS THE MEAN OVER THE FINE FIELD
    OF THE STIFFNESS OF THE FREE ENERGY OF A REGION AT ITS OUTSIDE, UP TO THE OSCILLATIONS OF
    THE TWO QUOTIENTS OF THE PARTITION INTEGRALS OF THE REGION.** Wilson's weight at the coupling
    `β`, a region `Λ`, three coarse fields with the kernel at `Vp` and at `Vm` between
    `exp (-K₁)` and `exp K₁` times the kernel at `V0` at every fine field; the quotients
    `Z_Λ Vp / Z_Λ V0` and `Z_Λ Vm / Z_Λ V0` of the partition integrals of the region at the
    outsides of any two fine fields differ by at most `oscp` and `oscm`. With `Z` the weight
    of the first block level and the mean taken under the law of the fine field of the step
    at `V0`:

        ∫ regFreeSecondDiff - (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²)
          ≤ -log Z Vp - log Z Vm + 2 log Z V0 ≤ ∫ regFreeSecondDiff. -/
theorem neg_log_firstBlockWeight_secondDifference_two_sided (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vp Vm V0 : Link4D Nc → G)
    {K₁ oscp oscm : ℝ} (hop : 0 ≤ oscp) (hom : 0 ≤ oscm)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hoscp : ∀ U U' : Link4D Nf → G,
      |regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) -
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U') /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U')| ≤ oscp)
    (hoscm : ∀ U U' : Link4D Nf → G,
      |regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) -
        regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U') /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U')| ≤ oscm) :
    (∫ U, regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U)
          ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0)) -
        Real.exp (2 * K₁) / 2 *
          ((oscp * Real.exp K₁) ^ 2 + (oscm * Real.exp K₁) ^ 2) ≤
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vp) +
          -Real.log
            (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vm) -
          2 * -Real.log
            (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) ∧
      -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vp) +
          -Real.log
            (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vm) -
          2 * -Real.log
            (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) ≤
        ∫ U, regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U)
          ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) := by
  have eA : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U =
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) := fun U ↦
    setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U
  have eB : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U =
        regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) := fun U ↦
    setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vm U
  have hoscp' : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U'| ≤ oscp := fun U U' ↦ by
    rw [eA U, eA U']
    exact hoscp U U'
  have hoscm' : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U'| ≤ oscm := fun U U' ↦ by
    rw [eB U, eB U']
    exact hoscm U U'
  have h := neg_log_stepStapledWeight_secondDifference_two_sided_of_oscillation G hs a
    (continuous_wilsonBoltzmann4D G (N := Nf) hs β) (fun U ↦ wilsonBoltzmann4D_pos s β U)
    (regNonTreeLinkSet hNf Λ) Vp Vm V0 hop hom hkp hkm hoscp' hoscm'
  have hpt : ∀ U : Link4D Nf → G,
      -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
            (regNonTreeLinkSet hNf Λ) V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
            (regNonTreeLinkSet hNf Λ) V0 Vm U) =
        regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U) := fun U ↦
    neg_log_eq_of_eq_exp_neg
      (setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj a β Vp Vm V0 U)
  have hint : ∫ U, -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) s a
            (wilsonBoltzmann4D s β) (regNonTreeLinkSet hNf Λ) V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
            (regNonTreeLinkSet hNf Λ) V0 Vm U)
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) =
      ∫ U, regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U)
        ∂(stepLaw G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hint] at h
  exact h

/-- **THE STIFFNESS OF THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL IS THE STIFFNESS OF THE FREE ENERGY
    OF A REGION AT ANY ONE OUTSIDE, WITHIN THE OSCILLATIONS OF THE TWO QUOTIENTS.** With the
    hypotheses of the statement before and any fine field `U₀`:

        |(-log Z Vp - log Z Vm + 2 log Z V0) - regFreeSecondDiff at the outside of U₀|
          ≤ (oscp + oscm) exp K₁ + (exp (2 K₁) / 2) ((oscp exp K₁)² + (oscm exp K₁)²). -/
theorem abs_neg_log_firstBlockWeight_secondDifference_sub_le (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vp Vm V0 : Link4D Nc → G)
    {K₁ oscp oscm : ℝ} (hop : 0 ≤ oscp) (hom : 0 ≤ oscm)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm ≤
          Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0)
    (hoscp : ∀ U U' : Link4D Nf → G,
      |regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) -
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U') /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U')| ≤ oscp)
    (hoscm : ∀ U U' : Link4D Nf → G,
      |regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) -
        regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U') /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U')| ≤ oscm)
    (U₀ : Link4D Nf → G) :
    |(-Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vp) +
          -Real.log
            (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) Vm) -
          2 * -Real.log
            (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) V0)) -
        regFreeSecondDiff G hNf Λ s a β Vm V0 Vp (regOutProj hNf Λ U₀)| ≤
      (oscp + oscm) * Real.exp K₁ +
        Real.exp (2 * K₁) / 2 *
          ((oscp * Real.exp K₁) ^ 2 + (oscm * Real.exp K₁) ^ 2) := by
  have eA : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U =
        regTreeGaugePartition G hNf Λ s a β Vp (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) := fun U ↦
    setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vp U
  have eB : ∀ U : Link4D Nf → G,
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U =
        regTreeGaugePartition G hNf Λ s a β Vm (regOutProj hNf Λ U) /
          regTreeGaugePartition G hNf Λ s a β V0 (regOutProj hNf Λ U) := fun U ↦
    setKernelRatio_wilson_regNonTree_eq G hNf Λ hs hs_conj a β V0 Vm U
  have hoscp' : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vp U'| ≤ oscp := fun U U' ↦ by
    rw [eA U, eA U']
    exact hoscp U U'
  have hoscm' : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
          (regNonTreeLinkSet hNf Λ) V0 Vm U'| ≤ oscm := fun U U' ↦ by
    rw [eB U, eB U']
    exact hoscm U U'
  have h := abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_oscillation G hs a
    (continuous_wilsonBoltzmann4D G (N := Nf) hs β) (fun U ↦ wilsonBoltzmann4D_pos s β U)
    (regNonTreeLinkSet hNf Λ) Vp Vm V0 hop hom hkp hkm hoscp' hoscm' U₀
  rw [neg_log_eq_of_eq_exp_neg
    (setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj a β Vp Vm V0 U₀)] at h
  exact h

end

end Aperanton.SecondDifferenceOfAStepWeightFromBothSidesByTheMeanOverTheOutsides4D
