/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D
import Aperanton.SecondDifferenceOfAStepWeightFromBothSidesByTheMeanOverTheOutsides4D
/-!
# The stiffness of the weight of the first block level at any one outside, with an error of
the second order in the move

Namespace
`Aperanton.StiffnessOfTheFirstBlockWeightAtAnyOneOutsideWithAnErrorOfTheSecondOrder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`Relative`, `likelihood`, `likelihood_pos`, `likelihood_continuous`, `likelihood_reads` (root
1704); `abs_setKernelRatio_sub_le_of_relative`,
`setKernelRatio_wilson_eq_stepSetCondExpect_likelihood` (root 2618); `setKernelRatio`,
`measurable_setKernelRatio`, `stepLaw`, `stepLaw_isProbabilityMeasure`,
`integral_stepLaw_setKernelRatio`, `stepSetCondExpectW_mono`, `stepSetCondExpectW_const`,
`stepSetCondExpectW_const_mul`, `stepSetCondExpectW_add` (root 2604);
`setKernelRatio_wilson_regNonTree_mul_eq` (root 2613); `abs_log_sub_log_le_of_oscillation`,
`sq_le_sq_of_abs_le`, `integrable_log_of_exp_bounds`, `neg_log_integral_two_sided`,
`integral_sq_log_sub_le_of_oscillation`, `abs_integral_sub_le_of_abs_sub_le`,
`setKernelRatio_exp_bounds`, `neg_log_eq_of_eq_exp_neg` (root 2662);
`stapledBlockKer_rightMove_bounds` (root 2392); `abs_stapledLinkAct_pair_right_le` (root
1036); `stapledBlockKer_eq_mul_exp_sum_at` (root 1205); `kernel_sums_of_chart_triple` (root
2403); `regChart_three_fields_chart` (root 2377); `stepSetCondExpect_const`,
`stepSetCondExpect_add`, `abs_stepSetCondExpect_le` (root 914); `stepSetCondExpect_sub` (root
1469); `regFreeSecondDiff` (root 2253); `regNonTreeLinkSet`, `regOutProj` (root 898);
`stepStapledWeight` (root 491); `stapledBlockKer`, `stapledLinkAct` (root 469).

## What it proves

`Z V` is the weight of the first block level at the coarse field `V` (the weight of one block
step at Wilson's weight); `Rp`, `Rm` are the quotients of a set of fine links from `V0` to
`Vp` and to `Vm` (root 2604), functions of the fine links off the set; `K₁` bounds the
logarithm of the quotient of the kernel at `Vp`, `Vm` by the kernel at `V0`, `K` half the
logarithm of the quotient of the product of the kernels at `Vp`, `Vm` by the square of the
kernel at `V0`.

1. `two_mul_le_scaled_add`, `sq_le_mul_of_forall_scaled_add_ge`: for positive `x`, `y` with
   `c² ≤ x y`: `2 c ≤ lam x + lam⁻¹ y` at every `lam > 0`; and if `2 c ≤ lam A + lam⁻¹ B` at
   every `lam > 0` with `A > 0`, `c > 0`, then `c² ≤ A B`.
2. `abs_mul_sub_mul_le_of_add_of_sub`: THE PRODUCTS OF TWO PAIRS FROM THEIR SUMS AND THEIR
   DIFFERENCES. If the sums of two pairs of numbers differ by at most `sS` and their
   differences by at most `sD`, the sums are at most `2 M` and the differences at most `dM`
   in absolute value, the products of the pairs differ by at most `sS M + sD dM / 2`.
3. `add_bounds_of_mul_bounds`: positive `kp`, `km`, each between `exp (-K₁) k0` and
   `exp K₁ k0`, with product between `exp (-2 K) k0²` and `exp (2 K) k0²`, `0 ≤ K`: their sum
   lies between `2 exp (-K) k0` and `(2 exp K + (exp K₁ - exp (-K₁))² / 4) k0`.
4. `abs_neg_log_add_neg_log_sub_le_of_product_oscillation`: under a probability measure, for
   measurable `A`, `B` between `exp (-k)` and `exp k` with oscillations `oscA`, `oscB`, whose
   product is at least `exp (-c)` and has the oscillation `oscP`, and every point `ω₀`:

       |(-log ∫ A - log ∫ B) - (-log (A ω₀ B ω₀))|
         ≤ oscP exp c + (exp (2 k) / 2) ((oscA exp k)² + (oscB exp k)²).

5. `exp_neg_mul_sq_le_stapledBlockKer_rightMove_mul`, `stapledBlockKer_triple_mul_ge`,
   `stapledBlockKer_regChart_triple_mul_ge`: THE PRODUCT OF THE KERNELS FROM BELOW. Along a
   right move and its inverse the product of the kernels is at least `exp (-K2)` times the
   square of the kernel at the middle field, `K2` a bound of the sum of
   `|a| ‖1‖ ‖ρ (w ℓ) - 1‖²`; at three coarse fields at least `exp (-(K2 + K₃))` times it; at
   the three fields of a chart triple of a region at least `exp (-2 K)` times it, for
   `K ≥ (3/2) |a1| ‖1‖` times the squared distance of the two points.
6. `exp_neg_le_setKernelRatio_mul`: AT EVERY OUTSIDE THE PRODUCT OF THE TWO QUOTIENTS OF A SET IS
   AT LEAST `exp (-2 K)`, at any continuous positive fine weight and any set of fine links,
   when the product of the kernels at `Vp`, `Vm` is at least `exp (-2 K)` times the square of
   the kernel at `V0` at every fine field.
7. `relOsc J K₁ = 8 (1/2)^J (exp K₁ - exp (-K₁))`,
   `relProdOsc J K₁ c0 cS = 8 (1/2)^J ((cS - c0) exp K₁ + (exp K₁ - exp (-K₁))²)`, with
   `relOsc_nonneg`, `relProdOsc_nonneg`.
   `abs_setKernelRatio_add_sub_le_of_relative`: under the relative form of root 1704 at `V0`,
   with the sum of the kernels at `Vp`, `Vm` between `c0` and `cS` times the kernel at `V0`:
   the values of `Rp + Rm` at any two outsides differ by at most `8 (1/2)^J (cS - c0)`.
   `abs_setKernelRatio_sub_sub_le_of_relative`: the values of `Rp - Rm` at any two outsides
   differ by at most `8 (1/2)^J (2 (exp K₁ - exp (-K₁)))`.
   `abs_setKernelRatio_mul_sub_le_of_relative`: THE VALUES OF THE PRODUCT `Rp Rm` AT ANY TWO
   OUTSIDES DIFFER BY AT MOST `relProdOsc J K₁ c0 cS`.
8. `abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_relative`: for every set that
   holds the non-tree links of the ball of the relative form and every fine field `U₀`:

       |(-log Z Vp - log Z Vm + 2 log Z V0) - (-log (Rp U₀ Rm U₀))|
         ≤ relProdOsc J K₁ c0 cS exp (2 K) + exp (2 K₁) (relOsc J K₁ exp K₁)².

9. `abs_neg_log_firstBlockWeight_secondDifference_sub_le_of_relative`: THE STIFFNESS OF THE
   WHOLE WEIGHT OF THE FIRST BLOCK LEVEL IS THE STIFFNESS OF THE FREE ENERGY OF A REGION AT ANY
   ONE OUTSIDE, WITH AN ERROR OF THE SECOND ORDER IN THE MOVE: for a region whose non-tree links
   hold those of the ball, and every fine field `U₀`:

       |(-log Z Vp - log Z Vm + 2 log Z V0) - regFreeSecondDiff at the outside of U₀|
         ≤ relProdOsc J K₁ c0 cS exp (2 K) + exp (2 K₁) (relOsc J K₁ exp K₁)².

   `abs_regFreeSecondDiff_sub_le_of_relative`: the second differences of the free energy of
   the region at the outsides of any two fine fields differ by at most
   `relProdOsc J K₁ c0 cS exp (2 K)`.

## The row

On file before this module, each read with its proof on 2026-12-25 (the reading page
`proofplan_1219/vf/READING_1225.md`, section 26). Root 2662 holds statement 9 with the
oscillations of the two quotients `Rp`, `Rm` in the place of the oscillation of their
product: a bound `(oscp + oscm) exp K₁` of the FIRST order in the move, since each quotient
moves at the first order. Root 2618 holds the oscillation of one quotient under the relative
form, `8 (1/2)^J (exp K₁ - exp (-K₁))`, by applying the form to the quotient of the kernel
less its floor. Root 1704's form bounds the oscillation of the mean of a set of ANY bounded
measurable function with no negative value that reads the links near the centre, by
`8 (1/2)^J` times the mean itself. Roots 2392 and 2617 hold the product of the kernels at
`Vp`, `Vm` from above, `exp (2 K)` times the square of the kernel at `V0`; root 1036 holds
the pair bound of a link action as an absolute value. Here the form of root 1704 is applied
to the sum of the two quotients of the kernel less its floor, which is of the second order
in the move, and to their difference; the product `Rp Rm = ((Rp + Rm)² - (Rp - Rm)²) / 4`
then moves over the outsides at the second order.

## The constants at the values the hypotheses force

With the sum bounds of statement 3 (`c0 = 2 exp (-K)`,
`cS = 2 exp K + (exp K₁ - exp (-K₁))² / 4`), `K ≤ 1/8` and `K₁ ≤ 1/2`:
`relProdOsc J K₁ c0 cS exp (2 K) ≤ (1/2)^J (68 K + 64 K₁²)` and
`exp (2 K₁) (relOsc J K₁ exp K₁)² ≤ 2055 (1/4)^J K₁²` (the script `om_numbers.cjs`, floating
point). At a chart triple of a region with the squared distance `S` of its two points, `n`
links and `k = |a β| ‖1‖`: `K ≤ (3/2) k S` and `K₁² ≤ k² n S` (roots 2617, 2645), so the
bound of statement 9 is at most `((1/2)^J (102 k + 64 k² n) + 2055 (1/4)^J k² n) S`: a
multiple of `S`, as a second difference is. AGAINST THE QUANTITY IT STANDS BESIDE, a stiffness
`κ S`: the bound is at most `η κ S` once `(1/2)^J (102 k + 64 k² n + 2055 k² n) ≤ η κ`, that
is `J ≥ log₂ (2221 k² n / (η κ))` for `k ≥ 1`, `n ≥ 1`. The bound of root 2662 at one outside is
`55 (1/2)^J K₁`, of the first order.

## The controls

`Vp = Vm = V0`: `K₁ = 0`, `K = 0`, `c0 = cS = 2`, `relOsc = 0`, `relProdOsc = 0`, both
quotients are one and statements 8 and 9 read `0 ≤ 0`. Statement 3 at `kp = km = k0`,
`K₁ = K = 0`: `2 k0 ≤ 2 k0 ≤ 2 k0`. Statement 1 at `x = y = c`, `lam = 1`: `2 c ≤ 2 c`.
Statement 2 at the pairs `(2, 1)` and `(1, 1)`: `sS = 1`, `sD = 1`, `M = 3/2`, `dM = 1`, the
bound `2` against the difference `1` of the products. Statement 6 at kernels with
`kp km = k0²` at every fine field (`K = 0`): the product of two means of reciprocal positive
functions is at least one.

## The field it works towards

The stiffness of the whole weight of the first block level with its leading coefficient (the
plan page of the wall, sections 24.71, 24.74, 24.75): root 2654 holds, for SU(2) along a
curve of exact frames, the second difference of the free energy of a region at one outside
within a number that holds no dial of the dial times the classical stiffness less the peaks.
Statement 9 carries it from ONE outside to the weight of the first block level at every pair
of the chart box, near pairs included, since its error is a multiple of the squared distance
of the pair: one fine field with a clean collar and a small share off the chart serves (root
2627 gives such fields; root 2667 carries the share to the three frames). For the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1), (d2) of
the rung theorem, the plan of the seven statements, section 3), the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`two_mul_le_scaled_add`; `sq_le_mul_of_forall_scaled_add_ge`;
`abs_mul_sub_mul_le_of_add_of_sub`; `add_bounds_of_mul_bounds`;
`abs_neg_log_add_neg_log_sub_le_of_product_oscillation`;
`exp_neg_mul_sq_le_stapledBlockKer_rightMove_mul`; `stapledBlockKer_triple_mul_ge`;
`stapledBlockKer_regChart_triple_mul_ge`; `exp_neg_le_setKernelRatio_mul`; `relOsc`;
`relProdOsc`; `relOsc_nonneg`; `relProdOsc_nonneg`;
`abs_setKernelRatio_add_sub_le_of_relative`; `abs_setKernelRatio_sub_sub_le_of_relative`;
`abs_setKernelRatio_mul_sub_le_of_relative`;
`abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_relative`;
`abs_neg_log_firstBlockWeight_secondDifference_sub_le_of_relative`;
`abs_regFreeSecondDiff_sub_le_of_relative`.

## The domain of the statements

Statements 1 to 3: real numbers. Statement 4: every probability measure. Statement 5: every
compact group with a continuous unitary representation, every sharpness and pair of lattices
(its third part: a compact connected simple Lie group in the frame of the library, `N1 = 2
N2`). Statement 6: every compact second countable Hausdorff group with its Haar probability,
every continuous plaquette function, every continuous positive fine weight, every set of fine
links. Statements 7 to 9: every compact connected simple Lie group in the frame of the
library, lattices with `Nf = 2 Nc`, Wilson's weight at the coupling `β` with the sharpness
`a β`, every centre `z` and radii `I`, `R`, every `J`.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessOfTheFirstBlockWeightAtAnyOneOutsideWithAnErrorOfTheSecondOrder4D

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
open Aperanton.RangeOfTheRegionalQuotientFromRelativeMixingAndTheChartMidpointOfTheFirstLevel4D

noncomputable section

open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet regOutProj
  regTreeGaugePartition)
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
  (regFreeSecondDiff)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (stepSetCondExpect)
open Aperanton.OneRungNestedSetsClassTower4D (stepSetCondExpect_const stepSetCondExpect_add
  abs_stepSetCondExpect_le)
open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D
  (stepSetCondExpect_sub)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D (concentricBlockBall4D)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative likelihood
  likelihood_pos likelihood_continuous likelihood_reads)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
open Aperanton.MidpointOfTheChartPotentialOfTheSecondStepAtTheWholeWeightOfTheFirstBlockLevel4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (regChartHalfDiff)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open Aperanton.SecondDifferenceOfAStepWeightFromBothSidesByTheMeanOverTheOutsides4D
open Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D
  (kernel_sums_of_chart_triple)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChart_three_fields_chart)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D
  (stapledBlockKer_rightMove_bounds)
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
  (abs_stapledLinkAct_pair_right_le)
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
  (stapledBlockKer_eq_mul_exp_sum_at)

/-! ## Section 1. Two positive numbers from their product, their sum and their difference -/

/-- For positive `x`, `y` with `c² ≤ x y` and every `lam > 0`: `2 c ≤ lam x + lam⁻¹ y`. -/
theorem two_mul_le_scaled_add {x y c lam : ℝ} (hx : 0 < x) (hy : 0 < y) (hlam : 0 < lam)
    (hxy : c ^ 2 ≤ x * y) : 2 * c ≤ lam * x + lam⁻¹ * y := by
  have h0 : 0 ≤ lam * x + lam⁻¹ * y :=
    add_nonneg (mul_nonneg hlam.le hx.le) (mul_nonneg (inv_nonneg.mpr hlam.le) hy.le)
  have e : (lam * x + lam⁻¹ * y) ^ 2 =
      (lam * x - lam⁻¹ * y) ^ 2 + 4 * (x * y) * (lam * lam⁻¹) := by ring
  have h1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  have h2 : (2 * c) ^ 2 ≤ (lam * x + lam⁻¹ * y) ^ 2 := by
    have h3 := sq_nonneg (lam * x - lam⁻¹ * y)
    have e2 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
    rw [e, h1, mul_one, e2]
    linarith only [h3, hxy]
  exact (abs_le_of_sq_le_sq' h2 h0).2

/-- If `2 c ≤ lam A + lam⁻¹ B` for every `lam > 0`, with `A > 0` and `c > 0`: `c² ≤ A B`. -/
theorem sq_le_mul_of_forall_scaled_add_ge {A B c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (h : ∀ lam : ℝ, 0 < lam → 2 * c ≤ lam * A + lam⁻¹ * B) : c ^ 2 ≤ A * B := by
  have h1 := h (c / A) (div_pos hc hA)
  have e1 : c / A * A = c := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hA.ne', mul_one]
  have e2 : (c / A)⁻¹ * B = A * B / c := by
    rw [inv_div]
    ring
  rw [e1, e2] at h1
  have h2 : c ≤ A * B / c := by linarith only [h1]
  rw [le_div_iff₀ hc] at h2
  rw [sq]
  exact h2

/-- **THE PRODUCTS OF TWO PAIRS FROM THEIR SUMS AND THEIR DIFFERENCES.** If the sums of two
    pairs of numbers differ by at most `sS` and their differences by at most `sD`, the sums
    are at most `2 M` and the differences at most `dM` in absolute value, then the products
    of the pairs differ by at most `sS M + sD dM / 2`. -/
theorem abs_mul_sub_mul_le_of_add_of_sub {A B A' B' sS sD M dM : ℝ}
    (hS : |A + B - (A' + B')| ≤ sS) (hD : |A - B - (A' - B')| ≤ sD)
    (hM : |A + B| ≤ 2 * M) (hM' : |A' + B'| ≤ 2 * M)
    (hd : |A - B| ≤ dM) (hd' : |A' - B'| ≤ dM) :
    |A * B - A' * B'| ≤ sS * M + sD * dM / 2 := by
  have e : A * B - A' * B' = ((A + B - (A' + B')) * (A + B + (A' + B')) -
      (A - B - (A' - B')) * (A - B + (A' - B'))) / 4 := by ring
  have hS0 : 0 ≤ sS := (abs_nonneg _).trans hS
  have hD0 : 0 ≤ sD := (abs_nonneg _).trans hD
  have h1 : |(A + B - (A' + B')) * (A + B + (A' + B'))| ≤ sS * (4 * M) := by
    rw [abs_mul]
    have h3 : |A + B + (A' + B')| ≤ 4 * M := by
      have h4 := abs_add_le (A + B) (A' + B')
      linarith only [h4, hM, hM']
    exact mul_le_mul hS h3 (abs_nonneg _) hS0
  have h2 : |(A - B - (A' - B')) * (A - B + (A' - B'))| ≤ sD * (2 * dM) := by
    rw [abs_mul]
    have h3 : |A - B + (A' - B')| ≤ 2 * dM := by
      have h4 := abs_add_le (A - B) (A' - B')
      linarith only [h4, hd, hd']
    exact mul_le_mul hD h3 (abs_nonneg _) hD0
  have h5 : |(A + B - (A' + B')) * (A + B + (A' + B')) -
      (A - B - (A' - B')) * (A - B + (A' - B'))| ≤ sS * (4 * M) + sD * (2 * dM) := by
    have h6 := abs_sub ((A + B - (A' + B')) * (A + B + (A' + B')))
      ((A - B - (A' - B')) * (A - B + (A' - B')))
    linarith only [h6, h1, h2]
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith only [h5]

/-- **THE SUM OF TWO NUMBERS FROM THEIR PRODUCT.** Positive numbers `kp`, `km`, each between
    `exp (-K₁) k0` and `exp K₁ k0`, with product between `exp (-2 K) k0²` and `exp (2 K) k0²`,
    `0 ≤ K`: their sum lies between `2 exp (-K) k0` and
    `(2 exp K + (exp K₁ - exp (-K₁))² / 4) k0`. -/
theorem add_bounds_of_mul_bounds {k0 kp km K₁ K : ℝ} (hk0 : 0 < k0) (hK : 0 ≤ K)
    (hp : Real.exp (-K₁) * k0 ≤ kp ∧ kp ≤ Real.exp K₁ * k0)
    (hm : Real.exp (-K₁) * k0 ≤ km ∧ km ≤ Real.exp K₁ * k0)
    (hlo : Real.exp (-(2 * K)) * k0 ^ 2 ≤ kp * km)
    (hhi : kp * km ≤ Real.exp (2 * K) * k0 ^ 2) :
    2 * Real.exp (-K) * k0 ≤ kp + km ∧
      kp + km ≤ (2 * Real.exp K + (Real.exp K₁ - Real.exp (-K₁)) ^ 2 / 4) * k0 := by
  have hkp : 0 < kp := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hk0) hp.1
  have hkm : 0 < km := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hk0) hm.1
  have hsum0 : 0 ≤ kp + km := (add_pos hkp hkm).le
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp K₁ - Real.exp (-K₁) := ⟨_, rfl⟩
  rw [← ht]
  have a1 : (kp + km) ^ 2 = (kp - km) ^ 2 + 4 * (kp * km) := by ring
  refine ⟨?_, ?_⟩
  · have e1 : (2 * Real.exp (-K) * k0) ^ 2 = 4 * (Real.exp (-(2 * K)) * k0 ^ 2) := by
      have e0 : -(2 * K) = -K + -K := by ring
      rw [e0, Real.exp_add]
      ring
    have h1 : (2 * Real.exp (-K) * k0) ^ 2 ≤ (kp + km) ^ 2 := by
      have h3 := sq_nonneg (kp - km)
      rw [e1, a1]
      linarith only [h3, hlo]
    exact (abs_le_of_sq_le_sq' h1 hsum0).2
  · have hE1 : 1 ≤ Real.exp K := Real.one_le_exp hK
    have e2 : Real.exp (2 * K) = Real.exp K ^ 2 := by
      rw [two_mul, Real.exp_add]
      ring
    rw [e2] at hhi
    have hd : |kp - km| ≤ t * k0 := by
      rw [ht]
      exact abs_le.mpr ⟨by linarith only [hp.1, hm.2], by linarith only [hp.2, hm.1]⟩
    have hd2 := sq_le_sq_of_abs_le hd
    have a2 : ((2 * Real.exp K + t ^ 2 / 4) * k0) ^ 2 =
        (t * k0) ^ 2 + 4 * (Real.exp K ^ 2 * k0 ^ 2) +
          (Real.exp K - 1) * t ^ 2 * k0 ^ 2 + t ^ 4 / 16 * k0 ^ 2 := by ring
    have a3 : 0 ≤ (Real.exp K - 1) * t ^ 2 * k0 ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hE1) (sq_nonneg t)) (sq_nonneg k0)
    have a4 : 0 ≤ t ^ 4 / 16 * k0 ^ 2 := by positivity
    have h2 : (kp + km) ^ 2 ≤ ((2 * Real.exp K + t ^ 2 / 4) * k0) ^ 2 := by
      rw [a1, a2]
      linarith only [hd2, hhi, a3, a4]
    have hr0 : 0 ≤ (2 * Real.exp K + t ^ 2 / 4) * k0 :=
      mul_nonneg (by positivity) hk0.le
    exact (abs_le_of_sq_le_sq' h2 hr0).2

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **THE TWO LOGARITHMS AGAINST THE VALUES AT ONE POINT, FROM THE OSCILLATION OF THE PRODUCT.**
    For measurable `A`, `B` with values between `exp (-k)` and `exp k`, whose values at any
    two points differ by at most `oscA`, `oscB`, whose product is at least `exp (-c)` and
    differs at any two points by at most `oscP`, and every point `ω₀`:

        |(-log ∫ A - log ∫ B) - (-log (A ω₀ B ω₀))|
          ≤ oscP exp c + (exp (2 k) / 2) ((oscA exp k)² + (oscB exp k)²). -/
theorem abs_neg_log_add_neg_log_sub_le_of_product_oscillation {A B : Ω → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) {k c oscA oscB oscP : ℝ}
    (hA : ∀ ω, Real.exp (-k) ≤ A ω ∧ A ω ≤ Real.exp k)
    (hB : ∀ ω, Real.exp (-k) ≤ B ω ∧ B ω ≤ Real.exp k)
    (hoA : 0 ≤ oscA) (hoB : 0 ≤ oscB) (hoP : 0 ≤ oscP)
    (hoscA : ∀ ω ω', |A ω - A ω'| ≤ oscA) (hoscB : ∀ ω ω', |B ω - B ω'| ≤ oscB)
    (hfloor : ∀ ω, Real.exp (-c) ≤ A ω * B ω)
    (hoscP : ∀ ω ω', |A ω * B ω - A ω' * B ω'| ≤ oscP) (ω₀ : Ω) :
    |(-Real.log (∫ ω, A ω ∂μ) + -Real.log (∫ ω, B ω ∂μ)) - -Real.log (A ω₀ * B ω₀)| ≤
      oscP * Real.exp c +
        Real.exp (2 * k) / 2 * ((oscA * Real.exp k) ^ 2 + (oscB * Real.exp k) ^ 2) := by
  have hApos : ∀ ω, 0 < A ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hA ω).1
  have hBpos : ∀ ω, 0 < B ω := fun ω ↦ lt_of_lt_of_le (Real.exp_pos _) (hB ω).1
  have hLA := integrable_log_of_exp_bounds μ hAm hA
  have hLB := integrable_log_of_exp_bounds μ hBm hB
  have hLs : Integrable (fun ω ↦ Real.log (A ω) + Real.log (B ω)) μ := hLA.add hLB
  have hP : ∀ ω, |Real.log (A ω * B ω) - Real.log (A ω₀ * B ω₀)| ≤ oscP * Real.exp c :=
    fun ω ↦ abs_log_sub_log_le_of_oscillation (A := fun ω' ↦ A ω' * B ω') hfloor hoP hoscP ω ω₀
  have hd : ∀ ω, |Real.log (A ω) + Real.log (B ω) -
      (Real.log (A ω₀) + Real.log (B ω₀))| ≤ oscP * Real.exp c := fun ω ↦ by
    have h := hP ω
    rw [Real.log_mul (hApos ω).ne' (hBpos ω).ne',
      Real.log_mul (hApos ω₀).ne' (hBpos ω₀).ne'] at h
    exact h
  have hm := abs_le.mp (abs_integral_sub_le_of_abs_sub_le μ hLs hd)
  have hadd : ∫ ω, (Real.log (A ω) + Real.log (B ω)) ∂μ =
      (∫ ω, Real.log (A ω) ∂μ) + ∫ ω, Real.log (B ω) ∂μ := integral_add hLA hLB
  rw [hadd] at hm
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
  · linarith [hA2.1, hB2.1, hm.1, hm.2]
  · linarith [hA2.2, hB2.2, hm.1, hm.2]

end Abstract

/-! ## Section 2. The product of the kernels at three coarse fields from below -/

/-- **THE PRODUCT OF THE BLOCK KERNELS ALONG A RIGHT MOVE AND ITS INVERSE, FROM BELOW.** For the
    coarse fields `V w`, `V w⁻¹` (link by link) and a bound `K2` of the sum of
    `|a| ‖1‖ ‖ρ (w ℓ) - 1‖²`: at every fine field the product of the kernels at `V w` and
    `V w⁻¹` is at least `exp (-K2)` times the square of the kernel at `V`. -/
theorem exp_neg_mul_sq_le_stapledBlockKer_rightMove_mul {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (U : Link4D Nf → G)
    (V w : Link4D Nc → G) {K2 : ℝ}
    (hK2 : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ (w ℓ) - 1) ^ 2) ≤ K2) :
    Real.exp (-K2) * stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ^ 2 ≤
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (fun ℓ ↦ V ℓ * w ℓ) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
          (fun ℓ ↦ V ℓ * (w ℓ)⁻¹) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have ep : stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (fun ℓ ↦ V ℓ * w ℓ) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
        Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) :=
    stapledBlockKer_eq_mul_exp_sum_at G hs a U V (fun ℓ ↦ V ℓ * w ℓ)
  have em : stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
        (fun ℓ ↦ V ℓ * (w ℓ)⁻¹) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
        Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) :=
    stapledBlockKer_eq_mul_exp_sum_at G hs a U V (fun ℓ ↦ V ℓ * (w ℓ)⁻¹)
  have hsum : -K2 ≤
      (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) +
        (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ ℓ : Link4D Nc, -(|a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          frobNorm (R.ρ (w ℓ) - 1) ^ 2))) ≤
        ∑ ℓ : Link4D Nc, ((stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ)) +
          (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) :=
      Finset.sum_le_sum fun ℓ _ ↦ by
        have h := abs_stapledLinkAct_pair_right_le R a U ℓ (V ℓ) (w ℓ)
        have h2 := (abs_le.mp h).2
        linarith only [h2]
    rw [Finset.sum_neg_distrib] at h1
    linarith only [h1, hK2]
  rw [ep, em]
  have e : stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
        Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V *
        Real.exp (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ)))) =
      Real.exp ((∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * w ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ))) +
        (∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (w ℓ)⁻¹) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ)))) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ^ 2 := by
    rw [Real.exp_add]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) (sq_nonneg _)

/-- **THE PRODUCT OF THE BLOCK KERNELS AT THREE COARSE FIELDS, FROM BELOW.** For coarse fields
    `V0`, `Vp`, `Vm`, a bound `K2` of the sum of `|a| ‖1‖ ‖ρ (V0⁻¹ Vp) - 1‖²` and a bound `K₃`
    of the sum of `|a| ‖1‖ ‖ρ (V0⁻¹ Vp V0⁻¹ Vm) - 1‖` over the coarse links: at every fine
    field the product of the kernels at `Vp` and `Vm` is at least `exp (-(K2 + K₃))` times
    the square of the kernel at `V0`. -/
theorem stapledBlockKer_triple_mul_ge {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (U : Link4D Nf → G)
    (V0 Vp Vm : Link4D Nc → G) {K2 K₃ : ℝ}
    (hK2 : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1) ^ 2) ≤ K2)
    (hK₃ : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ ((V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ)) - 1)) ≤ K₃) :
    Real.exp (-(K2 + K₃)) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ^ 2 ≤
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U Vp *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U Vm := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hp : (fun ℓ : Link4D Nc ↦ V0 ℓ * ((V0 ℓ)⁻¹ * Vp ℓ)) = Vp :=
    funext fun ℓ ↦ mul_inv_cancel_left _ _
  have h1 := exp_neg_mul_sq_le_stapledBlockKer_rightMove_mul R a U V0
    (fun ℓ ↦ (V0 ℓ)⁻¹ * Vp ℓ) hK2
  rw [hp] at h1
  have hm : (fun ℓ : Link4D Nc ↦ V0 ℓ * ((V0 ℓ)⁻¹ * Vp ℓ)⁻¹ *
      ((V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ))) = Vm :=
    funext fun ℓ ↦ by rw [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  have h2 := (stapledBlockKer_rightMove_bounds R a U (fun ℓ ↦ V0 ℓ * ((V0 ℓ)⁻¹ * Vp ℓ)⁻¹)
    (fun ℓ ↦ (V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ)) hK₃ (le_refl _)).1
  rw [hm] at h2
  have hk0 := stapledBlockKer_pos G (Nf := Nf) (Nc := Nc) hs a U Vp
  have h3 := mul_le_mul_of_nonneg_left h2 hk0.le
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-K₃)).le
  have e : Real.exp (-(K2 + K₃)) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ^ 2 =
      Real.exp (-K₃) * (Real.exp (-K2) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ^ 2) := by
    rw [neg_add, Real.exp_add]
    ring
  rw [e]
  linarith only [h3, h4]

/-- **THE PRODUCT OF THE BLOCK KERNELS AT A CHART TRIPLE OF A REGION, FROM BELOW.** Three coarse
    fields of the first step whose carrier values are the fields of the chart of a region
    `Λ2` of the second block lattice at `y`, `y'` and at their midpoint, the points in the
    box of the radius `r2` with `2 √m r2 ≤ 1/4`: for `K` at least `(3/2) |a1| ‖1‖` times the
    squared distance of the points, at every fine field the product of the kernels at `y`
    and `y'` is at least `exp (-(2 K))` times the square of the kernel at the midpoint. -/
theorem stapledBlockKer_regChart_triple_mul_ge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N2 N1 Nf : Fin 4 → ℕ} [∀ μ, NeZero (N2 μ)] [∀ μ, NeZero (N1 μ)]
    (hN1 : ∀ μ : Fin 4, N1 μ = 2 * N2 μ) (Λ2 : Finset (Site4D N2))
    {a1 r2 K : ℝ} (hr2 : 0 ≤ r2)
    (hr4 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r2 ≤ 1 / 4)
    (W1_bg_Λ : NonTreeIn4D N2 N1 hN1 Λ2 → G) (W1_out : NonTreeOut4D N2 N1 hN1 Λ2 → G)
    (V1p V1m V10 : Link4D N1 → G)
    (y y' : Fin (regBlockFibreDim L hN1 Λ2) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r2) r2) (hy' : ∀ j, y' j ∈ Set.Icc (-r2) r2)
    (hV1p : ∀ ℓ : Link4D N1,
      carrierOnto L (V1p ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y ℓ)
    (hV1m : ∀ ℓ : Link4D N1,
      carrierOnto L (V1m ℓ) = regChartField L hN1 Λ2 W1_bg_Λ W1_out y' ℓ)
    (hV10 : ∀ ℓ : Link4D N1, carrierOnto L (V10 ℓ) =
      regChartField L hN1 Λ2 W1_bg_Λ W1_out (fun j ↦ (y j + y' j) / 2) ℓ)
    (hK : 3 / 2 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (∑ j, (y j - y' j) ^ 2) ≤ K)
    (U : Link4D Nf → G) :
    Real.exp (-(2 * K)) *
        stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V10 ^ 2 ≤
      stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V1p *
        stapledBlockKer G (Nf := Nf) (Nc := N1) L.carrier.wilsonPlaq a1 U V1m := by
  obtain ⟨M1, hM1_norm, -, hY_val, hY'_val, hY0_val, -, hH1_pars⟩ :=
    regChart_three_fields_chart L hN1 Λ2 hr2 W1_bg_Λ W1_out y y' hy hy'
  have hMH : ∀ ℓ : Link4D N1,
      frobNorm (M1 ℓ) + frobNorm (regChartHalfDiff L hN1 Λ2 y y' ℓ) ≤ 1 / 4 :=
    fun ℓ ↦ (hM1_norm ℓ).trans hr4
  obtain ⟨-, hs2, hs3⟩ := kernel_sums_of_chart_triple L a1 V1p V1m V10
    (nonTreeBgToGroupField L (patchNonTree hN1 Λ2 W1_bg_Λ W1_out)) M1
    (regChartHalfDiff L hN1 Λ2 y y') hMH
    (fun ℓ ↦ by
      rw [hV1p ℓ]
      exact (hY_val ℓ).1)
    (fun ℓ ↦ by
      rw [hV1m ℓ]
      exact (hY'_val ℓ).1)
    (fun ℓ ↦ by
      rw [hV10 ℓ]
      exact (hY0_val ℓ).1)
  rw [hH1_pars] at hs2 hs3
  have hA : 8 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2) ≤
      2 * K - 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2) := by linarith only [hK]
  have h := stapledBlockKer_triple_mul_ge L.carrier.rep a1 U V10 V1p V1m hs2 (hs3.trans hA)
  have e : 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2) +
      (2 * K - 4 * |a1| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        (1 / 4 * ∑ j, (y j - y' j) ^ 2)) = 2 * K := by ring
  rw [e] at h
  exact h

/-! ## Section 3. The product of the two quotients of a set from below, at any fine weight -/

/-- **THE PRODUCT OF THE TWO QUOTIENTS OF A SET IS AT LEAST `exp (-2 K)` AT EVERY OUTSIDE.** A
    continuous positive fine weight `W`, a set `S` of fine links, three coarse fields with the
    kernel at `Vp` between `exp (-K₁)` and `exp K₁` times the kernel at `V0` and the product
    of the kernels at `Vp` and `Vm` at least `exp (-2 K)` times the square of the kernel at
    `V0`, at every fine field: at every fine field the product of the quotients of the set
    from `V0` to `Vp` and from `V0` to `Vm` is at least `exp (-2 K)`. -/
theorem exp_neg_le_setKernelRatio_mul (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vp Vm V0 : Link4D Nc → G) {K₁ K : ℝ}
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
    (hprod : ∀ U' : Link4D Nf → G,
      Real.exp (-(2 * K)) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2 ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm)
    (U : Link4D Nf → G) :
    Real.exp (-(2 * K)) ≤
      setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U *
        setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U := by
  have hpos : ∀ (V' : Link4D Nc → G) (U' : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V' := fun V' U' ↦
    stapledBlockKer_pos G hs a U' V'
  have hqp_c := likelihood_continuous (Nf := Nf) hs a V0 Vp
  have hqm_c := likelihood_continuous (Nf := Nf) hs a V0 Vm
  have hqp_pos : ∀ U' : Link4D Nf → G, 0 < likelihood s a V0 Vp U' := fun U' ↦
    likelihood_pos hs a V0 Vp U'
  have hqm_pos : ∀ U' : Link4D Nf → G, 0 < likelihood s a V0 Vm U' := fun U' ↦
    likelihood_pos hs a V0 Vm U'
  have hqp_le : ∀ U' : Link4D Nf → G, likelihood s a V0 Vp U' ≤ Real.exp K₁ := fun U' ↦ by
    unfold likelihood
    rw [div_le_iff₀ (hpos V0 U')]
    exact (hkp U').2
  have hqm_le : ∀ U' : Link4D Nf → G, likelihood s a V0 Vm U' ≤ Real.exp K₁ := fun U' ↦ by
    unfold likelihood
    rw [div_le_iff₀ (hpos V0 U')]
    exact (hkm U').2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-K) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.exp_pos _
  have hcsq : c ^ 2 = Real.exp (-(2 * K)) := by
    have e0 : -(2 * K) = -K + -K := by ring
    rw [hc, e0, Real.exp_add]
    ring
  have hqq : ∀ U' : Link4D Nf → G,
      c ^ 2 ≤ likelihood s a V0 Vp U' * likelihood s a V0 Vm U' := fun U' ↦ by
    have hk0 := hpos V0 U'
    have e1 : likelihood s a V0 Vp U' * likelihood s a V0 Vm U' =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vm /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V0 ^ 2 := by
      unfold likelihood
      rw [div_mul_div_comm, sq]
    rw [e1, hcsq, le_div_iff₀ (pow_pos hk0 2)]
    exact hprod U'
  have eRp : setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (likelihood s a V0 Vp) V0 U := rfl
  have eRm : setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (likelihood s a V0 Vm) V0 U := rfl
  have hRp := (setKernelRatio_exp_bounds G hs a hW hWpos S Vp V0 hkp U).1
  have hRp0 : 0 < setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U :=
    lt_of_lt_of_le (Real.exp_pos _) hRp
  have key : ∀ lam : ℝ, 0 < lam →
      2 * c ≤ lam * setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vp U +
        lam⁻¹ * setKernelRatio G (Nf := Nf) (Nc := Nc) s a W S V0 Vm U := fun lam hlam ↦ by
    have hli : 0 < lam⁻¹ := inv_pos.mpr hlam
    have hf_m : Measurable (fun U' : Link4D Nf → G ↦ lam * likelihood s a V0 Vp U') :=
      hqp_c.measurable.const_mul lam
    have hg_m : Measurable (fun U' : Link4D Nf → G ↦ lam⁻¹ * likelihood s a V0 Vm U') :=
      hqm_c.measurable.const_mul lam⁻¹
    have hf_b : ∀ U' : Link4D Nf → G,
        |lam * likelihood s a V0 Vp U'| ≤ lam * Real.exp K₁ := fun U' ↦ by
      rw [abs_of_pos (mul_pos hlam (hqp_pos U'))]
      exact mul_le_mul_of_nonneg_left (hqp_le U') hlam.le
    have hg_b : ∀ U' : Link4D Nf → G,
        |lam⁻¹ * likelihood s a V0 Vm U'| ≤ lam⁻¹ * Real.exp K₁ := fun U' ↦ by
      rw [abs_of_pos (mul_pos hli (hqm_pos U'))]
      exact mul_le_mul_of_nonneg_left (hqm_le U') hli.le
    have hsum_m : Measurable (fun U' : Link4D Nf → G ↦
        lam * likelihood s a V0 Vp U' + lam⁻¹ * likelihood s a V0 Vm U') := hf_m.add hg_m
    have hsum_b : ∀ U' : Link4D Nf → G,
        |lam * likelihood s a V0 Vp U' + lam⁻¹ * likelihood s a V0 Vm U'| ≤
          lam * Real.exp K₁ + lam⁻¹ * Real.exp K₁ := fun U' ↦
      (abs_add_le _ _).trans (add_le_add (hf_b U') (hg_b U'))
    have h2c : (0 : ℝ) < 2 * c := by linarith only [hc0]
    have hconst_b : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ 2 * c) U'| ≤ 2 * c :=
      fun _ ↦ (abs_of_pos h2c).le
    have hle : ∀ U' : Link4D Nf → G, (fun _ : Link4D Nf → G ↦ 2 * c) U' ≤
        lam * likelihood s a V0 Vp U' + lam⁻¹ * likelihood s a V0 Vm U' := fun U' ↦
      two_mul_le_scaled_add (hqp_pos U') (hqm_pos U') hlam (hqq U')
    have h1 := stepSetCondExpectW_mono G hs a hW hWpos S measurable_const hsum_m hconst_b
      hsum_b hle V0 U
    rw [stepSetCondExpectW_const G hs a hW hWpos S (2 * c) V0 U,
      stepSetCondExpectW_add G hs a hW hWpos S hf_m hg_m hf_b hg_b V0 U,
      stepSetCondExpectW_const_mul G s a W S lam (likelihood s a V0 Vp) V0 U,
      stepSetCondExpectW_const_mul G s a W S lam⁻¹ (likelihood s a V0 Vm) V0 U,
      ← eRp, ← eRm] at h1
    exact h1
  have h := sq_le_mul_of_forall_scaled_add_ge hRp0 hc0 key
  rw [hcsq] at h
  exact h

/-! ## Section 4. The oscillations of the sum, the difference and the product of the two
quotients of a set under relative mixing -/

/-- The oscillation of one quotient of a set under relative mixing (root 2618):
    `8 (1/2)^J (exp K₁ - exp (-K₁))`. -/
def relOsc (J : ℕ) (K₁ : ℝ) : ℝ := 8 * (1 / 2 : ℝ) ^ J * (Real.exp K₁ - Real.exp (-K₁))

/-- The oscillation of the product of the two quotients of a set under relative mixing, with
    the kernel sum between `c0` and `cS` times the kernel at the middle field:
    `8 (1/2)^J ((cS - c0) exp K₁ + (exp K₁ - exp (-K₁))²)`. -/
def relProdOsc (J : ℕ) (K₁ c0 cS : ℝ) : ℝ :=
  8 * (1 / 2 : ℝ) ^ J * ((cS - c0) * Real.exp K₁ + (Real.exp K₁ - Real.exp (-K₁)) ^ 2)

/-- The oscillation of one quotient is not negative for `0 ≤ K₁`. -/
theorem relOsc_nonneg (J : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) : 0 ≤ relOsc J K₁ := by
  unfold relOsc
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hK₁])))

/-- The oscillation of the product is not negative for `c0 ≤ cS`. -/
theorem relProdOsc_nonneg (J : ℕ) (K₁ : ℝ) {c0 cS : ℝ} (h : c0 ≤ cS) :
    0 ≤ relProdOsc J K₁ c0 cS := by
  unfold relProdOsc
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le) (sq_nonneg _))

section Relative

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE OSCILLATION OF THE SUM OF THE TWO QUOTIENTS OF A SET UNDER RELATIVE MIXING.** A coarse
    field `V0` with the relative form `Relative L a β hNf z I R J V0` of root 1704, a set `S`
    that holds the non-tree links of the ball of the radius `R` about `z`, coarse fields
    `Vp`, `Vm` that agree with `V0` at the links beyond the distance `I + 2` of `z`, and the
    sum of the kernels at `Vp` and `Vm` between `c0` and `cS` times the kernel at `V0` at
    every fine field: the values of the sum of the two quotients of the set at any two
    outsides differ by at most `8 (1/2)^J (cS - c0)`. -/
theorem abs_setKernelRatio_add_sub_le_of_relative
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {I R J : ℕ} {a β c0 cS : ℝ}
    {V0 Vp Vm : Link4D Nc → G} (hrel : Relative L a β hNf z I R J V0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hlocp : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hlocm : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vm e = V0 e)
    (hsum : ∀ U' : Link4D Nf → G,
      c0 * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          cS * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (U U₀ : Link4D Nf → G) :
    |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀)| ≤
      8 * (1 / 2 : ℝ) ^ J * (cS - c0) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hlcp := likelihood_continuous (Nf := Nf) hs (a * β) V0 Vp
  have hlcm := likelihood_continuous (Nf := Nf) hs (a * β) V0 Vm
  have hpos : ∀ W : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) W V0 :=
    fun W ↦ stapledBlockKer_pos G hs (a * β) W V0
  have hsumeq : ∀ W : Link4D Nf → G,
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
          likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W =
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) W Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) W Vm) /
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) W V0 :=
    fun W ↦ by
      unfold likelihood
      rw [add_div]
  have hlo : ∀ W : Link4D Nf → G,
      c0 ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W := fun W ↦ by
    rw [hsumeq W, le_div_iff₀ (hpos W)]
    exact (hsum W).1
  have hhi : ∀ W : Link4D Nf → G,
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W ≤ cS := fun W ↦ by
    rw [hsumeq W, div_le_iff₀ (hpos W)]
    exact (hsum W).2
  have hsm : Measurable (fun W : Link4D Nf → G ↦
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W) :=
    hlcp.measurable.add hlcm.measurable
  have hFm : Measurable (fun W : Link4D Nf → G ↦
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W - c0) :=
    hsm.sub measurable_const
  have hF0 : ∀ W : Link4D Nf → G,
      0 ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W - c0 := fun W ↦
    sub_nonneg.mpr (hlo W)
  have hFb : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W - c0| ≤ cS - c0 := fun W ↦ by
    rw [abs_of_nonneg (hF0 W)]
    linarith only [hhi W]
  have hFr : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (I + 3))
      (fun W : Link4D Nf → G ↦
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
          likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W - c0) := by
    intro U₁ U₂ hag
    have h1 := likelihood_reads hNf hs (a * β) hlocp U₁ U₂ hag
    have h2 := likelihood_reads hNf hs (a * β) hlocm U₁ U₂ hag
    change likelihood L.carrier.wilsonPlaq (a * β) V0 Vp U₁ +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm U₁ - c0 =
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp U₂ +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm U₂ - c0
    rw [h1, h2]
  have key := hrel S S hS (fun _ h ↦ h)
    (fun W : Link4D Nf → G ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W - c0)
    hFm hFb hF0 hFr U U₀
  have hbp : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W| ≤ cS := fun W ↦ by
    rw [abs_of_pos (likelihood_pos hs (a * β) V0 Vp W)]
    linarith only [hhi W, likelihood_pos hs (a * β) V0 Vm W]
  have hbm : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W| ≤ cS := fun W ↦ by
    rw [abs_of_pos (likelihood_pos hs (a * β) V0 Vm W)]
    linarith only [hhi W, likelihood_pos hs (a * β) V0 Vp W]
  have hbs : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W| ≤ cS := fun W ↦ by
    rw [abs_of_pos (add_pos (likelihood_pos hs (a * β) V0 Vp W)
      (likelihood_pos hs (a * β) V0 Vm W))]
    exact hhi W
  have hbc : ∀ _ : Link4D Nf → G, |c0| ≤ |c0| := fun _ ↦ le_rfl
  have hsub : ∀ W : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) β S
          (fun W' ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W' +
            likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W' - c0) V0 W =
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp W +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm W - c0 := fun W ↦ by
    have h1 := stepSetCondExpect_sub G hs (a * β) β S
      (h₁ := fun W' ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W' +
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W')
      (h₂ := fun _ ↦ c0) hsm measurable_const hbs hbc V0 W
    have h2 := stepSetCondExpect_const G hs (a * β) β S c0 V0 W
    have h3 := stepSetCondExpect_add G hs (a * β) β S
      (h₁ := likelihood L.carrier.wilsonPlaq (a * β) V0 Vp)
      (h₂ := likelihood L.carrier.wilsonPlaq (a * β) V0 Vm)
      hlcp.measurable hlcm.measurable hbp hbm V0 W
    have h4 := setKernelRatio_wilson_eq_stepSetCondExpect_likelihood G hs (a * β) β S V0 Vp W
    have h5 := setKernelRatio_wilson_eq_stepSetCondExpect_likelihood G hs (a * β) β S V0 Vm W
    rw [h2, h3] at h1
    rw [h4, h5]
    exact h1
  rw [hsub U, hsub U₀] at key
  have hb0 := (le_abs_self _).trans
    (abs_stepSetCondExpect_le G hs (a * β) β S hFm hFb V0 U₀)
  rw [hsub U₀] at hb0
  have hd0 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ J := by positivity
  have e : setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U - c0 -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀ - c0) =
      setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ +
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀) := by ring
  rw [e] at key
  exact key.trans (mul_le_mul_of_nonneg_left hb0 hd0)

/-- **THE OSCILLATION OF THE DIFFERENCE OF THE TWO QUOTIENTS OF A SET UNDER RELATIVE MIXING.**
    Under the relative form at `V0`, with the kernels at `Vp` and at `Vm` between
    `exp (-K₁)` and `exp K₁` times the kernel at `V0` at every fine field: the values of the
    difference of the two quotients of the set at any two outsides differ by at most
    `8 (1/2)^J (2 (exp K₁ - exp (-K₁)))`. -/
theorem abs_setKernelRatio_sub_sub_le_of_relative
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {I R J : ℕ} {a β K₁ : ℝ}
    {V0 Vp Vm : Link4D Nc → G} (hrel : Relative L a β hNf z I R J V0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hlocp : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hlocm : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vm e = V0 e)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (U U₀ : Link4D Nf → G) :
    |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀)| ≤
      8 * (1 / 2 : ℝ) ^ J * (2 * (Real.exp K₁ - Real.exp (-K₁))) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hlcp := likelihood_continuous (Nf := Nf) hs (a * β) V0 Vp
  have hlcm := likelihood_continuous (Nf := Nf) hs (a * β) V0 Vm
  have hpos : ∀ W : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) W V0 :=
    fun W ↦ stapledBlockKer_pos G hs (a * β) W V0
  have hp1 : ∀ W : Link4D Nf → G,
      Real.exp (-K₁) ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W := fun W ↦ by
    unfold likelihood
    rw [le_div_iff₀ (hpos W)]
    exact (hkp W).1
  have hp2 : ∀ W : Link4D Nf → G,
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W ≤ Real.exp K₁ := fun W ↦ by
    unfold likelihood
    rw [div_le_iff₀ (hpos W)]
    exact (hkp W).2
  have hm1 : ∀ W : Link4D Nf → G,
      Real.exp (-K₁) ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W := fun W ↦ by
    unfold likelihood
    rw [le_div_iff₀ (hpos W)]
    exact (hkm W).1
  have hm2 : ∀ W : Link4D Nf → G,
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W ≤ Real.exp K₁ := fun W ↦ by
    unfold likelihood
    rw [div_le_iff₀ (hpos W)]
    exact (hkm W).2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp K₁ - Real.exp (-K₁) := ⟨_, rfl⟩
  rw [← ht]
  have hdm : Measurable (fun W : Link4D Nf → G ↦
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W) :=
    hlcp.measurable.sub hlcm.measurable
  have hFm : Measurable (fun W : Link4D Nf → G ↦
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W + t) :=
    hdm.add measurable_const
  have hF0 : ∀ W : Link4D Nf → G,
      0 ≤ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W + t := fun W ↦ by
    rw [ht]
    linarith only [hp1 W, hm2 W]
  have hFb : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W + t| ≤ 2 * t := fun W ↦ by
    rw [abs_of_nonneg (hF0 W), ht]
    linarith only [hp2 W, hm1 W]
  have hFr : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (I + 3))
      (fun W : Link4D Nf → G ↦
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
          likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W + t) := by
    intro U₁ U₂ hag
    have h1 := likelihood_reads hNf hs (a * β) hlocp U₁ U₂ hag
    have h2 := likelihood_reads hNf hs (a * β) hlocm U₁ U₂ hag
    change likelihood L.carrier.wilsonPlaq (a * β) V0 Vp U₁ -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm U₁ + t =
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vp U₂ -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm U₂ + t
    rw [h1, h2]
  have key := hrel S S hS (fun _ h ↦ h)
    (fun W : Link4D Nf → G ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
      likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W + t)
    hFm hFb hF0 hFr U U₀
  have hbp : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W| ≤ Real.exp K₁ := fun W ↦ by
    rw [abs_of_pos (likelihood_pos hs (a * β) V0 Vp W)]
    exact hp2 W
  have hbm : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W| ≤ Real.exp K₁ := fun W ↦ by
    rw [abs_of_pos (likelihood_pos hs (a * β) V0 Vm W)]
    exact hm2 W
  have hbd : ∀ W : Link4D Nf → G,
      |likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W| ≤ Real.exp K₁ + Real.exp K₁ :=
    fun W ↦ (abs_sub _ _).trans (add_le_add (hbp W) (hbm W))
  have hbc : ∀ _ : Link4D Nf → G, |t| ≤ |t| := fun _ ↦ le_rfl
  have hsub : ∀ W : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) β S
          (fun W' ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W' -
            likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W' + t) V0 W =
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp W -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm W + t := fun W ↦ by
    have h1 := stepSetCondExpect_add G hs (a * β) β S
      (h₁ := fun W' ↦ likelihood L.carrier.wilsonPlaq (a * β) V0 Vp W' -
        likelihood L.carrier.wilsonPlaq (a * β) V0 Vm W')
      (h₂ := fun _ ↦ t) hdm measurable_const hbd hbc V0 W
    have h2 := stepSetCondExpect_const G hs (a * β) β S t V0 W
    have h3 := stepSetCondExpect_sub G hs (a * β) β S
      (h₁ := likelihood L.carrier.wilsonPlaq (a * β) V0 Vp)
      (h₂ := likelihood L.carrier.wilsonPlaq (a * β) V0 Vm)
      hlcp.measurable hlcm.measurable hbp hbm V0 W
    have h4 := setKernelRatio_wilson_eq_stepSetCondExpect_likelihood G hs (a * β) β S V0 Vp W
    have h5 := setKernelRatio_wilson_eq_stepSetCondExpect_likelihood G hs (a * β) β S V0 Vm W
    rw [h2, h3] at h1
    rw [h4, h5]
    exact h1
  rw [hsub U, hsub U₀] at key
  have hb0 := (le_abs_self _).trans
    (abs_stepSetCondExpect_le G hs (a * β) β S hFm hFb V0 U₀)
  rw [hsub U₀] at hb0
  have hd0 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ J := by positivity
  have e : setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U + t -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀ + t) =
      setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ -
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀) := by ring
  rw [e] at key
  exact key.trans (mul_le_mul_of_nonneg_left hb0 hd0)

/-- **THE OSCILLATION OF THE PRODUCT OF THE TWO QUOTIENTS OF A SET UNDER RELATIVE MIXING.** Under
    the hypotheses of the two statements before: the values of the product of the two
    quotients of the set at any two outsides differ by at most
    `relProdOsc J K₁ c0 cS = 8 (1/2)^J ((cS - c0) exp K₁ + (exp K₁ - exp (-K₁))²)`. -/
theorem abs_setKernelRatio_mul_sub_le_of_relative
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {I R J : ℕ} {a β K₁ c0 cS : ℝ}
    {V0 Vp Vm : Link4D Nc → G} (hrel : Relative L a β hNf z I R J V0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hlocp : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hlocm : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vm e = V0 e)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hsum : ∀ U' : Link4D Nf → G,
      c0 * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          cS * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (U U₀ : Link4D Nf → G) :
    |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀| ≤
      relProdOsc J K₁ c0 cS := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hWc := continuous_wilsonBoltzmann4D G (N := Nf) hs β
  have hWp : ∀ W : Link4D Nf → G, 0 < wilsonBoltzmann4D L.carrier.wilsonPlaq β W :=
    fun W ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β W
  have hS1 := abs_setKernelRatio_add_sub_le_of_relative L hNf hrel S hS hlocp hlocm hsum U U₀
  have hD1 := abs_setKernelRatio_sub_sub_le_of_relative L hNf hrel S hS hlocp hlocm hkp hkm
    U U₀
  have bp := setKernelRatio_exp_bounds G hs (a * β) hWc hWp S Vp V0 hkp U
  have bm := setKernelRatio_exp_bounds G hs (a * β) hWc hWp S Vm V0 hkm U
  have bp0 := setKernelRatio_exp_bounds G hs (a * β) hWc hWp S Vp V0 hkp U₀
  have bm0 := setKernelRatio_exp_bounds G hs (a * β) hWc hWp S Vm V0 hkm U₀
  have he0 := Real.exp_pos (-K₁)
  have hM : |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U +
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U| ≤ 2 * Real.exp K₁ :=
    abs_le.mpr ⟨by linarith only [bp.1, bm.1, he0, Real.exp_pos K₁],
      by linarith only [bp.2, bm.2]⟩
  have hM' : |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ +
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀| ≤ 2 * Real.exp K₁ :=
    abs_le.mpr ⟨by linarith only [bp0.1, bm0.1, he0, Real.exp_pos K₁],
      by linarith only [bp0.2, bm0.2]⟩
  have hd : |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U| ≤
      Real.exp K₁ - Real.exp (-K₁) :=
    abs_le.mpr ⟨by linarith only [bp.1, bm.2], by linarith only [bp.2, bm.1]⟩
  have hd' : |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀| ≤
      Real.exp K₁ - Real.exp (-K₁) :=
    abs_le.mpr ⟨by linarith only [bp0.1, bm0.2], by linarith only [bp0.2, bm0.1]⟩
  have h := abs_mul_sub_mul_le_of_add_of_sub hS1 hD1 hM hM' hd hd'
  have e : 8 * (1 / 2 : ℝ) ^ J * (cS - c0) * Real.exp K₁ +
        8 * (1 / 2 : ℝ) ^ J * (2 * (Real.exp K₁ - Real.exp (-K₁))) *
          (Real.exp K₁ - Real.exp (-K₁)) / 2 =
      relProdOsc J K₁ c0 cS := by
    unfold relProdOsc
    ring
  rw [e] at h
  exact h

end Relative

/-! ## Section 5. The weight of a step and the weight of the first block level at one outside,
with an error of the second order in the move -/

/-- **THE SECOND DIFFERENCE OF MINUS THE LOGARITHM OF THE WEIGHT OF A STEP IS ITS VALUE AT ANY ONE
    OUTSIDE, UP TO THE OSCILLATION OF THE PRODUCT OF THE TWO QUOTIENTS.** Wilson's weight at
    the coupling `β`, the relative form `Relative L a β hNf z I R J V0` of root 1704, a set
    `S` that holds the non-tree links of the ball of the radius `R` about `z`, coarse fields
    `Vp`, `Vm` that agree with `V0` beyond the distance `I + 2` of `z`; at every fine field
    the kernels at `Vp`, `Vm` between `exp (-K₁)` and `exp K₁` times the kernel at `V0`,
    their sum between `c0` and `cS` times it, their product at least `exp (-2 K)` times its
    square; `0 ≤ K₁`, `c0 ≤ cS`. With `Z` the weight of the step, `Rp`, `Rm` the two
    quotients of the set and every fine field `U₀`:

        |(-log Z Vp - log Z Vm + 2 log Z V0) - (-log (Rp U₀ Rm U₀))|
          ≤ relProdOsc J K₁ c0 cS exp (2 K) + exp (2 K₁) (relOsc J K₁ exp K₁)². -/
theorem abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {I R J : ℕ}
    {a β K₁ K c0 cS : ℝ} {V0 Vp Vm : Link4D Nc → G}
    (hrel : Relative L a β hNf z I R J V0)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hS : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hlocp : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hlocm : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vm e = V0 e)
    (hK₁ : 0 ≤ K₁) (hc : c0 ≤ cS)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hsum : ∀ U' : Link4D Nf → G,
      c0 * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          cS * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hprod : ∀ U' : Link4D Nf → G,
      Real.exp (-(2 * K)) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ^ 2 ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm)
    (U₀ : Link4D Nf → G) :
    |(-Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
            (a * β) (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V0)) -
        -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U₀ *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U₀)| ≤
      relProdOsc J K₁ c0 cS * Real.exp (2 * K) +
        Real.exp (2 * K₁) / 2 *
          ((relOsc J K₁ * Real.exp K₁) ^ 2 + (relOsc J K₁ * Real.exp K₁) ^ 2) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hW := continuous_wilsonBoltzmann4D G (N := Nf) hs β
  have hWpos : ∀ W : Link4D Nf → G, 0 < wilsonBoltzmann4D L.carrier.wilsonPlaq β W :=
    fun W ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β W
  have hprob := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs (a * β) hW hWpos V0
  have hoscp : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U'| ≤ relOsc J K₁ :=
    fun U U' ↦ abs_setKernelRatio_sub_le_of_relative L hNf hrel S hS hlocp hkp U U'
  have hoscm : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U'| ≤ relOsc J K₁ :=
    fun U U' ↦ abs_setKernelRatio_sub_le_of_relative L hNf hrel S hS hlocm hkm U U'
  have hoscP : ∀ U U' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U' *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U'| ≤
        relProdOsc J K₁ c0 cS := fun U U' ↦
    abs_setKernelRatio_mul_sub_le_of_relative L hNf hrel S hS hlocp hlocm hkp hkm hsum U U'
  have hfloor : ∀ U : Link4D Nf → G, Real.exp (-(2 * K)) ≤
      setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vp U *
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) S V0 Vm U := fun U ↦
    exp_neg_le_setKernelRatio_mul G hs (a * β) hW hWpos S Vp Vm V0 hkp hkm hprod U
  have h := abs_neg_log_add_neg_log_sub_le_of_product_oscillation
    (stepLaw G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
      (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V0)
    (measurable_setKernelRatio G hs (a * β) hW S V0 Vp)
    (measurable_setKernelRatio G hs (a * β) hW S V0 Vm)
    (fun U ↦ setKernelRatio_exp_bounds G hs (a * β) hW hWpos S Vp V0 hkp U)
    (fun U ↦ setKernelRatio_exp_bounds G hs (a * β) hW hWpos S Vm V0 hkm U)
    (relOsc_nonneg J hK₁) (relOsc_nonneg J hK₁) (relProdOsc_nonneg J K₁ hc)
    hoscp hoscm hfloor hoscP U₀
  have hZ0 := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs (a * β) hW hWpos V0
  have hZp := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs (a * β) hW hWpos Vp
  have hZm := stepStapledWeight_pos G (Nf := Nf) (Nc := Nc) hs (a * β) hW hWpos Vm
  rw [integral_stepLaw_setKernelRatio G hs (a * β) hW hWpos S V0 Vp,
    integral_stepLaw_setKernelRatio G hs (a * β) hW hWpos S V0 Vm,
    Real.log_div hZp.ne' hZ0.ne', Real.log_div hZm.ne' hZ0.ne'] at h
  have e : -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vp) +
        -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vm) -
        2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a * β) (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V0) =
      -(Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vp) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V0)) +
        -(Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vm) -
          Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V0)) := by
    ring
  rw [e]
  exact h

/-- **THE STIFFNESS OF THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL IS THE STIFFNESS OF THE FREE
    ENERGY OF A REGION AT ANY ONE OUTSIDE, WITH AN ERROR OF THE SECOND ORDER IN THE MOVE.** Under
    the hypotheses of the statement before, for a region `Λ` whose non-tree links hold those
    of the ball of the radius `R` about `z`, and every fine field `U₀`:

        |(-log Z Vp - log Z Vm + 2 log Z V0) - regFreeSecondDiff at the outside of U₀|
          ≤ relProdOsc J K₁ c0 cS exp (2 K) + exp (2 K₁) (relOsc J K₁ exp K₁)². -/
theorem abs_neg_log_firstBlockWeight_secondDifference_sub_le_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {z : Site4D Nc} {I R J : ℕ}
    {a β K₁ K c0 cS : ℝ} {V0 Vp Vm : Link4D Nc → G}
    (hrel : Relative L a β hNf z I R J V0)
    (hΛ : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e →
      regNonTreeLinkSet hNf Λ e)
    (hlocp : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hlocm : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vm e = V0 e)
    (hK₁ : 0 ≤ K₁) (hc : c0 ≤ cS)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hsum : ∀ U' : Link4D Nf → G,
      c0 * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          cS * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hprod : ∀ U' : Link4D Nf → G,
      Real.exp (-(2 * K)) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ^ 2 ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm)
    (U₀ : Link4D Nf → G) :
    |(-Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vp) +
          -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) Vm) -
          2 * -Real.log (stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
            (a * β) (wilsonBoltzmann4D L.carrier.wilsonPlaq β) V0)) -
        regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq (a * β) β Vm V0 Vp
          (regOutProj hNf Λ U₀)| ≤
      relProdOsc J K₁ c0 cS * Real.exp (2 * K) +
        Real.exp (2 * K₁) / 2 *
          ((relOsc J K₁ * Real.exp K₁) ^ 2 + (relOsc J K₁ * Real.exp K₁) ^ 2) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have h := abs_neg_log_stepStapledWeight_secondDifference_sub_le_of_relative L hNf hrel
    (regNonTreeLinkSet hNf Λ) hΛ hlocp hlocm hK₁ hc hkp hkm hsum hprod U₀
  rw [neg_log_eq_of_eq_exp_neg
    (setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj (a * β) β Vp Vm V0 U₀)] at h
  exact h

/-- **THE STIFFNESS OF THE FREE ENERGY OF A REGION AT TWO OUTSIDES.** Under the same hypotheses
    the second differences of the free energy of the region at the outsides of any two fine
    fields differ by at most `relProdOsc J K₁ c0 cS exp (2 K)`. -/
theorem abs_regFreeSecondDiff_sub_le_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {z : Site4D Nc} {I R J : ℕ}
    {a β K₁ K c0 cS : ℝ} {V0 Vp Vm : Link4D Nc → G}
    (hrel : Relative L a β hNf z I R J V0)
    (hΛ : ∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e →
      regNonTreeLinkSet hNf Λ e)
    (hlocp : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vp e = V0 e)
    (hlocm : ∀ e : Link4D Nc, I + 2 < siteInfDist z e.1 → Vm e = V0 e)
    (hc : c0 ≤ cS)
    (hkp : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hkm : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hsum : ∀ U' : Link4D Nf → G,
      c0 * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp +
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm ≤
          cS * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0)
    (hprod : ∀ U' : Link4D Nf → G,
      Real.exp (-(2 * K)) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' V0 ^ 2 ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vp *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β) U' Vm)
    (U U₀ : Link4D Nf → G) :
    |regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq (a * β) β Vm V0 Vp (regOutProj hNf Λ U) -
        regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq (a * β) β Vm V0 Vp
          (regOutProj hNf Λ U₀)| ≤
      relProdOsc J K₁ c0 cS * Real.exp (2 * K) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hW := continuous_wilsonBoltzmann4D G (N := Nf) hs β
  have hWpos : ∀ W : Link4D Nf → G, 0 < wilsonBoltzmann4D L.carrier.wilsonPlaq β W :=
    fun W ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β W
  have hfloor : ∀ W : Link4D Nf → G, Real.exp (-(2 * K)) ≤
      setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp W *
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm W :=
    fun W ↦ exp_neg_le_setKernelRatio_mul G hs (a * β) hW hWpos (regNonTreeLinkSet hNf Λ)
      Vp Vm V0 hkp hkm hprod W
  have hoscP : ∀ W W' : Link4D Nf → G,
      |setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp W *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm W -
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp W' *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm
            W'| ≤ relProdOsc J K₁ c0 cS := fun W W' ↦
    abs_setKernelRatio_mul_sub_le_of_relative L hNf hrel (regNonTreeLinkSet hNf Λ) hΛ hlocp
      hlocm hkp hkm hsum W W'
  have hlog := abs_log_sub_log_le_of_oscillation
    (A := fun W : Link4D Nf → G ↦
      setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp W *
        setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
          (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm W)
    hfloor (relProdOsc_nonneg J K₁ hc) hoscP U U₀
  have eU := neg_log_eq_of_eq_exp_neg
    (setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj (a * β) β Vp Vm V0 U)
  have eU₀ := neg_log_eq_of_eq_exp_neg
    (setKernelRatio_wilson_regNonTree_mul_eq G hNf Λ hs hs_conj (a * β) β Vp Vm V0 U₀)
  rw [← eU, ← eU₀]
  have e : -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm U) -
        -Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp U₀ *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm
            U₀) =
      -(Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp U *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm U) -
        Real.log (setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vp U₀ *
          setKernelRatio G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a * β)
            (wilsonBoltzmann4D L.carrier.wilsonPlaq β) (regNonTreeLinkSet hNf Λ) V0 Vm
            U₀)) := by ring
  rw [e, abs_neg]
  exact hlog

end

end Aperanton.StiffnessOfTheFirstBlockWeightAtAnyOneOutsideWithAnErrorOfTheSecondOrder4D
