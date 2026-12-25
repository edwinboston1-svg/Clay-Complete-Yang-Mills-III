/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
import Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
/-!
# The form of J block steps on a profile of one coordinate, from above by its increments

Namespace
`Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`iterBlockSchurForm4D` of root 872; `blockSiteEquiv`, `blockSite4D`, `boolStep` of the module
`CovariantStapledBlockGauge4D`; `dblSite4D` of the module `CovariantSoftBlockStep4D`;
`dblSite4D_shift_shift` of root 1454; `coordStep`, `incSq`, `inc2Sq`, `sum_add_right_eq` of
root 1177; `profileField` of root 1054; `coarseCurlForm` of root 2466; `profileFieldE`,
`coarseCurlForm_profileFieldE`, `sum_norm_sq_increment_eq_incSq`,
`shiftSite4D_eq_add_coordStep`, `iterBlockSchurForm4D_real_profile_ge` of root 2531;
`profilePairSum`, `iterBlockSchurForm4D_succ_profile_le` of root 2537.

## What it proves

1. `inc3Sq g e`: the squared third increments. `sum_stencil_shift`, `sum_stencil_eq`,
   `sum_stencil_le`: on a finite additive group, if `P = Q + (T at the last four of five
   consecutive values - T at the first four)` at every five reals, the sums of `P` and of `Q`
   of five consecutive values of a function along a step are equal (with `≤`: at most).
2. `loOf`, `hiOf`, `lowHalf u e x = u x / 2 - (u (x + e) - u (x - e)) / 16`,
   `highHalf u e x = u x / 2 + (u (x + e) - u (x - e)) / 16` (`lowHalf_add_highHalf`: their
   sum is `u x`). `sum_refine_first`, `sum_refine_second`, `sum_refine_third_le`: for the run
   of values low, high, low, high, ... along `e`: the sum of its squared first differences is
   `incSq / 8 + inc2Sq / 64 + inc3Sq / 256`, of its squared second differences
   `inc2Sq / 32 + 3 inc3Sq / 128`, of its squared third differences at most `5 inc3Sq / 64`
   (two block positions for each point of the group).
3. `refineWith hNf ν lo hi`: THE FINE PROFILE WITH TWO VALUES IN EVERY BLOCK along the
   coordinate `ν`: the fine site of the block `x` carries `hi x` if its flag of `ν` is true
   and `lo x` else. `refineWith_blockSite`, `refineWith_congr` (it reads the coordinate `ν`
   alone if `lo` and `hi` do), `refineWith_of_low`, `refineWith_of_high`, `coord_step`,
   `dblSite4D_add_coordStep_coord`, `refine_stencil_low`, `refine_stencil_high`,
   `sum_fine_eq_sum_blocks`, `sum_offsets_coord`, `sum_refineWith_stencil` (a sum over the
   fine lattice of a function of four consecutive values of such a profile is eight times the
   sum over the coarse lattice of its values on the two runs that start at the low and at the
   high value of a block). `refineProfile hNf ν u`: THE REFINEMENT of a profile `u`, the
   fine profile with the low and the high half of `u` (`refineProfile_congr`).
4. `incSq_refineProfile`, `inc2Sq_refineProfile`, `inc3Sq_refineProfile_le`: on the doubled
   lattice, with `e` the step of `ν` on each lattice:

       incSq (refine u) = incSq u + inc2Sq u / 8 + inc3Sq u / 32,
       inc2Sq (refine u) = inc2Sq u / 4 + 3 inc3Sq u / 16,
       inc3Sq (refine u) ≤ 5 inc3Sq u / 8.

   `profileBound g e = incSq g e + inc2Sq g e / 6 + inc3Sq g e / 6`;
   `profileBound_refineProfile_le`: THE BOUND OF THE REFINEMENT IS AT MOST THE BOUND OF THE
   PROFILE.
5. `profilePairSum_refineProfile`: the pair sums of the refinement are the profile.
   `iterBlockSchurForm4D_real_profile_le`: THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE OF
   ONE COORDINATE FROM ABOVE, AT EVERY DEPTH: for positive sharpnesses,

       iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u)
         ≤ incSq u e + inc2Sq u e / 6 + inc3Sq u e / 6.

   `iterBlockSchurForm4D_real_profile_two_sided`: with the lower side of root 2531, for
   sharpnesses at least `amin > 0` and every `s > 0`:

       (1 - s) incSq u e - ((1 + 1/s) 10533 + 36 / (19 amin)) inc2Sq u e
         ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u)
         ≤ incSq u e + inc2Sq u e / 6 + inc3Sq u e / 6.

## The row

Root 872 bounds the form of `J` block steps from above by `1 + 256 Σ_k a_k` times the curl
form: a constant that grows with the depth and with the sharpnesses. Root 2537 holds that
one block step carries the profile of the pair sums of a fine profile to that profile with no
constant. Here a fine profile with given pair sums is chosen at every step: the two fine
values of a block are half the coarse value less and plus a sixteenth of the centred
difference. The sums of the squared first, second and third increments of that refinement are
computed from those of the profile, and the combination with the coefficients `1`, `1/6`,
`1/6` does not grow under the refinement; at the depth zero the form is the sum of the squared
increments. So the form of every depth on a profile of one coordinate is at most its squared
increments plus a sixth of its squared second and third increments: the coefficient ONE of the
squared increments from above, with a correction of the second order in the wave number and
no dependence on the depth or on the sharpnesses. With the lower side of root 2531
the classical stiffness of the tower on profiles is one at every depth, from both sides. A
search by name over the statement index of 07:28 finds no upper bound of these forms on a
field with a constant free of the depth.

## The constants at the values the hypotheses force

On the mode `cos (2 π x / n)` of a lattice of the side `n`, with `λ = 2 - 2 cos (2 π / n)`:
`inc2Sq = λ incSq` and `inc3Sq = λ² incSq` (checked on `n = 16` at the desk), so the upper
side is `incSq (1 + λ / 6 + λ² / 6)`: the factor is `1.0292` at `n = 16`, `1.00066` at
`n = 100`, `1 + 7 · 10⁻⁸` at `n = 10^4`, and at most `4.34` at every mode (`λ ≤ 4`). The
lower side of root 2531 at the best `s`, without the term of `amin`, is `0.867` at
`n = 10^4` and `0.987` at `n = 10^5`.

## The controls

At the desk and by a numerical check of the recursions (random profiles on a circle: the two
identities to `10⁻¹³`, the inequality never violated, the three certificates of the sums at
random reals to `10⁻¹³`; the slack of the third is `(G₀ - G₁)² / 256`, `G` the third
increments). A constant profile: all sums vanish and the statement reads `Q_J ≤ 0`, with
`0 ≤ Q_J` of root 872: the form of every depth vanishes on the constant fields. A profile that
is linear on a stretch has the refinement linear on that stretch with half the values and half
the step. The coefficients `1/6`, `1/6` are the least for which the combination does not grow
(`1/8 + α/4 ≤ α` and `1/32 + 3 α / 16 + 5 β / 8 ≤ β`).

## The field it works towards

The stiffness of the classical potential of a level from both sides (the member `c0_norm` of
the class of a level and the classical part of the step of C2, `wall2_1221/PLAN.md` sections
24.61 to 24.63), which the chart modulus of the weight of every level reads (parts (d1), (d2)
of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D
open Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
open Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (coordStep sum_add_right_eq incSq inc2Sq)
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D (profileField)
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (dblSite4D_shift_shift)

/-! ## Section 1. Sums over a finite group of functions of five consecutive values -/

/-- The squared third increments of `g` along `e`. -/
def inc3Sq {A : Type*} [AddCommGroup A] [Fintype A] (g : A → ℝ) (e : A) : ℝ :=
  ∑ x : A, (g (x + e + e + e) - 3 * g (x + e + e) + 3 * g (x + e) - g x) ^ 2

theorem inc3Sq_nonneg {A : Type*} [AddCommGroup A] [Fintype A] (g : A → ℝ) (e : A) :
    0 ≤ inc3Sq g e :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The sum of a function of four consecutive values does not change when the four values
    are taken one step later. -/
theorem sum_stencil_shift {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A)
    (T : ℝ → ℝ → ℝ → ℝ → ℝ) :
    ∑ x : A, T (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) =
      ∑ x : A, T (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) := by
  have h0 := sum_add_right_eq
    (fun x : A ↦ T (u (x - e)) (u x) (u (x + e)) (u (x + e + e))) e
  simp only [add_sub_cancel_right] at h0
  exact h0

/-- THE SUM OF A FUNCTION OF FIVE CONSECUTIVE VALUES, UP TO A DIFFERENCE: if `P = Q + (T at the
    last four values - T at the first four values)` at every five reals, the sums of `P` and
    of `Q` over the group are equal. -/
theorem sum_stencil_eq {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A)
    (P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ a b c d f : ℝ, P a b c d f = Q a b c d f + (T b c d f - T a b c d)) :
    ∑ x : A, P (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) =
      ∑ x : A, Q (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) := by
  have hT := sum_stencil_shift u e T
  calc ∑ x : A, P (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e))
      = ∑ x : A, (Q (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) +
          (T (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) -
            T (u (x - e)) (u x) (u (x + e)) (u (x + e + e)))) :=
        Finset.sum_congr rfl fun x _ ↦ h _ _ _ _ _
    _ = ∑ x : A, Q (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hT, sub_self, add_zero]

/-- The same with an inequality. -/
theorem sum_stencil_le {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A)
    (P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ a b c d f : ℝ, P a b c d f ≤ Q a b c d f + (T b c d f - T a b c d)) :
    ∑ x : A, P (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) ≤
      ∑ x : A, Q (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) := by
  have hT := sum_stencil_shift u e T
  calc ∑ x : A, P (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e))
      ≤ ∑ x : A, (Q (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) +
          (T (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) -
            T (u (x - e)) (u x) (u (x + e)) (u (x + e + e)))) :=
        Finset.sum_le_sum fun x _ ↦ h _ _ _ _ _
    _ = ∑ x : A, Q (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hT, sub_self, add_zero]

/-! ## Section 2. The two halves of a value, and the three sums of the refinement -/

/-- The low half of the middle one of three consecutive values. -/
def loOf (m z p : ℝ) : ℝ := z / 2 - (p - m) / 16

/-- The high half of the middle one of three consecutive values. -/
def hiOf (m z p : ℝ) : ℝ := z / 2 + (p - m) / 16

/-- THE LOW HALF of `u` at `x` along `e`: half the value less a sixteenth of the centred
    difference. -/
def lowHalf {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) : ℝ :=
  loOf (u (x - e)) (u x) (u (x + e))

/-- THE HIGH HALF of `u` at `x` along `e`: half the value plus a sixteenth of the centred
    difference. -/
def highHalf {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) : ℝ :=
  hiOf (u (x - e)) (u x) (u (x + e))

theorem lowHalf_add_highHalf {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) :
    lowHalf u e x + highHalf u e x = u x := by
  unfold lowHalf highHalf loOf hiOf
  ring

theorem lowHalf_shift {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) :
    lowHalf u e (x + e) = loOf (u x) (u (x + e)) (u (x + e + e)) := by
  unfold lowHalf
  rw [add_sub_cancel_right]

theorem highHalf_shift {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) :
    highHalf u e (x + e) = hiOf (u x) (u (x + e)) (u (x + e + e)) := by
  unfold highHalf
  rw [add_sub_cancel_right]

/-- The squared first differences of the two halves, on five consecutive values. -/
def refP1 (a b c d _ : ℝ) : ℝ :=
  (hiOf a b c - loOf a b c) ^ 2 + (loOf b c d - hiOf a b c) ^ 2

def refQ1 (_ b c d f : ℝ) : ℝ :=
  (c - b) ^ 2 / 8 + (d - 2 * c + b) ^ 2 / 64 + (f - 3 * d + 3 * c - b) ^ 2 / 256

def refT1 (a b c d : ℝ) : ℝ :=
  -((b - a) * (c - b)) / 32 - (c - 2 * b + a) ^ 2 / 64 - (d - 3 * c + 3 * b - a) ^ 2 / 256

theorem refCert1 (a b c d f : ℝ) :
    refP1 a b c d f = refQ1 a b c d f + (refT1 b c d f - refT1 a b c d) := by
  unfold refP1 refQ1 refT1 loOf hiOf
  ring

/-- The squared second differences of the two halves, on five consecutive values. -/
def refP2 (a b c d _ : ℝ) : ℝ :=
  (loOf b c d - 2 * hiOf a b c + loOf a b c) ^ 2 +
    (hiOf b c d - 2 * loOf b c d + hiOf a b c) ^ 2

def refQ2 (_ b c d f : ℝ) : ℝ :=
  (d - 2 * c + b) ^ 2 / 32 + 3 * (f - 3 * d + 3 * c - b) ^ 2 / 128

def refT2 (a b c d : ℝ) : ℝ :=
  -(c - 2 * b + a) ^ 2 / 64 - 3 * (d - 3 * c + 3 * b - a) ^ 2 / 128

theorem refCert2 (a b c d f : ℝ) :
    refP2 a b c d f = refQ2 a b c d f + (refT2 b c d f - refT2 a b c d) := by
  unfold refP2 refQ2 refT2 loOf hiOf
  ring

/-- The squared third differences of the two halves, on five consecutive values. -/
def refP3 (a b c d f : ℝ) : ℝ :=
  (hiOf b c d - 3 * loOf b c d + 3 * hiOf a b c - loOf a b c) ^ 2 +
    (loOf c d f - 3 * hiOf b c d + 3 * loOf b c d - hiOf a b c) ^ 2

def refQ3 (_ b c d f : ℝ) : ℝ := 5 * (f - 3 * d + 3 * c - b) ^ 2 / 64

def refT3 (a b c d : ℝ) : ℝ := -(9 * (d - 3 * c + 3 * b - a) ^ 2) / 128

theorem refCert3 (a b c d f : ℝ) :
    refP3 a b c d f ≤ refQ3 a b c d f + (refT3 b c d f - refT3 a b c d) := by
  have h : refQ3 a b c d f + (refT3 b c d f - refT3 a b c d) - refP3 a b c d f =
      ((d - 3 * c + 3 * b - a) - (f - 3 * d + 3 * c - b)) ^ 2 / 256 := by
    unfold refP3 refQ3 refT3 loOf hiOf
    ring
  have h2 : 0 ≤ ((d - 3 * c + 3 * b - a) - (f - 3 * d + 3 * c - b)) ^ 2 / 256 := by
    positivity
  linarith

/-- **THE SQUARED FIRST DIFFERENCES OF THE HALVES.** The sum over the group of the squares of
    `high - low` at a point and of `low at the next point - high` is
    `incSq / 8 + inc2Sq / 64 + inc3Sq / 256`. -/
theorem sum_refine_first {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A) :
    ∑ x : A, ((highHalf u e x - lowHalf u e x) ^ 2 +
        (lowHalf u e (x + e) - highHalf u e x) ^ 2) =
      incSq u e / 8 + inc2Sq u e / 64 + inc3Sq u e / 256 :=
  calc ∑ x : A, ((highHalf u e x - lowHalf u e x) ^ 2 +
        (lowHalf u e (x + e) - highHalf u e x) ^ 2)
      = ∑ x : A, refP1 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [lowHalf_shift]
          rfl
    _ = ∑ x : A, refQ1 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        sum_stencil_eq u e refP1 refQ1 refT1 refCert1
    _ = incSq u e / 8 + inc2Sq u e / 64 + inc3Sq u e / 256 := by
        unfold incSq inc2Sq inc3Sq refQ1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div,
          Finset.sum_div]

/-- **THE SQUARED SECOND DIFFERENCES OF THE HALVES**: `inc2Sq / 32 + 3 inc3Sq / 128`. -/
theorem sum_refine_second {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A) :
    ∑ x : A, ((lowHalf u e (x + e) - 2 * highHalf u e x + lowHalf u e x) ^ 2 +
        (highHalf u e (x + e) - 2 * lowHalf u e (x + e) + highHalf u e x) ^ 2) =
      inc2Sq u e / 32 + 3 * inc3Sq u e / 128 :=
  calc ∑ x : A, ((lowHalf u e (x + e) - 2 * highHalf u e x + lowHalf u e x) ^ 2 +
        (highHalf u e (x + e) - 2 * lowHalf u e (x + e) + highHalf u e x) ^ 2)
      = ∑ x : A, refP2 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [lowHalf_shift, highHalf_shift]
          rfl
    _ = ∑ x : A, refQ2 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        sum_stencil_eq u e refP2 refQ2 refT2 refCert2
    _ = inc2Sq u e / 32 + 3 * inc3Sq u e / 128 := by
        unfold inc2Sq inc3Sq refQ2
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_div]

/-- **THE SQUARED THIRD DIFFERENCES OF THE HALVES** are at most `5 inc3Sq / 64`. -/
theorem sum_refine_third_le {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A) :
    ∑ x : A, ((highHalf u e (x + e) - 3 * lowHalf u e (x + e) + 3 * highHalf u e x -
          lowHalf u e x) ^ 2 +
        (lowHalf u e (x + e + e) - 3 * highHalf u e (x + e) + 3 * lowHalf u e (x + e) -
          highHalf u e x) ^ 2) ≤
      5 * inc3Sq u e / 64 :=
  calc ∑ x : A, ((highHalf u e (x + e) - 3 * lowHalf u e (x + e) + 3 * highHalf u e x -
          lowHalf u e x) ^ 2 +
        (lowHalf u e (x + e + e) - 3 * highHalf u e (x + e) + 3 * lowHalf u e (x + e) -
          highHalf u e x) ^ 2)
      = ∑ x : A, refP3 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [lowHalf_shift u e (x + e), lowHalf_shift u e x, highHalf_shift]
          rfl
    _ ≤ ∑ x : A, refQ3 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        sum_stencil_le u e refP3 refQ3 refT3 refCert3
    _ = 5 * inc3Sq u e / 64 := by
        unfold inc3Sq refQ3
        rw [Finset.mul_sum, Finset.sum_div]

/-! ## Section 3. A fine profile with two values in every block of the doubled lattice -/

/-- THE FINE PROFILE WITH TWO VALUES IN EVERY BLOCK along the coordinate `ν`: the fine site of
    the block `x` whose flag of `ν` is true carries `hi x`, the others `lo x`. -/
def refineWith {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (ν : Fin 4) (lo hi : Site4D Nc → ℝ) (y : Site4D Nf) : ℝ :=
  bif ((blockSiteEquiv hNf).symm y).2 ν then hi ((blockSiteEquiv hNf).symm y).1
  else lo ((blockSiteEquiv hNf).symm y).1

theorem refineWith_blockSite {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ν : Fin 4) (lo hi : Site4D Nc → ℝ) (x : Site4D Nc)
    (η : Fin 4 → Bool) :
    refineWith hNf ν lo hi (blockSite4D x η) = bif η ν then hi x else lo x := by
  have h : (blockSiteEquiv hNf).symm (blockSite4D x η) = (x, η) :=
    (blockSiteEquiv hNf).symm_apply_apply (x, η)
  exact congrArg (fun p : Site4D Nc × (Fin 4 → Bool) ↦ bif p.2 ν then hi p.1 else lo p.1) h

/-- A fine profile with two values in every block reads the coordinate `ν` alone if the two
    values do. -/
theorem refineWith_congr {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {lo hi : Site4D Nc → ℝ}
    (hlo : ∀ x x' : Site4D Nc, x ν = x' ν → lo x = lo x')
    (hhi : ∀ x x' : Site4D Nc, x ν = x' ν → hi x = hi x') {y y' : Site4D Nf}
    (h : y ν = y' ν) : refineWith hNf ν lo hi y = refineWith hNf ν lo hi y' := by
  have h1 : ((blockSiteEquiv hNf).symm y).1 ν = ((blockSiteEquiv hNf).symm y').1 ν := by
    change (((y ν).val / 2 : ℕ) : ZMod (Nc ν)) = (((y' ν).val / 2 : ℕ) : ZMod (Nc ν))
    rw [h]
  have h2 : ((blockSiteEquiv hNf).symm y).2 ν = ((blockSiteEquiv hNf).symm y').2 ν := by
    change decide ((y ν).val % 2 = 1) = decide ((y' ν).val % 2 = 1)
    rw [h]
  unfold refineWith
  rw [h2, hlo _ _ h1, hhi _ _ h1]

theorem blockSite4D_coord {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) (η : Fin 4 → Bool) (ν : Fin 4) :
    (blockSite4D (Nf := Nf) x η) ν =
      (dblSite4D (Nf := Nf) x) ν + ((boolStep (η ν) : ℕ) : ZMod (Nf ν)) := rfl

/-- At a fine site whose coordinate `ν` is that of the doubled site of `x` the profile is
    `lo x`. -/
theorem refineWith_of_low {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {lo hi : Site4D Nc → ℝ}
    (hlo : ∀ x x' : Site4D Nc, x ν = x' ν → lo x = lo x')
    (hhi : ∀ x x' : Site4D Nc, x ν = x' ν → hi x = hi x') {x : Site4D Nc} {y : Site4D Nf}
    (h : y ν = (dblSite4D (Nf := Nf) x) ν) : refineWith hNf ν lo hi y = lo x := by
  have h' : y ν = (blockSite4D (Nf := Nf) x (fun _ ↦ false)) ν := by
    rw [h, blockSite4D_coord]
    simp [boolStep]
  exact (refineWith_congr hNf hlo hhi h').trans
    (refineWith_blockSite hNf ν lo hi x (fun _ ↦ false))

/-- At a fine site whose coordinate `ν` is one more than that of the doubled site of `x` the
    profile is `hi x`. -/
theorem refineWith_of_high {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {lo hi : Site4D Nc → ℝ}
    (hlo : ∀ x x' : Site4D Nc, x ν = x' ν → lo x = lo x')
    (hhi : ∀ x x' : Site4D Nc, x ν = x' ν → hi x = hi x') {x : Site4D Nc} {y : Site4D Nf}
    (h : y ν = (dblSite4D (Nf := Nf) x) ν + 1) : refineWith hNf ν lo hi y = hi x := by
  have h' : y ν = (blockSite4D (Nf := Nf) x (fun _ ↦ true)) ν := by
    rw [h, blockSite4D_coord]
    simp [boolStep]
  exact (refineWith_congr hNf hlo hhi h').trans
    (refineWith_blockSite hNf ν lo hi x (fun _ ↦ true))

theorem coordStep_same {N : Fin 4 → ℕ} (ν : Fin 4) : (coordStep ν : Site4D N) ν = 1 := by
  unfold coordStep
  exact Pi.single_eq_same ν 1

/-- One step of the coordinate `ν` adds one to the coordinate `ν`. -/
theorem coord_step {N : Fin 4 → ℕ} {ν : Fin 4} {y : Site4D N} {c : ZMod (N ν)} (h : y ν = c) :
    (y + (coordStep ν : Site4D N)) ν = c + 1 := by
  rw [Pi.add_apply, coordStep_same, h]

/-- The coordinate `ν` of the doubled site of the next coarse site along `ν` is two more. -/
theorem dblSite4D_add_coordStep_coord {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ν : Fin 4) :
    (dblSite4D (Nf := Nf) (x + (coordStep ν : Site4D Nc))) ν =
      (dblSite4D (Nf := Nf) x) ν + 1 + 1 := by
  have e1 : x + coordStep ν = shiftSite4D x ν := (shiftSite4D_eq_add_coordStep x ν).symm
  have e2 : dblSite4D (Nf := Nf) (shiftSite4D x ν) =
      dblSite4D (Nf := Nf) x + coordStep ν + coordStep ν := by
    rw [← dblSite4D_shift_shift hNf x ν, shiftSite4D_eq_add_coordStep,
      shiftSite4D_eq_add_coordStep]
  rw [e1, e2, Pi.add_apply, Pi.add_apply, coordStep_same]

/-- The four values of the fine profile from a fine site of a block whose flag of `ν` is
    false. -/
theorem refine_stencil_low {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {lo hi : Site4D Nc → ℝ}
    (hlo : ∀ x x' : Site4D Nc, x ν = x' ν → lo x = lo x')
    (hhi : ∀ x x' : Site4D Nc, x ν = x' ν → hi x = hi x') (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x : Site4D Nc) {η : Fin 4 → Bool} (hb : η ν = false) :
    Φ (refineWith hNf ν lo hi (blockSite4D x η))
        (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν))
        (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν + coordStep ν))
        (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν + coordStep ν + coordStep ν)) =
      Φ (lo x) (hi x) (lo (x + coordStep ν)) (hi (x + coordStep ν)) := by
  have h0 : (blockSite4D (Nf := Nf) x η) ν = (dblSite4D (Nf := Nf) x) ν := by
    rw [blockSite4D_coord, hb]
    simp [boolStep]
  have h1 := coord_step h0
  have h2 := (coord_step h1).trans (dblSite4D_add_coordStep_coord hNf x ν).symm
  have h3 := coord_step h2
  rw [refineWith_of_low hNf hlo hhi h0, refineWith_of_high hNf hlo hhi h1,
    refineWith_of_low hNf hlo hhi h2, refineWith_of_high hNf hlo hhi h3]

/-- The four values of the fine profile from a fine site of a block whose flag of `ν` is
    true. -/
theorem refine_stencil_high {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {lo hi : Site4D Nc → ℝ}
    (hlo : ∀ x x' : Site4D Nc, x ν = x' ν → lo x = lo x')
    (hhi : ∀ x x' : Site4D Nc, x ν = x' ν → hi x = hi x') (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x : Site4D Nc) {η : Fin 4 → Bool} (hb : η ν = true) :
    Φ (refineWith hNf ν lo hi (blockSite4D x η))
        (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν))
        (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν + coordStep ν))
        (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν + coordStep ν + coordStep ν)) =
      Φ (hi x) (lo (x + coordStep ν)) (hi (x + coordStep ν))
        (lo (x + coordStep ν + coordStep ν)) := by
  have h0 : (blockSite4D (Nf := Nf) x η) ν = (dblSite4D (Nf := Nf) x) ν + 1 := by
    rw [blockSite4D_coord, hb]
    simp [boolStep]
  have h1 := (coord_step h0).trans (dblSite4D_add_coordStep_coord hNf x ν).symm
  have h2 := coord_step h1
  have h3 := (coord_step h2).trans
    (dblSite4D_add_coordStep_coord hNf (x + coordStep ν) ν).symm
  rw [refineWith_of_high hNf hlo hhi h0, refineWith_of_low hNf hlo hhi h1,
    refineWith_of_high hNf hlo hhi h2, refineWith_of_low hNf hlo hhi h3]

/-! ## Section 4. Sums over the fine lattice by blocks -/

theorem card_offsets_true (ν : Fin 4) :
    (Finset.univ.filter fun η : Fin 4 → Bool ↦ η ν = true).card = 8 := by
  fin_cases ν <;> decide

theorem card_offsets_not_true (ν : Fin 4) :
    (Finset.univ.filter fun η : Fin 4 → Bool ↦ ¬η ν = true).card = 8 := by
  fin_cases ν <;> decide

/-- The sum over the sixteen offsets of a function of the flag of one direction. -/
theorem sum_offsets_coord (ν : Fin 4) (B C : ℝ) :
    ∑ η : Fin 4 → Bool, (if η ν = true then B else C) = 8 * B + 8 * C := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_offsets_true,
    card_offsets_not_true, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- The sum of a function of the fine sites is the sum over the blocks of its sums over the
    sixteen sites of a block. -/
theorem sum_fine_eq_sum_blocks {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Site4D Nf → ℝ) :
    ∑ y : Site4D Nf, g y = ∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, g (blockSite4D x η) :=
  calc ∑ y : Site4D Nf, g y
      = ∑ p : Site4D Nc × (Fin 4 → Bool), g (blockSite4D (Nf := Nf) p.1 p.2) :=
        (Equiv.sum_comp (blockSiteEquiv hNf) g).symm
    _ = ∑ x : Site4D Nc, ∑ η : Fin 4 → Bool, g (blockSite4D x η) :=
        Fintype.sum_prod_type' (fun (x : Site4D Nc) (η : Fin 4 → Bool) ↦
          g (blockSite4D (Nf := Nf) x η))

/-- **THE SUM OVER THE FINE LATTICE OF A FUNCTION OF FOUR CONSECUTIVE VALUES OF A FINE PROFILE
    WITH TWO VALUES IN EVERY BLOCK** along `ν` is eight times the sum over the coarse lattice
    of its values on the two runs that start at the low and at the high value of a block. -/
theorem sum_refineWith_stencil {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {lo hi : Site4D Nc → ℝ}
    (hlo : ∀ x x' : Site4D Nc, x ν = x' ν → lo x = lo x')
    (hhi : ∀ x x' : Site4D Nc, x ν = x' ν → hi x = hi x') (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    ∑ y : Site4D Nf, Φ (refineWith hNf ν lo hi y) (refineWith hNf ν lo hi (y + coordStep ν))
        (refineWith hNf ν lo hi (y + coordStep ν + coordStep ν))
        (refineWith hNf ν lo hi (y + coordStep ν + coordStep ν + coordStep ν)) =
      8 * ∑ x : Site4D Nc,
        (Φ (lo x) (hi x) (lo (x + coordStep ν)) (hi (x + coordStep ν)) +
          Φ (hi x) (lo (x + coordStep ν)) (hi (x + coordStep ν))
            (lo (x + coordStep ν + coordStep ν))) := by
  have hblock : ∀ (x : Site4D Nc) (η : Fin 4 → Bool),
      Φ (refineWith hNf ν lo hi (blockSite4D x η))
          (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν))
          (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν + coordStep ν))
          (refineWith hNf ν lo hi (blockSite4D x η + coordStep ν + coordStep ν + coordStep ν)) =
        if η ν = true then
          Φ (hi x) (lo (x + coordStep ν)) (hi (x + coordStep ν))
            (lo (x + coordStep ν + coordStep ν))
        else Φ (lo x) (hi x) (lo (x + coordStep ν)) (hi (x + coordStep ν)) := by
    intro x η
    by_cases hb : η ν = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      exact refine_stencil_high hNf hlo hhi Φ x hb
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      exact refine_stencil_low hNf hlo hhi Φ x (Bool.eq_false_iff.mpr hb)
  rw [sum_fine_eq_sum_blocks hNf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl (fun η _ ↦ hblock x η), sum_offsets_coord]
  ring

/-! ## Section 5. The refinement of a profile and its three sums of squared increments -/

theorem lowHalf_congr {N : Fin 4 → ℕ} {ν : Fin 4} {u : Site4D N → ℝ}
    (hu : ∀ x x' : Site4D N, x ν = x' ν → u x = u x') (x x' : Site4D N) (h : x ν = x' ν) :
    lowHalf u (coordStep ν) x = lowHalf u (coordStep ν) x' := by
  have h1 : (x + (coordStep ν : Site4D N)) ν = (x' + (coordStep ν : Site4D N)) ν := by
    rw [Pi.add_apply, Pi.add_apply, h]
  have h2 : (x - (coordStep ν : Site4D N)) ν = (x' - (coordStep ν : Site4D N)) ν := by
    rw [Pi.sub_apply, Pi.sub_apply, h]
  unfold lowHalf
  rw [hu x x' h, hu _ _ h1, hu _ _ h2]

theorem highHalf_congr {N : Fin 4 → ℕ} {ν : Fin 4} {u : Site4D N → ℝ}
    (hu : ∀ x x' : Site4D N, x ν = x' ν → u x = u x') (x x' : Site4D N) (h : x ν = x' ν) :
    highHalf u (coordStep ν) x = highHalf u (coordStep ν) x' := by
  have h1 : (x + (coordStep ν : Site4D N)) ν = (x' + (coordStep ν : Site4D N)) ν := by
    rw [Pi.add_apply, Pi.add_apply, h]
  have h2 : (x - (coordStep ν : Site4D N)) ν = (x' - (coordStep ν : Site4D N)) ν := by
    rw [Pi.sub_apply, Pi.sub_apply, h]
  unfold highHalf
  rw [hu x x' h, hu _ _ h1, hu _ _ h2]

/-- THE REFINEMENT OF A PROFILE along the coordinate `ν`: the fine site of the block `x` whose
    flag of `ν` is true carries the high half of `u` at `x`, the others the low half. -/
def refineProfile {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (ν : Fin 4) (u : Site4D Nc → ℝ) : Site4D Nf → ℝ :=
  refineWith hNf ν (lowHalf u (coordStep ν)) (highHalf u (coordStep ν))

/-- The refinement of a profile that reads the coordinate `ν` reads the coordinate `ν`. -/
theorem refineProfile_congr {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') {y y' : Site4D Nf} (h : y ν = y' ν) :
    refineProfile hNf ν u y = refineProfile hNf ν u y' :=
  refineWith_congr hNf (lowHalf_congr hu) (highHalf_congr hu) h

/-- **THE SQUARED INCREMENTS OF THE REFINEMENT.** -/
theorem incSq_refineProfile {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    incSq (refineProfile hNf ν u) (coordStep ν) =
      incSq u (coordStep ν) + inc2Sq u (coordStep ν) / 8 + inc3Sq u (coordStep ν) / 32 :=
  calc incSq (refineProfile hNf ν u) (coordStep ν)
      = 8 * ∑ x : Site4D Nc,
          ((highHalf u (coordStep ν) x - lowHalf u (coordStep ν) x) ^ 2 +
            (lowHalf u (coordStep ν) (x + coordStep ν) - highHalf u (coordStep ν) x) ^ 2) :=
        sum_refineWith_stencil hNf (lowHalf_congr hu) (highHalf_congr hu)
          (fun p q _ _ ↦ (q - p) ^ 2)
    _ = incSq u (coordStep ν) + inc2Sq u (coordStep ν) / 8 +
          inc3Sq u (coordStep ν) / 32 := by
        rw [sum_refine_first]
        ring

/-- **THE SQUARED SECOND INCREMENTS OF THE REFINEMENT.** -/
theorem inc2Sq_refineProfile {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    inc2Sq (refineProfile hNf ν u) (coordStep ν) =
      inc2Sq u (coordStep ν) / 4 + 3 * inc3Sq u (coordStep ν) / 16 :=
  calc inc2Sq (refineProfile hNf ν u) (coordStep ν)
      = 8 * ∑ x : Site4D Nc,
          ((lowHalf u (coordStep ν) (x + coordStep ν) - 2 * highHalf u (coordStep ν) x +
              lowHalf u (coordStep ν) x) ^ 2 +
            (highHalf u (coordStep ν) (x + coordStep ν) -
              2 * lowHalf u (coordStep ν) (x + coordStep ν) +
                highHalf u (coordStep ν) x) ^ 2) :=
        sum_refineWith_stencil hNf (lowHalf_congr hu) (highHalf_congr hu)
          (fun p q r _ ↦ (r - 2 * q + p) ^ 2)
    _ = inc2Sq u (coordStep ν) / 4 + 3 * inc3Sq u (coordStep ν) / 16 := by
        rw [sum_refine_second]
        ring

/-- **THE SQUARED THIRD INCREMENTS OF THE REFINEMENT** are at most five eighths of those of the
    profile. -/
theorem inc3Sq_refineProfile_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4}
    {u : Site4D Nc → ℝ} (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    inc3Sq (refineProfile hNf ν u) (coordStep ν) ≤ 5 * inc3Sq u (coordStep ν) / 8 :=
  calc inc3Sq (refineProfile hNf ν u) (coordStep ν)
      = 8 * ∑ x : Site4D Nc,
          ((highHalf u (coordStep ν) (x + coordStep ν) -
                3 * lowHalf u (coordStep ν) (x + coordStep ν) +
                  3 * highHalf u (coordStep ν) x - lowHalf u (coordStep ν) x) ^ 2 +
            (lowHalf u (coordStep ν) (x + coordStep ν + coordStep ν) -
                3 * highHalf u (coordStep ν) (x + coordStep ν) +
                  3 * lowHalf u (coordStep ν) (x + coordStep ν) -
                    highHalf u (coordStep ν) x) ^ 2) :=
        sum_refineWith_stencil hNf (lowHalf_congr hu) (highHalf_congr hu)
          (fun p q r s ↦ (s - 3 * r + 3 * q - p) ^ 2)
    _ ≤ 8 * (5 * inc3Sq u (coordStep ν) / 64) :=
        mul_le_mul_of_nonneg_left (sum_refine_third_le u (coordStep ν)) (by norm_num)
    _ = 5 * inc3Sq u (coordStep ν) / 8 := by ring

/-- THE BOUND OF A PROFILE: its squared increments plus a sixth of its squared second and of
    its squared third increments. -/
def profileBound {A : Type*} [AddCommGroup A] [Fintype A] (g : A → ℝ) (e : A) : ℝ :=
  incSq g e + inc2Sq g e / 6 + inc3Sq g e / 6

/-- **THE BOUND OF THE REFINEMENT IS AT MOST THE BOUND OF THE PROFILE.** -/
theorem profileBound_refineProfile_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4}
    {u : Site4D Nc → ℝ} (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    profileBound (refineProfile hNf ν u) (coordStep ν) ≤ profileBound u (coordStep ν) := by
  have h3 := inc3Sq_refineProfile_le hNf hu
  unfold profileBound
  rw [incSq_refineProfile hNf hu, inc2Sq_refineProfile hNf hu]
  linarith

/-! ## Section 6. The pair sums of the refinement, and the form of `J` block steps from above -/

/-- The pair sums of the refinement of a profile are the profile. -/
theorem profilePairSum_refineProfile {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    profilePairSum ν (refineProfile hNf ν u) = u := by
  funext x
  have hlow : refineProfile hNf ν u (dblSite4D (Nf := Nf) x) = lowHalf u (coordStep ν) x :=
    refineWith_of_low hNf (lowHalf_congr hu) (highHalf_congr hu) rfl
  have hhigh : refineProfile hNf ν u (dblSite4D (Nf := Nf) x + coordStep ν) =
      highHalf u (coordStep ν) x :=
    refineWith_of_high hNf (lowHalf_congr hu) (highHalf_congr hu) (coord_step rfl)
  unfold profilePairSum
  rw [hlow, hhigh, lowHalf_add_highHalf]

/-- **THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE OF ONE COORDINATE IS AT MOST THE BOUND OF
    THE PROFILE, AT EVERY DEPTH.** With positive sharpnesses and a real profile `u` of the
    direction `μ` that reads the coordinate `ν ≠ μ` alone:

        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u)
          ≤ incSq u e + inc2Sq u e / 6 + inc3Sq u e / 6,   e = coordStep ν. -/
theorem iterBlockSchurForm4D_real_profile_le {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k)
    {μ ν : Fin 4} (hne : μ ≠ ν) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (u : Site4D Nc → ℝ),
      (∀ x y : Site4D Nc, x ν = y ν → u x = u y) →
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) ≤
          profileBound u (coordStep ν) := by
  intro J
  induction J with
  | zero =>
    intro Nc _ u hu
    have h2 : 0 ≤ inc2Sq u (coordStep ν) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 := inc3Sq_nonneg u (coordStep ν)
    change coarseCurlForm (profileFieldE μ u) ≤ profileBound u (coordStep ν)
    rw [coarseCurlForm_profileFieldE hne hu, sum_norm_sq_increment_eq_incSq]
    unfold profileBound
    linarith
  | succ J ih =>
    intro Nc _ u hu
    have hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
    have hw : ∀ y y' : Site4D (scaleBox4D 1 Nc), y ν = y' ν →
        refineProfile hNf ν u y = refineProfile hNf ν u y' :=
      fun _ _ h ↦ refineProfile_congr hNf hu h
    have h1 := iterBlockSchurForm4D_succ_profile_le (E := ℝ) ha J Nc hne hw
    rw [profilePairSum_refineProfile hNf hu] at h1
    have h2 := ih (scaleBox4D 1 Nc) (refineProfile hNf ν u) hw
    have h3 := profileBound_refineProfile_le hNf hu
    exact h1.trans (h2.trans h3)

/-- **THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE OF ONE COORDINATE FROM BOTH SIDES, AT EVERY
    DEPTH.** With sharpnesses at least `amin > 0`, a real profile `u` of the direction `μ` that
    reads the coordinate `ν ≠ μ` alone and every `s > 0`:

        (1 - s) incSq u e - ((1 + 1/s) 10533 + 36 / (19 amin)) inc2Sq u e
          ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u)
          ≤ incSq u e + inc2Sq u e / 6 + inc3Sq u e / 6,   e = coordStep ν. -/
theorem iterBlockSchurForm4D_real_profile_two_sided {aSeq : ℕ → ℝ} {amin : ℝ}
    (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {μ ν : Fin 4} (hne : μ ≠ ν) {u : Site4D Nc → ℝ}
    (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) {s : ℝ} (hs : 0 < s) :
    (1 - s) * incSq u (coordStep ν) -
          ((1 + 1 / s) * 10533 + 36 / (19 * amin)) * inc2Sq u (coordStep ν) ≤
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) ∧
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) ≤
        incSq u (coordStep ν) + inc2Sq u (coordStep ν) / 6 + inc3Sq u (coordStep ν) / 6 :=
  ⟨iterBlockSchurForm4D_real_profile_ge hamin ha J Nc hne hu hs,
    iterBlockSchurForm4D_real_profile_le (fun k ↦ hamin.trans_le (ha k)) hne J Nc u hu⟩

end

end Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D
