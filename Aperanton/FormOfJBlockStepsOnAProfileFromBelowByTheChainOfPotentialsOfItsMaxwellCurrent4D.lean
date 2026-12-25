/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D
import Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
import Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
/-!
# The form of J block steps on a profile from below, by the chain of potentials of its current

Namespace
`Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`PotChain`, `potChain_zero`, `potChain_succ`, `isPotential_of_potChain`, `IsPull`,
`IsPotential`, `linkPair`, `curlPair`, `curlPair_self` of root 2499; `stapAvg` of root 2477;
`linStapledPath`, `linFwdTrans`, `linLongTwoStep` of root 485 and its private lemma
`shiftSite4D_blockSite4D_of_false`; `sum_cube_split` of root 1544; `compBound`,
`compBound_le` of root 2524; `profileFieldE`, `profileLap`, `linkPair_profileFieldE`,
`linkNormSq_profileFieldE`, `linkPair_profileLap_eq_curlPair`,
`coarseCurlForm_profileFieldE`, `sum_norm_sq_increment_eq_incSq`,
`sum_norm_sq_profileLap_eq_inc2Sq` of root 2531; `linStapledPath_unfold`,
`faceOffsets4D_flag`, `card_orders_of_four` of root 2537; `refineWith`,
`sum_refineWith_stencil`, `sum_stencil_eq`, `sum_fine_eq_sum_blocks`, `inc3Sq`,
`iterBlockSchurForm4D_real_profile_le` of root 2543; `incSq`, `inc2Sq` of root 1177;
`iterBlockSchurForm4D` of root 872.

## What it proves

1. `dualLow u e x = u x / 2 - (u x - u (x - e)) / 8` and
   `dualHigh u e x = u x / 2 + (u (x + e) - u x) / 8`, THE TWO DUAL HALVES of a value.
   `sum_dual_first`, `sum_dual_second`: for the run low, high, low, high, ... along `e` the
   sum of the squared first differences is `incSq / 8 - inc2Sq / 64` and of the squared second
   differences `inc2Sq / 32`.
2. `dualRefine hNf ν u`: THE DUAL REFINEMENT of a profile, the fine profile with the two dual
   halves in every block. `incSq_dualRefine`, `inc2Sq_dualRefine`:

       incSq (dualRefine u) = incSq u - inc2Sq u / 8,   inc2Sq (dualRefine u) = inc2Sq u / 4.

   `spreadEighth hNf ν g`: a profile spread over the sites of the blocks, divided by eight.
   `profileLap_dualRefine`: THE SECOND INCREMENTS OF THE DUAL REFINEMENT ARE THE SECOND
   INCREMENTS OF THE PROFILE, SPREAD AND DIVIDED BY EIGHT.
3. `transSum`, `stapAvg_dir_eq`: the stapled average of a real field at a link of the
   direction `μ` is the difference of the transport sums at the two ends over 192, plus an
   eighth of the sum of the sixteen fine links of the direction `μ` of the block.
   `sum_stapAvg_mul_profile`, `isPull_profileFieldE`: THE PULL OF THE CURRENT OF A PROFILE that
   reads the coordinate `ν ≠ μ` alone, through the stapled average, is the current of the
   profile spread over the sites of the blocks, divided by eight.
4. `dualGain J = (1 - 4^(-J)) / 6` (`dualGain_eq`, `dualGain_nonneg`, `dualGain_le`).
   `exists_potChain_profile`: THE CHAIN OF THE POTENTIALS OF THE MAXWELL CURRENT OF A PROFILE,
   AT EVERY DEPTH, with the value
   `incSq u e - dualGain J * inc2Sq u e + compBound (1/4) aSeq J * inc2Sq u e`.
5. `iterBlockSchurForm4D_real_profile_ge_sharp`: THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE
   OF ONE COORDINATE FROM BELOW, AT EVERY DEPTH, for positive sharpnesses:

       incSq u e + (dualGain J - compBound (1/4) aSeq J) inc2Sq u e
         ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u).

   `compBound_quarter_le` (the compliances are at most `4 / (3 amin)`),
   `compBound_quarter_le_dualGain` (at most the gain, for sharpnesses at least `8`).
   `iterBlockSchurForm4D_real_profile_two_sided_sharp`: with sharpnesses at least `amin > 0`:

       incSq u e - (4 / (3 amin)) inc2Sq u e
         ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u)
         ≤ incSq u e + inc2Sq u e / 6 + inc3Sq u e / 6.

   `iterBlockSchurForm4D_real_profile_ge_incSq`: with sharpnesses at least `8` the form of
   every depth on a profile is at least `incSq u e`.

## The row

Root 2499 holds the dual of the form of `J` block steps: a chain of potentials of a current
bounds the form from below at every field (`isPotential_of_potChain`). Root 2531 reads the
bound of root 2524 on profiles: the coefficient `1 - s`, with the constant `10533` in front of
the squared second increments. Here the chain of a profile is written in closed form. The
Maxwell current of a profile is the profile of its second increments (root 2531); its pull
through the stapled average is that profile spread over the blocks and divided by eight; and
the spread profile is again the profile of the second increments of a profile, the dual
refinement. So the chain of every depth exists with an explicit value, and the form of every
depth on a profile is at least its squared increments with the coefficient ONE plus
`dualGain J - compBound` times its squared second increments: no loss of the first order in
the wave number and no constant of the stapled reading. With the upper side of root 2543
the form on a profile is its squared increments up to its squared second and third
increments, from both sides, at every depth. A search by name over the statement index of
07:28 finds no pull of a current in closed form and no chain of potentials of a given current.

## The constants at the values the hypotheses force

On the mode `cos (2 π x / n)` with `λ = 2 - 2 cos (2 π / n)` the lower side is
`incSq (1 - 4 λ / (3 amin))` and the upper side `incSq (1 + λ / 6 + λ² / 6)`. At `amin = 8`
the lower factor is at least one. At `amin = 1` it is positive from `n = 8` on and `0.99` at
`n = 73`. At `amin = 10⁻¹⁷` (the sharpness of root 852 in the units of the stiffness) it is
positive for `λ < 7.5 · 10⁻¹⁸`, a side above `2.3 · 10⁹`, and `0.99` at a side `2.3 · 10¹⁰`
(desk values in floating point, `desk_1224/nt_numbers.cjs`). The gain: `dualGain 1 = 1/8`,
`dualGain 2 = 5/32`, its limit `1/6`. At a constant sharpness `a` the coefficient of the
squared second increments is `(1 - 4^(-J)) (1/6 - 4 / (3 a))`.

## The controls

A numerical check of the dual refinement on circles of 3 to 11 points
(`desk_1224/dual_check.cjs`: the second increments of the refinement against the spread ones
to `10⁻¹⁵`, the two sums to `10⁻¹³`, the two certificates at random reals to `10⁻¹³`, the
recursion of the gain against its closed form). At the depth zero the statement is
`incSq ≤ incSq`. A constant profile: `0 ≤ Q_J`. At the constant sharpness `8` the gain and the
compliances are equal at every depth.

## The field it works towards

The stiffness of the classical potential of a level from both sides, with the coefficient one
(the member `c0_norm` of the class of a level and the classical part of the step of C2,
`wall2_1221/PLAN.md` sections 24.61 to 24.63), which the chart modulus of the weight of every
level reads (parts (d1), (d2) of the rung theorem, the plan of the seven statements,
section 3), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D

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
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (coordStep sum_add_right_eq incSq inc2Sq)
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D (profileField)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (sum_cube_split)
open private shiftSite4D_blockSite4D_of_false from Aperanton.OneLoopBackgroundDetShift4D

/-! ## Section 1. The two dual halves of a value, and the two sums of the dual refinement -/

/-- The low dual half of a value, from the value before it. -/
def dLo (m z : ℝ) : ℝ := z / 2 - (z - m) / 8

/-- The high dual half of a value, from the value after it. -/
def dHi (z p : ℝ) : ℝ := z / 2 + (p - z) / 8

/-- THE LOW DUAL HALF of `u` at `x` along `e`: half the value less an eighth of the increment
    that arrives at `x`. -/
def dualLow {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) : ℝ := dLo (u (x - e)) (u x)

/-- THE HIGH DUAL HALF of `u` at `x` along `e`: half the value plus an eighth of the increment
    that leaves `x`. -/
def dualHigh {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) : ℝ := dHi (u x) (u (x + e))

theorem dualLow_shift {A : Type*} [AddCommGroup A] (u : A → ℝ) (e x : A) :
    dualLow u e (x + e) = dLo (u x) (u (x + e)) := by
  unfold dualLow
  rw [add_sub_cancel_right]

/-- The squared first differences of the dual halves, on five consecutive values. -/
def dualP1 (a b c _ _ : ℝ) : ℝ := (dHi b c - dLo a b) ^ 2 + (dLo b c - dHi b c) ^ 2

def dualQ1 (_ b c d _ : ℝ) : ℝ := (c - b) ^ 2 / 8 - (d - 2 * c + b) ^ 2 / 64

def dualT1 (a b c _ : ℝ) : ℝ := (-(b - a) ^ 2 - 2 * ((b - a) * (c - b)) + (c - b) ^ 2) / 64

theorem dualCert1 (a b c d f : ℝ) :
    dualP1 a b c d f = dualQ1 a b c d f + (dualT1 b c d f - dualT1 a b c d) := by
  unfold dualP1 dualQ1 dualT1 dLo dHi
  ring

/-- The squared second differences of the dual halves, on five consecutive values. -/
def dualP2 (a b c d _ : ℝ) : ℝ :=
  (dLo b c - 2 * dHi b c + dLo a b) ^ 2 + (dHi c d - 2 * dLo b c + dHi b c) ^ 2

def dualQ2 (_ b c d _ : ℝ) : ℝ := (d - 2 * c + b) ^ 2 / 32

def dualT2 (a b c _ : ℝ) : ℝ := -(c - 2 * b + a) ^ 2 / 64

theorem dualCert2 (a b c d f : ℝ) :
    dualP2 a b c d f = dualQ2 a b c d f + (dualT2 b c d f - dualT2 a b c d) := by
  unfold dualP2 dualQ2 dualT2 dLo dHi
  ring

/-- **THE SQUARED FIRST DIFFERENCES OF THE DUAL HALVES**: `incSq / 8 - inc2Sq / 64`. -/
theorem sum_dual_first {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A) :
    ∑ x : A, ((dualHigh u e x - dualLow u e x) ^ 2 +
        (dualLow u e (x + e) - dualHigh u e x) ^ 2) =
      incSq u e / 8 - inc2Sq u e / 64 :=
  calc ∑ x : A, ((dualHigh u e x - dualLow u e x) ^ 2 +
        (dualLow u e (x + e) - dualHigh u e x) ^ 2)
      = ∑ x : A, dualP1 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [dualLow_shift]
          rfl
    _ = ∑ x : A, dualQ1 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        sum_stencil_eq u e dualP1 dualQ1 dualT1 dualCert1
    _ = incSq u e / 8 - inc2Sq u e / 64 := by
        unfold incSq inc2Sq dualQ1
        rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]

/-- **THE SQUARED SECOND DIFFERENCES OF THE DUAL HALVES**: `inc2Sq / 32`. -/
theorem sum_dual_second {A : Type*} [AddCommGroup A] [Fintype A] (u : A → ℝ) (e : A) :
    ∑ x : A, ((dualLow u e (x + e) - 2 * dualHigh u e x + dualLow u e x) ^ 2 +
        (dualHigh u e (x + e) - 2 * dualLow u e (x + e) + dualHigh u e x) ^ 2) =
      inc2Sq u e / 32 :=
  calc ∑ x : A, ((dualLow u e (x + e) - 2 * dualHigh u e x + dualLow u e x) ^ 2 +
        (dualHigh u e (x + e) - 2 * dualLow u e (x + e) + dualHigh u e x) ^ 2)
      = ∑ x : A, dualP2 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [dualLow_shift]
          rfl
    _ = ∑ x : A, dualQ2 (u (x - e)) (u x) (u (x + e)) (u (x + e + e)) (u (x + e + e + e)) :=
        sum_stencil_eq u e dualP2 dualQ2 dualT2 dualCert2
    _ = inc2Sq u e / 32 := by
        unfold inc2Sq dualQ2
        rw [Finset.sum_div]

/-! ## Section 2. The dual refinement of a profile and the profile of its second increments -/

theorem dualLow_congr {N : Fin 4 → ℕ} {ν : Fin 4} {u : Site4D N → ℝ}
    (hu : ∀ x x' : Site4D N, x ν = x' ν → u x = u x') (x x' : Site4D N) (h : x ν = x' ν) :
    dualLow u (coordStep ν) x = dualLow u (coordStep ν) x' := by
  have h2 : (x - (coordStep ν : Site4D N)) ν = (x' - (coordStep ν : Site4D N)) ν := by
    rw [Pi.sub_apply, Pi.sub_apply, h]
  unfold dualLow
  rw [hu x x' h, hu _ _ h2]

theorem dualHigh_congr {N : Fin 4 → ℕ} {ν : Fin 4} {u : Site4D N → ℝ}
    (hu : ∀ x x' : Site4D N, x ν = x' ν → u x = u x') (x x' : Site4D N) (h : x ν = x' ν) :
    dualHigh u (coordStep ν) x = dualHigh u (coordStep ν) x' := by
  have h1 : (x + (coordStep ν : Site4D N)) ν = (x' + (coordStep ν : Site4D N)) ν := by
    rw [Pi.add_apply, Pi.add_apply, h]
  unfold dualHigh
  rw [hu x x' h, hu _ _ h1]

theorem profileLap_congr {N : Fin 4 → ℕ} {ν : Fin 4} {u : Site4D N → ℝ}
    (hu : ∀ x x' : Site4D N, x ν = x' ν → u x = u x') (x x' : Site4D N) (h : x ν = x' ν) :
    profileLap ν u x = profileLap ν u x' := by
  have h1 : (x + (coordStep ν : Site4D N)) ν = (x' + (coordStep ν : Site4D N)) ν := by
    rw [Pi.add_apply, Pi.add_apply, h]
  have h2 : (x - (coordStep ν : Site4D N)) ν = (x' - (coordStep ν : Site4D N)) ν := by
    rw [Pi.sub_apply, Pi.sub_apply, h]
  unfold profileLap
  rw [hu x x' h, hu _ _ h1, hu _ _ h2]

/-- THE DUAL REFINEMENT OF A PROFILE along the coordinate `ν`: the fine site of the block `x`
    whose flag of `ν` is true carries the high dual half of `u` at `x`, the others the low
    dual half. -/
def dualRefine {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (ν : Fin 4) (u : Site4D Nc → ℝ) : Site4D Nf → ℝ :=
  refineWith hNf ν (dualLow u (coordStep ν)) (dualHigh u (coordStep ν))

theorem dualRefine_congr {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') {y y' : Site4D Nf} (h : y ν = y' ν) :
    dualRefine hNf ν u y = dualRefine hNf ν u y' :=
  refineWith_congr hNf (dualLow_congr hu) (dualHigh_congr hu) h

/-- **THE SQUARED INCREMENTS OF THE DUAL REFINEMENT.** -/
theorem incSq_dualRefine {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    incSq (dualRefine hNf ν u) (coordStep ν) =
      incSq u (coordStep ν) - inc2Sq u (coordStep ν) / 8 :=
  calc incSq (dualRefine hNf ν u) (coordStep ν)
      = 8 * ∑ x : Site4D Nc,
          ((dualHigh u (coordStep ν) x - dualLow u (coordStep ν) x) ^ 2 +
            (dualLow u (coordStep ν) (x + coordStep ν) - dualHigh u (coordStep ν) x) ^ 2) :=
        sum_refineWith_stencil hNf (dualLow_congr hu) (dualHigh_congr hu)
          (fun p q _ _ ↦ (q - p) ^ 2)
    _ = incSq u (coordStep ν) - inc2Sq u (coordStep ν) / 8 := by
        rw [sum_dual_first]
        ring

/-- **THE SQUARED SECOND INCREMENTS OF THE DUAL REFINEMENT.** -/
theorem inc2Sq_dualRefine {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    inc2Sq (dualRefine hNf ν u) (coordStep ν) = inc2Sq u (coordStep ν) / 4 :=
  calc inc2Sq (dualRefine hNf ν u) (coordStep ν)
      = 8 * ∑ x : Site4D Nc,
          ((dualLow u (coordStep ν) (x + coordStep ν) - 2 * dualHigh u (coordStep ν) x +
              dualLow u (coordStep ν) x) ^ 2 +
            (dualHigh u (coordStep ν) (x + coordStep ν) -
              2 * dualLow u (coordStep ν) (x + coordStep ν) +
                dualHigh u (coordStep ν) x) ^ 2) :=
        sum_refineWith_stencil hNf (dualLow_congr hu) (dualHigh_congr hu)
          (fun p q r _ ↦ (r - 2 * q + p) ^ 2)
    _ = inc2Sq u (coordStep ν) / 4 := by
        rw [sum_dual_second]
        ring

/-- A profile of the coarse lattice spread over the sites of the blocks, divided by eight. -/
def spreadEighth {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (ν : Fin 4) (g : Site4D Nc → ℝ) : Site4D Nf → ℝ :=
  refineWith hNf ν (fun x ↦ g x / 8) (fun x ↦ g x / 8)

theorem spreadEighth_blockSite {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ν : Fin 4) (g : Site4D Nc → ℝ) (x : Site4D Nc)
    (η : Fin 4 → Bool) : spreadEighth hNf ν g (blockSite4D x η) = g x / 8 := by
  have h := refineWith_blockSite hNf ν (fun x ↦ g x / 8) (fun x ↦ g x / 8) x η
  cases hb : η ν
  · rw [hb] at h
    exact h
  · rw [hb] at h
    exact h

/-- **THE SECOND INCREMENTS OF THE DUAL REFINEMENT** are the second increments of the profile
    spread over the sites of the blocks, divided by eight. -/
theorem profileLap_dualRefine {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {u : Site4D Nc → ℝ}
    (hu : ∀ x x' : Site4D Nc, x ν = x' ν → u x = u x') :
    profileLap ν (dualRefine hNf ν u) = spreadEighth hNf ν (profileLap ν u) := by
  have hlo := dualLow_congr hu
  have hhi := dualHigh_congr hu
  have hg : ∀ x x' : Site4D Nc, x ν = x' ν →
      (fun x ↦ profileLap ν u x / 8) x = (fun x ↦ profileLap ν u x / 8) x' := by
    intro x x' h
    change profileLap ν u x / 8 = profileLap ν u x' / 8
    rw [profileLap_congr hu x x' h]
  funext y'
  obtain ⟨⟨x, η⟩, hy⟩ := (blockSiteEquiv hNf).surjective (y' - coordStep ν)
  have hy1 : blockSite4D (Nf := Nf) x η = y' - coordStep ν := hy
  have e : y' = blockSite4D (Nf := Nf) x η + coordStep ν := by
    rw [hy1, sub_add_cancel]
  rw [e]
  have hL : profileLap ν (dualRefine hNf ν u) (blockSite4D (Nf := Nf) x η + coordStep ν) =
      (dualRefine hNf ν u (blockSite4D (Nf := Nf) x η + coordStep ν) -
          dualRefine hNf ν u (blockSite4D (Nf := Nf) x η + coordStep ν + coordStep ν)) -
        (dualRefine hNf ν u (blockSite4D (Nf := Nf) x η) -
          dualRefine hNf ν u (blockSite4D (Nf := Nf) x η + coordStep ν)) := by
    unfold profileLap
    rw [add_sub_cancel_right]
  by_cases hb : η ν = true
  · have hs := refine_stencil_high hNf hlo hhi (fun p q r _ ↦ (q - r) - (p - q)) x hb
    have h0 : (blockSite4D (Nf := Nf) x η) ν = (dblSite4D (Nf := Nf) x) ν + 1 := by
      rw [blockSite4D_coord, hb]
      simp [boolStep]
    have h1 := (coord_step h0).trans (dblSite4D_add_coordStep_coord hNf x ν).symm
    have hR : spreadEighth hNf ν (profileLap ν u) (blockSite4D (Nf := Nf) x η + coordStep ν) =
        profileLap ν u (x + coordStep ν) / 8 := refineWith_of_low hNf hg hg h1
    have hval : (dualLow u (coordStep ν) (x + coordStep ν) -
          dualHigh u (coordStep ν) (x + coordStep ν)) -
        (dualHigh u (coordStep ν) x - dualLow u (coordStep ν) (x + coordStep ν)) =
          profileLap ν u (x + coordStep ν) / 8 := by
      rw [dualLow_shift]
      unfold dualHigh profileLap dLo dHi
      rw [add_sub_cancel_right]
      ring
    rw [hL, hR, ← hval]
    exact hs
  · have hb' : η ν = false := Bool.eq_false_iff.mpr hb
    have hs := refine_stencil_low hNf hlo hhi (fun p q r _ ↦ (q - r) - (p - q)) x hb'
    have h0 : (blockSite4D (Nf := Nf) x η) ν = (dblSite4D (Nf := Nf) x) ν := by
      rw [blockSite4D_coord, hb']
      simp [boolStep]
    have h1 := coord_step h0
    have hR : spreadEighth hNf ν (profileLap ν u) (blockSite4D (Nf := Nf) x η + coordStep ν) =
        profileLap ν u x / 8 := refineWith_of_high hNf hg hg h1
    have hval : (dualHigh u (coordStep ν) x - dualLow u (coordStep ν) (x + coordStep ν)) -
        (dualLow u (coordStep ν) x - dualHigh u (coordStep ν) x) = profileLap ν u x / 8 := by
      rw [dualLow_shift]
      unfold dualLow dualHigh profileLap dLo dHi
      ring
    rw [hL, hR, ← hval]
    exact hs

/-! ## Section 3. The pull of the current of a profile through the stapled average -/

/-- The sum over the offsets of a face and the orders of the transports from the doubled
    site. -/
def transSum {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (μ : Fin 4) (x : Site4D Nc) : ℝ :=
  ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), linFwdTrans A (dblSite4D (Nf := Nf) x) η σ

/-- The stapled average of a real field at a link of the direction `μ`: the difference of the
    transport sums at the two ends over 192, plus an eighth of the sum of the sixteen fine
    links of the direction `μ` of the block. -/
theorem stapAvg_dir_eq {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ) (μ : Fin 4) (x : Site4D Nc) :
    stapAvg (Nc := Nc) A (x, μ) =
      (1 / 192 : ℝ) * (transSum A μ x - transSum A μ (shiftSite4D x μ)) +
        (1 / 8 : ℝ) * ∑ η' : Fin 4 → Bool, A (blockSite4D (Nf := Nf) x η', μ) := by
  have hval : stapAvg (Nc := Nc) A (x, μ) =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        linStapledPath A (x, μ) η σ := rfl
  have hpath : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath A (x, μ) η σ =
        linFwdTrans A (dblSite4D (Nf := Nf) x) η σ +
            (A (blockSite4D (Nf := Nf) x η, μ) +
              A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ)) -
          linFwdTrans A (dblSite4D (Nf := Nf) (shiftSite4D x μ)) η σ := by
    intro η hη σ
    have hημ : η μ = false := faceOffsets4D_flag hη
    have hlong : linLongTwoStep A (blockSite4D (Nf := Nf) x η) μ =
        A (blockSite4D (Nf := Nf) x η, μ) +
          A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ) := by
      unfold linLongTwoStep
      rw [shiftSite4D_blockSite4D_of_false x hημ]
    rw [linStapledPath_unfold, hlong]
  have hin : ∀ η ∈ faceOffsets4D μ,
      ∑ σ : Equiv.Perm (Fin 4), linStapledPath A (x, μ) η σ =
        (∑ σ : Equiv.Perm (Fin 4), linFwdTrans A (dblSite4D (Nf := Nf) x) η σ) +
            24 * (A (blockSite4D (Nf := Nf) x η, μ) +
              A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ)) -
          ∑ σ : Equiv.Perm (Fin 4),
            linFwdTrans A (dblSite4D (Nf := Nf) (shiftSite4D x μ)) η σ := by
    intro η hη
    rw [Finset.sum_congr rfl (fun σ _ ↦ hpath η hη σ), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_orders_of_four,
      nsmul_eq_mul]
    norm_num
  have hcube : ∑ η' : Fin 4 → Bool, A (blockSite4D (Nf := Nf) x η', μ) =
      ∑ η ∈ faceOffsets4D μ, (A (blockSite4D (Nf := Nf) x η, μ) +
        A (blockSite4D (Nf := Nf) x (Function.update η μ true), μ)) :=
    sum_cube_split μ (fun η' : Fin 4 → Bool ↦ A (blockSite4D (Nf := Nf) x η', μ))
  have hsum : ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), linStapledPath A (x, μ) η σ =
      transSum A μ x + 24 * ∑ η' : Fin 4 → Bool, A (blockSite4D (Nf := Nf) x η', μ) -
        transSum A μ (shiftSite4D x μ) := by
    rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcube]
    rfl
  rw [hval, smul_eq_mul, hsum]
  ring

/-- **THE SUM OF THE STAPLED AVERAGE OF A REAL FIELD AGAINST A PROFILE** of the direction `μ`
    that reads the coordinate `ν ≠ μ` alone is the sum of the field against the profile spread
    over the sites of the blocks, divided by eight. -/
theorem sum_stapAvg_mul_profile {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {μ ν : Fin 4} (hne : μ ≠ ν) {g : Site4D Nc → ℝ}
    (hg : ∀ x x' : Site4D Nc, x ν = x' ν → g x = g x') (A : Link4D Nf → ℝ) :
    ∑ x : Site4D Nc, stapAvg (Nc := Nc) A (x, μ) * g x =
      ∑ y : Site4D Nf, A (y, μ) * spreadEighth hNf ν g y := by
  have hR : ∑ y : Site4D Nf, A (y, μ) * spreadEighth hNf ν g y =
      ∑ x : Site4D Nc,
        (1 / 8 : ℝ) * (∑ η' : Fin 4 → Bool, A (blockSite4D (Nf := Nf) x η', μ)) * g x := by
    rw [sum_fine_eq_sum_blocks hNf]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [spreadEighth_blockSite]
    rw [← Finset.sum_mul]
    ring
  have hshift : ∑ x : Site4D Nc, transSum (Nf := Nf) A μ (shiftSite4D x μ) * g x =
      ∑ x : Site4D Nc, transSum (Nf := Nf) A μ x * g x := by
    have h1 : ∑ x : Site4D Nc,
        transSum (Nf := Nf) A μ (x + coordStep μ) * g (x + coordStep μ) =
          ∑ x : Site4D Nc, transSum (Nf := Nf) A μ x * g x :=
      sum_add_right_eq (fun x : Site4D Nc ↦ transSum (Nf := Nf) A μ x * g x) (coordStep μ)
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcoord : (x + (coordStep μ : Site4D Nc)) ν = x ν := by
      rw [Pi.add_apply, coordStep_apply_ne hne.symm, add_zero]
    rw [shiftSite4D_eq_add_coordStep, hg (x + coordStep μ) x hcoord]
  have hL : ∀ x : Site4D Nc, stapAvg (Nc := Nc) A (x, μ) * g x =
      (1 / 192 : ℝ) * (transSum (Nf := Nf) A μ x * g x -
          transSum (Nf := Nf) A μ (shiftSite4D x μ) * g x) +
        (1 / 8 : ℝ) * (∑ η' : Fin 4 → Bool, A (blockSite4D (Nf := Nf) x η', μ)) * g x := by
    intro x
    rw [stapAvg_dir_eq A μ x]
    ring
  rw [hR, Finset.sum_congr rfl (fun x _ ↦ hL x), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hshift, sub_self, mul_zero, zero_add]

/-- **THE PULL OF THE CURRENT OF A PROFILE.** For a real profile `g` of the direction `μ` of the
    coarse lattice that reads the coordinate `ν ≠ μ` alone, the pull of its current through the
    stapled average is the current of the profile spread over the sites of the blocks, divided
    by eight. -/
theorem isPull_profileFieldE {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {μ ν : Fin 4} (hne : μ ≠ ν) {g : Site4D Nc → ℝ}
    (hg : ∀ x x' : Site4D Nc, x ν = x' ν → g x = g x') :
    IsPull (profileFieldE μ g) (profileFieldE μ (spreadEighth hNf ν g)) := by
  intro A
  rw [linkPair_profileFieldE, linkPair_profileFieldE]
  simp only [RCLike.inner_apply, conj_trivial]
  exact (sum_stapAvg_mul_profile hNf hne hg A).symm

/-! ## Section 4. The chain of the potentials of the Maxwell current of a profile -/

/-- THE GAIN OF THE DUAL CHAIN at the depth `J`: `(1 - 4^(-J)) / 6`. -/
def dualGain : ℕ → ℝ
  | 0 => 0
  | J + 1 => 1 / 8 + dualGain J / 4

theorem dualGain_zero : dualGain 0 = 0 := by
  simp only [dualGain]

theorem dualGain_succ (J : ℕ) : dualGain (J + 1) = 1 / 8 + dualGain J / 4 := by
  simp only [dualGain]

theorem dualGain_eq : ∀ J : ℕ, dualGain J = (1 - (1 / 4 : ℝ) ^ J) / 6
  | 0 => by
      rw [dualGain_zero, pow_zero, sub_self, zero_div]
  | J + 1 => by
      rw [dualGain_succ, dualGain_eq J, pow_succ]
      ring

theorem dualGain_nonneg (J : ℕ) : 0 ≤ dualGain J := by
  rw [dualGain_eq]
  have h : (1 / 4 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem dualGain_le (J : ℕ) : dualGain J ≤ 1 / 6 := by
  rw [dualGain_eq]
  have h : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ J := pow_nonneg (by norm_num) J
  linarith

/-- With sharpnesses at least eight the sum of the compliances of the chain is at most its
    gain. -/
theorem compBound_quarter_le_dualGain {aSeq : ℕ → ℝ} (ha : ∀ k, 8 ≤ aSeq k) :
    ∀ J : ℕ, compBound (1 / 4) aSeq J ≤ dualGain J
  | 0 => (compBound_zero (1 / 4) aSeq).le.trans dualGain_zero.ge
  | J + 1 => by
      have h8 : (0 : ℝ) < 8 := by norm_num
      have h1 : 1 / aSeq J ≤ 1 / 8 := one_div_le_one_div_of_le h8 (ha J)
      have h2 := compBound_quarter_le_dualGain ha J
      rw [compBound_succ, dualGain_succ]
      linarith

/-- **THE CHAIN OF THE POTENTIALS OF THE MAXWELL CURRENT OF A PROFILE, AT EVERY DEPTH.** For a
    real profile `u` of the direction `μ` that reads the coordinate `ν ≠ μ` alone, the current
    of the profile of its second increments has a chain of potentials of every depth `J` with
    the value `incSq u e - dualGain J * inc2Sq u e + compBound (1/4) aSeq J * inc2Sq u e`. -/
theorem exists_potChain_profile {aSeq : ℕ → ℝ} {μ ν : Fin 4} (hne : μ ≠ ν) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (u : Site4D Nc → ℝ),
      (∀ x y : Site4D Nc, x ν = y ν → u x = u y) →
        ∃ U : Link4D Nc → ℝ,
          PotChain ℝ aSeq J Nc (profileFieldE μ (profileLap ν u)) U
            (incSq u (coordStep ν) - dualGain J * inc2Sq u (coordStep ν) +
              compBound (1 / 4) aSeq J * inc2Sq u (coordStep ν)) := by
  intro J
  induction J with
  | zero =>
    intro Nc _ u hu
    refine ⟨profileFieldE μ u, (potChain_zero aSeq Nc _ _ _).mpr
      ⟨fun Y ↦ linkPair_profileLap_eq_curlPair hne hu Y, ?_⟩⟩
    rw [coarseCurlForm_profileFieldE hne hu, sum_norm_sq_increment_eq_incSq, compBound_zero,
      dualGain_zero]
    ring
  | succ J ih =>
    intro Nc _ u hu
    have hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
    obtain ⟨U', hU'⟩ := ih (scaleBox4D 1 Nc) (dualRefine hNf ν u)
      (fun _ _ h ↦ dualRefine_congr hNf hu h)
    rw [profileLap_dualRefine hNf hu, incSq_dualRefine hNf hu, inc2Sq_dualRefine hNf hu] at hU'
    refine ⟨stapAvg (Nc := Nc) U' + (aSeq J)⁻¹ • profileFieldE μ (profileLap ν u),
      (potChain_succ aSeq J Nc _ _ _).mpr
        ⟨profileFieldE μ (spreadEighth hNf ν (profileLap ν u)), U', _,
          isPull_profileFieldE hNf hne (profileLap_congr hu), hU', rfl, ?_⟩⟩
    rw [linkNormSq_profileFieldE, sum_norm_sq_profileLap_eq_inc2Sq, compBound_succ,
      dualGain_succ]
    ring

/-! ## Section 5. The form of `J` block steps on a profile from below, with the coefficient
one and an explicit coefficient of the squared second increments -/

/-- **THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE OF ONE COORDINATE FROM BELOW, AT EVERY
    DEPTH.** With positive sharpnesses and a real profile `u` of the direction `μ` that reads
    the coordinate `ν ≠ μ` alone:

        incSq u e + (dualGain J - compBound (1/4) aSeq J) inc2Sq u e
          ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u),   e = coordStep ν. -/
theorem iterBlockSchurForm4D_real_profile_ge_sharp {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k)
    (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ ν : Fin 4} (hne : μ ≠ ν)
    {u : Site4D Nc → ℝ} (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) :
    incSq u (coordStep ν) +
        (dualGain J - compBound (1 / 4) aSeq J) * inc2Sq u (coordStep ν) ≤
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) := by
  obtain ⟨U, hU⟩ := exists_potChain_profile (aSeq := aSeq) hne J Nc u hu
  have hp := isPotential_of_potChain ha J Nc _ _ _ hU
  have h1 := hp.1 (profileFieldE μ u)
  rw [linkPair_profileLap_eq_curlPair hne hu, curlPair_self,
    coarseCurlForm_profileFieldE hne hu, sum_norm_sq_increment_eq_incSq] at h1
  have e : iterBlockSchurForm4D ℝ aSeq J Nc (profileFieldE μ u) =
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) := rfl
  rw [e] at h1
  have e2 : (dualGain J - compBound (1 / 4) aSeq J) * inc2Sq u (coordStep ν) =
      dualGain J * inc2Sq u (coordStep ν) -
        compBound (1 / 4) aSeq J * inc2Sq u (coordStep ν) := by ring
  rw [e2]
  linarith

/-- With sharpnesses at least `amin > 0` the sum of the compliances of the chain is at most
    `4 / (3 amin)`. -/
theorem compBound_quarter_le {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) : compBound (1 / 4) aSeq J ≤ 4 / (3 * amin) := by
  have h := compBound_le (b := 1 / 4) (by norm_num) (by norm_num) hamin ha J
  have h3 : (0 : ℝ) < 1 - 1 / 4 := by norm_num
  have h3' : (0 : ℝ) < 3 := by norm_num
  have e : 1 / (amin * (1 - 1 / 4)) = 4 / (3 * amin) := by
    rw [div_eq_div_iff (mul_pos hamin h3).ne' (mul_pos h3' hamin).ne']
    ring
  rw [e] at h
  exact h

/-- **THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE OF ONE COORDINATE FROM BOTH SIDES, AT EVERY
    DEPTH, WITH THE COEFFICIENT ONE.** With sharpnesses at least `amin > 0` and a real profile
    `u` of the direction `μ` that reads the coordinate `ν ≠ μ` alone:

        incSq u e - (4 / (3 amin)) inc2Sq u e
          ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u)
          ≤ incSq u e + inc2Sq u e / 6 + inc3Sq u e / 6,   e = coordStep ν. -/
theorem iterBlockSchurForm4D_real_profile_two_sided_sharp {aSeq : ℕ → ℝ} {amin : ℝ}
    (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {μ ν : Fin 4} (hne : μ ≠ ν) {u : Site4D Nc → ℝ}
    (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) :
    incSq u (coordStep ν) - 4 / (3 * amin) * inc2Sq u (coordStep ν) ≤
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) ∧
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) ≤
        incSq u (coordStep ν) + inc2Sq u (coordStep ν) / 6 + inc3Sq u (coordStep ν) / 6 := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  have h1 := iterBlockSchurForm4D_real_profile_ge_sharp ha0 J Nc hne hu
  have h2 := compBound_quarter_le hamin ha J
  have h3 := dualGain_nonneg J
  have hN : 0 ≤ inc2Sq u (coordStep ν) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : compBound (1 / 4) aSeq J * inc2Sq u (coordStep ν) ≤
      4 / (3 * amin) * inc2Sq u (coordStep ν) := mul_le_mul_of_nonneg_right h2 hN
  have h5 : 0 ≤ dualGain J * inc2Sq u (coordStep ν) := mul_nonneg h3 hN
  have e : (dualGain J - compBound (1 / 4) aSeq J) * inc2Sq u (coordStep ν) =
      dualGain J * inc2Sq u (coordStep ν) -
        compBound (1 / 4) aSeq J * inc2Sq u (coordStep ν) := by ring
  rw [e] at h1
  exact ⟨by linarith, iterBlockSchurForm4D_real_profile_le ha0 hne J Nc u hu⟩

/-- **WITH SHARPNESSES AT LEAST EIGHT THE FORM OF EVERY DEPTH ON A REAL PROFILE OF ONE
    COORDINATE IS AT LEAST ITS SQUARED INCREMENTS.** -/
theorem iterBlockSchurForm4D_real_profile_ge_incSq {aSeq : ℕ → ℝ} (ha : ∀ k, 8 ≤ aSeq k)
    (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ ν : Fin 4} (hne : μ ≠ ν)
    {u : Site4D Nc → ℝ} (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) :
    incSq u (coordStep ν) ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ h8.trans_le (ha k)
  have h1 := iterBlockSchurForm4D_real_profile_ge_sharp ha0 J Nc hne hu
  have h2 := compBound_quarter_le_dualGain ha J
  have hN : 0 ≤ inc2Sq u (coordStep ν) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ (dualGain J - compBound (1 / 4) aSeq J) * inc2Sq u (coordStep ν) :=
    mul_nonneg (by linarith) hN
  linarith

end

end Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D
