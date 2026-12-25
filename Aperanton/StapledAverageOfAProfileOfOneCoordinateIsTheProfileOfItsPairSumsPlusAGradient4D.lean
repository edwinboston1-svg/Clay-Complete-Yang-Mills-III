/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
/-!
# The stapled average of a profile of one coordinate: the profile of its pair sums plus a gradient

Namespace
`Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linStapledAvg`, `linStapledPath`, `linFwdTrans`, `linLongTwoStep`, `linCondStep` of root 485;
`faceOffsets4D`, `condStepSite`, `blockSite4D`, `boolStep` of the module
`CovariantStapledBlockGauge4D`; `dblSite4D` of the module `CovariantSoftBlockStep4D`;
`stapAvg` of root 2477; `latticeGrad4D` of root 864; `blockSchurStepForm4D`,
`iterBlockSchurForm4D`, `iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le` of root 872;
`blockSchurStepForm4D_stapAvg_add_le`, `iterBlockSchurForm4D_succ_eq` of root 2499;
`linkNormSq_zero` of root 2484; `profileFieldE`, `shiftSite4D_eq_add_coordStep`,
`coordStep_apply_ne` of root 2531; `coordStep` of root 1177.

## What it proves

1. `linCondStep_profileFieldE`, `linCondStep_profileFieldE_congr`, `condStepSite_coord_congr`,
   `condStepSite_coord_of_false`, `dblSite4D_shift_coord`: one conditional step of a profile
   of the direction `μ` that reads the coordinate `ν`, and the coordinate `ν` of the sites of
   a path.
2. `linFwdTrans_unfold`, `linFwdTrans_profileFieldE_eq_zero`,
   `linFwdTrans_profileFieldE_congr`, `linFwdTrans_profileFieldE_of_false`: THE TRANSPORT OF A
   PROFILE along an offset, in every order of the directions: zero when the flag of `μ` is
   false; the same from two base sites with one coordinate `ν`; `w z` or zero by the flag of
   `μ` when the flag of `ν` is false. `linLongTwoStep_profileFieldE_same`,
   `linLongTwoStep_profileFieldE_ne`, `profile_blockSite4D`: the two-step wire of a profile.
3. `card_faceOffsets4D_true`, `card_faceOffsets4D_not_true`, `sum_faceOffsets4D_coord`,
   `card_orders_of_four`, `sum_orders_const`, `faceOffsets4D_flag`: the sum over the eight
   offsets of a face of a function of the flag of another direction, and over the 24 orders.
4. `profilePairSum ν w` (the coarse site `x` carries `w (2 x) + w (2 x + e)`, `e` the step of
   `ν`), `halfGauge w` (minus one half of `w` at the doubled sites), `linStapledPath_unfold`;
   `stapAvg_profileFieldE_same`, `stapAvg_profileFieldE_read`, `stapAvg_profileFieldE_other`,
   `stapAvg_profileFieldE`: THE STAPLED AVERAGE OF A PROFILE OF ONE COORDINATE IS THE PROFILE
   OF ITS PAIR SUMS PLUS A GRADIENT:

       stapAvg (profileFieldE μ w) = profileFieldE μ (profilePairSum ν w) + grad (halfGauge w).

5. `iterBlockSchurForm4D_succ_profile_le`: for positive sharpnesses and a profile `w` of the
   doubled lattice that reads the coordinate `ν ≠ μ` alone:

       Q_(J+1) (profileFieldE μ (profilePairSum ν w)) ≤ Q_J (profileFieldE μ w).

## The row

Root 2499 holds that the form of a block step at the stapled average of a fine field is at
most the fine form at that field (`blockSchurStepForm4D_stapAvg_add_le`). The stapled average
is a mean over eight offsets and twenty-four orders of paths. On a profile of one direction
that reads one coordinate the mean is computed here in closed form: at a link of the direction
of the profile the transports vanish and the two-step wires give the pair sum; at a link of
the coordinate that the profile reads the wires vanish and the transports give half the
difference of the values at the two doubled sites, a gradient; at the two other directions the
two transports are equal. The forms of the tower are null on gradients, so one block step
carries the profile of the pair sums to the profile with no constant: the upper side of the
form of a level on profiles is a statement on the profiles of the finest lattice alone. A
search by name over the statement index of 07:28 finds no statement on the stapled average of
a profile field.

## The constants at the values the hypotheses force

The statements hold no constant. At a link of the direction of the profile each of the 192
paths reads two values of the profile on its wire, 96 paths at each of the two doubled sites;
at a link of the coordinate that the profile reads 96 of the 192 paths read one value at each
end. Statement 5 takes positive sharpnesses and no bound of them.

## The controls

At the desk. A constant profile `w = c`: the pair sums are `2 c` and the gradient part is
zero; the stapled average of a constant field of one direction is twice the constant (two
fine links for one coarse link). A profile with `w (2 x) = - w (2 x + e)`: the pair sums
vanish, the stapled average is the gradient of `halfGauge w`, and statement 5 reads `0 ≤ Q_J`.
The direction `ν = μ` is not admitted: a profile of the direction `μ` that reads the
coordinate `μ` is a gradient plus a constant field.

## The field it works towards

The upper side of the stiffness of the classical potential of a level (the member `c0_norm`
of the class of a level and the step of C2, `wall2_1221/PLAN.md` sections 24.61 to 24.63),
which the chart modulus of the weight of every level reads (parts (d1), (d2)
of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D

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

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (coordStep)

/-! ## Section 1. One conditional step of a profile, and the coordinate a profile reads -/

/-- One conditional step of a profile of the direction `μ`. -/
theorem linCondStep_profileFieldE {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (μ : Fin 4)
    (w : Site4D N → E) (y : Site4D N) (d : Fin 4) (b : Bool) :
    linCondStep (profileFieldE μ w) y d b = if d = μ then (bif b then w y else 0) else 0 := by
  unfold linCondStep profileFieldE
  cases b <;> simp

/-- One conditional step of a profile that reads the coordinate `ν` depends on the site
    through that coordinate alone. -/
theorem linCondStep_profileFieldE_congr {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    {μ ν : Fin 4} {w : Site4D N → E} (hw : ∀ x y : Site4D N, x ν = y ν → w x = w y)
    {y y' : Site4D N} (h : y ν = y' ν) (d : Fin 4) (b : Bool) :
    linCondStep (profileFieldE μ w) y d b = linCondStep (profileFieldE μ w) y' d b := by
  rw [linCondStep_profileFieldE, linCondStep_profileFieldE, hw y y' h]

/-- A conditional step keeps the equality of one coordinate of two sites. -/
theorem condStepSite_coord_congr {N : Fin 4 → ℕ} {y y' : Site4D N} {ν : Fin 4}
    (h : y ν = y' ν) (d : Fin 4) (b : Bool) :
    (condStepSite y d b) ν = (condStepSite y' d b) ν := by
  cases b
  · exact h
  · change (shiftSite4D y d) ν = (shiftSite4D y' d) ν
    rw [shiftSite4D_eq_add_coordStep, shiftSite4D_eq_add_coordStep, Pi.add_apply,
      Pi.add_apply, h]

/-- A conditional step with the flags of an offset whose flag of `ν` is false does not move
    the coordinate `ν`. -/
theorem condStepSite_coord_of_false {N : Fin 4 → ℕ} (y : Site4D N) {ν : Fin 4}
    {η : Fin 4 → Bool} (hη : η ν = false) (d : Fin 4) :
    (condStepSite y d (η d)) ν = y ν := by
  by_cases hd : d = ν
  · rw [hd, hη]
    rfl
  · cases η d
    · rfl
    · change (shiftSite4D y d) ν = y ν
      rw [shiftSite4D_eq_add_coordStep, Pi.add_apply, coordStep_apply_ne (Ne.symm hd),
        add_zero]

/-- The doubled site of a shifted coarse site has the coordinates of the doubled site at every
    other index. -/
theorem dblSite4D_shift_coord {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) {d ν : Fin 4} (h : d ≠ ν) :
    (dblSite4D (Nf := Nf) (shiftSite4D x d)) ν = (dblSite4D (Nf := Nf) x) ν := by
  have e : (shiftSite4D x d) ν = x ν := Function.update_of_ne (Ne.symm h) _ _
  change ((2 * ZMod.val ((shiftSite4D x d) ν) : ℕ) : ZMod (Nf ν)) =
    ((2 * ZMod.val (x ν) : ℕ) : ZMod (Nf ν))
  rw [e]

/-! ## Section 2. The transport and the two-step wire of a profile -/

theorem linFwdTrans_unfold {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ} (A : Link4D Nf → E)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans A z η σ =
      linCondStep A z (σ 0) (η (σ 0)) +
        linCondStep A (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) +
        linCondStep A (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
          (η (σ 2)) +
        linCondStep A
          (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
            (η (σ 2))) (σ 3) (η (σ 3)) := rfl

/-- The transport of a profile of the direction `μ` along an offset whose flag of `μ` is false
    is zero. -/
theorem linFwdTrans_profileFieldE_eq_zero {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ}
    {μ : Fin 4} (w : Site4D Nf → E) (z : Site4D Nf) {η : Fin 4 → Bool} (hη : η μ = false)
    (σ : Equiv.Perm (Fin 4)) : linFwdTrans (profileFieldE μ w) z η σ = 0 := by
  have h0 : ∀ (y : Site4D Nf) (d : Fin 4),
      linCondStep (profileFieldE μ w) y d (η d) = 0 := by
    intro y d
    rw [linCondStep_profileFieldE]
    by_cases hd : d = μ
    · rw [hd, hη]
      simp
    · simp [hd]
  rw [linFwdTrans_unfold, h0, h0, h0, h0]
  abel

/-- The transport of a profile that reads the coordinate `ν` depends on the base site through
    that coordinate alone. -/
theorem linFwdTrans_profileFieldE_congr {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ}
    {μ ν : Fin 4} {w : Site4D Nf → E} (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y)
    {z z' : Site4D Nf} (hz : z ν = z' ν) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (profileFieldE μ w) z η σ = linFwdTrans (profileFieldE μ w) z' η σ := by
  have h1 := condStepSite_coord_congr hz (σ 0) (η (σ 0))
  have h2 := condStepSite_coord_congr h1 (σ 1) (η (σ 1))
  have h3 := condStepSite_coord_congr h2 (σ 2) (η (σ 2))
  rw [linFwdTrans_unfold, linFwdTrans_unfold,
    linCondStep_profileFieldE_congr hw hz, linCondStep_profileFieldE_congr hw h1,
    linCondStep_profileFieldE_congr hw h2, linCondStep_profileFieldE_congr hw h3]

/-- **THE TRANSPORT OF A PROFILE ALONG AN OFFSET THAT DOES NOT MOVE THE COORDINATE IT READS.**
    For a profile of the direction `μ` that reads the coordinate `ν` and an offset whose flag
    of `ν` is false, the transport from `z` in every order of the directions is `w z` when the
    flag of `μ` is true, and zero when it is false. -/
theorem linFwdTrans_profileFieldE_of_false {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ}
    {μ ν : Fin 4} {w : Site4D Nf → E} (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y)
    (z : Site4D Nf) {η : Fin 4 → Bool} (hη : η ν = false) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (profileFieldE μ w) z η σ = bif η μ then w z else 0 := by
  have hterm : ∀ y : Site4D Nf, y ν = z ν → ∀ d : Fin 4,
      linCondStep (profileFieldE μ w) y d (η d) =
        if d = μ then (bif η μ then w z else 0) else 0 := by
    intro y hy d
    rw [linCondStep_profileFieldE, hw y z hy]
    by_cases hd : d = μ
    · rw [hd]
    · simp [hd]
  have c1 : (condStepSite z (σ 0) (η (σ 0))) ν = z ν :=
    condStepSite_coord_of_false z hη (σ 0)
  have c2 : (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) ν = z ν :=
    (condStepSite_coord_of_false _ hη (σ 1)).trans c1
  have c3 : (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))) ν = z ν :=
    (condStepSite_coord_of_false _ hη (σ 2)).trans c2
  have hsum : ∑ k : Fin 4, (if σ k = μ then (bif η μ then w z else 0) else 0) =
      bif η μ then w z else 0 := by
    rw [Finset.sum_eq_single (σ.symm μ)]
    · simp
    · intro k _ hk
      have hkμ : σ k ≠ μ := fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])
      simp [hkμ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Fin.sum_univ_four] at hsum
  rw [linFwdTrans_unfold, hterm z rfl, hterm _ c1, hterm _ c2, hterm _ c3]
  exact hsum

/-- The two-step wire of a profile of the direction `μ`, in the direction `μ`. -/
theorem linLongTwoStep_profileFieldE_same {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ}
    {μ ν : Fin 4} (hne : μ ≠ ν) {w : Site4D Nf → E}
    (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y) (b : Site4D Nf) :
    linLongTwoStep (profileFieldE μ w) b μ = w b + w b := by
  have hcoord : (shiftSite4D b μ) ν = b ν := by
    rw [shiftSite4D_eq_add_coordStep, Pi.add_apply, coordStep_apply_ne hne.symm, add_zero]
  have h : w (shiftSite4D b μ) = w b := hw _ _ hcoord
  unfold linLongTwoStep
  rw [profileFieldE_same, profileFieldE_same, h]

/-- The two-step wire of a profile of the direction `μ`, in another direction. -/
theorem linLongTwoStep_profileFieldE_ne {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ}
    {μ d : Fin 4} (hd : d ≠ μ) (w : Site4D Nf → E) (b : Site4D Nf) :
    linLongTwoStep (profileFieldE μ w) b d = 0 := by
  unfold linLongTwoStep
  rw [profileFieldE_ne hd, profileFieldE_ne hd, add_zero]

/-- The value of a profile that reads the coordinate `ν` at a site of a block. -/
theorem profile_blockSite4D {E : Type*} {Nc Nf : Fin 4 → ℕ} {ν : Fin 4} {w : Site4D Nf → E}
    (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y) (x : Site4D Nc) (η : Fin 4 → Bool) :
    w (blockSite4D x η) =
      bif η ν then w (dblSite4D x + coordStep ν) else w (dblSite4D x) := by
  have hcoord : (blockSite4D (Nf := Nf) x η) ν =
      (dblSite4D (Nf := Nf) x) ν + ((boolStep (η ν) : ℕ) : ZMod (Nf ν)) := rfl
  cases hb : η ν
  · have h : (blockSite4D (Nf := Nf) x η) ν = (dblSite4D (Nf := Nf) x) ν := by
      rw [hcoord, hb]
      simp [boolStep]
    exact hw _ _ h
  · have h : (blockSite4D (Nf := Nf) x η) ν =
        (dblSite4D (Nf := Nf) x + (coordStep ν : Site4D Nf)) ν := by
      rw [hcoord, hb, Pi.add_apply]
      simp [boolStep, coordStep]
    exact hw _ _ h

/-! ## Section 3. Sums over the offsets of a face and over the orders -/

theorem card_faceOffsets4D_true {d e : Fin 4} (hde : d ≠ e) :
    ((faceOffsets4D d).filter fun η : Fin 4 → Bool ↦ η e = true).card = 4 := by
  fin_cases d <;> fin_cases e <;> first | exact absurd rfl hde | decide

theorem card_faceOffsets4D_not_true {d e : Fin 4} (hde : d ≠ e) :
    ((faceOffsets4D d).filter fun η : Fin 4 → Bool ↦ ¬η e = true).card = 4 := by
  fin_cases d <;> fin_cases e <;> first | exact absurd rfl hde | decide

/-- The sum over the eight offsets of the face of `d` of a function of the flag of another
    direction: four times its value at `true` plus four times its value at `false`. -/
theorem sum_faceOffsets4D_coord {E : Type*} [AddCommGroup E] [Module ℝ E] {d e : Fin 4}
    (hde : d ≠ e) (F : Bool → E) :
    ∑ η ∈ faceOffsets4D d, F (η e) = (4 : ℝ) • F true + (4 : ℝ) • F false := by
  have hsplit : ∀ η : Fin 4 → Bool, F (η e) = if η e = true then F true else F false := by
    intro η
    cases η e <;> simp
  rw [Finset.sum_congr rfl (fun η _ ↦ hsplit η), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, card_faceOffsets4D_true hde, card_faceOffsets4D_not_true hde,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

theorem card_orders_of_four : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide

/-- The sum of a constant over the twenty-four orders of the four directions. -/
theorem sum_orders_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) :
    ∑ _σ : Equiv.Perm (Fin 4), c = (24 : ℝ) • c := by
  rw [Finset.sum_const, Finset.card_univ, card_orders_of_four, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- The flag of the direction of a face is false at its offsets. -/
theorem faceOffsets4D_flag {d : Fin 4} {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D d) :
    η d = false := by
  unfold faceOffsets4D at hη
  exact (Finset.mem_filter.mp hη).2

/-! ## Section 4. The stapled average of a profile of one coordinate -/

/-- THE PAIR SUMS OF A PROFILE of the fine lattice along the coordinate `ν`: the coarse site
    `x` carries the sum of the values at the doubled site and at its neighbour along `ν`. -/
def profilePairSum {E : Type*} [Add E] {Nc Nf : Fin 4 → ℕ} (ν : Fin 4) (w : Site4D Nf → E)
    (x : Site4D Nc) : E :=
  w (dblSite4D x) + w (dblSite4D x + coordStep ν)

/-- Minus one half of the profile at the doubled sites. -/
def halfGauge {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (w : Site4D Nf → E) (x : Site4D Nc) : E :=
  -((1 / 2 : ℝ) • w (dblSite4D x))

theorem halfGauge_shift_of_ne {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    {ν : Fin 4} {w : Site4D Nf → E} (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y)
    (x : Site4D Nc) {d : Fin 4} (h : d ≠ ν) :
    halfGauge w (shiftSite4D x d) = halfGauge w x := by
  have e : w (dblSite4D (shiftSite4D x d)) = w (dblSite4D x) :=
    hw _ _ (dblSite4D_shift_coord x h)
  unfold halfGauge
  rw [e]

/-- The stapled path of a coarse link, unfolded. -/
theorem linStapledPath_unfold {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (x : Site4D Nc) (d : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linStapledPath A (x, d) η σ =
      linFwdTrans A (dblSite4D x) η σ + linLongTwoStep A (blockSite4D x η) d -
        linFwdTrans A (dblSite4D (shiftSite4D x d)) η σ := rfl

/-- The stapled average at a link of the direction of the profile: the pair sum. -/
theorem stapAvg_profileFieldE_same {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} {μ ν : Fin 4} (hne : μ ≠ ν) {w : Site4D Nf → E}
    (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y) (x : Site4D Nc) :
    stapAvg (Nc := Nc) (profileFieldE μ w) (x, μ) = profilePairSum ν w x := by
  have hval : stapAvg (Nc := Nc) (profileFieldE μ w) (x, μ) =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        linStapledPath (profileFieldE μ w) (x, μ) η σ := rfl
  have hpath : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath (profileFieldE μ w) (x, μ) η σ =
        (bif η ν then w (dblSite4D x + coordStep ν) else w (dblSite4D x)) +
          (bif η ν then w (dblSite4D x + coordStep ν) else w (dblSite4D x)) := by
    intro η hη σ
    have hημ : η μ = false := faceOffsets4D_flag hη
    rw [linStapledPath_unfold, linFwdTrans_profileFieldE_eq_zero w _ hημ,
      linFwdTrans_profileFieldE_eq_zero w _ hημ, linLongTwoStep_profileFieldE_same hne hw,
      profile_blockSite4D hw]
    abel
  have hinner : ∀ η ∈ faceOffsets4D μ,
      ∑ σ : Equiv.Perm (Fin 4), linStapledPath (profileFieldE μ w) (x, μ) η σ =
        (24 : ℝ) • ((bif η ν then w (dblSite4D x + coordStep ν) else w (dblSite4D x)) +
          (bif η ν then w (dblSite4D x + coordStep ν) else w (dblSite4D x))) := by
    intro η hη
    rw [Finset.sum_congr rfl (fun σ _ ↦ hpath η hη σ), sum_orders_const]
  have houter : ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath (profileFieldE μ w) (x, μ) η σ =
        (4 : ℝ) • ((24 : ℝ) • (w (dblSite4D x + coordStep ν) + w (dblSite4D x + coordStep ν))) +
          (4 : ℝ) • ((24 : ℝ) • (w (dblSite4D x) + w (dblSite4D x))) := by
    rw [Finset.sum_congr rfl hinner]
    exact sum_faceOffsets4D_coord hne (fun β ↦ (24 : ℝ) •
      ((bif β then w (dblSite4D x + coordStep ν) else w (dblSite4D x)) +
        (bif β then w (dblSite4D x + coordStep ν) else w (dblSite4D x))))
  rw [hval, houter]
  unfold profilePairSum
  module

/-- The stapled average at a link of the coordinate the profile reads: half the difference of
    the values at the two doubled sites. -/
theorem stapAvg_profileFieldE_read {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} {μ ν : Fin 4} (hne : μ ≠ ν) {w : Site4D Nf → E}
    (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y) (x : Site4D Nc) :
    stapAvg (Nc := Nc) (profileFieldE μ w) (x, ν) =
      halfGauge w (shiftSite4D x ν) - halfGauge w x := by
  have hval : stapAvg (Nc := Nc) (profileFieldE μ w) (x, ν) =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4),
        linStapledPath (profileFieldE μ w) (x, ν) η σ := rfl
  have hpath : ∀ η ∈ faceOffsets4D ν, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath (profileFieldE μ w) (x, ν) η σ =
        (bif η μ then w (dblSite4D x) else 0) -
          (bif η μ then w (dblSite4D (shiftSite4D x ν)) else 0) := by
    intro η hη σ
    have hην : η ν = false := faceOffsets4D_flag hη
    rw [linStapledPath_unfold, linFwdTrans_profileFieldE_of_false hw _ hην,
      linFwdTrans_profileFieldE_of_false hw _ hην, linLongTwoStep_profileFieldE_ne hne.symm]
    abel
  have hinner : ∀ η ∈ faceOffsets4D ν,
      ∑ σ : Equiv.Perm (Fin 4), linStapledPath (profileFieldE μ w) (x, ν) η σ =
        (24 : ℝ) • ((bif η μ then w (dblSite4D x) else 0) -
          (bif η μ then w (dblSite4D (shiftSite4D x ν)) else 0)) := by
    intro η hη
    rw [Finset.sum_congr rfl (fun σ _ ↦ hpath η hη σ), sum_orders_const]
  have houter : ∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath (profileFieldE μ w) (x, ν) η σ =
        (4 : ℝ) • ((24 : ℝ) • (w (dblSite4D x) - w (dblSite4D (shiftSite4D x ν)))) +
          (4 : ℝ) • ((24 : ℝ) • ((0 : E) - 0)) := by
    rw [Finset.sum_congr rfl hinner]
    exact sum_faceOffsets4D_coord hne.symm (fun β ↦ (24 : ℝ) •
      ((bif β then w (dblSite4D x) else 0) -
        (bif β then w (dblSite4D (shiftSite4D x ν)) else 0)))
  rw [hval, houter]
  unfold halfGauge
  module

/-- The stapled average at a link of a third direction is zero. -/
theorem stapAvg_profileFieldE_other {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} {μ ν d : Fin 4} (hdμ : d ≠ μ) (hdν : d ≠ ν) {w : Site4D Nf → E}
    (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y) (x : Site4D Nc) :
    stapAvg (Nc := Nc) (profileFieldE μ w) (x, d) = 0 := by
  have hval : stapAvg (Nc := Nc) (profileFieldE μ w) (x, d) =
      (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D d, ∑ σ : Equiv.Perm (Fin 4),
        linStapledPath (profileFieldE μ w) (x, d) η σ := rfl
  have hz : (dblSite4D (Nf := Nf) x) ν = (dblSite4D (Nf := Nf) (shiftSite4D x d)) ν :=
    (dblSite4D_shift_coord x hdν).symm
  have hpath : ∀ η ∈ faceOffsets4D d, ∀ σ : Equiv.Perm (Fin 4),
      linStapledPath (profileFieldE μ w) (x, d) η σ = 0 := by
    intro η _ σ
    rw [linStapledPath_unfold, linFwdTrans_profileFieldE_congr hw hz η σ,
      linLongTwoStep_profileFieldE_ne hdμ]
    abel
  have houter : ∑ η ∈ faceOffsets4D d, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath (profileFieldE μ w) (x, d) η σ = 0 :=
    Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun σ _ ↦ hpath η hη σ
  rw [hval, houter, smul_zero]

/-- **THE STAPLED AVERAGE OF A PROFILE OF ONE COORDINATE IS THE PROFILE OF ITS PAIR SUMS PLUS A
    GRADIENT.** For a profile `w` of the direction `μ` of the fine lattice that reads the
    coordinate `ν ≠ μ` alone:

        stapAvg (profileFieldE μ w) = profileFieldE μ (profilePairSum ν w) + grad (halfGauge w). -/
theorem stapAvg_profileFieldE {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    {μ ν : Fin 4} (hne : μ ≠ ν) {w : Site4D Nf → E}
    (hw : ∀ x y : Site4D Nf, x ν = y ν → w x = w y) :
    stapAvg (Nc := Nc) (profileFieldE μ w) =
      profileFieldE μ (profilePairSum ν w) + latticeGrad4D (halfGauge w) := by
  funext ℓ
  obtain ⟨x, d⟩ := ℓ
  have hgrad : latticeGrad4D (halfGauge (Nc := Nc) w) (x, d) =
      halfGauge w (shiftSite4D x d) - halfGauge w x := rfl
  rw [Pi.add_apply, hgrad]
  by_cases hdμ : d = μ
  · rw [hdμ, stapAvg_profileFieldE_same hne hw, profileFieldE_same,
      halfGauge_shift_of_ne hw x hne]
    abel
  · by_cases hdν : d = ν
    · rw [hdν, stapAvg_profileFieldE_read hne hw, profileFieldE_ne hne.symm]
      abel
    · rw [stapAvg_profileFieldE_other hdμ hdν hw, profileFieldE_ne hdμ,
        halfGauge_shift_of_ne hw x hdν]
      abel

/-! ## Section 5. One block step on a profile, and the form of `J + 1` block steps -/

/-- **THE FORM OF `J + 1` BLOCK STEPS ON THE PROFILE OF THE PAIR SUMS IS AT MOST THE FORM OF `J`
    BLOCK STEPS ON THE PROFILE.** For positive sharpnesses and a profile `w` of the direction
    `μ` of the doubled lattice that reads the coordinate `ν ≠ μ` alone:

        Q_(J+1) (profileFieldE μ (profilePairSum ν w)) ≤ Q_J (profileFieldE μ w). -/
theorem iterBlockSchurForm4D_succ_profile_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {μ ν : Fin 4} (hne : μ ≠ ν) {w : Site4D (scaleBox4D 1 Nc) → E}
    (hw : ∀ x y : Site4D (scaleBox4D 1 Nc), x ν = y ν → w x = w y) :
    iterBlockSchurForm4D E aSeq (J + 1) Nc (profileFieldE μ (profilePairSum ν w)) ≤
      iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc) (profileFieldE μ w) := by
  have ha' : ∀ k, 0 ≤ aSeq k := fun k ↦ (ha k).le
  have hfine := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha' J
    (scaleBox4D 1 Nc)
  have hcoarse := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha' (J + 1) Nc
  have h1 := blockSchurStepForm4D_stapAvg_add_le (Nc := Nc) (Nf := scaleBox4D 1 Nc)
    (fun _ ↦ rfl) (ha J) hfine.2.1 hfine.2.2.2.1 (0 : Link4D Nc → E) (profileFieldE μ w)
  rw [smul_zero, add_zero, linkNormSq_zero, zero_div, add_zero, stapAvg_profileFieldE hne hw,
    ← iterBlockSchurForm4D_succ_eq (E := E) aSeq J Nc, hcoarse.2.2.2.1] at h1
  exact h1

end

end Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
