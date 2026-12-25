/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
/-!
# The form of J block steps on a profile of one coordinate, from below by its squared increments

Namespace
`Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`iterBlockSchurForm4D` of root 872; `linPlaqCurl`, `linOrientedCurl` of root 485;
`coarseCurlForm` of root 2466, `linkNormSq` of root 2417; `linkPair`, `curlPair` of root 2499;
`iterBlockSchurForm4D_ge_curl_one`, `compBound`, `compBound_le` of root 2524;
`coordStep`, `incSq`, `inc2Sq`, `sum_add_right_eq` of root 1177; `profileField` of
root 1054; `stapContracts_real` of root 2482.

## What it proves

1. `profileFieldE μ u`: the link field of the direction `μ` with a profile `u` with values in
   `E` (`profileFieldE_same`, `profileFieldE_ne`; for real profiles it is `profileField` of
   root 1054, `profileFieldE_real`). `shiftSite4D_eq_add_coordStep`, `coordStep_apply_ne`.
2. `ordPlane μ ν`: the plane of two distinct directions as an ordered pair
   (`ordPlane_eq_of_lt`, `ordPlane_eq_of_gt`); `inner_linPlaqCurl_ordPlane`: on that plane the
   pairing of the curls of two fields at a plaquette is the pairing of their oriented curls.
3. `linOrientedCurl_profileFieldE`, `linPlaqCurl_profileFieldE_eq_zero`,
   `coarseCurlForm_profileFieldE`: for a profile `u` of the direction `μ` that reads the
   coordinate `ν ≠ μ` alone, the curl vanishes off the plane of `μ` and `ν`, and THE CURL FORM
   IS THE SUM OF THE SQUARED INCREMENTS `Σ_y |u y - u (y + e)|²`, `e` the step of `ν`.
4. `linkPair_profileFieldE`, `linkNormSq_profileFieldE`; `profileLap ν u`: the second
   increment `(u y - u (y + e)) - (u (y - e) - u y)`; `linkPair_profileLap_eq_curlPair`: THE
   MAXWELL CURRENT OF A PROFILE OF ONE COORDINATE IS THE PROFILE OF ITS SECOND INCREMENTS.
5. `iterBlockSchurForm4D_profile_ge`: THE FORM OF `J` BLOCK STEPS ON A PROFILE OF ONE
   COORDINATE FROM BELOW, AT EVERY DEPTH: for every `s > 0`,

       (1 - s) Σ_y |u y - u (y + e)|² - ((1 + 1/s) Mc + compBound b a J) Σ_y |lap u y|²
         ≤ Q_J (profileFieldE μ u).

6. `sum_norm_sq_increment_eq_incSq`, `sum_norm_sq_profileLap_eq_inc2Sq`,
   `iterBlockSchurForm4D_real_profile_ge`: for a real profile and sharpnesses at least
   `amin > 0`, in the letters of root 1177:

       (1 - s) incSq u e - ((1 + 1/s) 10533 + 36 / (19 amin)) inc2Sq u e
         ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u).

## The row

Root 1177 writes the form of a translation-invariant kernel on a profile of one coordinate as
the total of the kernel times the squared norm, plus THE STIFFNESS times the squared
increments, within one eighth of the fourth moment times the squared second increments
(`abs_dirForm_coordProfile_sub_le`). Root 2524 bounds the form of `J` block
steps from below by the curl form with the coefficient one, less a multiple of the squared
norm of the Maxwell current. Here the two are read on the same fields: on a profile of one
coordinate the curl form is the squared increments and the Maxwell current is the profile of
the second increments, so the form of every depth is at least the squared increments with the
coefficient `1 - s`, less a multiple of the squared second increments that is free of the
depth. With a kernel of the form of a level and a bound of its fourth moment, root 1177 then
gives the stiffness of the level from below: `1 - s - ((1 + 1/s) Mc + B + M₄ / 8) (2 - 2 cos k)`
at a mode of the wave number `k`. A search by name over the statement index of 07:28 finds no
statement on the curl or on the Maxwell current of a profile field.

## The constants at the values the hypotheses force

As in root 2524: on the lowest mode of a lattice of the side `n`,
`inc2Sq / incSq = 2 - 2 cos (2 π / n)`, and at the best `s` the bound is
`incSq (1 - 1290 / n - ...)`: positive from `n = 1557` on, `0.867` at `n = 10^4`.

## The controls

At the desk. Depth `0`: the form is the curl form and the statement is
`(1 - s) incSq - (1 + 1/s) Mc inc2Sq ≤ incSq`. A constant profile: both sums are zero and the
statement is `0 ≤ Q_J`. A profile of the direction `μ` that reads the coordinate `μ` itself
is not admitted (`ν ≠ μ`): its curl form reads the three other coordinates and is zero, and
it is a gradient plus a constant field. The identity of statement 4 at the field `A` equal to
the profile itself reads `Σ ⟪lap u, u⟫ = Σ |u y - u (y + e)|²`, summation by parts on the
circle.

## The field it works towards

The lower side of the stiffness of the classical potential of a level (the member `c0_norm`
of the class of a level and the lower side of the step of C2, `wall2_1221/PLAN.md` sections
24.61 to 24.63), which the chart modulus of the weight of every level reads (parts (d1), (d2)
of the rung theorem, the plan of the seven statements, section 3), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D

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

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (coordStep sum_add_right_eq incSq inc2Sq)
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D (profileField)

universe uPro

/-! ## Section 1. Profiles of one direction with values in `E`; steps of a coordinate -/

/-- THE LINK FIELD OF ONE DIRECTION WITH A PROFILE WITH VALUES IN `E`: the link `(x, μ)` carries
    `u x`, the links of the other directions carry zero. -/
def profileFieldE {E : Type*} [Zero E] {N : Fin 4 → ℕ} (μ : Fin 4) (u : Site4D N → E) :
    Link4D N → E := fun ℓ ↦ if ℓ.2 = μ then u ℓ.1 else 0

theorem profileFieldE_same {E : Type*} [Zero E] {N : Fin 4 → ℕ} (μ : Fin 4)
    (u : Site4D N → E) (y : Site4D N) : profileFieldE μ u (y, μ) = u y := by
  unfold profileFieldE
  simp

theorem profileFieldE_ne {E : Type*} [Zero E] {N : Fin 4 → ℕ} {μ d : Fin 4} (hd : d ≠ μ)
    (u : Site4D N → E) (y : Site4D N) : profileFieldE μ u (y, d) = 0 := by
  unfold profileFieldE
  simp [hd]

/-- For real profiles it is the profile field of root 1054. -/
theorem profileFieldE_real {N : Fin 4 → ℕ} (μ : Fin 4) (u : Site4D N → ℝ) :
    profileFieldE μ u = profileField μ u := rfl

theorem shiftSite4D_eq_add_coordStep {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + coordStep ν := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, coordStep]
  · unfold shiftSite4D coordStep
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- The step of the coordinate `μ` has the coordinate zero at every other index. -/
theorem coordStep_apply_ne {N : Fin 4 → ℕ} {μ ν : Fin 4} (h : ν ≠ μ) :
    (coordStep μ : Site4D N) ν = 0 := by
  unfold coordStep
  exact Pi.single_eq_of_ne h 1

/-! ## Section 2. The plane of two directions -/

/-- The plane of two distinct directions, as an ordered pair. -/
def ordPlane (μ ν : Fin 4) (hne : μ ≠ ν) : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

theorem ordPlane_eq_of_lt {μ ν : Fin 4} (hne : μ ≠ ν) (h : μ < ν) :
    ordPlane μ ν hne = ⟨(μ, ν), h⟩ := by
  unfold ordPlane
  split_ifs
  rfl

theorem ordPlane_eq_of_gt {μ ν : Fin 4} (hne : μ ≠ ν) (h : ν < μ) :
    ordPlane μ ν hne = ⟨(ν, μ), h⟩ := by
  unfold ordPlane
  split_ifs with h'
  · exact absurd h (lt_asymm h')
  · rfl

/-- On the plane of `μ` and `ν` the pairing of the curls of two fields at a plaquette is the
    pairing of their oriented curls. -/
theorem inner_linPlaqCurl_ordPlane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} (Y A : Link4D N → E) (y : Site4D N) {μ ν : Fin 4} (hne : μ ≠ ν) :
    ⟪linPlaqCurl Y (y, ordPlane μ ν hne), linPlaqCurl A (y, ordPlane μ ν hne)⟫_ℝ =
      ⟪linOrientedCurl Y y μ ν, linOrientedCurl A y μ ν⟫_ℝ := by
  unfold ordPlane
  split_ifs with h
  · rfl
  · have hY : linPlaqCurl Y (y, ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩) =
        -linOrientedCurl Y y μ ν := by
      unfold linOrientedCurl linPlaqCurl
      dsimp only
      abel
    have hA : linPlaqCurl A (y, ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩) =
        -linOrientedCurl A y μ ν := by
      unfold linOrientedCurl linPlaqCurl
      dsimp only
      abel
    rw [hY, hA, inner_neg_neg]

/-! ## Section 3. The curl of a profile of one coordinate -/

/-- The oriented curl of a profile of the direction `μ` in the plane of `μ` and `ν`. -/
theorem linOrientedCurl_profileFieldE {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    {μ ν : Fin 4} (hne : μ ≠ ν) (u : Site4D N → E) (y : Site4D N) :
    linOrientedCurl (profileFieldE μ u) y μ ν = u y - u (y + coordStep ν) := by
  unfold linOrientedCurl
  rw [profileFieldE_same, profileFieldE_ne hne.symm, profileFieldE_same,
    profileFieldE_ne hne.symm, shiftSite4D_eq_add_coordStep]
  abel

/-- **THE CURL OF A PROFILE OF ONE COORDINATE VANISHES OFF ITS PLANE.** For a profile of the
    direction `μ` that reads the coordinate `ν ≠ μ` alone, the curl at every plaquette of
    another plane is zero. -/
theorem linPlaqCurl_profileFieldE_eq_zero {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    {μ ν : Fin 4} (hne : μ ≠ ν) {u : Site4D N → E}
    (hu : ∀ x y : Site4D N, x ν = y ν → u x = u y) (y : Site4D N)
    {pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }} (hpq : pq ≠ ordPlane μ ν hne) :
    linPlaqCurl (profileFieldE μ u) (y, pq) = 0 := by
  obtain ⟨⟨p, q⟩, hlt⟩ := pq
  have hlt' : p < q := hlt
  have hsh : ∀ d : Fin 4, d ≠ ν → u (shiftSite4D y d) = u y := fun d hd ↦
    hu _ _ (by
      unfold shiftSite4D
      exact Function.update_of_ne (Ne.symm hd) _ _)
  have hval : linPlaqCurl (profileFieldE μ u) (y, ⟨(p, q), hlt⟩) =
      profileFieldE μ u (y, p) + profileFieldE μ u (shiftSite4D y p, q) -
        profileFieldE μ u (shiftSite4D y q, p) - profileFieldE μ u (y, q) := rfl
  rw [hval]
  by_cases hp : p = μ
  · have hqμ : q ≠ μ := by
      intro hq
      rw [hp, hq] at hlt'
      exact lt_irrefl μ hlt'
    have hqν : q ≠ ν := by
      intro hq
      apply hpq
      have hμν : μ < ν := by
        rw [hp, hq] at hlt'
        exact hlt'
      rw [ordPlane_eq_of_lt hne hμν]
      exact Subtype.ext (Prod.ext hp hq)
    rw [hp, profileFieldE_same, profileFieldE_ne hqμ, profileFieldE_same,
      profileFieldE_ne hqμ, hsh q hqν]
    abel
  · by_cases hq : q = μ
    · have hpν : p ≠ ν := by
        intro hp'
        apply hpq
        have hνμ : ν < μ := by
          rw [hp', hq] at hlt'
          exact hlt'
        rw [ordPlane_eq_of_gt hne hνμ]
        exact Subtype.ext (Prod.ext hp' hq)
      rw [hq, profileFieldE_ne hp, profileFieldE_same, profileFieldE_ne hp,
        profileFieldE_same, hsh p hpν]
      abel
    · rw [profileFieldE_ne hp, profileFieldE_ne hq, profileFieldE_ne hp, profileFieldE_ne hq]
      abel

/-- **THE CURL FORM OF A PROFILE OF ONE COORDINATE** is the sum of its squared increments along
    that coordinate. -/
theorem coarseCurlForm_profileFieldE {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ ν : Fin 4} (hne : μ ≠ ν)
    {u : Site4D N → E} (hu : ∀ x y : Site4D N, x ν = y ν → u x = u y) :
    coarseCurlForm (profileFieldE μ u) =
      ∑ y : Site4D N, ‖u y - u (y + coordStep ν)‖ ^ 2 := by
  unfold coarseCurlForm
  rw [Fintype.sum_prod_type_right
    (fun p : Plaquette4D N ↦ ‖linPlaqCurl (profileFieldE μ u) p‖ ^ 2)]
  rw [Finset.sum_eq_single (ordPlane μ ν hne)]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := inner_linPlaqCurl_ordPlane (profileFieldE μ u) (profileFieldE μ u) y hne
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      linOrientedCurl_profileFieldE hne] at h
    exact h
  · intro pq _ hpq
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [linPlaqCurl_profileFieldE_eq_zero hne hu y hpq, norm_zero]
    norm_num
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Section 4. The pairing and the norm of a profile; its Maxwell current -/

theorem linkPair_profileFieldE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4) (f : Site4D N → E) (A : Link4D N → E) :
    linkPair (profileFieldE μ f) A = ∑ y : Site4D N, ⟪f y, A (y, μ)⟫_ℝ := by
  unfold linkPair
  rw [Fintype.sum_prod_type (fun ℓ : Link4D N ↦ ⟪profileFieldE μ f ℓ, A ℓ⟫_ℝ)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single μ]
  · rw [profileFieldE_same]
  · intro d _ hd
    rw [profileFieldE_ne hd, inner_zero_left]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem linkNormSq_profileFieldE {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (μ : Fin 4) (f : Site4D N → E) :
    linkNormSq (profileFieldE μ f) = ∑ y : Site4D N, ‖f y‖ ^ 2 := by
  unfold linkNormSq
  rw [Fintype.sum_prod_type (fun ℓ : Link4D N ↦ ‖profileFieldE μ f ℓ‖ ^ 2)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single μ]
  · rw [profileFieldE_same]
  · intro d _ hd
    rw [profileFieldE_ne hd, norm_zero]
    norm_num
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- THE SECOND INCREMENT OF A PROFILE along the coordinate `ν`:
    `(u y - u (y + e)) - (u (y - e) - u y)`, `e` the step of the coordinate. -/
def profileLap {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (ν : Fin 4) (u : Site4D N → E)
    (y : Site4D N) : E :=
  (u y - u (y + coordStep ν)) - (u (y - coordStep ν) - u y)

/-- **THE MAXWELL CURRENT OF A PROFILE OF ONE COORDINATE** is the profile of its second
    increments: for a profile `u` of the direction `μ` that reads the coordinate `ν ≠ μ`
    alone, the pairing of the profile of `profileLap ν u` with every field `A` is the pairing
    of the curls of the profile of `u` and of `A`. -/
theorem linkPair_profileLap_eq_curlPair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ ν : Fin 4} (hne : μ ≠ ν)
    {u : Site4D N → E} (hu : ∀ x y : Site4D N, x ν = y ν → u x = u y) (A : Link4D N → E) :
    linkPair (profileFieldE μ (profileLap ν u)) A = curlPair (profileFieldE μ u) A := by
  have hA : ∀ y : Site4D N, linOrientedCurl A y μ ν =
      A (y, μ) + A (y + coordStep μ, ν) - A (y + coordStep ν, μ) - A (y, ν) := fun y ↦ by
    unfold linOrientedCurl
    rw [shiftSite4D_eq_add_coordStep, shiftSite4D_eq_add_coordStep]
  have hR : curlPair (profileFieldE μ u) A = ∑ y : Site4D N,
      ⟪u y - u (y + coordStep ν),
        A (y, μ) + A (y + coordStep μ, ν) - A (y + coordStep ν, μ) - A (y, ν)⟫_ℝ := by
    unfold curlPair
    rw [Fintype.sum_prod_type_right (fun p : Plaquette4D N ↦
      ⟪linPlaqCurl (profileFieldE μ u) p, linPlaqCurl A p⟫_ℝ)]
    rw [Finset.sum_eq_single (ordPlane μ ν hne)]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [inner_linPlaqCurl_ordPlane, linOrientedCurl_profileFieldE hne, hA]
    · intro pq _ hpq
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [linPlaqCurl_profileFieldE_eq_zero hne hu y hpq, inner_zero_left]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hμ1 : ∀ x : Site4D N, u (x + coordStep μ) = u x := fun x ↦
    hu _ _ (by rw [Pi.add_apply, coordStep_apply_ne hne.symm, add_zero])
  have hμ2 : ∀ x : Site4D N, u (x + coordStep μ + coordStep ν) = u (x + coordStep ν) :=
    fun x ↦ hu _ _ (by
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, coordStep_apply_ne hne.symm, add_zero])
  have key1 : ∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y + coordStep ν, μ)⟫_ℝ =
      ∑ y : Site4D N, ⟪u (y - coordStep ν) - u y, A (y, μ)⟫_ℝ := by
    have h := sum_add_right_eq
      (fun y : Site4D N ↦ ⟪u (y - coordStep ν) - u y, A (y, μ)⟫_ℝ) (coordStep ν)
    simp only [add_sub_cancel_right] at h
    exact h
  have key2 : ∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y + coordStep μ, ν)⟫_ℝ =
      ∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y, ν)⟫_ℝ := by
    have h := sum_add_right_eq
      (fun y : Site4D N ↦ ⟪u y - u (y + coordStep ν), A (y, ν)⟫_ℝ) (coordStep μ)
    simp only [hμ1, hμ2] at h
    exact h
  have hsplitR : (∑ y : Site4D N, ⟪u y - u (y + coordStep ν),
        A (y, μ) + A (y + coordStep μ, ν) - A (y + coordStep ν, μ) - A (y, ν)⟫_ℝ) =
      (∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y, μ)⟫_ℝ) +
          (∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y + coordStep μ, ν)⟫_ℝ) -
        (∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y + coordStep ν, μ)⟫_ℝ) -
      ∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y, ν)⟫_ℝ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_sub_right, inner_sub_right, inner_add_right]
  have hsplitL : (∑ y : Site4D N, ⟪profileLap ν u y, A (y, μ)⟫_ℝ) =
      (∑ y : Site4D N, ⟪u y - u (y + coordStep ν), A (y, μ)⟫_ℝ) -
        ∑ y : Site4D N, ⟪u (y - coordStep ν) - u y, A (y, μ)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    unfold profileLap
    rw [inner_sub_left]
  rw [hR, linkPair_profileFieldE, hsplitL, hsplitR, key1, key2]
  ring

/-! ## Section 5. The form of `J` block steps on a profile of one coordinate -/

/-- **THE FORM OF `J` BLOCK STEPS ON A PROFILE OF ONE COORDINATE FROM BELOW, AT EVERY DEPTH.**
    Under the hypotheses of `iterBlockSchurForm4D_ge_curl_one`, for a profile `u` of the
    direction `μ` that reads the coordinate `ν ≠ μ` alone and every `s > 0`:

        (1 - s) Σ_y |u y - u (y + e)|² - ((1 + 1/s) Mc + compBound b aSeq J) Σ_y |lap u y|²
          ≤ iterBlockSchurForm4D E aSeq J Nc (profileFieldE μ u),

    `e` the step of the coordinate `ν` and `lap u = profileLap ν u`. -/
theorem iterBlockSchurForm4D_profile_ge {E : Type uPro} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b θ Mc : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    (hMc : 0 < Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {μ ν : Fin 4} (hne : μ ≠ ν) {u : Site4D Nc → E}
    (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y) {s : ℝ} (hs : 0 < s) :
    (1 - s) * ∑ y : Site4D Nc, ‖u y - u (y + coordStep ν)‖ ^ 2 -
        ((1 + 1 / s) * Mc + compBound b aSeq J) *
          ∑ y : Site4D Nc, ‖profileLap ν u y‖ ^ 2 ≤
      iterBlockSchurForm4D E aSeq J Nc (profileFieldE μ u) := by
  have h := iterBlockSchurForm4D_ge_curl_one hb hθ hMc hfix hcon ha J Nc
    (h := profileFieldE μ (profileLap ν u)) (Y := profileFieldE μ u)
    (fun A ↦ linkPair_profileLap_eq_curlPair hne hu A) hs
  rw [coarseCurlForm_profileFieldE hne hu, linkNormSq_profileFieldE] at h
  exact h

/-! ## Section 6. Real profiles: the squared increments and the squared second increments of
root 1177 -/

/-- For a real profile the sum of the squared norms of its increments is `incSq`. -/
theorem sum_norm_sq_increment_eq_incSq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ν : Fin 4)
    (u : Site4D N → ℝ) :
    ∑ y : Site4D N, ‖u y - u (y + coordStep ν)‖ ^ 2 = incSq u (coordStep ν) := by
  unfold incSq
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- For a real profile the sum of the squared norms of its second increments is `inc2Sq`. -/
theorem sum_norm_sq_profileLap_eq_inc2Sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ν : Fin 4)
    (u : Site4D N → ℝ) :
    ∑ y : Site4D N, ‖profileLap ν u y‖ ^ 2 = inc2Sq u (coordStep ν) := by
  have h : ∑ x : Site4D N, ‖profileLap ν u (x + coordStep ν)‖ ^ 2 =
      ∑ x : Site4D N, ‖profileLap ν u x‖ ^ 2 :=
    sum_add_right_eq (fun y : Site4D N ↦ ‖profileLap ν u y‖ ^ 2) (coordStep ν)
  rw [← h]
  unfold inc2Sq
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold profileLap
  rw [add_sub_cancel_right, Real.norm_eq_abs, sq_abs]
  ring

/-- **THE FORM OF `J` BLOCK STEPS ON A REAL PROFILE OF ONE COORDINATE: THE SQUARED INCREMENTS
    WITH THE COEFFICIENT ONE, LESS A MULTIPLE OF THE SQUARED SECOND INCREMENTS.** With
    sharpnesses at least `amin > 0`, a real profile `u` of the direction `μ` that reads the
    coordinate `ν ≠ μ` alone and every `s > 0`, at every depth:

        (1 - s) incSq u e - ((1 + 1/s) 10533 + 36 / (19 amin)) inc2Sq u e
          ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u),   e = coordStep ν. -/
theorem iterBlockSchurForm4D_real_profile_ge {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ ν : Fin 4}
    (hne : μ ≠ ν) {u : Site4D Nc → ℝ} (hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y)
    {s : ℝ} (hs : 0 < s) :
    (1 - s) * incSq u (coordStep ν) -
        ((1 + 1 / s) * 10533 + 36 / (19 * amin)) * inc2Sq u (coordStep ν) ≤
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ u) := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  have h1 := iterBlockSchurForm4D_profile_ge (E := ℝ) (b := 17 / 36) (θ := 1 / 2)
    (Mc := 10533) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun M _ ↦ stapContracts_real (fun _ ↦ rfl)) ha0 J Nc hne hu hs
  rw [sum_norm_sq_increment_eq_incSq, sum_norm_sq_profileLap_eq_inc2Sq,
    profileFieldE_real] at h1
  have h2 := compBound_le (b := 17 / 36) (by norm_num) (by norm_num) hamin ha J
  have h19 : (0 : ℝ) < 1 - 17 / 36 := by norm_num
  have h19' : (0 : ℝ) < 19 := by norm_num
  have e : 1 / (amin * (1 - 17 / 36)) = 36 / (19 * amin) := by
    rw [div_eq_div_iff (mul_pos hamin h19).ne' (mul_pos h19' hamin).ne']
    ring
  rw [e] at h2
  have hN : 0 ≤ inc2Sq u (coordStep ν) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : compBound (17 / 36) aSeq J * inc2Sq u (coordStep ν) ≤
      36 / (19 * amin) * inc2Sq u (coordStep ν) := mul_le_mul_of_nonneg_right h2 hN
  have e2 : ((1 + 1 / s) * 10533 + 36 / (19 * amin)) * inc2Sq u (coordStep ν) =
      (1 + 1 / s) * 10533 * inc2Sq u (coordStep ν) +
        36 / (19 * amin) * inc2Sq u (coordStep ν) := by ring
  have e3 : ((1 + 1 / s) * 10533 + compBound (17 / 36) aSeq J) * inc2Sq u (coordStep ν) =
      (1 + 1 / s) * 10533 * inc2Sq u (coordStep ν) +
        compBound (17 / 36) aSeq J * inc2Sq u (coordStep ν) := by ring
  rw [e3] at h1
  rw [e2]
  linarith

end

end Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
