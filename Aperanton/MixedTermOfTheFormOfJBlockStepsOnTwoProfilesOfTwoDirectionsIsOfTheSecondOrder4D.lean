/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D
/-!
# The mixed term of the form of J block steps on two profiles of two directions

Namespace
`Aperanton.MixedTermOfTheFormOfJBlockStepsOnTwoProfilesOfTwoDirectionsIsOfTheSecondOrder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`iterBlockSchurForm4D` of root 872 with its homogeneity
(`iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le`); `ParaLaw`, `polarOf`,
`paraLaw_iterBlockSchurForm4D` of root 2516; `linkPair`, `curlPair`, `linPlaqCurl_smul_field`
of root 2499; `profileFieldE`, `profileLap`, `coarseCurlForm_profileFieldE`,
`linkPair_profileFieldE`, `linkPair_profileLap_eq_curlPair`, `sum_norm_sq_increment_eq_incSq`,
`sum_norm_sq_profileLap_eq_inc2Sq` of root 2531; `inc3Sq`, `profileBound`,
`iterBlockSchurForm4D_real_profile_le` of root 2543 (the form on one profile from above);
`coarseCurlForm_add_eq` of root 2602; `iterBlockSchurForm4D_real_ge_curl_sub` of root 2608 (the
form from below by the curl form with the coefficient one, at every field); `coordStep`,
`incSq`, `inc2Sq` of root 1177; `profileField` of root 1054; `coarseCurlForm` of root 2466;
`linkNormSq` of root 2417.

## What it proves

1. `linkPair_add_left`, `linkPair_smul_left`, `curlPair_add_left`, `curlPair_smul_left`,
   `coarseCurlForm_smul`: the two pairings are linear in their first argument, and the curl
   form of `c • v` is `c²` times the curl form of `v`.
2. For two directions `μ₁ ≠ μ₂`, a coordinate `ν` different from both, two profiles `u₁`,
   `u₂` that read the coordinate `ν` alone, and a real number `c`, with
   `Y = profileFieldE μ₁ u₁ + c • profileFieldE μ₂ u₂`:
   `linkPair_two_profileLap_eq_curlPair` (the Maxwell current of `Y` is the same combination of
   the profiles of the second increments), `linkNormSq_two_profileFieldE` (the squared norm of
   such a combination is the sum of the two squared norms, the second with `c²`),
   `coarseCurlForm_two_profileFieldE` (THE CURL FORM OF `Y` IS THE SUM OF THE SQUARED INCREMENTS
   OF `u₁` AND `c²` TIMES THOSE OF `u₂`: the curls of the two profiles lie in two different
   planes).
3. `curlLossConst amin = 118660 / 19 + 36 / (19 amin)`, the constant of root 2608.
   `iterBlockSchurForm4D_two_profiles_ge`, `iterBlockSchurForm4D_two_profiles_le`: THE FORM OF
   `J` BLOCK STEPS ON TWO PROFILES OF TWO DIRECTIONS, FROM BOTH SIDES, AT EVERY DEPTH. For real
   profiles, sharpnesses at least `amin > 0`, with `e` the step of the coordinate `ν`,
   `S = incSq u₁ e + c² incSq u₂ e`, `B = inc2Sq u₁ e + c² inc2Sq u₂ e` and
   `C = inc3Sq u₁ e + c² inc3Sq u₂ e`:

       S - curlLossConst amin * B ≤ Q_J (profileField μ₁ u₁ + c • profileField μ₂ u₂)
         ≤ S + (1/3 + curlLossConst amin) * B + (1/3) * C.

   `iterBlockSchurForm4D_add_two_profiles`, `iterBlockSchurForm4D_sub_two_profiles`: the same
   for the sum and for the difference of the two profile fields (`c = 1`, `c = -1`).
4. `abs_polarOf_two_profiles_le`: THE MIXED TERM IS OF THE SECOND ORDER. The polar of the form
   of `J` block steps on the two profile fields, `(Q_J (P₁ + P₂) - Q_J (P₁ - P₂)) / 4`, is in
   absolute value at most

       ((1/3 + 2 curlLossConst amin) (inc2Sq u₁ e + inc2Sq u₂ e)
         + (1/3) (inc3Sq u₁ e + inc3Sq u₂ e)) / 4:

   no term in the squared increments themselves.

## From which hypotheses

Statements 3 and 4: real fields, sharpnesses at least `amin > 0`, three different indices
`μ₁`, `μ₂`, `ν`, and profiles that read the coordinate `ν` alone. No hypothesis on the side of
the lattice, on the depth or on the reading.

## The row

Root 1187 writes the second-order symbol of a gauge-null kernel on a cubic torus as
`(κ/2 + 2r)` times the Maxwell form minus `2r` times the second invariant of the axis
permutations, `κ` the transverse stiffness and `r` the entry with a third coordinate; in that
model the entry between two different directions at a third coordinate taken twice is `-2r`
(`modelTensor_off_thirdSquare`), and on the amplitudes `e_μ₁ + c e_μ₂` with the momentum along
`ν` the symbol is `κ (1 + c²) - 4 r c`. Roots 2543 and 2547 give the form of `J` block steps on
ONE profile from both sides with the coefficient one: in the model, `κ = 1`. Root 2608 gives the
form from below by the curl form with the coefficient one at every field. Here the two are
joined by the parallelogram law of the form (root 2516): the form at `P₁ + c P₂` is twice the
form at `P₁` plus twice the form at `c P₂` minus the form at `P₁ - c P₂`; the first two are
bounded from above on single profiles, the third from below at every field. So the form on two
profiles of two directions is their curl form within second and third increments, for every
`c`: in the model, `κ (1 + c²) - 4 r c = 1 + c²` to the second order, that is `κ = 1` and
`r = 0`: THE SECOND INVARIANT OF THE FORMS OF THE TOWER VANISHES, at every depth. On file before
this module (a search by conclusion over 356371 statements on 2026-12-25): the profile
statements of roots 2531, 2543 and 2547, each on one direction.

## The constants at the values the hypotheses force

`curlLossConst amin = 6245.3 + 1.895 / amin`. On profiles of the wave number `k` the second
increments are at most `k²` times the increments and the third at most `k⁴` times: the mixed
term is at most `(1/12 + curlLossConst amin / 2) k²` times the squared increments of the two
profiles, up to the fourth order. At `amin = 1` and the lowest wave number of a lattice of the
side `n`, `k = 2π/n`, that is `1.2 · 10⁵ / n²`: below one hundredth from `n = 3512` on. At the
admitted sharpness `amin = 10⁻¹⁷` the term of the compliances `1.895 / amin` is the larger one,
as in root 2608.

## The controls

At the desk. Depth `0`: the form is the curl form, the two-sided statement reads
`S - K B ≤ S ≤ S + (1/3 + K) B + C/3` and the polar is zero. `c = 0`: the statements are those
of one profile, with the constants `(1/3 + K, 1/3)` in the place of the `(1/6, 1/6)` of root
2543 (the parallelogram law is used once). In the model of root 1187 with `r ≠ 0` the polar of
two equal profiles is `-2r` times their squared increments at the lowest order; statement 4
bounds the polar by second and third increments alone. The hypotheses ask two different
directions and a third coordinate (`μ₁ ≠ μ₂`, `ν` different from both).

## The field it works towards

The classical clause of the class of a level (`wall2_1221/PLAN.md` sections 24.64 item 1 and
24.67 item 2): the second-order symbol of the Gaussian part of the weight of every level is
that of the curl form, with the transverse stiffness one (roots 2543, 2547, 2608) and the
second invariant zero (this module). The step of the stiffness in the chart modulus of the
weight of every level reads the two numbers, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.MixedTermOfTheFormOfJBlockStepsOnTwoProfilesOfTwoDirectionsIsOfTheSecondOrder4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D
open Aperanton.CurlFormOfTheStapledAverageAgainstTheCurlFormAndTheMaxwellCurrentOfAField4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (coordStep incSq inc2Sq)
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D (profileField)

/-! ## Section 1. The pairings in their first argument; the curl form of a multiple -/

theorem linkPair_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h₁ h₂ A : Link4D N → E) :
    linkPair (h₁ + h₂) A = linkPair h₁ A + linkPair h₂ A := by
  unfold linkPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.add_apply, inner_add_left]

theorem linkPair_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : ℝ) (h A : Link4D N → E) :
    linkPair (c • h) A = c * linkPair h A := by
  unfold linkPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.smul_apply, real_inner_smul_left]

theorem curlPair_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u v A : Link4D N → E) :
    curlPair (u + v) A = curlPair u A + curlPair v A := by
  unfold curlPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_add_fields, inner_add_left]

theorem curlPair_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : ℝ) (u A : Link4D N → E) :
    curlPair (c • u) A = c * curlPair u A := by
  unfold curlPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_smul_field, real_inner_smul_left]

/-- The curl form of a multiple of a field. -/
theorem coarseCurlForm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : ℝ) (v : Link4D N → E) :
    coarseCurlForm (c • v) = c ^ 2 * coarseCurlForm v := by
  unfold coarseCurlForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_smul_field, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-! ## Section 2. Two profiles of two directions that read one coordinate -/

/-- **THE MAXWELL CURRENT OF TWO PROFILES OF TWO DIRECTIONS.** For profiles `u₁`, `u₂` that read
    the coordinate `ν` alone, directions `μ₁`, `μ₂` different from `ν` and a real number `c`:
    the pairing of `profileFieldE μ₁ (profileLap ν u₁) + c • profileFieldE μ₂ (profileLap ν u₂)`
    with every field is the pairing of the curls of
    `profileFieldE μ₁ u₁ + c • profileFieldE μ₂ u₂` with the curls of the field. -/
theorem linkPair_two_profileLap_eq_curlPair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ₁ μ₂ ν : Fin 4}
    (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D N → E}
    (hu₁ : ∀ x y : Site4D N, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D N, x ν = y ν → u₂ x = u₂ y) (c : ℝ) (A : Link4D N → E) :
    linkPair (profileFieldE μ₁ (profileLap ν u₁) + c • profileFieldE μ₂ (profileLap ν u₂)) A =
      curlPair (profileFieldE μ₁ u₁ + c • profileFieldE μ₂ u₂) A := by
  rw [linkPair_add_left, linkPair_smul_left, curlPair_add_left, curlPair_smul_left,
    linkPair_profileLap_eq_curlPair h1 hu₁, linkPair_profileLap_eq_curlPair h2 hu₂]

/-- The squared norm of a combination of two profile fields of two different directions. -/
theorem linkNormSq_two_profileFieldE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ₁ μ₂ : Fin 4} (h12 : μ₁ ≠ μ₂)
    (f₁ f₂ : Site4D N → E) (c : ℝ) :
    linkNormSq (profileFieldE μ₁ f₁ + c • profileFieldE μ₂ f₂) =
      (∑ y : Site4D N, ‖f₁ y‖ ^ 2) + c ^ 2 * ∑ y : Site4D N, ‖f₂ y‖ ^ 2 := by
  unfold linkNormSq
  rw [Fintype.sum_prod_type
      (fun ℓ : Link4D N ↦ ‖(profileFieldE μ₁ f₁ + c • profileFieldE μ₂ f₂) ℓ‖ ^ 2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have e1 : (profileFieldE μ₁ f₁ + c • profileFieldE μ₂ f₂) (y, μ₁) = f₁ y := by
    change profileFieldE μ₁ f₁ (y, μ₁) + c • profileFieldE μ₂ f₂ (y, μ₁) = f₁ y
    rw [profileFieldE_same, profileFieldE_ne h12, smul_zero, add_zero]
  have e2 : (profileFieldE μ₁ f₁ + c • profileFieldE μ₂ f₂) (y, μ₂) = c • f₂ y := by
    change profileFieldE μ₁ f₁ (y, μ₂) + c • profileFieldE μ₂ f₂ (y, μ₂) = c • f₂ y
    rw [profileFieldE_ne h12.symm, profileFieldE_same, zero_add]
  have e3 : ∀ d : Fin 4, d ≠ μ₁ ∧ d ≠ μ₂ →
      (profileFieldE μ₁ f₁ + c • profileFieldE μ₂ f₂) (y, d) = 0 := by
    intro d hd
    change profileFieldE μ₁ f₁ (y, d) + c • profileFieldE μ₂ f₂ (y, d) = 0
    rw [profileFieldE_ne hd.1, profileFieldE_ne hd.2, smul_zero, add_zero]
  rw [Finset.sum_eq_add μ₁ μ₂ h12, e1, e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · intro d _ hd
    rw [e3 d hd, norm_zero]
    norm_num
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **THE CURL FORM OF TWO PROFILES OF TWO DIRECTIONS THAT READ ONE COORDINATE** is the sum of
    the squared increments of the first and `c²` times those of the second: the curls of the
    two profiles lie in two different planes. -/
theorem coarseCurlForm_two_profileFieldE {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ₁ μ₂ ν : Fin 4}
    (h12 : μ₁ ≠ μ₂) (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D N → E}
    (hu₁ : ∀ x y : Site4D N, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D N, x ν = y ν → u₂ x = u₂ y) (c : ℝ) :
    coarseCurlForm (profileFieldE μ₁ u₁ + c • profileFieldE μ₂ u₂) =
      (∑ y : Site4D N, ‖u₁ y - u₁ (y + coordStep ν)‖ ^ 2) +
        c ^ 2 * ∑ y : Site4D N, ‖u₂ y - u₂ (y + coordStep ν)‖ ^ 2 := by
  have hcross : curlPair (profileFieldE μ₁ u₁) (c • profileFieldE μ₂ u₂) = 0 := by
    rw [← linkPair_profileLap_eq_curlPair h1 hu₁, linkPair_profileFieldE]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have e : (c • profileFieldE μ₂ u₂) (y, μ₁) = 0 := by
      change c • profileFieldE μ₂ u₂ (y, μ₁) = 0
      rw [profileFieldE_ne h12, smul_zero]
    rw [e, inner_zero_right]
  rw [coarseCurlForm_add_eq, hcross, coarseCurlForm_smul, coarseCurlForm_profileFieldE h1 hu₁,
    coarseCurlForm_profileFieldE h2 hu₂]
  ring

/-! ## Section 3. Real profiles: the form of `J` block steps from both sides -/

/-- The constant of the lower bound of the form of `J` block steps by the curl form with the
    coefficient one (root 2608), for sharpnesses at least `amin`. -/
def curlLossConst (amin : ℝ) : ℝ := 118660 / 19 + 36 / (19 * amin)

/-- **THE FORM OF `J` BLOCK STEPS ON TWO PROFILES OF TWO DIRECTIONS FROM BELOW, AT EVERY DEPTH.**
    With sharpnesses at least `amin > 0`, three different indices `μ₁`, `μ₂`, `ν`, real
    profiles `u₁`, `u₂` that read the coordinate `ν` alone and a real number `c`:

        incSq u₁ e + c² incSq u₂ e - curlLossConst amin (inc2Sq u₁ e + c² inc2Sq u₂ e)
          ≤ iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + c • profileField μ₂ u₂),

    `e` the step of the coordinate `ν`. -/
theorem iterBlockSchurForm4D_two_profiles_ge {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ₁ μ₂ ν : Fin 4}
    (h12 : μ₁ ≠ μ₂) (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D Nc → ℝ}
    (hu₁ : ∀ x y : Site4D Nc, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D Nc, x ν = y ν → u₂ x = u₂ y) (c : ℝ) :
    incSq u₁ (coordStep ν) + c ^ 2 * incSq u₂ (coordStep ν) -
        curlLossConst amin * (inc2Sq u₁ (coordStep ν) + c ^ 2 * inc2Sq u₂ (coordStep ν)) ≤
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + c • profileField μ₂ u₂) := by
  have hc := coarseCurlForm_two_profileFieldE (E := ℝ) h12 h1 h2 hu₁ hu₂ c
  have hn := linkNormSq_two_profileFieldE (E := ℝ) (N := Nc) h12 (profileLap ν u₁)
    (profileLap ν u₂) c
  rw [sum_norm_sq_increment_eq_incSq, sum_norm_sq_increment_eq_incSq] at hc
  rw [sum_norm_sq_profileLap_eq_inc2Sq, sum_norm_sq_profileLap_eq_inc2Sq] at hn
  have h := iterBlockSchurForm4D_real_ge_curl_sub hamin ha J Nc
    (fun A ↦ linkPair_two_profileLap_eq_curlPair (E := ℝ) h1 h2 hu₁ hu₂ c A)
  rw [hc, hn] at h
  exact h

/-- **THE FORM OF `J` BLOCK STEPS ON TWO PROFILES OF TWO DIRECTIONS FROM ABOVE, AT EVERY DEPTH.**
    Under the same hypotheses:

        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + c • profileField μ₂ u₂)
          ≤ incSq u₁ e + c² incSq u₂ e
            + (1/3 + curlLossConst amin) (inc2Sq u₁ e + c² inc2Sq u₂ e)
            + (1/3) (inc3Sq u₁ e + c² inc3Sq u₂ e). -/
theorem iterBlockSchurForm4D_two_profiles_le {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ₁ μ₂ ν : Fin 4}
    (h12 : μ₁ ≠ μ₂) (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D Nc → ℝ}
    (hu₁ : ∀ x y : Site4D Nc, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D Nc, x ν = y ν → u₂ x = u₂ y) (c : ℝ) :
    iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + c • profileField μ₂ u₂) ≤
      incSq u₁ (coordStep ν) + c ^ 2 * incSq u₂ (coordStep ν) +
          (1 / 3 + curlLossConst amin) *
            (inc2Sq u₁ (coordStep ν) + c ^ 2 * inc2Sq u₂ (coordStep ν)) +
        1 / 3 * (inc3Sq u₁ (coordStep ν) + c ^ 2 * inc3Sq u₂ (coordStep ν)) := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  have ha00 : ∀ k, 0 ≤ aSeq k := fun k ↦ (ha0 k).le
  have hP : iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + c • profileField μ₂ u₂) +
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ - c • profileField μ₂ u₂) =
      2 * iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁) +
        2 * iterBlockSchurForm4D ℝ aSeq J Nc (c • profileField μ₂ u₂) :=
    paraLaw_iterBlockSchurForm4D (E := ℝ) ha00 J Nc (profileField μ₁ u₁)
      (c • profileField μ₂ u₂)
  have hc2 : iterBlockSchurForm4D ℝ aSeq J Nc (c • profileField μ₂ u₂) =
      c ^ 2 * iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₂ u₂) :=
    (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := ℝ) ha00 J Nc).2.2.1 c
      (profileField μ₂ u₂)
  have hU1 := iterBlockSchurForm4D_real_profile_le ha0 h1 J Nc u₁ hu₁
  have hU2 := iterBlockSchurForm4D_real_profile_le ha0 h2 J Nc u₂ hu₂
  unfold profileBound at hU1 hU2
  have hU2c := mul_le_mul_of_nonneg_left hU2 (sq_nonneg c)
  have hminus : profileField μ₁ u₁ - c • profileField μ₂ u₂ =
      profileField μ₁ u₁ + (-c) • profileField μ₂ u₂ := by
    rw [neg_smul, sub_eq_add_neg]
  have hL := iterBlockSchurForm4D_two_profiles_ge hamin ha J Nc h12 h1 h2 hu₁ hu₂ (-c)
  rw [← hminus, neg_sq] at hL
  have key : incSq u₁ (coordStep ν) + c ^ 2 * incSq u₂ (coordStep ν) +
          (1 / 3 + curlLossConst amin) *
            (inc2Sq u₁ (coordStep ν) + c ^ 2 * inc2Sq u₂ (coordStep ν)) +
        1 / 3 * (inc3Sq u₁ (coordStep ν) + c ^ 2 * inc3Sq u₂ (coordStep ν)) =
      2 * (incSq u₁ (coordStep ν) + inc2Sq u₁ (coordStep ν) / 6 +
            inc3Sq u₁ (coordStep ν) / 6) +
          2 * (c ^ 2 * (incSq u₂ (coordStep ν) + inc2Sq u₂ (coordStep ν) / 6 +
            inc3Sq u₂ (coordStep ν) / 6)) -
        (incSq u₁ (coordStep ν) + c ^ 2 * incSq u₂ (coordStep ν) -
          curlLossConst amin * (inc2Sq u₁ (coordStep ν) + c ^ 2 * inc2Sq u₂ (coordStep ν))) := by
    ring
  rw [key]
  linarith [hP, hc2, hU1, hU2c, hL]

/-- **THE FORM OF `J` BLOCK STEPS ON THE SUM OF TWO PROFILE FIELDS OF TWO DIRECTIONS, FROM BOTH
    SIDES.** -/
theorem iterBlockSchurForm4D_add_two_profiles {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ₁ μ₂ ν : Fin 4}
    (h12 : μ₁ ≠ μ₂) (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D Nc → ℝ}
    (hu₁ : ∀ x y : Site4D Nc, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D Nc, x ν = y ν → u₂ x = u₂ y) :
    incSq u₁ (coordStep ν) + incSq u₂ (coordStep ν) -
          curlLossConst amin * (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) ≤
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + profileField μ₂ u₂) ∧
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + profileField μ₂ u₂) ≤
        incSq u₁ (coordStep ν) + incSq u₂ (coordStep ν) +
            (1 / 3 + curlLossConst amin) *
              (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) +
          1 / 3 * (inc3Sq u₁ (coordStep ν) + inc3Sq u₂ (coordStep ν)) := by
  have hl := iterBlockSchurForm4D_two_profiles_ge hamin ha J Nc h12 h1 h2 hu₁ hu₂ 1
  have hu := iterBlockSchurForm4D_two_profiles_le hamin ha J Nc h12 h1 h2 hu₁ hu₂ 1
  simp only [one_smul, one_pow, one_mul] at hl hu
  exact ⟨hl, hu⟩

/-- **THE FORM OF `J` BLOCK STEPS ON THE DIFFERENCE OF TWO PROFILE FIELDS OF TWO DIRECTIONS,
    FROM BOTH SIDES.** -/
theorem iterBlockSchurForm4D_sub_two_profiles {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ₁ μ₂ ν : Fin 4}
    (h12 : μ₁ ≠ μ₂) (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D Nc → ℝ}
    (hu₁ : ∀ x y : Site4D Nc, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D Nc, x ν = y ν → u₂ x = u₂ y) :
    incSq u₁ (coordStep ν) + incSq u₂ (coordStep ν) -
          curlLossConst amin * (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) ≤
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ - profileField μ₂ u₂) ∧
      iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ - profileField μ₂ u₂) ≤
        incSq u₁ (coordStep ν) + incSq u₂ (coordStep ν) +
            (1 / 3 + curlLossConst amin) *
              (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) +
          1 / 3 * (inc3Sq u₁ (coordStep ν) + inc3Sq u₂ (coordStep ν)) := by
  have hl := iterBlockSchurForm4D_two_profiles_ge hamin ha J Nc h12 h1 h2 hu₁ hu₂ (-1)
  have hu := iterBlockSchurForm4D_two_profiles_le hamin ha J Nc h12 h1 h2 hu₁ hu₂ (-1)
  have e : profileField μ₁ u₁ + (-1 : ℝ) • profileField μ₂ u₂ =
      profileField μ₁ u₁ - profileField μ₂ u₂ := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e] at hl hu
  simp only [neg_one_sq, one_mul] at hl hu
  exact ⟨hl, hu⟩

/-! ## Section 4. The mixed term -/

/-- **THE MIXED TERM OF THE FORM OF `J` BLOCK STEPS ON TWO PROFILES OF TWO DIRECTIONS IS OF THE
    SECOND ORDER, AT EVERY DEPTH.** With sharpnesses at least `amin > 0`, three different
    indices `μ₁`, `μ₂`, `ν` and real profiles `u₁`, `u₂` that read the coordinate `ν` alone:
    the polar `(Q_J (P₁ + P₂) - Q_J (P₁ - P₂)) / 4` of the form on the two profile fields is in
    absolute value at most
    `((1/3 + 2 curlLossConst amin) (inc2Sq u₁ e + inc2Sq u₂ e)
      + (1/3) (inc3Sq u₁ e + inc3Sq u₂ e)) / 4`,
    `e` the step of the coordinate `ν`. -/
theorem abs_polarOf_two_profiles_le {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {μ₁ μ₂ ν : Fin 4}
    (h12 : μ₁ ≠ μ₂) (h1 : μ₁ ≠ ν) (h2 : μ₂ ≠ ν) {u₁ u₂ : Site4D Nc → ℝ}
    (hu₁ : ∀ x y : Site4D Nc, x ν = y ν → u₁ x = u₁ y)
    (hu₂ : ∀ x y : Site4D Nc, x ν = y ν → u₂ x = u₂ y) :
    |polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) (profileField μ₁ u₁) (profileField μ₂ u₂)| ≤
      ((1 / 3 + 2 * curlLossConst amin) *
            (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) +
          1 / 3 * (inc3Sq u₁ (coordStep ν) + inc3Sq u₂ (coordStep ν))) / 4 := by
  obtain ⟨hpl, hpu⟩ := iterBlockSchurForm4D_add_two_profiles hamin ha J Nc h12 h1 h2 hu₁ hu₂
  obtain ⟨hml, hmu⟩ := iterBlockSchurForm4D_sub_two_profiles hamin ha J Nc h12 h1 h2 hu₁ hu₂
  have hpol : polarOf (iterBlockSchurForm4D ℝ aSeq J Nc) (profileField μ₁ u₁)
        (profileField μ₂ u₂) =
      (iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ + profileField μ₂ u₂) -
        iterBlockSchurForm4D ℝ aSeq J Nc (profileField μ₁ u₁ - profileField μ₂ u₂)) / 4 := rfl
  have key : (1 / 3 + 2 * curlLossConst amin) *
        (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) =
      (1 / 3 + curlLossConst amin) * (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) +
        curlLossConst amin * (inc2Sq u₁ (coordStep ν) + inc2Sq u₂ (coordStep ν)) := by
    ring
  rw [hpol, abs_le, key]
  constructor
  · linarith [hpl, hmu]
  · linarith [hpu, hml]

end

end Aperanton.MixedTermOfTheFormOfJBlockStepsOnTwoProfilesOfTwoDirectionsIsOfTheSecondOrder4D
