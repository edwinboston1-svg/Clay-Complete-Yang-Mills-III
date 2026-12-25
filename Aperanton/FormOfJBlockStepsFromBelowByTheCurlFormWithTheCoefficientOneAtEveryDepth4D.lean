/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
import Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
import Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
/-!
# The form of J block steps from below by the curl form with the coefficient one

Namespace
`Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`iterBlockSchurForm4D` of root 872 (the form of `J` block steps); `linkPair`, `curlPair`,
`IsPotential`, `IsPull`, `PotChain`, `ClosedNull`, `exists_isPotential_iterBlockSchurForm4D`,
`closedNull_of_isPull`, `exists_adjoint_field`, `curlMapLin` of root 2499 (the potential of a
current and the chain of the potentials); `CurlReading`, `curlReading_id`, `curlReading_step`
of root 2486 (a pair of readings of a source, kept by one block step); `StapContracts`,
`stapAvg` of root 2477, `allOffsetsAvg` of root 2466; `stapContracts_real`,
`stapContracts_euclidean` of root 2482; `iterBlockSchurForm4D_add_of_isPotential` of root
2516.

## What it proves

1. `two_linkPair_le`, `two_curlPair_le`: for `0 < t`, `2 ⟨h, W⟩ ≤ t |h|² + |W|² / t` and the
   same for the pairing of two curls. `linPlaqCurl_zero_field`,
   `coarseCurlForm_latticeGrad_eq_zero`, `closedNull_of_curlPair`,
   `linkPair_latticeGrad_of_closedNull`: the curl form of a gradient is zero; a current that
   pairs with every field as the curls of a fixed field annihilates the closed fields.
   `exists_maxwell_current`: THE MAXWELL CURRENT of a link field `Y`, for a finite-dimensional
   `E`: a current `h` with `⟨h, A⟩ = Σ_P ⟪curl Y P, curl A P⟫` at every field `A`.
2. `linkNormSq_pull_le`: THE PULL CONTRACTS: under the contraction `b` of the stapled average
   modulo the readings of the gradients, the pull `h'` of a current `h` that annihilates the
   closed fields has `|h'|² ≤ b |h|²`.
3. `compBound b a J` (`0` at the depth `0`; `b · compBound b a J + 1 / a J` at the depth
   `J + 1`), `compBound_zero`, `compBound_succ`, `compBound_nonneg`, `compBound_le`: with
   sharpnesses at least `amin` and `b < 1` it is at most `1 / (amin (1 - b))` at every depth.
4. `ChainReads h d Mc B`, `chainReads_of_potChain`: the value `d` of a chain of every depth of
   a current that annihilates the closed fields is read through a pair of readings with the
   constant `Mc`: an element `z` of the source with `⟨h, T z⟩ = C z` and
   `d ≤ C z + compBound b a J · |h|²`.
5. `chainReads_value_le`: for the Maxwell current `h` of a field `Y` and every `s > 0`:
   `d ≤ (1 + s) curl (Y) + ((1 + 1/s) Mc + B) |h|²`.
6. `iterBlockSchurForm4D_ge_curl_one`: THE FORM OF `J` BLOCK STEPS FROM BELOW BY THE CURL FORM
   WITH THE COEFFICIENT ONE, AT EVERY DEPTH: for a field `Y` with its Maxwell current `h` and
   every `s > 0`,

       (1 - s) curl (Y) - ((1 + 1/s) Mc + compBound b a J) |h|² ≤ Q_J (Y).

   `iterBlockSchurForm4D_eq_two_curl_sub_value_add`: the identity
   `Q_J (Y) = 2 curl (Y) - d + Q_J (Y - u)` at a potential `u` of the Maxwell current of `Y`
   with the value `d`: what statement 6 leaves out is the form of `Y - u`.
7. `iterBlockSchurForm4D_ge_curl_one_euclidean`: for fields with values in a Euclidean space
   and sharpnesses at least `amin > 0`, with no hypothesis on the reading:

       (1 - s) curl (Y) - ((1 + 1/s) 10533 + 36 / (19 amin)) |h|² ≤ Q_J (Y).

## The row

Root 2486 bounds the form of `J` block steps from below by the parallel form of its level:
the curl form enters with the coefficient `1 - Mc amax / t`, a loss in the coefficient. Root
2499 holds the dual of the form exactly: the maximum of `2 ⟨h, Y'⟩ - Q_J (Y')` is the curl form
of the finest potential of a chain plus the sum of `|h_i|² / a_i` over the pulled currents.
Here the dual is read at the Maxwell current `h` of `Y` itself: `Q_J (Y) ≥ 2 curl (Y) - d`.
The pulled currents contract (statement 2), so the compliances are at most
`compBound b a J · |h|²`; the curl form `M` of the finest potential is the pairing of `h` with
the `J`-fold stapled average of that potential, which is its sixteen-offset average (curl form
at most `M`, root 2474) plus a gradient plus a field of squared norm at most `Mc · M` (root
2486), so `M ≤ (1 + s) curl (Y) + (1 + 1/s) Mc |h|²`. The curl form of `Y` keeps the
coefficient one and the loss stands in front of `|h|²`, the squared norm of the Maxwell
current: on a field whose curl changes slowly `|h|²` is of the second order against the curl
form. So the classical stiffness (the coefficient of the curl form at long wave lengths) does
not fall along the tower, at any depth. A search by name and by conclusion over the statement
index of 07:28 finds no lower bound of these forms with the coefficient one.

## The constants at the values the hypotheses force

For Euclidean fields `Mc = 10533`, `b = 17/36`. With `s` free: at `s = sqrt (Mc |h|² /
curl Y)` the bound reads `curl (Y) - 2 sqrt (Mc · curl (Y) · |h|²) - (Mc + 36 / (19 amin))
|h|²`. On a profile of one coordinate of the wave number `k` on a lattice of the side `n`
(`k = 2 π / n` at the lowest), `|h|² / curl (Y)` is `2 - 2 cos k ≤ k²`, and the bound is
`curl (Y) (1 - 2 · 102.7 · k - (10533 + 36 / (19 amin)) k²)`: `1 - 1290 / n` to the first
order; without the term of `amin` it is positive from `n = 1557` on, `0.867` at `n = 10^4`
and `0.987` at `n = 10^5`. The loss is of the first order in `k`, not of the second: it is
the price of the constant `Mc` of the stapled reading against the sixteen-offset reading.

## The controls

At the desk. Depth `0`: `Q_0` is the curl form, `compBound = 0`, the potential of the Maxwell
current of `Y` is `Y` with `d = curl (Y)`, and the statement reads `(1 - s) curl (Y) - (1 +
1/s) Mc |h|² ≤ curl (Y)`. One variable, `q x = c x²` (curl form `x²`, `c ≤ 1`): the Maxwell
current of `y` is `h = y`, and `c y² ≥ (1 - s) y² - K y²` asks `K ≥ 1 - c - s`: a form with a
smaller coefficient of the curl form is refused unless the term in `|h|²` pays for it, which
on one variable it does (`|h|² = curl`); on a lattice `|h|²` is small against the curl form on
slowly varying fields and the statement has content. A closed field `Y`: `h = 0`, and the
statement is `0 ≤ Q_J (Y)`.

## The field it works towards

The lower side of the classical part of the step of the stiffness: the second moment of the
Hessian kernel of the classical potential of a level against that of the level below (the
members `form_lower` and `c0_norm` of the class of a level and the step of C2,
`wall2_1221/PLAN.md` sections 24.61, 24.62), which the chart modulus of the weight of every
level reads (parts (d1), (d2) of the rung theorem, the plan of the seven statements, section
3), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D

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

universe uOne

/-! ## Section 1. Two inequalities of the pairings; currents that annihilate the closed
fields -/

/-- For `0 < t`: `2 ⟨h, W⟩ ≤ t |h|² + |W|² / t`. -/
theorem two_linkPair_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t : ℝ} (ht : 0 < t) (h W : Link4D N → E) :
    2 * linkPair h W ≤ t * linkNormSq h + linkNormSq W / t := by
  unfold linkPair linkNormSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have h1 := two_inner_sub_le ht (W ℓ) (h ℓ)
  rw [real_inner_comm] at h1
  linarith

/-- For `0 < t`: twice the pairing of the curls of `Y` and `W` is at most `t` times the curl
    form of `Y` plus the curl form of `W` over `t`. -/
theorem two_curlPair_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t : ℝ} (ht : 0 < t) (Y W : Link4D N → E) :
    2 * curlPair Y W ≤ t * coarseCurlForm Y + coarseCurlForm W / t := by
  unfold curlPair coarseCurlForm
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have h1 := two_inner_sub_le ht (linPlaqCurl W P) (linPlaqCurl Y P)
  rw [real_inner_comm] at h1
  linarith

/-- The curl of the zero field is zero. -/
theorem linPlaqCurl_zero_field {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (P : Plaquette4D N) : linPlaqCurl (0 : Link4D N → E) P = 0 := by
  have h := linPlaqCurl_add_fields (0 : Link4D N → E) (0 : Link4D N → E) P
  rw [add_zero] at h
  have h2 : linPlaqCurl (0 : Link4D N → E) P + 0 =
      linPlaqCurl (0 : Link4D N → E) P + linPlaqCurl (0 : Link4D N → E) P := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h2).symm

/-- The curl form of a gradient is zero. -/
theorem coarseCurlForm_latticeGrad_eq_zero {E : Type*} [NormedAddCommGroup E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (φ : Site4D N → E) :
    coarseCurlForm (latticeGrad4D φ) = 0 := by
  have h := coarseCurlForm_add_latticeGrad (0 : Link4D N → E) φ
  rw [zero_add] at h
  rw [h]
  unfold coarseCurlForm
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  rw [linPlaqCurl_zero_field, norm_zero]
  norm_num

/-- A current whose pairing with every field is the pairing of the curls of a fixed field `Y`
    with the field annihilates the closed fields. -/
theorem closedNull_of_curlPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h Y : Link4D N → E}
    (hh : ∀ A : Link4D N → E, linkPair h A = curlPair Y A) : ClosedNull h := by
  intro A hA
  rw [hh A]
  unfold curlPair
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  have hsq : ∀ P ∈ (Finset.univ : Finset (Plaquette4D N)), ‖linPlaqCurl A P‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hA
  have hP : linPlaqCurl A P = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (hsq P (Finset.mem_univ P)))
  rw [hP, inner_zero_right]

/-- The pairing of a current that annihilates the closed fields with a gradient is zero. -/
theorem linkPair_latticeGrad_of_closedNull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h : Link4D N → E}
    (hcl : ClosedNull h) (φ : Site4D N → E) : linkPair h (latticeGrad4D φ) = 0 :=
  hcl _ (coarseCurlForm_latticeGrad_eq_zero φ)

/-- THE MAXWELL CURRENT OF A LINK FIELD: for a finite-dimensional `E` every link field `Y` has
    a current `h` with `⟨h, A⟩ = Σ_P ⟪curl Y P, curl A P⟫` at every field `A`. -/
theorem exists_maxwell_current {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (Y : Link4D N → E) :
    ∃ h : Link4D N → E, ∀ A : Link4D N → E, linkPair h A = curlPair Y A := by
  obtain ⟨h, hh⟩ := exists_adjoint_field (curlMapLin E N) (fun P ↦ linPlaqCurl Y P)
  exact ⟨h, fun A ↦ hh A⟩

/-! ## Section 2. The pull of a current that annihilates the closed fields contracts -/

/-- **THE PULL CONTRACTS.** If the stapled average contracts modulo the readings of the
    gradients with the constant `b > 0`, the pull `h'` of a current `h` that annihilates the
    closed fields has `|h'|² ≤ b |h|²`. -/
theorem linkNormSq_pull_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {b : ℝ} (hb : 0 < b)
    (hcon : StapContracts E Nc Nf b) {h : Link4D Nc → E} {h' : Link4D Nf → E}
    (hcl : ClosedNull h) (hpull : IsPull h h') : linkNormSq h' ≤ b * linkNormSq h := by
  obtain ⟨φ, hφ⟩ := hcon h'
  have hcl' : ClosedNull h' := closedNull_of_isPull (Nc := Nc) hNf hcl hpull
  have h0 : linkPair h' (latticeGrad4D φ) = 0 := linkPair_latticeGrad_of_closedNull hcl' φ
  have e1 : linkNormSq h' =
      linkPair h (stapAvg (Nc := Nc) h' - stapAvg (Nc := Nc) (latticeGrad4D φ)) := by
    rw [linkPair_sub_right, ← hpull h', ← hpull (latticeGrad4D φ), h0, sub_zero,
      linkPair_self]
  have h2 := two_linkPair_le hb h
    (stapAvg (Nc := Nc) h' - stapAvg (Nc := Nc) (latticeGrad4D φ))
  rw [← e1] at h2
  have h3 : linkNormSq (stapAvg (Nc := Nc) h' - stapAvg (Nc := Nc) (latticeGrad4D φ)) / b ≤
      linkNormSq h' := by
    rw [div_le_iff₀ hb, mul_comm]
    exact hφ
  linarith

/-! ## Section 3. The bound of the compliances -/

/-- THE BOUND OF THE COMPLIANCES of `J` block steps under the contraction `b`:
    `compBound b a 0 = 0` and `compBound b a (J + 1) = b * compBound b a J + 1 / a J`. -/
def compBound (b : ℝ) (aSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | J + 1 => b * compBound b aSeq J + 1 / aSeq J

theorem compBound_zero (b : ℝ) (aSeq : ℕ → ℝ) : compBound b aSeq 0 = 0 := by
  simp only [compBound]

theorem compBound_succ (b : ℝ) (aSeq : ℕ → ℝ) (J : ℕ) :
    compBound b aSeq (J + 1) = b * compBound b aSeq J + 1 / aSeq J := by
  simp only [compBound]

theorem compBound_nonneg {b : ℝ} (hb : 0 ≤ b) {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ J : ℕ, 0 ≤ compBound b aSeq J
  | 0 => (compBound_zero b aSeq).ge
  | J + 1 => by
      rw [compBound_succ]
      exact add_nonneg (mul_nonneg hb (compBound_nonneg hb ha J))
        (div_nonneg zero_le_one (ha J).le)

/-- With sharpnesses at least `amin > 0` and `b < 1`:
    `compBound b a J ≤ 1 / (amin (1 - b))` at every depth. -/
theorem compBound_le {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) {aSeq : ℕ → ℝ} {amin : ℝ}
    (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) :
    ∀ J : ℕ, compBound b aSeq J ≤ 1 / (amin * (1 - b))
  | 0 => by
      have h1b : 0 < 1 - b := by linarith
      rw [compBound_zero]
      exact div_nonneg zero_le_one (mul_pos hamin h1b).le
  | J + 1 => by
      have h1b : 0 < 1 - b := by linarith
      have ih := compBound_le hb hb1 hamin ha J
      have h1 : 1 / aSeq J ≤ 1 / amin := one_div_le_one_div_of_le hamin (ha J)
      have h2 : b * compBound b aSeq J ≤ b * (1 / (amin * (1 - b))) :=
        mul_le_mul_of_nonneg_left ih hb
      have hy : (1 - b) * (1 / (1 - b)) = 1 := mul_one_div_cancel h1b.ne'
      have hxy : 1 / (amin * (1 - b)) = 1 / amin * (1 / (1 - b)) := by
        rw [div_mul_div_comm, one_mul]
      have e : b * (1 / (amin * (1 - b))) + 1 / amin = 1 / (amin * (1 - b)) := by
        rw [hxy]
        linear_combination (-(1 / amin)) * hy
      rw [compBound_succ]
      linarith

/-! ## Section 4. The value of a chain is read through a pair of readings -/

/-- THE VALUE OF A CHAIN READ THROUGH A PAIR OF READINGS: there are a source, a pair of
    readings of it into the link fields of the lattice with the constant `Mc` and a form `C`,
    and an element `z` of the source such that the pairing of the current `h` with the first
    reading of `z` is `C z` and `d ≤ C z + B |h|²`. -/
def ChainReads {E : Type uOne} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : Link4D N → E) (d Mc B : ℝ) : Prop :=
  ∃ (E₀ : Type uOne) (_ : AddCommGroup E₀) (T A : E₀ → Link4D N → E) (C : E₀ → ℝ) (z : E₀),
    CurlReading T A C Mc ∧ linkPair h (T z) = C z ∧ d ≤ C z + B * linkNormSq h

/-- **THE VALUE OF A CHAIN OF EVERY DEPTH IS READ THROUGH A PAIR OF READINGS, WITH THE BOUND
    OF THE COMPLIANCES.** Under the contraction `b` of the stapled average between every
    lattice and its double and `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`, for positive sharpnesses:
    the value `d` of a chain of the depth `J` of a current `h` that annihilates the closed
    fields is read through a pair of readings with the constant `Mc` and the bound
    `compBound b aSeq J`. -/
theorem chainReads_of_potChain {E : Type uOne} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b θ Mc : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hMc : 0 ≤ Mc)
    (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u : Link4D Nc → E) (d : ℝ),
      PotChain E aSeq J Nc h u d → ClosedNull h → ChainReads h d Mc (compBound b aSeq J)
  | 0, Nc, _, h, u, d, hc, _ => by
      obtain ⟨hY, hd⟩ := (potChain_zero aSeq Nc h u d).mp hc
      refine ⟨Link4D Nc → E, inferInstance, fun z ↦ z, fun z ↦ z, coarseCurlForm, u,
        curlReading_id hMc, ?_, ?_⟩
      · change linkPair h u = coarseCurlForm u
        rw [hY u, curlPair_self]
      · have e0 : compBound b aSeq 0 * linkNormSq h = 0 := by
          rw [compBound_zero, zero_mul]
        rw [e0, add_zero]
        exact hd.le
  | J + 1, Nc, _, h, u, d, hc, hcl => by
      obtain ⟨h', u', d', hpull, hch, _, hd⟩ := (potChain_succ aSeq J Nc h u d).mp hc
      have hcl' : ClosedNull h' :=
        closedNull_of_isPull (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hcl hpull
      obtain ⟨E₀, inst, T, A, C, z, hR, hz, hd'⟩ :=
        chainReads_of_potChain hb hθ hMc hfix hcon ha J (scaleBox4D 1 Nc) h' u' d' hch hcl'
      have hnorm : linkNormSq h' ≤ b * linkNormSq h :=
        linkNormSq_pull_le (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb (hcon Nc)
          hcl hpull
      have hB : 0 ≤ compBound b aSeq J := compBound_nonneg hb.le ha J
      refine ⟨E₀, inst, fun z ↦ stapAvg (Nc := Nc) (T z),
        fun z ↦ allOffsetsAvg (Nc := Nc) (A z), C, z,
        curlReading_step (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb.le hθ hfix
          (hcon Nc) hR, ?_, ?_⟩
      · change linkPair h (stapAvg (Nc := Nc) (T z)) = C z
        rw [← hpull (T z), hz]
      · have h1 : compBound b aSeq J * linkNormSq h' ≤
            compBound b aSeq J * (b * linkNormSq h) := mul_le_mul_of_nonneg_left hnorm hB
        have e : linkNormSq h / aSeq J = 1 / aSeq J * linkNormSq h := by ring
        have e2 : C z + (b * compBound b aSeq J + 1 / aSeq J) * linkNormSq h =
            C z + compBound b aSeq J * (b * linkNormSq h) + 1 / aSeq J * linkNormSq h := by
          ring
        rw [hd, compBound_succ, e, e2]
        linarith

/-! ## Section 5. The value of the chain of a Maxwell current -/

/-- **THE VALUE OF THE CHAIN OF THE MAXWELL CURRENT OF A FIELD.** If the value `d` is read
    through a pair of readings with the constant `Mc > 0` and the bound `B`, and the current
    `h` pairs with every field as the curls of `Y` pair with its curls, then for every
    `s > 0`:

        d ≤ (1 + s) curl (Y) + ((1 + 1/s) Mc + B) |h|². -/
theorem chainReads_value_le {E : Type uOne} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h Y : Link4D N → E} {d Mc B : ℝ}
    (hread : ChainReads h d Mc B) (hh : ∀ A : Link4D N → E, linkPair h A = curlPair Y A)
    (hMc : 0 < Mc) {s : ℝ} (hs : 0 < s) :
    d ≤ (1 + s) * coarseCurlForm Y + ((1 + 1 / s) * Mc + B) * linkNormSq h := by
  obtain ⟨E₀, inst, T, A, C, z, hR, hz, hd⟩ := hread
  obtain ⟨ψ, hψ⟩ := hR.near z
  have hcl : ClosedNull h := closedNull_of_curlPair hh
  have hsplit : T z = A z + latticeGrad4D ψ + (T z - A z - latticeGrad4D ψ) := by abel
  have h1 : C z = curlPair Y (A z) + linkPair h (T z - A z - latticeGrad4D ψ) := by
    have h1a : linkPair h (T z) = linkPair h (A z) + linkPair h (latticeGrad4D ψ) +
        linkPair h (T z - A z - latticeGrad4D ψ) := by
      conv_lhs => rw [hsplit]
      rw [linkPair_add_right, linkPair_add_right]
    rw [linkPair_latticeGrad_of_closedNull hcl ψ, add_zero, hh (A z), hz] at h1a
    exact h1a
  have h1s : 0 < 1 + s := by linarith
  have hs1 : s * (1 / s) = 1 := mul_one_div_cancel hs.ne'
  have hinv : 0 < 1 / s := one_div_pos.mpr hs
  have hq : 0 < 1 + 1 / s := by linarith
  have hβ : 0 < (1 + 1 / s) * Mc := mul_pos hq hMc
  have h2 := two_curlPair_le h1s Y (A z)
  have h3 := two_linkPair_le hβ h (T z - A z - latticeGrad4D ψ)
  have h4 : coarseCurlForm (A z) / (1 + s) ≤ C z / (1 + s) :=
    div_le_div_of_nonneg_right (hR.curl z) h1s.le
  have h5 : linkNormSq (T z - A z - latticeGrad4D ψ) / ((1 + 1 / s) * Mc) ≤
      Mc * C z / ((1 + 1 / s) * Mc) := div_le_div_of_nonneg_right hψ hβ.le
  have e7 : Mc * C z / ((1 + 1 / s) * Mc) = C z / (1 + 1 / s) := by
    rw [mul_comm Mc (C z), mul_div_mul_right _ _ hMc.ne']
  have e6 : C z / (1 + s) + C z / (1 + 1 / s) = C z := by
    rw [div_add_div _ _ h1s.ne' hq.ne', div_eq_iff (mul_ne_zero h1s.ne' hq.ne')]
    linear_combination (-(C z)) * hs1
  have e8 : ((1 + 1 / s) * Mc + B) * linkNormSq h =
      (1 + 1 / s) * Mc * linkNormSq h + B * linkNormSq h := by ring
  rw [e8]
  rw [e7] at h5
  linarith

/-! ## Section 6. The form of `J` block steps from below by the curl form with the
coefficient one -/

/-- **THE FORM OF `J` BLOCK STEPS FROM BELOW BY THE CURL FORM WITH THE COEFFICIENT ONE, AT
    EVERY DEPTH.** For a finite-dimensional `E`, under the contraction `b` of the stapled
    average between every lattice and its double and `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`,
    for positive sharpnesses, a link field `Y` of the lattice `Nc` with its Maxwell current
    `h` (`⟨h, A⟩ = Σ_P ⟪curl Y P, curl A P⟫` at every field `A`) and every `s > 0`:

        (1 - s) curl (Y) - ((1 + 1/s) Mc + compBound b aSeq J) |h|²
          ≤ iterBlockSchurForm4D E aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_curl_one {E : Type uOne} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {b θ Mc : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    (hMc : 0 < Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h Y : Link4D Nc → E} (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A) {s : ℝ}
    (hs : 0 < s) :
    (1 - s) * coarseCurlForm Y - ((1 + 1 / s) * Mc + compBound b aSeq J) * linkNormSq h ≤
      iterBlockSchurForm4D E aSeq J Nc Y := by
  have hcl : ClosedNull h := closedNull_of_curlPair hh
  obtain ⟨u, d, hc, hp⟩ := exists_isPotential_iterBlockSchurForm4D ha J Nc h hcl
  have hread := chainReads_of_potChain hb hθ hMc.le hfix hcon ha J Nc h u d hc hcl
  have hd := chainReads_value_le hread hh hMc hs
  have h1 := hp.1 Y
  rw [hh Y, curlPair_self] at h1
  have e : (1 - s) * coarseCurlForm Y =
      2 * coarseCurlForm Y - (1 + s) * coarseCurlForm Y := by ring
  rw [e]
  linarith

/-- **THE FORM OF `J` BLOCK STEPS AT A FIELD, AT THE POTENTIAL OF ITS MAXWELL CURRENT.** For
    nonnegative sharpnesses, a field `Y` with its Maxwell current `h` and a potential `u` of
    `h` under the form of `J` block steps with the value `d`:

        Q_J (Y) = 2 curl (Y) - d + Q_J (Y - u). -/
theorem iterBlockSchurForm4D_eq_two_curl_sub_value_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {h u Y : Link4D Nc → E} {d : ℝ}
    (hh : ∀ A : Link4D Nc → E, linkPair h A = curlPair Y A)
    (hp : IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d) :
    iterBlockSchurForm4D E aSeq J Nc Y =
      2 * coarseCurlForm Y - d + iterBlockSchurForm4D E aSeq J Nc (Y - u) := by
  have h1 := (iterBlockSchurForm4D_add_of_isPotential ha J Nc hp (Y - u)).1
  have e : u + (Y - u) = Y := by abel
  rw [e, linkPair_sub_right, hh Y, curlPair_self, hp.2.2] at h1
  linarith

/-! ## Section 7. Fields with values in a Euclidean space: no hypothesis on the reading -/

/-- **THE SAME FOR FIELDS WITH VALUES IN A EUCLIDEAN SPACE.** With sharpnesses at least
    `amin > 0`, a field `Y` with its Maxwell current `h` and every `s > 0`, at every depth:

        (1 - s) curl (Y) - ((1 + 1/s) 10533 + 36 / (19 amin)) |h|²
          ≤ iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_curl_one_euclidean {ι : Type uOne} [Fintype ι]
    {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {h Y : Link4D Nc → EuclideanSpace ℝ ι}
    (hh : ∀ A : Link4D Nc → EuclideanSpace ℝ ι, linkPair h A = curlPair Y A) {s : ℝ}
    (hs : 0 < s) :
    (1 - s) * coarseCurlForm Y - ((1 + 1 / s) * 10533 + 36 / (19 * amin)) * linkNormSq h ≤
      iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y := by
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ hamin.trans_le (ha k)
  have h1 := iterBlockSchurForm4D_ge_curl_one (E := EuclideanSpace ℝ ι) (b := 17 / 36)
    (θ := 1 / 2) (Mc := 10533) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun M _ ↦ stapContracts_euclidean (stapContracts_real (fun _ ↦ rfl))) ha0 J Nc hh hs
  have h2 := compBound_le (b := 17 / 36) (by norm_num) (by norm_num) hamin ha J
  have h19 : (0 : ℝ) < 1 - 17 / 36 := by norm_num
  have h19' : (0 : ℝ) < 19 := by norm_num
  have e : 1 / (amin * (1 - 17 / 36)) = 36 / (19 * amin) := by
    rw [div_eq_div_iff (mul_pos hamin h19).ne' (mul_pos h19' hamin).ne']
    ring
  rw [e] at h2
  have hN : 0 ≤ linkNormSq h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : compBound (17 / 36) aSeq J * linkNormSq h ≤ 36 / (19 * amin) * linkNormSq h :=
    mul_le_mul_of_nonneg_right h2 hN
  have e2 : ((1 + 1 / s) * 10533 + 36 / (19 * amin)) * linkNormSq h =
      (1 + 1 / s) * 10533 * linkNormSq h + 36 / (19 * amin) * linkNormSq h := by ring
  have e3 : ((1 + 1 / s) * 10533 + compBound (17 / 36) aSeq J) * linkNormSq h =
      (1 + 1 / s) * 10533 * linkNormSq h + compBound (17 / 36) aSeq J * linkNormSq h := by
    ring
  rw [e3] at h1
  rw [e2]
  linarith

end

end Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
