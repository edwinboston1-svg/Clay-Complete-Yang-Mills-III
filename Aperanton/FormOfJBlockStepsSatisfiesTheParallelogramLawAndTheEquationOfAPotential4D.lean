/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
/-!
# The form of J block steps satisfies the parallelogram law, and the equation of a potential

Namespace
`Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`blockSchurStepForm4D`, `iterBlockSchurForm4D`,
`blockSchurStepForm4D_nonneg_homog_and_gauge_inv`,
`iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le` of root 872 (the form of a block step and
of `J` block steps: an infimum over the fields off the trees; nonnegative, homogeneous of the
degree two); `linStapledAvg` of root 485, `extendTreeZero`; `coarseCurlForm` of root 2466,
`linPlaqCurl_add_fields` of root 2474; `linkPair`, `IsPotential`, `linkPair_add_right`,
`linkPair_sub_right`, `linkPair_smul_right`, `iterBlockSchurForm4D_succ_eq` of root 2499.

## What it proves

1. `ParaLaw q`: the parallelogram law `q (Y + Z) + q (Y - Z) = 2 q Y + 2 q Z`. `polarOf q u Y`:
   the polar `(q (u + Y) - q (u - Y)) / 4`. `paraLaw_add_eq`:
   `q (u + Y) = q u + q Y + 2 polarOf q u Y`. `polarOf_zero`, `polarOf_add_sub`,
   `polarOf_nsmul`: under the parallelogram law the polar is additive in the natural multiples
   of its second argument.
2. `linPlaqCurl_sub_fields`, `paraLaw_coarseCurlForm`: the curl form satisfies the
   parallelogram law. `paraLaw_blockSchurStepForm4D`: ONE BLOCK STEP KEEPS THE PARALLELOGRAM
   LAW: for `0 ≤ a` and a nonnegative form `q` of the fine lattice, homogeneous of the degree
   two and with the parallelogram law, the form `blockSchurStepForm4D hNf a q` has the
   parallelogram law. `paraLaw_iterBlockSchurForm4D`: THE FORM OF `J` BLOCK STEPS SATISFIES THE
   PARALLELOGRAM LAW AT EVERY DEPTH.
3. `polarOf_eq_linkPair_of_isPotential`: THE EQUATION OF A POTENTIAL: for a form `q` with the
   parallelogram law, homogeneous of the degree two, and a potential `u` of the current `h`:
   `polarOf q u Y = ⟨h, Y⟩` at every field `Y`. `form_add_of_isPotential`:
   `q (u + Y) = d + 2 ⟨h, Y⟩ + q Y`. `linkPair_sq_le_of_isPotential`: for a nonnegative form
   homogeneous of the degree two, `⟨h, Y⟩² ≤ d · q Y`.
4. `iterBlockSchurForm4D_add_of_isPotential`: for nonnegative sharpnesses and a potential `u`
   of `h` under the form of `J` block steps with the value `d`, at every field `Y`:
   `Q_J (u + Y) = d + 2 ⟨h, Y⟩ + Q_J (Y)` and `⟨h, Y⟩² ≤ d · Q_J (Y)`.

## The row

Root 872 holds that the form of `J` block steps is nonnegative, homogeneous of the degree two
and unchanged by the gradients; a search by name and by conclusion over the statement index of
07:28 finds no statement that it is a quadratic form (no parallelogram law, no bilinear form,
no polar). The form is an iterated infimum, and an infimum of quadratic functions over a part
of the variables is quadratic; the usual proof takes a field at which the infimum is attained.
Here no such field is used: for fields `X₁`, `X₂` near the two infima the sum and the
difference are fields for `Y₁ + Y₂` and `Y₁ - Y₂`, which gives one inequality of the law; the
same inequality at the pair `(Y₁ + Y₂, Y₁ - Y₂)` with the homogeneity gives the other. With the
law, a potential of a current (root 2499) solves the equation of the form: its polar with any
field is the pairing of the current with the field. Statement 4 is the form in which a
potential is used under the weight of a level: the form at the potential plus a field is the
value plus a linear term plus the form of the field (the completion of the square round the
potential), and the pairing of the current with any field is bounded by the value and the form
(`d / κ` is the variance of the observable under `exp (-(κ / 2) Q_J)`, and the bound is the
inequality of Cauchy and Schwarz for that form).

## The constants at the values the hypotheses force

Identities, and one inequality with the constant one.

## The controls

At the desk. One variable, `q x = c x²` with `c > 0`: the potential of `h` is `u = h / c` with
`d = h² / c`; the polar of `q` at `u` and `y` is `c u y = h y`; `q (u + y) = c u² + 2 c u y +
c y² = d + 2 h y + q y`; `(h y)² ≤ (h² / c) (c y²)` with equality. A function with the
parallelogram law that is not homogeneous (`q = 0` off a subgroup is not admitted by the
homogeneity over the reals): the hypothesis of homogeneity is used at the multiples `1 / n`.

## The field it works towards

The linear part of the force of the classical potential of a level at a potential of a
current, which the equation of one link of the laws at the scale of the lattice reads under
the weight of a level (the member `cov_leading` of the class of a level and the step of the
stiffness, `wall2_1221/PLAN.md` sections 24.61, 24.62), for the two-point clause and the
four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D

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
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le
    blockSchurStepForm4D_nonneg_homog_and_gauge_inv)
open private linStapledAvg_add_msfc linStapledAvg_sub_msfc extendTreeZero_add_msfc
  extendTreeZero_sub_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-! ## Section 1. The parallelogram law and the polar of a function -/

/-- THE PARALLELOGRAM LAW of a real function on an additive group. -/
def ParaLaw {V : Type*} [AddCommGroup V] (q : V → ℝ) : Prop :=
  ∀ Y Z : V, q (Y + Z) + q (Y - Z) = 2 * q Y + 2 * q Z

/-- The polar of a real function on an additive group: `(q (u + Y) - q (u - Y)) / 4`. -/
def polarOf {V : Type*} [AddCommGroup V] (q : V → ℝ) (u Y : V) : ℝ :=
  (q (u + Y) - q (u - Y)) / 4

theorem paraLaw_add_eq {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q) (u Y : V) :
    q (u + Y) = q u + q Y + 2 * polarOf q u Y := by
  have h := hq u Y
  unfold polarOf
  linarith

theorem polarOf_zero {V : Type*} [AddCommGroup V] (q : V → ℝ) (u : V) : polarOf q u 0 = 0 := by
  unfold polarOf
  rw [add_zero, sub_zero, sub_self, zero_div]

/-- Under the parallelogram law the polar at the sum and at the difference of two elements
    adds to twice the polar at the first. -/
theorem polarOf_add_sub {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q)
    (u Y Z : V) : polarOf q u (Y + Z) + polarOf q u (Y - Z) = 2 * polarOf q u Y := by
  have h1 := hq (u + Y) Z
  have h2 := hq (u - Y) Z
  have e1 : u + (Y + Z) = u + Y + Z := by abel
  have e2 : u - (Y + Z) = u - Y - Z := by abel
  have e3 : u + (Y - Z) = u + Y - Z := by abel
  have e4 : u - (Y - Z) = u - Y + Z := by abel
  unfold polarOf
  rw [e1, e2, e3, e4]
  linarith

/-- Under the parallelogram law the polar is additive in the natural multiples of its second
    argument. -/
theorem polarOf_nsmul {V : Type*} [AddCommGroup V] {q : V → ℝ} (hq : ParaLaw q) (u Y : V) :
    ∀ n : ℕ, polarOf q u (n • Y) = n * polarOf q u Y ∧
      polarOf q u ((n + 1) • Y) = (n + 1 : ℕ) * polarOf q u Y := by
  intro n
  induction n with
  | zero =>
    constructor
    · rw [zero_nsmul, polarOf_zero]
      simp
    · rw [zero_add, one_nsmul]
      simp
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    have h2 := polarOf_add_sub hq u ((n + 1) • Y) Y
    have e1 : (n + 1) • Y + Y = (n + 1 + 1) • Y := (succ_nsmul Y (n + 1)).symm
    have e2 : (n + 1) • Y - Y = n • Y := by
      rw [succ_nsmul]
      abel
    rw [e1, e2, h0, h1] at h2
    push_cast at h2 ⊢
    linarith

/-! ## Section 2. The parallelogram law of the form of J block steps -/

theorem linPlaqCurl_sub_fields {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (u v : Link4D N → E) (P : Plaquette4D N) :
    linPlaqCurl (u - v) P = linPlaqCurl u P - linPlaqCurl v P := by
  unfold linPlaqCurl
  dsimp only [Pi.sub_apply]
  abel

/-- The curl form of a lattice satisfies the parallelogram law. -/
theorem paraLaw_coarseCurlForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    ParaLaw (fun Y : Link4D N → E ↦ coarseCurlForm Y) := by
  unfold ParaLaw
  intro Y Z
  change coarseCurlForm (Y + Z) + coarseCurlForm (Y - Z) =
    2 * coarseCurlForm Y + 2 * coarseCurlForm Z
  unfold coarseCurlForm
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_add_fields, linPlaqCurl_sub_fields]
  have h := parallelogram_law_with_norm ℝ (linPlaqCurl Y P) (linPlaqCurl Z P)
  linarith

/-- **ONE BLOCK STEP KEEPS THE PARALLELOGRAM LAW.** For `0 ≤ a` and a nonnegative form `q` of
    the fine lattice that is homogeneous of the degree two and satisfies the parallelogram
    law, the form `blockSchurStepForm4D hNf a q` of the block step satisfies the parallelogram
    law. No field at which the infimum is attained is used. -/
theorem paraLaw_blockSchurStepForm4D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a)
    {q : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_hom : ∀ (c : ℝ) (A : Link4D Nf → E), q (c • A) = c ^ 2 * q A) (hq : ParaLaw q) :
    ParaLaw (blockSchurStepForm4D hNf a q) := by
  have hobj_nn : ∀ (Y : Link4D Nc → E) (X : NonTreeLink4D Nc Nf → E),
      0 ≤ q (extendTreeZero X) + a * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 :=
    fun Y X ↦ add_nonneg (hq_nn _) (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hbdd : ∀ Y : Link4D Nc → E, BddBelow (Set.range fun X : NonTreeLink4D Nc Nf → E ↦
      q (extendTreeZero X) + a * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) :=
    fun Y ↦ ⟨0, by
      rintro _ ⟨X, rfl⟩
      exact hobj_nn Y X⟩
  have hle : ∀ (Y : Link4D Nc → E) (X : NonTreeLink4D Nc Nf → E),
      blockSchurStepForm4D hNf a q Y ≤ q (extendTreeZero X) + a * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 :=
    fun Y X ↦ ciInf_le (hbdd Y) X
  have hge : ∀ (Y : Link4D Nc → E) (c : ℝ),
      (∀ X : NonTreeLink4D Nc Nf → E, c ≤ q (extendTreeZero X) + a * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2) →
      c ≤ blockSchurStepForm4D hNf a q Y :=
    fun Y c hc ↦ le_ciInf hc
  have hkey : ∀ (Y₁ Y₂ : Link4D Nc → E) (X₁ X₂ : NonTreeLink4D Nc Nf → E),
      (q (extendTreeZero (X₁ + X₂)) + a * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero (X₁ + X₂)) ℓ - (Y₁ + Y₂) ℓ‖ ^ 2) +
        (q (extendTreeZero (X₁ - X₂)) + a * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero (X₁ - X₂)) ℓ - (Y₁ - Y₂) ℓ‖ ^ 2) =
      2 * (q (extendTreeZero X₁) + a * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero X₁) ℓ - Y₁ ℓ‖ ^ 2) +
        2 * (q (extendTreeZero X₂) + a * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero X₂) ℓ - Y₂ ℓ‖ ^ 2) := by
    intro Y₁ Y₂ X₁ X₂
    have hqp := hq (extendTreeZero X₁) (extendTreeZero X₂)
    rw [← extendTreeZero_add_msfc, ← extendTreeZero_sub_msfc] at hqp
    have hsum : (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero (X₁ + X₂)) ℓ - (Y₁ + Y₂) ℓ‖ ^ 2) +
        (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc) (extendTreeZero (X₁ - X₂)) ℓ - (Y₁ - Y₂) ℓ‖ ^ 2) =
        2 * (∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) (extendTreeZero X₁) ℓ - Y₁ ℓ‖ ^ 2) +
          2 * (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (Nc := Nc) (extendTreeZero X₂) ℓ - Y₂ ℓ‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have e1 : linStapledAvg (Nc := Nc) (extendTreeZero (X₁ + X₂)) ℓ - (Y₁ + Y₂) ℓ =
          (linStapledAvg (Nc := Nc) (extendTreeZero X₁) ℓ - Y₁ ℓ) +
            (linStapledAvg (Nc := Nc) (extendTreeZero X₂) ℓ - Y₂ ℓ) := by
        rw [extendTreeZero_add_msfc, linStapledAvg_add_msfc, Pi.add_apply]
        abel
      have e2 : linStapledAvg (Nc := Nc) (extendTreeZero (X₁ - X₂)) ℓ - (Y₁ - Y₂) ℓ =
          (linStapledAvg (Nc := Nc) (extendTreeZero X₁) ℓ - Y₁ ℓ) -
            (linStapledAvg (Nc := Nc) (extendTreeZero X₂) ℓ - Y₂ ℓ) := by
        rw [extendTreeZero_sub_msfc, linStapledAvg_sub_msfc, Pi.sub_apply]
        abel
      rw [e1, e2]
      have h := parallelogram_law_with_norm ℝ
        (linStapledAvg (Nc := Nc) (extendTreeZero X₁) ℓ - Y₁ ℓ)
        (linStapledAvg (Nc := Nc) (extendTreeZero X₂) ℓ - Y₂ ℓ)
      linarith
    have hmul := congrArg (fun t : ℝ ↦ a * t) hsum
    simp only [mul_add] at hmul
    linarith [hqp, hmul]
  have hhalf : ∀ Y₁ Y₂ : Link4D Nc → E,
      blockSchurStepForm4D hNf a q (Y₁ + Y₂) + blockSchurStepForm4D hNf a q (Y₁ - Y₂) ≤
        2 * blockSchurStepForm4D hNf a q Y₁ + 2 * blockSchurStepForm4D hNf a q Y₂ := by
    intro Y₁ Y₂
    have h1 : ∀ X₂ : NonTreeLink4D Nc Nf → E,
        (blockSchurStepForm4D hNf a q (Y₁ + Y₂) + blockSchurStepForm4D hNf a q (Y₁ - Y₂) -
            2 * (q (extendTreeZero X₂) + a * ∑ ℓ : Link4D Nc,
              ‖linStapledAvg (Nc := Nc) (extendTreeZero X₂) ℓ - Y₂ ℓ‖ ^ 2)) / 2 ≤
          blockSchurStepForm4D hNf a q Y₁ := by
      intro X₂
      refine hge Y₁ _ fun X₁ ↦ ?_
      have h3 := hle (Y₁ + Y₂) (X₁ + X₂)
      have h4 := hle (Y₁ - Y₂) (X₁ - X₂)
      have h5 := hkey Y₁ Y₂ X₁ X₂
      linarith
    have h2 : (blockSchurStepForm4D hNf a q (Y₁ + Y₂) +
          blockSchurStepForm4D hNf a q (Y₁ - Y₂) -
            2 * blockSchurStepForm4D hNf a q Y₁) / 2 ≤ blockSchurStepForm4D hNf a q Y₂ := by
      refine hge Y₂ _ fun X₂ ↦ ?_
      have h3 := h1 X₂
      linarith
    linarith
  have hprops := blockSchurStepForm4D_nonneg_homog_and_gauge_inv (E := E) hNf ha hq_nn
  have hhom := hprops.2.2.1 hq_hom
  unfold ParaLaw
  intro Y₁ Y₂
  refine le_antisymm (hhalf Y₁ Y₂) ?_
  have h6 := hhalf (Y₁ + Y₂) (Y₁ - Y₂)
  have e1 : Y₁ + Y₂ + (Y₁ - Y₂) = (2 : ℝ) • Y₁ := by
    rw [two_smul]
    abel
  have e2 : Y₁ + Y₂ - (Y₁ - Y₂) = (2 : ℝ) • Y₂ := by
    rw [two_smul]
    abel
  rw [e1, e2, hhom 2 Y₁, hhom 2 Y₂] at h6
  linarith

/-- **THE FORM OF `J` BLOCK STEPS SATISFIES THE PARALLELOGRAM LAW AT EVERY DEPTH.** -/
theorem paraLaw_iterBlockSchurForm4D {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      ParaLaw (iterBlockSchurForm4D E aSeq J Nc)
  | 0, Nc, _ => by
      have h := paraLaw_coarseCurlForm (E := E) (N := Nc)
      exact h
  | J + 1, Nc, _ => by
      have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha J
        (scaleBox4D 1 Nc)
      rw [iterBlockSchurForm4D_succ_eq]
      exact paraLaw_blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
        (ha J) hprops.2.1 hprops.2.2.1 (paraLaw_iterBlockSchurForm4D ha J (scaleBox4D 1 Nc))

/-! ## Section 3. The equation of a potential -/

/-- **THE EQUATION OF A POTENTIAL.** For a form `q` of the link fields of a lattice that
    satisfies the parallelogram law and is homogeneous of the degree two, and a potential `u`
    of the current `h` under `q`: the polar of `q` at `u` and any field `Y` is the pairing of
    `h` with `Y`. -/
theorem polarOf_eq_linkPair_of_isPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {q : (Link4D N → E) → ℝ} (hq : ParaLaw q)
    (hq_hom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A)
    {h u : Link4D N → E} {d : ℝ} (hp : IsPotential q h u d) (Y : Link4D N → E) :
    polarOf q u Y = linkPair h Y := by
  obtain ⟨hle, heq, hpair⟩ := hp
  have hA : ∀ Z : Link4D N → E, |2 * linkPair h Z - 2 * polarOf q u Z| ≤ q Z := by
    intro Z
    have h1 := hle (u + Z)
    have h2 := hle (u - Z)
    have h3 := paraLaw_add_eq hq u Z
    have h4 := hq u Z
    rw [linkPair_add_right] at h1
    rw [linkPair_sub_right] at h2
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  have hx : 0 < |2 * linkPair h Y - 2 * polarOf q u Y| := by
    rw [abs_pos]
    intro h0
    apply hne
    linarith
  have hqY : 0 ≤ q Y := (abs_nonneg _).trans (hA Y)
  obtain ⟨n, hn⟩ := exists_nat_gt (q Y / |2 * linkPair h Y - 2 * polarOf q u Y|)
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (div_nonneg hqY hx.le) hn
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have hZ := hA ((n : ℝ)⁻¹ • Y)
  have e1 : linkPair h ((n : ℝ)⁻¹ • Y) = (n : ℝ)⁻¹ * linkPair h Y :=
    linkPair_smul_right h Y _
  have e2 : polarOf q u ((n : ℝ)⁻¹ • Y) = (n : ℝ)⁻¹ * polarOf q u Y := by
    have h5 := (polarOf_nsmul hq u ((n : ℝ)⁻¹ • Y) n).1
    have e3 : n • ((n : ℝ)⁻¹ • Y) = Y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnne, one_smul]
    rw [e3] at h5
    rw [h5, ← mul_assoc, inv_mul_cancel₀ hnne, one_mul]
  have e4 : q ((n : ℝ)⁻¹ • Y) = ((n : ℝ)⁻¹) ^ 2 * q Y := hq_hom _ Y
  rw [e1, e2, e4] at hZ
  have e5 : 2 * ((n : ℝ)⁻¹ * linkPair h Y) - 2 * ((n : ℝ)⁻¹ * polarOf q u Y) =
      (n : ℝ)⁻¹ * (2 * linkPair h Y - 2 * polarOf q u Y) := by ring
  rw [e5, abs_mul, abs_of_pos (inv_pos.mpr hn0)] at hZ
  have h6 : |2 * linkPair h Y - 2 * polarOf q u Y| ≤ (n : ℝ)⁻¹ * q Y := by
    have h7 := mul_le_mul_of_nonneg_left hZ hn0.le
    have e6 : (n : ℝ) * ((n : ℝ)⁻¹ * |2 * linkPair h Y - 2 * polarOf q u Y|) =
        |2 * linkPair h Y - 2 * polarOf q u Y| := by
      rw [← mul_assoc, mul_inv_cancel₀ hnne, one_mul]
    have e7 : (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 * q Y) = (n : ℝ)⁻¹ * q Y := by
      rw [pow_two, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnne, one_mul]
    rw [e6, e7] at h7
    exact h7
  have h8 : q Y < (n : ℝ) * |2 * linkPair h Y - 2 * polarOf q u Y| :=
    (div_lt_iff₀ hx).mp hn
  have h9 : (n : ℝ) * |2 * linkPair h Y - 2 * polarOf q u Y| ≤ q Y := by
    have h10 := mul_le_mul_of_nonneg_left h6 hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hnne, one_mul] at h10
    exact h10
  linarith

/-- **THE FORM AT A POTENTIAL PLUS A FIELD.** Under the hypotheses of
    `polarOf_eq_linkPair_of_isPotential`: `q (u + Y) = d + 2 ⟨h, Y⟩ + q Y` at every field. -/
theorem form_add_of_isPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {q : (Link4D N → E) → ℝ} (hq : ParaLaw q)
    (hq_hom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A)
    {h u : Link4D N → E} {d : ℝ} (hp : IsPotential q h u d) (Y : Link4D N → E) :
    q (u + Y) = d + 2 * linkPair h Y + q Y := by
  rw [paraLaw_add_eq hq u Y, polarOf_eq_linkPair_of_isPotential hq hq_hom hp Y, hp.2.1]
  ring

/-- **THE PAIRING OF A CURRENT WITH A FIELD AGAINST THE VALUE AND THE FORM.** For a nonnegative
    form `q` that is homogeneous of the degree two and a potential of `h` under `q` with the
    value `d`: `⟨h, Y⟩² ≤ d · q Y` at every field. -/
theorem linkPair_sq_le_of_isPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {q : (Link4D N → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_hom : ∀ (c : ℝ) (A : Link4D N → E), q (c • A) = c ^ 2 * q A)
    {h u : Link4D N → E} {d : ℝ} (hp : IsPotential q h u d) (Y : Link4D N → E) :
    linkPair h Y ^ 2 ≤ d * q Y := by
  have ht : ∀ t : ℝ, 2 * t * linkPair h Y - t ^ 2 * q Y ≤ d := by
    intro t
    have h1 := hp.1 (t • Y)
    rw [linkPair_smul_right, hq_hom] at h1
    linarith
  rcases (hq_nn Y).lt_or_eq with hqpos | hq0
  · have hq0' : q Y ≠ 0 := hqpos.ne'
    have h1 := ht (linkPair h Y / q Y)
    have e2 : (linkPair h Y / q Y) ^ 2 * q Y = linkPair h Y ^ 2 / q Y := by
      rw [div_pow, pow_two (q Y), ← div_div, div_mul_cancel₀ _ hq0']
    have e1 : 2 * (linkPair h Y / q Y) * linkPair h Y - (linkPair h Y / q Y) ^ 2 * q Y =
        linkPair h Y ^ 2 / q Y := by
      rw [e2]
      ring
    rw [e1, div_le_iff₀ hqpos] at h1
    exact h1
  · have hz : linkPair h Y = 0 := by
      by_contra hne
      have h1 := ht ((d + 1) / linkPair h Y)
      rw [← hq0, mul_zero, sub_zero, mul_assoc, div_mul_cancel₀ _ hne] at h1
      have h2 := ht 0
      norm_num at h2
      linarith
    rw [hz, ← hq0, mul_zero]
    norm_num

/-- **THE FORM OF `J` BLOCK STEPS AT A POTENTIAL PLUS A FIELD.** For nonnegative sharpnesses and
    a potential `u` of the current `h` under `iterBlockSchurForm4D E aSeq J Nc` with the value
    `d`: at every field `Y`,

        Q_J (u + Y) = d + 2 ⟨h, Y⟩ + Q_J (Y),   ⟨h, Y⟩² ≤ d · Q_J (Y). -/
theorem iterBlockSchurForm4D_add_of_isPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 ≤ aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {h u : Link4D Nc → E} {d : ℝ}
    (hp : IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d) (Y : Link4D Nc → E) :
    iterBlockSchurForm4D E aSeq J Nc (u + Y) =
        d + 2 * linkPair h Y + iterBlockSchurForm4D E aSeq J Nc Y ∧
      linkPair h Y ^ 2 ≤ d * iterBlockSchurForm4D E aSeq J Nc Y := by
  have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha J Nc
  exact ⟨form_add_of_isPotential (paraLaw_iterBlockSchurForm4D ha J Nc) hprops.2.2.1 hp Y,
    linkPair_sq_le_of_isPotential hprops.2.1 hprops.2.2.1 hp Y⟩

end

end Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
