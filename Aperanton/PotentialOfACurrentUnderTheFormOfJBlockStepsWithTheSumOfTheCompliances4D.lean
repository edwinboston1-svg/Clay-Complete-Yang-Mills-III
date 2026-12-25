/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
import Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
import Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
import Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
/-!
# The potential of a current under the form of J block steps, with the sum of the compliances

Namespace
`Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`blockSchurStepForm4D`, `iterBlockSchurForm4D` and
`iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le` of root 872 (the form of `J` block steps,
an iterated infimum over the fields off the trees, nonnegative and unchanged by the
gradients); `linStapledAvg` of root 485 and `stapAvg`, `stapAvg_add` of root 2477;
`blockSchurStepForm4D_nonneg_homog_and_gauge_inv` of root 872; `descendBlockSchurForm4D` of
root 900 (the form of `J` block steps over any form of the finest lattice);
`projectNonTreeGauge4D`, `cellTreePotential4D`,
`projectNonTreeGauge4D_preserves_curl_and_stapledAvg` of root 864 (a fine field is its tree
gauge plus a gradient, with the same stapled average); `linkNormSq` of root 2417;
`coarseCurlForm`, `allOffsetsAvg`,
`sum_linStapledAvg_sub_allOffsetsAvg_sq_le` of root 2466; `coarseCurlForm_allOffsetsAvg_le`,
`coarseCurlForm_add_le`, `coarseCurlForm_le_linkNormSq`, `linPlaqCurl_add_fields` of root 2474;
`scaleBox4D` of root 491.

## What it proves

1. `linkPair`, `curlPair`, `platePair`: the pairing of two link fields, of their curls, and of
   a field of the plaquettes with the curl of a link field. `IsPotential q h u d`: THE
   POTENTIAL OF A CURRENT UNDER A FORM, WITH ITS VALUE: `2 ⟨h, Y⟩ - q Y ≤ d` at every field
   `Y`, `q u = d` and `⟨h, u⟩ = d`; so `u` is a point of the maximum of `Y ↦ 2 ⟨h, Y⟩ - q Y`
   and `d` is the maximum. `IsPull h h'`: the current `h'` of the fine lattice pairs with a
   fine field as `h` pairs with its stapled average. `isPotential_le_form`.
2. `blockSchurStepForm4D_stapAvg_add_le`: the form of a block step at `stapAvg u' + a⁻¹ • h`
   is at most `q u' + |h|² / a` (the tree gauge of `u'` is a field of the infimum).
   `isPotential_blockSchurStepForm4D`: ONE BLOCK STEP. For `0 < a` and a nonnegative form `q`
   of the fine lattice unchanged by the gradients: if `h'` is the pull of `h` and `u'` a
   potential of `h'` under `q` with the value `d'`, then `stapAvg u' + a⁻¹ • h` is a potential
   of `h` under `blockSchurStepForm4D hNf a q` with the value `d' + |h|² / a`: THE COMPLIANCE
   `1 / a` OF THE KERNEL IS ADDED, with no loss.
3. `PotChain E aSeq J Nc h u d` (with `potChain_zero`, `potChain_succ`): THE CHAIN OF THE
   POTENTIALS THROUGH `J` BLOCK STEPS: at the depth `0` the current of the curl of `u` with
   the value the curl form of `u`; at the depth `J + 1` a pull `h'`, a chain of the depth `J`
   for `h'` on the doubled lattice with the potential `u'` and the value `d'`, the potential
   `stapAvg u' + (aSeq J)⁻¹ • h` and the value `d' + |h|² / aSeq J`.
   `isPotential_of_potChain`: for positive sharpnesses the potential of a chain is a potential
   of its current under `iterBlockSchurForm4D E aSeq J Nc` with the value of the chain, AT
   EVERY DEPTH: the value is the curl form of the potential on the finest lattice plus the sum
   over the steps of the squared norm of the pulled current over the sharpness.
4. `potChain_form_step`: THE MINIMISER OF THE LAST BLOCK STEP ALONG A CHAIN:
   `Q_(J+1) (u) = Q_J (u') + aSeq J · |u - stapAvg u'|²` and `aSeq J • (u - stapAvg u') = h`.
5. `l2Map`, `exists_adjoint_field`, `exists_normal_solution`: for a finite-dimensional `E` and
   a linear map `L` of fields over finite index sets: every field has an adjoint image, and
   the normal equation `Σ ⟪h i, Y i⟫ = Σ ⟪L u k, L Y k⟫` has a solution `u` for every `h`
   that annihilates the kernel of `L`. `curlMapLin`, `stapMapLin`: the curl and the stapled
   average as linear maps.
6. `ClosedNull h`: the current annihilates the closed fields. `exists_isPull`;
   `coarseCurlForm_stapAvg_le`: the curl form of the stapled average is at most `49154` times
   the curl form of the fine field; `closedNull_of_isPull`; `exists_base_potential`.
7. `exists_potChain`, `exists_isPotential_iterBlockSchurForm4D`: EVERY CURRENT THAT ANNIHILATES
   THE CLOSED FIELDS HAS A POTENTIAL UNDER THE FORM OF `J` BLOCK STEPS, AT EVERY DEPTH, WITH
   THE VALUE OF ITS CHAIN. `exists_potential_of_curl_observable`: for a field `b` of the
   plaquettes, the current of the observable `Y ↦ Σ_P ⟪b P, curl Y P⟫` and its potential at
   every depth.
8. `isPotential_descendBlockSchurForm4D`: THE SAME OVER ANY FORM OF THE FINEST LATTICE. For a
   nonnegative form `q_top` of the lattice `scaleBox4D J Nc` unchanged by the gradients,
   currents `h i`, fields `u i` and values `d i` on the lattices `scaleBox4D i Nc` with
   `h (i + 1)` the pull of `h i`, `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i`,
   `d i = d (i + 1) + |h i|² / aSeq i` for `i < J`, and `u J` a potential of `h J` under
   `q_top` with the value `d J`: `u 0` is a potential of `h 0` under
   `descendBlockSchurForm4D E aSeq Nc J q_top` with the value `d 0`.
   `descendBlockSchurForm4D_le_along_chain`: OVER ANOTHER FORM `q'` OF THE FINEST LATTICE,
   along the fields of a chain:
   `descendBlockSchurForm4D E aSeq Nc J q' (u 0) ≤ q' (u J) + Σ_{i < J} |h i|² / aSeq i`; so
   the form of `J` block steps over `q'` at the potential is at most its value over `q_top` plus
   `q' (u J) - q_top (u J)`, the change of the finest form AT THE FINEST FIELD OF THE CHAIN.

## The row

Root 872 defines the form of `J` block steps as an iterated infimum; root 2486 bounds it from
below by the parallel form of its level at every depth, with one additive loss; root 2284
adds the compliances for the COEFFICIENTS of a split form, as bounds. A search by name and by
conclusion over the statement index of 07:28 finds no statement on the dual of these forms,
on a field at which an infimum of the recursion is attained, or on a potential. Here the dual
is exact: the infimum over the fields of a step turns, in the dual, into a SUM: the maximum of
`2 ⟨h, Y⟩ - Q_(J+1) (Y)` is the maximum of `2 ⟨h', A⟩ - Q_J (A)` for the pulled current plus
`|h|² / a`. So at every depth the dual of the form of `J` block steps is the Maxwell energy of
the `J`-fold pulled current on the finest lattice plus the sum of the compliances, with no
constant and no loss, and the potential of the depth `J + 1` is the stapled average of the
potential of the depth `J` plus the current over the sharpness. With `exp (-(κ / 2) Q_J)` as
the Gaussian part of the weight of a level, `d / κ` is the variance of the observable
`⟨h, ·⟩` and `⟨h₂, u₁⟩ / κ` the covariance of two observables. Root 925 bounds the change of
the form of `J` block steps under a change of the weights of the finest plaquettes
(`inhomBlockSchurForm4D_increment_of_localCurl_le`) FROM fields near the infimum with a local
bound of their finest curls, which it takes as hypotheses; statement 8 names such a field for
every potential: the finest field `u J` of its chain.

## The constants at the values the hypotheses force

The statements 2, 3, 4 and 7 are identities: they carry no constant. The constant `49154` of
`coarseCurlForm_stapAvg_le` is `2 + 48 · 1024`; it is read only at the value zero of the curl
form (a closed fine field has a closed stapled average).

## The controls

At the desk. Depth `0`: the potential of the current of the curl of `u` is `u`, with the
value the curl form of `u`. One variable: `q x = c x²`, the average `s x`, the step form
`y² c a / (c + a s²)`; its dual at `h` is `h² / a + (s h)² / c`: the compliance of the kernel
plus the dual of `q` at the pulled current `s h`. The current of a gradient observable (a
current that does not annihilate the closed fields): the maximum of `2 ⟨h, Y⟩ - Q_J (Y)` is
infinite along the gradients, and `ClosedNull` refuses it.

## The field it works towards

The covariance of the Gaussian part of the weight of a level with its leading term (the
member `cov_leading` of the class of a level, `wall2_1221/PLAN.md` section 24.61), which the
two-point clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371)
read at every level; and the classical block of the curl (`ClassicalStep.form_step` of the
same class: the minimiser of a step), which the step of the stiffness in the chart modulus of
the weight of every level reads (parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), for the first clause of `CoverAnnulusOrdersLayer2AHyp`, the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D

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

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
  (latticeGrad4D projectNonTreeGauge4D cellTreePotential4D
    projectNonTreeGauge4D_preserves_curl_and_stapledAvg)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le
    blockSchurStepForm4D_nonneg_homog_and_gauge_inv)
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
  (descendBlockSchurForm4D)
open private linStapledAvg_smul_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-! ## Section 1. The pairings of link fields -/

/-- The pairing of two link fields of a lattice: the sum over the links of the inner products
    of their values. -/
def linkPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (h Y : Link4D N → E) : ℝ :=
  ∑ ℓ : Link4D N, ⟪h ℓ, Y ℓ⟫_ℝ

/-- The pairing of the curls of two link fields of a lattice. -/
def curlPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (u Y : Link4D N → E) : ℝ :=
  ∑ P : Plaquette4D N, ⟪linPlaqCurl u P, linPlaqCurl Y P⟫_ℝ

/-- The pairing of a field of the plaquettes with the curl of a link field. -/
def platePair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (b : Plaquette4D N → E) (Y : Link4D N → E) : ℝ :=
  ∑ P : Plaquette4D N, ⟪b P, linPlaqCurl Y P⟫_ℝ

theorem linkPair_add_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h Y Z : Link4D N → E) :
    linkPair h (Y + Z) = linkPair h Y + linkPair h Z := by
  unfold linkPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.add_apply, inner_add_right]

theorem linkPair_sub_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h Y Z : Link4D N → E) :
    linkPair h (Y - Z) = linkPair h Y - linkPair h Z := by
  unfold linkPair
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.sub_apply, inner_sub_right]

theorem linkPair_smul_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h Y : Link4D N → E) (c : ℝ) :
    linkPair h (c • Y) = c * linkPair h Y := by
  unfold linkPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.smul_apply, real_inner_smul_right]

theorem linkPair_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : Link4D N → E) :
    linkPair h h = linkNormSq h := by
  unfold linkPair linkNormSq
  exact Finset.sum_congr rfl fun ℓ _ ↦ real_inner_self_eq_norm_sq _

theorem curlPair_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u : Link4D N → E) :
    curlPair u u = coarseCurlForm u := by
  unfold curlPair coarseCurlForm
  exact Finset.sum_congr rfl fun P _ ↦ real_inner_self_eq_norm_sq _

/-- Twice the pairing of the curls less the curl form of the second field is at most the curl
    form of the first. -/
theorem curlPair_two_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u Y : Link4D N → E) :
    2 * curlPair u Y - coarseCurlForm Y ≤ coarseCurlForm u := by
  unfold curlPair coarseCurlForm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have h := sq_nonneg ‖linPlaqCurl u P - linPlaqCurl Y P‖
  rw [norm_sub_sq_real] at h
  linarith

/-- For `0 < a`: `2 ⟪x, z⟫ - a |z|² ≤ |x|² / a`. -/
theorem two_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ}
    (ha : 0 < a) (x z : E) : 2 * ⟪x, z⟫_ℝ - a * ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 / a := by
  have h := sq_nonneg ‖x - a • z‖
  have e : ‖x - a • z‖ ^ 2 = ‖x‖ ^ 2 - 2 * (a * ⟪x, z⟫_ℝ) + a ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e] at h
  rw [le_div_iff₀ ha]
  nlinarith [h]

theorem linkNormSq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : ℝ) (h : Link4D N → E) :
    linkNormSq (c • h) = c ^ 2 * linkNormSq h := by
  unfold linkNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-! ## Section 2. The potential of a current, the pull of a current, and one block step -/

/-- THE POTENTIAL OF A CURRENT UNDER A FORM, WITH ITS VALUE. The link field `u` is a potential
    of the current `h` under the form `q`, with the value `d`: twice the pairing of `h` with a
    field less the form of the field is at most `d` at every field, the form of `u` is `d`,
    and the pairing of `h` with `u` is `d`. So `u` is a point of the maximum of
    `Y ↦ 2 ⟨h, Y⟩ - q Y`, and `d` is the maximum. -/
def IsPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (q : (Link4D N → E) → ℝ) (h u : Link4D N → E) (d : ℝ) : Prop :=
  (∀ Y : Link4D N → E, 2 * linkPair h Y - q Y ≤ d) ∧ q u = d ∧ linkPair h u = d

/-- THE PULL OF A CURRENT THROUGH THE STAPLED AVERAGE: the current `h'` of the fine lattice
    pairs with a fine field as the current `h` of the coarse lattice pairs with its stapled
    average. -/
def IsPull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (h : Link4D Nc → E) (h' : Link4D Nf → E) :
    Prop :=
  ∀ A : Link4D Nf → E, linkPair h' A = linkPair h (stapAvg (Nc := Nc) A)

/-- A potential bounds the form from below at every field. -/
theorem isPotential_le_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {q : (Link4D N → E) → ℝ} {h u : Link4D N → E} {d : ℝ}
    (hp : IsPotential q h u d) (Y : Link4D N → E) : 2 * linkPair h Y - d ≤ q Y := by
  have := hp.1 Y
  linarith

/-- THE FORM OF A BLOCK STEP AT THE STAPLED AVERAGE OF A FINE FIELD PLUS A CURRENT OVER THE
    SHARPNESS: for `0 < a` and a nonnegative form `q` of the fine lattice unchanged by the
    gradients, `blockSchurStepForm4D hNf a q (stapAvg u' + a⁻¹ • h) ≤ q u' + |h|² / a`: the tree
    gauge of `u'` is a field of the infimum. -/
theorem blockSchurStepForm4D_stapAvg_add_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 < a)
    {q : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_gauge : ∀ (A : Link4D Nf → E) (φ : Site4D Nf → E), q (A + latticeGrad4D φ) = q A)
    (h : Link4D Nc → E) (u' : Link4D Nf → E) :
    blockSchurStepForm4D hNf a q (stapAvg (Nc := Nc) u' + a⁻¹ • h) ≤
      q u' + linkNormSq h / a := by
  have ha0 : a ≠ 0 := ha.ne'
  obtain ⟨hproj, -, -, hstap⟩ := projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf u'
  have hqX : q (extendTreeZero (projectNonTreeGauge4D hNf u')) = q u' := by
    have hg := hq_gauge (u' - latticeGrad4D (cellTreePotential4D hNf u'))
      (cellTreePotential4D hNf u')
    rw [sub_add_cancel] at hg
    rw [hproj]
    exact hg.symm
  have hbdd : BddBelow (Set.range fun X : NonTreeLink4D Nc Nf → E ↦
      q (extendTreeZero X) + a * ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ -
          (stapAvg (Nc := Nc) u' + a⁻¹ • h) ℓ‖ ^ 2) :=
    ⟨0, by
      rintro _ ⟨X, rfl⟩
      exact add_nonneg (hq_nn _)
        (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
  have hle' := ciInf_le hbdd (projectNonTreeGauge4D hNf u')
  have hsum : (∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) u' ℓ -
      (stapAvg (Nc := Nc) u' + a⁻¹ • h) ℓ‖ ^ 2) = linkNormSq h / a ^ 2 := by
    unfold linkNormSq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have e : linStapledAvg (Nc := Nc) u' ℓ - (stapAvg (Nc := Nc) u' + a⁻¹ • h) ℓ =
        -(a⁻¹ • h ℓ) := by
      change linStapledAvg (Nc := Nc) u' ℓ -
        (linStapledAvg (Nc := Nc) u' ℓ + a⁻¹ • h ℓ) = _
      abel
    rw [e, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      div_eq_inv_mul]
  have hmul : a * (linkNormSq h / a ^ 2) = linkNormSq h / a := by
    rw [pow_two, mul_div_assoc', mul_comm a (linkNormSq h), mul_div_mul_right _ _ ha0]
  have hterm : q (extendTreeZero (projectNonTreeGauge4D hNf u')) + a * ∑ ℓ : Link4D Nc,
      ‖linStapledAvg (Nc := Nc) (extendTreeZero (projectNonTreeGauge4D hNf u')) ℓ -
        (stapAvg (Nc := Nc) u' + a⁻¹ • h) ℓ‖ ^ 2 = q u' + linkNormSq h / a := by
    rw [hqX, hstap, hsum, hmul]
  unfold blockSchurStepForm4D
  exact hle'.trans hterm.le

/-- **ONE BLOCK STEP: THE COMPLIANCE OF THE KERNEL IS ADDED TO THE VALUE, AND THE POTENTIAL IS
    THE STAPLED AVERAGE OF THE FINE POTENTIAL PLUS THE CURRENT OVER THE SHARPNESS.** For
    `0 < a` and a nonnegative form `q` of the fine lattice that is unchanged by the gradients:
    if `h'` is the pull of the current `h` and `u'` is a potential of `h'` under `q` with the
    value `d'`, then `stapAvg u' + a⁻¹ • h` is a potential of `h` under the form of the block
    step with the value `d' + |h|² / a`. -/
theorem isPotential_blockSchurStepForm4D {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 < a)
    {q : (Link4D Nf → E) → ℝ} (hq_nn : ∀ A, 0 ≤ q A)
    (hq_gauge : ∀ (A : Link4D Nf → E) (φ : Site4D Nf → E), q (A + latticeGrad4D φ) = q A)
    {h : Link4D Nc → E} {h' u' : Link4D Nf → E} {d' : ℝ}
    (hpull : IsPull h h') (hpot : IsPotential q h' u' d') :
    IsPotential (blockSchurStepForm4D hNf a q) h (stapAvg (Nc := Nc) u' + a⁻¹ • h)
      (d' + linkNormSq h / a) := by
  obtain ⟨hle, heq, hpair⟩ := hpot
  have hupper : ∀ Y : Link4D Nc → E,
      2 * linkPair h Y - blockSchurStepForm4D hNf a q Y ≤ d' + linkNormSq h / a := by
    intro Y
    have hinf : 2 * linkPair h Y - (d' + linkNormSq h / a) ≤
        blockSchurStepForm4D hNf a q Y := by
      unfold blockSchurStepForm4D
      refine le_ciInf fun X ↦ ?_
      have h1 := hle (extendTreeZero X)
      rw [hpull (extendTreeZero X)] at h1
      have h2 : 2 * linkPair h (Y - stapAvg (Nc := Nc) (extendTreeZero X)) -
          a * linkNormSq (Y - stapAvg (Nc := Nc) (extendTreeZero X)) ≤ linkNormSq h / a := by
        unfold linkPair linkNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_le_sum fun ℓ _ ↦ two_inner_sub_le ha _ _
      have h3 : linkNormSq (Y - stapAvg (Nc := Nc) (extendTreeZero X)) =
          ∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 := by
        unfold linkNormSq
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        change ‖Y ℓ - linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ‖ ^ 2 = _
        rw [norm_sub_rev]
      have h4 := linkPair_sub_right h Y (stapAvg (Nc := Nc) (extendTreeZero X))
      rw [h3] at h2
      linarith [h1, h2, h4]
    linarith [hinf]
  have hpairu : linkPair h (stapAvg (Nc := Nc) u' + a⁻¹ • h) = d' + linkNormSq h / a := by
    rw [linkPair_add_right, linkPair_smul_right, linkPair_self, ← hpull u', hpair]
    ring
  have hval : blockSchurStepForm4D hNf a q (stapAvg (Nc := Nc) u' + a⁻¹ • h) ≤
      d' + linkNormSq h / a := by
    have h6 := blockSchurStepForm4D_stapAvg_add_le hNf ha hq_nn hq_gauge h u'
    rw [heq] at h6
    exact h6
  refine ⟨hupper, le_antisymm hval ?_, hpairu⟩
  have h5 := hupper (stapAvg (Nc := Nc) u' + a⁻¹ • h)
  rw [hpairu] at h5
  linarith

/-! ## Section 3. The chain of the potentials through the block steps -/

/-- THE CHAIN OF THE POTENTIALS OF A CURRENT THROUGH `J` BLOCK STEPS. At the depth `0` the
    current `h` is the current of the curl of `u` (its pairing with a field is the pairing of
    the curls) and the value is the curl form of `u`. At the depth `J + 1` there are a pull
    `h'` of `h` and a chain of the depth `J` for `h'` on the doubled lattice with the potential
    `u'` and the value `d'`; the potential is `stapAvg u' + (aSeq J)⁻¹ • h` and the value is
    `d' + |h|² / aSeq J`. -/
def PotChain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (aSeq : ℕ → ℝ) :
    (J : ℕ) → ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      (Link4D Nc → E) → (Link4D Nc → E) → ℝ → Prop
  | 0, Nc, _, h, u, d =>
      (∀ Y : Link4D Nc → E, linkPair h Y = curlPair u Y) ∧ d = coarseCurlForm u
  | J + 1, Nc, _, h, u, d =>
      ∃ (h' u' : Link4D (scaleBox4D 1 Nc) → E) (d' : ℝ),
        IsPull h h' ∧ PotChain E aSeq J (scaleBox4D 1 Nc) h' u' d' ∧
          u = stapAvg (Nc := Nc) u' + (aSeq J)⁻¹ • h ∧ d = d' + linkNormSq h / aSeq J

theorem potChain_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u : Link4D Nc → E) (d : ℝ) :
    PotChain E aSeq 0 Nc h u d ↔
      (∀ Y : Link4D Nc → E, linkPair h Y = curlPair u Y) ∧ d = coarseCurlForm u := by
  simp only [PotChain]

theorem potChain_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aSeq : ℕ → ℝ) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u : Link4D Nc → E)
    (d : ℝ) :
    PotChain E aSeq (J + 1) Nc h u d ↔
      ∃ (h' u' : Link4D (scaleBox4D 1 Nc) → E) (d' : ℝ),
        IsPull h h' ∧ PotChain E aSeq J (scaleBox4D 1 Nc) h' u' d' ∧
          u = stapAvg (Nc := Nc) u' + (aSeq J)⁻¹ • h ∧ d = d' + linkNormSq h / aSeq J := by
  simp only [PotChain]

theorem iterBlockSchurForm4D_succ_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (aSeq : ℕ → ℝ) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    iterBlockSchurForm4D E aSeq (J + 1) Nc =
      blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) (aSeq J)
        (iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)) := by
  funext Y
  rfl

/-- **THE POTENTIAL OF A CURRENT UNDER THE FORM OF `J` BLOCK STEPS, AT EVERY DEPTH.** For
    positive sharpnesses: the potential of a chain of the depth `J` is a potential of its
    current under `iterBlockSchurForm4D E aSeq J Nc` with the value of the chain: at every
    field `Y`, `2 ⟨h, Y⟩ - Q_J (Y) ≤ d`, with `Q_J (u) = d` and `⟨h, u⟩ = d`. -/
theorem isPotential_of_potChain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u : Link4D Nc → E) (d : ℝ),
      PotChain E aSeq J Nc h u d → IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d
  | 0, Nc, _, h, u, d, hc => by
      obtain ⟨hY, hd⟩ := (potChain_zero aSeq Nc h u d).mp hc
      have e0 : ∀ Y : Link4D Nc → E, iterBlockSchurForm4D E aSeq 0 Nc Y = coarseCurlForm Y :=
        fun _ ↦ rfl
      unfold IsPotential
      refine ⟨fun Y ↦ ?_, ?_, ?_⟩
      · rw [hY Y, hd, e0]
        exact curlPair_two_sub_le u Y
      · rw [hd, e0]
      · rw [hY u, hd]
        exact curlPair_self u
  | J + 1, Nc, _, h, u, d, hc => by
      obtain ⟨h', u', d', hpull, hch, hu, hd⟩ := (potChain_succ aSeq J Nc h u d).mp hc
      have ih := isPotential_of_potChain ha J (scaleBox4D 1 Nc) h' u' d' hch
      have hprops := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E)
        (fun k ↦ (ha k).le) J (scaleBox4D 1 Nc)
      have hstep := isPotential_blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc)
        (fun _ ↦ rfl) (ha J) hprops.2.1 hprops.2.2.2.1 hpull ih
      rw [hu, hd, iterBlockSchurForm4D_succ_eq]
      exact hstep

/-- **THE MINIMISER OF THE LAST BLOCK STEP ALONG A CHAIN.** At the potential `u` of a chain of
    the depth `J + 1` the infimum of the last block step is attained at the potential `u'` of
    the chain below: `Q_(J+1) (u) = Q_J (u') + aSeq J · |u - stapAvg u'|²`, and
    `aSeq J • (u - stapAvg u')` is the current. -/
theorem potChain_form_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) {J : ℕ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {h u : Link4D Nc → E} {d : ℝ} (hc : PotChain E aSeq (J + 1) Nc h u d) :
    ∃ u' : Link4D (scaleBox4D 1 Nc) → E,
      iterBlockSchurForm4D E aSeq (J + 1) Nc u =
          iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc) u' +
            aSeq J * linkNormSq (u - stapAvg (Nc := Nc) u') ∧
        aSeq J • (u - stapAvg (Nc := Nc) u') = h := by
  have hJ := isPotential_of_potChain ha (J + 1) Nc h u d hc
  obtain ⟨h', u', d', -, hch, hu, hd⟩ := (potChain_succ aSeq J Nc h u d).mp hc
  have hJ' := isPotential_of_potChain ha J (scaleBox4D 1 Nc) h' u' d' hch
  have ha0 : aSeq J ≠ 0 := (ha J).ne'
  have e1 : u - stapAvg (Nc := Nc) u' = (aSeq J)⁻¹ • h := by
    rw [hu]
    abel
  refine ⟨u', ?_, ?_⟩
  · rw [hJ.2.1, hJ'.2.1, e1, linkNormSq_smul, hd, inv_pow, pow_two]
    field_simp
  · rw [e1, smul_smul, mul_inv_cancel₀ ha0, one_smul]

/-! ## Section 4. The existence of the chain for every current that annihilates the closed
fields -/

/-- A linear map of the fields over two finite index sets, read between the products with the
    sum of the inner products. -/
def l2Map {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : (ι → E) →ₗ[ℝ] (κ → E)) :
    PiLp 2 (fun _ : ι ↦ E) →ₗ[ℝ] PiLp 2 (fun _ : κ ↦ E) :=
  (WithLp.linearEquiv 2 ℝ (κ → E)).symm.toLinearMap ∘ₗ L ∘ₗ
    (WithLp.linearEquiv 2 ℝ (ι → E)).toLinearMap

theorem l2Map_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : (ι → E) →ₗ[ℝ] (κ → E)) (x : PiLp 2 (fun _ : ι ↦ E)) :
    l2Map L x = WithLp.toLp 2 (L (WithLp.ofLp x)) :=
  rfl

/-- THE ADJOINT OF A LINEAR MAP OF FIELDS ON A FIELD: for a finite-dimensional `E` and a field
    `h` over the second index set there is a field `h'` over the first with
    `Σ ⟪h' i, A i⟫ = Σ ⟪h k, L A k⟫` at every `A`. -/
theorem exists_adjoint_field {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : (ι → E) →ₗ[ℝ] (κ → E)) (h : κ → E) :
    ∃ h' : ι → E, ∀ A : ι → E, ∑ i, ⟪h' i, A i⟫_ℝ = ∑ k, ⟪h k, L A k⟫_ℝ := by
  refine ⟨WithLp.ofLp (LinearMap.adjoint (l2Map L) (WithLp.toLp 2 h)), fun A ↦ ?_⟩
  have h1 := LinearMap.adjoint_inner_left (l2Map L) (WithLp.toLp 2 A) (WithLp.toLp 2 h)
  rw [PiLp.inner_apply, PiLp.inner_apply] at h1
  exact h1

/-- THE NORMAL EQUATION HAS A SOLUTION FOR EVERY FIELD THAT ANNIHILATES THE KERNEL: for a
    finite-dimensional `E`, a linear map `L` of fields and a field `h` whose pairing with
    every field of the kernel of `L` is zero, there is a field `u` with
    `Σ ⟪h i, Y i⟫ = Σ ⟪L u k, L Y k⟫` at every `Y`. -/
theorem exists_normal_solution {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : (ι → E) →ₗ[ℝ] (κ → E)) (h : ι → E)
    (hh : ∀ Y : ι → E, L Y = 0 → ∑ i, ⟪h i, Y i⟫_ℝ = 0) :
    ∃ u : ι → E, ∀ Y : ι → E, ∑ i, ⟪h i, Y i⟫_ℝ = ∑ k, ⟪L u k, L Y k⟫_ℝ := by
  have hker : (LinearMap.range ((LinearMap.adjoint (l2Map L)) ∘ₗ l2Map L))ᗮ ≤
      LinearMap.ker (l2Map L) := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have h0 := hx (((LinearMap.adjoint (l2Map L)) ∘ₗ l2Map L) x)
      (LinearMap.mem_range_self _ x)
    have h1 : ⟪l2Map L x, l2Map L x⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_left (l2Map L) x (l2Map L x)]
      exact h0
    exact LinearMap.mem_ker.mpr (inner_self_eq_zero.mp h1)
  have hmem : WithLp.toLp 2 h ∈ (LinearMap.ker (l2Map L))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have h2 : l2Map L x = 0 := LinearMap.mem_ker.mp hx
    rw [l2Map_apply] at h2
    have hL : L (WithLp.ofLp x) = 0 := by
      have h3 := congrArg WithLp.ofLp h2
      simpa using h3
    have h4 := hh (WithLp.ofLp x) hL
    have h5 : ⟪x, WithLp.toLp 2 h⟫_ℝ = ∑ i, ⟪h i, (WithLp.ofLp x) i⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    rw [h5]
    exact h4
  have hrange : WithLp.toLp 2 h ∈
      LinearMap.range ((LinearMap.adjoint (l2Map L)) ∘ₗ l2Map L) := by
    have h2 := Submodule.orthogonal_le hker hmem
    rwa [Submodule.orthogonal_orthogonal] at h2
  obtain ⟨u, hu⟩ := hrange
  refine ⟨WithLp.ofLp u, fun Y ↦ ?_⟩
  have h5 := LinearMap.adjoint_inner_left (l2Map L) (WithLp.toLp 2 Y) (l2Map L u)
  have h6 : (LinearMap.adjoint (l2Map L)) (l2Map L u) = WithLp.toLp 2 h := hu
  rw [h6, PiLp.inner_apply, PiLp.inner_apply] at h5
  exact h5

theorem linPlaqCurl_smul_field {E : Type*} [AddCommGroup E] [Module ℝ E] {N : Fin 4 → ℕ}
    (c : ℝ) (A : Link4D N → E) (P : Plaquette4D N) :
    linPlaqCurl (c • A) P = c • linPlaqCurl A P := by
  unfold linPlaqCurl
  dsimp only [Pi.smul_apply]
  simp only [smul_add, smul_sub]

/-- The curl as a linear map from the link fields to the fields of the plaquettes. -/
def curlMapLin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] : (Link4D N → E) →ₗ[ℝ] (Plaquette4D N → E) where
  toFun := fun A P ↦ linPlaqCurl A P
  map_add' := fun A B ↦ funext fun P ↦ linPlaqCurl_add_fields A B P
  map_smul' := fun c A ↦ funext fun P ↦ linPlaqCurl_smul_field c A P

/-- The stapled average as a linear map from the link fields of the fine lattice to the link
    fields of the coarse lattice. -/
def stapMapLin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] : (Link4D Nf → E) →ₗ[ℝ] (Link4D Nc → E) where
  toFun := fun A ↦ stapAvg (Nc := Nc) A
  map_add' := fun A B ↦ stapAvg_add A B
  map_smul' := fun c A ↦ funext fun ℓ ↦ linStapledAvg_smul_msfc c A ℓ

/-- A CURRENT THAT ANNIHILATES THE CLOSED FIELDS: its pairing with every link field whose curl
    form is zero is zero. -/
def ClosedNull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (h : Link4D N → E) : Prop :=
  ∀ Y : Link4D N → E, coarseCurlForm Y = 0 → linkPair h Y = 0

/-- Every current of the coarse lattice has a pull to the fine lattice. -/
theorem exists_isPull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (h : Link4D Nc → E) : ∃ h' : Link4D Nf → E, IsPull h h' := by
  obtain ⟨h', hh'⟩ := exists_adjoint_field (stapMapLin E Nc Nf) h
  exact ⟨h', fun A ↦ hh' A⟩

/-- The curl form of the stapled average of a fine field is at most 49154 times the curl form
    of the field: a closed fine field has a closed stapled average. -/
theorem coarseCurlForm_stapAvg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    coarseCurlForm (stapAvg (Nc := Nc) A) ≤ 49154 * coarseCurlForm A := by
  have e : stapAvg (Nc := Nc) A =
      allOffsetsAvg (Nc := Nc) A + (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) := by
    abel
  have h1 := coarseCurlForm_add_le (allOffsetsAvg (Nc := Nc) A)
    (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A)
  rw [← e] at h1
  have h2 := coarseCurlForm_allOffsetsAvg_le hNf A
  have h3 := coarseCurlForm_le_linkNormSq
    (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A)
  have h4 : linkNormSq (stapAvg (Nc := Nc) A - allOffsetsAvg (Nc := Nc) A) ≤
      1024 * coarseCurlForm A := sum_linStapledAvg_sub_allOffsetsAvg_sq_le hNf A
  linarith

/-- The pull of a current that annihilates the closed fields annihilates the closed fields. -/
theorem closedNull_of_isPull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → E} {h' : Link4D Nf → E}
    (hcl : ClosedNull h) (hpull : IsPull h h') : ClosedNull h' := by
  intro A hA
  rw [hpull A]
  refine hcl _ (le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h1 := coarseCurlForm_stapAvg_le (Nc := Nc) hNf A
  rw [hA, mul_zero] at h1
  exact h1

/-- A current that annihilates the closed fields is the current of the curl of a link field. -/
theorem exists_base_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h : Link4D N → E)
    (hcl : ClosedNull h) : ∃ u : Link4D N → E, ∀ Y, linkPair h Y = curlPair u Y := by
  obtain ⟨u, hu⟩ := exists_normal_solution (curlMapLin E N) h (fun Y hY ↦ hcl Y (by
    unfold coarseCurlForm
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    have hP : linPlaqCurl Y P = 0 := congrFun hY P
    rw [hP, norm_zero]
    norm_num))
  exact ⟨u, fun Y ↦ hu Y⟩

/-- **EVERY CURRENT THAT ANNIHILATES THE CLOSED FIELDS HAS A CHAIN OF EVERY DEPTH.** -/
theorem exists_potChain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (aSeq : ℕ → ℝ) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → E),
      ClosedNull h → ∃ (u : Link4D Nc → E) (d : ℝ), PotChain E aSeq J Nc h u d
  | 0, Nc, _, h, hcl => by
      obtain ⟨u, hu⟩ := exists_base_potential h hcl
      exact ⟨u, coarseCurlForm u, (potChain_zero aSeq Nc h u _).mpr ⟨hu, rfl⟩⟩
  | J + 1, Nc, _, h, hcl => by
      obtain ⟨h', hpull⟩ := exists_isPull (Nf := scaleBox4D 1 Nc) h
      have hcl' := closedNull_of_isPull (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
        hcl hpull
      obtain ⟨u', d', hch⟩ := exists_potChain aSeq J (scaleBox4D 1 Nc) h' hcl'
      exact ⟨stapAvg (Nc := Nc) u' + (aSeq J)⁻¹ • h, d' + linkNormSq h / aSeq J,
        (potChain_succ aSeq J Nc h _ _).mpr ⟨h', u', d', hpull, hch, rfl, rfl⟩⟩

/-- **THE FORM OF `J` BLOCK STEPS HAS A POTENTIAL FOR EVERY CURRENT THAT ANNIHILATES THE CLOSED
    FIELDS, AT EVERY DEPTH, AND ITS VALUE IS THE VALUE OF THE CHAIN.** For positive
    sharpnesses, a finite-dimensional `E` and a current `h` of the lattice `Nc` that
    annihilates the closed fields there are `u` and `d` with a chain of the depth `J` and

        2 ⟨h, Y⟩ - iterBlockSchurForm4D E aSeq J Nc Y ≤ d  at every field Y,
        iterBlockSchurForm4D E aSeq J Nc u = d,   ⟨h, u⟩ = d. -/
theorem exists_isPotential_iterBlockSchurForm4D {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k)
    (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → E) (hcl : ClosedNull h) :
    ∃ (u : Link4D Nc → E) (d : ℝ), PotChain E aSeq J Nc h u d ∧
      IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d := by
  obtain ⟨u, d, hc⟩ := exists_potChain aSeq J Nc h hcl
  exact ⟨u, d, hc, isPotential_of_potChain ha J Nc h u d hc⟩

/-- **THE POTENTIAL OF A CURL OBSERVABLE AT EVERY DEPTH.** For a field `b` of the plaquettes of
    the lattice `Nc` there are a current `h` with `⟨h, Y⟩ = Σ_P ⟪b P, curl Y P⟫` at every
    field, and a potential of `h` under the form of `J` block steps with the value of its
    chain. -/
theorem exists_potential_of_curl_observable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k)
    (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (b : Plaquette4D Nc → E) :
    ∃ (h u : Link4D Nc → E) (d : ℝ), (∀ Y : Link4D Nc → E, linkPair h Y = platePair b Y) ∧
      PotChain E aSeq J Nc h u d ∧ IsPotential (iterBlockSchurForm4D E aSeq J Nc) h u d := by
  obtain ⟨h, hh⟩ := exists_adjoint_field (curlMapLin E Nc) b
  have hpair : ∀ Y : Link4D Nc → E, linkPair h Y = platePair b Y := fun Y ↦ hh Y
  have hcl : ClosedNull h := by
    intro Y hY
    rw [hpair Y]
    unfold platePair
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    have hsq : ∀ P ∈ (Finset.univ : Finset (Plaquette4D Nc)), ‖linPlaqCurl Y P‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hY
    have hP : linPlaqCurl Y P = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (hsq P (Finset.mem_univ P)))
    rw [hP, inner_zero_right]
  obtain ⟨u, d, hc, hp⟩ := exists_isPotential_iterBlockSchurForm4D ha J Nc h hcl
  exact ⟨h, u, d, hpair, hc, hp⟩

/-! ## Section 5. The chain over any form of the finest lattice -/

/-- **THE POTENTIAL OF A CURRENT UNDER `J` BLOCK STEPS OVER ANY FORM OF THE FINEST LATTICE.** For
    positive sharpnesses and a nonnegative form `q_top` of the lattice `scaleBox4D J Nc`
    unchanged by the gradients: given currents `h i`, fields `u i` and values `d i` on the
    lattices `scaleBox4D i Nc` with, for `i < J`, `h (i + 1)` the pull of `h i`,
    `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i` and `d i = d (i + 1) + |h i|² / aSeq i`, and
    `u J` a potential of `h J` under `q_top` with the value `d J`: the field `u 0` is a potential
    of `h 0` under `descendBlockSchurForm4D E aSeq Nc J q_top` with the value `d 0`. -/
theorem isPotential_descendBlockSchurForm4D {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ) (q_top : (Link4D (scaleBox4D J Nc) → E) → ℝ),
      (∀ A, 0 ≤ q_top A) →
      (∀ (A : Link4D (scaleBox4D J Nc) → E) (φ : Site4D (scaleBox4D J Nc) → E),
        q_top (A + latticeGrad4D φ) = q_top A) →
      ∀ (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E) (d : ℕ → ℝ),
        (∀ i, i < J → IsPull (h i) (h (i + 1))) →
        (∀ i, i < J →
          u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i) →
        (∀ i, i < J → d i = d (i + 1) + linkNormSq (h i) / aSeq i) →
        IsPotential q_top (h J) (u J) (d J) →
        IsPotential (descendBlockSchurForm4D E aSeq Nc J q_top) (h 0) (u 0) (d 0)
  | 0, _, _, _, _, _, _, _, _, _, hbase => hbase
  | J + 1, q_top, hnn, hgauge, h, u, d, hpull, hu, hd, hbase => by
      have hstep := isPotential_blockSchurStepForm4D (Nc := scaleBox4D J Nc)
        (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (ha J) hnn hgauge
        (hpull J (Nat.lt_succ_self J)) hbase
      rw [← hu J (Nat.lt_succ_self J), ← hd J (Nat.lt_succ_self J)] at hstep
      have hprops := blockSchurStepForm4D_nonneg_homog_and_gauge_inv (E := E)
        (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (ha J).le hnn
      exact isPotential_descendBlockSchurForm4D ha Nc J
        (blockSchurStepForm4D (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (aSeq J) q_top)
        hprops.1 (hprops.2.2.2.1 hgauge) h u d
        (fun i hi ↦ hpull i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)) hstep

/-- **THE FORM OF `J` BLOCK STEPS OVER ANOTHER FORM OF THE FINEST LATTICE, ALONG THE FIELDS OF A
    CHAIN.** For positive sharpnesses, fields `u i` and currents `h i` on the lattices
    `scaleBox4D i Nc` with `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i` for `i < J`, and ANY
    nonnegative form `q'` of the finest lattice unchanged by the gradients:

        descendBlockSchurForm4D E aSeq Nc J q' (u 0) ≤ q' (u J) + Σ_{i < J} |h i|² / aSeq i.

    With the value of a chain over `q_top`, which is `q_top (u J)` plus the same sum: the form
    of `J` block steps over `q'` at the potential is at most its value over `q_top` plus
    `q' (u J) - q_top (u J)`, the change of the finest form at the finest field of the chain. -/
theorem descendBlockSchurForm4D_le_along_chain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] :
    ∀ (J : ℕ) (q' : (Link4D (scaleBox4D J Nc) → E) → ℝ),
      (∀ A, 0 ≤ q' A) →
      (∀ (A : Link4D (scaleBox4D J Nc) → E) (φ : Site4D (scaleBox4D J Nc) → E),
        q' (A + latticeGrad4D φ) = q' A) →
      ∀ (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E),
        (∀ i, i < J →
          u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i) →
        descendBlockSchurForm4D E aSeq Nc J q' (u 0) ≤
          q' (u J) + ∑ i ∈ Finset.range J, linkNormSq (h i) / aSeq i
  | 0, q', _, _, _, u, _ => by
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      exact le_refl (q' (u 0))
  | J + 1, q', hnn, hgauge, h, u, hu => by
      have hprops := blockSchurStepForm4D_nonneg_homog_and_gauge_inv (E := E)
        (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (ha J).le hnn
      have ih := descendBlockSchurForm4D_le_along_chain ha Nc J
        (blockSchurStepForm4D (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
          (fun _ ↦ rfl) (aSeq J) q')
        hprops.1 (hprops.2.2.2.1 hgauge) h u (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))
      have h1 := blockSchurStepForm4D_stapAvg_add_le (Nc := scaleBox4D J Nc)
        (Nf := scaleBox4D (J + 1) Nc) (fun _ ↦ rfl) (ha J) hnn hgauge (h J) (u (J + 1))
      rw [← hu J (Nat.lt_succ_self J)] at h1
      rw [Finset.sum_range_succ]
      have h2 : descendBlockSchurForm4D E aSeq Nc (J + 1) q' (u 0) =
          descendBlockSchurForm4D E aSeq Nc J
            (blockSchurStepForm4D (Nc := scaleBox4D J Nc) (Nf := scaleBox4D (J + 1) Nc)
              (fun _ ↦ rfl) (aSeq J) q') (u 0) := rfl
      rw [h2]
      linarith [ih, h1]

end

end Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
