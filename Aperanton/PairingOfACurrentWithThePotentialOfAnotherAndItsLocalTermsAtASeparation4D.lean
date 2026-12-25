/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
import Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
/-!
# The pairing of a current with the potential of another, and its local terms at a separation

Namespace
`Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linkPair`, `curlPair`, `platePair`, `IsPull`, `linkPair_add_right`, `linkPair_smul_right` of
root 2499 (the pairings of link fields and the pull of a current through the stapled
average); `stapAvg` of root 2477 and `linStapledAvg` of root 485;
`linStapledAvg_eq_zero_of_two_blocks`, `linStapledAvg_map_lin` of root 2437 (the stapled
average of a field of matrices reads the links of the two blocks of its coarse link; it
commutes with linear maps); `fineBlock4D` of root 852; `siteInfDist` with its symmetry, its
triangle inequality and the step of one link, of root 566;
`siteInfDist_fineBlock4D_le_half_add_one` of root 953 and
`siteInfDist_le_two_mul_fineBlock4D_add_one` of root 2407 (the distance of two fine sites
against the distance of their blocks, from both sides); `scaleBox4D` of root 491.

## What it proves

1. `linkPair_comm`, `curlPair_comm`. `linkPair_chain_telescope`: THE PAIRING OF A CURRENT WITH
   THE FIELDS OF A CHAIN TELESCOPES. For currents `h' i`, `h i` and fields `u i` on the
   lattices `scaleBox4D i Nc` with, for `i < J`, `h' (i + 1)` the pull of `h' i` and
   `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i`:
   `⟨h' 0, u 0⟩ = ⟨h' J, u J⟩ + Σ_{i < J} ⟨h' i, h i⟩ / aSeq i`.
2. `linkPair_potential_eq`: THE PAIRING OF A CURRENT WITH THE POTENTIAL OF ANOTHER, over the
   curl form of the finest lattice:
   `⟨h' 0, u 0⟩ = Σ_p ⟪curl (u' J) p, curl (u J) p⟫ + Σ_{i < J} ⟨h' i, h i⟩ / aSeq i`.
   `linkPair_potential_comm`: RECIPROCITY: `⟨h' 0, u 0⟩ = ⟨h 0, u' 0⟩`.
3. `innerOneByOne`, `stapAvg_eq_zero_of_two_blocks`: the stapled average of a field with
   values in an inner product space that vanishes on the links of the two blocks of a coarse
   link is zero at that link. `singleLink` with `singleLink_same`, `singleLink_ne`.
   `exists_link_of_isPull_ne_zero`: A LINK THAT CARRIES THE PULL OF A CURRENT LIES IN ONE OF
   THE TWO BLOCKS OF A LINK THAT CARRIES THE CURRENT.
4. `TailWithin h z r`: the tails of the links that carry `h` lie within `r` of the site `z`.
   `tailWithin_pull`: the pull of a current carried within `r` of a site is carried within
   `2 r + 3` of a fine site of its block.
5. `linkPair_pulls_eq_zero`: THE CURRENTS OF TWO CHAINS AT A SEPARATION DO NOT MEET AT ANY
   LEVEL: if the currents of the level `0` are carried within `r` and within `r'` of two
   sites at the distance at least `r + r' + 7`, then `⟨h' i, h i⟩ = 0` at every level
   `i ≤ J`. The separation does not hold the number of the levels.
6. `linkPair_potential_of_separated`: AT SUCH A SEPARATION THE PAIRING OF A CURRENT WITH THE
   POTENTIAL OF ANOTHER IS THE PAIRING OF THE CURLS OF THE TWO FINEST POTENTIALS, AT EVERY
   DEPTH: `⟨h' 0, u 0⟩ = Σ_p ⟪curl (u' J) p, curl (u J) p⟫`.
7. `tailWithin_of_platePair`: the current of a curl observable (`⟨h, Y⟩ = Σ_P ⟪b P, curl Y P⟫`)
   whose plaquettes have their base sites within `ρ` of a site is carried within `ρ + 1` of
   that site.

## The row

Root 2499 gives every current that annihilates the closed fields a potential under the form
of `J` block steps, with its value. With `exp (-(κ / 2) Q_J)` as the Gaussian part of the
weight of a level, `κ` times the covariance of two observables `⟨h', ·⟩`, `⟨h, ·⟩` is the
pairing of the current of one with the potential of the other. Statement 2 writes it out: the
pairing of the curls of the two finest potentials plus one term for each step, the pairing of
the two pulled currents over the sharpness. Statements 3 to 5 show that the terms of the steps
are local: a pulled current is carried in the blocks of the links that carry the current, so
its radius in the units of the level `0` stays below the radius at the level `0` plus three,
and two observables at a separation of their two radii plus seven have no common link at any
level. So at a separation the covariance of the Gaussian part of a level is the pairing of
the curls of two fields of the FINEST lattice, at every depth, with no term of the kernels:
the statement the leading term of the covariance is read from.

## The constants at the values the hypotheses force

The separation `r + r' + 7` is free of the depth `J` and of the sharpnesses: the invariant
`ρ + ρ' + 7 ≤ dist` is kept by one step, because the radii go to `2 ρ + 3`, `2 ρ' + 3` and
the distance to at least `2 dist - 1`. For two curl observables of one plaquette each
(`ρ = ρ' = 0`, radii `1` by statement 7) the separation is `9` sites of the level.

## The controls

At the desk. `J = 0`: statement 2 is the base hypothesis read at `u 0`. Two currents with a
common link at the level `0`: the term `⟨h' 0, h 0⟩ / aSeq 0` of statement 2 is the pairing of
the two currents over the sharpness, which is not zero in general; the separation is used.
One variable: for `q x = c x²` and the average `s x`, the potentials of `h`, `h'` are
`u = s (s h / c) + h / a`, `u' = s (s h' / c) + h' / a` and `h' u = (s h') (s h) / c + h' h / a`:
the pairing of the base potentials (`c (s h' / c) (s h / c)`) plus the term of the step.

## The field it works towards

The covariance of the Gaussian part of the weight of a level with its leading term (the
member `cov_leading` of the class of a level, `wall2_1221/PLAN.md` sections 24.61, 24.62),
which the two-point clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp`
(root 2371) read at every level, for the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D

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
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
  (linStapledAvg_eq_zero_of_two_blocks linStapledAvg_map_lin)

/-! ## Section 1. The pairing of a current with a field of a chain -/

theorem linkPair_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h Y : Link4D N → E) :
    linkPair h Y = linkPair Y h := by
  unfold linkPair
  exact Finset.sum_congr rfl fun ℓ _ ↦ real_inner_comm _ _

theorem curlPair_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (u Y : Link4D N → E) :
    curlPair u Y = curlPair Y u := by
  unfold curlPair
  exact Finset.sum_congr rfl fun P _ ↦ real_inner_comm _ _

/-- **THE PAIRING OF A CURRENT WITH THE FIELDS OF A CHAIN TELESCOPES.** For currents `h' i`,
    `h i` and fields `u i` on the lattices `scaleBox4D i Nc` with, for `i < J`, `h' (i + 1)`
    the pull of `h' i` and `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i`:

        ⟨h' 0, u 0⟩ = ⟨h' J, u J⟩ + Σ_{i < J} ⟨h' i, h i⟩ / aSeq i. -/
theorem linkPair_chain_telescope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h' h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E) :
    ∀ J : ℕ, (∀ i, i < J → IsPull (h' i) (h' (i + 1))) →
      (∀ i, i < J →
        u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i) →
      linkPair (h' 0) (u 0) = linkPair (h' J) (u J) +
        ∑ i ∈ Finset.range J, linkPair (h' i) (h i) / aSeq i := by
  intro J
  induction J with
  | zero =>
    intro _ _
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ J ih =>
    intro hpull hu
    have h1 := ih (fun i hi ↦ hpull i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))
    have h2 : linkPair (h' J) (u J) =
        linkPair (h' (J + 1)) (u (J + 1)) + linkPair (h' J) (h J) / aSeq J := by
      have e := hu J (Nat.lt_succ_self J)
      have e2 := hpull J (Nat.lt_succ_self J) (u (J + 1))
      rw [e, linkPair_add_right, linkPair_smul_right, ← e2]
      ring
    rw [h1, h2, Finset.sum_range_succ]
    ring

/-- **THE PAIRING OF A CURRENT WITH THE POTENTIAL OF ANOTHER.** Two chains over the curl form
    of the finest lattice: for `i < J`, `h' (i + 1)` the pull of `h' i` and
    `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i`, and `h' J` the current of the curl of
    `u' J`. Then

        ⟨h' 0, u 0⟩ = Σ_p ⟪curl (u' J) p, curl (u J) p⟫ + Σ_{i < J} ⟨h' i, h i⟩ / aSeq i.

    With `exp (-(κ / 2) Q_J)` as the Gaussian part of the weight of a level this is `κ` times
    the covariance of the observables `⟨h' 0, ·⟩` and `⟨h 0, ·⟩`: the pairing of the curls of
    the two finest potentials plus the sum over the steps of the pairings of the pulled
    currents over the sharpness. -/
theorem linkPair_potential_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h' h u' u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E) (J : ℕ)
    (hpull' : ∀ i, i < J → IsPull (h' i) (h' (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hbase' : ∀ Y : Link4D (scaleBox4D J Nc) → E, linkPair (h' J) Y = curlPair (u' J) Y) :
    linkPair (h' 0) (u 0) = curlPair (u' J) (u J) +
      ∑ i ∈ Finset.range J, linkPair (h' i) (h i) / aSeq i := by
  rw [linkPair_chain_telescope (aSeq := aSeq) Nc h' h u J hpull' hu, hbase' (u J)]

/-- **RECIPROCITY.** For two chains over the curl form of the finest lattice the pairing of the
    current of the first with the potential of the second is the pairing of the current of the
    second with the potential of the first. -/
theorem linkPair_potential_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h' h u' u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E) (J : ℕ)
    (hpull' : ∀ i, i < J → IsPull (h' i) (h' (i + 1)))
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hu' : ∀ i, i < J →
      u' i = stapAvg (Nc := scaleBox4D i Nc) (u' (i + 1)) + (aSeq i)⁻¹ • h' i)
    (hbase' : ∀ Y : Link4D (scaleBox4D J Nc) → E, linkPair (h' J) Y = curlPair (u' J) Y)
    (hbase : ∀ Y : Link4D (scaleBox4D J Nc) → E, linkPair (h J) Y = curlPair (u J) Y) :
    linkPair (h' 0) (u 0) = linkPair (h 0) (u' 0) := by
  rw [linkPair_potential_eq (aSeq := aSeq) Nc h' h u' u J hpull' hu hbase',
    linkPair_potential_eq (aSeq := aSeq) Nc h h' u u' J hpull hu' hbase, curlPair_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [linkPair_comm]

/-! ## Section 2. The links that carry the pull of a current -/

/-- The pairing with a vector as a linear map into the one by one complex matrices. -/
def innerOneByOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : E) :
    E →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ where
  toFun := fun x ↦ Matrix.of fun _ _ ↦ ((⟪w, x⟫_ℝ : ℝ) : ℂ)
  map_add' := fun x y ↦ by
    ext i j
    simp [inner_add_right]
  map_smul' := fun c x ↦ by
    ext i j
    simp [real_inner_smul_right]

/-- The stapled average of a field with values in an inner product space that vanishes on the
    links of the two blocks of a coarse link is zero at that link. -/
theorem stapAvg_eq_zero_of_two_blocks {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) (ℓ : Link4D Nc)
    (hA : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) → A e = 0) :
    stapAvg (Nc := Nc) A ℓ = 0 := by
  change linStapledAvg (Nc := Nc) A ℓ = 0
  have h1 := linStapledAvg_map_lin (innerOneByOne (linStapledAvg (Nc := Nc) A ℓ)) A ℓ
  have h2 : linStapledAvg (Nc := Nc)
      (fun e ↦ innerOneByOne (linStapledAvg (Nc := Nc) A ℓ) (A e)) ℓ = 0 :=
    linStapledAvg_eq_zero_of_two_blocks hNf _ ℓ (fun e he ↦ by rw [hA e he, map_zero])
  rw [h2] at h1
  have h3 : ((⟪linStapledAvg (Nc := Nc) A ℓ, linStapledAvg (Nc := Nc) A ℓ⟫_ℝ : ℝ) : ℂ) = 0 := by
    have h4 := congrFun (congrFun h1.symm 0) 0
    exact h4
  have h5 : ⟪linStapledAvg (Nc := Nc) A ℓ, linStapledAvg (Nc := Nc) A ℓ⟫_ℝ = 0 := by
    exact_mod_cast h3
  exact inner_self_eq_zero.mp h5

open Classical in
/-- A link field with one link: the value `v` at the link `e` and zero at every other link. -/
def singleLink {E : Type*} [Zero E] {N : Fin 4 → ℕ} (e : Link4D N) (v : E) : Link4D N → E :=
  fun e' ↦ if e' = e then v else 0

theorem singleLink_same {E : Type*} [Zero E] {N : Fin 4 → ℕ} (e : Link4D N) (v : E) :
    singleLink e v e = v := by
  unfold singleLink
  simp

theorem singleLink_ne {E : Type*} [Zero E] {N : Fin 4 → ℕ} (e : Link4D N) (v : E)
    {e' : Link4D N} (hne : e' ≠ e) : singleLink e v e' = 0 := by
  unfold singleLink
  simp [hne]

/-- **A LINK THAT CARRIES THE PULL OF A CURRENT LIES IN ONE OF THE TWO BLOCKS OF A LINK THAT
    CARRIES THE CURRENT.** -/
theorem exists_link_of_isPull_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → E} {h' : Link4D Nf → E}
    (hpull : IsPull h h') {e : Link4D Nf} (he : h' e ≠ 0) :
    ∃ ℓ : Link4D Nc, h ℓ ≠ 0 ∧
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) := by
  by_contra hcon
  have hcon' : ∀ ℓ : Link4D Nc, h ℓ ≠ 0 →
      fineBlock4D hNf e.1 ≠ ℓ.1 ∧ fineBlock4D hNf e.1 ≠ shiftSite4D ℓ.1 ℓ.2 := by
    intro ℓ hℓ
    constructor
    · intro h1
      exact hcon ⟨ℓ, hℓ, Or.inl h1⟩
    · intro h1
      exact hcon ⟨ℓ, hℓ, Or.inr h1⟩
  have hA : linkPair h' (singleLink e (h' e)) = ‖h' e‖ ^ 2 := by
    unfold linkPair
    rw [Finset.sum_eq_single e]
    · rw [singleLink_same, real_inner_self_eq_norm_sq]
    · intro b _ hb
      rw [singleLink_ne e (h' e) hb, inner_zero_right]
    · intro hne
      exact absurd (Finset.mem_univ e) hne
  have hS : linkPair h (stapAvg (Nc := Nc) (singleLink e (h' e))) = 0 := by
    unfold linkPair
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    by_cases hℓ : h ℓ = 0
    · rw [hℓ, inner_zero_left]
    · have hz : stapAvg (Nc := Nc) (singleLink e (h' e)) ℓ = 0 :=
        stapAvg_eq_zero_of_two_blocks hNf _ ℓ (fun e' he' ↦ by
          have hne : e' ≠ e := by
            intro heq
            rw [heq] at he'
            rcases he' with h1 | h1
            · exact (hcon' ℓ hℓ).1 h1
            · exact (hcon' ℓ hℓ).2 h1
          exact singleLink_ne e (h' e) hne)
      rw [hz, inner_zero_right]
  rw [hpull, hS] at hA
  exact he (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hA.symm))

/-- The tails of the links that carry a current lie within `r` of the site `z`. -/
def TailWithin {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} (h : Link4D N → E)
    (z : Site4D N) (r : ℕ) : Prop :=
  ∀ ℓ : Link4D N, h ℓ ≠ 0 → siteInfDist ℓ.1 z ≤ r

/-- THE PULL OF A CURRENT CARRIED WITHIN `r` OF A SITE IS CARRIED WITHIN `2 r + 3` OF A FINE
    SITE OF ITS BLOCK. -/
theorem tailWithin_pull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → E} {h' : Link4D Nf → E}
    (hpull : IsPull h h') {z : Site4D Nc} {r : ℕ} (hT : TailWithin h z r) {z' : Site4D Nf}
    (hz' : fineBlock4D hNf z' = z) : TailWithin h' z' (2 * r + 3) := by
  intro e he
  obtain ⟨ℓ, hℓ, hb⟩ := exists_link_of_isPull_ne_zero hNf hpull he
  have h1 := hT ℓ hℓ
  have h2 : siteInfDist (fineBlock4D hNf e.1) z ≤ r + 1 := by
    rcases hb with hb | hb
    · rw [hb]
      exact h1.trans (Nat.le_succ r)
    · rw [hb]
      have h3 := siteInfDist_triangle (shiftSite4D ℓ.1 ℓ.2) ℓ.1 z
      have h4 : siteInfDist (shiftSite4D ℓ.1 ℓ.2) ℓ.1 ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
      omega
  have h5 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf e.1 z'
  rw [hz'] at h5
  omega

/-! ## Section 3. Two chains at a separation -/

/-- **THE CURRENTS OF TWO CHAINS AT A SEPARATION DO NOT MEET AT ANY LEVEL.** For two families of
    currents `h i`, `h' i` on the lattices `scaleBox4D i Nc`, each the pull of the one before
    for `i < J`, carried at the level `0` within `r` of the site `c 0` and within `r'` of the
    site `c' 0`, with sites `c i`, `c' i` whose blocks are the sites of the level before: if
    `r + r' + 7 ≤ siteInfDist (c 0) (c' 0)` then `⟨h' i, h i⟩ = 0` at every level `i ≤ J`. The
    separation does not hold the number of the levels. -/
theorem linkPair_pulls_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h h' : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E)
    (c c' : ∀ i : ℕ, Site4D (scaleBox4D i Nc)) (r r' J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hpull' : ∀ i, i < J → IsPull (h' i) (h' (i + 1)))
    (hc : ∀ i, i < J → fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (c (i + 1)) = c i)
    (hc' : ∀ i, i < J → fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (c' (i + 1)) = c' i)
    (h0 : TailWithin (h 0) (c 0) r) (h0' : TailWithin (h' 0) (c' 0) r')
    (hsep : r + r' + 7 ≤ siteInfDist (c 0) (c' 0)) :
    ∀ i, i ≤ J → linkPair (h' i) (h i) = 0 := by
  have hinv : ∀ i, i ≤ J → ∃ ρ ρ' : ℕ, TailWithin (h i) (c i) ρ ∧
      TailWithin (h' i) (c' i) ρ' ∧ ρ + ρ' + 7 ≤ siteInfDist (c i) (c' i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨r, r', h0, h0', hsep⟩
    | succ i ih =>
      intro hi
      have hi' : i < J := Nat.lt_of_succ_le hi
      obtain ⟨ρ, ρ', hT, hT', hd⟩ := ih (Nat.le_of_lt hi')
      refine ⟨2 * ρ + 3, 2 * ρ' + 3,
        tailWithin_pull (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
          (hpull i hi') hT (hc i hi'),
        tailWithin_pull (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
          (hpull' i hi') hT' (hc' i hi'), ?_⟩
      have h1 := siteInfDist_fineBlock4D_le_half_add_one (N_sc := scaleBox4D i Nc)
        (Nc := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (c (i + 1)) (c' (i + 1))
      rw [hc i hi', hc' i hi'] at h1
      omega
  intro i hi
  obtain ⟨ρ, ρ', hT, hT', hd⟩ := hinv i hi
  unfold linkPair
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  by_cases h1 : h i ℓ = 0
  · rw [h1, inner_zero_right]
  · by_cases h2 : h' i ℓ = 0
    · rw [h2, inner_zero_left]
    · exfalso
      have a1 := hT ℓ h1
      have a2 := hT' ℓ h2
      have a3 := siteInfDist_triangle (c i) ℓ.1 (c' i)
      rw [siteInfDist_symm (c i) ℓ.1] at a3
      omega

/-- **THE PAIRING OF A CURRENT WITH THE POTENTIAL OF ANOTHER AT A SEPARATION IS THE PAIRING OF
    THE CURLS OF THE TWO FINEST POTENTIALS, AT EVERY DEPTH.** Two chains over the curl form of
    the finest lattice whose currents of the level `0` are carried within `r` and within `r'`
    of two sites at the distance at least `r + r' + 7`: the terms of the kernels of all the
    steps vanish, and

        ⟨h' 0, u 0⟩ = Σ_p ⟪curl (u' J) p, curl (u J) p⟫. -/
theorem linkPair_potential_of_separated {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h' h u' u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → E)
    (c c' : ∀ i : ℕ, Site4D (scaleBox4D i Nc)) (r r' J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hpull' : ∀ i, i < J → IsPull (h' i) (h' (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hbase' : ∀ Y : Link4D (scaleBox4D J Nc) → E, linkPair (h' J) Y = curlPair (u' J) Y)
    (hc : ∀ i, i < J → fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (c (i + 1)) = c i)
    (hc' : ∀ i, i < J → fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (c' (i + 1)) = c' i)
    (h0 : TailWithin (h 0) (c 0) r) (h0' : TailWithin (h' 0) (c' 0) r')
    (hsep : r + r' + 7 ≤ siteInfDist (c 0) (c' 0)) :
    linkPair (h' 0) (u 0) = curlPair (u' J) (u J) := by
  have hz := linkPair_pulls_eq_zero Nc h h' c c' r r' J hpull hpull' hc hc' h0 h0' hsep
  rw [linkPair_potential_eq (aSeq := aSeq) Nc h' h u' u J hpull' hu hbase']
  have hsum : (∑ i ∈ Finset.range J, linkPair (h' i) (h i) / aSeq i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hz i (Nat.le_of_lt (Finset.mem_range.mp hi)), zero_div]
  rw [hsum, add_zero]

/-! ## Section 4. The current of a curl observable -/

/-- THE CURRENT OF A CURL OBSERVABLE IS CARRIED NEAR THE PLAQUETTES OF THE OBSERVABLE: if
    `⟨h, Y⟩ = Σ_P ⟪b P, curl Y P⟫` at every field and the base sites of the plaquettes that
    carry `b` lie within `ρ` of the site `z`, the tails of the links that carry `h` lie within
    `ρ + 1` of `z`. -/
theorem tailWithin_of_platePair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h : Link4D N → E} {b : Plaquette4D N → E}
    (hpair : ∀ Y : Link4D N → E, linkPair h Y = platePair b Y) {z : Site4D N} {ρ : ℕ}
    (hb : ∀ P : Plaquette4D N, b P ≠ 0 → siteInfDist P.1 z ≤ ρ) :
    TailWithin h z (ρ + 1) := by
  intro ℓ hℓ
  by_contra hfar
  have h1 : linkPair h (singleLink ℓ (h ℓ)) = ‖h ℓ‖ ^ 2 := by
    unfold linkPair
    rw [Finset.sum_eq_single ℓ]
    · rw [singleLink_same, real_inner_self_eq_norm_sq]
    · intro e' _ hne
      rw [singleLink_ne ℓ (h ℓ) hne, inner_zero_right]
    · intro hne
      exact absurd (Finset.mem_univ ℓ) hne
  have h2 : platePair b (singleLink ℓ (h ℓ)) = 0 := by
    unfold platePair
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    by_cases hbP : b P = 0
    · rw [hbP, inner_zero_left]
    · have hP := hb P hbP
      have hne : ∀ e' : Link4D N, siteInfDist e'.1 P.1 ≤ 1 → e' ≠ ℓ := by
        intro e' he' heq
        rw [heq] at he'
        have h3 := siteInfDist_triangle ℓ.1 P.1 z
        omega
      have d0 : siteInfDist P.1 P.1 ≤ 1 := by
        rw [siteInfDist_self]
        exact Nat.zero_le 1
      have d1 : siteInfDist (shiftSite4D P.1 P.2.1.1) P.1 ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one P.1 P.2.1.1
      have d2 : siteInfDist (shiftSite4D P.1 P.2.1.2) P.1 ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one P.1 P.2.1.2
      have hcurl : linPlaqCurl (singleLink ℓ (h ℓ)) P = 0 := by
        unfold linPlaqCurl
        dsimp only
        rw [singleLink_ne ℓ (h ℓ) (hne (P.1, P.2.1.1) d0),
          singleLink_ne ℓ (h ℓ) (hne (shiftSite4D P.1 P.2.1.1, P.2.1.2) d1),
          singleLink_ne ℓ (h ℓ) (hne (shiftSite4D P.1 P.2.1.2, P.2.1.1) d2),
          singleLink_ne ℓ (h ℓ) (hne (P.1, P.2.1.2) d0)]
        simp
      rw [hcurl, inner_zero_right]
  rw [hpair, h2] at h1
  exact hℓ (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1.symm))

end

end Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
