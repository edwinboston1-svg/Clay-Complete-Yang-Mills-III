/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactLawOfThePullInWeightedNormsWithWeightsConstantOnTheBlocksAtEveryDepth4D
import Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D

/-!
# The local energy identity of a chain of potentials, with a weight constant on the blocks

Namespace `Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D`.

## What it binds

`linStapledPath`, `linFwdTrans`, `linCondStep`, `linPlaqCurl` of root 485; `dblSite4D` of root
458; `blockSite4D`, `condStepSite`, `faceOffsets4D` of root 469; `stapAvg` of root 2477;
`linkPair`, `curlPair`, `IsPull`, `ClosedNull` of root 2499; `transSum`, `stapAvg_dir_eq` of
root 2547 (the stapled average at a link by the transport sums at its two ends and the sixteen
links of its block); `fineBlock4D`, `fineBlock4D_blockSite4D` of root 852; `wNormSq`,
`wLongSq`, `wFlux`, `weighted_pull_level_law` of root 2628; `linkNormSq` of root 2417;
`coarseCurlForm` of root 2466; `scaleBox4D` of root 491.

## What it proves

For real link fields, a weight `w` of the sites of a lattice and the weight `w'` of the sites of
the lattice with doubled sides that reads `w` at the block of the site.

1. `linCondStep_mul`, `exists_blockSite_condStep`, `linFwdTrans_blockWeight`,
   `transSum_blockWeight`: every link of the transverse paths from the corner of a block is
   based in the block, so the transport sum of a block of the field `w' · A` is the weight of
   the block times the transport sum of `A`.
2. `stapAvg_blockWeight`: THE STAPLED AVERAGE OF A FIELD THAT CARRIES A WEIGHT CONSTANT ON THE
   BLOCKS. At the link `(x, μ)`:

       stapAvg (w' · A) (x, μ) = w x · stapAvg A (x, μ)
           - (w (x + e_μ) - w x) · (1/192) transSum A μ (x + e_μ).

   The weight passes through the stapled average, and what is left reads the step of the
   weight along the link times the transport sum of the block at the end of the link.
3. `wPair w h Y = Σ_ℓ w(base of ℓ) h ℓ Y ℓ`, the pairing with a weight (`wPair_eq_linkPair`,
   `wPair_self`, `wPair_one`); `faceTerm w h A`, the sum over the links of the step of the
   weight along the link times `h` at the link times `(1/192) transSum A` of the block at its
   end (`faceTerm_const`: zero at a constant weight); `wPair_stapAvg_eq`: for the pull `h'` of
   `h`, `wPair w h (stapAvg A) = wPair w' h' A + faceTerm w h A`; `inv_mul_wNormSq_eq`: ONE
   LEVEL OF A CHAIN: with `u = stapAvg u' + a⁻¹ • h`,
   `a⁻¹ wNormSq w h = wPair w h u - wPair w' h' u' - faceTerm w h u'`.
4. `wCurlSq w u = Σ_P w(base of P) (curl u P)²`; `curlFace w u P`, `curlFaceTerm w u`: at a
   plaquette, the two steps of the weight along its two directions times the far links of the
   plaquette, paired with the curl (`curlFaceTerm_const`: zero at a constant weight);
   `linPlaqCurl_weight`; `wPair_eq_wCurlSq_add`: for a current `h` that pairs with every field
   as the curls of `u` pair with its curls, `wPair w h u = wCurlSq w u + curlFaceTerm w u`.
5. `chain_weighted_telescope`, `chain_local_energy_identity`: THE LOCAL ENERGY IDENTITY OF A
   CHAIN. For currents `h i` and potentials `u i` on the lattices `scaleBox4D i Nc` with
   `h (i + 1)` the pull of `h i`, `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i` for `i < J`,
   `h J` the current of the curl of `u J`, and weights `w i` with `w (i + 1)` reading `w i` at
   the block of the site:

       Σ_{i < J} (aSeq i)⁻¹ wNormSq (w i) (h i) + wCurlSq (w J) (u J)
         = wPair (w 0) (h 0) (u 0) - Σ_{i < J} faceTerm (w i) (h i) (u (i + 1))
             - curlFaceTerm (w J) (u J).

6. `chain_current_energy_eq`: with `ClosedNull (h 0)`, the sum over the levels of the left side
   is a function of the current of the coarsest level alone:
   `Σ_{i < J} (aSeq i)⁻¹ (1/4)^i (wNormSq + 4 wLongSq (1 - (17/18)^i) + (wFlux / 2)
   (1 - (1/2)^i))` at `(w 0, h 0)`.
7. `chain_energy_identity_of_weight_one`: at the weight one the identity is
   `Σ_{i < J} (aSeq i)⁻¹ |h i|² + curl (u J) = ⟨h 0, u 0⟩`.

## From which hypotheses

Statements 1 to 4: real fields and real weights, with `w' y = w (block of y)`; statement 3 with
`IsPull h h'`. Statements 5 and 7: the relations of a chain as in root 2499 (`PotChain`, in the
family form of `isPotential_descendBlockSchurForm4D`). Statement 6 adds `ClosedNull (h 0)`.
Every statement is an identity; the sharpnesses `aSeq i` are any real numbers.

## The constants at the values the hypotheses force

The statements are identities and carry no constant. At a weight that is one on a set `R` of
sites of the coarsest lattice and zero elsewhere, the left side of statement 5 is the energy of
the chain over `R` (the currents of every level on the links whose base lies over `R`, each
over its sharpness, and the squared curls of the finest potential at the plaquettes based over
`R`); `wPair (w 0) (h 0) (u 0)` reads the current and the potential of the coarsest level on
the links based in `R`; the two face terms read links that cross the boundary of `R` alone: a
step of the weight along a link of the level `i` is zero unless its two ends lie in different
blocks of the coarsest lattice.

## The controls

At the weight one both face terms are zero (`faceTerm_const`, `curlFaceTerm_const`) and the
identity is statement 7: the value of the chain, the curl form of the finest potential plus the
sum of the compliances, is the pairing of the current with the potential (root 2499,
`isPotential_of_potChain`). At `J = 0` statement 5 reads
`wCurlSq (w 0) (u 0) = wPair (w 0) (h 0) (u 0) - curlFaceTerm (w 0) (u 0)`, statement 4.

## The row

Root 2499 holds the value of a chain, the pairing of its current with its potential, over the
whole lattice. Root 2628 holds the currents of the levels over every set of blocks of the
coarsest lattice exactly. Root 2547 writes the stapled average by its transport sums. Here the
value of the chain is taken over a set of blocks: the weight passes through the stapled average
of every level, the sum over the levels telescopes, and the terms that remain read the faces of
the set.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): the energy of the chain of a current over the blocks far from the support of its
potential is given by terms on the faces of that set of blocks. It is read by the step of the
expansion and of the stiffness of the class of a level, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`linCondStep_mul`; `exists_blockSite_condStep`; `linFwdTrans_blockWeight`;
`transSum_blockWeight`; `stapAvg_blockWeight`; `wPair`; `wPair_eq_linkPair`; `wPair_self`;
`wPair_one`; `faceTerm`; `faceTerm_const`; `wPair_stapAvg_eq`; `inv_mul_wNormSq_eq`;
`wCurlSq`; `wCurlSq_one`; `curlFace`; `curlFaceTerm`; `curlFaceTerm_const`;
`linPlaqCurl_weight`; `wPair_eq_wCurlSq_add`; `chain_weighted_telescope`;
`chain_local_energy_identity`; `chain_current_energy_eq`;
`chain_energy_identity_of_weight_one`.
-/

set_option autoImplicit false

namespace Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsOnAProfileFromBelowByTheChainOfPotentialsOfItsMaxwellCurrent4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private condStepSite_blockSite4D_of_false blockSite4D_zero_eq_dbl
  from Aperanton.OneLoopBackgroundDetShift4D

/-! ## Section 1. The stapled average of a field that carries a weight constant on the blocks -/

/-- A conditional step of a field multiplied by a weight of the sites: the weight of the site
    of the step times the step of the field. -/
theorem linCondStep_mul {Nf : Fin 4 → ℕ} (w' : Site4D Nf → ℝ) (A : Link4D Nf → ℝ)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    linCondStep (fun ℓ : Link4D Nf ↦ w' ℓ.1 * A ℓ) y ν b = w' y * linCondStep A y ν b := by
  cases b
  · change (0 : ℝ) = w' y * 0
    rw [mul_zero]
  · rfl

/-- A conditional step from a site of a block, along a direction in which the offset of the
    site is at the lower side, ends at a site of the block, whose offset agrees with the first
    in every other direction. -/
theorem exists_blockSite_condStep {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (ν : Fin 4) (b : Bool) (hξ : ξ ν = false) :
    ∃ ξ' : Fin 4 → Bool,
      condStepSite (blockSite4D (Nf := Nf) x ξ) ν b = blockSite4D (Nf := Nf) x ξ' ∧
        ∀ κ : Fin 4, κ ≠ ν → ξ' κ = ξ κ :=
  ⟨Function.update ξ ν (b || ξ ν), condStepSite_blockSite4D_of_false x b (fun _ ↦ hξ),
    fun _ hκ ↦ Function.update_of_ne hκ _ _⟩

/-- **THE TRANSVERSE PATH FROM THE CORNER OF A BLOCK READS LINKS BASED IN THE BLOCK:** for a
    weight of the fine sites with the value `c` at every site of the block of `x`, the path of
    the field multiplied by the weight is `c` times the path of the field. -/
theorem linFwdTrans_blockWeight {Nc Nf : Fin 4 → ℕ} (w' : Site4D Nf → ℝ) (c : ℝ)
    (x : Site4D Nc) (hw : ∀ ξ : Fin 4 → Bool, w' (blockSite4D (Nf := Nf) x ξ) = c)
    (A : Link4D Nf → ℝ) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (fun ℓ : Link4D Nf ↦ w' ℓ.1 * A ℓ) (dblSite4D (Nf := Nf) x) η σ =
      c * linFwdTrans A (dblSite4D (Nf := Nf) x) η σ := by
  have h01 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have h02 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  obtain ⟨ξ1, e1, g1⟩ :=
    exists_blockSite_condStep (Nf := Nf) x (fun _ ↦ false) (σ 0) (η (σ 0)) rfl
  rw [blockSite4D_zero_eq_dbl] at e1
  have f1 : ξ1 (σ 1) = false := g1 (σ 1) h01
  obtain ⟨ξ2, e2, g2⟩ := exists_blockSite_condStep (Nf := Nf) x ξ1 (σ 1) (η (σ 1)) f1
  have f2 : ξ2 (σ 2) = false := (g2 (σ 2) h12).trans (g1 (σ 2) h02)
  obtain ⟨ξ3, e3, -⟩ := exists_blockSite_condStep (Nf := Nf) x ξ2 (σ 2) (η (σ 2)) f2
  have hval : ∀ B : Link4D Nf → ℝ, linFwdTrans B (dblSite4D (Nf := Nf) x) η σ =
      linCondStep B (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) +
        linCondStep B (blockSite4D (Nf := Nf) x ξ1) (σ 1) (η (σ 1)) +
        linCondStep B (blockSite4D (Nf := Nf) x ξ2) (σ 2) (η (σ 2)) +
        linCondStep B (blockSite4D (Nf := Nf) x ξ3) (σ 3) (η (σ 3)) := by
    intro B
    have hdef : linFwdTrans B (dblSite4D (Nf := Nf) x) η σ =
        linCondStep B (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) +
          linCondStep B (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1)
            (η (σ 1)) +
          linCondStep B (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
            (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) +
          linCondStep B (condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x)
            (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) := rfl
    rw [hdef, e1, e2, e3]
  have hd : w' (dblSite4D (Nf := Nf) x) = c := by
    rw [← blockSite4D_zero_eq_dbl (Nf := Nf) x]
    exact hw _
  rw [hval, hval A]
  simp only [linCondStep_mul]
  rw [hd, hw ξ1, hw ξ2, hw ξ3]
  ring

/-- The transport sum of a block of a field multiplied by a weight that is constant on the
    block. -/
theorem transSum_blockWeight {Nc Nf : Fin 4 → ℕ} (w' : Site4D Nf → ℝ) (c : ℝ) (x : Site4D Nc)
    (hw : ∀ ξ : Fin 4 → Bool, w' (blockSite4D (Nf := Nf) x ξ) = c) (A : Link4D Nf → ℝ)
    (μ : Fin 4) :
    transSum (fun ℓ : Link4D Nf ↦ w' ℓ.1 * A ℓ) μ x = c * transSum A μ x := by
  unfold transSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ linFwdTrans_blockWeight w' c x hw A η σ

/-- **THE STAPLED AVERAGE OF A FIELD THAT CARRIES A WEIGHT CONSTANT ON THE BLOCKS.** The weight
    passes through the stapled average; what is left is the step of the weight along the link
    times the transport sum of the block at the end of the link. -/
theorem stapAvg_blockWeight {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc → ℝ) (w' : Site4D Nf → ℝ)
    (hw : ∀ y : Site4D Nf, w' y = w (fineBlock4D hNf y)) (A : Link4D Nf → ℝ) (μ : Fin 4)
    (x : Site4D Nc) :
    stapAvg (Nc := Nc) (fun ℓ : Link4D Nf ↦ w' ℓ.1 * A ℓ) (x, μ) =
      w x * stapAvg (Nc := Nc) A (x, μ) -
        (w (shiftSite4D x μ) - w x) * ((1 / 192 : ℝ) * transSum A μ (shiftSite4D x μ)) := by
  have hb : ∀ (z : Site4D Nc) (ξ : Fin 4 → Bool), w' (blockSite4D (Nf := Nf) z ξ) = w z :=
    fun z ξ ↦ by rw [hw, fineBlock4D_blockSite4D hNf z ξ]
  have e1 := stapAvg_dir_eq (Nc := Nc) (fun ℓ : Link4D Nf ↦ w' ℓ.1 * A ℓ) μ x
  have e2 := stapAvg_dir_eq (Nc := Nc) A μ x
  have t1 := transSum_blockWeight w' (w x) x (hb x) A μ
  have t2 := transSum_blockWeight w' (w (shiftSite4D x μ)) (shiftSite4D x μ)
    (hb (shiftSite4D x μ)) A μ
  have hs : ∑ η' : Fin 4 → Bool,
      (fun ℓ : Link4D Nf ↦ w' ℓ.1 * A ℓ) (blockSite4D (Nf := Nf) x η', μ) =
      w x * ∑ η' : Fin 4 → Bool, A (blockSite4D (Nf := Nf) x η', μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η' _ ↦ ?_
    change w' (blockSite4D (Nf := Nf) x η') * A (blockSite4D (Nf := Nf) x η', μ) = _
    rw [hb x η']
  linear_combination e1 - w x * e2 + (1 / 192 : ℝ) * t1 - (1 / 192 : ℝ) * t2 +
    (1 / 8 : ℝ) * hs

/-! ## Section 2. The pairing with a weight, and one level of a chain -/

/-- THE PAIRING OF TWO REAL LINK FIELDS WITH A WEIGHT of the sites, read at the base site of a
    link. -/
def wPair {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w : Site4D M → ℝ) (h Y : Link4D M → ℝ) : ℝ :=
  ∑ ℓ : Link4D M, w ℓ.1 * (h ℓ * Y ℓ)

/-- The pairing with a weight is the pairing with the second field multiplied by the weight. -/
theorem wPair_eq_linkPair {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w : Site4D M → ℝ)
    (h Y : Link4D M → ℝ) :
    wPair w h Y = linkPair h (fun ℓ : Link4D M ↦ w ℓ.1 * Y ℓ) := by
  unfold wPair linkPair
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The pairing of a field with itself is its weighted squared norm. -/
theorem wPair_self {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w : Site4D M → ℝ)
    (h : Link4D M → ℝ) : wPair w h h = wNormSq w h := by
  unfold wPair wNormSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change w x * (h (x, μ) * h (x, μ)) = w x * h (x, μ) ^ 2
  ring

/-- At the weight one the pairing with a weight is the pairing. -/
theorem wPair_one {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (h Y : Link4D M → ℝ) :
    wPair (fun _ : Site4D M ↦ (1 : ℝ)) h Y = linkPair h Y := by
  rw [wPair_eq_linkPair]
  congr 1
  funext ℓ
  exact one_mul _

/-- THE TERM OF A WEIGHT AT THE FACES OF THE BLOCKS: the sum over the links of the step of the
    weight along the link times the current at the link times `1/192` of the transport sum of
    the block at the end of the link. -/
def faceTerm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (w : Site4D Nc → ℝ) (h : Link4D Nc → ℝ)
    (A : Link4D Nf → ℝ) : ℝ :=
  ∑ ℓ : Link4D Nc, (w (shiftSite4D ℓ.1 ℓ.2) - w ℓ.1) *
    (h ℓ * ((1 / 192 : ℝ) * transSum A ℓ.2 (shiftSite4D ℓ.1 ℓ.2)))

/-- At a constant weight the term at the faces is zero. -/
theorem faceTerm_const {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (c : ℝ) (h : Link4D Nc → ℝ)
    (A : Link4D Nf → ℝ) : faceTerm (fun _ : Site4D Nc ↦ c) h A = 0 := by
  unfold faceTerm
  simp only [sub_self, zero_mul, Finset.sum_const_zero]

/-- **THE PAIRING WITH A WEIGHT THROUGH THE STAPLED AVERAGE.** For the pull `h'` of `h`: the
    pairing of `h` with the stapled average of a fine field, with the weight `w`, is the
    pairing of `h'` with the field, with the weight read at the blocks, plus the term at the
    faces. -/
theorem wPair_stapAvg_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hpull : IsPull h h') (w : Site4D Nc → ℝ) (w' : Site4D Nf → ℝ)
    (hw : ∀ y : Site4D Nf, w' y = w (fineBlock4D hNf y)) (A : Link4D Nf → ℝ) :
    wPair w h (stapAvg (Nc := Nc) A) = wPair w' h' A + faceTerm w h A := by
  have h1 : wPair w' h' A =
      ∑ ℓ : Link4D Nc, h ℓ * stapAvg (Nc := Nc) (fun e : Link4D Nf ↦ w' e.1 * A e) ℓ := by
    rw [wPair_eq_linkPair, hpull]
    unfold linkPair
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [h1]
  unfold wPair faceTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  obtain ⟨x, μ⟩ := ℓ
  rw [stapAvg_blockWeight hNf w w' hw A μ x]
  ring

/-- **ONE LEVEL OF A CHAIN.** With `u = stapAvg u' + a⁻¹ • h` and `h'` the pull of `h`:
    `a⁻¹ wNormSq w h = wPair w h u - wPair w' h' u' - faceTerm w h u'`. -/
theorem inv_mul_wNormSq_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hpull : IsPull h h') (w : Site4D Nc → ℝ) (w' : Site4D Nf → ℝ)
    (hw : ∀ y : Site4D Nf, w' y = w (fineBlock4D hNf y)) (u : Link4D Nc → ℝ)
    (u' : Link4D Nf → ℝ) (hu : u = stapAvg (Nc := Nc) u' + a⁻¹ • h) :
    a⁻¹ * wNormSq w h = wPair w h u - wPair w' h' u' - faceTerm w h u' := by
  have h1 : wPair w h u = wPair w h (stapAvg (Nc := Nc) u') + a⁻¹ * wPair w h h := by
    subst hu
    unfold wPair
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change w ℓ.1 * (h ℓ * (stapAvg (Nc := Nc) u' ℓ + a⁻¹ * h ℓ)) =
      w ℓ.1 * (h ℓ * stapAvg (Nc := Nc) u' ℓ) + a⁻¹ * (w ℓ.1 * (h ℓ * h ℓ))
    ring
  rw [h1, wPair_stapAvg_eq hNf hpull w w' hw u', wPair_self]
  ring

/-! ## Section 3. The curl of a field that carries a weight -/

/-- THE SQUARED CURLS WITH A WEIGHT, the weight read at the base site of a plaquette. -/
def wCurlSq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w : Site4D M → ℝ) (u : Link4D M → ℝ) : ℝ :=
  ∑ P : Plaquette4D M, w P.1 * linPlaqCurl u P ^ 2

/-- At the weight one the weighted squared curls are the curl form. -/
theorem wCurlSq_one {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (u : Link4D M → ℝ) :
    wCurlSq (fun _ : Site4D M ↦ (1 : ℝ)) u = coarseCurlForm u := by
  unfold wCurlSq coarseCurlForm
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [one_mul, Real.norm_eq_abs, sq_abs]

/-- The steps of a weight along the two directions of a plaquette, each times the far link of
    the plaquette in the other direction. -/
def curlFace {M : Fin 4 → ℕ} (w : Site4D M → ℝ) (u : Link4D M → ℝ) (P : Plaquette4D M) : ℝ :=
  (w (shiftSite4D P.1 P.2.1.1) - w P.1) * u (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
    (w (shiftSite4D P.1 P.2.1.2) - w P.1) * u (shiftSite4D P.1 P.2.1.2, P.2.1.1)

/-- THE TERM OF A WEIGHT AT THE FACES, FOR THE CURL: the curl at a plaquette times the steps of
    the weight along its directions times its far links. -/
def curlFaceTerm {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (w : Site4D M → ℝ)
    (u : Link4D M → ℝ) : ℝ :=
  ∑ P : Plaquette4D M, linPlaqCurl u P * curlFace w u P

/-- At a constant weight the term of the curl at the faces is zero. -/
theorem curlFaceTerm_const {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (c : ℝ) (u : Link4D M → ℝ) :
    curlFaceTerm (fun _ : Site4D M ↦ c) u = 0 := by
  unfold curlFaceTerm curlFace
  simp only [sub_self, zero_mul, mul_zero, Finset.sum_const_zero]

/-- The curl of a field multiplied by a weight of the sites: the weight at the base of the
    plaquette times the curl, plus the steps of the weight times the far links. -/
theorem linPlaqCurl_weight {M : Fin 4 → ℕ} (w : Site4D M → ℝ) (u : Link4D M → ℝ)
    (P : Plaquette4D M) :
    linPlaqCurl (fun ℓ : Link4D M ↦ w ℓ.1 * u ℓ) P =
      w P.1 * linPlaqCurl u P + curlFace w u P := by
  change (w P.1 * u (P.1, P.2.1.1) +
        w (shiftSite4D P.1 P.2.1.1) * u (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      w (shiftSite4D P.1 P.2.1.2) * u (shiftSite4D P.1 P.2.1.2, P.2.1.1) -
      w P.1 * u (P.1, P.2.1.2)) =
    w P.1 * (u (P.1, P.2.1.1) + u (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      u (shiftSite4D P.1 P.2.1.2, P.2.1.1) - u (P.1, P.2.1.2)) + curlFace w u P
  unfold curlFace
  ring

/-- **THE PAIRING OF THE CURRENT OF A CURL WITH ITS POTENTIAL, WITH A WEIGHT.** For a current
    `h` that pairs with every field as the curls of `u` pair with its curls: the pairing with
    the weight is the weighted squared curls plus the term of the curl at the faces. -/
theorem wPair_eq_wCurlSq_add {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] {h u : Link4D M → ℝ}
    (hcur : ∀ Y : Link4D M → ℝ, linkPair h Y = curlPair u Y) (w : Site4D M → ℝ) :
    wPair w h u = wCurlSq w u + curlFaceTerm w u := by
  rw [wPair_eq_linkPair, hcur]
  unfold curlPair wCurlSq curlFaceTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [linPlaqCurl_weight]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ## Section 4. The chain -/

/-- **THE SUM OVER THE LEVELS TELESCOPES.** Along a chain, with weights that read the weight of
    the level before at the block of the site: at every `k ≤ J`,

      `Σ_{i < k} (aSeq i)⁻¹ wNormSq (w i) (h i)
          = wPair (w 0) (h 0) (u 0) - wPair (w k) (h k) (u k)
              - Σ_{i < k} faceTerm (w i) (h i) (u (i + 1))`. -/
theorem chain_weighted_telescope (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (aSeq : ℕ → ℝ) (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x)) :
    ∀ k, k ≤ J → ∑ i ∈ Finset.range k, (aSeq i)⁻¹ * wNormSq (w i) (h i) =
      wPair (w 0) (h 0) (u 0) - wPair (w k) (h k) (u k) -
        ∑ i ∈ Finset.range k, faceTerm (w i) (h i) (u (i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty]
    ring
  | succ k ih =>
    intro hk
    have hk' : k < J := Nat.lt_of_succ_le hk
    have hstep := inv_mul_wNormSq_eq (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc)
      (fun _ ↦ rfl) (hpull k hk') (w k) (w (k + 1)) (hw k hk') (u k) (u (k + 1)) (hu k hk')
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (Nat.le_of_succ_le hk), hstep]
    ring

/-- **THE LOCAL ENERGY IDENTITY OF A CHAIN.** For currents `h i` and potentials `u i` on the
    lattices `scaleBox4D i Nc` with `h (i + 1)` the pull of `h i` and
    `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i` for `i < J`, `h J` the current of the curl of
    `u J`, and weights that read the weight of the level before at the block of the site:

      `Σ_{i < J} (aSeq i)⁻¹ wNormSq (w i) (h i) + wCurlSq (w J) (u J)
          = wPair (w 0) (h 0) (u 0) - Σ_{i < J} faceTerm (w i) (h i) (u (i + 1))
              - curlFaceTerm (w J) (u J)`. -/
theorem chain_local_energy_identity (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (aSeq : ℕ → ℝ) (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    (hcur : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y) :
    ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * wNormSq (w i) (h i) + wCurlSq (w J) (u J) =
      wPair (w 0) (h 0) (u 0) - ∑ i ∈ Finset.range J, faceTerm (w i) (h i) (u (i + 1)) -
        curlFaceTerm (w J) (u J) := by
  have h1 := chain_weighted_telescope Nc J aSeq h u w hpull hu hw J le_rfl
  have h2 := wPair_eq_wCurlSq_add hcur (w J)
  linarith

/-- **THE CURRENTS OF THE LEVELS OF A CHAIN OVER A SET OF BLOCKS, BY THE CURRENT OF THE COARSEST
    LEVEL.** With `ClosedNull (h 0)`: the sum over the levels of the weighted squared norms of
    the pulled currents over the sharpnesses is

      `Σ_{i < J} (aSeq i)⁻¹ (1/4)^i (wNormSq + 4 wLongSq (1 - (17/18)^i)
          + (wFlux / 2) (1 - (1/2)^i))` at the weight and the current of the coarsest level. -/
theorem chain_current_energy_eq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ) (aSeq : ℕ → ℝ)
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (w : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hw : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), w (i + 1) x =
      w i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        x)) :
    ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * wNormSq (w i) (h i) =
      ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * ((1 / 4 : ℝ) ^ i * (wNormSq (w 0) (h 0) +
        4 * wLongSq (w 0) (h 0) * (1 - (17 / 18 : ℝ) ^ i) +
        wFlux (w 0) (h 0) / 2 * (1 - (1 / 2 : ℝ) ^ i))) := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨-, e1, -, -⟩ :=
    weighted_pull_level_law Nc J h w h0 hpull hw i (Finset.mem_range.mp hi).le
  have e : (1 / 4 : ℝ) ^ i * (4 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  have e2 : wNormSq (w i) (h i) = (1 / 4 : ℝ) ^ i * ((4 : ℝ) ^ i * wNormSq (w i) (h i)) := by
    rw [← mul_assoc, e, one_mul]
  rw [e2, e1]

/-- **THE IDENTITY AT THE WEIGHT ONE:** the curl form of the finest potential plus the sum of the
    compliances is the pairing of the current with the potential. -/
theorem chain_energy_identity_of_weight_one (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (aSeq : ℕ → ℝ) (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hu : ∀ i, i < J →
      u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i)
    (hcur : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y) :
    ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * linkNormSq (h i) + coarseCurlForm (u J) =
      linkPair (h 0) (u 0) := by
  have h1 := chain_local_energy_identity Nc J aSeq h u (fun i _ ↦ (1 : ℝ)) hpull hu
    (fun _ _ _ ↦ rfl) hcur
  simp only [faceTerm_const, curlFaceTerm_const, wNormSq_one, wCurlSq_one, wPair_one,
    Finset.sum_const_zero, sub_zero] at h1
  exact h1

end

end Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
