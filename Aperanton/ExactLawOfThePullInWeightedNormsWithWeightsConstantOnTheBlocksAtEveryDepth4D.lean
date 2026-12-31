/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D

/-!
# The exact law of the pull in weighted norms, with weights constant on the blocks

Namespace `Aperanton.ExactLawOfThePullInWeightedNorms4D`.

## What it binds

`IsPull`, `ClosedNull`, `closedNull_of_isPull` of root 2499; `backDiff`, `longSq`, `rowDot`,
`rowDot_of_true`, `cell_norm`, `cell_differences`, `card_wires`, `pull_block`,
`backDiff_pull_sq`, `sum_backDiff_eq_zero`, `linkNormSq_real` of root 2588; `stepEquiv`,
`sum_cube_split` of root 1544; `sum_fine_links_eq` of root 1545; the block bijection
`blockSiteEquiv` and `stepTorus_blockSite_false` of root 1347; `blockSiteEquiv_step` of
root 1516; `fineBlock4D` of root 852; `scaleBox4D` of root 491.

## What it proves

For a real link field `g` of a lattice and a real weight `ψ` of its sites:
`wNormSq ψ g = ∑ x, ψ x ∑ μ, g (x, μ)²` (the squared norm with the weight read at the base site
of a link), `wLongSq ψ g = ∑ x, ψ x ∑ μ, (backDiff g x μ)²`, the flux functional
`wFlux ψ g = ∑ x, ∑ μ, (ψ (x + e_μ) - ψ x) g (x, μ)²` and
`wNormEnd ψ g = ∑ x, ∑ μ, ψ (x + e_μ) g (x, μ)²` (the weight read at the end of a link).

1. `wNormEnd_eq` (`wNormEnd = wNormSq + wFlux`); `wNormSq_one`, `wLongSq_one`, `wFlux_one`
   (at the weight one they are `linkNormSq`, `longSq` and zero); `sum_weight_back_eq`,
   `sum_weight_mul_backDiff` (`∑ x, ψ x ∑ μ, g (x, μ) backDiff g x μ = wLongSq / 2 - wFlux / 2`).
2. `pull_crossing`: THE PULL AT A LINK THAT LEAVES ITS BLOCK IN ITS OWN DIRECTION IS AN EIGHTH OF
   THE CURRENT OF THE BLOCK, exactly. `step_cornerSite_of_false`, `step_cornerSite_of_true`: the
   step along `ν` from a site of a block stays in the block or enters the next block along `ν`.
3. ONE PULL, for a current `h` that annihilates the closed fields, its pull `h'` to the lattice
   with doubled sides, a weight `ψ` of the coarse sites and the weight `ψ'` of the fine sites
   that reads `ψ` at the block of the site (`ψ' x = ψ (fineBlock4D hNf x)`):

       wNormSq ψ' h' = wNormSq ψ h / 4 + wLongSq ψ h / 18 + wFlux ψ h / 16,
       wLongSq ψ' h' = (17/72) wLongSq ψ h,          wFlux ψ' h' = wFlux ψ h / 8

   (`wNormSq_pull_eq`, `wLongSq_pull_eq`, `wFlux_pull_eq`; on a lattice and its double
   `wNormSq_pull_eq_dbl`, `wLongSq_pull_eq_dbl`, `wFlux_pull_eq_dbl`).
4. `levelWeight Nc ψ i`, the weight of the level `i` that reads `ψ` at the block of the coarsest
   lattice, and `weighted_pull_level_law`, THE EXACT LAW THROUGH THE LEVELS: for a family `h i`
   of the lattices `scaleBox4D i Nc` with `ClosedNull (h 0)`, `IsPull (h i) (h (i + 1))` for
   `i < J` and weights `ψ (i + 1) x = ψ i (block of x)`, at every level `i ≤ J`:

       4^i wNormSq (ψ i) (h i) = wNormSq (ψ 0) (h 0) + 4 wLongSq (ψ 0) (h 0) (1 - (17/18)^i)
                                   + (wFlux (ψ 0) (h 0) / 2) (1 - (1/2)^i),
       wLongSq (ψ i) (h i) = (17/72)^i wLongSq (ψ 0) (h 0),
       wFlux (ψ i) (h i) = (1/8)^i wFlux (ψ 0) (h 0).

5. For a weight with no negative value: `wLongSq_le` (`wLongSq ≤ 2 wNormSq + 2 wNormEnd`) and
   `weighted_pull_level_le`: `4^i wNormSq (ψ i) (h i) ≤ 9 wNormSq (ψ 0) (h 0) +
   (17/2) wNormEnd (ψ 0) (h 0)` at every level `i ≤ J`.

## From which hypotheses

A real current of the coarsest lattice that annihilates the closed fields, its pulls through
the levels, and weights that are constant on the blocks. The laws of items 3 and 4 are
identities for every real weight; item 5 takes a weight with no negative value. No hypothesis
on the sides, on the depth or on a sharpness.

## The constants at the values the hypotheses force

At the weight that is one on a set `R` of sites of the coarsest lattice and zero off it,
`wNormSq (ψ i) (h i)` is the squared norm of the pull through `i` levels on the links whose
base lies over `R`, `wNormSq (ψ 0) (h 0)` the squared norm of the current on the links based
in `R`, `wNormEnd (ψ 0) (h 0)` on the links that end in `R`, and the flux functional is the
squares on the links that enter `R` less the squares on the links that leave it. So the part of
the pull through `i` levels that lies over `R` has the squared norm at most
`4^(-i) (9 |h|²_based in R + (17/2) |h|²_ending in R)`, with no constant of `R`, of the depth
or of the sides.

## The controls

At the weight one the flux functional is zero (`wFlux_one`) and items 3 and 4 are the laws of
root 2588: `|P h|² = |h|² / 4 + longSq h / 18`, `longSq (P h) = (17/72) longSq h`,
`4^J n = |h|² + 4 longSq h (1 - (17/18)^J)`. At `i = 0` item 4 reads the three functionals at
themselves. Item 5 at the weight one reads `4^i |P^i h|² ≤ (35/2) |h|²`, against the `17` of
root 2588 (the half of the positive part of the flux functional is bounded by half of
`wNormEnd`).

## The row

Root 2588 holds the exact law of the pull of a current that annihilates the closed fields in the
plain squared norms, proved cell by cell (`pull_block`, `cell_norm`, `backDiff_pull_sq`,
`cell_differences`). Here the same cell identities are summed with a weight that is constant on
every cell. The cross term of a cell, the current times its difference along its own direction,
is summed by parts with the weight and leaves the flux functional; the flux functional of the
pull reads the links that leave a block in their own direction, where the pull is an eighth of
the current exactly, so it is an eighth of the flux functional of the current. The three
functionals close under the pull, as the two of root 2588 do.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64
item 2): the currents of the levels of a minimising chain are the pulls of the current of the
coarsest level, and the law of this module bounds each of them over any set of blocks of the
coarsest lattice by the current of the coarsest level on that set and on the links that cross
its boundary, with the factor `4^(-i)` of root 2588 and no loss. It is read by the step of the
expansion and of the stiffness of the class, for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`wNormSq`; `wLongSq`; `wFlux`; `wNormEnd`; `wNormEnd_eq`; `wNormSq_one`; `wLongSq_one`;
`wFlux_one`; `sum_weight_back_eq`; `sum_weight_mul_backDiff`; `pull_crossing`;
`step_cornerSite_of_false`; `step_cornerSite_of_true`; `wNormSq_pull_eq_dbl`;
`wLongSq_pull_eq_dbl`; `wFlux_pull_eq_dbl`; `fineBlock4D_cornerSite`; `wNormSq_pull_eq`;
`wLongSq_pull_eq`; `wFlux_pull_eq`; `levelWeight`; `levelWeight_succ`;
`weighted_pull_level_law`; `wNormSq_nonneg`; `wNormEnd_nonneg`; `wLongSq_nonneg`; `wLongSq_le`;
`weighted_pull_level_le`.
-/

set_option autoImplicit false

namespace Aperanton.ExactLawOfThePullInWeightedNorms4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.StapledReadingMeetsTheContractionOfTheSplitFormStepModuloGradients4D
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)

local notation "cornerSite" => Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv

/-! ## Section 1. The weighted functionals of a real link field -/

/-- THE SQUARED NORM WITH A WEIGHT, the weight read at the base site of a link. -/
def wNormSq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ) (g : Link4D M → ℝ) : ℝ :=
  ∑ x : Site4D M, ψ x * ∑ μ : Fin 4, g (x, μ) ^ 2

/-- THE SQUARED DIFFERENCES WITH A WEIGHT: the differences of every component along its own
    direction, the weight read at the site. -/
def wLongSq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ) (g : Link4D M → ℝ) : ℝ :=
  ∑ x : Site4D M, ψ x * ∑ μ : Fin 4, backDiff g x μ ^ 2

/-- THE FLUX FUNCTIONAL: the squares on the links, each with the step of the weight along the
    link. -/
def wFlux {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ) (g : Link4D M → ℝ) : ℝ :=
  ∑ x : Site4D M, ∑ μ : Fin 4, (ψ (stepEquiv μ x) - ψ x) * g (x, μ) ^ 2

/-- The squared norm with the weight read at the end of a link. -/
def wNormEnd {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ) (g : Link4D M → ℝ) : ℝ :=
  ∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * g (x, μ) ^ 2

/-- The weight read at the end of a link: the weight at its base plus its step. -/
theorem wNormEnd_eq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (g : Link4D M → ℝ) : wNormEnd ψ g = wNormSq ψ g + wFlux ψ g := by
  unfold wNormEnd wNormSq wFlux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- At the weight one the weighted squared norm is the squared norm. -/
theorem wNormSq_one {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    wNormSq (fun _ ↦ 1) g = linkNormSq g := by
  rw [linkNormSq_real]
  unfold wNormSq
  simp only [one_mul]

/-- At the weight one the weighted squared differences are the squared differences. -/
theorem wLongSq_one {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    wLongSq (fun _ ↦ 1) g = longSq g := by
  unfold wLongSq longSq
  simp only [one_mul]

/-- At the weight one the flux functional is zero. -/
theorem wFlux_one {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    wFlux (fun _ ↦ 1) g = 0 := by
  unfold wFlux
  simp only [sub_self, zero_mul, Finset.sum_const_zero]

/-- A weighted sum over the sites of a function of the site one step back along the direction:
    the weight moves to the end of the link. -/
theorem sum_weight_back_eq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (f : Site4D M → Fin 4 → ℝ) :
    ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * f ((stepEquiv μ).symm x) μ =
      ∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * f x μ :=
  calc ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * f ((stepEquiv μ).symm x) μ
      = ∑ μ : Fin 4, ∑ x : Site4D M, ψ x * f ((stepEquiv μ).symm x) μ := Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ x : Site4D M, ψ (stepEquiv μ x) * f x μ :=
        Finset.sum_congr rfl fun μ _ ↦ by
          have e := Equiv.sum_comp (stepEquiv (M := M) μ).symm
            (fun x : Site4D M ↦ ψ (stepEquiv μ x) * f x μ)
          simp only [Equiv.apply_symm_apply] at e
          exact e
    _ = ∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * f x μ := Finset.sum_comm

/-- THE WEIGHTED PAIRING OF A COMPONENT WITH ITS DIFFERENCE: half the weighted squared
    differences less half the flux functional. -/
theorem sum_weight_mul_backDiff {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (g : Link4D M → ℝ) :
    ∑ x : Site4D M, ψ x * ∑ μ : Fin 4, g (x, μ) * backDiff g x μ =
      wLongSq ψ g / 2 - wFlux ψ g / 2 := by
  have h2 : ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g ((stepEquiv μ).symm x, μ) ^ 2 =
      ∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * g (x, μ) ^ 2 :=
    sum_weight_back_eq ψ (fun x μ ↦ g (x, μ) ^ 2)
  have h3 : ∀ (x : Site4D M) (μ : Fin 4), ψ x * (g (x, μ) * backDiff g x μ) =
      ψ x * backDiff g x μ ^ 2 / 2 +
        (ψ x * g (x, μ) ^ 2 / 2 - ψ x * g ((stepEquiv μ).symm x, μ) ^ 2 / 2) := fun x μ ↦ by
    rw [backDiff_apply]
    ring
  have h4 : ∑ x : Site4D M, ψ x * ∑ μ : Fin 4, g (x, μ) * backDiff g x μ =
      (∑ x : Site4D M, ∑ μ : Fin 4, ψ x * backDiff g x μ ^ 2) / 2 +
        ((∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g (x, μ) ^ 2) / 2 -
          (∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g ((stepEquiv μ).symm x, μ) ^ 2) / 2) := by
    have h4a : ∑ x : Site4D M, ψ x * ∑ μ : Fin 4, g (x, μ) * backDiff g x μ =
        ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * (g (x, μ) * backDiff g x μ) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    rw [h4a, Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ h3 x μ]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  have h5 : wLongSq ψ g = ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * backDiff g x μ ^ 2 := by
    unfold wLongSq
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  have h6 : wFlux ψ g = (∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * g (x, μ) ^ 2) -
      ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g (x, μ) ^ 2 := by
    unfold wFlux
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ sub_mul _ _ _
  rw [h4, h2, h5, h6]
  ring

/-! ## Section 2. One pull on a lattice and the lattice with doubled sides -/

/-- **THE PULL AT A LINK THAT LEAVES ITS BLOCK IN ITS OWN DIRECTION** is an eighth of the current
    of the block. -/
theorem pull_crossing {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (y : Site4D N) (b : Cube 4) (ν : Fin 4) (hb : b ν = true) :
    h' (cornerSite (y, b), ν) = h (y, ν) / 8 := by
  rw [pull_block hcl hpull, rowDot_of_true (backDiff h y) b ν hb, add_zero]

/-- The step along `ν` from a site of a block at a corner without `ν` stays in the block. -/
theorem step_cornerSite_of_false {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (y : Site4D N) (b : Cube 4) (ν : Fin 4) (hb : b ν = false) :
    stepEquiv ν (cornerSite (y, b)) = cornerSite (y, Function.update b ν true) :=
  stepTorus_blockSite_false y b ν hb

/-- The step along `ν` from a site of a block whose corner holds `ν` enters the next block
    along `ν`. -/
theorem step_cornerSite_of_true {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (y : Site4D N) (b : Cube 4) (ν : Fin 4) (hb : b ν = true) :
    stepEquiv ν (cornerSite (y, b)) =
      cornerSite (stepEquiv ν y, Function.update b ν false) := by
  have h1 := stepTorus_blockSite_false y (Function.update b ν false) ν
    (Function.update_self ν false b)
  rw [Function.update_idem, ← hb, Function.update_eq_self] at h1
  have h2 := blockSiteEquiv_step y (Function.update b ν false) ν
  rw [h1] at h2
  exact h2.symm

/-- **THE WEIGHTED SQUARED NORM OF THE PULL,** on a lattice and the lattice with doubled sides,
    for a weight of the fine sites that reads the weight of the coarse sites at the block. -/
theorem wNormSq_pull_eq_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (ψ : Site4D N → ℝ) (ψ' : Site4D (fun μ ↦ 2 * N μ) → ℝ)
    (hψ : ∀ (y : Site4D N) (b : Cube 4), ψ' (cornerSite (y, b)) = ψ y) :
    wNormSq ψ' h' = wNormSq ψ h / 4 + wLongSq ψ h / 18 + wFlux ψ h / 16 := by
  have h1 : wNormSq ψ' h' = ∑ y : Site4D N, ψ y * ∑ p : Cube 4 × Fin 4,
      (h (y, p.2) / 8 + rowDot (backDiff h y) p.1 p.2) ^ 2 :=
    calc wNormSq ψ' h' = ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), ψ' e.1 * h' e ^ 2 := by
          unfold wNormSq
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
      _ = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4,
            ψ' (cornerSite (y, p.1)) * h' (cornerSite (y, p.1), p.2) ^ 2 :=
          sum_fine_links_eq (fun e ↦ ψ' e.1 * h' e ^ 2)
      _ = ∑ y : Site4D N, ψ y * ∑ p : Cube 4 × Fin 4,
            (h (y, p.2) / 8 + rowDot (backDiff h y) p.1 p.2) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [hψ, pull_block hcl hpull]
  have key : ∀ y : Site4D N, ψ y * ∑ p : Cube 4 × Fin 4,
      (h (y, p.2) / 8 + rowDot (backDiff h y) p.1 p.2) ^ 2 =
      1 / 4 * (ψ y * ∑ ν : Fin 4, h (y, ν) ^ 2) -
        1 / 8 * (ψ y * ∑ μ : Fin 4, h (y, μ) * backDiff h y μ) +
        17 / 144 * (ψ y * ∑ μ : Fin 4, backDiff h y μ ^ 2) := fun y ↦ by
    rw [cell_norm (fun ν ↦ h (y, ν)) (backDiff h y) (sum_backDiff_eq_zero hcl y)]
    ring
  rw [h1, Finset.sum_congr rfl fun y _ ↦ key y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_weight_mul_backDiff ψ h]
  unfold wNormSq wLongSq
  ring

/-- **THE WEIGHTED SQUARED DIFFERENCES OF THE PULL,** on a lattice and the lattice with doubled
    sides: `17/72` of the weighted squared differences of the current. -/
theorem wLongSq_pull_eq_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (ψ : Site4D N → ℝ) (ψ' : Site4D (fun μ ↦ 2 * N μ) → ℝ)
    (hψ : ∀ (y : Site4D N) (b : Cube 4), ψ' (cornerSite (y, b)) = ψ y) :
    wLongSq ψ' h' = 17 / 72 * wLongSq ψ h := by
  have e := Equiv.sum_comp (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N))
    (fun x : Torus4D (fun μ ↦ 2 * N μ) ↦ ψ' x * ∑ μ : Fin 4, backDiff h' x μ ^ 2)
  rw [Fintype.sum_prod_type] at e
  have h1 : wLongSq ψ' h' = ∑ y : Site4D N, ∑ b : Cube 4,
      ψ' (cornerSite (y, b)) * ∑ ν : Fin 4, backDiff h' (cornerSite (y, b)) ν ^ 2 := e.symm
  have h2 : ∀ y : Site4D N, ∑ b : Cube 4,
      ψ' (cornerSite (y, b)) * ∑ ν : Fin 4, backDiff h' (cornerSite (y, b)) ν ^ 2 =
      ψ y * (17 / 72 * ∑ μ : Fin 4, backDiff h y μ ^ 2) := by
    intro y
    rw [← cell_differences (backDiff h y) (sum_backDiff_eq_zero hcl y), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hψ]
    congr 1
    exact Finset.sum_congr rfl fun ν _ ↦ backDiff_pull_sq hcl hpull y b ν
  rw [h1, Finset.sum_congr rfl fun y _ ↦ h2 y]
  unfold wLongSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **THE FLUX FUNCTIONAL OF THE PULL,** on a lattice and the lattice with doubled sides: an
    eighth of the flux functional of the current. -/
theorem wFlux_pull_eq_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (ψ : Site4D N → ℝ) (ψ' : Site4D (fun μ ↦ 2 * N μ) → ℝ)
    (hψ : ∀ (y : Site4D N) (b : Cube 4), ψ' (cornerSite (y, b)) = ψ y) :
    wFlux ψ' h' = wFlux ψ h / 8 := by
  have e := Equiv.sum_comp (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N))
    (fun x : Torus4D (fun μ ↦ 2 * N μ) ↦
      ∑ ν : Fin 4, (ψ' (stepEquiv ν x) - ψ' x) * h' (x, ν) ^ 2)
  rw [Fintype.sum_prod_type] at e
  have h1 : wFlux ψ' h' = ∑ y : Site4D N, ∑ ν : Fin 4, ∑ b : Cube 4,
      (ψ' (stepEquiv ν (cornerSite (y, b))) - ψ' (cornerSite (y, b))) *
        h' (cornerSite (y, b), ν) ^ 2 :=
    e.symm.trans (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm)
  have h2 : ∀ (y : Site4D N) (ν : Fin 4), ∑ b : Cube 4,
      (ψ' (stepEquiv ν (cornerSite (y, b))) - ψ' (cornerSite (y, b))) *
        h' (cornerSite (y, b), ν) ^ 2 =
      (ψ (stepEquiv ν y) - ψ y) * h (y, ν) ^ 2 / 8 := by
    intro y ν
    rw [sum_cube_split ν (fun b : Cube 4 ↦
      (ψ' (stepEquiv ν (cornerSite (y, b))) - ψ' (cornerSite (y, b))) *
        h' (cornerSite (y, b), ν) ^ 2)]
    have hterm : ∀ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false),
        ((ψ' (stepEquiv ν (cornerSite (y, η))) - ψ' (cornerSite (y, η))) *
            h' (cornerSite (y, η), ν) ^ 2 +
          (ψ' (stepEquiv ν (cornerSite (y, Function.update η ν true))) -
              ψ' (cornerSite (y, Function.update η ν true))) *
            h' (cornerSite (y, Function.update η ν true), ν) ^ 2) =
        (ψ (stepEquiv ν y) - ψ y) * h (y, ν) ^ 2 / 64 := by
      intro η hη
      have hf : η ν = false := (Finset.mem_filter.mp hη).2
      have ht : Function.update η ν true ν = true := Function.update_self ν true η
      rw [step_cornerSite_of_false y η ν hf, hψ, hψ, sub_self, zero_mul, zero_add,
        step_cornerSite_of_true y (Function.update η ν true) ν ht, hψ,
        pull_crossing hcl hpull y (Function.update η ν true) ν ht]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_wires, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun ν _ ↦ h2 y ν]
  unfold wFlux
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_div]

/-! ## Section 3. One pull between a lattice and any lattice with doubled sides -/

/-- The block of a site of a cell is the site of the coarse lattice of the cell. -/
theorem fineBlock4D_cornerSite {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (hNf : ∀ μ : Fin 4, (fun μ ↦ 2 * N μ) μ = 2 * N μ) (y : Site4D N) (b : Cube 4) :
    fineBlock4D (Nc := N) (Nf := fun μ ↦ 2 * N μ) hNf (cornerSite (y, b)) = y := by
  change ((Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N)).symm
    (cornerSite (y, b))).1 = y
  rw [Equiv.symm_apply_apply]

/-- **THE WEIGHTED SQUARED NORM OF THE PULL** of a current that annihilates the closed fields,
    for every pair of lattices, one the double of the other, and a weight of the fine sites
    that reads the weight of the coarse sites at the block of the site. -/
theorem wNormSq_pull_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hcl : ClosedNull h) (hpull : IsPull h h') (ψ : Site4D Nc → ℝ) (ψ' : Site4D Nf → ℝ)
    (hψ : ∀ x : Site4D Nf, ψ' x = ψ (fineBlock4D hNf x)) :
    wNormSq ψ' h' = wNormSq ψ h / 4 + wLongSq ψ h / 18 + wFlux ψ h / 16 := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact wNormSq_pull_eq_dbl hcl hpull ψ ψ' fun y b ↦ by
    rw [hψ, fineBlock4D_cornerSite hNf]

/-- **THE WEIGHTED SQUARED DIFFERENCES OF THE PULL:** `17/72` of those of the current. -/
theorem wLongSq_pull_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hcl : ClosedNull h) (hpull : IsPull h h') (ψ : Site4D Nc → ℝ) (ψ' : Site4D Nf → ℝ)
    (hψ : ∀ x : Site4D Nf, ψ' x = ψ (fineBlock4D hNf x)) :
    wLongSq ψ' h' = 17 / 72 * wLongSq ψ h := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact wLongSq_pull_eq_dbl hcl hpull ψ ψ' fun y b ↦ by
    rw [hψ, fineBlock4D_cornerSite hNf]

/-- **THE FLUX FUNCTIONAL OF THE PULL:** an eighth of that of the current. -/
theorem wFlux_pull_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hcl : ClosedNull h) (hpull : IsPull h h') (ψ : Site4D Nc → ℝ) (ψ' : Site4D Nf → ℝ)
    (hψ : ∀ x : Site4D Nf, ψ' x = ψ (fineBlock4D hNf x)) :
    wFlux ψ' h' = wFlux ψ h / 8 := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact wFlux_pull_eq_dbl hcl hpull ψ ψ' fun y b ↦ by
    rw [hψ, fineBlock4D_cornerSite hNf]

/-! ## Section 4. The pull through the levels -/

/-- THE WEIGHT OF A LEVEL: the weight of the coarsest lattice read at the block of the site. -/
def levelWeight (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (ψ : Site4D Nc → ℝ) :
    ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ
  | 0 => ψ
  | i + 1 => fun x ↦ levelWeight Nc ψ i
      (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x)

theorem levelWeight_succ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (ψ : Site4D Nc → ℝ) (i : ℕ)
    (x : Site4D (scaleBox4D (i + 1) Nc)) :
    levelWeight Nc ψ (i + 1) x = levelWeight Nc ψ i
      (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x) :=
  rfl

/-- **THE EXACT LAW OF THE PULL THROUGH THE LEVELS IN WEIGHTED NORMS.** For a real current of the
    coarsest lattice that annihilates the closed fields, its pulls `h i` through `J` levels and
    weights `ψ i` that read the weight of the level before at the block of the site: at every
    level `i ≤ J` the pull annihilates the closed fields and

      `4^i wNormSq (ψ i) (h i) = wNormSq (ψ 0) (h 0) + 4 wLongSq (ψ 0) (h 0) (1 - (17/18)^i)
          + wFlux (ψ 0) (h 0) / 2 (1 - (1/2)^i)`,
      `wLongSq (ψ i) (h i) = (17/72)^i wLongSq (ψ 0) (h 0)`,
      `wFlux (ψ i) (h i) = (1/8)^i wFlux (ψ 0) (h 0)`. -/
theorem weighted_pull_level_law (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (ψ : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hψ : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), ψ (i + 1) x =
      ψ i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x)) :
    ∀ i, i ≤ J → ClosedNull (h i) ∧
      (4 : ℝ) ^ i * wNormSq (ψ i) (h i) = wNormSq (ψ 0) (h 0) +
          4 * wLongSq (ψ 0) (h 0) * (1 - (17 / 18 : ℝ) ^ i) +
          wFlux (ψ 0) (h 0) / 2 * (1 - (1 / 2 : ℝ) ^ i) ∧
      wLongSq (ψ i) (h i) = (17 / 72 : ℝ) ^ i * wLongSq (ψ 0) (h 0) ∧
      wFlux (ψ i) (h i) = (1 / 8 : ℝ) ^ i * wFlux (ψ 0) (h 0) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨h0, ?_, ?_, ?_⟩
    · simp only [pow_zero]
      ring
    · simp only [pow_zero]
      ring
    · simp only [pow_zero]
      ring
  | succ i ih =>
    intro hi
    obtain ⟨hcl, e1, e2, e3⟩ := ih (Nat.le_of_succ_le hi)
    have hNf : ∀ μ : Fin 4, scaleBox4D (i + 1) Nc μ = 2 * scaleBox4D i Nc μ := fun _ ↦ rfl
    have hp := hpull i (Nat.lt_of_succ_le hi)
    have hw := hψ i (Nat.lt_of_succ_le hi)
    have n1 := wNormSq_pull_eq hNf hcl hp (ψ i) (ψ (i + 1)) hw
    have n2 := wLongSq_pull_eq hNf hcl hp (ψ i) (ψ (i + 1)) hw
    have n3 := wFlux_pull_eq hNf hcl hp (ψ i) (ψ (i + 1)) hw
    have hs : (4 : ℝ) ^ i * (17 / 72 : ℝ) ^ i = (17 / 18 : ℝ) ^ i := by
      rw [← mul_pow]
      norm_num
    have ht : (4 : ℝ) ^ i * (1 / 8 : ℝ) ^ i = (1 / 2 : ℝ) ^ i := by
      rw [← mul_pow]
      norm_num
    refine ⟨closedNull_of_isPull hNf hcl hp, ?_, ?_, ?_⟩
    · rw [n1, e2, e3]
      linear_combination e1 + (2 / 9 * wLongSq (ψ 0) (h 0)) * hs +
        (1 / 4 * wFlux (ψ 0) (h 0)) * ht
    · rw [n2, e2]
      ring
    · rw [n3, e3]
      ring

/-! ## Section 5. Weights with no negative value -/

theorem wNormSq_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (g : Link4D M → ℝ) : 0 ≤ wNormSq ψ g :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hψ x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem wNormEnd_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (g : Link4D M → ℝ) : 0 ≤ wNormEnd ψ g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hψ _) (sq_nonneg _)

theorem wLongSq_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (g : Link4D M → ℝ) : 0 ≤ wLongSq ψ g :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hψ x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a weight with no negative value the weighted squared differences are at most twice the
    squared norm with the weight at the base plus twice the squared norm with the weight at the
    end of the links. -/
theorem wLongSq_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ψ : Site4D M → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (g : Link4D M → ℝ) :
    wLongSq ψ g ≤ 2 * wNormSq ψ g + 2 * wNormEnd ψ g := by
  have h1 : wLongSq ψ g ≤ ∑ x : Site4D M, ∑ μ : Fin 4,
      (2 * (ψ x * g (x, μ) ^ 2) + 2 * (ψ x * g ((stepEquiv μ).symm x, μ) ^ 2)) := by
    unfold wLongSq
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [backDiff_apply]
    nlinarith [mul_nonneg (hψ x) (sq_nonneg (g (x, μ) + g ((stepEquiv μ).symm x, μ)))]
  have h2 : ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g ((stepEquiv μ).symm x, μ) ^ 2 =
      ∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * g (x, μ) ^ 2 :=
    sum_weight_back_eq ψ (fun x μ ↦ g (x, μ) ^ 2)
  have h3 : ∑ x : Site4D M, ∑ μ : Fin 4,
      (2 * (ψ x * g (x, μ) ^ 2) + 2 * (ψ x * g ((stepEquiv μ).symm x, μ) ^ 2)) =
      2 * (∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g (x, μ) ^ 2) +
        2 * (∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g ((stepEquiv μ).symm x, μ) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h4 : wNormSq ψ g = ∑ x : Site4D M, ∑ μ : Fin 4, ψ x * g (x, μ) ^ 2 := by
    unfold wNormSq
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  have h5 : wNormEnd ψ g = ∑ x : Site4D M, ∑ μ : Fin 4, ψ (stepEquiv μ x) * g (x, μ) ^ 2 :=
    rfl
  rw [h3, h2, ← h4, ← h5] at h1
  exact h1

/-- **THE PULL THROUGH THE LEVELS OVER A SET OF BLOCKS.** For a weight of the coarsest lattice
    with no negative value: at every level `i ≤ J`,

      `4^i wNormSq (ψ i) (h i) ≤ 9 wNormSq (ψ 0) (h 0) + (17/2) wNormEnd (ψ 0) (h 0)`. -/
theorem weighted_pull_level_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ)
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (ψ : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ)
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1)))
    (hψ : ∀ i, i < J → ∀ x : Site4D (scaleBox4D (i + 1) Nc), ψ (i + 1) x =
      ψ i (fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) x))
    (hψ0 : ∀ x : Site4D (scaleBox4D 0 Nc), 0 ≤ ψ 0 x) :
    ∀ i, i ≤ J → (4 : ℝ) ^ i * wNormSq (ψ i) (h i) ≤
      9 * wNormSq (ψ 0) (h 0) + 17 / 2 * wNormEnd (ψ 0) (h 0) := by
  intro i hi
  obtain ⟨_, e1, _, _⟩ := weighted_pull_level_law Nc J h ψ h0 hpull hψ i hi
  have hW := wNormSq_nonneg (ψ 0) hψ0 (h 0)
  have hE := wNormEnd_nonneg (ψ 0) hψ0 (h 0)
  have hD := wLongSq_nonneg (ψ 0) hψ0 (h 0)
  have hDle := wLongSq_le (ψ 0) hψ0 (h 0)
  have hB := wNormEnd_eq (ψ 0) (h 0)
  have hs0 : (0 : ℝ) ≤ (17 / 18 : ℝ) ^ i := by positivity
  have ht0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
  have ht1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have p1 := mul_nonneg hD hs0
  have p2 := mul_nonneg hW (sub_nonneg.mpr ht1)
  have p3 := mul_nonneg hE ht0
  have hB' : wFlux (ψ 0) (h 0) = wNormEnd (ψ 0) (h 0) - wNormSq (ψ 0) (h 0) := by linarith
  rw [e1, hB']
  nlinarith [p1, p2, p3, hDle, hW, hE, hD]

end

end Aperanton.ExactLawOfThePullInWeightedNorms4D
