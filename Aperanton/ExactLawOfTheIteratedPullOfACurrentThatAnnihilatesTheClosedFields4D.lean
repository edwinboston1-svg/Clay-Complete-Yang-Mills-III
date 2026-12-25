/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
import Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
import Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
/-!
# The exact law of the pull through J levels of a current that annihilates the closed fields

Namespace `Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`IsPull`, `ClosedNull`, `linkPair`, `exists_isPull`, `closedNull_of_isPull` of root 2499;
`linkPair_latticeGrad_of_closedNull` of root 2524; `stapAvg` of root 2477; `rowR`, `rowT`,
`rowB`, `stepEquiv`, `siteGrad`, `sum_cube_split`, `centredReading` of root 1544; `rowCoef`,
`cell_quadratic`, `sum_rowCoef_corner`, `centredAdjR`, `centredAdjR_block`, `centredReadR`,
`centred_duality`, `centredReading_re`, `sum_fine_links_eq` of root 1545;
`stapledReadingField_sub_centreGradient`, `stapledReadingField_siteGrad_cornerLift` of
root 2306; `stapledReading_eq_linStapledAvg`, `oneByOneField`, `reEntry` of root 2482;
`blockSiteEquiv`, `stepTorus_blockSite_false` of root 1347; `blockSiteEquiv_step` of
root 1516; `linkNormSq` of root 2417; `scaleBox4D` of root 491.

## What it proves

1. `backDiff g x μ = g (x, μ) - g (x - e_μ, μ)` and `longSq g`, the sum over the sites and the
   directions of the squares of these differences; `longSq_le` (`longSq g ≤ 4 |g|²`),
   `sum_mul_backDiff`.
2. `rowDot D b ν`, the row of a cell on a vector; `sum_rowDot`, `sum_rowDot_sq`, `cell_norm`
   (the squared norm of a cell, for differences with the sum zero) and `cell_differences`:
   THE SQUARED DIFFERENCES OF A CELL are `17/72` of the squares of the differences.
3. `stapAvg_real_eq`, `pull_eq_centredAdjR`, `pull_block`: THE PULL OF A REAL CURRENT THAT
   ANNIHILATES THE CLOSED FIELDS IS THE ADJOINT OF THE CENTRED READING: at the link of the
   direction `ν` at the corner `b` of the block of `y` it is
   `h (y, ν) / 8 + rowDot (backDiff h y) b ν`. `sum_backDiff_eq_zero`: such a current has no
   divergence.
4. `linkNormSq_pull_eq`, `longSq_pull_eq`: ONE PULL, for every pair of lattices, one the
   double of the other:

       |P h|² = |h|² / 4 + longSq h / 18,      longSq (P h) = (17/72) longSq h.

5. `PullChain J Nc h n d` (the chain of the pulls through `J` levels, with the squared norm
   `n` and the squared differences `d` of the last pull), `exists_pullChain`, and
   `pullChain_law`: THE EXACT LAW OF THE PULL THROUGH `J` LEVELS:

       4^J n = |h|² + 4 longSq h (1 - (17/18)^J),      d = (17/72)^J longSq h.

   `pullChain_norm_le_long` (`4^J n ≤ |h|² + 4 longSq h`), `pullChain_norm_le`
   (`n ≤ 17 · 4^(-J) |h|²`), `pullChain_long_le` (`d ≤ 4 (17/72)^J |h|²`).

## The row

Root 1545 holds the quadratic form of a cell (`cell_quadratic`) and the bound `17/36` of the
adjoint of the centred reading; root 2482 turns it into the contraction of the stapled average
modulo gradients, and root 2524 into `|P h|² ≤ (17/36) |h|²` for a current that annihilates
the closed fields, so that the pull through `J` levels was bounded by `(17/36)^J`. Here the
pull of such a current is identified with the adjoint of the centred reading, the form of a
cell is read on a current with no divergence, where its last term vanishes, and a second form
of the cell is computed: the differences of the pulled current along its own directions. The
two forms close: the squared norm of the next pull reads the squared norm and the squared
differences, and the squared differences of the next pull read the squared differences alone.
So the law of every depth is exact, and the pull through `J` levels contracts like `4^(-J)`,
the rate of the profiles of one coordinate (root 2547), up to the factor 17. A search by name
over the library finds neither constant `17/72` nor a statement on the differences of a
pulled current.

## The constants at the values the hypotheses force

`4^J n / |h|²` is at most `17 - 16 (17/18)^J`: `17/9` at `J = 1` (the bound `17/36` of
root 2524 is attained), `2.7284` at `J = 2`, `9.8123` at `J = 14`, with the limit `17`; the
bound on file is `(17/9)^J`: `7354` at `J = 14`. The sum over all depths of the squared norms
of the pulls is at most `1.7212 |h|²` (`68/3 - 16 · 72/55`; with `(17/36)^J`: `36/19 = 1.8947`).

## The controls

A desk experiment in floating point (`desk_1225/pull_transfer.cjs`): the pull through `m`
levels as a transfer operator on trigonometric polynomials of matrices, iterated to `m = 14`
on a grid of `8^4` momenta; the largest value of `4^m |P^m h|² / |h|²` over the currents with
no divergence agrees with `17 - 16 (17/18)^m` to `5 · 10⁻⁶` at every `m`
(`desk_1225/pull_law_check.out`), and is taken at the momentum `(π, π, 0, 0)`. On all
currents the same quantity grows like `4^m` (`7.36 · 4^m` at `m = 14`): the hypothesis that the
current annihilates the closed fields is used. At `J = 0` the law reads `n = |h|²`,
`d = longSq h`.

## The field it works towards

The convergence of the forms of the tower as the depth grows and the decay of their kernels at
a rate free of the depth (the members of the classical clause of the class of a level,
`wall2_1221/PLAN.md` sections 24.61 to 24.65): in the dual, the form of `J + 1` block steps is
`1 / a_J` plus the form of `J` block steps read on the pulled current, so every term added at
the depth `m` is read on a pull through `m` levels. They are read by the chart modulus of the
weight of every level (parts (d1), (d2) of the rung theorem, the plan of the seven statements,
section 3), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D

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

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)

/-! ## Section 1. The differences of a real link field along its own directions -/

local notation "cornerSite" => Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv

/-- The difference of the component `μ` of a real link field between a site and the site one
    step back along `μ`. -/
def backDiff {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) (x : Site4D M)
    (μ : Fin 4) : ℝ :=
  g (x, μ) - g ((stepEquiv μ).symm x, μ)

theorem backDiff_apply {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) (x : Site4D M)
    (μ : Fin 4) : backDiff g x μ = g (x, μ) - g ((stepEquiv μ).symm x, μ) := rfl

/-- THE SUM OF THE SQUARED DIFFERENCES of every component of a real link field along its own
    direction. -/
def longSq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) : ℝ :=
  ∑ x : Site4D M, ∑ μ : Fin 4, backDiff g x μ ^ 2

theorem longSq_nonneg {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    0 ≤ longSq g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared norm of a real link field as a sum over the sites and the directions. -/
theorem linkNormSq_real {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    linkNormSq g = ∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) ^ 2 := by
  unfold linkNormSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- A sum over the sites of a function of the site one step back along the direction is the
    sum of the function. -/
theorem sum_back_eq {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (f : Site4D M → Fin 4 → ℝ) :
    ∑ x : Site4D M, ∑ μ : Fin 4, f ((stepEquiv μ).symm x) μ =
      ∑ x : Site4D M, ∑ μ : Fin 4, f x μ :=
  calc ∑ x : Site4D M, ∑ μ : Fin 4, f ((stepEquiv μ).symm x) μ
      = ∑ μ : Fin 4, ∑ x : Site4D M, f ((stepEquiv μ).symm x) μ := Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ x : Site4D M, f x μ :=
        Finset.sum_congr rfl fun μ _ ↦
          Equiv.sum_comp (stepEquiv (M := M) μ).symm (fun x : Site4D M ↦ f x μ)
    _ = ∑ x : Site4D M, ∑ μ : Fin 4, f x μ := Finset.sum_comm

/-- `longSq g ≤ 4 |g|²`. -/
theorem longSq_le {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    longSq g ≤ 4 * linkNormSq g := by
  have h1 : longSq g ≤ ∑ x : Site4D M, ∑ μ : Fin 4,
      (2 * g (x, μ) ^ 2 + 2 * g ((stepEquiv μ).symm x, μ) ^ 2) := by
    unfold longSq
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun μ _ ↦ ?_
    rw [backDiff_apply]
    nlinarith [sq_nonneg (g (x, μ) + g ((stepEquiv μ).symm x, μ))]
  have h2 : ∑ x : Site4D M, ∑ μ : Fin 4, g ((stepEquiv μ).symm x, μ) ^ 2 =
      ∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) ^ 2 :=
    sum_back_eq (fun x μ ↦ g (x, μ) ^ 2)
  have h3 : ∑ x : Site4D M, ∑ μ : Fin 4,
      (2 * g (x, μ) ^ 2 + 2 * g ((stepEquiv μ).symm x, μ) ^ 2) =
      2 * (∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) ^ 2) +
        2 * ∑ x : Site4D M, ∑ μ : Fin 4, g ((stepEquiv μ).symm x, μ) ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h3, h2] at h1
  rw [linkNormSq_real]
  linarith

/-- The pairing of a component with its difference: half the squared differences. -/
theorem sum_mul_backDiff {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (g : Link4D M → ℝ) :
    ∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) * backDiff g x μ = longSq g / 2 := by
  have h2 : ∑ x : Site4D M, ∑ μ : Fin 4, g ((stepEquiv μ).symm x, μ) ^ 2 =
      ∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) ^ 2 :=
    sum_back_eq (fun x μ ↦ g (x, μ) ^ 2)
  have h3 : ∀ (x : Site4D M) (μ : Fin 4), g (x, μ) * backDiff g x μ =
      backDiff g x μ ^ 2 / 2 +
        (g (x, μ) ^ 2 / 2 - g ((stepEquiv μ).symm x, μ) ^ 2 / 2) := fun x μ ↦ by
    rw [backDiff_apply]
    ring
  have h4 : ∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) * backDiff g x μ =
      (∑ x : Site4D M, ∑ μ : Fin 4, backDiff g x μ ^ 2) / 2 +
        ((∑ x : Site4D M, ∑ μ : Fin 4, g (x, μ) ^ 2) / 2 -
          (∑ x : Site4D M, ∑ μ : Fin 4, g ((stepEquiv μ).symm x, μ) ^ 2) / 2) := by
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ h3 x μ]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [h4, h2]
  unfold longSq
  ring

/-! ## Section 2. The rows of a cell on a vector -/

/-- The rows of a cell vanish at the links whose corner holds the direction of the link. -/
theorem rowCoef_of_true (μ : Fin 4) (b : Cube 4) (ν : Fin 4) (hb : b ν = true) :
    rowCoef μ b ν = 0 := by
  have h : rowR μ b ν = 0 := by
    unfold rowR rowT rowB
    simp [hb]
  unfold rowCoef
  rw [h]
  norm_num

/-- THE ROW OF A CELL ON A VECTOR: the part of the pull at the link of the direction `ν` at
    the corner `b` that reads the differences `D`. -/
def rowDot (D : Fin 4 → ℝ) (b : Cube 4) (ν : Fin 4) : ℝ := ∑ μ : Fin 4, rowCoef μ b ν * D μ

theorem rowDot_of_true (D : Fin 4 → ℝ) (b : Cube 4) (ν : Fin 4) (hb : b ν = true) :
    rowDot D b ν = 0 := by
  unfold rowDot
  exact Finset.sum_eq_zero fun μ _ ↦ by rw [rowCoef_of_true μ b ν hb, zero_mul]

/-- The sum of the row over the sixteen corners. -/
theorem sum_rowDot (D : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ b : Cube 4, rowDot D b ν = -(D ν / 2) := by
  unfold rowDot
  rw [Finset.sum_comm]
  have h : ∀ μ : Fin 4, ∑ b : Cube 4, rowCoef μ b ν * D μ =
      (if ν = μ then -(1 / 2) else 0) * D μ := fun μ ↦ by
    rw [← Finset.sum_mul, sum_rowCoef_corner]
  rw [Finset.sum_congr rfl fun μ _ ↦ h μ]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The sum of the squares of the row over the 64 links of a cell. -/
theorem sum_rowDot_sq (D : Fin 4 → ℝ) :
    ∑ p : Cube 4 × Fin 4, rowDot D p.1 p.2 ^ 2 =
      17 / 144 * ∑ μ : Fin 4, D μ ^ 2 - 25 / 1152 * (∑ μ : Fin 4, D μ) ^ 2 := by
  have h := cell_quadratic (fun _ ↦ 0) D
  simpa [rowDot] using h

/-- THE SQUARED NORM OF A CELL, for differences with the sum zero. -/
theorem cell_norm (a D : Fin 4 → ℝ) (hD : ∑ μ : Fin 4, D μ = 0) :
    ∑ p : Cube 4 × Fin 4, (a p.2 / 8 + rowDot D p.1 p.2) ^ 2 =
      1 / 4 * ∑ ν : Fin 4, a ν ^ 2 - 1 / 8 * ∑ μ : Fin 4, a μ * D μ +
        17 / 144 * ∑ μ : Fin 4, D μ ^ 2 := by
  have h := cell_quadratic a D
  rw [hD] at h
  simp only [rowDot]
  rw [h]
  ring

/-- The number of the corners without a direction. -/
theorem card_wires (ν : Fin 4) :
    ((Finset.univ : Finset (Cube 4)).filter fun η ↦ η ν = false).card = 8 := by
  revert ν
  decide +kernel

/-- A sum over the corners without `ν` of a function that vanishes at the corners with `ν`
    is the sum over the sixteen corners. -/
theorem sum_wires_of_vanish (ν : Fin 4) (f : Cube 4 → ℝ)
    (hf : ∀ b : Cube 4, b ν = true → f b = 0) :
    ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false), f η =
      ∑ b : Cube 4, f b := by
  rw [sum_cube_split ν f]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [hf (Function.update η ν true) (Function.update_self ν true η), add_zero]

/-- THE SQUARED DIFFERENCES OF A CELL ALONG ONE DIRECTION: twice the squares of the row. -/
theorem cell_differences_dir (D : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ b : Cube 4,
        (if b ν = true then rowDot D (Function.update b ν false) ν ^ 2
          else (D ν / 8 + rowDot D b ν) ^ 2) =
      2 * ∑ b : Cube 4, rowDot D b ν ^ 2 := by
  have hsplit := sum_cube_split ν (fun b : Cube 4 ↦
    if b ν = true then rowDot D (Function.update b ν false) ν ^ 2
      else (D ν / 8 + rowDot D b ν) ^ 2)
  have h1 : ∀ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false),
      ((if η ν = true then rowDot D (Function.update η ν false) ν ^ 2
          else (D ν / 8 + rowDot D η ν) ^ 2) +
        (if Function.update η ν true ν = true
          then rowDot D (Function.update (Function.update η ν true) ν false) ν ^ 2
          else (D ν / 8 + rowDot D (Function.update η ν true) ν) ^ 2)) =
      2 * rowDot D η ν ^ 2 + D ν / 4 * rowDot D η ν + D ν ^ 2 / 64 := by
    intro η hη
    have hf : η ν = false := (Finset.mem_filter.mp hη).2
    have hnt : ¬ (η ν = true) := by rw [hf]; exact Bool.false_ne_true
    have e1 : Function.update (Function.update η ν true) ν false = η := by
      rw [Function.update_idem, ← hf, Function.update_eq_self]
    have e2 : Function.update η ν true ν = true := Function.update_self ν true η
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnt), ite_eq_left_of_eq_true _ _ (eq_true e2),
      e1]
    ring
  have hS2 : ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false),
      rowDot D η ν ^ 2 = ∑ b : Cube 4, rowDot D b ν ^ 2 :=
    sum_wires_of_vanish ν (fun b ↦ rowDot D b ν ^ 2) fun b hb ↦ by
      rw [rowDot_of_true D b ν hb]
      norm_num
  have hS1 : ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false),
      rowDot D η ν = -(D ν / 2) := by
    rw [sum_wires_of_vanish ν (fun b ↦ rowDot D b ν) fun b hb ↦ rowDot_of_true D b ν hb]
    exact sum_rowDot D ν
  have hS0 : ∑ _η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η ν = false),
      D ν ^ 2 / 64 = D ν ^ 2 / 8 := by
    rw [Finset.sum_const, card_wires, nsmul_eq_mul]
    push_cast
    ring
  rw [hsplit, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hS2, hS1, hS0]
  ring

/-- **THE SQUARED DIFFERENCES OF A CELL,** for differences with the sum zero: `17/72` of the
    squares of the differences. -/
theorem cell_differences (D : Fin 4 → ℝ) (hD : ∑ μ : Fin 4, D μ = 0) :
    ∑ ν : Fin 4, ∑ b : Cube 4,
        (if b ν = true then rowDot D (Function.update b ν false) ν ^ 2
          else (D ν / 8 + rowDot D b ν) ^ 2) =
      17 / 72 * ∑ μ : Fin 4, D μ ^ 2 := by
  have h := sum_rowDot_sq D
  rw [Fintype.sum_prod_type, hD] at h
  rw [Finset.sum_congr rfl fun ν _ ↦ cell_differences_dir D ν, ← Finset.mul_sum,
    Finset.sum_comm, h]
  ring

/-! ## Section 3. The pull of a current that annihilates the closed fields is the adjoint of
the centred reading -/

/-- The stapled average of a real link field of the lattice with doubled sides is its centred
    reading less the gradient of a function of the sites. -/
theorem stapAvg_real_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (ρ : Link4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∃ φ : Site4D N → ℝ, ∀ (y : Site4D N) (μ : Fin 4),
      stapAvg (Nc := N) ρ (y, μ) = centredReadR ρ y μ - latticeGrad4D φ (y, μ) := by
  obtain ⟨g, hg⟩ : ∃ g : Torus4D N → Matrix (Fin 1) (Fin 1) ℂ,
      stapledReadingField (oneByOneField ρ) - siteGrad g =
        fun e : LinkTorus4D N ↦ centredReading (oneByOneField ρ) e.1 e.2 := by
    have h := stapledReadingField_sub_centreGradient (N := N) (oneByOneField ρ)
    rw [stapledReadingField_siteGrad_cornerLift] at h
    exact ⟨_, h⟩
  refine ⟨fun y ↦ (g y 0 0).re, ?_⟩
  intro y μ
  have h1 : stapledReading (oneByOneField ρ) y μ - (g y - g (stepTorus y μ)) =
      centredReading (oneByOneField ρ) y μ := congrFun hg (y, μ)
  have h2 : (stapledReading (oneByOneField ρ) y μ 0 0).re -
      ((g y 0 0).re - (g (stepTorus y μ) 0 0).re) =
      (centredReading (oneByOneField ρ) y μ 0 0).re := by
    rw [← h1]
    simp only [Matrix.sub_apply, Complex.sub_re]
  have h3 : (centredReading (oneByOneField ρ) y μ 0 0).re = centredReadR ρ y μ := by
    have e0 : (fun e : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ (oneByOneField ρ e 0 0).re) = ρ :=
      funext fun e ↦ reEntry_oneByOneField ρ e
    exact (centredReading_re (oneByOneField ρ) y μ 0 0).trans
      (congrArg (fun x ↦ centredReadR x y μ) e0)
  have h4 : stapAvg (Nc := N) ρ (y, μ) = (stapledReading (oneByOneField ρ) y μ 0 0).re := by
    have e1 : (fun e : Link4D (fun μ ↦ 2 * N μ) ↦ reEntry (oneByOneField ρ e)) = ρ :=
      funext fun e ↦ reEntry_oneByOneField ρ e
    have e2 := linStapledAvg_map_lin reEntry (Nc := N) (oneByOneField ρ) (y, μ)
    rw [e1] at e2
    rw [stapledReading_eq_linStapledAvg (oneByOneField ρ) y μ]
    exact e2
  rw [h4]
  change _ = centredReadR ρ y μ - ((g (shiftSite4D y μ) 0 0).re - (g y 0 0).re)
  rw [← h3, ← h2, stepTorus_eq_shiftSite4D]
  ring

/-- **THE PULL OF A CURRENT THAT ANNIHILATES THE CLOSED FIELDS IS THE ADJOINT OF THE CENTRED
    READING,** on a lattice and the lattice with doubled sides. -/
theorem pull_eq_centredAdjR {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (e : Link4D (fun μ ↦ 2 * N μ)) :
    h' e = centredAdjR (fun y μ ↦ h (y, μ)) e := by
  classical
  obtain ⟨ρ, hρe, hρne⟩ : ∃ ρ : Link4D (fun μ ↦ 2 * N μ) → ℝ,
      ρ e = 1 ∧ ∀ b, b ≠ e → ρ b = 0 :=
    ⟨fun b ↦ if b = e then 1 else 0, by simp, fun b hb ↦ by simp [hb]⟩
  obtain ⟨φ, hφ⟩ := stapAvg_real_eq ρ
  have hL : linkPair h' ρ = h' e := by
    unfold linkPair
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single e]
    · simp [hρe]
    · intro b _ hb
      simp [hρne b hb]
    · intro he
      exact absurd (Finset.mem_univ e) he
  have h0 : linkPair h (latticeGrad4D φ) = 0 := linkPair_latticeGrad_of_closedNull hcl φ
  have hR : linkPair h (stapAvg (Nc := N) ρ) =
      (∑ y : Site4D N, ∑ μ : Fin 4, centredReadR ρ y μ * h (y, μ)) -
        linkPair h (latticeGrad4D φ) := by
    unfold linkPair
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hφ y μ]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hS : ∑ e' : LinkTorus4D (fun μ ↦ 2 * N μ),
      ρ e' * centredAdjR (fun y μ ↦ h (y, μ)) e' = centredAdjR (fun y μ ↦ h (y, μ)) e := by
    rw [Finset.sum_eq_single e]
    · simp [hρe]
    · intro b _ hb
      simp [hρne b hb]
    · intro he
      exact absurd (Finset.mem_univ e) he
  calc h' e = linkPair h' ρ := hL.symm
    _ = linkPair h (stapAvg (Nc := N) ρ) := hpull ρ
    _ = ∑ y : Site4D N, ∑ μ : Fin 4, centredReadR ρ y μ * h (y, μ) := by
        rw [hR, h0, sub_zero]
    _ = ∑ e' : LinkTorus4D (fun μ ↦ 2 * N μ),
          ρ e' * centredAdjR (fun y μ ↦ h (y, μ)) e' := centred_duality ρ (fun y μ ↦ h (y, μ))
    _ = centredAdjR (fun y μ ↦ h (y, μ)) e := hS

/-- THE PULL AT A LINK OF A CELL: an eighth of the current of the block plus the row of the
    cell on the differences of the current. -/
theorem pull_block {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (y : Site4D N) (b : Cube 4) (ν : Fin 4) :
    h' (cornerSite (y, b), ν) = h (y, ν) / 8 + rowDot (backDiff h y) b ν := by
  rw [pull_eq_centredAdjR hcl hpull, centredAdjR_block]
  rfl

/-- A current that annihilates the closed fields has no divergence: the differences of its
    components along their own directions sum to zero at every site. -/
theorem sum_backDiff_eq_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h : Link4D N → ℝ}
    (hcl : ClosedNull h) (y : Site4D N) : ∑ μ : Fin 4, backDiff h y μ = 0 := by
  classical
  obtain ⟨δ, hδy, hδne⟩ : ∃ δ : Site4D N → ℝ, δ y = 1 ∧ ∀ x, x ≠ y → δ x = 0 :=
    ⟨fun x ↦ if x = y then 1 else 0, by simp, fun x hx ↦ by simp [hx]⟩
  have h0 : linkPair h (latticeGrad4D δ) = 0 := linkPair_latticeGrad_of_closedNull hcl δ
  have hA : ∀ μ : Fin 4, ∑ x : Site4D N, h (x, μ) * δ (shiftSite4D x μ) =
      h ((stepEquiv μ).symm y, μ) := by
    intro μ
    have e1 := Equiv.sum_comp (stepEquiv (M := N) μ).symm
      (fun x : Site4D N ↦ h (x, μ) * δ (shiftSite4D x μ))
    have e2 : ∀ x : Site4D N, shiftSite4D ((stepEquiv (M := N) μ).symm x) μ = x := fun x ↦
      (stepEquiv (M := N) μ).apply_symm_apply x
    rw [← e1]
    simp only [e2]
    rw [Finset.sum_eq_single y]
    · rw [hδy, mul_one]
    · intro b _ hb
      rw [hδne b hb, mul_zero]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  have hB : ∀ μ : Fin 4, ∑ x : Site4D N, h (x, μ) * δ x = h (y, μ) := by
    intro μ
    rw [Finset.sum_eq_single y]
    · rw [hδy, mul_one]
    · intro b _ hb
      rw [hδne b hb, mul_zero]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  have hC : linkPair h (latticeGrad4D δ) =
      ∑ μ : Fin 4, (h ((stepEquiv μ).symm y, μ) - h (y, μ)) := by
    unfold linkPair
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← hA μ, ← hB μ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [latticeGrad4D]
    ring
  have hE : ∑ μ : Fin 4, backDiff h y μ =
      -∑ μ : Fin 4, (h ((stepEquiv μ).symm y, μ) - h (y, μ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [backDiff_apply]
    ring
  rw [hE, ← hC, h0, neg_zero]

/-! ## Section 4. One pull: the squared norm and the squared differences -/

/-- **THE SQUARED NORM OF THE PULL,** on a lattice and the lattice with doubled sides. -/
theorem linkNormSq_pull_eq_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') : linkNormSq h' = linkNormSq h / 4 + longSq h / 18 := by
  have h1 : linkNormSq h' = ∑ y : Site4D N, ∑ p : Cube 4 × Fin 4,
      (h (y, p.2) / 8 + rowDot (backDiff h y) p.1 p.2) ^ 2 :=
    calc linkNormSq h' = ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), h' e ^ 2 := by
          unfold linkNormSq
          exact Finset.sum_congr rfl fun e _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4, h' (cornerSite (y, p.1), p.2) ^ 2 :=
          sum_fine_links_eq (fun e ↦ h' e ^ 2)
      _ = ∑ y : Site4D N, ∑ p : Cube 4 × Fin 4,
            (h (y, p.2) / 8 + rowDot (backDiff h y) p.1 p.2) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun p _ ↦ by
            rw [pull_block hcl hpull]
  have h2 : ∀ y : Site4D N, ∑ p : Cube 4 × Fin 4,
      (h (y, p.2) / 8 + rowDot (backDiff h y) p.1 p.2) ^ 2 =
      1 / 4 * ∑ ν : Fin 4, h (y, ν) ^ 2 - 1 / 8 * ∑ μ : Fin 4, h (y, μ) * backDiff h y μ +
        17 / 144 * ∑ μ : Fin 4, backDiff h y μ ^ 2 :=
    fun y ↦ cell_norm (fun ν ↦ h (y, ν)) (backDiff h y) (sum_backDiff_eq_zero hcl y)
  have h3 : ∑ y : Site4D N, ∑ μ : Fin 4, h (y, μ) * backDiff h y μ = longSq h / 2 :=
    sum_mul_backDiff h
  have h4 : ∑ y : Site4D N, ∑ μ : Fin 4, backDiff h y μ ^ 2 = longSq h := rfl
  rw [h1, Finset.sum_congr rfl fun y _ ↦ h2 y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← linkNormSq_real h, h3, h4]
  ring

/-- The site one step back from a site of a cell whose corner holds the direction. -/
theorem back_cellSite_of_true {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (y : Site4D N) (b : Cube 4) (ν : Fin 4) (hb : b ν = true) :
    (stepEquiv ν).symm (cornerSite (y, b)) = cornerSite (y, Function.update b ν false) := by
  rw [Equiv.symm_apply_eq]
  have h := stepTorus_blockSite_false y (Function.update b ν false) ν
    (Function.update_self ν false b)
  rw [Function.update_idem, ← hb, Function.update_eq_self] at h
  exact h.symm

/-- The site one step back from a site of a cell whose corner does not hold the direction:
    the site of the cell one step back with the direction added to the corner. -/
theorem back_cellSite_of_false {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    (y : Site4D N) (b : Cube 4) (ν : Fin 4) (hb : b ν = false) :
    (stepEquiv ν).symm (cornerSite (y, b)) =
      cornerSite ((stepEquiv ν).symm y, Function.update b ν true) := by
  rw [Equiv.symm_apply_eq]
  have h1 := stepTorus_blockSite_false ((stepEquiv (M := N) ν).symm y) b ν hb
  have h2 := blockSiteEquiv_step ((stepEquiv (M := N) ν).symm y) b ν
  have h3 : stepTorus ((stepEquiv (M := N) ν).symm y) ν = y :=
    (stepEquiv (M := N) ν).apply_symm_apply y
  rw [h3, h1] at h2
  exact h2

/-- The squared difference of the pull at a site of a cell. -/
theorem backDiff_pull_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') (y : Site4D N) (b : Cube 4) (ν : Fin 4) :
    backDiff h' (cornerSite (y, b)) ν ^ 2 =
      if b ν = true then rowDot (backDiff h y) (Function.update b ν false) ν ^ 2
        else (backDiff h y ν / 8 + rowDot (backDiff h y) b ν) ^ 2 := by
  by_cases hb : b ν = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), backDiff_apply h' (cornerSite (y, b)) ν,
      back_cellSite_of_true y b ν hb, pull_block hcl hpull, pull_block hcl hpull,
      rowDot_of_true (backDiff h y) b ν hb]
    ring
  · have hb' : b ν = false := Bool.eq_false_of_not_eq_true hb
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb), backDiff_apply h' (cornerSite (y, b)) ν,
      back_cellSite_of_false y b ν hb', pull_block hcl hpull, pull_block hcl hpull,
      rowDot_of_true (backDiff h ((stepEquiv ν).symm y)) (Function.update b ν true) ν
        (Function.update_self ν true b), backDiff_apply h y ν]
    ring

/-- **THE SQUARED DIFFERENCES OF THE PULL,** on a lattice and the lattice with doubled sides. -/
theorem longSq_pull_eq_dbl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]
    {h : Link4D N → ℝ} {h' : Link4D (fun μ ↦ 2 * N μ) → ℝ} (hcl : ClosedNull h)
    (hpull : IsPull h h') : longSq h' = 17 / 72 * longSq h := by
  have e := Equiv.sum_comp
    (Aperanton.BalabanBlockPropagatorCoercivity4D.blockSiteEquiv (N := N))
    (fun x : Torus4D (fun μ ↦ 2 * N μ) ↦ ∑ μ : Fin 4, backDiff h' x μ ^ 2)
  rw [Fintype.sum_prod_type] at e
  have h1 : longSq h' = ∑ y : Site4D N, ∑ ν : Fin 4, ∑ b : Cube 4,
      backDiff h' (cornerSite (y, b)) ν ^ 2 :=
    e.symm.trans (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm)
  have h2 : ∀ y : Site4D N, ∑ ν : Fin 4, ∑ b : Cube 4, backDiff h' (cornerSite (y, b)) ν ^ 2 =
      17 / 72 * ∑ μ : Fin 4, backDiff h y μ ^ 2 := by
    intro y
    rw [← cell_differences (backDiff h y) (sum_backDiff_eq_zero hcl y)]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦
      backDiff_pull_sq hcl hpull y b ν
  rw [h1, Finset.sum_congr rfl fun y _ ↦ h2 y, ← Finset.mul_sum]
  rfl

/-- **THE SQUARED NORM OF THE PULL OF A CURRENT THAT ANNIHILATES THE CLOSED FIELDS,** for every
    pair of lattices, one the double of the other: a quarter of the squared norm of the current
    plus an eighteenth of its squared differences. -/
theorem linkNormSq_pull_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hcl : ClosedNull h) (hpull : IsPull h h') :
    linkNormSq h' = linkNormSq h / 4 + longSq h / 18 := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact linkNormSq_pull_eq_dbl hcl hpull

/-- **THE SQUARED DIFFERENCES OF THE PULL:** `17/72` of the squared differences of the
    current. -/
theorem longSq_pull_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ}
    (hcl : ClosedNull h) (hpull : IsPull h h') : longSq h' = 17 / 72 * longSq h := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  exact longSq_pull_eq_dbl hcl hpull

/-! ## Section 5. The pull through J levels -/

/-- THE CHAIN OF THE PULLS of a real current through `J` levels: `n` is the squared norm and
    `d` the sum of the squared differences of the `J`-fold pull. -/
def PullChain : (J : ℕ) → ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
    (Link4D Nc → ℝ) → ℝ → ℝ → Prop
  | 0, _, _, h, n, d => n = linkNormSq h ∧ d = longSq h
  | J + 1, Nc, _, h, n, d =>
      ∃ h' : Link4D (scaleBox4D 1 Nc) → ℝ, IsPull h h' ∧ PullChain J (scaleBox4D 1 Nc) h' n d

theorem pullChain_zero (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → ℝ) (n d : ℝ) :
    PullChain 0 Nc h n d ↔ n = linkNormSq h ∧ d = longSq h := by
  simp only [PullChain]

theorem pullChain_succ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → ℝ)
    (n d : ℝ) :
    PullChain (J + 1) Nc h n d ↔
      ∃ h' : Link4D (scaleBox4D 1 Nc) → ℝ,
        IsPull h h' ∧ PullChain J (scaleBox4D 1 Nc) h' n d := by
  simp only [PullChain]

/-- Every real current has a chain of pulls of every depth. -/
theorem exists_pullChain : ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : Link4D Nc → ℝ), ∃ n d : ℝ, PullChain J Nc h n d
  | 0, _, _, h => ⟨linkNormSq h, longSq h, by rw [pullChain_zero]; exact ⟨rfl, rfl⟩⟩
  | J + 1, Nc, _, h => by
      obtain ⟨h', hpull⟩ := exists_isPull (Nf := scaleBox4D 1 Nc) h
      obtain ⟨n, d, hch⟩ := exists_pullChain J (scaleBox4D 1 Nc) h'
      exact ⟨n, d, by rw [pullChain_succ]; exact ⟨h', hpull, hch⟩⟩

/-- **THE EXACT LAW OF THE PULL THROUGH `J` LEVELS** of a real current `h` that annihilates the
    closed fields: with `n` the squared norm and `d` the squared differences of the `J`-fold
    pull,

      `4^J n = |h|² + 4 longSq h (1 - (17/18)^J)`,  `d = (17/72)^J longSq h`. -/
theorem pullChain_law : ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → ℝ)
    (n d : ℝ), ClosedNull h → PullChain J Nc h n d →
      (4 : ℝ) ^ J * n = linkNormSq h + 4 * longSq h * (1 - (17 / 18 : ℝ) ^ J) ∧
        d = (17 / 72 : ℝ) ^ J * longSq h
  | 0, _, _, h, n, d, _, hch => by
      rw [pullChain_zero] at hch
      obtain ⟨hn, hd⟩ := hch
      constructor
      · rw [hn]
        ring
      · rw [hd]
        ring
  | J + 1, Nc, _, h, n, d, hcl, hch => by
      rw [pullChain_succ] at hch
      obtain ⟨h', hpull, hch'⟩ := hch
      have hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
      have hcl' : ClosedNull h' := closedNull_of_isPull hNf hcl hpull
      obtain ⟨ih1, ih2⟩ := pullChain_law J (scaleBox4D 1 Nc) h' n d hcl' hch'
      have e1 := linkNormSq_pull_eq hNf hcl hpull
      have e2 := longSq_pull_eq hNf hcl hpull
      rw [e1, e2] at ih1
      rw [e2] at ih2
      constructor
      · linear_combination 4 * ih1
      · rw [ih2]
        ring

/-- **THE PULL THROUGH `J` LEVELS CONTRACTS LIKE `4^(-J)`:** `4^J n ≤ |h|² + 4 longSq h`. -/
theorem pullChain_norm_le_long {J : ℕ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {h : Link4D Nc → ℝ} {n d : ℝ} (hcl : ClosedNull h) (hch : PullChain J Nc h n d) :
    (4 : ℝ) ^ J * n ≤ linkNormSq h + 4 * longSq h := by
  obtain ⟨h1, _⟩ := pullChain_law J Nc h n d hcl hch
  have hD0 := longSq_nonneg h
  have ht0 : (0 : ℝ) ≤ (17 / 18 : ℝ) ^ J := by positivity
  rw [h1]
  nlinarith [mul_nonneg hD0 ht0]

/-- **THE SQUARED NORM OF THE PULL THROUGH `J` LEVELS IS AT MOST `17 · 4^(-J)` TIMES THE
    SQUARED NORM OF THE CURRENT.** -/
theorem pullChain_norm_le {J : ℕ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {h : Link4D Nc → ℝ} {n d : ℝ} (hcl : ClosedNull h) (hch : PullChain J Nc h n d) :
    n ≤ 17 * (1 / 4 : ℝ) ^ J * linkNormSq h := by
  have h2 := pullChain_norm_le_long hcl hch
  have hD := longSq_le h
  have e : (1 / 4 : ℝ) ^ J * (4 : ℝ) ^ J = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (4 : ℝ) ^ J * n ≤ 17 * linkNormSq h := by linarith
  calc n = (1 / 4 : ℝ) ^ J * ((4 : ℝ) ^ J * n) := by rw [← mul_assoc, e, one_mul]
    _ ≤ (1 / 4 : ℝ) ^ J * (17 * linkNormSq h) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 17 * (1 / 4 : ℝ) ^ J * linkNormSq h := by ring

/-- The squared differences of the pull through `J` levels are at most `(17/72)^J` times four
    times the squared norm of the current. -/
theorem pullChain_long_le {J : ℕ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {h : Link4D Nc → ℝ} {n d : ℝ} (hcl : ClosedNull h) (hch : PullChain J Nc h n d) :
    d ≤ 4 * (17 / 72 : ℝ) ^ J * linkNormSq h := by
  obtain ⟨_, h2⟩ := pullChain_law J Nc h n d hcl hch
  have hD := longSq_le h
  have ht0 : (0 : ℝ) ≤ (17 / 72 : ℝ) ^ J := by positivity
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left hD ht0]

end

end Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
