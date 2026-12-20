/-
  Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
  The reading of the centred stapled block map at the identity: the stapled reading of root
  1516 minus the difference of the readings of the two block centres. The sum over the 384
  transports of a cell is a sum over the 64 links of the cell with the counts `90, 22, 10, 6`
  (the sixteen corners) and `56, 16, 8` (the eight wires); the row of the centred transport has
  the squared norm `37 / 384`; the centred transport is bounded by the flat form with the
  constant `37 / 96`; `min 1 (min (a/8) (6/37)) ‖X‖² ≤ flat form of X + a Σ ‖reading‖²` on
  every periodic box of four dimensions with even sides; and on a gradient the centred reading
  is the coarse gradient of the mean of the function over the sixteen sites of a block.
-/
import Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

set_option linter.style.header false

/-!
# The centred stapled reading at the identity, its rows and the floor of its rung

## What it binds
Root 1516's reading of root 469's stapled block map at the identity (`stapledReading`,
`stapledTransport`, `transportTerm`, `pathCorner`, `flatPart`) on root 1347's flat form
`flatFeynmanForm`, its norm `linkL2NormSq`, its blocks of sixteen sites (`blockSiteEquiv`) and
its step `stepTorus`; root 1515's `flat_blockSum_perturbed_floor`. The map read is the centred
stapled map of roots 1535 and 1536: the coarse field of the stapled kernel is transformed by
the block centre of every cell, and the linear part of the block centre of the cell of `y` at
the identity is the mean over the sixteen corners `η` and the 24 orders `σ` of the sum of the
field along the transport from the doubled site of `y` to `η`.

## The statements it supplies
The order of work of 2026-12-19 on the stapled Wilson step asks, in its first two proofs, for
the rows of the centred map as the derivative of the sums over the paths, for the gradient
identity of the centred map, and for the coercivity of the changed reading. This module holds:
the hypothesis `hτ` of root 1515's `flat_blockSum_perturbed_floor` for the centred map, with
the number `C = 74 / 3` in the normalisation of that root (`sum_centredTransport_le`), and
with it the lower bound of the rung `H₀ + a P₀† P₀` uniform in the box for the centred map
(`flat_centred_floor`); the rows (`sum_paths_eq_sum_cells`, `cellCount_univ`,
`cellCount_face`, `centredTransport_eq_rows`); and the gradient identity
(`centredReading_siteGrad`).

## What it proves
* `CR1` (`before`, `meet`, `pathCorner_eq_meet`, `weight`, `beforeW`, `card_before`). The
  corner a path has reached when it steps along the direction `ν` is the meet of its end with
  the directions before `ν` in its order; the number of the 24 orders in which exactly the
  directions of `P` come before `ν` is `|P|! (3 - |P|)!`.
* `CR2` (`etaCount`, `cellCount`, `sum_paths_eq_sum_cells`). THE SUM OVER THE PATHS IS A SUM
  OVER THE LINKS OF THE CELL: for every function `F` of a corner and a direction with values
  in an additive commutative monoid and every set `S` of corners,
  `Σ_{η ∈ S} Σ_σ Σ_k [η (σ k)] F (pathCorner η σ k) (σ k) = Σ_b Σ_ν cellCount S b ν • F b ν`.
* `CR3` (`rowB`, `rowT`, `cellCount_univ`, `cellCount_face`, `rowR`, `sum_rowR_sq`). The
  counts: over the sixteen corners `90, 22, 10, 6` for a link at a corner of `0, 1, 2, 3`
  directions; over the eight wires of `μ`: `56, 16, 8` for a link and a corner without `μ`;
  the row of the centred transport in units of `1 / 384` is twice the second minus the first,
  and the sum of its squares is `14208 = 37 · 384`.
* `CR4` (`cellDiff`, `sum_transportTerm_eq`, `centreTransport`, `centredTransport`,
  `centredReading`, `centredReading_eq`, `centredTransport_eq_rows`). The difference of the
  readings of the two block centres, the centred transport and the centred reading; THE ROW:
  `centredTransport X y μ = Σ_b Σ_ν (rowR μ b ν / 384) • cellDiff X y μ b ν`.
* `CR5` (`frobNormSqC_sum_smul_le`, `sum_rowR_div_sq`). The squared norm of a real combination
  of matrices is at most the sum of the squares of the coefficients times the sum of the
  squared norms; the squared norm of the row is `37 / 384`.
* `CR6` (`stepEquiv`, `sum_block_le`, `sum_cellDiff_le`, `sum_centredTransport_dir_le`,
  `sum_centredTransport_le`). For every set of corners the squared differences of the field of
  the direction `ν` over two steps along `μ`, summed over the blocks, are at most four times
  the part of the flat form of `ν` stepped along `μ`; THE CENTRED TRANSPORT IS BOUNDED BY THE
  FLAT FORM: `Σ_{y, μ} ‖centredTransport X y μ‖² ≤ (37 / 96) · flatFeynmanForm X`.
* `CR7` (`flat_centred_floor`). THE FLOOR OF THE CENTRED RUNG, UNIFORM IN THE BOX: for `a ≥ 0`:
  `min 1 (min (a/8) (6/37)) ‖X‖² ≤ flatFeynmanForm X + a Σ_{y, μ} ‖centredReading X y μ‖²`.
* `CR8` (`siteGrad`, `cornerN`, `cornerN_zero`, `cornerN_four`, `cornerN_succ`, `blockDiff`,
  `transportTerm_siteGrad`, `sum_transportTerm_siteGrad`, `sum_orders_siteGrad`,
  `sum_corners_siteGrad`, `sum_cube_split`, `sum_block_siteGrad`, `stapledReading_siteGrad`,
  `centreTransport_siteGrad`, `cellMean`, `centredReading_siteGrad`). On the gradient of a
  function `λ` of the fine sites the terms of a transport telescope; the stapled reading is
  `λ (2y) − λ (2 (y + e_μ))`; THE CENTRED READING OF A GRADIENT is the mean of `λ` over the
  sixteen sites of the block of `y` minus its mean over the block of `y + e_μ`.

## The argument
`CR2`: the step `k` of a path is indexed by its direction `ν = σ k`; the orders are sorted by
the corner of the directions before `ν`, and `card_before` counts them; the ends `η` are
sorted by their meet with that corner. `CR3` are finite checks in the kernel (no order is
enumerated in them beyond the 64 checks of `card_before`). `CR6`: the Cauchy–Schwarz
inequality of `CR5` on the 64 links of the cell, then two steps along `μ` through the middle
site, each sum of a nonnegative function over corners of all blocks being at most its sum over
the box. `CR7`: root 1515 with `τ = 8 · centredTransport`, `C = 64 · 37 / 96 = 74 / 3` and
the weight `a / 64`; `4 / C = 6 / 37`.

## From which hypotheses
`CR7`: `a ≥ 0`. The others: none beyond what each names.

## How it meets the other roots
Root 1516 holds the same floor for the stapled map with `1 / 256` in the place of `6 / 37`
(its transport bounded term by term with the constant `16`); here the transport is read as a
row on the links of the cell. Roots 1535 and 1536 hold the block centre and the equality of
the integrated weight of the centred kernel with the stapled step. Root 1519 holds the stapled
reading in the letters of the one-loop instrument with its gradient identity at every
background; `stapledReading_siteGrad` is that identity at the identity in position space, and
`centredReading_siteGrad` is its centred form.

## The domain of the theorems
Every periodic box of four dimensions with even sides, every matrix size. `CR1` to `CR3`: the
cube of four directions.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

namespace Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

/-! ## CR1. The directions before a direction in an order, and the count of the orders -/

/-- `CR1` (`before`). The corner of the directions that come before `ν` in the order `σ`. -/
def before (σ : Equiv.Perm (Fin 4)) (ν : Fin 4) : Cube 4 :=
  fun ρ ↦ decide ((σ.symm ρ).val < (σ.symm ν).val)

/-- `CR1` (`meet`). The meet of two corners. -/
def meet (η P : Cube 4) : Cube 4 := fun ρ ↦ η ρ && P ρ

/-- `CR1` (`pathCorner_eq_meet`). The corner a path has reached when it steps along `σ k` is
the meet of its end `η` with the directions before `σ k`. -/
theorem pathCorner_eq_meet (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    pathCorner η σ k = meet η (before σ (σ k)) := by
  funext ρ
  simp [pathCorner, meet, before]

/-- `CR1` (`weight`). The number of directions of a corner. -/
def weight (b : Cube 4) : ℕ := (Finset.univ.filter fun ρ : Fin 4 ↦ b ρ = true).card

/-- `CR1` (`beforeW`). The number of orders of the four directions in which exactly the
directions of `P` come before `ν`: `|P|! (3 - |P|)!` when `ν` is not in `P`. -/
def beforeW (P : Cube 4) (ν : Fin 4) : ℕ :=
  if P ν = true then 0 else
    match weight P with
    | 0 => 6
    | 1 => 2
    | 2 => 2
    | _ => 6

/-- `CR1` (`card_before`). The count of the orders with a given corner before `ν`. -/
theorem card_before (ν : Fin 4) (P : Cube 4) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter fun σ ↦ before σ ν = P).card
      = beforeW P ν := by
  revert ν P
  decide +kernel

/-! ## CR2. The number of transports through a link of the cell -/

/-- `CR2` (`etaCount`). The number of corners `η` of `S` with `η ν = true` whose meet with `P`
is `b`. -/
def etaCount (S : Finset (Cube 4)) (P b : Cube 4) (ν : Fin 4) : ℕ :=
  (S.filter fun η ↦ η ν = true ∧ meet η P = b).card

/-- `CR2` (`cellCount`). The number of pairs of a corner `η` of `S` and an order `σ` whose path
from the doubled site to `η` runs through the link of the direction `ν` at the corner `b`. -/
def cellCount (S : Finset (Cube 4)) (b : Cube 4) (ν : Fin 4) : ℕ :=
  ∑ P : Cube 4, beforeW P ν * etaCount S P b ν

/-- `CR2` (`sum_paths_eq_sum_cells`). THE SUM OVER THE PATHS IS A SUM OVER THE LINKS OF THE
CELL: for every function `F` of a corner and a direction with values in an additive commutative
monoid, the sum over the corners `η` of `S`, the orders `σ` and the steps `k` of the value of
`F` at the link the path steps along is the sum over the links of the cell of `cellCount` times
the value. -/
theorem sum_paths_eq_sum_cells {E : Type*} [AddCommMonoid E] (S : Finset (Cube 4))
    (F : Cube 4 → Fin 4 → E) :
    ∑ η ∈ S, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
        (if η (σ k) = true then F (pathCorner η σ k) (σ k) else 0)
      = ∑ b : Cube 4, ∑ ν : Fin 4, cellCount S b ν • F b ν := by
  have h1 : ∀ (η : Cube 4) (σ : Equiv.Perm (Fin 4)),
      ∑ k : Fin 4, (if η (σ k) = true then F (pathCorner η σ k) (σ k) else 0)
        = ∑ ν : Fin 4, (if η ν = true then F (meet η (before σ ν)) ν else 0) := by
    intro η σ
    rw [← Equiv.sum_comp σ (fun ν ↦ if η ν = true then F (meet η (before σ ν)) ν else 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pathCorner_eq_meet]
  have h2 : ∀ (η : Cube 4) (ν : Fin 4),
      ∑ σ : Equiv.Perm (Fin 4), (if η ν = true then F (meet η (before σ ν)) ν else 0)
        = ∑ P : Cube 4, beforeW P ν • (if η ν = true then F (meet η P) ν else 0) := by
    intro η ν
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin 4)))
      (fun σ ↦ before σ ν) (fun σ ↦ if η ν = true then F (meet η (before σ ν)) ν else 0)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [← card_before ν P, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.mp hσ).2]
  have h3 : ∀ (P : Cube 4) (ν : Fin 4),
      ∑ η ∈ S, (if η ν = true then F (meet η P) ν else 0)
        = ∑ b : Cube 4, etaCount S P b ν • F b ν := by
    intro P ν
    rw [← Finset.sum_filter,
      ← Finset.sum_fiberwise (S.filter fun η ↦ η ν = true) (fun η ↦ meet η P)
        (fun η ↦ F (meet η P) ν)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold etaCount
    rw [← Finset.sum_const, Finset.filter_filter]
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [(Finset.mem_filter.mp hη).2.2]
  calc ∑ η ∈ S, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
        (if η (σ k) = true then F (pathCorner η σ k) (σ k) else 0)
      = ∑ η ∈ S, ∑ ν : Fin 4, ∑ σ : Equiv.Perm (Fin 4),
          (if η ν = true then F (meet η (before σ ν)) ν else 0) := by
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        simp only [h1]
        exact Finset.sum_comm
    _ = ∑ ν : Fin 4, ∑ P : Cube 4,
          beforeW P ν • ∑ η ∈ S, (if η ν = true then F (meet η P) ν else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        simp only [h2]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun P _ ↦ (Finset.smul_sum).symm
    _ = ∑ ν : Fin 4, ∑ P : Cube 4, ∑ b : Cube 4,
          (beforeW P ν * etaCount S P b ν) • F b ν := by
        refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun P _ ↦ ?_
        rw [h3, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ smul_smul _ _ _
    _ = ∑ b : Cube 4, ∑ ν : Fin 4, cellCount S b ν • F b ν := by
        have e : ∀ ν : Fin 4, ∑ P : Cube 4, ∑ b : Cube 4,
            (beforeW P ν * etaCount S P b ν) • F b ν
            = ∑ b : Cube 4, cellCount S b ν • F b ν := by
          intro ν
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          unfold cellCount
          rw [Finset.sum_smul]
        simp only [e]
        exact Finset.sum_comm

/-! ## CR3. The rows of the cell -/

/-- `CR3` (`rowB`). The row of the block centre in units of `1 / 384`: the number of the 384
transports from the doubled site to the sixteen corners that run through the link of the
direction `ν` at the corner `b`: `90, 22, 10, 6` for a corner of `0, 1, 2, 3` directions without
`ν`. -/
def rowB (b : Cube 4) (ν : Fin 4) : ℕ :=
  if b ν = true then 0 else
    match weight b with
    | 0 => 90
    | 1 => 22
    | 2 => 10
    | _ => 6

/-- `CR3` (`rowT`). The row of the transport of the stapled map of the direction `μ` in units
of `1 / 192`: the number of the 192 transports to the eight wires that run through the link:
`56, 16, 8` for a corner of `0, 1, 2` directions, the link and the corner without `μ`. -/
def rowT (μ : Fin 4) (b : Cube 4) (ν : Fin 4) : ℕ :=
  if b ν = true ∨ ν = μ ∨ b μ = true then 0 else
    match weight b with
    | 0 => 56
    | 1 => 16
    | _ => 8

/-- `CR3` (`cellCount_univ`). The counts of the sixteen corners are the row `rowB`. -/
theorem cellCount_univ (b : Cube 4) (ν : Fin 4) :
    cellCount (Finset.univ : Finset (Cube 4)) b ν = rowB b ν := by
  revert b ν
  decide +kernel

/-- `CR3` (`cellCount_face`). The counts of the eight wires of `μ` are the row `rowT μ`. -/
theorem cellCount_face (μ : Fin 4) (b : Cube 4) (ν : Fin 4) :
    cellCount ((Finset.univ : Finset (Cube 4)).filter fun η ↦ η μ = false) b ν
      = rowT μ b ν := by
  revert μ b ν
  decide +kernel

/-- `CR3` (`rowR`). The row of the centred transport in units of `1 / 384`: twice the row of
the wires minus the row of the centre. -/
def rowR (μ : Fin 4) (b : Cube 4) (ν : Fin 4) : ℤ := 2 * (rowT μ b ν : ℤ) - (rowB b ν : ℤ)

/-- `CR3` (`sum_rowR_sq`). The squared norm of the row of the centred transport is
`14208 / 384 ^ 2 = 37 / 384`. -/
theorem sum_rowR_sq (μ : Fin 4) : ∑ b : Cube 4, ∑ ν : Fin 4, rowR μ b ν ^ 2 = 14208 := by
  revert μ
  decide +kernel


/-! ## CR4. The centre, the centred transport and the centred reading -/

section Reading

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}

/-- `CR4` (`cellDiff`). The field of the link of the direction `ν` at the corner `b` of the
block of `y`, minus the field of the same link of the block of the coarse neighbour along
`μ`. -/
def cellDiff (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (b : Cube 4) (ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  X (blockSiteEquiv (y, b), ν) - X (blockSiteEquiv (stepTorus y μ, b), ν)

/-- `CR4` (`sum_transportTerm_eq`). The sum of the terms of the transports to the corners of
`S` is the sum over the links of the cell of `cellCount` times the difference `cellDiff`. -/
theorem sum_transportTerm_eq
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (S : Finset (Cube 4)) :
    ∑ η ∈ S, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm X y μ η σ k
      = ∑ b : Cube 4, ∑ ν : Fin 4, cellCount S b ν • cellDiff X y μ b ν :=
  sum_paths_eq_sum_cells S (cellDiff X y μ)

/-- `CR4` (`centreTransport`). The reading of the block centre of `y` minus the reading of the
block centre of the coarse neighbour along `μ`, at the identity: the mean over the sixteen
corners `η` and the 24 orders of the terms of the transport from the doubled site to `η`. -/
noncomputable def centreTransport
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 384 : ℝ) : ℂ) • ∑ η : Cube 4, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4,
    transportTerm X y μ η σ k

/-- `CR4` (`centredTransport`). The transport part of the centred reading: the transport of
the stapled map minus the difference of the two block centres. -/
noncomputable def centredTransport
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  stapledTransport X y μ - centreTransport X y μ

/-- `CR4` (`centredReading`). The reading of the centred stapled map at the identity on the
coarse link `(y, μ)`. -/
noncomputable def centredReading
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 8 : ℝ) : ℂ) • (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)) + centredTransport X y μ

/-- `CR4` (`centredReading_eq`). The centred reading is the stapled reading minus the
difference of the two block centres. -/
theorem centredReading_eq
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    centredReading X y μ = stapledReading X y μ - centreTransport X y μ := by
  unfold centredReading centredTransport stapledReading
  exact (add_sub_assoc _ _ _).symm

/-- `CR4` (`centredTransport_eq_rows`). THE ROW OF THE CENTRED TRANSPORT: the centred transport
is the sum over the links of the cell of `rowR / 384` times the difference `cellDiff`. -/
theorem centredTransport_eq_rows
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    centredTransport X y μ
      = ∑ b : Cube 4, ∑ ν : Fin 4,
          (((rowR μ b ν : ℝ) / 384 : ℝ) : ℂ) • cellDiff X y μ b ν := by
  unfold centredTransport stapledTransport centreTransport
  rw [sum_transportTerm_eq X y μ ((Finset.univ : Finset (Cube 4)).filter fun η ↦ η μ = false),
    sum_transportTerm_eq X y μ Finset.univ]
  simp only [cellCount_face, cellCount_univ, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ (rowT μ b ν), ← Nat.cast_smul_eq_nsmul ℂ (rowB b ν),
    smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp only [rowR]
  push_cast
  ring

/-! ## CR5. The squared norm of a combination, and of the row -/

/-- `CR5` (`frobNormSqC_sum_smul_le`). The squared norm of a real combination of matrices is at
most the sum of the squares of the coefficients times the sum of the squared norms. -/
theorem frobNormSqC_sum_smul_le {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC (∑ i ∈ s, ((r i : ℝ) : ℂ) • A i)
      ≤ (∑ i ∈ s, r i ^ 2) * ∑ i ∈ s, frobNormSqC (A i) := by
  unfold frobNormSqC
  have hR : (∑ i ∈ s, r i ^ 2) * ∑ i ∈ s, ∑ a : Fin d, ∑ b : Fin d,
      ((A i a b).re ^ 2 + (A i a b).im ^ 2)
      = ∑ a : Fin d, ∑ b : Fin d, ((∑ i ∈ s, r i ^ 2) * ∑ i ∈ s, (A i a b).re ^ 2
          + (∑ i ∈ s, r i ^ 2) * ∑ i ∈ s, (A i a b).im ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hR]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  have hre : ((∑ i ∈ s, ((r i : ℝ) : ℂ) • A i) a b).re = ∑ i ∈ s, r i * (A i a b).re := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
  have him : ((∑ i ∈ s, ((r i : ℝ) : ℂ) • A i) a b).im = ∑ i ∈ s, r i * (A i a b).im := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.im_ofReal_mul]
  rw [hre, him]
  exact add_le_add (Finset.sum_mul_sq_le_sq_mul_sq s r _)
    (Finset.sum_mul_sq_le_sq_mul_sq s r _)

/-- `CR5` (`sum_rowR_div_sq`). The squared norm of the row of the centred transport is
`37 / 384`. -/
theorem sum_rowR_div_sq (μ : Fin 4) :
    ∑ p : Cube 4 × Fin 4, ((rowR μ p.1 p.2 : ℝ) / 384) ^ 2 = 37 / 384 := by
  have h := sum_rowR_sq μ
  have hc : ∑ b : Cube 4, ∑ ν : Fin 4, (rowR μ b ν : ℝ) ^ 2 = 14208 := by exact_mod_cast h
  rw [Fintype.sum_prod_type]
  simp only [div_pow, ← Finset.sum_div]
  rw [hc]
  norm_num

/-! ## CR6. The centred transport is bounded by the flat form -/

/-- `CR6` (`stepEquiv`). The step along `α` as a bijection of the box. -/
def stepEquiv {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (α : Fin 4) : Torus4D M ≃ Torus4D M where
  toFun x := stepTorus x α
  invFun x := Function.update x α (x α - 1)
  left_inv x := by
    funext β
    by_cases h : β = α <;> simp [stepTorus, h]
  right_inv x := by
    funext β
    by_cases h : β = α <;> simp [stepTorus, h]

/-- `CR6` (`sum_block_le`). The sum of a nonnegative function over a set of corners of every
block is at most its sum over the box. -/
theorem sum_block_le (h : Torus4D (fun μ ↦ 2 * N μ) → ℝ) (hh : ∀ x, 0 ≤ h x)
    (B : Finset (Cube 4)) :
    ∑ y : Torus4D N, ∑ b ∈ B, h (blockSiteEquiv (y, b)) ≤ ∑ x, h x := by
  rw [← Equiv.sum_comp (blockSiteEquiv (N := N)) h, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun y _ ↦
    Finset.sum_le_univ_sum_of_nonneg fun b ↦ hh _

/-- `CR6` (`sum_cellDiff_le`). For every set `B` of corners: the sum over the blocks and the
corners of `B` of the squared difference of the field of the direction `ν` over two steps
along `μ` is at most four times the part of the flat form of `ν` stepped along `μ`. -/
theorem sum_cellDiff_le [∀ μ, NeZero (2 * N μ)]
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (μ ν : Fin 4)
    (B : Finset (Cube 4)) :
    ∑ y : Torus4D N, ∑ b ∈ B, frobNormSqC (cellDiff X y μ b ν) ≤ 4 * flatPart X ν μ := by
  have hpt : ∀ (y : Torus4D N) (b : Cube 4), frobNormSqC (cellDiff X y μ b ν)
      ≤ 2 * frobNormSqC (X (stepTorus (blockSiteEquiv (y, b)) μ, ν)
            - X (blockSiteEquiv (y, b), ν))
        + 2 * frobNormSqC (X (stepTorus (stepTorus (blockSiteEquiv (y, b)) μ) μ, ν)
            - X (stepTorus (blockSiteEquiv (y, b)) μ, ν)) := by
    intro y b
    unfold cellDiff
    rw [blockSiteEquiv_step]
    exact frobNormSqC_sub_le _ _ _
  have h1 := sum_block_le (N := N)
    (fun x ↦ frobNormSqC (X (stepTorus x μ, ν) - X (x, ν)))
    (fun _ ↦ frobNormSqC_nonneg _) B
  have h2 := sum_block_le (N := N)
    (fun x ↦ frobNormSqC (X (stepTorus (stepTorus x μ) μ, ν) - X (stepTorus x μ, ν)))
    (fun _ ↦ frobNormSqC_nonneg _) B
  have h3 : ∑ x : Torus4D (fun μ ↦ 2 * N μ),
      frobNormSqC (X (stepTorus (stepTorus x μ) μ, ν) - X (stepTorus x μ, ν))
      = ∑ x : Torus4D (fun μ ↦ 2 * N μ), frobNormSqC (X (stepTorus x μ, ν) - X (x, ν)) :=
    Equiv.sum_comp (stepEquiv μ)
      (fun x ↦ frobNormSqC (X (stepTorus x μ, ν) - X (x, ν)))
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Torus4D N))) ↦
    Finset.sum_le_sum fun b (_ : b ∈ B) ↦ hpt y b
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold flatPart
  linarith

/-- `CR6` (`sum_centredTransport_dir_le`). The centred transport of the direction `μ` is
bounded by the parts of the flat form stepped along `μ`, with the constant `37 / 96`. -/
theorem sum_centredTransport_dir_le [∀ μ, NeZero (2 * N μ)]
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (μ : Fin 4) :
    ∑ y : Torus4D N, frobNormSqC (centredTransport X y μ)
      ≤ 37 / 96 * ∑ ν : Fin 4, flatPart X ν μ := by
  have hpt : ∀ y : Torus4D N, frobNormSqC (centredTransport X y μ)
      ≤ 37 / 384 * ∑ ν : Fin 4, ∑ b : Cube 4, frobNormSqC (cellDiff X y μ b ν) := by
    intro y
    have e1 : centredTransport X y μ
        = ∑ p : Cube 4 × Fin 4,
            (((rowR μ p.1 p.2 : ℝ) / 384 : ℝ) : ℂ) • cellDiff X y μ p.1 p.2 := by
      rw [centredTransport_eq_rows, Fintype.sum_prod_type]
    have e2 : ∑ ν : Fin 4, ∑ b : Cube 4, frobNormSqC (cellDiff X y μ b ν)
        = ∑ p : Cube 4 × Fin 4, frobNormSqC (cellDiff X y μ p.1 p.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : frobNormSqC (∑ p : Cube 4 × Fin 4,
          (((rowR μ p.1 p.2 : ℝ) / 384 : ℝ) : ℂ) • cellDiff X y μ p.1 p.2)
        ≤ (∑ p : Cube 4 × Fin 4, ((rowR μ p.1 p.2 : ℝ) / 384) ^ 2)
          * ∑ p : Cube 4 × Fin 4, frobNormSqC (cellDiff X y μ p.1 p.2) :=
      frobNormSqC_sum_smul_le (Finset.univ : Finset (Cube 4 × Fin 4))
        (fun p ↦ (rowR μ p.1 p.2 : ℝ) / 384) (fun p ↦ cellDiff X y μ p.1 p.2)
    rw [sum_rowR_div_sq μ] at h
    rw [e1, e2]
    exact h
  have hν : ∀ ν : Fin 4, ∑ y : Torus4D N, ∑ b : Cube 4, frobNormSqC (cellDiff X y μ b ν)
      ≤ 4 * flatPart X ν μ := fun ν ↦ sum_cellDiff_le X μ ν Finset.univ
  calc ∑ y : Torus4D N, frobNormSqC (centredTransport X y μ)
      ≤ ∑ y : Torus4D N, 37 / 384 * ∑ ν : Fin 4, ∑ b : Cube 4,
          frobNormSqC (cellDiff X y μ b ν) := Finset.sum_le_sum fun y _ ↦ hpt y
    _ = 37 / 384 * ∑ ν : Fin 4, ∑ y : Torus4D N, ∑ b : Cube 4,
          frobNormSqC (cellDiff X y μ b ν) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 37 / 384 * ∑ ν : Fin 4, 4 * flatPart X ν μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ ↦ hν ν) (by norm_num)
    _ = 37 / 96 * ∑ ν : Fin 4, flatPart X ν μ := by
        rw [← Finset.mul_sum]
        ring

/-- `CR6` (`sum_centredTransport_le`). THE CENTRED TRANSPORT IS BOUNDED BY THE FLAT FORM, with
the constant `37 / 96`. -/
theorem sum_centredTransport_le [∀ μ, NeZero (2 * N μ)]
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredTransport X y μ)
      ≤ 37 / 96 * flatFeynmanForm X := by
  calc ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredTransport X y μ)
      = ∑ μ : Fin 4, ∑ y : Torus4D N, frobNormSqC (centredTransport X y μ) :=
        Finset.sum_comm
    _ ≤ ∑ μ : Fin 4, 37 / 96 * ∑ ν : Fin 4, flatPart X ν μ :=
        Finset.sum_le_sum fun μ _ ↦ sum_centredTransport_dir_le X μ
    _ = 37 / 96 * flatFeynmanForm X := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl

/-! ## CR7. The floor of the centred rung -/

/-- `CR7` (`flat_centred_floor`). THE FLOOR OF THE RUNG OF THE CENTRED STAPLED MAP, UNIFORM IN
THE BOX: `min 1 (min (a/8) (6/37)) ‖X‖² ≤ flatFeynmanForm X + a Σ ‖centredReading‖²`. -/
theorem flat_centred_floor [∀ μ, NeZero (2 * N μ)] {a : ℝ} (ha : 0 ≤ a)
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    min 1 (min (a / 8) (6 / 37)) * linkL2NormSq X
      ≤ flatFeynmanForm X
        + a * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredReading X y μ) := by
  have hτ : ∑ y : Torus4D N, ∑ μ : Fin 4,
      frobNormSqC (((8 : ℝ) : ℂ) • centredTransport X y μ) ≤ 74 / 3 * flatFeynmanForm X := by
    simp only [frobNormSqC_real_smul, ← Finset.mul_sum]
    have h := sum_centredTransport_le X
    have h64 : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [h64]
    linarith
  have h := flat_blockSum_perturbed_floor (a := a / 64) (C := 74 / 3) (by positivity)
    (by norm_num) X (fun y μ ↦ ((8 : ℝ) : ℂ) • centredTransport X y μ) hτ
  have hR : ∀ (y : Torus4D N) (μ : Fin 4), frobNormSqC (centredReading X y μ)
      = 1 / 64 * frobNormSqC ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
          + ((8 : ℝ) : ℂ) • centredTransport X y μ) := by
    intro y μ
    have e : centredReading X y μ = ((1 / 8 : ℝ) : ℂ)
        • ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
          + ((8 : ℝ) : ℂ) • centredTransport X y μ) := by
      unfold centredReading
      have h18 : ((1 / 8 : ℝ) : ℂ) * ((8 : ℝ) : ℂ) = 1 := by
        push_cast
        norm_num
      rw [smul_add, smul_smul, h18, one_smul]
    rw [e, frobNormSqC_real_smul]
    norm_num
  simp only [hR, ← Finset.mul_sum]
  have h8 : 8 * (a / 64) = a / 8 := by ring
  have h4 : (4 : ℝ) / (74 / 3) = 6 / 37 := by norm_num
  rw [h8, h4] at h
  linarith

end Reading


/-! ## CR8. The readings of a gradient -/

section Gradient

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}

/-- `CR8` (`siteGrad`). The gradient of a function of the sites of a box: on the link `(x, ν)`
the value at `x` minus the value at the next site along `ν`. -/
def siteGrad {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (lam : Torus4D M → Matrix (Fin d) (Fin d) ℂ) : LinkTorus4D M → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ lam e.1 - lam (stepTorus e.1 e.2)

/-- `CR8` (`cornerN`). The corner reached after the first `n` steps of a path. -/
def cornerN (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (n : ℕ) : Cube 4 :=
  fun ν ↦ η ν && decide ((σ.symm ν).val < n)

/-- `CR8` (`cornerN_zero`). A path starts at the corner of no direction. -/
theorem cornerN_zero (η : Cube 4) (σ : Equiv.Perm (Fin 4)) :
    cornerN η σ 0 = fun _ ↦ false := by
  funext ν
  simp [cornerN]

/-- `CR8` (`cornerN_four`). A path ends at its corner `η`. -/
theorem cornerN_four (η : Cube 4) (σ : Equiv.Perm (Fin 4)) : cornerN η σ 4 = η := by
  funext ν
  simp [cornerN, Fin.is_lt]

/-- `CR8` (`cornerN_succ`). The step `k` of a path adds the direction `σ k` to its corner when
`η (σ k) = true`, and leaves the corner otherwise. -/
theorem cornerN_succ (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    cornerN η σ (k.val + 1)
      = if η (σ k) = true then Function.update (cornerN η σ k.val) (σ k) true
        else cornerN η σ k.val := by
  funext ρ
  by_cases hρ : ρ = σ k
  · subst hρ
    by_cases hη : η (σ k) = true
    · simp [cornerN, hη]
    · simp [cornerN, hη]
  · have hne : σ.symm ρ ≠ k := fun h ↦ hρ (by rw [← h, Equiv.apply_symm_apply])
    have hv : (σ.symm ρ).val ≠ k.val := fun h ↦ hne (Fin.ext h)
    have hiff : ((σ.symm ρ).val < k.val + 1) ↔ ((σ.symm ρ).val < k.val) := by omega
    by_cases hη : η (σ k) = true
    · simp [cornerN, hη, Function.update_of_ne hρ, hiff]
    · simp [cornerN, hη, hiff]

/-- `CR8` (`blockDiff`). The value of a function at the corner `b` of the block of `y` minus
its value at the same corner of the block of the coarse neighbour along `μ`. -/
def blockDiff (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (b : Cube 4) : Matrix (Fin d) (Fin d) ℂ :=
  lam (blockSiteEquiv (y, b)) - lam (blockSiteEquiv (stepTorus y μ, b))

/-- `CR8` (`transportTerm_siteGrad`). On a gradient one term of a transport is the difference
of `blockDiff` between the corner before the step and the corner after it. -/
theorem transportTerm_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    transportTerm (siteGrad lam) y μ η σ k
      = blockDiff lam y μ (cornerN η σ k.val) - blockDiff lam y μ (cornerN η σ (k.val + 1)) := by
  rw [cornerN_succ]
  have hb : cornerN η σ k.val (σ k) = false := by simp [cornerN]
  have hc : pathCorner η σ k = cornerN η σ k.val := rfl
  by_cases hη : η (σ k) = true
  · simp only [transportTerm, hη, ↓reduceIte, siteGrad, blockDiff, hc]
    rw [stepTorus_blockSite_false y _ (σ k) hb,
      stepTorus_blockSite_false (stepTorus y μ) _ (σ k) hb]
    abel
  · simp [transportTerm, hη]

/-- `CR8` (`sum_transportTerm_siteGrad`). On a gradient the terms of one transport telescope:
their sum is `blockDiff` at the doubled site minus `blockDiff` at the end of the path. -/
theorem sum_transportTerm_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) :
    ∑ k : Fin 4, transportTerm (siteGrad lam) y μ η σ k
      = blockDiff lam y μ (fun _ ↦ false) - blockDiff lam y μ η := by
  simp only [transportTerm_siteGrad]
  rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ blockDiff lam y μ (cornerN η σ n) - blockDiff lam y μ (cornerN η σ (n + 1))) 4,
    Finset.sum_range_sub' (fun n ↦ blockDiff lam y μ (cornerN η σ n)) 4,
    cornerN_zero, cornerN_four]

/-- `CR8` (`sum_orders_siteGrad`). On a gradient the sum over the 24 orders of the transports
to one corner. -/
theorem sum_orders_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) :
    ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm (siteGrad lam) y μ η σ k
      = (24 : ℂ) • (blockDiff lam y μ (fun _ ↦ false) - blockDiff lam y μ η) := by
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  simp only [sum_transportTerm_siteGrad]
  rw [Finset.sum_const, hperm, ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

/-- `CR8` (`sum_corners_siteGrad`). On a gradient the sum over a set `S` of corners and the 24
orders of the transports. -/
theorem sum_corners_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (S : Finset (Cube 4)) :
    ∑ η ∈ S, ∑ σ : Equiv.Perm (Fin 4), ∑ k : Fin 4, transportTerm (siteGrad lam) y μ η σ k
      = ((24 : ℂ) * (S.card : ℂ)) • blockDiff lam y μ (fun _ ↦ false)
        - (24 : ℂ) • ∑ η ∈ S, blockDiff lam y μ η := by
  simp only [sum_orders_siteGrad]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- `CR8` (`sum_cube_split`). A sum over the sixteen corners is the sum over the eight wires
of `μ` of the value at the wire plus the value at the wire with `μ` added. -/
theorem sum_cube_split {V : Type*} [AddCommMonoid V] (μ : Fin 4) (g : Cube 4 → V) :
    ∑ ε : Cube 4, g ε
      = ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
          (g η + g (Function.update η μ true)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε : Cube 4 ↦ ε μ = false),
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun ξ _ ↦ Function.update ξ μ false)
    (fun ξ _ ↦ by simp)
    (fun ξ₁ h₁ ξ₂ h₂ hup ↦ by
      have ht₁ : ξ₁ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₁).2
      have ht₂ : ξ₂ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₂).2
      funext ρ
      by_cases hρ : ρ = μ
      · subst hρ
        rw [ht₁, ht₂]
      · have := congrFun hup ρ
        simpa [hρ] using this)
    (fun η hη ↦ ⟨Function.update η μ true,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      by
        have hf : η μ = false := (Finset.mem_filter.mp hη).2
        funext ρ
        by_cases hρ : ρ = μ
        · subst hρ
          simp [hf]
        · simp [hρ]⟩)
    (fun ξ hξ ↦ by
      have ht : ξ μ = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hξ).2
      have hrestore : Function.update (Function.update ξ μ false) μ true = ξ := by
        funext ρ
        by_cases hρ : ρ = μ
        · subst hρ
          simp [ht]
        · simp [hρ]
      rw [hrestore])

/-- `CR8` (`sum_block_siteGrad`). On a gradient the sum of the field of the direction `μ` over
the sixteen sites of a block is the sum over the eight wires of `blockDiff`. -/
theorem sum_block_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    ∑ ε : Cube 4, siteGrad lam (blockSiteEquiv (y, ε), μ)
      = ∑ η ∈ (Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false),
          blockDiff lam y μ η := by
  rw [sum_cube_split μ]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hf : η μ = false := (Finset.mem_filter.mp hη).2
  have h1 : stepTorus (blockSiteEquiv (y, η)) μ
      = blockSiteEquiv (y, Function.update η μ true) :=
    stepTorus_blockSite_false y η μ hf
  have h2 : stepTorus (blockSiteEquiv (y, Function.update η μ true)) μ
      = blockSiteEquiv (stepTorus y μ, η) := by
    rw [blockSiteEquiv_step, h1]
  simp only [siteGrad, blockDiff]
  rw [h2, h1]
  abel

/-- `CR8` (`stapledReading_siteGrad`). THE STAPLED READING OF A GRADIENT: the value at the
doubled site of `y` minus the value at the doubled site of the coarse neighbour along `μ`. -/
theorem stapledReading_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    stapledReading (siteGrad lam) y μ = blockDiff lam y μ (fun _ ↦ false) := by
  have hface : ((Finset.univ : Finset (Cube 4)).filter (fun η ↦ η μ = false)).card = 8 := by
    fin_cases μ <;> decide
  have h1 : ((1 / 192 : ℝ) : ℂ) * ((24 : ℂ) * ((8 : ℕ) : ℂ)) = 1 := by
    push_cast
    norm_num
  have h2 : ((1 / 192 : ℝ) : ℂ) * (24 : ℂ) = ((1 / 8 : ℝ) : ℂ) := by
    push_cast
    norm_num
  unfold stapledReading stapledTransport
  rw [sum_block_siteGrad, sum_corners_siteGrad, hface, smul_sub, smul_smul, smul_smul, h1, h2,
    one_smul]
  abel

/-- `CR8` (`centreTransport_siteGrad`). The difference of the readings of the two block
centres on a gradient. -/
theorem centreTransport_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    centreTransport (siteGrad lam) y μ
      = blockDiff lam y μ (fun _ ↦ false)
        - ((1 / 16 : ℝ) : ℂ) • ∑ η : Cube 4, blockDiff lam y μ η := by
  have hcard : (Finset.univ : Finset (Cube 4)).card = 16 := by decide
  have h1 : ((1 / 384 : ℝ) : ℂ) * ((24 : ℂ) * ((16 : ℕ) : ℂ)) = 1 := by
    push_cast
    norm_num
  have h2 : ((1 / 384 : ℝ) : ℂ) * (24 : ℂ) = ((1 / 16 : ℝ) : ℂ) := by
    push_cast
    norm_num
  unfold centreTransport
  rw [sum_corners_siteGrad, hcard, smul_sub, smul_smul, smul_smul, h1, h2, one_smul]

/-- `CR8` (`cellMean`). The mean of a function over the sixteen sites of a block. -/
noncomputable def cellMean (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 16 : ℝ) : ℂ) • ∑ ε : Cube 4, lam (blockSiteEquiv (y, ε))

/-- `CR8` (`centredReading_siteGrad`). THE CENTRED READING OF A GRADIENT: the mean of the
function over the sixteen sites of the block of `y` minus its mean over the block of the coarse
neighbour along `μ`: on the gauge directions the centred map reads the coarse gradient of the
mean of the sixteen fine parameters. -/
theorem centredReading_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    centredReading (siteGrad lam) y μ = cellMean lam y - cellMean lam (stepTorus y μ) := by
  rw [centredReading_eq, stapledReading_siteGrad, centreTransport_siteGrad]
  unfold cellMean blockDiff
  rw [Finset.sum_sub_distrib, smul_sub]
  abel

end Gradient

end Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
