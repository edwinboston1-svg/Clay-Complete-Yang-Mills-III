/-
  Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
  The Gram of the rows of the centred stapled reading at the identity, and the contraction it
  gives: `M_ν R_μ* = -(1/16) δ`, `R_μ R_μ'* = (17/144) δ - 25/1152`; the adjoint of the centred
  reading has the squared norm at most `17 / 36`, and so has the centred reading itself:
  `Σ_{y, μ} ‖centredReading X y μ‖² ≤ (17/36) ‖X‖²` on every periodic box of four dimensions
  with even sides.
-/
import Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

set_option linter.style.header false

/-!
# The Gram of the rows of a cell and the contraction of the centred reading

## What it binds
Root 1544's rows `rowR` of the centred transport (twice the count of the eight wires minus the
count of the sixteen corners, in units of `1 / 384`), its centred reading `centredReading` with
`centredTransport_eq_rows`, and its bijection `stepEquiv`; root 1516's objects on root 1347's
box: `blockSiteEquiv`, `stepTorus`, `linkL2NormSq`, `frobNormSqC`.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step gives the Gram of the rows of the
cell and the bound `17 / 36` of the adjoint as the reason for the centred map: the rows of the
stapled map amplify an alternating mode along the direction, the rows of the centred map
contract. Root 1518's convergence at the top of the tower asks a strict contraction of the maps
of zero order between the levels (`jn (Q k) * jn (Qd k) ≤ r`, `r < 1`). This module holds the
number `r = 17 / 36` for the centred reading at the identity and for its adjoint, in position
space, on every box (`sum_centredReading_le`, `sum_centredReadR_sq_le`,
`sum_centredAdjR_sq_le`), from the Gram of the actual rows (`sum_rowCoef_corner`,
`sum_rowCoef_mul`).

## What it proves
* `GR1` (`sum_rowR_corner`, `sum_rowR_mul`, `rowCoef`, `sum_rowCoef_corner`, `sum_rowCoef_mul`). THE
  GRAM OF THE ROWS: `Σ_b rowCoef μ b ν = -(1/2) δ_{μν}` (the row of the direction against the row
  of the centred transport: `M_ν R_μ* = -(1/16) δ`), and
  `Σ_{b, ν} rowCoef μ b ν * rowCoef μ' b ν = 37/384` for `μ = μ'` and `-25/1152` otherwise
  (`R R* = (17/144) I - (25/1152) 1 1*`).
* `GR2` (`sum_sq_affine`). The sum of the squares of `u i + Σ_μ c μ i * D μ` is the sum of the
  squares of `u`, twice the pairings of `u` with the rows, and the Gram of the rows on `D`.
* `GR3` (`cell_quadratic`). THE QUADRATIC FORM OF A CELL: for four numbers `a` and four numbers
  `D`, `Σ_{b, ν} (a ν / 8 + Σ_μ rowCoef μ b ν * D μ)²
  = (1/4) Σ a² - (1/8) Σ a D + (17/144) Σ D² - (25/1152) (Σ D)²`.
* `GR4` (`centredAdjR`, `centredAdjR_block`, `sum_fine_links_eq`, `sum_centredAdjR_sq_le`).
  The adjoint of the centred reading on real coarse fields; THE ADJOINT BOUND:
  `Σ_e (centredAdjR Y e)² ≤ (17/36) Σ_{y, μ} (Y y μ)²`.
* `GR5` (`centredReadR`, `sum_pair_comm`, `duality_dir`, `duality_shift`, `duality_trans`,
  `duality_left`, `duality_right`, `centred_duality`, `sum_centredReadR_sq_le`). The centred
  reading on real fine fields as rows; THE ADJOINT IS THE ADJOINT:
  `Σ_{y, μ} centredReadR x y μ * Y y μ = Σ_e x e * centredAdjR Y e`; THE CONTRACTION ON REAL
  FIELDS: `Σ_{y, μ} (centredReadR x y μ)² ≤ (17/36) Σ_e (x e)²`.
* `GR6` (`sum_comm_two_two`, `centredReading_apply`, `centredReading_re`, `centredReading_im`,
  `sum_centredReading_le`). The real and the imaginary part of every entry of root 1544's
  centred reading of a matrix field is the centred reading of the parts of the entries; THE
  CENTRED READING IS A CONTRACTION: `Σ_{y, μ} ‖centredReading X y μ‖² ≤ (17/36) ‖X‖²`.

## The argument
`GR1` are two finite checks in the kernel on the rows of root 1544. `GR3` is `GR2` on the 64
links of a cell with `GR1`. `GR4`: with `a = Y y` and `D μ = Y y μ - Y (y - e_μ) μ` the form of
`GR3` is at most `Σ_μ ((43/144) (Y y μ)² + (25/144) (Y (y - e_μ) μ)²)`, since
`(1/4) a² - (1/8) a D + (17/144) D² - (43/144) a² - (25/144) a'² = -(1/18) (a + a')²` for
`D = a - a'`, and the term of `(Σ D)²` is not positive; the step back along `μ` is a bijection
of the coarse box, and `43/144 + 25/144 = 17/36`. `GR5`: the three parts of the reading are
paired one by one, the part at the neighbour by the step as a bijection; then
`q² ≤ (Σ x²) (Σ (adj)²) ≤ (Σ x²) (17/36) q` for `q = Σ (reading)²` by the Cauchy–Schwarz
inequality. `GR6`: the rows have real coefficients.

## From which hypotheses
None beyond what each names.

## How it meets the other roots
Root 1544 holds the floor `min 1 (min (a/8) (6/37))` of the centred rung from below; this
module bounds the centred reading from above. Root 1516's stapled reading has the Gram
`T_μ T_μ* = 29/96`, `T_μ T_μ'* = 53/288`, `M_μ T_ν* = 1/16` for `μ ≠ ν`, and the largest
eigenvalue of its `Q Q*` is `53/12` at the momentum `(π, π, π, π)`, by the enumeration of the
384 transports on the page of the folder (`centered_1219/gram/rows_check.out`); for the
centred rows the same enumeration reads `17/36`, attained on boxes with an even number of
blocks along two directions.

## The domain of the theorems
Every periodic box of four dimensions with even sides, every matrix size. `GR1` to `GR3`: the
cube of four directions.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

namespace Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D

/-! ## GR1. The Gram of the rows of a cell -/

/-- `GR1` (`sum_rowR_corner`). The sum over the sixteen corners of the row of the centred
transport of the direction `μ` at the links of the direction `ν`: `-192` in units of `1 / 384`
when `ν = μ`, zero otherwise. -/
theorem sum_rowR_corner (μ ν : Fin 4) :
    ∑ b : Cube 4, rowR μ b ν = if ν = μ then -192 else 0 := by
  revert μ ν
  decide +kernel

/-- `GR1` (`sum_rowR_mul`). The products of two rows of the centred transport: `14208` in units
of `1 / 384 ^ 2` for one direction, `-3200` for two. -/
theorem sum_rowR_mul (μ μ' : Fin 4) :
    ∑ b : Cube 4, ∑ ν : Fin 4, rowR μ b ν * rowR μ' b ν
      = if μ = μ' then 14208 else -3200 := by
  revert μ μ'
  decide +kernel

/-- `GR1` (`rowCoef`). The row of the centred transport as a real number: `rowR / 384`. -/
noncomputable def rowCoef (μ : Fin 4) (b : Cube 4) (ν : Fin 4) : ℝ := (rowR μ b ν : ℝ) / 384

/-- `GR1` (`sum_rowCoef_corner`). The row of the centred transport against the row of the
direction: `M_ν R_μ* = -(1/16) δ`, in the form `Σ_b rowCoef μ b ν = -(1/2) δ`. -/
theorem sum_rowCoef_corner (μ ν : Fin 4) :
    ∑ b : Cube 4, rowCoef μ b ν = if ν = μ then -(1 / 2) else 0 := by
  unfold rowCoef
  rw [← Finset.sum_div]
  have h := sum_rowR_corner μ ν
  have hc : ∑ b : Cube 4, (rowR μ b ν : ℝ) = ((if ν = μ then -192 else 0 : ℤ) : ℝ) := by
    exact_mod_cast h
  rw [hc]
  split_ifs <;> norm_num

/-- `GR1` (`sum_rowCoef_mul`). THE GRAM OF THE ROWS OF THE CENTRED TRANSPORT:
`R_μ R_μ'* = (17/144) δ - 25/1152`: `37/384` for one direction and `-25/1152` for two. -/
theorem sum_rowCoef_mul (μ μ' : Fin 4) :
    ∑ b : Cube 4, ∑ ν : Fin 4, rowCoef μ b ν * rowCoef μ' b ν
      = if μ = μ' then 37 / 384 else -(25 / 1152) := by
  unfold rowCoef
  have h := sum_rowR_mul μ μ'
  have hc : ∑ b : Cube 4, ∑ ν : Fin 4, (rowR μ b ν : ℝ) * (rowR μ' b ν : ℝ)
      = ((if μ = μ' then 14208 else -3200 : ℤ) : ℝ) := by
    exact_mod_cast h
  have e : ∀ (b : Cube 4) (ν : Fin 4), (rowR μ b ν : ℝ) / 384 * ((rowR μ' b ν : ℝ) / 384)
      = (rowR μ b ν : ℝ) * (rowR μ' b ν : ℝ) / 147456 := by
    intro b ν
    ring
  simp only [e, ← Finset.sum_div]
  rw [hc]
  split_ifs <;> norm_num

/-! ## GR2. The square of an affine combination -/

/-- `GR2` (`sum_sq_affine`). The sum of the squares of `u i + Σ_μ c μ i * D μ` is the sum of
the squares of `u`, twice the pairings of `u` with the rows `c μ`, and the Gram of the rows
on `D`. -/
theorem sum_sq_affine {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : ι → ℝ)
    (c : κ → ι → ℝ) (D : κ → ℝ) :
    ∑ i ∈ s, (u i + ∑ μ ∈ t, c μ i * D μ) ^ 2
      = ∑ i ∈ s, u i ^ 2 + 2 * ∑ μ ∈ t, D μ * ∑ i ∈ s, u i * c μ i
        + ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * ∑ i ∈ s, c μ i * c μ' i := by
  have h : ∀ i, (u i + ∑ μ ∈ t, c μ i * D μ) ^ 2
      = u i ^ 2 + 2 * ∑ μ ∈ t, D μ * (u i * c μ i)
        + ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * (c μ i * c μ' i) := by
    intro i
    have e1 : u i * ∑ μ ∈ t, c μ i * D μ = ∑ μ ∈ t, D μ * (u i * c μ i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    have e2 : (∑ μ ∈ t, c μ i * D μ) * (∑ μ ∈ t, c μ i * D μ)
        = ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * (c μ i * c μ' i) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun μ' _ ↦ by ring
    calc (u i + ∑ μ ∈ t, c μ i * D μ) ^ 2
        = u i ^ 2 + 2 * (u i * ∑ μ ∈ t, c μ i * D μ)
          + (∑ μ ∈ t, c μ i * D μ) * (∑ μ ∈ t, c μ i * D μ) := by ring
      _ = u i ^ 2 + 2 * ∑ μ ∈ t, D μ * (u i * c μ i)
          + ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * (c μ i * c μ' i) := by rw [e1, e2]
  have hA : ∑ i ∈ s, ∑ μ ∈ t, D μ * (u i * c μ i) = ∑ μ ∈ t, D μ * ∑ i ∈ s, u i * c μ i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ ↦ (Finset.mul_sum _ _ _).symm
  have hB : ∑ i ∈ s, ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * (c μ i * c μ' i)
      = ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * ∑ i ∈ s, c μ i * c μ' i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ' _ ↦ (Finset.mul_sum _ _ _).symm
  calc ∑ i ∈ s, (u i + ∑ μ ∈ t, c μ i * D μ) ^ 2
      = ∑ i ∈ s, (u i ^ 2 + 2 * ∑ μ ∈ t, D μ * (u i * c μ i)
          + ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * (c μ i * c μ' i)) :=
        Finset.sum_congr rfl fun i _ ↦ h i
    _ = ∑ i ∈ s, u i ^ 2 + 2 * ∑ i ∈ s, ∑ μ ∈ t, D μ * (u i * c μ i)
          + ∑ i ∈ s, ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * (c μ i * c μ' i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i ∈ s, u i ^ 2 + 2 * ∑ μ ∈ t, D μ * ∑ i ∈ s, u i * c μ i
          + ∑ μ ∈ t, ∑ μ' ∈ t, D μ * D μ' * ∑ i ∈ s, c μ i * c μ' i := by rw [hA, hB]

/-! ## GR3. The quadratic form of a cell -/

/-- `GR3` (`cell_quadratic`). THE QUADRATIC FORM OF A CELL: for the values `a` of a coarse
field on the four links of a coarse site and four numbers `D`, the sum over the 64 links of
the cell of the square of `a ν / 8 + Σ_μ rowCoef μ b ν * D μ` is
`(1/4) Σ a² - (1/8) Σ a D + (17/144) Σ D² - (25/1152) (Σ D)²`. -/
theorem cell_quadratic (a D : Fin 4 → ℝ) :
    ∑ p : Cube 4 × Fin 4, (a p.2 / 8 + ∑ μ : Fin 4, rowCoef μ p.1 p.2 * D μ) ^ 2
      = 1 / 4 * ∑ ν : Fin 4, a ν ^ 2 - 1 / 8 * ∑ μ : Fin 4, a μ * D μ
        + 17 / 144 * ∑ μ : Fin 4, D μ ^ 2 - 25 / 1152 * (∑ μ : Fin 4, D μ) ^ 2 := by
  rw [sum_sq_affine Finset.univ Finset.univ (fun p : Cube 4 × Fin 4 ↦ a p.2 / 8)
    (fun μ p ↦ rowCoef μ p.1 p.2) D]
  have hcard : (Finset.univ : Finset (Cube 4)).card = 16 := by decide
  have h1 : ∑ p : Cube 4 × Fin 4, (a p.2 / 8) ^ 2 = 1 / 4 * ∑ ν : Fin 4, a ν ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    push_cast
    ring
  have h2 : ∀ μ : Fin 4, ∑ p : Cube 4 × Fin 4, a p.2 / 8 * rowCoef μ p.1 p.2 = -(a μ / 16) := by
    intro μ
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_rowCoef_corner]
    rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (fun h ↦ absurd (Finset.mem_univ μ) h)]
    simp only [↓reduceIte]
    ring
  have h3 : ∀ μ μ' : Fin 4, ∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2 * rowCoef μ' p.1 p.2
      = if μ = μ' then 37 / 384 else -(25 / 1152) := by
    intro μ μ'
    rw [Fintype.sum_prod_type]
    exact sum_rowCoef_mul μ μ'
  simp only [h1, h2, h3]
  simp only [Fin.sum_univ_four]
  norm_num
  ring


/-! ## GR4. The adjoint of the centred reading on real fields, and its bound -/

section Adjoint

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- `GR4` (`centredAdjR`). The adjoint of the centred reading on a real field of the coarse
links: on the fine link of the direction `ν` at the corner `b` of the block of `y` it is
`Y y ν / 8 + Σ_μ rowCoef μ b ν * (Y y μ - Y (y - e_μ) μ)`. -/
noncomputable def centredAdjR (Y : Torus4D N → Fin 4 → ℝ)
    (e : LinkTorus4D (fun μ ↦ 2 * N μ)) : ℝ :=
  Y ((blockSiteEquiv (N := N)).symm e.1).1 e.2 / 8
    + ∑ μ : Fin 4, rowCoef μ ((blockSiteEquiv (N := N)).symm e.1).2 e.2
        * (Y ((blockSiteEquiv (N := N)).symm e.1).1 μ
            - Y ((stepEquiv μ).symm ((blockSiteEquiv (N := N)).symm e.1).1) μ)

/-- `GR4` (`centredAdjR_block`). The adjoint at a link of a block. -/
theorem centredAdjR_block (Y : Torus4D N → Fin 4 → ℝ) (y : Torus4D N) (b : Cube 4)
    (ν : Fin 4) :
    centredAdjR Y (blockSiteEquiv (y, b), ν)
      = Y y ν / 8 + ∑ μ : Fin 4, rowCoef μ b ν * (Y y μ - Y ((stepEquiv μ).symm y) μ) := by
  simp only [centredAdjR, Equiv.symm_apply_apply]

/-- `GR4` (`sum_fine_links_eq`). A sum over the links of the fine box is a sum over the blocks
and the 64 links of a block. -/
theorem sum_fine_links_eq (g : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), g e
      = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4, g (blockSiteEquiv (y, p.1), p.2) := by
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv (N := N)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- `GR4` (`sum_centredAdjR_sq_le`). THE ADJOINT OF THE CENTRED READING HAS THE SQUARED NORM AT
MOST `17 / 36`. -/
theorem sum_centredAdjR_sq_le (Y : Torus4D N → Fin 4 → ℝ) :
    ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), centredAdjR Y e ^ 2
      ≤ 17 / 36 * ∑ y : Torus4D N, ∑ μ : Fin 4, Y y μ ^ 2 := by
  have hre : ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), centredAdjR Y e ^ 2
      = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4,
          (Y y p.2 / 8 + ∑ μ : Fin 4, rowCoef μ p.1 p.2
            * (Y y μ - Y ((stepEquiv μ).symm y) μ)) ^ 2 := by
    rw [sum_fine_links_eq]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [centredAdjR_block]
  have hpt : ∀ y : Torus4D N, ∑ p : Cube 4 × Fin 4,
        (Y y p.2 / 8 + ∑ μ : Fin 4, rowCoef μ p.1 p.2
          * (Y y μ - Y ((stepEquiv μ).symm y) μ)) ^ 2
      ≤ ∑ μ : Fin 4, (43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2) := by
    intro y
    have hq := cell_quadratic (Y y) (fun μ ↦ Y y μ - Y ((stepEquiv μ).symm y) μ)
    have hκ : 0 ≤ 25 / 1152 * (∑ μ : Fin 4, (Y y μ - Y ((stepEquiv μ).symm y) μ)) ^ 2 := by
      positivity
    have hμ : ∀ μ : Fin 4, 1 / 4 * Y y μ ^ 2
          - 1 / 8 * (Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ))
          + 17 / 144 * (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2
        ≤ 43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2 := by
      intro μ
      nlinarith [sq_nonneg (Y y μ + Y ((stepEquiv μ).symm y) μ)]
    have hs : ∑ μ : Fin 4, (1 / 4 * Y y μ ^ 2
          - 1 / 8 * (Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ))
          + 17 / 144 * (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2)
        ≤ ∑ μ : Fin 4, (43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2) :=
      Finset.sum_le_sum fun μ _ ↦ hμ μ
    have hL : ∑ μ : Fin 4, (1 / 4 * Y y μ ^ 2
          - 1 / 8 * (Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ))
          + 17 / 144 * (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2)
        = 1 / 4 * ∑ ν : Fin 4, Y y ν ^ 2
          - 1 / 8 * ∑ μ : Fin 4, Y y μ * (Y y μ - Y ((stepEquiv μ).symm y) μ)
          + 17 / 144 * ∑ μ : Fin 4, (Y y μ - Y ((stepEquiv μ).symm y) μ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
    rw [hq]
    linarith
  have hb : ∀ μ : Fin 4, ∑ y : Torus4D N, Y ((stepEquiv μ).symm y) μ ^ 2
      = ∑ y : Torus4D N, Y y μ ^ 2 :=
    fun μ ↦ Equiv.sum_comp (stepEquiv μ).symm (fun y ↦ Y y μ ^ 2)
  have h1 : ∑ y : Torus4D N, ∑ μ : Fin 4, Y ((stepEquiv μ).symm y) μ ^ 2
      = ∑ y : Torus4D N, ∑ μ : Fin 4, Y y μ ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ ↦ hb μ
  calc ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), centredAdjR Y e ^ 2
      = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4,
          (Y y p.2 / 8 + ∑ μ : Fin 4, rowCoef μ p.1 p.2
            * (Y y μ - Y ((stepEquiv μ).symm y) μ)) ^ 2 := hre
    _ ≤ ∑ y : Torus4D N, ∑ μ : Fin 4,
          (43 / 144 * Y y μ ^ 2 + 25 / 144 * Y ((stepEquiv μ).symm y) μ ^ 2) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = 43 / 144 * ∑ y : Torus4D N, ∑ μ : Fin 4, Y y μ ^ 2
          + 25 / 144 * ∑ y : Torus4D N, ∑ μ : Fin 4, Y ((stepEquiv μ).symm y) μ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 17 / 36 * ∑ y : Torus4D N, ∑ μ : Fin 4, Y y μ ^ 2 := by
        rw [h1]
        ring

end Adjoint


/-! ## GR5. The centred reading on real fields, and its duality with the adjoint -/

section Reading

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- `GR5` (`centredReadR`). The centred reading at the identity on a real field of the fine
links, as rows: one eighth of the sum of the field of the direction `μ` over the sixteen sites
of the block, plus the row `rowCoef μ` on the differences of the field between the block of `y`
and the block of its neighbour along `μ`. -/
noncomputable def centredReadR (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) (y : Torus4D N)
    (μ : Fin 4) : ℝ :=
  (∑ ε : Cube 4, x (blockSiteEquiv (y, ε), μ)) / 8
    + ∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2
        * (x (blockSiteEquiv (y, p.1), p.2) - x (blockSiteEquiv (stepTorus y μ, p.1), p.2))

/-- `GR5` (`sum_pair_comm`). A pairing through a kernel, read from either side. -/
theorem sum_pair_comm {I : Type*} [Fintype I] (k : Fin 4 → I → ℝ) (f : I → ℝ)
    (g : Fin 4 → ℝ) :
    ∑ μ : Fin 4, (∑ i : I, k μ i * f i) * g μ = ∑ i : I, f i * ∑ μ : Fin 4, k μ i * g μ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring

/-- `GR5` (`duality_dir`). The part of the pairing along the direction, at one block. -/
theorem duality_dir (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) (Y : Torus4D N → Fin 4 → ℝ)
    (y : Torus4D N) :
    ∑ μ : Fin 4, (∑ ε : Cube 4, x (blockSiteEquiv (y, ε), μ)) / 8 * Y y μ
      = ∑ p : Cube 4 × Fin 4, x (blockSiteEquiv (y, p.1), p.2) * (Y y p.2 / 8) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ε _ ↦ by ring

/-- `GR5` (`duality_shift`). The part of the pairing at the block of the neighbour along
`μ`, summed over the blocks, is the pairing at the block itself with the coarse field stepped
back along `μ`. -/
theorem duality_shift (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) (Y : Torus4D N → Fin 4 → ℝ)
    (μ : Fin 4) :
    ∑ y : Torus4D N, (∑ p : Cube 4 × Fin 4,
        rowCoef μ p.1 p.2 * x (blockSiteEquiv (stepTorus y μ, p.1), p.2)) * Y y μ
      = ∑ y : Torus4D N,
        (∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2 * x (blockSiteEquiv (y, p.1), p.2))
          * Y ((stepEquiv μ).symm y) μ := by
  have h := Equiv.sum_comp (stepEquiv (M := N) μ)
    (fun y ↦ (∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2 * x (blockSiteEquiv (y, p.1), p.2))
      * Y ((stepEquiv μ).symm y) μ)
  rw [← h]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have e1 : (stepEquiv (M := N) μ).symm ((stepEquiv (M := N) μ) y) = y :=
    Equiv.symm_apply_apply _ _
  have e2 : (stepEquiv (M := N) μ) y = stepTorus y μ := rfl
  simp only [e1]
  rw [e2]

/-- `GR5` (`duality_trans`). The transported part of the pairing. -/
theorem duality_trans (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) (Y : Torus4D N → Fin 4 → ℝ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, (∑ p : Cube 4 × Fin 4,
        rowCoef μ p.1 p.2 * x (blockSiteEquiv (stepTorus y μ, p.1), p.2)) * Y y μ
      = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4, x (blockSiteEquiv (y, p.1), p.2)
          * ∑ μ : Fin 4, rowCoef μ p.1 p.2 * Y ((stepEquiv μ).symm y) μ := by
  rw [Finset.sum_comm]
  have h : ∀ μ : Fin 4, ∑ y : Torus4D N, (∑ p : Cube 4 × Fin 4,
        rowCoef μ p.1 p.2 * x (blockSiteEquiv (stepTorus y μ, p.1), p.2)) * Y y μ
      = ∑ y : Torus4D N,
        (∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2 * x (blockSiteEquiv (y, p.1), p.2))
          * Y ((stepEquiv μ).symm y) μ := fun μ ↦ duality_shift x Y μ
  rw [Finset.sum_congr rfl fun μ _ ↦ h μ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦
    sum_pair_comm (I := Cube 4 × Fin 4) (fun μ p ↦ rowCoef μ p.1 p.2)
      (fun p ↦ x (blockSiteEquiv (y, p.1), p.2)) (fun μ ↦ Y ((stepEquiv μ).symm y) μ)

/-- `GR5` (`duality_left`). The pairing of the centred reading with a coarse field, in three
parts. -/
theorem duality_left (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) (Y : Torus4D N → Fin 4 → ℝ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ * Y y μ
      = ∑ y : Torus4D N, ∑ μ : Fin 4,
          (∑ ε : Cube 4, x (blockSiteEquiv (y, ε), μ)) / 8 * Y y μ
        + ∑ y : Torus4D N, ∑ μ : Fin 4, (∑ p : Cube 4 × Fin 4,
            rowCoef μ p.1 p.2 * x (blockSiteEquiv (y, p.1), p.2)) * Y y μ
        - ∑ y : Torus4D N, ∑ μ : Fin 4, (∑ p : Cube 4 × Fin 4,
            rowCoef μ p.1 p.2 * x (blockSiteEquiv (stepTorus y μ, p.1), p.2)) * Y y μ := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have e : ∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2
        * (x (blockSiteEquiv (y, p.1), p.2) - x (blockSiteEquiv (stepTorus y μ, p.1), p.2))
      = ∑ p : Cube 4 × Fin 4, rowCoef μ p.1 p.2 * x (blockSiteEquiv (y, p.1), p.2)
        - ∑ p : Cube 4 × Fin 4,
            rowCoef μ p.1 p.2 * x (blockSiteEquiv (stepTorus y μ, p.1), p.2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ mul_sub _ _ _
  unfold centredReadR
  rw [e, add_mul, sub_mul, add_sub_assoc]

/-- `GR5` (`duality_right`). The pairing of a fine field with the adjoint of a coarse field,
in three parts. -/
theorem duality_right (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) (Y : Torus4D N → Fin 4 → ℝ) :
    ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e * centredAdjR Y e
      = ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4,
          x (blockSiteEquiv (y, p.1), p.2) * (Y y p.2 / 8)
        + ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4, x (blockSiteEquiv (y, p.1), p.2)
            * ∑ μ : Fin 4, rowCoef μ p.1 p.2 * Y y μ
        - ∑ y : Torus4D N, ∑ p : Cube 4 × Fin 4, x (blockSiteEquiv (y, p.1), p.2)
            * ∑ μ : Fin 4, rowCoef μ p.1 p.2 * Y ((stepEquiv μ).symm y) μ := by
  rw [sum_fine_links_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have e : ∑ μ : Fin 4, rowCoef μ p.1 p.2 * (Y y μ - Y ((stepEquiv μ).symm y) μ)
      = ∑ μ : Fin 4, rowCoef μ p.1 p.2 * Y y μ
        - ∑ μ : Fin 4, rowCoef μ p.1 p.2 * Y ((stepEquiv μ).symm y) μ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ mul_sub _ _ _
  rw [centredAdjR_block, e, mul_add, mul_sub, add_sub_assoc]

/-- `GR5` (`centred_duality`). THE ADJOINT: the pairing of the centred reading of a fine field
with a coarse field is the pairing of the fine field with `centredAdjR` of the coarse
field. -/
theorem centred_duality (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ)
    (Y : Torus4D N → Fin 4 → ℝ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ * Y y μ
      = ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e * centredAdjR Y e := by
  have hB : ∀ y : Torus4D N,
      ∑ μ : Fin 4, (∑ p : Cube 4 × Fin 4,
          rowCoef μ p.1 p.2 * x (blockSiteEquiv (y, p.1), p.2)) * Y y μ
        = ∑ p : Cube 4 × Fin 4, x (blockSiteEquiv (y, p.1), p.2)
            * ∑ μ : Fin 4, rowCoef μ p.1 p.2 * Y y μ :=
    fun y ↦ sum_pair_comm (I := Cube 4 × Fin 4) (fun μ p ↦ rowCoef μ p.1 p.2)
      (fun p ↦ x (blockSiteEquiv (y, p.1), p.2)) (Y y)
  rw [duality_left, duality_right, duality_trans,
    Finset.sum_congr rfl fun y _ ↦ duality_dir x Y y,
    Finset.sum_congr rfl fun y _ ↦ hB y]

/-- `GR5` (`sum_centredReadR_sq_le`). THE CENTRED READING AT THE IDENTITY IS A CONTRACTION ON
REAL FIELDS, with the squared norm at most `17 / 36`. -/
theorem sum_centredReadR_sq_le (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ ^ 2
      ≤ 17 / 36 * ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  have hd : q = ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ),
      x e * centredAdjR (fun y μ ↦ centredReadR x y μ) e := by
    rw [hq, ← centred_duality x (fun y μ ↦ centredReadR x y μ)]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦ sq _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (LinkTorus4D (fun μ ↦ 2 * N μ))) x
    (centredAdjR (fun y μ ↦ centredReadR x y μ))
  have hadj := sum_centredAdjR_sq_le (fun y μ ↦ centredReadR x y μ)
  rw [← hd, ← hS] at hcs
  rw [← hq] at hadj
  have hmain : q ^ 2 ≤ S * (17 / 36 * q) :=
    hcs.trans (mul_le_mul_of_nonneg_left hadj hS0)
  rw [← hq, ← hS]
  by_contra hcon
  have hlt : 17 / 36 * S < q := not_le.mp hcon
  have hqpos : 0 < q := lt_of_le_of_lt (by positivity) hlt
  have h2 := mul_lt_mul_of_pos_right hlt hqpos
  nlinarith

end Reading

/-! ## GR6. The centred reading of matrix fields is a contraction -/

section MatrixFields

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}

/-- `GR6` (`sum_comm_two_two`). Two pairs of sums exchanged. -/
theorem sum_comm_two_two {A B C E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (F : A → B → C → E → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, F a b c e
      = ∑ a, ∑ c, ∑ b, ∑ e, F a b c e := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ e, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, F a b c e :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- `GR6` (`centredReading_apply`). An entry of the centred reading of a matrix field. -/
theorem centredReading_apply
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (i j : Fin d) :
    centredReading X y μ i j
      = ((1 / 8 : ℝ) : ℂ) * ∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ) i j
        + ∑ b : Cube 4, ∑ ν : Fin 4, (((rowR μ b ν : ℝ) / 384 : ℝ) : ℂ)
            * (X (blockSiteEquiv (y, b), ν) i j
                - X (blockSiteEquiv (stepTorus y μ, b), ν) i j) := by
  unfold centredReading
  rw [centredTransport_eq_rows]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, cellDiff,
    Matrix.sub_apply]

/-- `GR6` (`centredReading_re`). The real part of an entry of the centred reading is the
centred reading of the real parts of the entries. -/
theorem centredReading_re
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (i j : Fin d) :
    (centredReading X y μ i j).re = centredReadR (fun e ↦ (X e i j).re) y μ := by
  rw [centredReading_apply]
  unfold centredReadR rowCoef
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.sub_re,
    Fintype.sum_prod_type]
  ring

/-- `GR6` (`centredReading_im`). The same for the imaginary parts. -/
theorem centredReading_im
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (i j : Fin d) :
    (centredReading X y μ i j).im = centredReadR (fun e ↦ (X e i j).im) y μ := by
  rw [centredReading_apply]
  unfold centredReadR rowCoef
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum, Complex.sub_im,
    Fintype.sum_prod_type]
  ring

/-- `GR6` (`sum_centredReading_le`). THE CENTRED STAPLED READING AT THE IDENTITY IS A
CONTRACTION: `Σ_{y, μ} ‖centredReading X y μ‖² ≤ (17 / 36) ‖X‖²` on every periodic box of four
dimensions with even sides. -/
theorem sum_centredReading_le [∀ μ, NeZero (2 * N μ)]
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredReading X y μ)
      ≤ 17 / 36 * linkL2NormSq X := by
  have hL : ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredReading X y μ)
      = ∑ i : Fin d, ∑ j : Fin d,
          (∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR (fun e ↦ (X e i j).re) y μ ^ 2
            + ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR (fun e ↦ (X e i j).im) y μ ^ 2) := by
    unfold frobNormSqC
    simp only [centredReading_re, centredReading_im]
    rw [sum_comm_two_two]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_add_distrib]
  have hR : linkL2NormSq X = ∑ i : Fin d, ∑ j : Fin d,
      (∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), (X e i j).re ^ 2
        + ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), (X e i j).im ^ 2) := by
    unfold linkL2NormSq frobNormSqC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_add_distrib]
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := sum_centredReadR_sq_le (fun e ↦ (X e i j).re)
  have h2 := sum_centredReadR_sq_le (fun e ↦ (X e i j).im)
  linarith

end MatrixFields

end Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
