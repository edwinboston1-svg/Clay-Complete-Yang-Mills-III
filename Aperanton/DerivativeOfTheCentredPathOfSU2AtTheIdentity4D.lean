/-
  Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
  The derivative at the unit field of the centred path of SU(2), with its remainder: at every
  field of SU(2) whose links deviate from the unit by at most `m` in the Frobenius norm, the
  matrix of the block centre is the unit plus the linear centre of the deviations up to
  `16 m²`, the matrix of a centred path is the unit plus its linear part up to `181 m²`, and
  the action of the centred kernel is the action of the centred paths.
-/
import Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D
import Aperanton.CovariantStapledHessianWeld4D

set_option linter.style.header false

/-!
# The derivative of the centred path of SU(2) at the identity

## What it binds
Root 469's transports and stapled paths (`fwdTransPath`, `stapledPathHolonomy`,
`stapledLinkAct`), root 485's linear transports (`linFwdTrans`, `linStapledPath`,
`linStapledAvg`), root 530's cell means (`cellLongWireAvg`, `cellFwdTransAvg`,
`linStapledAvg_cell_long_trans_decomp`), root 1535's block centre (`cellMean`, `cellSkew`,
`centreMat`, `blockCentre`), the library's norm `frobNorm` and its continuous unitary
representations `ContUnitaryRep`, with `su2FundRep` for SU(2).

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step, item 1 of its section 2
(differentiate the actual centred path kernel, identify the rows); that order names the
equality between the enumerated rows and the derivative of the actual group expression as a
statement to be entered. This module holds the derivative of the actual group expression: the
block centre of root 1535 and the centred path between two block centres, at every field of
SU(2), in the coordinates of the deviations `ρ (U e) - 1` of the links, with remainders of the
second order (`blockCentre_lin`, `centredPath_lin`, `centredPathMean_lin`); the linear part in
the rows of that order, `M_μ X_y + (T_μ - B) (X_y - X_{y+μ})` (`centredLin_eq_rows`); and the
identity that makes the centred path the variable of the centred kernel
(`stapledLinkAct_centredField`). The module `CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D`
identifies the linear part with the centred reading of root 1544.

## What it proves
* `DK1` (`dev_mul_le`, `lin_mul_le`, `dev_star`, `dev_add_star_le`, `lin_star_le`,
  `real_smul_eq`). Products of unitary matrices in the coordinates of their deviations:
  `u v - 1 - (a + b) = (u - 1 - a) + u (v - 1 - b) + (u - 1) b`, so the remainder of a product
  is the two remainders and the deviation of the left factor times the linear part of the
  right one; `(u - 1) + (u - 1)ᴴ = -(u - 1)ᴴ (u - 1)`, so the adjoint changes the sign of the
  linear part at the price of its Hermitian part.
* `DK2` (`rho_mem`, `dev`, `condStepHol_dev`, `four_group_lin`, `fwdTransPath_lin`,
  `staple_group_lin`, `stapledPathHolonomy_lin`). For every group with a continuous unitary
  representation and every field with deviations at most `m`: the matrix of a transport of a
  cell is the unit plus the linear transport of the deviations up to `6 m²`; the matrix of a
  stapled path is the unit plus the linear stapled path of the deviations up to `49 m²`.
* `DK3` (`pathAvg`, `pathAvg_add`, `pathAvg_sub`, `pathAvg_conjTranspose`, `pathAvg_const`,
  `frobNorm_pathAvg_le`, `card_ends`, `card_face_ends`). Means over a set of ends and the 24
  orders.
* `DK4` (`cellLin`, `cellMean_eq`, `cellMean_lin`, `cellSkew_lin`, `frobInner_self_eq_fsq`,
  `blockCentre_lin`). THE BLOCK CENTRE TO THE FIRST ORDER: the mean of the 384 transports is
  the unit plus the linear centre `cellLin` of the deviations up to `6 m²`, its skew part is
  `cellLin` up to `8 m²`, and the matrix of the block centre is the unit plus `cellLin` up to
  `16 m²`, with the deviation at most `4 m`.
* `DK5` (`centre_group_lin`, `centredPath`, `centredLinPath`, `centredPath_lin`, `centredLin`,
  `linStapledAvg_eq`, `centredPathMean`, `centredPathMean_lin`, `centredLin_eq_rows`). THE
  DERIVATIVE OF THE CENTRED PATH: `centredPath U ℓ η σ` is the stapled path between the block
  centres at the two ends of the coarse link; its matrix is the unit plus
  `linStapledPath - cellLin (start) + cellLin (end)` on the deviations up to `181 m²`, and so
  is the mean of the 192 centred paths, with the linear centred reading `centredLin`;
  `centredLin` is the mean over the sixteen links of the direction plus the mean transport
  along the eight wires minus the linear centre, at the block minus at its neighbour.
* `DK6` (`stapledLinkAct_centred`, `stapledLinkAct_centredField`). For a class function, the
  action of a coarse link at the coarse field transformed by the block centres is the mean
  over the 192 centred paths of the class function at the inverse of the path times the coarse
  value.

## The argument
A conditional step has the deviation of its link or zero, with no remainder (`condStepHol_dev`);
four factors give `1 + 2 + 3 = 6` products of deviations; a stapled path is an outward
transport, two links and the inverse of a return transport, `49 = 15 + 10 + 6·4`. The matrix of
the block centre is `(1 + S)/q` with `S` the skew part of the mean and `q = √(1 + ‖S‖²/2)`:
`H - 1 - S = (1 - q) H`, `‖H‖ ≤ 2` and `q - 1 ≤ ‖S‖²/4` give the remainder `‖S‖²/2`; `S` is
traceless, so `‖H - 1‖² = 4 (1 - 1/q) ≤ ‖S‖²`. A centred path is the inverse of a centre, a
path and a centre: `181 = (16 + 4) + 49 + 4·10 + 16 + 14·4`.

## From which hypotheses
None beyond what each names; no smallness of `m` is asked.

## The constants at the values the hypotheses force
The deviation of a centred path is at most `18 m` and so is its linear part; the remainder
`181 m²` is below `18 m` for `m < 18/181 = 0.0994`.

## The domain of the theorems
`DK1` to `DK3`: every matrix size, every group with a continuous unitary representation.
`DK4`, `DK5`: every field of SU(2) on every pair of boxes. `DK6`: every group and every class
function.
-/

set_option autoImplicit false

open Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.CovariantStapledHessianWeld4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

namespace Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D

/-! ## DK1. Products of unitary matrices in the coordinates of their deviations -/

section Unitary

variable {d : ℕ}

/-- A unitary factor on the left keeps the norm: `frobNorm_unitary_mul_left` of the library,
with the membership as a hypothesis. -/
private theorem frobNorm_mem_mul {u : Matrix (Fin d) (Fin d) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (u * A) = frobNorm A :=
  frobNorm_unitary_mul_left ⟨u, hu⟩ A

/-- `DK1` (`dev_mul_le`). The deviation of a product with a unitary left factor. -/
theorem dev_mul_le {u : Matrix (Fin d) (Fin d) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (v : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (u * v - 1) ≤ frobNorm (u - 1) + frobNorm (v - 1) := by
  have h : u * v - 1 = (u - 1) + u * (v - 1) := by noncomm_ring
  rw [h]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_mem_mul hu]

/-- `DK1` (`lin_mul_le`). THE PRODUCT RULE: the remainder of a product after the sum of two
linear parts is the two remainders and the deviation of the left factor times the linear part
of the right factor. -/
theorem lin_mul_le {u : Matrix (Fin d) (Fin d) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (v a b : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (u * v - 1 - (a + b))
      ≤ frobNorm (u - 1 - a) + frobNorm (v - 1 - b) + frobNorm (u - 1) * frobNorm b := by
  have h : u * v - 1 - (a + b) = (u - 1 - a) + u * (v - 1 - b) + (u - 1) * b := by
    noncomm_ring
  rw [h]
  refine (frobNorm_add_le _ _).trans ?_
  refine add_le_add ((frobNorm_add_le _ _).trans ?_) (frobNorm_mul_le _ _)
  rw [frobNorm_mem_mul hu]

/-- `DK1` (`dev_star`). The adjoint has the deviation of the matrix. -/
theorem dev_star (u : Matrix (Fin d) (Fin d) ℂ) : frobNorm (uᴴ - 1) = frobNorm (u - 1) := by
  have h : uᴴ - 1 = (u - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [h, frobNorm_conjTranspose]

/-- `DK1` (`dev_add_star_le`). The Hermitian part of the deviation of a unitary matrix is of
the second order: `(u - 1) + (u - 1)ᴴ = -(u - 1)ᴴ (u - 1)`. -/
theorem dev_add_star_le {u : Matrix (Fin d) (Fin d) ℂ} (hu : uᴴ * u = 1) :
    frobNorm ((u - 1) + (u - 1)ᴴ) ≤ frobNorm (u - 1) ^ 2 := by
  have h : (u - 1) + (u - 1)ᴴ = -((u - 1)ᴴ * (u - 1)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    have h2 : (uᴴ - 1) * (u - 1) = uᴴ * u - uᴴ - u + 1 := by noncomm_ring
    rw [h2, hu]
    abel
  rw [h, frobNorm_neg]
  refine (frobNorm_mul_le _ _).trans ?_
  rw [frobNorm_conjTranspose, sq]

/-- `DK1` (`lin_star_le`). THE RULE OF THE ADJOINT: the linear part changes its sign, and the
remainder grows by the Hermitian part of the linear part. -/
theorem lin_star_le (u a : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (uᴴ - 1 - (-a)) ≤ frobNorm (u - 1 - a) + frobNorm (a + aᴴ) := by
  have h : uᴴ - 1 - (-a) = (u - 1 - a)ᴴ + (a + aᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    abel
  rw [h]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_conjTranspose]

/-- `DK1` (`real_smul_eq`). A real multiple of a complex matrix, in its two writings. -/
theorem real_smul_eq (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : r • M = ((r : ℝ) : ℂ) • M := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

end Unitary

/-! ## DK2. Words of a field in a unitary representation -/

section Words

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
  {Nf Nc : Fin 4 → ℕ}

/-- `DK2` (`rho_mem`). The matrices of the representation are unitary. -/
theorem rho_mem (g : G) : R.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (R.ρ_unitary g)

/-- `DK2` (`dev`). THE DEVIATION of a field of the group from the unit field, in the carrier
of the representation. -/
def dev (U : Link4D Nf → G) : Link4D Nf → Matrix (Fin d) (Fin d) ℂ := fun e ↦ R.ρ (U e) - 1

/-- `DK2` (`condStepHol_dev`). The deviation of a conditional step is the conditional step of
the deviations: no remainder. -/
theorem condStepHol_dev (U : Link4D Nf → G) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    R.ρ (condStepHol U y ν b) - 1 = linCondStep (dev R U) y ν b := by
  cases b
  · simp [condStepHol, linCondStep, R.ρ_one]
  · simp [condStepHol, linCondStep, dev]

/-- `DK2` (`four_group_lin`). FOUR FACTORS: the matrix of a product of four elements whose
deviations are at most `m` is the unit plus the sum of the four deviations up to `6 m²`; its
deviation is at most `4 m`; the sum of the deviations is at most `4 m`, and its Hermitian part
at most `4 m²`. -/
theorem four_group_lin (g₀ g₁ g₂ g₃ : G) {m : ℝ} (hm0 : 0 ≤ m)
    (b₀ : frobNorm (R.ρ g₀ - 1) ≤ m) (b₁ : frobNorm (R.ρ g₁ - 1) ≤ m)
    (b₂ : frobNorm (R.ρ g₂ - 1) ≤ m) (b₃ : frobNorm (R.ρ g₃ - 1) ≤ m) :
    frobNorm (R.ρ (g₀ * g₁ * g₂ * g₃) - 1
        - ((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1) + (R.ρ g₃ - 1))) ≤ 6 * m ^ 2 ∧
      frobNorm (R.ρ (g₀ * g₁ * g₂ * g₃) - 1) ≤ 4 * m ∧
      frobNorm ((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1) + (R.ρ g₃ - 1)) ≤ 4 * m ∧
      frobNorm (((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1) + (R.ρ g₃ - 1))
        + ((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1) + (R.ρ g₃ - 1))ᴴ) ≤ 4 * m ^ 2 := by
  have h₀ := rho_mem R g₀
  have h01 : R.ρ g₀ * R.ρ g₁ ∈ Matrix.unitaryGroup (Fin d) ℂ := mul_mem h₀ (rho_mem R g₁)
  have h012 : R.ρ g₀ * R.ρ g₁ * R.ρ g₂ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    mul_mem h01 (rho_mem R g₂)
  have d01 : frobNorm (R.ρ g₀ * R.ρ g₁ - 1) ≤ 2 * m :=
    (dev_mul_le h₀ _).trans (by linarith)
  have d012 : frobNorm (R.ρ g₀ * R.ρ g₁ * R.ρ g₂ - 1) ≤ 3 * m :=
    (dev_mul_le h01 _).trans (by linarith)
  have d0123 : frobNorm (R.ρ g₀ * R.ρ g₁ * R.ρ g₂ * R.ρ g₃ - 1) ≤ 4 * m :=
    (dev_mul_le h012 _).trans (by linarith)
  have z : ∀ u : Matrix (Fin d) (Fin d) ℂ, frobNorm (u - 1 - (u - 1)) = 0 := fun u ↦ by
    rw [sub_self, frobNorm_zero]
  have l01 : frobNorm (R.ρ g₀ * R.ρ g₁ - 1 - ((R.ρ g₀ - 1) + (R.ρ g₁ - 1))) ≤ m ^ 2 := by
    refine (lin_mul_le h₀ _ _ _).trans ?_
    rw [z, z]
    nlinarith [mul_le_mul b₀ b₁ (frobNorm_nonneg _) hm0]
  have l012 : frobNorm (R.ρ g₀ * R.ρ g₁ * R.ρ g₂ - 1
      - ((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1))) ≤ 3 * m ^ 2 := by
    refine (lin_mul_le h01 _ _ _).trans ?_
    rw [z]
    nlinarith [mul_le_mul d01 b₂ (frobNorm_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * m)]
  have s : ∀ g : G, frobNorm (R.ρ g - 1) ≤ m →
      frobNorm ((R.ρ g - 1) + (R.ρ g - 1)ᴴ) ≤ m ^ 2 := fun g hg ↦
    (dev_add_star_le (R.ρ_conjTranspose_mul g)).trans (pow_le_pow_left₀ (frobNorm_nonneg _) hg 2)
  rw [R.ρ_mul, R.ρ_mul, R.ρ_mul]
  refine ⟨?_, d0123, ?_, ?_⟩
  · refine (lin_mul_le h012 _ _ _).trans ?_
    rw [z]
    nlinarith [mul_le_mul d012 b₃ (frobNorm_nonneg _) (by linarith : (0 : ℝ) ≤ 3 * m)]
  · refine (frobNorm_add_le _ _).trans ?_
    have h1 := frobNorm_add_le ((R.ρ g₀ - 1) + (R.ρ g₁ - 1)) (R.ρ g₂ - 1)
    have h2 := frobNorm_add_le (R.ρ g₀ - 1) (R.ρ g₁ - 1)
    linarith
  · have e : ((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1) + (R.ρ g₃ - 1))
          + ((R.ρ g₀ - 1) + (R.ρ g₁ - 1) + (R.ρ g₂ - 1) + (R.ρ g₃ - 1))ᴴ
        = (((R.ρ g₀ - 1) + (R.ρ g₀ - 1)ᴴ) + ((R.ρ g₁ - 1) + (R.ρ g₁ - 1)ᴴ)
            + ((R.ρ g₂ - 1) + (R.ρ g₂ - 1)ᴴ)) + ((R.ρ g₃ - 1) + (R.ρ g₃ - 1)ᴴ) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add]
      abel
    rw [e]
    refine (frobNorm_add_le _ _).trans ?_
    have h1 := frobNorm_add_le (((R.ρ g₀ - 1) + (R.ρ g₀ - 1)ᴴ) + ((R.ρ g₁ - 1) + (R.ρ g₁ - 1)ᴴ))
      ((R.ρ g₂ - 1) + (R.ρ g₂ - 1)ᴴ)
    have h2 := frobNorm_add_le ((R.ρ g₀ - 1) + (R.ρ g₀ - 1)ᴴ) ((R.ρ g₁ - 1) + (R.ρ g₁ - 1)ᴴ)
    linarith [s g₀ b₀, s g₁ b₁, s g₂ b₂, s g₃ b₃]

/-- `DK2` (`fwdTransPath_lin`). A TRANSPORT OF A CELL: at every field whose deviations are at
most `m`, the matrix of the transport is the unit plus the linear transport of the deviations
up to `6 m²`. -/
theorem fwdTransPath_lin {U : Link4D Nf → G} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev R U e) ≤ m) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    frobNorm (R.ρ (fwdTransPath U z η σ) - 1 - linFwdTrans (dev R U) z η σ) ≤ 6 * m ^ 2 ∧
      frobNorm (R.ρ (fwdTransPath U z η σ) - 1) ≤ 4 * m ∧
      frobNorm (linFwdTrans (dev R U) z η σ) ≤ 4 * m ∧
      frobNorm (linFwdTrans (dev R U) z η σ + (linFwdTrans (dev R U) z η σ)ᴴ) ≤ 4 * m ^ 2 := by
  have b : ∀ (y : Site4D Nf) (ν : Fin 4) (c : Bool),
      frobNorm (R.ρ (condStepHol U y ν c) - 1) ≤ m := fun y ν c ↦ by
    cases c
    · simpa [condStepHol, R.ρ_one] using hm0
    · exact hm (y, ν)
  have key := four_group_lin R
    (condStepHol U z (σ 0) (η (σ 0)))
    (condStepHol U (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
    (condStepHol U (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2)))
    (condStepHol U (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1)
      (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)))
    hm0 (b _ _ _) (b _ _ _) (b _ _ _) (b _ _ _)
  unfold fwdTransPath linFwdTrans
  dsimp only
  simp only [← condStepHol_dev]
  exact key

/-- `DK2` (`staple_group_lin`). A STAPLED WORD: an outward transport, two links and the inverse
of a return transport. -/
theorem staple_group_lin (F₁ u₁ u₂ F₂ : G) (L₁ L₂ : Matrix (Fin d) (Fin d) ℂ) {m : ℝ}
    (hm0 : 0 ≤ m)
    (f1 : frobNorm (R.ρ F₁ - 1 - L₁) ≤ 6 * m ^ 2) (f2 : frobNorm (R.ρ F₁ - 1) ≤ 4 * m)
    (f3 : frobNorm L₁ ≤ 4 * m)
    (b1 : frobNorm (R.ρ u₁ - 1) ≤ m) (b2 : frobNorm (R.ρ u₂ - 1) ≤ m)
    (k1 : frobNorm (R.ρ F₂ - 1 - L₂) ≤ 6 * m ^ 2) (k2 : frobNorm (R.ρ F₂ - 1) ≤ 4 * m)
    (k3 : frobNorm L₂ ≤ 4 * m) (k4 : frobNorm (L₂ + L₂ᴴ) ≤ 4 * m ^ 2) :
    frobNorm (R.ρ (F₁ * (u₁ * u₂) * F₂⁻¹) - 1
        - (L₁ + ((R.ρ u₁ - 1) + (R.ρ u₂ - 1)) - L₂)) ≤ 49 * m ^ 2 ∧
      frobNorm (R.ρ (F₁ * (u₁ * u₂) * F₂⁻¹) - 1) ≤ 10 * m ∧
      frobNorm (L₁ + ((R.ρ u₁ - 1) + (R.ρ u₂ - 1)) - L₂) ≤ 10 * m := by
  have hF₁ := rho_mem R F₁
  have hu₁ := rho_mem R u₁
  have hw : R.ρ F₁ * (R.ρ u₁ * R.ρ u₂) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    mul_mem hF₁ (mul_mem hu₁ (rho_mem R u₂))
  have z : ∀ u : Matrix (Fin d) (Fin d) ℂ, frobNorm (u - 1 - (u - 1)) = 0 := fun u ↦ by
    rw [sub_self, frobNorm_zero]
  have lw : frobNorm (R.ρ u₁ * R.ρ u₂ - 1 - ((R.ρ u₁ - 1) + (R.ρ u₂ - 1))) ≤ m ^ 2 := by
    refine (lin_mul_le hu₁ _ _ _).trans ?_
    rw [z, z]
    nlinarith [mul_le_mul b1 b2 (frobNorm_nonneg _) hm0]
  have dw : frobNorm (R.ρ u₁ * R.ρ u₂ - 1) ≤ 2 * m := (dev_mul_le hu₁ _).trans (by linarith)
  have aw : frobNorm ((R.ρ u₁ - 1) + (R.ρ u₂ - 1)) ≤ 2 * m :=
    (frobNorm_add_le _ _).trans (by linarith)
  have lFw : frobNorm (R.ρ F₁ * (R.ρ u₁ * R.ρ u₂) - 1
      - (L₁ + ((R.ρ u₁ - 1) + (R.ρ u₂ - 1)))) ≤ 15 * m ^ 2 := by
    refine (lin_mul_le hF₁ _ _ _).trans ?_
    nlinarith [mul_le_mul f2 aw (frobNorm_nonneg _) (by linarith : (0 : ℝ) ≤ 4 * m)]
  have dFw : frobNorm (R.ρ F₁ * (R.ρ u₁ * R.ρ u₂) - 1) ≤ 6 * m :=
    (dev_mul_le hF₁ _).trans (by linarith)
  have lI : frobNorm ((R.ρ F₂)ᴴ - 1 - (-L₂)) ≤ 10 * m ^ 2 :=
    (lin_star_le _ _).trans (by linarith)
  have dI : frobNorm ((R.ρ F₂)ᴴ - 1) ≤ 4 * m := by rw [dev_star]; exact k2
  have aI : frobNorm (-L₂) ≤ 4 * m := by rw [frobNorm_neg]; exact k3
  have e : L₁ + ((R.ρ u₁ - 1) + (R.ρ u₂ - 1)) - L₂
      = (L₁ + ((R.ρ u₁ - 1) + (R.ρ u₂ - 1))) + (-L₂) := sub_eq_add_neg _ _
  rw [R.ρ_mul, R.ρ_mul, R.ρ_mul, R.ρ_inv, e]
  refine ⟨?_, ?_, ?_⟩
  · refine (lin_mul_le hw _ _ _).trans ?_
    nlinarith [mul_le_mul dFw aI (frobNorm_nonneg _) (by linarith : (0 : ℝ) ≤ 6 * m)]
  · exact (dev_mul_le hw _).trans (by linarith)
  · refine (frobNorm_add_le _ _).trans ?_
    have h1 := frobNorm_add_le L₁ ((R.ρ u₁ - 1) + (R.ρ u₂ - 1))
    linarith

/-- `DK2` (`stapledPathHolonomy_lin`). A STAPLED PATH OF A COARSE LINK: at every field whose
deviations are at most `m`, its matrix is the unit plus the linear stapled path of the
deviations up to `49 m²`. -/
theorem stapledPathHolonomy_lin {U : Link4D Nf → G} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev R U e) ≤ m) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    frobNorm (R.ρ (stapledPathHolonomy U ℓ η σ) - 1 - linStapledPath (dev R U) ℓ η σ)
        ≤ 49 * m ^ 2 ∧
      frobNorm (R.ρ (stapledPathHolonomy U ℓ η σ) - 1) ≤ 10 * m ∧
      frobNorm (linStapledPath (dev R U) ℓ η σ) ≤ 10 * m := by
  obtain ⟨f1, f2, f3, -⟩ := fwdTransPath_lin R hm0 hm (dblSite4D ℓ.1) η σ
  obtain ⟨k1, k2, k3, k4⟩ :=
    fwdTransPath_lin R hm0 hm (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ
  unfold stapledPathHolonomy longTwoStep linStapledPath linLongTwoStep
  exact staple_group_lin R _ _ _ _ _ _ hm0 f1 f2 f3 (hm _) (hm _) k1 k2 k3 k4

end Words


/-! ## DK3. Means over the paths -/

section Means

variable {d : ℕ}

/-- `DK3` (`pathAvg`). The mean over a set of ends and the 24 orders of the four directions,
with the count `n` of its terms. -/
noncomputable def pathAvg (s : Finset (Fin 4 → Bool)) (n : ℝ)
    (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / n : ℝ) • ∑ η ∈ s, ∑ σ : Equiv.Perm (Fin 4), f η σ

theorem pathAvg_add (s : Finset (Fin 4 → Bool)) (n : ℝ)
    (f g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    pathAvg s n (fun η σ ↦ f η σ + g η σ) = pathAvg s n f + pathAvg s n g := by
  unfold pathAvg
  simp only [Finset.sum_add_distrib, smul_add]

theorem pathAvg_sub (s : Finset (Fin 4 → Bool)) (n : ℝ)
    (f g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    pathAvg s n (fun η σ ↦ f η σ - g η σ) = pathAvg s n f - pathAvg s n g := by
  unfold pathAvg
  simp only [Finset.sum_sub_distrib, smul_sub]

theorem pathAvg_conjTranspose (s : Finset (Fin 4 → Bool)) (n : ℝ)
    (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) :
    (pathAvg s n f)ᴴ = pathAvg s n (fun η σ ↦ (f η σ)ᴴ) := by
  unfold pathAvg
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_trivial]

/-- `DK3` (`pathAvg_const`). The mean of a constant, when the count is the number of terms. -/
theorem pathAvg_const (s : Finset (Fin 4 → Bool)) {n : ℝ} (hn : (s.card : ℝ) * 24 = n)
    (hn0 : n ≠ 0) (c : Matrix (Fin d) (Fin d) ℂ) : pathAvg s n (fun _ _ ↦ c) = c := by
  have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have h1 : 1 / n * (s.card : ℝ) * ((24 : ℕ) : ℝ) = 1 := by
    push_cast
    rw [mul_assoc, hn]
    exact one_div_mul_cancel hn0
  unfold pathAvg
  simp only [Finset.sum_const, Finset.card_univ, h24]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, h1, one_smul]

/-- `DK3` (`frobNorm_pathAvg_le`). A mean is bounded by a common bound of its terms. -/
theorem frobNorm_pathAvg_le (s : Finset (Fin 4 → Bool)) {n : ℝ} (hn : (s.card : ℝ) * 24 = n)
    (hn0 : 0 < n) (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ)
    {c : ℝ} (h : ∀ η σ, frobNorm (f η σ) ≤ c) : frobNorm (pathAvg s n f) ≤ c := by
  have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hpos : 0 ≤ 1 / n := div_nonneg zero_le_one hn0.le
  have h1 : frobNorm (∑ η ∈ s, ∑ σ : Equiv.Perm (Fin 4), f η σ) ≤ n * c := by
    refine (frobNorm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun η _ ↦ (frobNorm_sum_le _ _).trans
      (Finset.sum_le_sum fun σ _ ↦ h η σ)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, h24, nsmul_eq_mul]
    rw [← hn]
    push_cast
    ring
  unfold pathAvg
  rw [frobNorm_smul, abs_of_nonneg hpos]
  calc 1 / n * frobNorm (∑ η ∈ s, ∑ σ : Equiv.Perm (Fin 4), f η σ)
      ≤ 1 / n * (n * c) := mul_le_mul_of_nonneg_left h1 hpos
    _ = c := by field_simp

theorem card_ends : ((Finset.univ : Finset (Fin 4 → Bool)).card : ℝ) * 24 = 384 := by
  have h : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by decide
  rw [h]
  norm_num

theorem card_face_ends (μ : Fin 4) : ((faceOffsets4D μ).card : ℝ) * 24 = 192 := by
  rw [card_faceOffsets4D]
  norm_num

end Means

/-! ## DK4. The block centre of SU(2) to the first order -/

section SU2

variable {Nc Nf : Fin 4 → ℕ}

/-- `DK4` (`cellLin`). THE LINEAR CENTRE of a cell: the mean of the linear transports from the
doubled site of `y` to the sixteen corners of its cell, over the 24 orders. -/
noncomputable def cellLin {d : ℕ} (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (y : Site4D Nc) :
    Matrix (Fin d) (Fin d) ℂ :=
  pathAvg Finset.univ 384 fun η σ ↦ linFwdTrans A (dblSite4D (Nf := Nf) y) η σ

theorem cellMean_eq (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    cellMean U y = pathAvg Finset.univ 384 fun η σ ↦
      su2FundRep.ρ (fwdTransPath U (dblSite4D (Nf := Nf) y) η σ) := by
  unfold cellMean pathAvg
  rw [real_smul_eq]
  rfl

/-- `DK4` (`cellMean_lin`). THE MEAN OF THE TRANSPORTS OF A CELL is the unit plus the linear
centre of the deviations up to `6 m²`. -/
theorem cellMean_lin {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (y : Site4D Nc) :
    frobNorm (cellMean U y - 1 - cellLin (dev su2FundRep U) y) ≤ 6 * m ^ 2 ∧
      frobNorm (cellMean U y - 1) ≤ 4 * m ∧
      frobNorm (cellLin (dev su2FundRep U) y) ≤ 4 * m ∧
      frobNorm (cellLin (dev su2FundRep U) y + (cellLin (dev su2FundRep U) y)ᴴ)
        ≤ 4 * m ^ 2 := by
  have h := fun η σ ↦ fwdTransPath_lin su2FundRep hm0 hm (dblSite4D (Nf := Nf) y) η σ
  have h384 : (384 : ℝ) ≠ 0 := by norm_num
  have p384 : (0 : ℝ) < 384 := by norm_num
  have e1 : cellMean U y - 1 - cellLin (dev su2FundRep U) y
      = pathAvg Finset.univ 384 fun η σ ↦
          su2FundRep.ρ (fwdTransPath U (dblSite4D (Nf := Nf) y) η σ) - 1
            - linFwdTrans (dev su2FundRep U) (dblSite4D (Nf := Nf) y) η σ := by
    unfold cellLin
    rw [pathAvg_sub, pathAvg_sub, pathAvg_const _ card_ends h384, cellMean_eq]
  have e2 : cellMean U y - 1 = pathAvg Finset.univ 384 fun η σ ↦
      su2FundRep.ρ (fwdTransPath U (dblSite4D (Nf := Nf) y) η σ) - 1 := by
    rw [pathAvg_sub, pathAvg_const _ card_ends h384, cellMean_eq]
  have e4 : cellLin (dev su2FundRep U) y + (cellLin (dev su2FundRep U) y)ᴴ
      = pathAvg Finset.univ 384 fun η σ ↦
          linFwdTrans (dev su2FundRep U) (dblSite4D (Nf := Nf) y) η σ
            + (linFwdTrans (dev su2FundRep U) (dblSite4D (Nf := Nf) y) η σ)ᴴ := by
    unfold cellLin
    rw [pathAvg_add, pathAvg_conjTranspose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact frobNorm_pathAvg_le _ card_ends p384 _ fun η σ ↦ (h η σ).1
  · rw [e2]
    exact frobNorm_pathAvg_le _ card_ends p384 _ fun η σ ↦ (h η σ).2.1
  · exact frobNorm_pathAvg_le _ card_ends p384 _ fun η σ ↦ (h η σ).2.2.1
  · rw [e4]
    exact frobNorm_pathAvg_le _ card_ends p384 _ fun η σ ↦ (h η σ).2.2.2

/-- `DK4` (`cellSkew_lin`). THE SKEW PART OF THE MEAN is the linear centre of the deviations
up to `8 m²`, and is at most `4 m`. -/
theorem cellSkew_lin {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (y : Site4D Nc) :
    frobNorm (cellSkew U y - cellLin (dev su2FundRep U) y) ≤ 8 * m ^ 2 ∧
      frobNorm (cellSkew U y) ≤ 4 * m := by
  obtain ⟨c1, c2, -, c4⟩ := cellMean_lin hm0 hm y
  obtain ⟨M, hM⟩ : ∃ M, M = cellMean U y := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = cellLin (dev su2FundRep U) y := ⟨_, rfl⟩
  rw [← hM, ← hl] at c1
  rw [← hM] at c2
  rw [← hl] at c4
  have e : cellSkew U y - l = (1 / 2 : ℝ) • ((M - 1 - l) - (M - 1 - l)ᴴ - (l + lᴴ)) := by
    unfold cellSkew
    rw [← hM, real_smul_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  have e' : cellSkew U y = (1 / 2 : ℝ) • ((M - 1) - (M - 1)ᴴ) := by
    unfold cellSkew
    rw [← hM, real_smul_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1
    abel
  constructor
  · rw [← hl, e, frobNorm_smul, abs_of_nonneg (by norm_num)]
    have t1 := frobNorm_sub_le ((M - 1 - l) - (M - 1 - l)ᴴ) (l + lᴴ)
    have t2 := frobNorm_sub_le (M - 1 - l) (M - 1 - l)ᴴ
    rw [frobNorm_conjTranspose] at t2
    linarith
  · rw [e', frobNorm_smul, abs_of_nonneg (by norm_num)]
    have t := frobNorm_sub_le (M - 1) (M - 1)ᴴ
    rw [frobNorm_conjTranspose] at t
    linarith

/-- `DK4` (`frobInner_self_eq_fsq`). The squared norm of root 1535, in the inner product. -/
theorem frobInner_self_eq_fsq (S : Matrix (Fin 2) (Fin 2) ℂ) : frobInner S S = fsq S := by
  rw [frobInner_apply_sum]
  simp only [Fin.sum_univ_two, fsq, Complex.normSq_apply]
  ring

/-- `DK4` (`blockCentre_lin`). THE BLOCK CENTRE TO THE FIRST ORDER: at every field of SU(2)
whose deviations are at most `m`, the matrix of the block centre is the unit plus the linear
centre of the deviations up to `16 m²`, and its deviation is at most `4 m`. -/
theorem blockCentre_lin {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (y : Site4D Nc) :
    frobNorm (su2FundRep.ρ (blockCentre U y) - 1 - cellLin (dev su2FundRep U) y)
        ≤ 16 * m ^ 2 ∧
      frobNorm (su2FundRep.ρ (blockCentre U y) - 1) ≤ 4 * m := by
  obtain ⟨s1, s2⟩ := cellSkew_lin hm0 hm y
  obtain ⟨S, hS⟩ : ∃ S, S = cellSkew U y := ⟨_, rfl⟩
  rw [← hS] at s1 s2
  have htr : S.trace = 0 := by rw [hS]; exact cellSkew_trace U y
  obtain ⟨f, hf⟩ : ∃ f, f = fsq S := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := hf ▸ fsq_nonneg S
  have hfS : f = frobNorm S ^ 2 := by
    rw [hf, ← frobInner_self_eq_fsq, frobInner_self_eq_frobNorm_sq]
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (1 + f / 2) := ⟨_, rfl⟩
  have hqq : q * q = 1 + f / 2 := by rw [hq]; exact Real.mul_self_sqrt (by linarith)
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hq1 : 1 ≤ q := by nlinarith
  have hqpos : 0 < q := by linarith
  obtain ⟨Hm, hHm⟩ : ∃ Hm, Hm = su2FundRep.ρ (blockCentre U y) := ⟨_, rfl⟩
  have hH : Hm = (q⁻¹ : ℝ) • (1 + S) := by
    rw [hHm, real_smul_eq, hq, hf, hS]
    rfl
  have hqH : q • Hm = 1 + S := by
    rw [hH, smul_smul, mul_inv_cancel₀ hqpos.ne', one_smul]
  have ea : Hm - 1 - S = (1 - q) • Hm := by
    rw [sub_smul, one_smul, hqH]
    abel
  have hnH : frobNorm Hm ≤ 2 := by
    have h := frobNorm_mem_mul (rho_mem su2FundRep (blockCentre U y))
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.mul_one] at h
    rw [hHm, h]
    exact_mod_cast frobNorm_one_le_dim (d := 2)
  have hq2 : q - 1 ≤ f / 4 := by nlinarith
  have ra : frobNorm (Hm - 1 - S) ≤ f / 2 := by
    rw [ea, frobNorm_smul, abs_of_nonpos (by linarith), neg_sub]
    nlinarith [frobNorm_nonneg Hm]
  have hb : frobNorm (Hm - 1) ≤ frobNorm S := by
    have i1 : frobInner Hm Hm = 2 := by
      unfold frobInner
      rw [hHm, su2FundRep.ρ_conjTranspose_mul]
      simp
    have i2 : frobInner (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 := by
      unfold frobInner
      simp
    have i3 : frobInner (1 : Matrix (Fin 2) (Fin 2) ℂ) Hm = 2 * q⁻¹ := by
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, hH, real_smul_eq, Matrix.trace_smul,
        Matrix.trace_add, htr, add_zero, Matrix.trace_one]
      simp [mul_comm]
    have i4 : frobInner (Hm - 1) (Hm - 1) = 4 - 4 * q⁻¹ := by
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, i1, i2,
        frobInner_symm Hm 1, i3]
      ring
    obtain ⟨w, hw⟩ : ∃ w, w = (q - 1) ^ 2 * (q + 2) * q⁻¹ := ⟨_, rfl⟩
    have h3 : q * q - 3 + 2 * q⁻¹ = w := by
      rw [hw]
      field_simp
      ring
    have h4 : 0 ≤ w := by
      rw [hw]
      positivity
    unfold frobNorm
    refine Real.sqrt_le_sqrt ?_
    rw [i4, frobInner_self_eq_fsq, ← hf]
    linarith
  have hS2 : frobNorm S ^ 2 ≤ 16 * m ^ 2 := by nlinarith [frobNorm_nonneg S]
  constructor
  · have e : Hm - 1 - cellLin (dev su2FundRep U) y
        = (Hm - 1 - S) + (S - cellLin (dev su2FundRep U) y) := by abel
    rw [← hHm, e]
    refine (frobNorm_add_le _ _).trans ?_
    linarith
  · rw [← hHm]
    exact hb.trans s2

end SU2

/-! ## DK5. The centred path -/

section CentredWord

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)

/-- `DK5` (`centre_group_lin`). A CENTRED WORD: the inverse of a centre, a path, a centre. -/
theorem centre_group_lin (h g h' : G) (l L l' : Matrix (Fin d) (Fin d) ℂ) {m : ℝ}
    (hm0 : 0 ≤ m)
    (a1 : frobNorm (R.ρ h - 1 - l) ≤ 16 * m ^ 2) (a2 : frobNorm (R.ρ h - 1) ≤ 4 * m)
    (a4 : frobNorm (l + lᴴ) ≤ 4 * m ^ 2)
    (g1 : frobNorm (R.ρ g - 1 - L) ≤ 49 * m ^ 2) (g2 : frobNorm (R.ρ g - 1) ≤ 10 * m)
    (g3 : frobNorm L ≤ 10 * m)
    (c1 : frobNorm (R.ρ h' - 1 - l') ≤ 16 * m ^ 2) (c2 : frobNorm (R.ρ h' - 1) ≤ 4 * m)
    (c3 : frobNorm l' ≤ 4 * m) :
    frobNorm (R.ρ (h⁻¹ * g * h') - 1 - (L - l + l')) ≤ 181 * m ^ 2 ∧
      frobNorm (R.ρ (h⁻¹ * g * h') - 1) ≤ 18 * m := by
  have hI : (R.ρ h)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [← R.ρ_inv]
    exact rho_mem R h⁻¹
  have hIg : (R.ρ h)ᴴ * R.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := mul_mem hI (rho_mem R g)
  have lI : frobNorm ((R.ρ h)ᴴ - 1 - (-l)) ≤ 20 * m ^ 2 :=
    (lin_star_le _ _).trans (by linarith)
  have dI : frobNorm ((R.ρ h)ᴴ - 1) ≤ 4 * m := by rw [dev_star]; exact a2
  have lIg : frobNorm ((R.ρ h)ᴴ * R.ρ g - 1 - (-l + L)) ≤ 109 * m ^ 2 := by
    refine (lin_mul_le hI _ _ _).trans ?_
    nlinarith [mul_le_mul dI g3 (frobNorm_nonneg _) (by linarith : (0 : ℝ) ≤ 4 * m)]
  have dIg : frobNorm ((R.ρ h)ᴴ * R.ρ g - 1) ≤ 14 * m :=
    (dev_mul_le hI _).trans (by linarith)
  have e : L - l + l' = (-l + L) + l' := by abel
  rw [R.ρ_mul, R.ρ_mul, R.ρ_inv, e]
  constructor
  · refine (lin_mul_le hIg _ _ _).trans ?_
    nlinarith [mul_le_mul dIg c3 (frobNorm_nonneg _) (by linarith : (0 : ℝ) ≤ 14 * m)]
  · exact (dev_mul_le hIg _).trans (by linarith)

end CentredWord

section CentredPath

variable {Nc Nf : Fin 4 → ℕ}

/-- `DK5` (`centredPath`). THE CENTRED PATH of a coarse link: the stapled path of root 469
between the block centres of root 1535 at its two ends. -/
noncomputable def centredPath (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : SU2Group :=
  (blockCentre U ℓ.1)⁻¹ * stapledPathHolonomy U ℓ η σ * blockCentre U (shiftSite4D ℓ.1 ℓ.2)

/-- `DK5` (`centredLinPath`). The linear part of a centred path. -/
noncomputable def centredLinPath {d : ℕ} (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Matrix (Fin d) (Fin d) ℂ :=
  linStapledPath A ℓ η σ - cellLin A ℓ.1 + cellLin A (shiftSite4D ℓ.1 ℓ.2)

/-- `DK5` (`centredPath_lin`). THE DERIVATIVE OF A CENTRED PATH AT THE UNIT FIELD, with its
remainder: at every field of SU(2) whose deviations are at most `m`, the matrix of the centred
path is the unit plus its linear part on the deviations up to `181 m²`. -/
theorem centredPath_lin {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    frobNorm (su2FundRep.ρ (centredPath U ℓ η σ) - 1
        - centredLinPath (dev su2FundRep U) ℓ η σ) ≤ 181 * m ^ 2 ∧
      frobNorm (su2FundRep.ρ (centredPath U ℓ η σ) - 1) ≤ 18 * m := by
  obtain ⟨a1, a2⟩ := blockCentre_lin hm0 hm ℓ.1
  obtain ⟨-, -, -, a4⟩ := cellMean_lin hm0 hm ℓ.1
  obtain ⟨g1, g2, g3⟩ := stapledPathHolonomy_lin su2FundRep hm0 hm ℓ η σ
  obtain ⟨c1, c2⟩ := blockCentre_lin hm0 hm (shiftSite4D ℓ.1 ℓ.2)
  obtain ⟨-, -, c3, -⟩ := cellMean_lin hm0 hm (shiftSite4D ℓ.1 ℓ.2)
  unfold centredPath centredLinPath
  exact centre_group_lin su2FundRep _ _ _ _ _ _ hm0 a1 a2 a4 g1 g2 g3 c1 c2 c3

/-- `DK5` (`centredLin`). THE LINEAR CENTRED READING, in the letters of the transports: the
mean of the linear stapled paths of root 485 minus the linear centre at the start of the coarse
link plus the linear centre at its end. -/
noncomputable def centredLin {d : ℕ} (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) : Matrix (Fin d) (Fin d) ℂ :=
  linStapledAvg A ℓ - cellLin A ℓ.1 + cellLin A (shiftSite4D ℓ.1 ℓ.2)

theorem linStapledAvg_eq {d : ℕ} (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) :
    linStapledAvg A ℓ
      = pathAvg (faceOffsets4D ℓ.2) 192 fun η σ ↦ linStapledPath A ℓ η σ := rfl

/-- `DK5` (`centredPathMean`). The mean of the matrices of the 192 centred paths. -/
noncomputable def centredPathMean (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  pathAvg (faceOffsets4D ℓ.2) 192 fun η σ ↦ su2FundRep.ρ (centredPath U ℓ η σ)

/-- `DK5` (`centredPathMean_lin`). THE DERIVATIVE OF THE MEAN CENTRED PATH AT THE UNIT FIELD:
the mean of the 192 centred paths is the unit plus the linear centred reading of the
deviations up to `181 m²`. -/
theorem centredPathMean_lin {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (ℓ : Link4D Nc) :
    frobNorm (centredPathMean U ℓ - 1 - centredLin (dev su2FundRep U) ℓ) ≤ 181 * m ^ 2 := by
  have h192 : (192 : ℝ) ≠ 0 := by norm_num
  have e : centredPathMean U ℓ - 1 - centredLin (dev su2FundRep U) ℓ
      = pathAvg (faceOffsets4D ℓ.2) 192 fun η σ ↦
          su2FundRep.ρ (centredPath U ℓ η σ) - 1
            - centredLinPath (dev su2FundRep U) ℓ η σ := by
    unfold centredPathMean centredLin centredLinPath
    rw [pathAvg_sub, pathAvg_sub, pathAvg_add, pathAvg_sub,
      pathAvg_const _ (card_face_ends ℓ.2) h192, pathAvg_const _ (card_face_ends ℓ.2) h192,
      pathAvg_const _ (card_face_ends ℓ.2) h192, linStapledAvg_eq]
  rw [e]
  exact frobNorm_pathAvg_le _ (card_face_ends ℓ.2) (by norm_num) _
    fun η σ ↦ (centredPath_lin hm0 hm ℓ η σ).1

/-- `DK5` (`centredLin_eq_rows`). THE LINEAR CENTRED READING IN ROWS: the mean over the sixteen
links of the direction, plus the mean transport along the eight wires minus the linear centre,
at the block of the coarse site minus at the block of its neighbour along the direction. -/
theorem centredLin_eq_rows {d : ℕ} (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (y : Site4D Nc)
    (μ : Fin 4) :
    centredLin A (y, μ) = cellLongWireAvg A (y, μ)
      + ((cellFwdTransAvg A y μ - cellLin A y)
        - (cellFwdTransAvg A (shiftSite4D y μ) μ - cellLin A (shiftSite4D y μ))) := by
  unfold centredLin
  rw [linStapledAvg_cell_long_trans_decomp]
  dsimp only
  abel

end CentredPath

/-! ## DK6. The centred kernel is the stapled kernel of the centred paths -/

section Kernel

variable {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}

/-- `DK6` (`stapledLinkAct_centred`). For a class function `s` and any map `H` of the coarse
sites into the group: the action of a coarse link at the coarse value moved by `H` at its two
ends is the action of the paths moved by `H`, at the coarse value itself. -/
theorem stapledLinkAct_centred (s : G → ℝ) (hs : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    (U : Link4D Nf → G) (H : Site4D Nc → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a U ℓ (H ℓ.1 * v * (H (shiftSite4D ℓ.1 ℓ.2))⁻¹)
      = (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s (((H ℓ.1)⁻¹ * stapledPathHolonomy U ℓ η σ * H (shiftSite4D ℓ.1 ℓ.2))⁻¹ * v) := by
  rw [stapledLinkAct_def]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← hs (H (shiftSite4D ℓ.1 ℓ.2))⁻¹]
  congr 1
  group

/-- `DK6` (`stapledLinkAct_centredField`). THE ACTION OF THE CENTRED KERNEL OF SU(2): at the
coarse field transformed by the block centres, the action of a coarse link is the mean over
the 192 centred paths of the class function at the inverse of the path times the coarse
value. -/
theorem stapledLinkAct_centredField (s : SU2Group → ℝ)
    (hs : ∀ h u : SU2Group, s (h * u * h⁻¹) = s u) (a : ℝ) (U : Link4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (ℓ : Link4D Nc) :
    stapledLinkAct s a U ℓ (gaugeTransform4D (fun y ↦ blockCentre U y) V ℓ)
      = (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((centredPath U ℓ η σ)⁻¹ * V ℓ) :=
  stapledLinkAct_centred s hs a U (fun y ↦ blockCentre U y) ℓ (V ℓ)

end Kernel

end Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
