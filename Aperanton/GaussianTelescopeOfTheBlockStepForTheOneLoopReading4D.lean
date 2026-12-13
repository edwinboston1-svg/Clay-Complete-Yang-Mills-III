/-
  Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
  The Gaussian telescope of one block step for the one-loop reading: the second-order
  coefficient of the logarithm of the determinant of a fine operator is the coefficient of the
  operator with the coarse field held by a Gaussian (the rung's number) plus the coefficient of
  the operator the coarse fluctuations are left with; down a tower of block steps, the sum of
  the rungs' numbers plus the coefficient at the top.
-/
import Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

set_option linter.style.header false

/-!
# The Gaussian telescope of the block step for the one-loop reading

## What it binds
Root 1247's ring of 2-jets in the amplitude of the background (`Jet2`, with the constants
`constHom` and the inverse `Jet2.recip`), its second-order coefficient `logDetJet2` of the
logarithm of the determinant of a matrix of jets, the second coefficient `jetLog2` of the formal
logarithm of a jet, and its block additivity with the first block taken first
(`logDetJet2_fromBlocks`, `det_fromBlocks_jet`).

## What it proves
* `GT1` (`det_fromBlocks_jet₂₂`, `logDetJet2_fromBlocks₂₂`). THE SECOND BLOCK FIRST. For a
  matrix of jets in two blocks whose second block is invertible at zero amplitude, the
  determinant is the determinant of the second block times the determinant of its Schur
  complement, and the second-order coefficient of the whole is the coefficient of the second
  block plus the coefficient of the operator the first block is left with.
* `GT2` (`map_c0_constHom_smul`, `map_c0_one`, `det_map_c0_constHom_smul_one`,
  `inv_constHom_smul_one`, `logDetJet2_constHom_smul_one`, `jetLog2_constHom`,
  `logDetJet2_constHom_smul`). CONSTANTS. A constant multiple `a · 1` of the identity carries
  no background: its second-order coefficient is zero, its inverse is `a⁻¹ · 1`. A nonzero
  constant factor does not change the second-order coefficient of an operator invertible at
  zero amplitude: `logDetJet2 (c · M) = logDetJet2 M`, so a coupling that multiplies the
  operator and the sharpness alike drops out of every term of the telescope.
* `GT3` (`logDetJet2_telescope`). THE GAUSSIAN TELESCOPE OF ONE BLOCK STEP. Let `H` be a fine
  operator invertible at zero amplitude, `P` a map of jets from the fine fluctuations to the
  coarse ones, `Pd` a map back, `a ≠ 0` a sharpness, and `H + a Pd P` invertible at zero
  amplitude. Then
  `logDetJet2 H = logDetJet2 (H + a Pd P) + logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd)`.
  The joint operator of the fine and the coarse fluctuations has the blocks `H + a Pd P`,
  `a² Pd`, `P`, `a · 1`: the coarse block taken first leaves `H` and a constant block, the fine
  block taken first leaves the rung's operator and the coarse Schur complement.
* `GT4` (`one_mode_schur_c0`, `jetLog2_telescope_one_mode`). THE ONE-MODE BED. For one mode of
  stiffness `κ` held with sharpness `a`:
  `jetLog2 κ = jetLog2 (κ + a) + jetLog2 (a − a²/(κ + a))`, and the value at zero amplitude of
  the coarse term is `a κ/(κ + a)`.
* `GT5` (`logDetJet2_tower`). THE TELESCOPE DOWN A TOWER. For operators `H j` on the levels of
  a tower, maps `P j`, `Pd j` between consecutive levels and sharpnesses `a j ≠ 0`, with
  `H (j + 1) = a_j · 1 − a_j² P_j (H_j + a_j Pd_j P_j)⁻¹ Pd_j` at every level:
  `logDetJet2 (H 0) = Σ_{j < J} logDetJet2 (H j + a_j Pd_j P_j) + logDetJet2 (H J)` at every
  height `J`.

## From which hypotheses
The operators of the telescope are invertible at zero amplitude (`det (H.map c0) ≠ 0`,
`det ((H + a Pd P).map c0) ≠ 0`), the sharpness is not zero, and the field has characteristic
zero. No relation between `P` and `Pd` is used: the identity holds for every pair of maps of
jets.

## How it meets the other roots
Root 1247 holds the block additivity with the fine block first; `GT1` adds the other order,
and `GT3` is the two orders on one joint operator. Root 1261 holds the law of the logarithm of
the charged part along the sides `2^J M`, the form a tower of block steps of the factor two
reads. What the block step asks beyond the statements of this module, by name: the stapled map
`P` with its jets at the background, the lower bound of `H₀ + a P₀† P₀` uniform in the box,
and the convergence of the coarse Schur complements at the top of the tower.

## The domain of the theorems
Every field of characteristic zero, every finite index type for the fine and the coarse
fluctuations, every pair of maps of jets, every nonzero sharpness; `GT5` at every height of
the tower.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

namespace Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D


section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {F : Type*} [Field F]

/-! ### The second block first -/

/-- `GT1` (`det_fromBlocks_jet₂₂`). The determinant of a block matrix of jets whose second
block is invertible at zero amplitude: the determinant of the second block times the
determinant of the Schur complement of the second block, the inverse taken in the ring of
jets. -/
theorem det_fromBlocks_jet₂₂ (A : Matrix m m (Jet2 F)) (B : Matrix m n (Jet2 F))
    (C : Matrix n m (Jet2 F)) (D : Matrix n n (Jet2 F)) (hD : det (D.map Jet2.c0) ≠ 0) :
    det (Matrix.fromBlocks A B C D) = det D * det (A - B * D⁻¹ * C) := by
  have hdetD : (det D).c0 ≠ 0 := by
    rw [det_c0]
    exact hD
  have : Invertible D := Matrix.invertibleOfIsUnitDet D (Jet2.isUnit_of_c0_ne_zero hdetD)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- `GT1` (`logDetJet2_fromBlocks₂₂`). THE SECOND-ORDER COEFFICIENT IS ADDITIVE ALONG A BLOCK
DECOMPOSITION, THE SECOND BLOCK TAKEN FIRST: the coefficient of the whole is the coefficient of
the second block plus the coefficient of the operator the first block is left with. -/
theorem logDetJet2_fromBlocks₂₂ [CharZero F] (A : Matrix m m (Jet2 F))
    (B : Matrix m n (Jet2 F)) (C : Matrix n m (Jet2 F)) (D : Matrix n n (Jet2 F))
    (hD : det (D.map Jet2.c0) ≠ 0)
    (hM : det ((Matrix.fromBlocks A B C D).map Jet2.c0) ≠ 0) :
    logDetJet2 (Matrix.fromBlocks A B C D) =
      logDetJet2 D + logDetJet2 (A - B * D⁻¹ * C) := by
  have hdet := det_fromBlocks_jet₂₂ A B C D hD
  have hD0 : (det D).c0 ≠ 0 := by
    rw [det_c0]
    exact hD
  have hM0 : (det (Matrix.fromBlocks A B C D)).c0 ≠ 0 := by
    rw [det_c0]
    exact hM
  have hS0 : (det (A - B * D⁻¹ * C)).c0 ≠ 0 := by
    intro h
    apply hM0
    rw [hdet, Jet2.mul_c0, h, mul_zero]
  have hS : det ((A - B * D⁻¹ * C).map Jet2.c0) ≠ 0 := by
    rw [← det_c0]
    exact hS0
  rw [← jetLog2_det _ hM, ← jetLog2_det _ hD, ← jetLog2_det _ hS, hdet, jetLog2_mul hD0 hS0]

/-! ### Constant multiples -/

theorem map_c0_constHom_smul {ι κ : Type*} (a : F) (M : Matrix ι κ (Jet2 F)) :
    (constHom a • M).map Jet2.c0 = a • M.map Jet2.c0 := by
  ext i j
  simp [Matrix.smul_apply]

theorem map_c0_one {κ : Type*} [DecidableEq κ] :
    ((1 : Matrix κ κ (Jet2 F))).map Jet2.c0 = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite Jet2.c0]

/-- The determinant at zero amplitude of a constant multiple of the identity. -/
theorem det_map_c0_constHom_smul_one (a : F) :
    det ((constHom a • (1 : Matrix n n (Jet2 F))).map Jet2.c0) = a ^ Fintype.card n := by
  rw [map_c0_constHom_smul, map_c0_one, Matrix.det_smul, Matrix.det_one, mul_one]

/-- The inverse of a constant multiple of the identity. -/
theorem inv_constHom_smul_one {a : F} (ha : a ≠ 0) :
    (constHom a • (1 : Matrix n n (Jet2 F)))⁻¹ = constHom a⁻¹ • (1 : Matrix n n (Jet2 F)) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← map_mul,
    mul_inv_cancel₀ ha, map_one, one_smul]

/-- `GT2` (`logDetJet2_constHom_smul_one`). A constant multiple of the identity carries no
background: its second-order coefficient is zero. -/
theorem logDetJet2_constHom_smul_one (a : F) :
    logDetJet2 (constHom a • (1 : Matrix n n (Jet2 F))) = 0 := by
  have h1 : (constHom a • (1 : Matrix n n (Jet2 F))).map Jet2.c1 = 0 := by
    ext i j
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite Jet2.c1]
  have h2 : (constHom a • (1 : Matrix n n (Jet2 F))).map Jet2.c2 = 0 := by
    ext i j
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite Jet2.c2]
  unfold logDetJet2
  rw [h1, h2]
  simp

theorem jetLog2_constHom (x : F) : jetLog2 (constHom x) = 0 := by
  unfold jetLog2
  simp

/-- `GT2` (`logDetJet2_constHom_smul`). THE COUPLING DROPS OUT: a nonzero constant factor does
not change the second-order coefficient. -/
theorem logDetJet2_constHom_smul [CharZero F] {c : F} (hc : c ≠ 0) (M : Matrix n n (Jet2 F))
    (h0 : det (M.map Jet2.c0) ≠ 0) : logDetJet2 (constHom c • M) = logDetJet2 M := by
  have h1 : det ((constHom c • M).map Jet2.c0) ≠ 0 := by
    rw [map_c0_constHom_smul, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) h0
  have hu : (constHom c ^ Fintype.card n : Jet2 F).c0 ≠ 0 := by
    rw [← map_pow]
    exact pow_ne_zero _ hc
  have hv : (det M).c0 ≠ 0 := by
    rw [det_c0]
    exact h0
  rw [← jetLog2_det _ h1, ← jetLog2_det _ h0, Matrix.det_smul, jetLog2_mul hu hv, ← map_pow,
    jetLog2_constHom, zero_add]

/-! ### The telescope -/

/-- `GT3` (`logDetJet2_telescope`). THE GAUSSIAN TELESCOPE OF ONE BLOCK STEP. Hold the coarse
field with a Gaussian of sharpness `a` through a map `P` from the fine fluctuations to the
coarse ones, with a map `Pd` back. The second-order coefficient of the fine operator `H` is
the coefficient of `H + a Pd P` (the rung's number) plus the coefficient of the operator
`a − a² P (H + a Pd P)⁻¹ Pd` the coarse fluctuations are left with. -/
theorem logDetJet2_telescope [CharZero F] (H : Matrix m m (Jet2 F)) (P : Matrix n m (Jet2 F))
    (Pd : Matrix m n (Jet2 F)) {a : F} (ha : a ≠ 0) (hH : det (H.map Jet2.c0) ≠ 0)
    (hHa : det ((H + constHom a • (Pd * P)).map Jet2.c0) ≠ 0) :
    logDetJet2 H = logDetJet2 (H + constHom a • (Pd * P))
      + logDetJet2 (constHom a • (1 : Matrix n n (Jet2 F))
          - constHom (a ^ 2) • (P * (H + constHom a • (Pd * P))⁻¹ * Pd)) := by
  have hD : det ((constHom a • (1 : Matrix n n (Jet2 F))).map Jet2.c0) ≠ 0 := by
    rw [det_map_c0_constHom_smul_one]
    exact pow_ne_zero _ ha
  have hsc : ∀ x : F, x = a → constHom x • (Pd * P) = constHom a • (Pd * P) := by
    intro x hx
    rw [hx]
  -- the coarse block taken first leaves `H`
  have hS1 : (H + constHom a • (Pd * P))
      - constHom (a ^ 2) • Pd * (constHom a • (1 : Matrix n n (Jet2 F)))⁻¹ * P = H := by
    rw [inv_constHom_smul_one ha]
    have e : constHom (a ^ 2) • Pd * (constHom a⁻¹ • (1 : Matrix n n (Jet2 F))) * P
        = constHom a • (Pd * P) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← map_mul]
      exact hsc _ (by field_simp)
    rw [e]
    abel
  -- the fine block taken first leaves the coarse Schur complement
  have hS2 : constHom a • (1 : Matrix n n (Jet2 F))
      - P * (H + constHom a • (Pd * P))⁻¹ * (constHom (a ^ 2) • Pd)
      = constHom a • (1 : Matrix n n (Jet2 F))
        - constHom (a ^ 2) • (P * (H + constHom a • (Pd * P))⁻¹ * Pd) := by
    rw [Matrix.mul_smul]
  have hK := det_fromBlocks_jet₂₂ (H + constHom a • (Pd * P)) (constHom (a ^ 2) • Pd) P
    (constHom a • (1 : Matrix n n (Jet2 F))) hD
  rw [hS1] at hK
  have hM : det ((Matrix.fromBlocks (H + constHom a • (Pd * P)) (constHom (a ^ 2) • Pd) P
      (constHom a • (1 : Matrix n n (Jet2 F)))).map Jet2.c0) ≠ 0 := by
    rw [← det_c0, hK, Jet2.mul_c0, det_c0, det_c0]
    exact mul_ne_zero hD hH
  have h1 := logDetJet2_fromBlocks₂₂ (H + constHom a • (Pd * P)) (constHom (a ^ 2) • Pd) P
    (constHom a • (1 : Matrix n n (Jet2 F))) hD hM
  rw [hS1, logDetJet2_constHom_smul_one, zero_add] at h1
  have h2 := logDetJet2_fromBlocks (H + constHom a • (Pd * P)) (constHom (a ^ 2) • Pd) P
    (constHom a • (1 : Matrix n n (Jet2 F))) hHa hM
  rw [hS2] at h2
  rw [← h1, h2]

end Blocks

/-! ### The one-mode bed -/

section OneMode

variable {F : Type*} [Field F]

/-- The coarse fluctuation of one mode at zero amplitude: `a κ/(κ + a)`. -/
theorem one_mode_schur_c0 {κ : Jet2 F} {a : F} (hκa : κ.c0 + a ≠ 0) :
    (constHom a - constHom (a ^ 2) * Jet2.recip (κ + constHom a)).c0
      = a * κ.c0 / (κ.c0 + a) := by
  simp only [Jet2.recip, Jet2.mul_c0, Jet2.add_c0, constHom_c0, sub_eq_add_neg, Jet2.neg_c0]
  field_simp
  ring

/-- `GT4` (`jetLog2_telescope_one_mode`). THE ONE-MODE BED OF THE TELESCOPE: for one mode of
stiffness `κ` held with sharpness `a`, the second coefficient of the logarithm of `κ` is the
coefficient of `κ + a` plus the coefficient of `a − a²/(κ + a)`, whose value at zero amplitude
is `a κ/(κ + a)`. -/
theorem jetLog2_telescope_one_mode [CharZero F] {κ : Jet2 F} {a : F} (ha : a ≠ 0)
    (hκ : κ.c0 ≠ 0) (hκa : κ.c0 + a ≠ 0) :
    jetLog2 κ = jetLog2 (κ + constHom a)
      + jetLog2 (constHom a - constHom (a ^ 2) * Jet2.recip (κ + constHom a)) := by
  have hu : (κ + constHom a).c0 ≠ 0 := by
    simpa using hκa
  have hr := Jet2.mul_recip hu
  have hprod : (κ + constHom a)
        * (constHom a - constHom (a ^ 2) * Jet2.recip (κ + constHom a))
      = constHom a * κ := by
    have e : (κ + constHom a)
          * (constHom a - constHom (a ^ 2) * Jet2.recip (κ + constHom a))
        = constHom a * (κ + constHom a)
          - constHom (a ^ 2) * ((κ + constHom a) * Jet2.recip (κ + constHom a)) := by ring
    rw [e, hr, map_pow]
    ring
  have hv : (constHom a - constHom (a ^ 2) * Jet2.recip (κ + constHom a)).c0 ≠ 0 := by
    intro h
    have h3 : ((κ + constHom a)
        * (constHom a - constHom (a ^ 2) * Jet2.recip (κ + constHom a))).c0 = 0 := by
      rw [Jet2.mul_c0, h, mul_zero]
    rw [hprod, Jet2.mul_c0, constHom_c0] at h3
    exact mul_ne_zero ha hκ h3
  have h1 := jetLog2_mul hu hv
  have ha0 : (constHom a : Jet2 F).c0 ≠ 0 := by
    simpa using ha
  have h2 := jetLog2_mul ha0 hκ
  rw [hprod, h2, jetLog2_constHom, zero_add] at h1
  exact h1

end OneMode

/-! ### The tower -/

section Tower

variable {F : Type*} [Field F] [CharZero F]
variable (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- `GT5` (`logDetJet2_tower`). THE TELESCOPE DOWN A TOWER OF BLOCK STEPS: if each operator of
the tower is the operator the coarse fluctuations of the step before are left with, the
second-order coefficient of the finest operator is the sum of the rungs' numbers plus the
coefficient of the operator at the top. -/
theorem logDetJet2_tower (H : ∀ j, Matrix (ι j) (ι j) (Jet2 F))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F)) (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F))
    (a : ℕ → F) (ha : ∀ j, a j ≠ 0) (hH : ∀ j, det ((H j).map Jet2.c0) ≠ 0)
    (hHa : ∀ j, det ((H j + constHom (a j) • (Pd j * P j)).map Jet2.c0) ≠ 0)
    (hstep : ∀ j, H (j + 1) = constHom (a j) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 F))
      - constHom (a j ^ 2) • (P j * (H j + constHom (a j) • (Pd j * P j))⁻¹ * Pd j))
    (J : ℕ) :
    logDetJet2 (H 0)
      = ∑ j ∈ Finset.range J, logDetJet2 (H j + constHom (a j) • (Pd j * P j))
        + logDetJet2 (H J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ht := logDetJet2_telescope (H J) (P J) (Pd J) (ha J) (hH J) (hHa J)
    rw [← hstep J] at ht
    rw [Finset.sum_range_succ, ih, ht]
    ring

end Tower

end Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
