/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.Section5ToIntegralBridge4D
import Aperanton.BalabanBlockPropagatorCoercivity4D

/-!
# The same-sector part and the cross-sector part of a matrix, and the second-order gain

Namespace `Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D`. `sector : ι → σ` is
any function on the index set of a real matrix; for the matrix of a field on the links of a box,
the sector of an index is the direction of its link. The module imports
`Section5ToIntegralBridge4D` and `BalabanBlockPropagatorCoercivity4D` and uses their statements
by name. `D = sectorDiag sector M` is the part of `M` between indices of the same sector and
`O = sectorOff sector M` the part between indices of different sectors.

## What it proves
* `sectorDiag_add_sectorOff`, `sectorDiag_isSymm`, `sectorOff_isSymm`, `sectorDiag_eq_self`:
  `D + O = M`; both parts of a symmetric matrix are symmetric; a matrix with no entry between
  different sectors is its own same-sector part.
* `trace_inv_mul_sectorOff_eq_zero` (`SS1`): for `K` with `det K ≠ 0` and no entry between
  different sectors, `Tr (K⁻¹ * sectorOff sector N) = 0` for every `N`.
* `trace_inv_mul_eq_trace_inv_mul_sectorDiag` (`SS2`): for the same `K`,
  `Tr (K⁻¹ * N) = Tr (K⁻¹ * sectorDiag sector N)` for every `N`.
* `half_log_det_sectorSplit_sandwich` (`SS3`): let `M` be symmetric with `vᵀ D v > 0` for
  `v ≠ 0` and `α vᵀ D v ≤ vᵀ M v ≤ κ vᵀ D v`, `0 < α ≤ 1 ≤ κ`. Then `det D > 0`, `det M > 0`,
  `Tr (D⁻¹ O) = 0`, and
  `-(1 / (4 α)) Tr ((D⁻¹ O)²) ≤ ½ (log det M - log det D) ≤ -(1 / (4 κ)) Tr ((D⁻¹ O)²)`.
* `half_log_det_sectorSplit_gain` (`SS4`): if moreover `c₀ ‖v‖² ≤ vᵀ D v ≤ Λ₀ ‖v‖²` with
  `c₀, Λ₀ > 0`, then `(1 / (4 κ)) (∑ i j, (O i j)²) / Λ₀² ≤ ½ (log det D - log det M)` and
  `det M ≤ det D`.
* `integral_sectorSplit_gain_sandwich` (`SS5`): for an `n × n` matrix `M` as in `SS3`, a
  measurable set `B`, a measurable `R` with `|R x| ≤ ε₀ + (ε₂ / 2) xᵀ M x` on `B`,
  `0 ≤ ε₂ < 1`, and `τ < 1` at least the share of `exp (-((1 + ε₂) / 2) xᵀ M x)` outside `B`:
  with `Z_B = ∫_B exp (-½ xᵀ M x - R x)` and `Z_D = ∫ exp (-½ xᵀ D x)`, both are positive and
  `(1 / (4 κ)) Tr ((D⁻¹ O)²) - (n / 2) log (1 + ε₂) - ε₀ + log (1 - τ) ≤ log (Z_B / Z_D)
    ≤ (1 / (4 α)) Tr ((D⁻¹ O)²) - (n / 2) log (1 - ε₂) + ε₀`.
  The trace of the first order of `O` against `D⁻¹` is zero by `SS1`, and no first-order trace
  stands in either side.
* `curved_laplace_integral_log_sandwich_density` (`SS6`): the statement
  `curved_laplace_integral_log_sandwich` for the integral against a positive measurable density
  `J`: if `|R x| ≤ ε₀ + (ε₂ / 2) xᵀ H x` and `|log (J x)| ≤ η₀ + (η₂ / 2) xᵀ H x` on `B`,
  `0 ≤ ε₂ + η₂ < 1`, and `τ < 1` is at least the share of
  `exp (-((1 + (ε₂ + η₂)) / 2) xᵀ H x)` outside `B`, then
  `I = ∫_B exp (-½ xᵀ H x - R x) * J x` is positive and
  `(n / 2) log (2π) - ½ log det H - (n / 2) log (1 + (ε₂ + η₂)) - (ε₀ + η₀) + log (1 - τ)
    ≤ log I ≤ (n / 2) log (2π) - ½ log det H - (n / 2) log (1 - (ε₂ + η₂)) + (ε₀ + η₀)`.
-/

set_option autoImplicit false

namespace Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D

open Finset MeasureTheory
open scoped BigOperators Matrix
open Aperanton.Section5ToIntegralBridge4D Aperanton.BalabanBlockPropagatorCoercivity4D

noncomputable section

/-! ## Section 1. The two parts of a matrix -/

section Split

variable {ι σ : Type*} [DecidableEq σ]

/-- The part of `M` between indices of the same sector. -/
def sectorDiag (sector : ι → σ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if sector i = sector j then M i j else 0

/-- The part of `M` between indices of different sectors. -/
def sectorOff (sector : ι → σ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if sector i = sector j then 0 else M i j

theorem sectorDiag_apply (sector : ι → σ) (M : Matrix ι ι ℝ) (i j : ι) :
    sectorDiag sector M i j = if sector i = sector j then M i j else 0 := rfl

theorem sectorOff_apply (sector : ι → σ) (M : Matrix ι ι ℝ) (i j : ι) :
    sectorOff sector M i j = if sector i = sector j then 0 else M i j := rfl

/-- The same-sector part has no entry between different sectors. -/
theorem sectorDiag_apply_of_ne (sector : ι → σ) (M : Matrix ι ι ℝ) {i j : ι}
    (h : sector i ≠ sector j) : sectorDiag sector M i j = 0 := by
  simp only [sectorDiag_apply, h, ↓reduceIte]

/-- The cross-sector part has no entry inside a sector. -/
theorem sectorOff_apply_of_eq (sector : ι → σ) (M : Matrix ι ι ℝ) {i j : ι}
    (h : sector i = sector j) : sectorOff sector M i j = 0 := by
  simp only [sectorOff_apply, h, ↓reduceIte]

/-- A matrix is the sum of its same-sector part and its cross-sector part. -/
theorem sectorDiag_add_sectorOff (sector : ι → σ) (M : Matrix ι ι ℝ) :
    sectorDiag sector M + sectorOff sector M = M := by
  ext i j
  rw [Matrix.add_apply, sectorDiag_apply, sectorOff_apply]
  by_cases h : sector i = sector j
  · simp only [h, ↓reduceIte, add_zero]
  · simp only [h, ↓reduceIte, zero_add]

/-- The same-sector part of a symmetric matrix is symmetric. -/
theorem sectorDiag_isSymm (sector : ι → σ) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (sectorDiag sector M).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [sectorDiag_apply, sectorDiag_apply]
  by_cases h : sector i = sector j
  · simp only [h, ↓reduceIte]
    exact hM.apply i j
  · have h' : ¬ sector j = sector i := fun e ↦ h e.symm
    simp only [h, h', ↓reduceIte]

/-- The cross-sector part of a symmetric matrix is symmetric. -/
theorem sectorOff_isSymm (sector : ι → σ) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (sectorOff sector M).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [sectorOff_apply, sectorOff_apply]
  by_cases h : sector i = sector j
  · simp only [h, ↓reduceIte]
  · have h' : ¬ sector j = sector i := fun e ↦ h e.symm
    simp only [h, h', ↓reduceIte]
    exact hM.apply i j

/-- A matrix with no entry between different sectors is its own same-sector part. -/
theorem sectorDiag_eq_self (sector : ι → σ) {K : Matrix ι ι ℝ}
    (hK : ∀ i j : ι, sector i ≠ sector j → K i j = 0) : sectorDiag sector K = K := by
  ext i j
  by_cases h : sector i = sector j
  · simp only [sectorDiag_apply, h, ↓reduceIte]
  · simp only [sectorDiag_apply, h, ↓reduceIte]
    exact (hK i j h).symm

end Split

/-! ## Section 2. The trace against an inverse that keeps the sectors -/

section Trace

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]

/-- **`SS1` (`trace_inv_mul_sectorOff_eq_zero`).** For an invertible `K` with no entry between
    different sectors, the trace of `K⁻¹` times the cross-sector part of any matrix is zero. -/
theorem trace_inv_mul_sectorOff_eq_zero (sector : ι → σ) {K : Matrix ι ι ℝ} (hdet : K.det ≠ 0)
    (hK : ∀ i j : ι, sector i ≠ sector j → K i j = 0) (N : Matrix ι ι ℝ) :
    Matrix.trace (K⁻¹ * sectorOff sector N) = 0 :=
  trace_inv_lorentzBlockDiag_mul_offDiag_eq_zero sector hdet hK
    (fun _ _ h ↦ sectorOff_apply_of_eq sector N h)

/-- **`SS2` (`trace_inv_mul_eq_trace_inv_mul_sectorDiag`).** For an invertible `K` with no entry
    between different sectors, the trace of `K⁻¹ N` is the trace of `K⁻¹` times the same-sector
    part of `N`. -/
theorem trace_inv_mul_eq_trace_inv_mul_sectorDiag (sector : ι → σ) {K : Matrix ι ι ℝ}
    (hdet : K.det ≠ 0) (hK : ∀ i j : ι, sector i ≠ sector j → K i j = 0) (N : Matrix ι ι ℝ) :
    Matrix.trace (K⁻¹ * N) = Matrix.trace (K⁻¹ * sectorDiag sector N) := by
  have h := trace_inv_mul_sectorOff_eq_zero sector hdet hK N
  calc Matrix.trace (K⁻¹ * N)
      = Matrix.trace (K⁻¹ * (sectorDiag sector N + sectorOff sector N)) := by
        rw [sectorDiag_add_sectorOff]
    _ = Matrix.trace (K⁻¹ * sectorDiag sector N) +
          Matrix.trace (K⁻¹ * sectorOff sector N) := by
        rw [Matrix.mul_add, Matrix.trace_add]
    _ = Matrix.trace (K⁻¹ * sectorDiag sector N) := by rw [h, add_zero]

end Trace

/-! ## Section 3. The determinant of a matrix against the determinant of its same-sector part -/

section Determinant

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]

/-- **`SS3` (`half_log_det_sectorSplit_sandwich`).** Let `M` be symmetric, `D` its same-sector
    part and `O` its cross-sector part, with `vᵀ D v > 0` for `v ≠ 0` and
    `α vᵀ D v ≤ vᵀ M v ≤ κ vᵀ D v`, `0 < α ≤ 1 ≤ κ`. Then `det D > 0`, `det M > 0`,
    `Tr (D⁻¹ O) = 0`, and
    `-(1 / (4 α)) Tr ((D⁻¹ O)²) ≤ ½ (log det M - log det D) ≤ -(1 / (4 κ)) Tr ((D⁻¹ O)²)`. -/
theorem half_log_det_sectorSplit_sandwich (sector : ι → σ) {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v ((sectorDiag sector M).mulVec v))
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 1 ≤ κ)
    (hlo : ∀ v : ι → ℝ,
      α * dotProduct v ((sectorDiag sector M).mulVec v) ≤ dotProduct v (M.mulVec v))
    (hhi : ∀ v : ι → ℝ,
      dotProduct v (M.mulVec v) ≤ κ * dotProduct v ((sectorDiag sector M).mulVec v)) :
    0 < (sectorDiag sector M).det ∧ 0 < M.det ∧
      Matrix.trace ((sectorDiag sector M)⁻¹ * sectorOff sector M) = 0 ∧
      -(1 / (4 * α)) * Matrix.trace (((sectorDiag sector M)⁻¹ * sectorOff sector M) *
          ((sectorDiag sector M)⁻¹ * sectorOff sector M)) ≤
        (1 / 2 : ℝ) * (Real.log M.det - Real.log (sectorDiag sector M).det) ∧
      (1 / 2 : ℝ) * (Real.log M.det - Real.log (sectorDiag sector M).det) ≤
        -(1 / (4 * κ)) * Matrix.trace (((sectorDiag sector M)⁻¹ * sectorOff sector M) *
          ((sectorDiag sector M)⁻¹ * sectorOff sector M)) := by
  have hsum := sectorDiag_add_sectorOff sector M
  have hlo' : ∀ v : ι → ℝ, α * dotProduct v ((sectorDiag sector M).mulVec v) ≤
      dotProduct v ((sectorDiag sector M + sectorOff sector M).mulVec v) := by
    intro v
    rw [hsum]
    exact hlo v
  have hhi' : ∀ v : ι → ℝ, dotProduct v ((sectorDiag sector M + sectorOff sector M).mulVec v) ≤
      κ * dotProduct v ((sectorDiag sector M).mulVec v) := by
    intro v
    rw [hsum]
    exact hhi v
  obtain ⟨hD, hMdet, h3, h4⟩ := half_log_det_add_relative_sandwich
    (sectorDiag_isSymm sector hM) (sectorOff_isSymm sector hM) hpos hα0 hα1 hκ hlo' hhi'
  have htr := trace_inv_mul_sectorOff_eq_zero sector hD.ne'
    (fun _ _ h ↦ sectorDiag_apply_of_ne sector M h) M
  rw [hsum] at hMdet h3 h4
  rw [htr] at h3 h4
  refine ⟨hD, hMdet, htr, ?_, ?_⟩
  · linarith
  · linarith

/-- **`SS4` (`half_log_det_sectorSplit_gain`).** If moreover
    `c₀ ‖v‖² ≤ vᵀ D v ≤ Λ₀ ‖v‖²` with `c₀, Λ₀ > 0`, then
    `(1 / (4 κ)) (∑ i j, (O i j)²) / Λ₀² ≤ ½ (log det D - log det M)`, and `det M ≤ det D`. -/
theorem half_log_det_sectorSplit_gain (sector : ι → σ) {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v ((sectorDiag sector M).mulVec v))
    {c₀ Λ₀ : ℝ} (hc₀ : 0 < c₀) (hΛ₀ : 0 < Λ₀)
    (hD_lo : ∀ v : ι → ℝ, c₀ * dotProduct v v ≤ dotProduct v ((sectorDiag sector M).mulVec v))
    (hD_hi : ∀ v : ι → ℝ, dotProduct v ((sectorDiag sector M).mulVec v) ≤ Λ₀ * dotProduct v v)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 1 ≤ κ)
    (hlo : ∀ v : ι → ℝ,
      α * dotProduct v ((sectorDiag sector M).mulVec v) ≤ dotProduct v (M.mulVec v))
    (hhi : ∀ v : ι → ℝ,
      dotProduct v (M.mulVec v) ≤ κ * dotProduct v ((sectorDiag sector M).mulVec v)) :
    (1 / (4 * κ)) * ((∑ i : ι, ∑ j : ι, (sectorOff sector M i j) ^ 2) / Λ₀ ^ 2) ≤
        (1 / 2 : ℝ) * (Real.log (sectorDiag sector M).det - Real.log M.det) ∧
      M.det ≤ (sectorDiag sector M).det := by
  obtain ⟨hD, hMdet, -, -, h5⟩ :=
    half_log_det_sectorSplit_sandwich sector hM hpos hα0 hα1 hκ hlo hhi
  have hT := trace_inv_sq_lower_of_ceiling (sectorDiag_isSymm sector hM)
    (sectorOff_isSymm sector hM) hc₀ hΛ₀ hD_lo hD_hi
  have hκ4 : 0 < 1 / (4 * κ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hT hκ4.le
  have hsq_nn : 0 ≤ (∑ i : ι, ∑ j : ι, (sectorOff sector M i j) ^ 2) / Λ₀ ^ 2 := by positivity
  have hfirst : (1 / (4 * κ)) * ((∑ i : ι, ∑ j : ι, (sectorOff sector M i j) ^ 2) / Λ₀ ^ 2) ≤
      (1 / 2 : ℝ) * (Real.log (sectorDiag sector M).det - Real.log M.det) := by linarith
  refine ⟨hfirst, ?_⟩
  have hlog : Real.log M.det ≤ Real.log (sectorDiag sector M).det := by
    have h0 : 0 ≤ (1 / (4 * κ)) * ((∑ i : ι, ∑ j : ι, (sectorOff sector M i j) ^ 2) / Λ₀ ^ 2) :=
      mul_nonneg hκ4.le hsq_nn
    linarith
  exact (Real.log_le_log_iff hMdet hD).mp hlog

end Determinant

/-! ## Section 4. The integral over a block against the Gaussian integral of the same-sector part -/

section BlockIntegral

/-- **`SS5` (`integral_sectorSplit_gain_sandwich`).** Let `M` be a symmetric `n × n` matrix with
    same-sector part `D` and cross-sector part `O`, `vᵀ D v > 0` for `v ≠ 0`,
    `α vᵀ D v ≤ vᵀ M v ≤ κ vᵀ D v`, `0 < α ≤ 1 ≤ κ`. Let `B` be a measurable set and `R` a
    measurable function with `|R x| ≤ ε₀ + (ε₂ / 2) xᵀ M x` on `B`, `0 ≤ ε₂ < 1`, and let
    `τ < 1` bound the share of `exp (-((1 + ε₂) / 2) xᵀ M x)` outside `B`. With
    `Z_B = ∫_B exp (-½ xᵀ M x - R x)` and `Z_D = ∫ exp (-½ xᵀ D x)`: both are positive and
    `(1 / (4 κ)) Tr ((D⁻¹ O)²) - (n / 2) log (1 + ε₂) - ε₀ + log (1 - τ) ≤ log (Z_B / Z_D)
      ≤ (1 / (4 α)) Tr ((D⁻¹ O)²) - (n / 2) log (1 - ε₂) + ε₀`. No first-order trace enters. -/
theorem integral_sectorSplit_gain_sandwich {n : ℕ} {σ : Type*} [DecidableEq σ]
    (sector : Fin n → σ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((sectorDiag sector M).mulVec v))
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 1 ≤ κ)
    (hlo : ∀ v : Fin n → ℝ,
      α * dotProduct v ((sectorDiag sector M).mulVec v) ≤ dotProduct v (M.mulVec v))
    (hhi : ∀ v : Fin n → ℝ,
      dotProduct v (M.mulVec v) ≤ κ * dotProduct v ((sectorDiag sector M).mulVec v))
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {R : (Fin n → ℝ) → ℝ} (hR_meas : Measurable R)
    {ε₀ ε₂ τ : ℝ} (hε₂_nn : 0 ≤ ε₂) (hε₂_lt : ε₂ < 1) (hτ_lt : τ < 1)
    (hR_bound : ∀ x ∈ B, |R x| ≤ ε₀ + (ε₂ / 2) * dotProduct x (M.mulVec x))
    (htail : (∫ x in Bᶜ, Real.exp (-((1 + ε₂) / 2) * dotProduct x (M.mulVec x))) ≤
      τ * ∫ x : Fin n → ℝ, Real.exp (-((1 + ε₂) / 2) * dotProduct x (M.mulVec x))) :
    0 < (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (M.mulVec x) - R x)) ∧
      0 < (∫ x : Fin n → ℝ,
        Real.exp (-(1 / 2 : ℝ) * dotProduct x ((sectorDiag sector M).mulVec x))) ∧
      (1 / (4 * κ)) * Matrix.trace (((sectorDiag sector M)⁻¹ * sectorOff sector M) *
          ((sectorDiag sector M)⁻¹ * sectorOff sector M)) - ((n : ℝ) / 2) * Real.log (1 + ε₂) -
          ε₀ + Real.log (1 - τ) ≤
        Real.log ((∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (M.mulVec x) - R x)) /
          (∫ x : Fin n → ℝ,
            Real.exp (-(1 / 2 : ℝ) * dotProduct x ((sectorDiag sector M).mulVec x)))) ∧
      Real.log ((∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (M.mulVec x) - R x)) /
          (∫ x : Fin n → ℝ,
            Real.exp (-(1 / 2 : ℝ) * dotProduct x ((sectorDiag sector M).mulVec x)))) ≤
        (1 / (4 * α)) * Matrix.trace (((sectorDiag sector M)⁻¹ * sectorOff sector M) *
          ((sectorDiag sector M)⁻¹ * sectorOff sector M)) - ((n : ℝ) / 2) * Real.log (1 - ε₂) +
          ε₀ := by
  have hsum : sectorDiag sector M + (sectorOff sector M + 0 + 0) = M := by
    rw [add_zero, add_zero, sectorDiag_add_sectorOff]
  obtain ⟨-, -, htr, -, -⟩ :=
    half_log_det_sectorSplit_sandwich sector hM hpos hα0 hα1 hκ hlo hhi
  have h := curved_vs_free_smallField_integral_antiScreening_sandwich
    (K := sectorDiag sector M) (H_weitz := sectorOff sector M) (H_para := 0) (H_cos := 0)
    (sectorDiag_isSymm sector hM) (sectorOff_isSymm sector hM) Matrix.isSymm_zero
    Matrix.isSymm_zero hpos hα0 hα1 hκ
    (by intro v; rw [hsum]; exact hlo v) (by intro v; rw [hsum]; exact hhi v)
    htr (by simp) hB hR_meas hε₂_nn hε₂_lt hτ_lt
    (by intro x hx; rw [hsum]; exact hR_bound x hx) (by rw [hsum]; exact htail)
  simp only [add_zero, zero_add, Matrix.trace_zero, mul_zero,
    sectorDiag_add_sectorOff] at h
  exact h

end BlockIntegral

/-! ## Section 5. A density against the volume of the coordinates -/

section Density

/-- **`SS6` (`curved_laplace_integral_log_sandwich_density`).** The statement of
    `curved_laplace_integral_log_sandwich` for an integral against a positive measurable density
    `J`. Let `H` be symmetric with `vᵀ H v > 0` for `v ≠ 0`, `B` measurable, `R` and `J`
    measurable, `J > 0`, with `|R x| ≤ ε₀ + (ε₂ / 2) xᵀ H x` and
    `|log (J x)| ≤ η₀ + (η₂ / 2) xᵀ H x` on `B`, `0 ≤ ε₂ + η₂ < 1`, and let `τ < 1` bound the
    share of `exp (-((1 + (ε₂ + η₂)) / 2) xᵀ H x)` outside `B`. Then
    `I = ∫_B exp (-½ xᵀ H x - R x) * J x` is positive and
    `(n / 2) log (2π) - ½ log det H - (n / 2) log (1 + (ε₂ + η₂)) - (ε₀ + η₀) + log (1 - τ)
      ≤ log I ≤ (n / 2) log (2π) - ½ log det H - (n / 2) log (1 - (ε₂ + η₂)) + (ε₀ + η₀)`. -/
theorem curved_laplace_integral_log_sandwich_density {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hH_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v))
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {R J : (Fin n → ℝ) → ℝ}
    (hR_meas : Measurable R) (hJ_meas : Measurable J) (hJ_pos : ∀ x, 0 < J x)
    {ε₀ ε₂ η₀ η₂ τ : ℝ} (hsum_nn : 0 ≤ ε₂ + η₂) (hsum_lt : ε₂ + η₂ < 1) (hτ_lt : τ < 1)
    (hR_bound : ∀ x ∈ B, |R x| ≤ ε₀ + (ε₂ / 2) * dotProduct x (H.mulVec x))
    (hJ_bound : ∀ x ∈ B, |Real.log (J x)| ≤ η₀ + (η₂ / 2) * dotProduct x (H.mulVec x))
    (htail : (∫ x in Bᶜ, Real.exp (-((1 + (ε₂ + η₂)) / 2) * dotProduct x (H.mulVec x))) ≤
      τ * ∫ x : Fin n → ℝ, Real.exp (-((1 + (ε₂ + η₂)) / 2) * dotProduct x (H.mulVec x))) :
    0 < (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x) * J x) ∧
      ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det -
          ((n : ℝ) / 2) * Real.log (1 + (ε₂ + η₂)) - (ε₀ + η₀) + Real.log (1 - τ) ≤
        Real.log (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x) * J x) ∧
      Real.log (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x) * J x) ≤
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det -
          ((n : ℝ) / 2) * Real.log (1 - (ε₂ + η₂)) + (ε₀ + η₀) := by
  have hR'_meas : Measurable (fun x ↦ R x - Real.log (J x)) :=
    hR_meas.sub (Real.measurable_log.comp hJ_meas)
  have hR'_bound : ∀ x ∈ B, |R x - Real.log (J x)| ≤
      (ε₀ + η₀) + ((ε₂ + η₂) / 2) * dotProduct x (H.mulVec x) := by
    intro x hx
    obtain ⟨h1l, h1u⟩ := abs_le.mp (hR_bound x hx)
    obtain ⟨h2l, h2u⟩ := abs_le.mp (hJ_bound x hx)
    rw [abs_le]
    constructor <;> linarith
  have h := curved_laplace_integral_log_sandwich hH hH_pos hB hR'_meas hsum_nn hsum_lt hτ_lt
    hR'_bound htail
  have hI : (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) -
        (R x - Real.log (J x)))) =
      ∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x) * J x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsplit : -(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - (R x - Real.log (J x)) =
        (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x) - R x) + Real.log (J x) := by ring
    rw [hsplit, Real.exp_add, Real.exp_log (hJ_pos x)]
  simp only [hI] at h
  exact h

end Density

end

end Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D
