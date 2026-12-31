/-
  Known answers of the module GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D.
  KA1: the squared norm of a row of the centred transport is 37 / 384, and two rows of different
       directions have the product -25 / 1152.
  KA2: the quadratic form of a cell at D = 0 is a quarter of the sum of the squares.
  KA3: the adjoint of the centred reading of the zero field is zero.
  KA4: the centred reading of a real field has the squared norm at most the squared norm of the
       field (17 / 36 is below one).
  KA5: the centred reading of the zero matrix field is zero in the squared norm.
-/
import Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D

namespace Aperanton.GramOfTheRowsProbe

/-- KA1. -/
theorem ka1 :
    ∑ b : Cube 4, ∑ ν : Fin 4, rowCoef 0 b ν * rowCoef 0 b ν = 37 / 384 ∧
      ∑ b : Cube 4, ∑ ν : Fin 4, rowCoef 0 b ν * rowCoef 1 b ν = -(25 / 1152) := by
  constructor
  · rw [sum_rowCoef_mul]
    simp
  · rw [sum_rowCoef_mul]
    simp

/-- KA2. -/
theorem ka2 (a : Fin 4 → ℝ) :
    ∑ p : Cube 4 × Fin 4, (a p.2 / 8 + ∑ μ : Fin 4, rowCoef μ p.1 p.2 * (0 : ℝ)) ^ 2
      = 1 / 4 * ∑ ν : Fin 4, a ν ^ 2 := by
  have h := cell_quadratic a (fun _ ↦ (0 : ℝ))
  simpa using h

/-- KA3. -/
theorem ka3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e : LinkTorus4D (fun μ ↦ 2 * N μ)) :
    centredAdjR (fun (_ : Torus4D N) (_ : Fin 4) ↦ (0 : ℝ)) e = 0 := by
  simp [centredAdjR]

/-- KA4. -/
theorem ka4 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ ^ 2
      ≤ ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e ^ 2 := by
  have h := sum_centredReadR_sq_le x
  have h0 : 0 ≤ ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  linarith

/-- KA5. -/
theorem ka5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (hX : linkL2NormSq X = 0) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredReading X y μ) = 0 := by
  have h := sum_centredReading_le X
  rw [hX, mul_zero] at h
  exact le_antisymm h
    (Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun μ _ ↦ frobNormSqC_nonneg _)

end Aperanton.GramOfTheRowsProbe

#print axioms Aperanton.GramOfTheRowsProbe.ka1
#print axioms Aperanton.GramOfTheRowsProbe.ka2
#print axioms Aperanton.GramOfTheRowsProbe.ka3
#print axioms Aperanton.GramOfTheRowsProbe.ka4
#print axioms Aperanton.GramOfTheRowsProbe.ka5
