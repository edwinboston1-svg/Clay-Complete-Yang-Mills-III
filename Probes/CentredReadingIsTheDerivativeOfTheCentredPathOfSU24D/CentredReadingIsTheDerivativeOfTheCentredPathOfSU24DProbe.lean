/-
  Known answers of the module CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D.
  KA1: the tie on the zero field.
  KA2: the linear centred reading of the transports has the squared norm at most the squared
       norm of the field (17 / 36 is below one).
  KA3: at the unit field the mean of the 192 centred paths is the unit plus the centred reading
       of root 1544, with the remainder zero.
  KA4: the squared norm of the zero matrix is zero.
  KA5: the floor at the sharpness zero is zero.
-/
import Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
open Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

namespace Aperanton.CentredReadingIsTheDerivativeProbe

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}

/-- KA1. -/
theorem ka1 (y : Torus4D N) (μ : Fin 4) :
    centredLin (fun _ : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) (y, μ)
      = centredReading (fun _ ↦ 0) y μ :=
  centredLin_eq_centredReading _ y μ

/-- KA2. -/
theorem ka2 [∀ μ, NeZero (2 * N μ)]
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredLin A (y, μ)) ≤ linkL2NormSq A := by
  have h := sum_centredLin_le A
  have h0 : 0 ≤ linkL2NormSq A := by
    unfold linkL2NormSq
    exact Finset.sum_nonneg fun e _ ↦ frobNormSqC_nonneg _
  linarith

/-- KA3. -/
theorem ka3 (y : Torus4D N) (μ : Fin 4) :
    frobNorm (centredPathMean (fun _ : Link4D (fun μ ↦ 2 * N μ) ↦ (1 : SU2Group)) (y, μ) - 1
      - centredReading
          (dev su2FundRep (fun _ : Link4D (fun μ ↦ 2 * N μ) ↦ (1 : SU2Group))) y μ) ≤ 0 := by
  have h0 : ∀ e : Link4D (fun μ ↦ 2 * N μ),
      frobNorm (dev su2FundRep (fun _ : Link4D (fun μ ↦ 2 * N μ) ↦ (1 : SU2Group)) e)
        ≤ 0 := by
    intro e
    simp [dev, su2FundRep.ρ_one]
  have h := centredPathMean_reading (le_refl (0 : ℝ)) h0 y μ
  simpa using h

/-- KA4. -/
theorem ka4 : frobNormSqC (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  rw [frobNormSqC_eq, frobNorm_zero]
  norm_num

/-- KA5. -/
theorem ka5 [∀ μ, NeZero (2 * N μ)]
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ flatFeynmanForm A
      + 0 * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredLin A (y, μ)) := by
  have h := flat_centredLin_floor (le_refl (0 : ℝ)) A
  have e : min (1 : ℝ) (min (0 / 8) (6 / 37)) = 0 := by
    rw [zero_div, min_eq_left (by norm_num : (0 : ℝ) ≤ 6 / 37),
      min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  rw [e, zero_mul] at h
  exact h

end Aperanton.CentredReadingIsTheDerivativeProbe

#print axioms Aperanton.CentredReadingIsTheDerivativeProbe.ka1
#print axioms Aperanton.CentredReadingIsTheDerivativeProbe.ka2
#print axioms Aperanton.CentredReadingIsTheDerivativeProbe.ka3
#print axioms Aperanton.CentredReadingIsTheDerivativeProbe.ka4
#print axioms Aperanton.CentredReadingIsTheDerivativeProbe.ka5
