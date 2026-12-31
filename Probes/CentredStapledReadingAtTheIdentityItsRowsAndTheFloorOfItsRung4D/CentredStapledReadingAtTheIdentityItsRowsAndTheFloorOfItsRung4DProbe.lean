/-
  Known answers of the module CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D.
  KA1: 90 of the 384 transports of a cell run through a link at the doubled site.
  KA2: the row of the centred transport of the direction 0 at the doubled site: 22 on a link of
       another direction (2 * 56 - 90), and -90 on the link of the direction 0 itself.
  KA3: at the weight a = 8 the floor of the centred rung is 6 / 37.
  KA4: the centred reading of the gradient of a constant function is zero.
  KA5: the stapled reading of the gradient of a constant function is zero.
-/
import Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

namespace Aperanton.CentredStapledReadingProbe

/-- KA1. -/
theorem ka1 : cellCount (Finset.univ : Finset (Cube 4)) (fun _ ↦ false) 0 = 90 := by
  rw [cellCount_univ]
  decide

/-- KA2. -/
theorem ka2 : rowR 0 (fun _ ↦ false) 1 = 22 ∧ rowR 0 (fun _ ↦ false) 0 = -90 := by
  decide

/-- KA3. -/
theorem ka3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    6 / 37 * linkL2NormSq X
      ≤ flatFeynmanForm X
        + 8 * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredReading X y μ) := by
  have h := flat_centred_floor (a := 8) (by norm_num) X
  have e : min (1 : ℝ) (min ((8 : ℝ) / 8) (6 / 37)) = 6 / 37 := by
    rw [show (8 : ℝ) / 8 = 1 by norm_num, min_eq_right (by norm_num : (6 : ℝ) / 37 ≤ 1),
      min_eq_right (by norm_num : (6 : ℝ) / 37 ≤ 1)]
  rw [e] at h
  exact h

/-- KA4. -/
theorem ka4 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (c : Matrix (Fin d) (Fin d) ℂ) (y : Torus4D N) (μ : Fin 4) :
    centredReading (siteGrad (fun _ : Torus4D (fun μ ↦ 2 * N μ) ↦ c)) y μ = 0 := by
  rw [centredReading_siteGrad]
  simp [cellMean]

/-- KA5. -/
theorem ka5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (c : Matrix (Fin d) (Fin d) ℂ) (y : Torus4D N) (μ : Fin 4) :
    stapledReading (siteGrad (fun _ : Torus4D (fun μ ↦ 2 * N μ) ↦ c)) y μ = 0 := by
  rw [stapledReading_siteGrad]
  simp [blockDiff]

end Aperanton.CentredStapledReadingProbe

#print axioms Aperanton.CentredStapledReadingProbe.ka1
#print axioms Aperanton.CentredStapledReadingProbe.ka2
#print axioms Aperanton.CentredStapledReadingProbe.ka3
#print axioms Aperanton.CentredStapledReadingProbe.ka4
#print axioms Aperanton.CentredStapledReadingProbe.ka5
