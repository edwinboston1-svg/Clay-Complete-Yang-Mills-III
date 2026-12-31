/-
  Known answers of root 1516, StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D.
  KA1: before the first step the path stands at the corner of the block with no direction
       stepped: `pathCorner η σ 0 = fun _ ↦ false`.
  KA2: with the identity order and the wire `η` that steps along the directions 1 and 2 only,
       the corner after the first two steps has the direction 1 stepped and the others not.
  KA3: at a wire that does not step along `σ k` the term of the transport is zero.
  KA4: for the field that is zero the transport part is zero and the reading is zero.
  KA5: at `a = 1/32` the floor of the stapled rung is `1/256`:
       `min 1 (min ((1/32)/8) (1/256)) = 1/256`.
-/
import Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

namespace Aperanton.StapledReadingProbe

/-- KA1. -/
theorem ka1 (η : Cube 4) (σ : Equiv.Perm (Fin 4)) :
    pathCorner η σ 0 = fun _ ↦ false := by
  funext ν
  simp [pathCorner]

/-- KA2. -/
theorem ka2 :
    pathCorner (fun ν : Fin 4 ↦ decide (ν = 1 ∨ ν = 2)) (Equiv.refl (Fin 4)) 2
      = fun ν : Fin 4 ↦ decide (ν = 1) := by
  decide

/-- KA3. -/
theorem ka3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4)
    (h : η (σ k) = false) : transportTerm X y μ η σ k = 0 := by
  simp [transportTerm, h]

/-- KA4. -/
theorem ka4 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (y : Torus4D N) (μ : Fin 4) :
    stapledTransport (fun _ : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ (0 : Matrix (Fin d) (Fin d) ℂ))
        y μ = 0
      ∧ stapledReading (fun _ : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ (0 : Matrix (Fin d) (Fin d) ℂ))
        y μ = 0 := by
  have h : stapledTransport
      (fun _ : LinkTorus4D (fun μ ↦ 2 * N μ) ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) y μ = 0 := by
    simp [stapledTransport, transportTerm]
  exact ⟨h, by simp [stapledReading, h]⟩

/-- KA5. -/
theorem ka5 : min (1 : ℝ) (min ((1 / 32) / 8) (1 / 256)) = 1 / 256 := by norm_num

end Aperanton.StapledReadingProbe

#print axioms Aperanton.StapledReadingProbe.ka1
#print axioms Aperanton.StapledReadingProbe.ka2
#print axioms Aperanton.StapledReadingProbe.ka3
#print axioms Aperanton.StapledReadingProbe.ka4
#print axioms Aperanton.StapledReadingProbe.ka5
