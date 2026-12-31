/-
  Known answers of the module BlockCentreOfSU2FromTheTransportsOfACell4D.
  KA1: the centre of the zero matrix is the identity (the block centre where the mean of the
       transports has no skew-Hermitian part).
  KA2: the squared Frobenius norm of the matrix with the rows (0, 1), (-1, 0) is 2, and its
       square is minus the identity: the quaternion identity at a unit.
  KA3: the transport to the corner with every direction stepped ends one site further in
       every direction, for every order.
  KA4: under the lift of the constant coarse gauge function one the block centre is unchanged.
  KA5: the matrix of the block centre is unitary of determinant one.
-/
import Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

namespace Aperanton.BlockCentreProbe

/-- KA1. -/
theorem ka1 : centreMat (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [centreMat, fsq]

/-- KA2. -/
theorem ka2 : fsq !![(0 : ℂ), 1; -1, 0] = 2
    ∧ (!![(0 : ℂ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![(0 : ℂ), 1; -1, 0] = -1 := by
  have hS : (!![(0 : ℂ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = -!![(0 : ℂ), 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have ht : (!![(0 : ℂ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    simp [Matrix.trace_fin_two]
  have hf : fsq !![(0 : ℂ), 1; -1, 0] = 2 := by
    simp [fsq]
    norm_num
  refine ⟨hf, ?_⟩
  rw [mul_self_of_skew_traceless hS ht, hf]
  simp

/-- KA3. -/
theorem ka3 {Nf : Fin 4 → ℕ} (z : Site4D Nf) (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    transEnd z (fun _ ↦ true) σ μ = z μ + 1 := by
  rw [transEnd_apply]
  simp

/-- KA4. -/
theorem ka4 {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    blockCentre (gaugeTransform4D (fineLiftGauge (Nf := Nf) (fun _ : Site4D Nc ↦ (1 : SU2Group))) U)
        y = blockCentre U y := by
  rw [blockCentre_blockLift hNf]
  simp

/-- KA5. -/
theorem ka5 {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    (mat (blockCentre U y))ᴴ * mat (blockCentre U y) = 1 ∧ (mat (blockCentre U y)).det = 1 :=
  ⟨mat_conjTranspose_mul _, (blockCentre U y).2⟩

end Aperanton.BlockCentreProbe

#print axioms Aperanton.BlockCentreProbe.ka1
#print axioms Aperanton.BlockCentreProbe.ka2
#print axioms Aperanton.BlockCentreProbe.ka3
#print axioms Aperanton.BlockCentreProbe.ka4
#print axioms Aperanton.BlockCentreProbe.ka5
