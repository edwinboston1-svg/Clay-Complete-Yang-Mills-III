/-
  Known answers of root 1517, TopOfTheGaussianTowerSettlesAtAGeometricRate4D.
  KA1: with the maps and the constants all one, two steps add two: `push 2 Γ = Γ + 1 + 1`.
  KA2: with the same maps the propagator at the top is affine with the composite maps one:
       `push 2 Γ − push 2 Γ' = Γ − Γ'`.
  KA3: with the maps one half and the constant one, `4/3` is fixed by one step (the limit of
       the accumulated part of the mean over the block, `4/3` of the inverse sharpness).
  KA4: at the level `0` the operator at the top is the operator.
-/
import Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

namespace Aperanton.TopSettlesProbe

/-- KA1. -/
theorem ka1 (Γ : Matrix (Fin 1) (Fin 1) ℚ) :
    push (fun _ ↦ Fin 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ ↦ 1)
        (fun _ ↦ (1 : ℚ)) 2 Γ = Γ + 1 + 1 := by
  rw [push_succ, push_succ, push_zero]
  simp only [one_smul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- KA2. -/
theorem ka2 (Γ Γ' : Matrix (Fin 1) (Fin 1) ℚ) :
    push (fun _ ↦ Fin 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ ↦ 1)
        (fun _ ↦ (1 : ℚ)) 2 Γ
      - push (fun _ ↦ Fin 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ ↦ 1)
        (fun _ ↦ (1 : ℚ)) 2 Γ' = Γ - Γ' := by
  have h := push_sub (fun _ ↦ Fin 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ ↦ 1)
    (fun _ ↦ (1 : ℚ)) 2 Γ Γ'
  rw [h, topC_succ, topC_succ, topC_zero, topCd_succ, topCd_succ, topCd_zero]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- KA3. -/
theorem ka3 :
    push (fun _ ↦ Fin 1) (fun _ ↦ ((1 / 2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)))
        (fun _ ↦ (1 / 2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ ↦ (1 : ℚ)) 1
        ((4 / 3 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
      = (4 / 3 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
  rw [push_succ, push_zero]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← add_smul]
  norm_num

/-- KA4. -/
theorem ka4 (κ : ℕ → Type) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (H : Matrix (κ 0) (κ 0) (Jet2 ℂ)) : descend κ Q Qd b 0 H = H := rfl

end Aperanton.TopSettlesProbe

#print axioms Aperanton.TopSettlesProbe.ka1
#print axioms Aperanton.TopSettlesProbe.ka2
#print axioms Aperanton.TopSettlesProbe.ka3
#print axioms Aperanton.TopSettlesProbe.ka4
