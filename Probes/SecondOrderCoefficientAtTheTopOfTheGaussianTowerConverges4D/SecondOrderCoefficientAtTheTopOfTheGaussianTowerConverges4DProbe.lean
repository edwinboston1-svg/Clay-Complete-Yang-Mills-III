/-
  Known answers of root 1518, SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D.
  KA1: on the tower whose levels all have one index, the norm of the one entry is a
       `LevelNorm` (`oneNorm`).
  KA2: in it the weighted bound of a constant jet `z` times the identity is `‖z‖`, at every
       weight: `jn oneNorm t i j (constHom z • 1) = ‖z‖`.
  KA3: THE HYPOTHESES OF `tendsto_logDetJet2_top` ARE MET BY A TOWER: maps one half, map back
       one half, sharpness one, operators the identity; `r = 1/4`, `B = 1/4`, `t = 1`. The
       second-order coefficient at the top of that tower converges.
  KA4: a weight exists for `ρ₁ = ρ₂ = 1/2` and `α = 7`.
-/
import Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

namespace Aperanton.SecondOrderTopProbe

/-- KA1. -/
noncomputable def oneNorm : LevelNorm (fun _ : ℕ ↦ Fin 1) where
  ν := fun _ _ A ↦ ‖A (0 : Fin 1) (0 : Fin 1)‖
  nonneg := fun _ _ _ ↦ norm_nonneg _
  add_le := fun _ _ A B ↦ norm_add_le (A (0 : Fin 1) (0 : Fin 1)) (B (0 : Fin 1) (0 : Fin 1))
  mul_le := fun _ _ _ A B ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_one, norm_mul]
  entry_le := fun A a c ↦ by
    have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
    have hc : c = (0 : Fin 1) := Subsingleton.elim _ _
    rw [ha, hc]

/-- KA2. -/
theorem ka2 (t : ℝ) (i j : ℕ) (z : ℂ) :
    jn oneNorm t i j (constHom z • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ))) = ‖z‖ := by
  simp [jn, oneNorm, Matrix.smul_apply]

/-- The form of the identity is the squared norm. -/
theorem posRe_one : PosRe ((1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)).map Jet2.c0) := by
  rw [map_c0_one]
  intro w hw
  have h := reForm_ofReal_smul_one (n := Fin 1) 1 w
  rw [Complex.ofReal_one, one_smul, one_mul] at h
  rw [h]
  exact nsq_pos hw

/-- KA3. -/
theorem ka3 :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2
      (descend (fun _ : ℕ ↦ Fin 1)
        (fun _ ↦ constHom (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))
        (fun _ ↦ constHom (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))
        (fun _ ↦ (1 : ℝ)) J (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))) atTop (𝓝 ℓ) := by
  refine tendsto_logDetJet2_top (fun _ : ℕ ↦ Fin 1)
    (fun _ ↦ constHom (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))
    (fun _ ↦ constHom (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ))) oneNorm
    (t := 1) one_pos (fun _ ↦ one_pos) (fun _ ↦ ?_) (fun _ ↦ posRe_one)
    (r := 1 / 4) (B := 1 / 4) (by norm_num) (fun k ↦ ?_) (fun J ↦ ?_)
  · rw [map_c0_constHom_smul, map_c0_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  · rw [ka2, ka2]
    norm_num
  · have e : stepDefect (fun _ : ℕ ↦ Fin 1)
        (fun _ ↦ constHom (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))
        (fun _ ↦ constHom (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)))
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ))) J
        = constHom (1 / 4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ)) := by
      unfold stepDefect
      rw [inv_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← map_mul,
        Complex.ofReal_one, inv_one, map_one, one_smul, add_sub_cancel_left]
      norm_num
    rw [e, ka2]
    norm_num

/-- KA4. -/
theorem ka4 : ∃ t : ℝ, 0 < t ∧ t ≤ 1
    ∧ ((1 / 2 : ℝ) + t * 7 + t ^ 2 * 7) * ((1 / 2 : ℝ) + t * 7 + t ^ 2 * 7) < 1 :=
  exists_weight (by norm_num)

end Aperanton.SecondOrderTopProbe

#print axioms Aperanton.SecondOrderTopProbe.oneNorm
#print axioms Aperanton.SecondOrderTopProbe.ka2
#print axioms Aperanton.SecondOrderTopProbe.ka3
#print axioms Aperanton.SecondOrderTopProbe.ka4
