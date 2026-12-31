/-
  Known answers of root 1511, TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D.
  KA1: at `m = 1`, `a = 4`, `p = 1/2` the floor of one step is `4/3`, at least `1`.
  KA2: at `m = 1`, `a = 2`, `p = 1/2`, where `m = a (1 − p)`, the floor of one step is `1`:
       the condition is attained with equality.
  KA3: the identity matrix has the floor `1`, hence a form of positive real part.
  KA4: with the fine operator the identity and the zero map, the coarse operator at the
       sharpness `2` has the floor `1`.
-/
import Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D

namespace Aperanton.WindowOfTheFormProbe

/-- KA1. -/
theorem ka1 : (1 : ℝ) ≤ 4 * 1 / (1 + 4 * (1 / 2)) :=
  le_floor_step one_pos (by norm_num) (by norm_num) (by norm_num)

/-- KA2. -/
theorem ka2 : (1 : ℝ) ≤ 2 * 1 / (1 + 2 * (1 / 2)) ∧ (2 : ℝ) * 1 / (1 + 2 * (1 / 2)) = 1 :=
  ⟨le_floor_step one_pos (by norm_num) (by norm_num) (by norm_num), by norm_num⟩

theorem floor_one (v : Fin 2 → ℂ) : 1 * nsq v ≤ reForm (1 : Matrix (Fin 2) (Fin 2) ℂ) v := by
  unfold reForm
  rw [Matrix.one_mulVec, re_star_dotProduct_self, one_mul]

/-- KA3. -/
theorem ka3 : PosRe (1 : Matrix (Fin 2) (Fin 2) ℂ) := posRe_of_floor one_pos floor_one

/-- KA4. -/
theorem ka4 (w : Fin 1 → ℂ) :
    1 * nsq w ≤ reForm (coarseOp (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (0 : Matrix (Fin 1) (Fin 2) ℂ) 2) w :=
  floor_coarseOp_of_floor 1 0 (by norm_num) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) floor_one
    (fun v ↦ by
      have h0 : nsq ((0 : Matrix (Fin 1) (Fin 2) ℂ) *ᵥ v) = 0 := by
        rw [Matrix.zero_mulVec]
        simp [nsq]
      rw [h0]
      exact mul_nonneg (by norm_num) (nsq_nonneg v)) w

end Aperanton.WindowOfTheFormProbe

#print axioms Aperanton.WindowOfTheFormProbe.ka1
#print axioms Aperanton.WindowOfTheFormProbe.ka2
#print axioms Aperanton.WindowOfTheFormProbe.ka3
#print axioms Aperanton.WindowOfTheFormProbe.ka4
