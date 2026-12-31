/-
  Known answers of root 1509,
  PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D.
  KA1: the identity matrix has a form of positive real part, `Re (w† w) = ‖w‖²`.
  KA2: with the fine operator the identity, the operator the coarse fluctuations are left with
       has a form of positive real part for every map and every positive sharpness, at most
       `a ‖w‖²`.
  KA3: the closed form of the top propagator at height one is the propagator of one step,
       `(H 1)⁻¹ = a₀⁻¹ · 1 + P₀ (H 0)⁻¹ Pd₀`.
  KA4: the telescope of the tower at height zero is the identity `logDetJet2 (H 0) =
       logDetJet2 (H 0)`.
  KA5: the weighted inequality at `x = y`, `α = β = 1` is an equality: `‖2x‖² = 4 ‖x‖²`.
-/
import Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

namespace Aperanton.PropagatorFormProbe

/-- KA1. -/
theorem ka1 {n : Type*} [Fintype n] [DecidableEq n] : PosRe (1 : Matrix n n ℂ) := by
  intro w hw
  unfold reForm
  rw [Matrix.one_mulVec, re_star_dotProduct_self]
  exact nsq_pos hw

/-- KA2. -/
theorem ka2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m n ℂ) {a : ℝ} (ha : 0 < a) :
    PosRe (coarseOp (1 : Matrix n n ℂ) P a)
      ∧ ∀ w : m → ℂ, reForm (coarseOp (1 : Matrix n n ℂ) P a) w ≤ a * nsq w :=
  ⟨posRe_coarseOp 1 P ha ka1, fun w ↦ reForm_coarseOp_le 1 P ha.le ka1 w⟩

/-- KA3. -/
theorem ka3 {F : Type*} [Field F] (ι : ℕ → Type*) [∀ j, Fintype (ι j)]
    [∀ j, DecidableEq (ι j)] (H : ∀ j, Matrix (ι j) (ι j) (Jet2 F))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (a : ℕ → F) (ha : ∀ j, a j ≠ 0)
    (hH0 : det ((H 0).map Jet2.c0) ≠ 0)
    (hHa : ∀ j, det ((H j + constHom (a j) • (Pd j * P j)).map Jet2.c0) ≠ 0)
    (hstep : ∀ j, H (j + 1) = constHom (a j) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 F))
      - constHom (a j ^ 2) • (P j * (H j + constHom (a j) • (Pd j * P j))⁻¹ * Pd j)) :
    (H 1)⁻¹ = constHom (a 0)⁻¹ • (1 : Matrix (ι 1) (ι 1) (Jet2 F)) + P 0 * (H 0)⁻¹ * Pd 0 := by
  have h := (inv_tower_eq_propagator ι H P Pd a ha hH0 hHa hstep 1).2
  rw [accum_succ, accum_zero, compP_succ, compP_zero, compPd_succ, compPd_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.one_mul] at h
  exact h

/-- KA4. -/
theorem ka4 (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ)) (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (h0 : PosRe ((H 0).map Jet2.c0))
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j)) :
    logDetJet2 (H 0) = 0 + logDetJet2 (H 0) := by
  have h := logDetJet2_tower_of_posRe ι H P Pd a ha hPd h0 hstep 0
  rw [Finset.range_zero, Finset.sum_empty] at h
  exact h

/-- KA5. -/
theorem ka5 {k : Type*} [Fintype k] (x : k → ℂ) :
    1 * 1 * nsq (x + x) ≤ (1 + 1) * (1 * nsq x + 1 * nsq x) :=
  nsq_add_le x x 1 1

end Aperanton.PropagatorFormProbe

#print axioms Aperanton.PropagatorFormProbe.ka1
#print axioms Aperanton.PropagatorFormProbe.ka2
#print axioms Aperanton.PropagatorFormProbe.ka3
#print axioms Aperanton.PropagatorFormProbe.ka4
#print axioms Aperanton.PropagatorFormProbe.ka5
