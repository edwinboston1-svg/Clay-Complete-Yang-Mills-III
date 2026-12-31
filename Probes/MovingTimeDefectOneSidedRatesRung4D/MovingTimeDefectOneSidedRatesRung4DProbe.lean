import Aperanton.MovingTimeDefectOneSidedRatesRung4D

/-! Known answers of `MovingTimeDefectOneSidedRatesRung4D`: the second-order sandwich of the real
power at the exponent `2` between `1` and `0`; the sign of C2 with ONE level (nothing is asked of
the rates, and the cold condition holds for every positive level); the path theorem C3 on the
CONSTANT path (the rates hold with `g = 0`: the defect of one matrix at the doubled time is at
most its defect, from a cold start). -/

set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.KleinSandwichAndSpectralSumDerivative4D
open Aperanton.MovingTimeDefectOneSidedRatesRung4D

noncomputable section

/-- Known answer: the sandwich at the exponent `2` between `1` and `0` under the ceiling `1`. -/
example : |(1 : ℝ) ^ (2 : ℝ) - (0 : ℝ) ^ (2 : ℝ) - (1 - 0) * (2 * (0 : ℝ) ^ ((2 : ℝ) - 1))| ≤
    2 * (2 - 1) * (1 : ℝ) ^ ((2 : ℝ) - 2) * (1 - 0) ^ 2 :=
  rpow_taylor2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Degenerate instance of C2: one level; nothing is asked of the rates, and the cold condition
    holds for every positive level. -/
example (lam0 mu0 : ℝ) (h0 : 0 < lam0) {N t g : ℝ} (ht : 1 < t) (htg : t * g ≤ N) :
    2 * (∑ _l : Fin 1, N * lam0 ^ t * Real.log lam0 + ∑ _l : Fin 1, t * lam0 ^ (t - 1) * mu0) *
        (∑ _l : Fin 1, lam0 ^ (2 * t)) ≤
      (∑ _l : Fin 1, 2 * N * lam0 ^ (2 * t) * Real.log lam0 +
        ∑ _l : Fin 1, 2 * t * lam0 ^ (2 * t - 1) * mu0) * (∑ _l : Fin 1, lam0 ^ t) :=
  moving_defect_slope_nonpos (fun _ ↦ lam0) (fun _ ↦ mu0) 0 (fun _ ↦ h0.le) (fun _ ↦ le_rfl)
    h0 ht htg (fun l hl _ ↦ absurd (Subsingleton.elim l 0) hl)
    (by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [show (2 * t) = t * 2 by ring, Real.rpow_mul h0.le, Real.rpow_two]
      nlinarith [sq_nonneg (lam0 ^ t)])

/-- Degenerate instance of C3: the constant path.  The rates hold with `g = 0`, and the statement
    is that the defect of ONE matrix at the doubled time is at most its defect, from a cold
    start. -/
example {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (hpsd : ∀ k, 0 ≤ hA.eigenvalues k) (i₀ : I) (h0 : 0 < hA.eigenvalues i₀)
    (htop : ∀ l, hA.eigenvalues l ≤ hA.eigenvalues i₀) {N : ℝ} (hN : 3 ≤ N)
    (hcold : pathDefect (S := fun _ ↦ A) (fun _ ↦ hA) N 0 < Real.log (3 / 2)) :
    pathDefect (S := fun _ ↦ A) (fun _ ↦ hA) N 1 ≤
      pathDefect (S := fun _ ↦ A) (fun _ ↦ hA) N 0 :=
  pathDefect_one_le_zero (S := fun _ ↦ A) (S' := fun _ ↦ 0)
    (fun s _ i j ↦ by simpa using hasDerivAt_const s (A i j))
    (fun _ ↦ hA) (fun _ k ↦ hpsd k) hN (by norm_num : (2 : ℝ) * 0 ≤ 1)
    (fun _ _ ↦ ⟨i₀, h0, htop, fun l _ _ ↦ by simp [rayleighDiag_eq_entry]⟩) hcold

end
