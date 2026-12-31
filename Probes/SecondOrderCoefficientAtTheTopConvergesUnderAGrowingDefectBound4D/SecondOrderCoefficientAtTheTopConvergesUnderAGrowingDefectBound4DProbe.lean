/-
  Known answers of the module SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D.
  KA1: the identity of the defect on two-by-two unit matrices with the scalar 4.
  KA2: a weight exists at the bounds 17/36 and 1, the bound 5 of the higher orders and the
       growth 2.
  KA3: 17/36 times 2 is below one.
  KA4: with the growth 1 the convergence is root 1518's statement.
  KA5: the defect with the scalar zero.
-/
import Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

namespace Aperanton.GrowingDefectBoundProbe

/-- KA1. -/
theorem ka1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * 1
      - (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
    = -((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - (4 : ℝ) • (1 * 1)))
      - (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((4 : ℝ) • (1 * 1) - 1 * 1)
        * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * 1 :=
  sandwich_sub_inv 1 1 1 1 4 (by simp) (by simp)

/-- KA2. -/
theorem ka2 : ∃ t : ℝ, 0 < t ∧ t ≤ 1
    ∧ (17 / 36 + t * 5 + t ^ 2 * 5) * (1 + t * 5 + t ^ 2 * 5) * 2 < 1 :=
  exists_weight_growing (ρ₁ := 17 / 36) (ρ₂ := 1) (α := 5) (g := 2) (by norm_num)

/-- KA3. -/
theorem ka3 : (17 / 36 : ℝ) * 2 < 1 := by norm_num

/-- KA4. -/
theorem ka4 (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (N : LevelNorm κ) {t : ℝ} (ht : 0 < t)
    (hb : ∀ k, 0 < b k) (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {r B : ℝ} (hr1 : r < 1)
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hB : ∀ J, jn N t J J (stepDefect κ Q Qd b G J) ≤ B) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) :=
  tendsto_logDetJet2_top_growing κ Q Qd b G N ht hb hQd hG (r := r) (g := 1) (B := B)
    (by rwa [mul_one]) hr (fun J ↦ by rw [one_pow, mul_one]; exact hB J)

/-- KA5. -/
theorem ka5 (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) :
    stepDefect κ Q Qd b G J
      = constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))
        - (G J)⁻¹ * (1 - (0 : Jet2 ℂ) • (Q J * Qd J))
        - (G J)⁻¹ * ((0 : Jet2 ℂ) • (Q J * G (J + 1)) - G J * Q J) * (G (J + 1))⁻¹ * Qd J :=
  stepDefect_eq κ Q Qd b G hG J 0

end Aperanton.GrowingDefectBoundProbe

#print axioms Aperanton.GrowingDefectBoundProbe.ka1
#print axioms Aperanton.GrowingDefectBoundProbe.ka2
#print axioms Aperanton.GrowingDefectBoundProbe.ka3
#print axioms Aperanton.GrowingDefectBoundProbe.ka4
#print axioms Aperanton.GrowingDefectBoundProbe.ka5
