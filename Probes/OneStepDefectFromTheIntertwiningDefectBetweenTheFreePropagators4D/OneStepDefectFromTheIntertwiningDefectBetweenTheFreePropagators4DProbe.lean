/-
  Known answers of the module OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D.
  KA1: the cube of the one-by-one matrix of the parameter of the jets is zero.
  KA2: the inverse of the identity matrix of jets through its free propagator.
  KA3: the intertwining defect between the free propagators at zero amplitude with the
       constant jet 4.
  KA4: with the bounds zero of the two series and the bound one of the identities, the bound of
       the defect is the sum of the three terms.
  KA5: with the growth one the convergence at the top takes bounded fields.
-/
import Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D

namespace Aperanton.DefectThroughFreePropagatorsProbe

/-- KA1. -/
theorem ka1 : (Matrix.of fun _ _ : Fin 1 ↦ (eta : Jet2 ℂ)) * (Matrix.of fun _ _ : Fin 1 ↦ eta)
    * (Matrix.of fun _ _ : Fin 1 ↦ eta) = 0 :=
  mul_mul_eq_zero_of_c0 _ _ _ (by ext i j; simp [eta]) (by ext i j; simp [eta])
    (by ext i j; simp [eta])

/-- KA2. -/
theorem ka2 : (1 : Matrix (Fin 2) (Fin 2) (Jet2 ℂ))⁻¹
    = (1 + (1 - freeProp (1 : Matrix (Fin 2) (Fin 2) (Jet2 ℂ)) * 1)
        + (1 - freeProp (1 : Matrix (Fin 2) (Fin 2) (Jet2 ℂ)) * 1)
          * (1 - freeProp (1 : Matrix (Fin 2) (Fin 2) (Jet2 ℂ)) * 1))
      * freeProp (1 : Matrix (Fin 2) (Fin 2) (Jet2 ℂ)) :=
  inv_eq_neumann_mul_freeProp 1 (by
    have h : (1 : Matrix (Fin 2) (Fin 2) (Jet2 ℂ)).map Jet2.c0 = 1 := by
      ext i j
      simp [Matrix.one_apply, apply_ite Jet2.c0]
    rw [h, Matrix.det_one]
    exact one_ne_zero)

/-- KA3. -/
theorem ka3 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (G : Matrix m m (Jet2 ℂ)) (G' : Matrix n n (Jet2 ℂ)) (Q : Matrix m n (Jet2 ℂ))
    (h : det (G.map Jet2.c0) ≠ 0) (h' : det (G'.map Jet2.c0) ≠ 0) :
    (freeProp G * (G * Q - constHom (4 : ℂ) • (Q * G')) * freeProp G').map Jet2.c0
      = Q.map Jet2.c0 * (G'.map Jet2.c0)⁻¹ - (4 : ℂ) • ((G.map Jet2.c0)⁻¹ * Q.map Jet2.c0) :=
  map_c0_sandwich G G' Q (constHom 4) h h'

/-- KA4. -/
theorem ka4 (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) (c : Jet2 ℂ) {βb α φ q : ℝ}
    (hb1 : jn N t J J
      (constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))) ≤ βb)
    (h1 : jn N t J J (1 : Matrix (κ J) (κ J) (Jet2 ℂ)) ≤ 1)
    (h1' : jn N t (J + 1) (J + 1) (1 : Matrix (κ (J + 1)) (κ (J + 1)) (Jet2 ℂ)) ≤ 1)
    (hθ : jn N t J J (1 - freeProp (G J) * G J) ≤ 0)
    (hθ' : jn N t (J + 1) (J + 1) (1 - G (J + 1) * freeProp (G (J + 1))) ≤ 0)
    (hα : jn N t J J (freeProp (G J) * (c • (Q J * Qd J) - 1)) ≤ α)
    (hφ : jn N t J (J + 1)
      (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1))) ≤ φ)
    (hq : jn N t (J + 1) J (Qd J) ≤ q) :
    jn N t J J (stepDefect κ Q Qd b G J) ≤ βb + α + φ * q := by
  have h := jn_stepDefect_le κ Q Qd b G N ht hG J c hb1 h1 h1' hθ hθ' hα hφ hq
  norm_num at h
  exact h

/-- KA5. -/
theorem ka5 (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (N : LevelNorm κ) {t : ℝ} (ht : 0 < t)
    (hb : ∀ k, 0 < b k) (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (c : Jet2 ℂ) {r βb ι θ θ' α φ q : ℝ} (hr1 : r < 1)
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hb1 : ∀ J, jn N t J J
      (constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))) ≤ βb)
    (h1 : ∀ J, jn N t J J (1 : Matrix (κ J) (κ J) (Jet2 ℂ)) ≤ ι)
    (hθ : ∀ J, jn N t J J (1 - freeProp (G J) * G J) ≤ θ)
    (hθ' : ∀ J, jn N t J J (1 - G J * freeProp (G J)) ≤ θ')
    (hα : ∀ J, jn N t J J (freeProp (G J) * (c • (Q J * Qd J) - 1)) ≤ α)
    (hφ : ∀ J, jn N t J (J + 1)
      (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1))) ≤ φ)
    (hq : ∀ J, jn N t (J + 1) J (Qd J) ≤ q) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) :=
  tendsto_logDetJet2_top_of_free_bounds κ Q Qd b G N ht hb hQd hG c (g := 1) (le_refl 1)
    (by rwa [mul_one]) hr hb1 h1 hθ hθ' (fun J ↦ by rw [one_pow, mul_one]; exact hα J)
    (fun J ↦ by rw [one_pow, mul_one]; exact hφ J) hq

end Aperanton.DefectThroughFreePropagatorsProbe

#print axioms Aperanton.DefectThroughFreePropagatorsProbe.ka1
#print axioms Aperanton.DefectThroughFreePropagatorsProbe.ka2
#print axioms Aperanton.DefectThroughFreePropagatorsProbe.ka3
#print axioms Aperanton.DefectThroughFreePropagatorsProbe.ka4
#print axioms Aperanton.DefectThroughFreePropagatorsProbe.ka5
