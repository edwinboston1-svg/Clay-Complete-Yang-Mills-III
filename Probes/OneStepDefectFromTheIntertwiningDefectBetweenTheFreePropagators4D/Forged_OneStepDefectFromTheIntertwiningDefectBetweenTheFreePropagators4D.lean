/-
  A forged claim on the module OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D:
  the weighted bound of the defect is said to be at most the sum of the three terms without
  the factors of the two series, under arbitrary bounds of the series; the staked proof term
  is jn_stepDefect_le.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D

namespace Aperanton.DefectThroughFreePropagatorsForged

theorem forged (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) (c : Jet2 ℂ) {βb ι ι' θ θ' α φ q : ℝ}
    (hb1 : jn N t J J
      (constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))) ≤ βb)
    (h1 : jn N t J J (1 : Matrix (κ J) (κ J) (Jet2 ℂ)) ≤ ι)
    (h1' : jn N t (J + 1) (J + 1) (1 : Matrix (κ (J + 1)) (κ (J + 1)) (Jet2 ℂ)) ≤ ι')
    (hθ : jn N t J J (1 - freeProp (G J) * G J) ≤ θ)
    (hθ' : jn N t (J + 1) (J + 1) (1 - G (J + 1) * freeProp (G (J + 1))) ≤ θ')
    (hα : jn N t J J (freeProp (G J) * (c • (Q J * Qd J) - 1)) ≤ α)
    (hφ : jn N t J (J + 1)
      (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1))) ≤ φ)
    (hq : jn N t (J + 1) J (Qd J) ≤ q) :
    jn N t J J (stepDefect κ Q Qd b G J) ≤ βb + α + φ * q :=
  jn_stepDefect_le κ Q Qd b G N ht hG J c hb1 h1 h1' hθ hθ' hα hφ hq

end Aperanton.DefectThroughFreePropagatorsForged
