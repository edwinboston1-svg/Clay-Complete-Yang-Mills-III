/-
  A forged claim on the module SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D:
  under a bound B g^J of the defect the increment of the top propagator is said to be at most
  B r^J, without the growth; the staked proof term is jn_topInv_succ_sub_le_growing.  The
  kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

namespace Aperanton.GrowingDefectBoundForged

theorem forged (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ k, 0 < b k) (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {r g B : ℝ}
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hB : ∀ J, jn N t J J (stepDefect κ Q Qd b G J) ≤ B * g ^ J) (J : ℕ) :
    jn N t 0 0 (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) ≤ B * r ^ J :=
  jn_topInv_succ_sub_le_growing κ Q Qd b G N ht hb hQd hG hr hB J

end Aperanton.GrowingDefectBoundForged
