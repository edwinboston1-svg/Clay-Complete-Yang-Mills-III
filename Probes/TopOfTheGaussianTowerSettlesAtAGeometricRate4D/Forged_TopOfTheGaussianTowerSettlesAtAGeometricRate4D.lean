/-
  A forged claim against root 1517, TopOfTheGaussianTowerSettlesAtAGeometricRate4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the inverse of the operator at
  the top is the operator itself pushed to the top, `push k H` in the place of `push k H⁻¹`.
  The kernel's statement holds the inverse. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
-/
import Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

theorem forged_inv_descend (κ : ℕ → Type) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ) (k : ℕ)
    (H : Matrix (κ k) (κ k) (Jet2 ℂ)) (h : PosRe (H.map Jet2.c0)) :
    (descend κ Q Qd b k H)⁻¹
      = push κ Q Qd (fun j ↦ constHom (((b j : ℝ) : ℂ))⁻¹) k H :=
  (inv_descend κ Q Qd b hb hQd k H h).2
