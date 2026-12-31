/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCoverAndUVEquiv4D

/-!
# Negative Control G4 for `Aperanton.QuotientCoverAndUVEquiv4D`

Weakens `(π.ker : Set H₁).Finite` to `(π.ker : Set H₁).Countable` in
`lieTangent_finrank_eq_of_finite_ker_surjective` (must be refused with one
`Application type mismatch` at `hker_bad`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCoverAndUVEquiv4DForged4

open Matrix
open Aperanton Aperanton.SimpleLieMatrixReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D

theorem forged_cq_g4
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ)) [CompactSpace H₁]
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hker_bad : (π.ker : Set H₁).Countable) :
    Module.finrank ℝ (lieTangent H₁ hClosed₁) =
      Module.finrank ℝ (lieTangent H₂ hClosed₂) :=
  lieTangent_finrank_eq_of_finite_ker_surjective H₁ hClosed₁ H₂ hClosed₂
    π hπ_cont hπ_surj hker_bad

end Aperanton.QuotientCoverAndUVEquiv4DForged4
