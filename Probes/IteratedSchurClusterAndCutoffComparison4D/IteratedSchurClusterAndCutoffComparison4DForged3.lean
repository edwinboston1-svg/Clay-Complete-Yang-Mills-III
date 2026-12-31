/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# Forged Control 3 for `Aperanton.IteratedSchurClusterAndCutoffComparison4D`

Weakens `(hc_lo : 0 < c_lo)` to `(hc_bad : 0 ≤ c_lo)` in `hermitianInvSqrt_chebyshev_exp_decay`
(reflecting `c_lo = 0` singular zero-mode divergence of `H^(-1/2)`). Must fail with `LEAN_RC=1`
and a single `Application type mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D

open Finset Matrix
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D

theorem forged3_nonpositive_coercivity_in_invSqrt
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hSymm : H.IsSymm)
    {c_lo c_hi : ℝ} (hc_bad : 0 ≤ c_lo) (hle : c_lo ≤ c_hi)
    (hco : ∀ v : I → ℝ, c_lo * (∑ p : I, (v p) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ p : I, (v p) ^ 2))
    (dNat : I → I → ℕ)
    (hd_self : ∀ p : I, dNat p p = 0)
    (hd_tri : ∀ p q r : I, dNat p r ≤ dNat p q + dNat q r)
    (hrange : ∀ p q : I, 1 < dNat p q → H p q = 0)
    (i j : I) :
    |(hermitianInvSqrt H hSymm) i j| ≤
      (1 / Real.sqrt c_lo) * Real.exp (-demkoMossSmithRate c_lo c_hi * (dNat i j : ℝ)) :=
  hermitianInvSqrt_chebyshev_exp_decay (I := I) H hSymm (c_lo := c_lo) (c_hi := c_hi)
    hc_bad hle hco hub dNat hd_self hd_tri hrange i j

end Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D
