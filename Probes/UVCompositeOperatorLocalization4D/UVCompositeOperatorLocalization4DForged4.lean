/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D

/-!
# Forged Probe 4: Halved Constant `(24 * S)^k` Instead of `(48 * S)^k` in Hanson–Wright Moment
# Bound (`LEAN_RC=1`)

Claims `gaussian_multidim_quadSum_centred_moment_linear_factorial` yields `(24 * S)^k * k!` where
`(48 * S)^k * k!` is proved (must fail with a type mismatch at the theorem application).
-/

set_option autoImplicit false

open MeasureTheory Matrix Finset
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCompositeOperatorLocalization4D

theorem forged4_halved_hanson_wright_constant
    {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin M → I → ℝ) {μ_Q : ℝ}
    (hμ : |μ_Q| ≤ ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) (k : ℕ) :
    (∫ v : I → ℝ,
        |(∑ m : Fin M, (dotProduct (ℓ m) v) ^ 2) - μ_Q| ^ k *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / multidimGaussZ Q ≤
      (24 * ∑ m : Fin M, quadFormMat Q⁻¹ (ℓ m)) ^ k * (Nat.factorial k : ℝ) :=
  gaussian_multidim_quadSum_centred_moment_linear_factorial Q hQ hc hcoerc ℓ hμ k
