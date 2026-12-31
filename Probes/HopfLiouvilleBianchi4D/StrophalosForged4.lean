import Aperanton.HopfLiouvilleBianchi4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.HopfLiouvilleBianchi4D

-- Forged 4 (written 2026-12-01): a HYPOTHESIS is bent and handed to the module's own statement.
-- LH3 asks `1 ≤ ℓ`; here only `0 ≤ ℓ` is assumed, which admits `ℓ = 0`. The unbent copy is K-ST4
-- of `StrophalosProbe2`.
theorem forged_hopf_gap_from_zero (r : ℝ) {ℓ : ℕ} (hℓ : 0 ≤ ℓ) (g g' : ℝ → ℝ)
    (hg : ∀ α : ℝ, HasDerivAt g (g' α) α) (hg'_cont : Continuous g') :
    2 * (∫ α in (0 : ℝ)..Real.pi, (psiGround r α * g α) ^ 2) ≤
      ∫ α in (0 : ℝ)..Real.pi,
        ((psiGroundDeriv1 r α * g α + psiGround r α * g' α) ^ 2 +
          liouvillePot0 r α * (psiGround r α * g α) ^ 2 +
          ((ℓ * (ℓ + 1) : ℕ) : ℝ) * (Real.exp ((r / 2) * Real.cos α) * g α) ^ 2) :=
  (hopf_jacobi_identity_and_integral_spectral_gap_ge_two r (ℓ := ℓ) hℓ g g' hg hg'_cont).2.2
