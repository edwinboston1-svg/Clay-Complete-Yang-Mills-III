import Aperanton.HopfLiouvilleBianchi4D

/-!
  StrophalosProbe2.lean (written 2026-12-01).

  A second positive text for `HopfLiouvilleBianchi4D`. The two controls of the landing are
  refused whatever is bent (a `rfl` between real numbers; a number handed where a proof is
  asked). This text holds the unbent copies of two controls that each bend ONE hypothesis
  (`StrophalosForged3`, `StrophalosForged4`), and kernel proofs that the bent statements are
  false, so that each hypothesis is seen to carry the statement.

  The module imports Mathlib only: nothing here is a statement on Wilson's measure.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.StrophalosProbe2

open Aperanton.HopfLiouvilleBianchi4D

/-- **K-ST3:** the third part of LH1, kept whole (the unbent copy of `StrophalosForged3`). -/
theorem kst3_antipode_negative {r : ℝ} (hr : 2 < r) : ricciBESU2 r (-1) < 0 :=
  ricci_be_antipode_sign_flip_and_peak_pos.2.2.1 (r := r) hr

/-- The statement of `StrophalosForged3` is false: at `r = 3 / 2` the value is `1 / 8`. -/
theorem kst3_forged_statement_false : ¬ ∀ r : ℝ, 1 < r → ricciBESU2 r (-1) < 0 := by
  intro h
  have h1 : ricciBESU2 (3 / 2) (-1) < 0 := h (3 / 2) (by norm_num)
  unfold ricciBESU2 at h1
  norm_num at h1

/-- **K-ST4:** the third part of LH3 at every `ℓ ≥ 1` (the unbent copy of `StrophalosForged4`). -/
theorem kst4_hopf_gap (r : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (g g' : ℝ → ℝ)
    (hg : ∀ α : ℝ, HasDerivAt g (g' α) α) (hg'_cont : Continuous g') :
    2 * (∫ α in (0 : ℝ)..Real.pi, (psiGround r α * g α) ^ 2) ≤
      ∫ α in (0 : ℝ)..Real.pi,
        ((psiGroundDeriv1 r α * g α + psiGround r α * g' α) ^ 2 +
          liouvillePot0 r α * (psiGround r α * g α) ^ 2 +
          ((ℓ * (ℓ + 1) : ℕ) : ℝ) * (Real.exp ((r / 2) * Real.cos α) * g α) ^ 2) :=
  (hopf_jacobi_identity_and_integral_spectral_gap_ge_two r (ℓ := ℓ) hℓ g g' hg hg'_cont).2.2

/-- The value of LH1 at `r = 60`, from the library row, and the value that `StrophalosForged1`
    claims is not it. -/
theorem kst1_value_and_forged_value_false :
    ricciBESU2 60 (-1) = -29 / 2 ∧ ricciBESU2 60 (-1) ≠ 1 / 2 := by
  have h := ricci_be_antipode_sign_flip_and_peak_pos.2.2.2.1
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

end Aperanton.StrophalosProbe2

#print axioms Aperanton.StrophalosProbe2.kst3_antipode_negative
#print axioms Aperanton.StrophalosProbe2.kst3_forged_statement_false
#print axioms Aperanton.StrophalosProbe2.kst4_hopf_gap
#print axioms Aperanton.StrophalosProbe2.kst1_value_and_forged_value_false
#print axioms Aperanton.HopfLiouvilleBianchi4D.ricci_be_antipode_sign_flip_and_peak_pos
#print axioms Aperanton.HopfLiouvilleBianchi4D.liouville_csc_sq_cancellation_and_ground_state_exact
#print axioms Aperanton.HopfLiouvilleBianchi4D.hopf_jacobi_identity_and_integral_spectral_gap_ge_two
#print axioms Aperanton.HopfLiouvilleBianchi4D.pure_gauge_zero_curl_and_bianchi_3cube_identity
#print axioms Aperanton.HopfLiouvilleBianchi4D.hodge_lorenz_4d_cross_cancellation
#print axioms Aperanton.HopfLiouvilleBianchi4D.gershgorin_staple_vs_conditioned_hodge
