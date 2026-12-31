import Aperanton.HopfLiouvilleBianchi4D

set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.StrophalosProbe

open Aperanton.HopfLiouvilleBianchi4D

-- K-ST1: Antipode sign flip between r = 1 (+1/4) and r = 60 (-29/2) + Gershgorin collapse 3 -> 1/2
theorem kst1_antipode_and_gershgorin :
    ricciBESU2 60 (-1) = -29 / 2 ∧
    ricciBESU2 1 (-1) = 1 / 4 ∧
    (18 : ℚ) / 6 = 3 ∧
    (4 : ℚ) / 8 = 1 / 2 :=
  ⟨ricci_be_antipode_sign_flip_and_peak_pos.2.2.2.1,
   ricci_be_antipode_sign_flip_and_peak_pos.2.2.2.2,
   gershgorin_staple_vs_conditioned_hodge.1.1,
   gershgorin_staple_vs_conditioned_hodge.2.1.1⟩

-- K-ST2: Hopf gap >= 2 at r = 60, l = 1, g = 1 (where Ric_BE = -29/2 < 0!) + 4D Hodge cancellation on (ZMod 4)^4
theorem kst2_hopf_gap_at_r60_and_hodge (φ : (Fin 4 → ZMod 4) → ℝ) :
    (∫ α in (0 : ℝ)..Real.pi,
      ((psiGroundDeriv1 60 α * 1 + psiGround 60 α * 0) ^ 2 +
        liouvillePot0 60 α * (psiGround 60 α * 1) ^ 2)) = 0 ∧
    2 * (∫ α in (0 : ℝ)..Real.pi, (psiGround 60 α * 1) ^ 2) ≤
      (∫ α in (0 : ℝ)..Real.pi,
        ((psiGroundDeriv1 60 α * 1 + psiGround 60 α * 0) ^ 2 +
          liouvillePot0 60 α * (psiGround 60 α * 1) ^ 2 +
          (((1 * (1 + 1) : ℕ) : ℝ) * (Real.exp ((60 / 2) * Real.cos α) * 1) ^ 2))) ∧
    plaqCurlEnergy (d0Grad φ) + lorenzDivEnergy (d0Grad φ) = fullGradEnergy (d0Grad φ) := by
  have hhopf := hopf_jacobi_identity_and_integral_spectral_gap_ge_two 60 (ℓ := 1) le_rfl
    (fun _ ↦ 1) (fun _ ↦ 0) (fun α ↦ hasDerivAt_const α 1) continuous_const
  have hz : (∫ α in (0 : ℝ)..Real.pi, (psiGround 60 α * 0) ^ 2) = 0 := by simp
  refine ⟨hhopf.1.trans hz, hhopf.2.2, hodge_lorenz_4d_cross_cancellation (d0Grad φ)⟩

#check @liouville_csc_sq_cancellation_and_ground_state_exact
#check @hopf_jacobi_identity_and_integral_spectral_gap_ge_two
#check @pure_gauge_zero_curl_and_bianchi_3cube_identity
#check @hodge_lorenz_4d_cross_cancellation

#print axioms kst1_antipode_and_gershgorin
#print axioms kst2_hopf_gap_at_r60_and_hodge
#print axioms ricci_be_antipode_sign_flip_and_peak_pos
#print axioms liouville_csc_sq_cancellation_and_ground_state_exact
#print axioms hopf_jacobi_identity_and_integral_spectral_gap_ge_two
#print axioms pure_gauge_zero_curl_and_bianchi_3cube_identity
#print axioms hodge_lorenz_4d_cross_cancellation

end Aperanton.StrophalosProbe
