import Aperanton.HopfLiouvilleBianchi4D

open Aperanton.HopfLiouvilleBianchi4D

-- Forgery F-ST2: Calling hopf_jacobi_identity_and_integral_spectral_gap_ge_two without 1 <= l proof -> Application type mismatch
noncomputable def forged_hopf_l_zero :=
  hopf_jacobi_identity_and_integral_spectral_gap_ge_two 10 (ℓ := 0) (0 : ℕ)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun α ↦ hasDerivAt_const α 1) continuous_const
