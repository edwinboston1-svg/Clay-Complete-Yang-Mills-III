import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open scoped InnerProductSpace
open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 6 (Section 63/64 K49): Tries to pass `poincare_diag_deriv_re_eq_zero_and_real_without_I_refused`
-- (`¬ ∃ E : ℝ, E ≠ 0 ∧ HasDerivAt ... (E : ℂ) 0`) as a non-zero real generator derivative without `Complex.I`.
theorem forged_real_generator_without_I
    (core : GroundedYangMills4DCore SU3Group su3IsCompactConnectedSimpleLieGroup)
    (ψ : core.H) :
    ∃ E : ℝ, E ≠ 0 ∧
      HasDerivAt (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨t • basisVec4 0, 1⟩ ψ⟫_ℂ) (E : ℂ) 0 :=
  (poincare_diag_deriv_re_eq_zero_and_real_without_I_refused core ψ (basisVec4 0)).2.1
