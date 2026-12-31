/-
  Aperanton/CMDeuringDatumInhabitant.lean -- TWO LEMMAS OF THE OPERATOR'S PASTE OF 2026-11-17 FOR
  LANE 2: BOTH ROOTS OF `X² − tX + p` STABILISE THE LATTICE OF A FORM OF DISCRIMINANT `t² − 4p`, WITH
  A MATRIX OF TRACE `t` AND DETERMINANT `p`; AND IN THE FUNDAMENTAL DOMAIN `|cτ + d|² ≤ 1` FORCES
  `c ∈ {−1, 0, 1}`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 40 (staked before this module, commit 18a9b28353).  The statements are the paste's; the
  module is landed by seat iii-6f, 2026-11-17.

  WHAT THIS IS NOT.  A term of `CMFpStabBound.CMDeuringCompleteDatum p`.  That structure asks
  `DeuringLiftAt p t` at every trace of the Hasse range; the module that would build it from these
  two lemmas is described in the paste and is not written.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

@[expose] public section

namespace Aperanton.CMDeuringDatumInhabitant

/-- Step 1 of the paste: both roots `ω_ε` (`ε² = 1`) of `X² − tX + p` stabilise `ℤ + ℤ τ` for a
root `τ` of a form `[A, B, C]` with `4AC − B² = 4p − t²`: `ω = m₁ + εAτ` is a root, it maps `τ` to
`−εC + m₂τ`, and the matrix has trace `t` and determinant `p`. -/
theorem both_omega_branches_stabilize_form_lattice
    {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    (A B C p t eps m1 m2 tau : R)
    (heps : eps ^ 2 = 1)
    (hquad : A * tau ^ 2 + B * tau + C = 0)
    (hdisc : 4 * A * C - B ^ 2 = 4 * p - t ^ 2)
    (hm1 : 2 * m1 = t + eps * B)
    (hm2 : 2 * m2 = t - eps * B) :
    let om := m1 + eps * A * tau
    om ^ 2 - t * om + p = 0 ∧
    om * tau = -eps * C + m2 * tau ∧
    m1 + m2 = t ∧
    m1 * m2 - (-eps * C) * (eps * A) = p := by
  intro om
  have h4_ne : (4 : R) ≠ 0 := by norm_num
  have h2_ne : (2 : R) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h4_ne
    rw [mul_zero]
    have h_exp : 4 * (om ^ 2 - t * om + p) =
        (2 * m1 + 2 * eps * A * tau) ^ 2 - 2 * t * (2 * m1 + 2 * eps * A * tau) + 4 * p := by
      dsimp [om]; ring
    rw [h_exp, hm1]
    linear_combination (4 * A * eps ^ 2) * hquad + (B ^ 2 - 4 * A * C) * heps - 1 * hdisc
  · apply mul_left_cancel₀ h2_ne
    have h_tau : 2 * (om * tau - (-eps * C + m2 * tau)) =
        (2 * m1) * tau + 2 * eps * A * tau ^ 2 + 2 * eps * C - (2 * m2) * tau := by
      dsimp [om]; ring
    have h_zero : 2 * (om * tau - (-eps * C + m2 * tau)) = 0 := by
      rw [h_tau, hm1, hm2]
      linear_combination (2 * eps) * hquad
    linear_combination (1 : R) * h_zero
  · apply mul_left_cancel₀ h2_ne
    linear_combination hm1 + hm2
  · apply mul_left_cancel₀ h4_ne
    have h_det : 4 * (m1 * m2 - (-eps * C) * (eps * A)) =
        (2 * m1) * (2 * m2) + 4 * eps ^ 2 * A * C := by ring
    rw [h_det, hm1, hm2]
    linear_combination (4 * A * C - B ^ 2) * heps + 1 * hdisc

/-- Step 4 of the paste: `|c τ + d|² ≤ 1` and `Im(τ)² ≥ 3/4` force `c ∈ {−1, 0, 1}`. -/
theorem sl2z_fundamental_domain_c_bound
    (c d : ℤ) (re_tau im_tau : ℝ)
    (him : (3 / 4 : ℝ) ≤ im_tau ^ 2)
    (hstep : ((c : ℝ) * re_tau + (d : ℝ)) ^ 2 + (c : ℝ) ^ 2 * im_tau ^ 2 ≤ 1) :
    c = -1 ∨ c = 0 ∨ c = 1 := by
  have hc2_real : (3 / 4 : ℝ) * (c : ℝ) ^ 2 ≤ 1 := by
    have hsq : 0 ≤ ((c : ℝ) * re_tau + (d : ℝ)) ^ 2 := sq_nonneg _
    have hmul : (c : ℝ) ^ 2 * (3 / 4 : ℝ) ≤ (c : ℝ) ^ 2 * im_tau ^ 2 :=
      mul_le_mul_of_nonneg_left him (sq_nonneg _)
    linarith
  have hc2_int : 3 * c ^ 2 ≤ 4 := by
    have h4 : (3 : ℝ) * (c : ℝ) ^ 2 ≤ 4 := by linarith
    exact_mod_cast h4
  have h_lo : -1 ≤ c := by nlinarith
  have h_hi : c ≤ 1 := by nlinarith
  omega

end Aperanton.CMDeuringDatumInhabitant

#print axioms Aperanton.CMDeuringDatumInhabitant.both_omega_branches_stabilize_form_lattice
#print axioms Aperanton.CMDeuringDatumInhabitant.sl2z_fundamental_domain_c_bound
