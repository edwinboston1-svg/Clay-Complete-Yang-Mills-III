/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

set_option autoImplicit false

namespace Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

open Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

/-- Forged probe 4: omits `∀ k, |F (k + 1) - F k| ≤ C_diff * (1 / 9)^k` in
    `l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D`. Must fail with 1 error and `0 ?m`. -/
theorem forged4_omits_cauchy_step
    (e_loc e_poly : ℕ → ℝ) {R_loc R_poly A₀ C_lp C_pl ρ_p S_loc S_poly : ℝ}
    (hA₀ : 0 ≤ A₀) (hClp : 0 ≤ C_lp) (hCpl : 0 ≤ C_pl) (hρ : 0 ≤ ρ_p)
    (hinit : l3PolymerBanachInvariantBall R_loc R_poly (e_loc 0) (e_poly 0))
    (hnn : ∀ k : ℕ, 0 ≤ e_loc k ∧ 0 ≤ e_poly k)
    (hstep_loc : ∀ k : ℕ, e_loc (k + 1) ≤ (A₀ / 9) * e_loc k + C_lp * e_poly k + S_loc)
    (hstep_poly : ∀ k : ℕ, e_poly (k + 1) ≤ C_pl * e_loc k + ρ_p * e_poly k + S_poly)
    (hball_loc : (A₀ / 9) * R_loc + C_lp * R_poly + S_loc ≤ R_loc)
    (hball_poly : C_pl * R_loc + ρ_p * R_poly + S_poly ≤ R_poly)
    (F : ℕ → ℝ) {C_diff : ℝ} (hC : 0 ≤ C_diff) :
    CauchySeq F :=
  (l3_multiscale_polymer_contraction_and_cauchy_cutoff_4D
    e_loc e_poly (R_loc := R_loc) (R_poly := R_poly) (A₀ := A₀) (C_lp := C_lp) (C_pl := C_pl)
    (ρ_p := ρ_p) (S_loc := S_loc) (S_poly := S_poly) hA₀ hClp hCpl hρ hinit hnn
    hstep_loc hstep_poly hball_loc hball_poly
    F (C_diff := C_diff) hC (rfl : (0 : ℝ) = 0)).2.2.1

end Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
