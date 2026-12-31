/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellAffineLSISubGamma4D

/-!
# Forged Control 4 for `Aperanton.CurvedShellAffineLSISubGamma4D`

**Bent hypothesis:** Replaces `hR : 1 ≤ R` with `hR_bad : 0 ≤ R` AND strengthens RHS to `1 / 8`?
Wait: at `R = 0`, `(0 : ℝ) ^ 8 * ... = 0 ≤ 9 / 8` would still be true! Instead, bend `hw` in
`fourD_shell_bernstein_pole_and_cumulant_sum_le` from `w_sh k ≤ 1` to `w_sh k ≤ 100`.
**Countermodel:** Take `C_pole = 1`, `C_var = 0`, `c_mgf = 1`: then `β_pv = 2`. At `β = 2`,
`R = 1`, `N_shells = 1`, `w_sh 0 = 100`, `c_sh 0 = 0`, `θ_sh 0 = 1 / 2` (`≤ 1 / (2 * 1 ^ 4)`):
`θ_sh 0 * (c_mgf * 1 ^ 4 * w_sh 0) = (1 / 2) * 100 = 50 > 1 / 2`, falsifying the first conjunct!

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellAffineLSISubGamma4DForged4

open Finset
open Aperanton.CurvedShellAffineLSISubGamma4D

noncomputable section

theorem forged4_shell_pole_with_unbounded_weights
    {C_pole C_var c_mgf : ℝ} (hCp : 0 ≤ C_pole) (hCv : 0 ≤ C_var) (hcm : 0 ≤ c_mgf) :
    ∃ β_pv : ℝ, 1 ≤ β_pv ∧
      ∀ {β : ℝ}, β_pv ≤ β →
      ∀ {R : ℕ}, 1 ≤ R →
      ∀ (N_shells : ℕ) (w_sh c_sh θ_sh : ℕ → ℝ),
      (∀ k < N_shells, 0 ≤ w_sh k ∧ w_sh k ≤ 100) →
      (∀ k < N_shells, c_sh k ≤ C_var / (β * ((R + k : ℝ)) ^ 9)) →
      (∀ k < N_shells, θ_sh k ≤ C_pole / (β * ((R + k : ℝ)) ^ 4)) →
      (∀ k < N_shells, θ_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ≤ 1 / 2) ∧
      (∑ k ∈ Finset.range N_shells,
          2 * c_sh k * (c_mgf * (R : ℝ) ^ 4 * w_sh k) ^ 2 ≤
        Real.log (5 / 4)) := by
  obtain ⟨β_pv, hβ1, hmain⟩ :=
    fourD_shell_bernstein_pole_and_cumulant_sum_le hCp hCv hcm
  exact ⟨β_pv, hβ1, fun {β} hβ {R} hR N_shells w_sh c_sh θ_sh hw_bad hc hθ ↦
    hmain hβ hR N_shells w_sh c_sh θ_sh hw_bad hc hθ⟩

end

end Aperanton.CurvedShellAffineLSISubGamma4DForged4
