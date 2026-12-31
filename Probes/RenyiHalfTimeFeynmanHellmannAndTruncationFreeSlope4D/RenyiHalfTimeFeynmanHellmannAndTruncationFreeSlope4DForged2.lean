/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-!
# Forged Control 2: `-m' i ≤ γ_dn * m_gap i β` Bent to `γ_dn * m_gap i β ≤ m' i` in `RHFD2a`

Countermodel: when `m' i = -100 * m_gap i β` (`γ_dn = 1`), the excited sum surges upward rapidly
and `dD` exceeds `2 * γ_dn * D_half + γ_up * D_full` by a factor of `100`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged2

open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

theorem forged_wrong_sign_gap_drift
    {m_gap : Fin 1 → ℝ → ℝ} {m' : Fin 1 → ℝ} {L β γ_dn γ_up : ℝ}
    (hL : 0 < L) (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hm_pos : ∀ i : Fin 1, 0 < m_gap i β)
    (hder : ∀ i : Fin 1, HasDerivAt (m_gap i) (m' i) β)
    (hdn_bent : ∀ i : Fin 1, γ_dn * m_gap i β ≤ m' i)
    (hup : ∀ i : Fin 1, m' i ≤ γ_up * m_gap i β) :
    ∃ dD : ℝ, HasDerivAt (renyiGapDefect m_gap (2 * L)) dD β ∧
      dD ≤ 2 * γ_dn * renyiGapDefect m_gap L β + γ_up * renyiGapDefect m_gap (2 * L) β :=
  @hasDerivAt_renyiGapDefect_and_slope_le (Fin 1) inferInstance m_gap m' L β γ_dn γ_up
    hL hγ_dn hγ_up hm_pos hder hdn_bent hup

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged2
