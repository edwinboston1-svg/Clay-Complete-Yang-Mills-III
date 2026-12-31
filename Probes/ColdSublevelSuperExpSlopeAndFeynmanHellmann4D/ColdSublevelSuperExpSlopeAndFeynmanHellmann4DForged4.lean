/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# Forged Control 4: Sublevel Ceiling `A ≤ 1 / 4` Bent to `A ≤ 2` in `CSFH4b`

Countermodel: `I = univ : Finset (Fin 2)`, `L = 1`, `m 0 β = 1 / 100`, `m 1 β = log 2`, `A = 2`,
`γ = 0`, `m' 0 = 10`, `m' 1 = 0`: `1 / (1 + S1) - x 0 / (1 + S2) < 0` flips the sign of `- m' 0`,
giving positive LHS `> 0 =` RHS.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Finset
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

example (m : Fin 2 → ℝ → ℝ) (m' : Fin 2 → ℝ) (β : ℝ)
    (hm_pos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < m i β)
    {A γ : ℝ} (hA_bad : A ≤ 2) (hγ_nn : 0 ≤ γ)
    (hdef : 2 * Real.log (1 + ∑ i ∈ (Finset.univ : Finset (Fin 2)), Real.exp (-(1 : ℝ) * m i β)) -
      Real.log (1 + ∑ i ∈ (Finset.univ : Finset (Fin 2)), Real.exp (-(1 : ℝ) * m i β) ^ 2) ≤ A)
    (hgap_beta : ∀ i ∈ (Finset.univ : Finset (Fin 2)), -m' i / m i β ≤ γ) :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)), 2 * (-m' i / m i β) *
      (Real.exp (-(1 : ℝ) * m i β) * Real.log (1 / Real.exp (-(1 : ℝ) * m i β))) *
      (1 / (1 + ∑ j ∈ (Finset.univ : Finset (Fin 2)), Real.exp (-(1 : ℝ) * m j β)) -
        Real.exp (-(1 : ℝ) * m i β) /
          (1 + ∑ j ∈ (Finset.univ : Finset (Fin 2)), Real.exp (-(1 : ℝ) * m j β) ^ 2))) ≤
      2 * γ * ((Real.exp A - 1) *
        max (Real.log (((Finset.univ : Finset (Fin 2)).card : ℝ))) 0 + 1) :=
  spectralDefect_deriv_le_of_gap_beta_ratio (Finset.univ : Finset (Fin 2)) 1 m m' β hm_pos
    (A := A) (γ := γ) hA_bad hγ_nn hdef hgap_beta
