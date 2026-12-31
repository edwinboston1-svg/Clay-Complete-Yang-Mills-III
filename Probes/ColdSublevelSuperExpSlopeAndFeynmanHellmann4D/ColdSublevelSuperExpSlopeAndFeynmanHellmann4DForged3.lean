/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# Forged Control 3: Mode Multiplicity `I.card` Bent to `1` in `sum_mul_log_inv_le_shannon`

Countermodel: `I = univ : Finset (Fin 2)`, `x = fun _ ↦ 1 / 2`, `S = 1`:
LHS `= log 2 > 0 = 1 * log (1 / 1)`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

example (x : Fin 2 → ℝ)
    (hx_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i)
    (hS_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)), x i) :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)), x i * Real.log (1 / x i)) ≤
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), x i) *
        Real.log (1 / ∑ i ∈ (Finset.univ : Finset (Fin 2)), x i) :=
  sum_mul_log_inv_le_shannon (Finset.univ : Finset (Fin 2)) x hx_nn hS_pos
