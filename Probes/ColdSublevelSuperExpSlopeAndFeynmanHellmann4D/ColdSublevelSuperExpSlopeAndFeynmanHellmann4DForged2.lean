/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# Forged Control 2: Excited Ratio `x i ≤ 1` Bent to `x i ≤ 4` in `CSFH3b`

Countermodel: `I = univ : Finset (Fin 1)`, `x 0 = 4`, `A = log 2`:
`2 log 5 - log 17 = log (25 / 17) < log 2`, yet `∑ x i = 4 > exp (log 2) - 1 = 1`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

example (x : Fin 1 → ℝ) (hx0 : ∀ i ∈ (Finset.univ : Finset (Fin 1)), 0 ≤ x i)
    (hx_bad : ∀ i ∈ (Finset.univ : Finset (Fin 1)), x i ≤ 4) {A : ℝ}
    (hdef : 2 * Real.log (1 + ∑ i ∈ (Finset.univ : Finset (Fin 1)), x i) -
      Real.log (1 + ∑ i ∈ (Finset.univ : Finset (Fin 1)), x i ^ 2) ≤ A) :
    ∑ i ∈ (Finset.univ : Finset (Fin 1)), x i ≤ Real.exp A - 1 :=
  excited_sum_le_exp_sub_one_of_spectralDefect (Finset.univ : Finset (Fin 1)) x hx0 hx_bad
    (A := A) hdef
