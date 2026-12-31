/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientTwoBridgeCorrelator4D

/-!
# Control `Forged2` for `Aperanton.QuotientTwoBridgeCorrelator4D`

Bends the relative cocycle condition `torusD2 (cube4 M) A ω c = 0` on `relBoxCubePred` in
`relBox_H2_exact` to the tautology `= torusD2 (cube4 M) A ω c`. Lean must refuse `hcl_bad` with a
single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientTwoBridgeCorrelator4DForged2

open Aperanton Aperanton.ClayMillenniumSpec4D Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.MonopoleFreeOpenCylinder4D (Cube4D torusD1 torusD2)
open Aperanton.QuotientTwoBridgeCorrelator4D

theorem forged2_relBox_H2_exact_without_cocycle
    (M L : ℕ) (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M))
    (A : Type*) [iA : AddCommGroup A]
    (ω : Plaquette4D (cube4 M) → A)
    (hsupp : ∀ p : Plaquette4D (cube4 M), ¬ relBoxPlaqPred M L z₀ p → ω p = 0)
    (hcl_bad : ∀ c : Cube4D (cube4 M), relBoxCubePred M L z₀ c →
      torusD2 (cube4 M) A ω c = torusD2 (cube4 M) A ω c) :
    ∃ η : Link4D (cube4 M) → A,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → η e = 0) ∧
      torusD1 (cube4 M) A η = ω :=
  @relBox_H2_exact M L hL hM z₀ A iA ω hsupp hcl_bad

end Aperanton.QuotientTwoBridgeCorrelator4DForged2
