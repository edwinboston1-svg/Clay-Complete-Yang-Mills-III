/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

set_option autoImplicit false

namespace Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged2

open Finset
open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

/-- Negative control 2: weakens `(hpd : p < d)` to `(hpd_bad : p ≤ d)` in
    `torus_codim_patch_obstruction_dichotomy.1` (where top-degree `p = d = 4` cycles vanish on
    `T^d \ D_{x₀}`). Must be refused by Lean (`LEAN_RC=1`, 1 error). -/
theorem forged_codim_le_dim
    {d L m p : ℕ} [NeZero L] (hm1 : 1 ≤ m) (hmL : m < L)
    (x₀ : Fin d → ZMod L) (S_dirs : Finset (Fin d))
    (hcard : S_dirs.card = p) (hp1 : 1 ≤ p) (hpd_bad : p ≤ d) :
    ∃ c : Fin d → ZMod L,
      let z := torusSubtorusChain S_dirs c
      (∀ x ∈ torusCubePatchD m x₀, z x = 0) ∧
      (∀ ν ∉ S_dirs, ∀ x : Fin d → ZMod L, z (Function.update x ν (x ν + 1)) = z x) ∧
      (∑ x : Fin d → ZMod L, z x) = (L : ℤ) ^ (d - p) ∧
      (L : ℤ) ≤ ∑ x : Fin d → ZMod L, z x :=
  (torus_codim_patch_obstruction_dichotomy hm1 hmL).1 x₀ S_dirs hcard hp1 hpd_bad

end Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged2
