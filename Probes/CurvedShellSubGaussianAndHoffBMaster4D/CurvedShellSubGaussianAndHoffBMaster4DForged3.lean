/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

/-!
# Forged Control 3 (Weakening `164 ≤ β_std` to `100 ≤ β_std` in `CSHM3`)

Must FAIL with a single Lean type error (`100 ≤ β_std` does not establish `164 ≤ β_std`).
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged3

open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

private lemma forged3_weak_beta_100
    {β_std : ℝ} (hβ_weak : 100 ≤ β_std) :
    96 * (16 * Real.exp (-(3 / 4 : ℝ) * β_std * (1 / 12 : ℝ))) < 1 / 16 :=
  (gd2_block96_complement_tail_at_164 (β_std := β_std) hβ_weak).2

end Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged3
