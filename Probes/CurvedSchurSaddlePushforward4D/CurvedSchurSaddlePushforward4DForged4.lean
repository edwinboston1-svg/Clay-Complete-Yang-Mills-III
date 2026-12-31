/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D

/-!
# Forged Control 4 for `Aperanton.CurvedSchurSaddlePushforward4D`

Weakens `(ha : 0 < a)` to `(ha_bad : 0 ≤ a)` in `multicomp_schurCoarseMat_gaussian_pushforward`
(reflecting the `a = 0` inter-block toron zero modes of `nonTreeHessMat Nc 0`). Must fail with
`LEAN_RC=1` and a single `Application type mismatch` error.
-/

set_option autoImplicit false

namespace Aperanton.Probes.CurvedSchurSaddlePushforward4D

open Aperanton.LatticeGaugeModel4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CurvedSchurSaddlePushforward4D

theorem forged4_zero_sharpness_multicomp_schur
    {Nc : Fin 4 → ℕ} [inst : ∀ μ, NeZero (Nc μ)] (d : ℕ)
    {a β : ℝ} (ha_bad : 0 ≤ a) (hβ : 0 < β) (B : Link4D Nc → Fin d → ℝ) :
    0 < (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d :=
  (@multicomp_schurCoarseMat_gaussian_pushforward Nc inst d a β ha_bad hβ B).1

end Aperanton.Probes.CurvedSchurSaddlePushforward4D
