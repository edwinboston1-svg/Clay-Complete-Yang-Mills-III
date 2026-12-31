/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

/-!
# Forged Control 2 (Weakening `ε_sf ≤ 1 / 4` to `ε_sf ≤ 1 / 2` in `CSHM1b`)

Must FAIL with a single Lean type error (`ε_sf ≤ 1 / 2` does not establish `ε_sf ≤ 1 / 4`).
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged2

open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

private lemma forged2_weak_eps_sf_half
    {ε_sf : ℝ} (hε_weak : ε_sf ≤ 1 / 2) :
    (1 / 18 : ℝ) * ∑ _b : Fin 1, ∑ _i : Fin 0, ((0 : ℝ)) ^ 2 ≤ ∑ _b : Fin 1, (0 : ℝ) :=
  allM0_curved_fibre_one_eighteenth_floor
    (fun (_ : Fin 0) (_ : Fin 0) ↦ 0) (fun _ _ ↦ 0) (fun (_ : Fin 0) _ _ ↦ 0)
    (fun b _ ↦ b) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (ε_sf := ε_sf) (δ_curv := 1 / 36) hε_weak le_rfl
    (fun _ p ↦ Fin.elim0 p) (fun r ↦ Fin.elim0 r) (fun _ ↦ by simp) (fun _ ↦ by simp)

end Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged2
