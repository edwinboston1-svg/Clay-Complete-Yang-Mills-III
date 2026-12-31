/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

/-!
# Forged Control 3 (Weakening `0 ≤ β` to `-1 ≤ β` in `SCFE2b`)
-/

set_option autoImplicit false

namespace Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged3

open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

private lemma forged3_neg_beta {β : ℝ} (hβ_bad : -1 ≤ β) (x y : Fin 1 → ℝ) :
    extendedFibrePotential (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) β (Real.pi / 3)
        (fun i ↦ (x i + y i) / 2) ≤
      (extendedFibrePotential (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) β (Real.pi / 3) x +
        extendedFibrePotential (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) β (Real.pi / 3) y) / 2 -
        ((β * Real.cos (Real.pi / 3) * 1) / 8) * ∑ i : Fin 1, (1 : ℝ) * (x i - y i) ^ 2 :=
  (extendedFibre_agreement_and_midpoint_strong_convexity
    (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) (fun _ ↦ 1) (β := β) (r₀ := Real.pi / 3) (γ_fib := 1)
    hβ_bad (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (fun v ↦ by simp)).2 x y

end Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged3
