/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Control `Forged4` (Genuine `ymExpect4D (SUNGroup 2)` Reflection-Positivity Support Control in
# `MOAF3c`) for `Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D`

Drops the `¬ isNegHalfLink n` positive-half support hypothesis `hF_supp` in
`su2_ymConnCumulant4_refl_quadruple_lower_bound` (refuted on `ymExpect4D (SUNGroup 2)` at `β = 0`
on `cube4 4` in `Probe.P3` / `MOAF3d`, where `F_anti = X₀ - X₀ ∘ reflLinkConfig0` has mean `0`
and reflected variance `-2 < 0`). Lean must reject `hF_bad` with `LEAN_RC=1` and zero
metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged4

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

theorem forged4_drop_posHalf_support_in_su2_refl_cumulant4
    (n : ℕ) [h2n : NeZero (2 * n)] (hn : 0 < n) (β : ℝ)
    (F H : (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ)
    (hF : Continuous F) (hH : Continuous H)
    (hF_bad : ∀ U : Link4D (cube4 (2 * n)) → SUNGroup 2, F U = F U)
    (hH_supp : ∀ U V : Link4D (cube4 (2 * n)) → SUNGroup 2,
      (∀ e : Link4D (cube4 (2 * n)), ¬ isNegHalfLink n e → U e = V e) → H U = H V) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let Fc : (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ :=
      fun U ↦ F U - ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n)) F
    let Hc : (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ :=
      fun U ↦ H U - ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n)) H
    let Y : Fin 4 → (Link4D (cube4 (2 * n)) → SUNGroup 2) → ℝ :=
      ![fun U ↦ F (reflLinkConfig0 U), fun U ↦ H (reflLinkConfig0 U), F, H]
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) ∧
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    (ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
        (fun U ↦ Fc (reflLinkConfig0 U) * Hc U)) ^ 2 ≤
      ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ∧
    0 ≤ ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U) * Fc U * Hc U) -
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ Fc (reflLinkConfig0 U) * Hc (reflLinkConfig0 U)) *
          ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ Fc U * Hc U) ∧
    -2 * ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Fc (reflLinkConfig0 U) * Fc U) *
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ Hc (reflLinkConfig0 U) * Hc U) ≤
      ymConnCumulant4 (SUNGroup 2) F₂.wilsonPlaq β (cube4 (2 * n)) Y :=
  @su2_ymConnCumulant4_refl_quadruple_lower_bound n h2n hn β F H hF hH hF_bad hH_supp

end Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged4
