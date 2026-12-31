import Aperanton.FiniteGroupColdControl4D

set_option linter.style.header false
set_option linter.style.longLine false
-- The module's row carries `[Fintype H] [DecidableEq H]` and the module sets these two options
-- (its lines 35 and 36); the control keeps the row's own binder list.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

open Aperanton.FiniteGroupColdControl4D

-- Forged 2 (written 2026-12-02): a HYPOTHESIS is bent and handed to the module's own row.
-- `finiteGroup_has_strict_plaq_gap` asks a strict maximum at the identity (`s g < s 1`); here
-- only `s g ≤ s 1` is assumed. The unbent copy is K-FG2 of `FiniteGroupColdControlProbe`.
theorem forged_finite_gap_without_strict_maximum (H : Type*) [Group H] [Fintype H]
    [DecidableEq H] [Nontrivial H] {s : H → ℝ} (hweak : ∀ g : H, g ≠ 1 → s g ≤ s 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : H, g ≠ 1 → s g ≤ s 1 - δ :=
  finiteGroup_has_strict_plaq_gap H hweak
