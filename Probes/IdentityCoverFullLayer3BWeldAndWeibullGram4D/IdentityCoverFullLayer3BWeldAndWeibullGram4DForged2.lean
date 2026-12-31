/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

/-!
# Forged Control 2: Bending Strict `<` to `≤` in `IC-W2b3` Gram Separation

Exhibits the concrete `D = 2` countermodel `v = ![1, 1] : Fin 2 → ℂ` (`v_diag = 1`, `ε_off = 1`,
`((2 - 1 : ℕ) : ℝ) * 1 ≤ 1` holds non-strictly while `¬ LinearIndependent ℂ v`), and verifies that
passing `≤` in place of `<` in `strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound` fails.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged2

open Finset
open scoped InnerProductSpace
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D

noncomputable section

/-- Real countermodel: `v 0 = v 1 = (1 : ℂ)` satisfies `1 ≤ ‖v i‖ ^ 2`, `‖⟪v i, v j⟫_ℂ‖ ≤ 1`, and
    non-strict `((2 - 1 : ℕ) : ℝ) * 1 ≤ 1`, yet `¬ LinearIndependent ℂ v`. -/
theorem countermodel_nonstrict_gram_sep :
    let v : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
    (∀ i : Fin 2, (1 : ℝ) ≤ ‖v i‖ ^ 2) ∧
    (∀ i j : Fin 2, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ (1 : ℝ)) ∧
    ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
    ¬ LinearIndependent ℂ v := by
  intro v
  exact ⟨fun _ ↦ by simp [v], fun _ _ _ ↦ by simp [v], by norm_num,
    nonStrict_diag_dominant_gram_counterexample.2⟩

/-- Intentional bent invocation: passes non-strict `hsep_le : ((2 - 1 : ℕ) : ℝ) * 1 ≤ 1` where
    strict `<` is required. -/
theorem forged2_bent_nonstrict_gram_sep :
    let v : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
    (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2) ∧
    LinearIndependent ℂ v := by
  let v : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
  have hdiag : ∀ i : Fin 2, (1 : ℝ) ≤ ‖v i‖ ^ 2 := fun _ ↦ by simp [v]
  have hoff : ∀ i j : Fin 2, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ (1 : ℝ) := fun _ _ _ ↦ by simp [v]
  have hsep_le : ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) ≤ (1 : ℝ) := by norm_num
  exact @strictly_diag_dominant_gram_of_diag_floor_and_offDiag_bound
    2 ℂ _ _ v 1 1 hdiag hoff hsep_le

end

end Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4DForged2
