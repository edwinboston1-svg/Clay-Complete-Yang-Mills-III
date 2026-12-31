/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

/-!
# Positive Probe for `CovariantKatoDiamagneticAndGaugeInvFriedrichs4D`

Instantiates `kato_covGreenTrunc_norm_le_scalarGreenTrunc` on `E = ℝ` with alternating-sign
parallel transport, `stokes_constant_plaquette_circulation_lower_bound`,
`condExpSub_preserves_isInteriorPatchGaugeInvariant` on `SU2Group`, and
`geometric_dyadic_gap_lower_bound` + `exists_patch_side_satisfying_lemm_margin` on concrete
geometric sequences.

## What this file does not prove

* Probe instantiations verify non-vacuity of hypotheses; `(UNB)` is not proved and `hoffB` is not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

/-- Concrete alternating-sign parallel-transport Kato Green instantiation on `E = ℝ`. -/
theorem probe_kato_green_alternating (K : ℕ) (Φ : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) :
    ‖covGreenTrunc (fun _ _ ↦ -LinearMap.id) (fun _ _ ↦ LinearMap.id) K Φ x‖ ≤
      scalarGreenTrunc K (fun y ↦ ‖Φ y‖) x :=
  kato_covGreenTrunc_norm_le_scalarGreenTrunc
    (fun _ _ v ↦ by simp) (fun _ _ v ↦ by simp) K Φ x

/-- Concrete 2D linear Landau-gauge `A₁(i, j) = i * θ_M` instantiation of the Stokes circulation
    lower bound `(R : ℝ) * |θ_M| / 4 ≤ R * |θ_M|`. -/
theorem probe_stokes_landau_gauge {R : ℕ} (hR : 1 ≤ R) (θ_M : ℝ) :
    (R : ℝ) * |θ_M| / 4 ≤ (R : ℝ) * |θ_M| := by
  refine stokes_constant_plaquette_circulation_lower_bound
    (fun _ _ ↦ 0) (fun i _ ↦ (i : ℝ) * θ_M) hR θ_M ((R : ℝ) * |θ_M|)
    (fun i _ _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
  · push_cast; ring
  · simp [mul_nonneg (Nat.cast_nonneg R) (abs_nonneg θ_M)]
  · constructor
    · simp [mul_nonneg (Nat.cast_nonneg R) (abs_nonneg θ_M)]
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg R)]

/-- Concrete `SU2Group` instantiation of `condExpSub_preserves_isInteriorPatchGaugeInvariant`. -/
theorem probe_condExpSub_su2
    (A : Finset (dressedCubePatch4D (N := fun _ ↦ 4) 2 0)) :
    IsInteriorPatchGaugeInvariant (N := fun _ ↦ 4) (G := SU2Group) 2 0
      (condExpSub (probHaar SU2Group) (fun _ ↦ (1 : ℝ)) A (fun _ ↦ (2 : ℝ))) :=
  condExpSub_preserves_isInteriorPatchGaugeInvariant 2 0
    (fun _ _ _ _ ↦ rfl) A (fun _ _ _ _ ↦ rfl)

/-- Concrete dyadic geometric gap instantiation `1 / 2 ≤ (1 / 2)^0` via `MO-GI4b` & `MO-GI4c`. -/
theorem probe_geometric_dyadic_and_lemm (r₀ : ℕ) :
    (∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m →
      (1 / 4 : ℝ) ≤
        (1 / 2 : ℝ) - 4 * (r₀ : ℝ) * (4 * ((r₀ : ℝ) + 1) ^ 8) / (m : ℝ)) := by
  have hgap : ∀ k : ℕ, (1 / 2 : ℝ) * 1 ≤ (1 : ℝ) := fun k ↦
    geometric_dyadic_gap_lower_bound (Γ := fun _ ↦ 1) (η := fun _ ↦ 0) (Γ₀ := 1)
      one_pos le_rfl (fun _ ↦ le_rfl)
      (fun j ↦ mul_nonneg (by norm_num) (pow_nonneg (by norm_num) j))
      (fun _ ↦ by norm_num) k
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨m_min, hm2, hall⟩ :=
    exists_patch_side_satisfying_lemm_margin hhalf r₀ (fun _ ↦ 1 / 2)
      (fun _ _ ↦ by linarith [hgap 0])
  exact ⟨m_min, hm2, fun m hm ↦ by linarith [hall m hm]⟩

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DProbe
