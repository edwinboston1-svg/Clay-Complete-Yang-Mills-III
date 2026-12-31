/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D

/-!
# Positive KAT & Axiom Probe for `WittenSteinCramerRaoAndBondMoveWobbleBridge4D`
-/

set_option autoImplicit false

namespace Aperanton.WittenSteinWobbleProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D Aperanton.BondMoveAllAxes4D
open Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D

noncomputable section

/-- **K1:** Trivial 1-point (`Unit`) check of `witten_stein_canonical_grad_cramer_rao_bound`
    at `w₀ = 1, g = -1, d₁ = 1, S₁ = 2, N₁ = 2` (`κ = 1 - 1 = 0 ≤ 1 - 4/4 = 0`). -/
theorem kat1_witten_stein_unit_exact :
    (0 : ℝ) ≤ (∫ _ : Unit, (1 : ℝ) * (2 : ℝ) ∂Measure.dirac ()) /
        (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) := by
  have hZ : 0 < ∫ _ : Unit, (1 : ℝ) ∂Measure.dirac () := by simp
  have hS2 : 0 < ∫ _ : Unit, (1 : ℝ) * (2 : ℝ) ^ 2 ∂Measure.dirac () := by simp
  have hκ : (0 : ℝ) =
      (∫ _ : Unit, (1 : ℝ) * (-(-1 : ℝ)) ∂Measure.dirac ()) /
        (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) -
      (∫ _ : Unit, (1 : ℝ) * (1 : ℝ) ^ 2 ∂Measure.dirac ()) /
        (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) := by simp
  exact (witten_stein_canonical_grad_cramer_rao_bound (Measure.dirac ())
    (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2) 0
    (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) hZ hS2 hκ
    (integrable_const _) (integrable_const _) (integrable_const _) (by simp)).1

/-- **K2:** Concrete `SU2Group` check of `stepAll_const_eq_six_plane_words` on `plane01` (`CCSS`)
    and `plane23` (`SSCC`) + `exists_permPlane4D_from_plane01` on `plane23`. -/
theorem kat2_su2_stepAll_plane01_and_plane23 (w₀ : SU2Group → ℝ) :
    stepAll SU2Group (fun _ ↦ w₀) plane01 =
      opS (opS (opC SU2Group (opC SU2Group w₀))) ∧
    stepAll SU2Group (fun _ ↦ w₀) plane23 =
      opC SU2Group (opC SU2Group (opS (opS w₀))) ∧
    ∃ σ : Equiv.Perm (Fin 4), permPlane4D σ plane01 = plane23 :=
  ⟨(stepAll_const_eq_six_plane_words SU2Group w₀).1,
   (stepAll_const_eq_six_plane_words SU2Group w₀).2.2.2.2.2,
   exists_permPlane4D_from_plane01 plane23⟩

/-- **K3:** Numerical Net-Notch Rescue check (`Δ_MK = 256/1000`, `ε_wob = 46/1000 > 0`
    still gives `+210/1000 > 0` per doubling and reaches `0` from `-2`). -/
theorem kat3_net_notch_rescue_numerical :
    ∃ K : ℕ, (0 : ℝ) ≤ (-2 : ℝ) + (K : ℝ) * ((256 : ℝ) / 1000 - 46 / 1000) := by
  let r : ℕ → ℝ := fun k ↦ (-2 : ℝ) + (k : ℝ) * ((256 : ℝ) / 1000 - 46 / 1000)
  let bm : ℕ → ℝ := fun k ↦ r k + (256 : ℝ) / 1000
  let wb : ℕ → ℝ := fun _ ↦ (46 : ℝ) / 1000
  obtain ⟨_, _, _, hreach⟩ := wobble_taylor_bridge_and_net_notch_rescue r bm wb
    (256 / 1000) (46 / 1000)
    (fun k ↦ by dsimp [r, bm, wb]; push_cast; ring)
    (fun k ↦ by dsimp [r, bm]; linarith)
    (fun _ ↦ le_rfl)
    (by norm_num)
  exact hreach 0


end

end Aperanton.WittenSteinWobbleProbe
