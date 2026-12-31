/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

/-!
# Forged Control for Small-Field Gaussian Planar-Square Box Discharge

Tests `forged_superlog_schedule_claims_limit_one`, which claims the super-logarithmic 2^m schedule's
effective-coupling fourth power converges to 1 instead of freezing out to 0; the forged claim is
rejected by the kernel.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldGaussianPlanarSquareForged1

open Filter Topology
open scoped BigOperators
open Aperanton Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UVSmallFieldGaussianPlanarSquareDischarge4D

/-- FORGED CONTROL: Claims `(c₁ / (2^m - Δ₂ m))^2 → 1` along `β_super m = 2^m`, contradicting the
    `→ 0` freeze-out limit of `faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil`. -/
theorem forged_superlog_schedule_claims_limit_one :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let c₁ := faithfulOneLoopSlope F₂
    let β_c := 2 * c₁
    let Δ₂ := fun m : ℕ ↦ ∑ k ∈ Finset.Ico 3 m, faithfulTwoLoopStep F₂ β_c (fun _ ↦ 0) k
    Tendsto (fun m : ℕ ↦ (c₁ / ((2 : ℝ) ^ m - Δ₂ m)) ^ 2) atTop (𝓝 1) :=
  (faithfulTwoLoop_rg_telescope_to_octave_and_superlog_foil (sunFaithfulGaugeCarrier 2 le_rfl)
    le_rfl (le_rfl : (0 : ℝ) ≤ 0) (fun _ ↦ by norm_num : ∀ m : ℕ, |(0 : ℝ)| ≤ 0) 3).2.2.2.2

end Aperanton.UVSmallFieldGaussianPlanarSquareForged1
