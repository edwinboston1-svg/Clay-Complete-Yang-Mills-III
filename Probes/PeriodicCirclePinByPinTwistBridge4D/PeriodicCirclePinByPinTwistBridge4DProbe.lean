/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicCirclePinByPinTwistBridge4D

/-!
# Positive Probe for `PeriodicCirclePinByPinTwistBridge4D` (`PCPB1`–`PCPB4`)

Exercises all `6` staked declarations (`UNB §113`, `3fff53be23`) directly on
`linkHaar4D (SUNGroup 3)` and unit `S²` axes.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicCirclePinByPinTwistBridge4DProbe

open MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D

theorem probe_pcpb12_oscillation_and_defect (t₁ t₂ : ℝ) :
    |(fun _ : ℝ ↦ (0 : ℝ)) t₁ - (fun _ : ℝ ↦ (0 : ℝ)) t₂| ≤ (Real.pi ^ 2 / 2) * 0 ∧
    1 - (1 : ℝ) / (1 : ℝ) ≤ (0 : ℝ) := by
  have h1 := periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le
    (F := fun _ ↦ 0) (F' := fun _ ↦ 0) (F'' := fun _ ↦ 0) (h := 0) le_rfl
    (fun _ ↦ rfl) (fun t ↦ hasDerivAt_const t (0 : ℝ))
    (fun t ↦ hasDerivAt_const t (0 : ℝ)) (fun _ ↦ le_rfl) t₁ t₂
  have h2 := pinByPin_defect_le_of_negLog_oscillation (Z₀ := 1) (Z_π := 1) (B := 0)
    zero_lt_one zero_lt_one (by simp)
  exact ⟨h1, h2⟩

theorem probe_pcpb34_haar_goodWall_and_su2AxisTwist (t : ℝ) :
    let μ := linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)
    (1 - ∫ _ω, (1 : ℝ) ∂μ ≤ (Real.pi ^ 2 / 2) * 0 + 0) ∧
    (su2PauliDot 1 0 0) ^ 2 = 1 ∧
    su2AxisExp 1 0 0 Real.pi = -1 ∧
    Matrix.det (su2AxisExp 1 0 0 t) = 1 ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  let μ := linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)
  have hbad : (μ (Set.univ : Set (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3))ᶜ).toReal ≤ 0 := by
    simp
  have hp3 := periodic_torus_twistDefect_le_of_pinByPin_goodWall
    μ Set.univ MeasurableSet.univ (fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
    (fun _ ↦ zero_le_one) (h := 0) (δ_bad := 0) le_rfl (fun _ _ ↦ by norm_num) hbad
  have hu : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have hp4 := su2AxisTwist_at_pi_eq_neg_one_and_periodic hu
  exact ⟨hp3, hp4.1, hp4.2.2.1, (hp4.2.2.2.2.1 t).2, hp4.2.2.2.2.2⟩

end Aperanton.PeriodicCirclePinByPinTwistBridge4DProbe
