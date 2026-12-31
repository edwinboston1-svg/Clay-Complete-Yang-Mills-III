/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

/-!
# Forged Negative Control 1 (`WFSI3a` on `linkHaar4D (SUNGroup 3)`):
Weakening `0 < Var_μ(O)` to `0 ≤ Var_μ(O)` in `cramerRao_stiffness_upper_and_flowedPullbackIBP`
directly on `linkHaar4D (SUNGroup 3)` must be refused by the Lean kernel.
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

theorem forged1_nonneg_varO_on_su3_haar
    (O : (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3) → ℝ)
    (hO : Integrable O (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)))
    (hO2 : Integrable (fun ω ↦ (O ω) ^ 2) (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)))
    (hVar_nn : 0 ≤ ∫ ω, (O ω - ∫ ω', O ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) ^ 2
      ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))
    (κ : ℝ) :
    κ ≤ κ - (0 : ℝ) ^ 2 /
      (∫ ω, (O ω - ∫ ω', O ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) ^ 2
        ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) := by
  let zf : (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3) → ℝ := fun _ ↦ 0
  let wf : (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3) → ℝ := fun _ ↦ 1
  have hz : Integrable zf (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) := integrable_const 0
  have hz2 : Integrable (fun ω ↦ (zf ω) ^ 2) (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) := by
    have heq : (fun ω ↦ (zf ω) ^ 2) = zf := funext fun _ ↦ by simp [zf]
    rw [heq]; exact hz
  have hOz : Integrable (fun ω ↦ O ω * zf ω) (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) := by
    have heq : (fun ω ↦ O ω * zf ω) = zf := funext fun _ ↦ by simp [zf]
    rw [heq]; exact hz
  have hint0 : ∫ ω, zf ω ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2) = 0 := by simp [zf]
  have hibp0 : ∫ ω, O ω * zf ω ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2) =
      ∫ ω, zf ω ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2) := by simp [zf]
  have hbel0 : κ = κ - ∫ ω, (zf ω -
      ∫ ω', zf ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) ^ 2
        ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2) := by simp [zf]
  have hdO0 : (0 : ℝ) = -(∫ ω, (O ω - ∫ ω', O ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) *
      (zf ω - ∫ ω', zf ω' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))
        ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) := by simp [zf]
  have hprob : IsProbabilityMeasure (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) := inferInstance
  exact (@cramerRao_stiffness_upper_and_flowedPullbackIBP
    ((Link4D (fun _ : Fin 4 ↦ 2)) → SUNGroup 3) inferInstance
    (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) hprob
    O zf zf zf wf hO hz hO2 hz2 hOz hz hOz hint0
    hibp0 κ κ 0 hbel0 hdO0 hVar_nn (1 : ℝ) zero_lt_one).1.1

end Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged1
