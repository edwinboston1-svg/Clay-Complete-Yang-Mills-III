/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

/-!
# Forged Negative Control 3 (`WFSI1d`):
Weakening `0 ≤ g` (nonnegative Wilson-flow dissipation rate) to `-1 ≤ g` in
`pinnedLuscherJacobian_cancel_and_flowMonotone` must be refused.
-/

set_option autoImplicit false

namespace Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4D

theorem forged3_signed_dissipation_rate
    (E_int : Finset (Link4D (fun _ : Fin 4 ↦ 2)))
    (S g : ℝ → ℝ) (hS : ∀ σ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (-g σ) σ)
    (hg_int : IntervalIntegrable g volume 0 1)
    (hg_bad : ∀ σ ∈ Set.Icc (0 : ℝ) 1, -1 ≤ g σ)
    (hS_nn : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ S σ) :
    S 1 ≤ S 0 := by
  let zf : ℝ → ℝ := fun _ ↦ 0
  have hCF : (0 : ℝ) ≤ 1 := zero_le_one
  have hτ : (0 : ℝ) ≤ 1 := zero_le_one
  have hz_nn : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ zf σ := fun _ _ ↦ le_rfl
  exact (pinnedLuscherJacobian_cancel_and_flowMonotone E_int
    (C_F := 1) (τ := 1) hCF hτ S g zf hS hg_int hg_bad
    intervalIntegrable_const hz_nn hS_nn 0 1).2.2.2.1

end Aperanton.WilsonFlowLuscherJacobianAndFrameStiffnessInduction4DForged3
