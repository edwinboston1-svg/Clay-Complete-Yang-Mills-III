/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

set_option autoImplicit false

namespace Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged3

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

/-- Forged3 (lattice-measure control): weakens `0 < α` to `0 ≤ α` (`hα_bad`) on `probHaar SU2Group`
    in `subgauss_quad_centered_subexp_moment_le`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_subgauss_quad_zero_alpha
    {Q : SU2Group → ℝ} (hQ_meas : Measurable Q) (hQ_nn : ∀ g : SU2Group, 0 ≤ Q g)
    {α : ℝ} (hα_bad : 0 ≤ α)
    (hint_exp : Integrable (fun g : SU2Group ↦ Real.exp (α * Q g)) (probHaar SU2Group))
    (hmgf : (∫ g : SU2Group, Real.exp (α * Q g) ∂(probHaar SU2Group)) ≤ 1) :
    (∫ g : SU2Group, |Q g| ^ 2 ∂(probHaar SU2Group)) ≤
      1 * α⁻¹ ^ 2 * (Nat.factorial 2 : ℝ) := by
  have hf := @subgauss_quad_centered_subexp_moment_le SU2Group _ (probHaar SU2Group) inferInstance
    Q hQ_meas hQ_nn α 1
  have hf1 := fun h ↦ (hf h le_rfl hint_exp hmgf).2.1 2
  exact hf1 hα_bad

end Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged3
