/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Forged Control 1: `0 ≤ v` Weakened Variance Refused in `bobkov_ledoux_poincare_subexp_mgf`
-/

set_option autoImplicit false

namespace Aperanton.SubExpMGFFourLayerMasterWeld4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SubExpMGFFourLayerMasterWeld4D

noncomputable section

theorem forged_su2_bobkov_ledoux_v_nonneg
    (X : (Link4D (cube4 2) → SU2Group) → ℝ) (hX_meas : Measurable X)
    {B v : ℝ} (hB : 0 ≤ B) (hX_bdd : ∀ U, |X U| ≤ B) (hv_bad : 0 ≤ v) :
    True := by
  have : IsProbabilityMeasure (linkHaar4D SU2Group (cube4 2)) := by
    unfold linkHaar4D; infer_instance
  have _ := bobkov_ledoux_poincare_subexp_mgf (linkHaar4D SU2Group (cube4 2)) X hX_meas hB hX_bdd
    (v := v) hv_bad
  trivial

end

end Aperanton.SubExpMGFFourLayerMasterWeld4DForged1
