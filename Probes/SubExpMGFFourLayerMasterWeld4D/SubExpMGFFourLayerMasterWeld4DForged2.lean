/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Forged Control 2: `0 ≤ M_mgf` Weakened Bound Refused on `SUNGroup 2` Layer-2A Bridge
-/

set_option autoImplicit false

namespace Aperanton.SubExpMGFFourLayerMasterWeld4DForged2

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D

noncomputable section

theorem forged_su2_layer2A_mgf_bound_weakened
    {d_sc : ℕ} (L_sc : IsCompactConnectedSimpleLieGroup (SUNGroup 2))
    (F_sc : FaithfulGaugeCarrier (SUNGroup 2) d_sc)
    {ℓ_conf C_ann₀ M_mgf : ℝ} (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀)
    (hM_bad : 0 ≤ M_mgf) :
    True := by
  have _ := faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L_sc F_sc
    (ℓ_conf := ℓ_conf) (C_ann₀ := C_ann₀) (M_mgf := M_mgf) (C_lf := 0) (δ_uv := 1) hℓ hC₀ hM_bad
  trivial

end

end Aperanton.SubExpMGFFourLayerMasterWeld4DForged2
