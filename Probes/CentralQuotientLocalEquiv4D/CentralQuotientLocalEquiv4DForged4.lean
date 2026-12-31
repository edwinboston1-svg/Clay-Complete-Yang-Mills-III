/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralQuotientLocalEquiv4D

/-!
# Control `Forged4` for `Aperanton.CentralQuotientLocalEquiv4D`

The probe's `K4` with one bent piece: the penalty of the tame sheet potential on the kernel is
applied at the identity, where `exists_tameSheetPlaq_universalCover_exact_and_penalized` asks for
`z ≠ 1`. Accepted, the step would prove `False` (the potential at `1` is `repDim`, and `0 < δ_V`).
Lean must refuse the term `rfl` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.CentralQuotientLocalEquiv4DForged4

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CentralQuotientLocalEquiv4D

theorem forged4_the_identity_sheet_is_penalised (N : ℕ) (hN : 2 ≤ N) : False := by
  obtain ⟨_, _, δ_V, _, _, _, _, _, _, hδ, _, _, _, hs1, _, _, _, _, hpen⟩ :=
    exists_tameSheetPlaq_universalCover_exact_and_penalized
      (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
      (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
      (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
      (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
      (finite_ker_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
  have hbad :
      tameSheetPlaq (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
          (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN)) δ_V 1 ≤
        ((sunIsCompactConnectedSimpleLieGroup N hN).repDim : ℝ) - δ_V :=
    hpen 1 (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN)).ker.one_mem
      (rfl : (1 : SUNGroup N) ≠ 1)
  linarith

end Aperanton.CentralQuotientLocalEquiv4DForged4
