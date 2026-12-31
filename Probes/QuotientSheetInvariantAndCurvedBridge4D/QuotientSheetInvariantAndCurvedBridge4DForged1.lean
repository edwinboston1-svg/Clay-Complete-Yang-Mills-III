/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientSheetInvariantAndCurvedBridge4D

/-!
# Forged Control 1 for `Aperanton.QuotientSheetInvariantAndCurvedBridge4D`

Bends the even-torus hypothesis `cube4 (2 * n_half)` of
`evenTorus_relBoxQuotientCondProbLF_expect_le` (`QSIB2b`) by supplying an arbitrary torus side
`M : ℕ` (`[NeZero M]`) with `z₀ : Site4D (cube4 M)` where `Site4D (cube4 (2 * M))` is required.
Lean must refuse with `LEAN_RC=1`, `errors=1`, `warnings=0`, and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientSheetInvariantAndCurvedBridge4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D

theorem forged_qsib_odd_torus_without_two_mul
    (M : ℕ) [iM : NeZero M] (z₀ : Site4D (cube4 M)) :
    True := by
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hhaarG := probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  obtain ⟨_C_rate, _hC_pos, hbound, _⟩ :=
    evenTorus_relBoxQuotientCondProbLF_expect_le so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group hpG.1 hpG.2.1 hhaarG sun2ToSO3Carrier hpC.1 hpG.2.2
  have hfn : Site4D (cube4 (2 * M)) → True := fun z ↦ by
    have _h := @hbound M iM 2 z 1 2 (by norm_num)
    trivial
  exact hfn z₀

end Aperanton.QuotientSheetInvariantAndCurvedBridge4DForged1
