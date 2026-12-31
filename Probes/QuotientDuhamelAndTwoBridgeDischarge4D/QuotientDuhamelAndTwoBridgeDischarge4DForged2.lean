/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

/-!
# Control `Forged2` for `Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D`

Bends the stiffness non-negativity hypothesis `0 ≤ α` in `log_sheetWeight_smallField_neg_exp_bound`
(`QDBD2a`) to `hα_bad : -1 ≤ α`. Lean must refuse `hα_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged2

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

theorem forged2_log_sheetWeight_with_neg_one_le_alpha
    (G_sc H : Type)
    [iGsc : Group G_sc] [tGsc : TopologicalSpace G_sc]
    [tgGsc : IsTopologicalGroup G_sc] [cGsc : CompactSpace G_sc] [iH : Group H]
    (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [iFin : Fintype π.ker]
    (α : ℝ) (hα_bad : -1 ≤ α) (u : G_sc)
    (hsf : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ centralKernelPlaqGap F_sc π / 4) :
    -( ((Fintype.card π.ker - 1 : ℕ) : ℝ) *
        Real.exp (-(α * (centralKernelPlaqGap F_sc π / 2))) ) ≤
      Real.log (sheetWeight F_sc π α u) ∧
    Real.log (sheetWeight F_sc π α u) ≤ 0 :=
  (@log_sheetWeight_smallField_neg_exp_bound G_sc H iGsc tGsc tgGsc cGsc iH d_sc F_sc π iFin).2.1
    hα_bad u hsf

end Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged2
