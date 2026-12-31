/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

/-!
# Forged Control 4: `killingCouplingRatio F_sc L * β_G` Replaced by `β_G` in `NTCB3a`

Replaces `β_sc = killingCouplingRatio F_sc L * β_G + Δβ_1loop` with naive `β_sc = β_G + Δβ_1loop`
(`r_K = 1`) in `bridgeIIPlaqActionDiff_smallField_and_quartic_laws` (`NTCB3a`). Refuted on
`SU(2) → SO(3)` (`killingCouplingRatio = 4 ≠ 1`, leaving non-zero quadratic residual
`-(3 / 2) * frobNorm X.1 ^ 2 ≠ 0`) in `k3_compiled_countermodels_for_all_four_controls.2.2.2`.
Must fail with `errors=1` (application type mismatch at `hβ_sc`).
-/

set_option autoImplicit false

namespace Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged4

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

noncomputable section

theorem forged_unit_couplingRatio_in_place_of_killingCouplingRatio
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {β_G α β_sc Δβ_1loop : ℝ}
    (hβ : 0 < β_G) (hα : 0 ≤ α)
    (hβ_sc : β_sc = β_G + Δβ_1loop)
    (u : G_sc) :
    bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u -
        (β_G * (L.repDim : ℝ) - β_sc * (d_sc : ℝ)) =
      (β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) -
        β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u))) +
        Real.log (sheetWeight F_sc π_G α u) :=
  (bridgeIIPlaqActionDiff_smallField_and_quartic_laws F_sc L π_G π hπ_cont hπ_surj hker_fin
    hcompat (Δβ_1loop := Δβ_1loop) hβ hα hβ_sc).1 u

end

end Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged4
