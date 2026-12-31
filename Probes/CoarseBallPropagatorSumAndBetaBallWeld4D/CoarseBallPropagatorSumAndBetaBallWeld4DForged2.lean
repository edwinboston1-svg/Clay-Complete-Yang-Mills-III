/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

/-! # Forged control 2 of `CoarseBallPropagatorSumAndBetaBallWeld4D`: the entrywise bound `hd` is
weakened to twice the tolerance; the application must be refused there. -/

set_option autoImplicit false

namespace Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged2

open Filter Set Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

theorem forged_entry_bound_doubled
    {M_lat M_cont : Matrix (Fin 6) (Fin 6) ℝ} {B_cov η_cov : ℝ}
    (hB : 0 ≤ B_cov) (hη : 0 ≤ η_cov)
    (hMc : ∀ α β : Fin 6, |M_cont α β| ≤ B_cov)
    (hd : ∀ α β : Fin 6, |(M_lat - M_cont) α β| ≤ 2 * η_cov) :
    |(M_lat * M_lat.transpose).trace - (M_cont * M_cont.transpose).trace| ≤
      36 * (2 * B_cov + η_cov) * η_cov
    :=
  sixBySix_twoCycle_trace_perturb_le hB hη hMc hd

end Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged2
