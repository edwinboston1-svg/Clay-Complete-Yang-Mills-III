/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

/-!
# Forged Control 1 for `Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D`

Relaxes `hp_bad : p_bad <= 1 / 2` to `p_bad <= 1` in
`smallField_truncation_siteCorr24_and_cov2_bound` (`FOSC1b`) on `SUNGroup 2` (`ε = 0, β = 2,
M = 4`, refuted by `p_good = 0 < 1 / 2`). Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 (by decide)

theorem forged1_relax_pbad_half_to_one
    (hp_bad_le_one : ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
      (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1) :
    1 / 2 ≤ ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
      (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4) (fun _ ↦ (1 : ℝ))) :=
  (@smallField_truncation_siteCorr24_and_cov2_bound
    (SUNGroup 2) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 su2F 0 2 1 4 inferInstance hp_bad_le_one).1

end

end Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged1
