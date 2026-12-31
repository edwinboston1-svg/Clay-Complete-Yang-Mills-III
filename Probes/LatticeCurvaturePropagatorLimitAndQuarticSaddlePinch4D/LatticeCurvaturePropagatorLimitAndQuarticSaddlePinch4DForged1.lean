/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D

/-!
# Forged Control 1 for `Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D`

Bends `ymExpect4D` (`Rule 15.6`) by relaxing `p_bad <= 1 / 2` to `p_bad <= 1` in
`ymExpect4D_smallField_condExpect_pinch` (`LCPQ2a`, unbent copy in `Probe 5`; refuted at
`ε = 0, β = 2, M = 4` by `lcpq_forged_countermodels.2.1`).
Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

theorem forged1_relax_ymExpect4D_bad_prob_to_one
    (hp_bad_le_one : ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
      (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1) :
    (1 / 2 : ℝ) ≤ ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
      (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4) (fun _ ↦ (1 : ℝ))) :=
  (ymExpect4D_smallField_condExpect_pinch su2F 0 2 (M := 4) hp_bad_le_one).1

end

end Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4DForged1
