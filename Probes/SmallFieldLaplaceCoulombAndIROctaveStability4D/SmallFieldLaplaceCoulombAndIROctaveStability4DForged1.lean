/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Forged Control 1 for `Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`

Relaxes `32 * δ_A ^ 2 < ε` to `32 * δ_A ^ 2 <= ε` in
`faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion` (`SFLC1b`) on `SUNGroup 2`,
`cube4 4` at `X = 0, δ_A = 0, ε = 0` (refuted by `faithfulExpConfig su2F 0 ∉
globalPlaqSmallFieldEvent su2F 0 4 = ∅`).
Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

theorem forged1_relax_strict_smallField_threshold
    (hX0 : ∀ e : Link4D (cube4 4),
      frobNorm ((0 : Link4D (cube4 4) → su2F.lieAlg) e).1 ≤ 0)
    (h0_half : (0 : ℝ) ≤ 1 / 2)
    (h32_le : 32 * (0 : ℝ) ^ 2 ≤ 0) :
    faithfulExpConfig su2F (0 : Link4D (cube4 4) → su2F.lieAlg) ∈
      globalPlaqSmallFieldEvent su2F 0 4 :=
  ((@faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
    (SUNGroup 2) inferInstance inferInstance
    2 su2F 4 inferInstance (0 : Link4D (cube4 4) → su2F.lieAlg) 0
    le_rfl zero_le_one hX0).1 (ε := 0) h0_half h32_le).1

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged1
