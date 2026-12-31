/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

/-!
# Forged control 3: `PUCF1a` (the modulus) at a staple weight that is only nonnegative

`kappaPureUVBE_pos_and_mono` asks `0 < a`. Here it is given `0 ≤ a`.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged3

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

theorem forged3_modulus_at_nonneg_staple_weight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {a : ℝ} (ha_bad : 0 ≤ a) :
    0 < kappaPureUVBE L a 0 :=
  (kappaPureUVBE_pos_and_mono L ha_bad le_rfl le_rfl).1

end Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged3
