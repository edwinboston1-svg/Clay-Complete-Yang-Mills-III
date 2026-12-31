/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVEntranceTwoLoopMatch4D

/-!
# Control `Forged3` for `Aperanton.UVEntranceTwoLoopMatch4D`

The probe's `K5` with one bent piece: the label of the iterated record is claimed to be within
`(1 / 2) * min c₁ 1` of the centre, without the term `Δ₁ / 12` of the tadpole. That is the bound
the first form of this module's text rested on. Lean must refuse the term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVEntranceTwoLoopMatch4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.DressedBlockedTheory4D Aperanton.UVEntranceTwoLoopMatch4D

attribute [local instance] instNeZeroDyadicSide

theorem forged3_label_bound_without_the_tadpole
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀))
      InDressedUVTube G L T_m ∧
      |T_m.β_orth - twoLoopTargetCenter G L β_cross| ≤
        (1 / 2) * min (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) 1 :=
  twoLoopSchedule_blockTheoryIter_tube_and_label_bound G L hM₀ hβc m

end Aperanton.UVEntranceTwoLoopMatch4DForged3
