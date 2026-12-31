/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVEntranceTwoLoopMatch4D

/-!
# Control `Forged2` for `Aperanton.UVEntranceTwoLoopMatch4D`

The probe's `K4` with one bent piece: the landing theorem is given `betaUVFloor G L ≤ β_cross`
where it asks for `betaCrossEntranceFloor G L ≤ β_cross`. Lean must refuse the argument
`hβc_bad` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVEntranceTwoLoopMatch4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.DressedBlockedTheory4D Aperanton.UVEntranceTwoLoopMatch4D

attribute [local instance] instNeZeroDyadicSide

theorem forged2_landing_from_the_tube_floor_alone
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc_bad : betaUVFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀))
      T_m.sideTheory ∈ UVTargetDressedBall G L (twoLoopTargetCenter G L β_cross) M₀ ∧
      (∃ as : List ℝ, as.length = m ∧ (∀ a ∈ as, 0 < a) ∧
        T_m.sideTheory =
          GradedBridgeReduction4D.blockAlong G L.carrier.continuous_wilsonPlaq as
            (GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_m)) ∧
      dressedTheoryDefect4D G T_m M₀ =
        swapDefect4D G L.carrier.wilsonPlaq β_m (dyadicConfBase M₀ m) :=
  twoLoopSchedule_lands_in_uvTargetDressedBall G L hM₀ hβc_bad m

end Aperanton.UVEntranceTwoLoopMatch4DForged2
