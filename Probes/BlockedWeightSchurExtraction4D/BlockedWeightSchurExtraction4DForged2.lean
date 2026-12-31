/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D

/-!
# Control `Forged2` for `Aperanton.BlockedWeightSchurExtraction4D`

Passes the weakened UV coupling ceiling `(hβ_hi_bad : β ≤ 2 * β_target)` into
`bareWilson_mem_schurUVTargetBall` where `β ≤ β_target` is required. Lean must refuse
`hβ_hi_bad` with a single application type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.BlockedWeightSchurExtraction4DForged2

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D

example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target β : ℝ} (M₀ : ℕ) [NeZero M₀]
    (hβ_lo : betaUVFloor G L ≤ β) (hβ_hi_bad : β ≤ 2 * β_target) :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
      SchurUVTargetBall G L β_target M₀ :=
  bareWilson_mem_schurUVTargetBall G L (β_target := β_target) (β := β) M₀ hβ_lo hβ_hi_bad

end Aperanton.BlockedWeightSchurExtraction4DForged2
