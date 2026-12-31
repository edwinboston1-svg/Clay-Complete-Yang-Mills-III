/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# Forged Control 3 of `DefectCurvatureSeamCovariance4D`

Bends the `swapDefect4D` sublevel bar in `unboundedCold_of_localCovShift_ratio` from `1 / 75` to
`1 / 80`.
Real countermodel: above `lastColdOf`, the swap defect strictly exceeds `1 / 80` on `(lastColdOf,
lastColdOf + ε)`, so asking the local covariance shift bound only where `swapDefect4D ≤ 1 / 80` is
vacuous above `lastColdOf` and cannot advance `lastColdOf`.
Expected: `LEAN_RC=1`, single application type mismatch at `hshift_bad`.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSeamCovariance4DForged3

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.DefectCurvatureSeamCovariance4D

theorem forged3
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hc₀ : 2 / (75 * c) < lastColdOf G L M)
    (hshift_bad : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 80 →
      ∀ b ∈ Icc (β - 2 / (75 * c * ((k : ℝ) + 1))) β,
        localCovShift G L.carrier.wilsonPlaq b (2 ^ k * M) ≤
          (75 * c * ((k : ℝ) + 1)) ^ 2 / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) *
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_localCovShift_ratio G L hM hc hc₀ hshift_bad

end Aperanton.DefectCurvatureSeamCovariance4DForged3
