/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# Forged Control 4 of `DefectCurvatureSeamCovariance4D`

Drops the `1 / (N : ℝ) ^ 4` volume normalization in `defectSlope_le_ratio_of_localCovShift`,
replacing `K ^ 2 / (32 * (N : ℝ) ^ 4)` by `K ^ 2 / 32`.
Real countermodel: because `defectCurvature = 16 N^4 * localCovShift`, a local shift of
`K^2 / 32 * A` allows `defectCurvature = (N^4 / 2) K^2 A`, whose Landau slope bound scales as
`N^2 K A > K A` for all `N ≥ 2`.
Expected: `LEAN_RC=1`, single application type mismatch at `hshift_bad`.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSeamCovariance4DForged4

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys Aperanton.DefectCurvatureSeamCovariance4D

theorem forged4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β K : ℝ}
    (hK : 0 < K) (hKβ : 2 / K < β)
    (hshift_bad : ∀ b ∈ Icc (β - 2 / K) β,
      localCovShift G L.carrier.wilsonPlaq b N ≤
        K ^ 2 / 32 * swapDefect4D G L.carrier.wilsonPlaq β N) :
    defectSlope L.carrier.wilsonPlaq β N ≤ K * swapDefect4D G L.carrier.wilsonPlaq β N :=
  defectSlope_le_ratio_of_localCovShift G L hN hK hKβ hshift_bad

end Aperanton.DefectCurvatureSeamCovariance4DForged4
