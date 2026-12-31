/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
# Forged Control 2 (`m > 131 / 6300` Drift Ceiling) for
# `Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`

Countermodel (`SSDB4` `bar45FoilDefect`): widens the cumulative step-error bound `m ≤ 131 / 6300`
to `hm : m ≤ 1 / 30` (`1 / 700 + 1 / 30 = 23 / 700 > 1 / 45`). Must fail with 1 error, 0 warnings,
and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged2

open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

theorem forged_widen_margin_beyond_131_div_6300
    (r₀ M₀ : ℕ) (β b_stop m : ℝ)
    (hbase : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      b_stop M₀ ≤ 1 / 700)
    (hdesc : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (13 ^ r₀ * M₀) ≤
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ + m)
    (hm : m ≤ 1 / 30) :
    swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (16 * (13 ^ r₀ * M₀)) ≤ 1 / 80 := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  exact (@direct_bar45_to_sixteen_cold80_of_base700_and_error
    SU3Group i1 i2 i3 i4 i5 i6 i7 i8 su3IsCompactConnectedSimpleLieGroup.repDim
    su3IsCompactConnectedSimpleLieGroup.carrier
    13 r₀ M₀ β b_stop m hbase hdesc hm).2

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged2
