/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
# Forged Control 1 (`Rule 15.6` `swapDefect4D` Bend) for
# `Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`

Countermodel (`Rule 15.6` binding `swapDefect4D`): bends the `swapDefect4D` target side in
`direct_bar45_to_sixteen_cold80_of_base700_and_error` by omitting `OSBC5f`'s `16 *` four-doubling
contraction (`1 / 700 + 131 / 6300 = 1 / 45 > 1 / 80`). Must fail with 1 error, 0 warnings, and
0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged1

open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

theorem forged_drop_sixteen_contraction_on_swapDefect4D
    (r₀ M₀ : ℕ) (β b_stop m : ℝ)
    (hbase : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      b_stop M₀ ≤ 1 / 700)
    (hdesc : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (13 ^ r₀ * M₀) ≤
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ + m)
    (hm : m ≤ 131 / 6300) :
    swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (13 ^ r₀ * M₀) ≤ 1 / 80 := by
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

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged1
