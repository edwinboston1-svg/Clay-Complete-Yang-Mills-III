/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
# Forged Control 3 (Halved Hoeffding Variance Constant) for
# `Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`

Countermodel: symmetric two-point spin `± c / 2` has quadratic cumulant `η^2 c^2 / 8 =
η^2 (c^2 / 4) / 2`, refuting `/ 8` inside `σ^2 = (∑ c_ℓ^2) / 8`. Must fail with 1 error,
0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged3

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

theorem forged_halve_hoeffding_variance_constant
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)]
    (s : Link3D M → SU3Group → ℝ) (hs : ∀ ℓ, Continuous (s ℓ))
    (c : Link3D M → ℝ) (hc_nn : ∀ ℓ, 0 ≤ c ℓ)
    (hosc : ∀ ℓ (u v : SU3Group), |s ℓ u - s ℓ v| ≤ c ℓ) (η : ℝ) :
    Real.log (∫ U : Link3D M → SU3Group,
        Real.exp (η * ((∑ ℓ : Link3D M, s ℓ (U ℓ)) -
          ∫ W : Link3D M → SU3Group, (∑ ℓ : Link3D M, s ℓ (W ℓ))
            ∂sliceHaar3D SU3Group M))
        ∂sliceHaar3D SU3Group M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 8) / 2 := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  exact (@sliceHaar3D_additive_link_subgaussian_mgf
    SU3Group i1 i2 i3 i4 i5 i6 i7 i8 M instM s hs c hc_nn hosc η).2

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged3
