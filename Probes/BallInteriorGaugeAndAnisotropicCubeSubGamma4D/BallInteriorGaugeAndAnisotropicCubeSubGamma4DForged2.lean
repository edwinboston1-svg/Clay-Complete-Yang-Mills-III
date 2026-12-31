/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-!
# Forged Control 2 for `Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D`

Staked in `STAKE_WAVE8_BIGS.md`: drops the injectivity chart radius bound
`Real.sqrt (lieDimSubgroup H hClosed : ℝ) * r_sf < haarChartRadius H hClosed` in `BIGS2a`
(`probHaar_leftMul_expCube_eq_cubeIterIntegral`). Must fail with `errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DForged2

open MeasureTheory Matrix
open Aperanton Aperanton.LieExpHaarJacobian4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

theorem forged2_expCube_fubini_without_haarChartRadius_bound
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (g₀ : H) {f : H → ℝ} (hf : Continuous f) {r_sf : ℝ} (hr_pos : 0 < r_sf) :
    MeasurableSet ((fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf) ∧
    (∫ u in (fun g : H ↦ g₀ * g) '' expCubeSet H hClosed r_sf, f u ∂(probHaar H)) =
      haarChartConst H hClosed *
        cubeIterIntegral (lieDimSubgroup H hClosed) (-r_sf) r_sf
          (fun x : Fin (lieDimSubgroup H hClosed) → ℝ ↦
            f (g₀ * expEucl H hClosed (WithLp.toLp 2 x)) *
              haarExpJacobian (chartToLie H hClosed (WithLp.toLp 2 x))) :=
  probHaar_leftMul_expCube_eq_cubeIterIntegral H hClosed g₀ hf hr_pos hr_pos

end Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DForged2
