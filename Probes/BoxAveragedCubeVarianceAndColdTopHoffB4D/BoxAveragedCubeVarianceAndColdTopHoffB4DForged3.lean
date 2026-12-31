/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 3: `Tendsto K atTop atTop` Dropped in `BACV3c`

Countermodel: if `K ≡ 1` is constant (`twoLoopTorusSide / 16 = N_m / 8`), the macroscopic box has
fixed physical radius `ℓ_conf / 8`, so its physical variance converges to a strictly positive
continuum variance rather than `0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

theorem forged_bounded_K_macroTop_var_tendsto_zero
    {K : ℕ → ℕ} (hK_bent : ∀ m : ℕ, 1 ≤ K m)
    {β_sc : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_sc m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
        (β_sc m) (dyadicConfBase 8 m) ≤ 1 / 80) :
    Tendsto (fun m : ℕ ↦
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
        (β_sc m) (cube4 (twoLoopTorusSide 8 K m))
        (fun U ↦ (boxAveragedCubeField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
            (macroCubeSites4D (twoLoopTorusSide 8 K m) (twoLoopTorusSide 8 K m / 16) 0) U -
          fieldMean (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide 8 K m))
            (plaqCubeCellField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq)) ^ 2))
      atTop (𝓝 0) :=
  @cold_macroTop_boxAveraged_var_tendsto_zero (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 (sunFaithfulGaugeCarrier 2 le_rfl) 8 inferInstance K hK_bent β_sc hβ_pos hcold₁

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged3
