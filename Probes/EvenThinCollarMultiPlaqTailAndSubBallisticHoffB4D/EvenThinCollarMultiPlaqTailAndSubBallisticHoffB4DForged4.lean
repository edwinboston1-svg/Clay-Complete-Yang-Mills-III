/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

/-!
# Forged Control 4: `Tendsto β_sc atTop atTop` Bent to `Tendsto β_sc atTop (𝓝 1)` in `ETCM3`

Countermodel: at fixed `β_sc = 1`, single-plaquette fluctuations have constant probability `> 0`,
so the bad-collar probability cannot decay to `0` as `m → ∞`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged4

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

theorem forged_bounded_beta_badTail_le_one
    {C_sh δ_col : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_col)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_bent : Tendsto β_sc atTop (𝓝 1)) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      (R : ℝ) ≤ (C_sh * δ_col / 4) * β_sc m →
      ymExpect4D SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (twoLoopTorusSide M₁ K m / 8)),
          evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col (twoLoopTorusSide M₁ K m)
            (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField su2FaithfulCarrierETCM.wilsonPlaq 0) U -
                fieldMean su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField su2FaithfulCarrierETCM.wilsonPlaq)|))) ≤ 1 :=
  evenThinCollar_subBallistic_badTail_eventually_le_one su2FaithfulCarrierETCM hC_sh hδ
    hK_top hβ_bent

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged4
