/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-!
# Forged Control 2: `Tendsto β_sc atTop atTop` Bent to `Tendsto β_sc atTop (𝓝 1)` in `RSGT3b`

Countermodel: at fixed coupling `β_sc ≡ 1`, rough cubes occur with positive Haar-Boltzmann density
and spanning paths are not suppressed beyond the percolation threshold.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged2

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

theorem forged_bounded_beta_cubeSpan_tail
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {β_sc : ℕ → ℝ} (hβ_bent : Tendsto β_sc atTop (𝓝 1)) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ z : Site4D (cube4 M),
        ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 M)
            ((cubeSpanGoodEvent4D su2FaithfulCarrierRSGT.wilsonPlaq δ₀ M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) :=
  @cubeSpanGoodEvent4D_hlf_discharge_of_tendsto_atTop SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    su2FaithfulCarrierRSGT δ₀ hδ₀ β_sc hβ_bent

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged2
