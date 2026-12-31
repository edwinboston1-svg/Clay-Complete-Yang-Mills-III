/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-!
# Forged Control 1: `0 < δ₀` Bent to `δ₀ ≤ 0` in `RSGT3c` (`roughSpanGoodEvent` Tail)

Countermodel (`RSGT4`): at `δ₀ = 0`, every cube is `0`-rough and the complement probability is `1`,
violating exponential decay at large `R`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged1

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

theorem forged_nonpos_delta_roughSpan_tail
    {δ₀ : ℝ} (hδ_bent : δ₀ ≤ 0)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R → 4 * R + 4 ≤ M →
      ∀ z : Site4D (cube4 M),
        ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 M)
            ((roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) :=
  @roughSpanGoodEvent_hlf_span_of_tendsto_atTop SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    su2FaithfulCarrierRSGT δ₀ hδ_bent β_sc hβ_top

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged1
