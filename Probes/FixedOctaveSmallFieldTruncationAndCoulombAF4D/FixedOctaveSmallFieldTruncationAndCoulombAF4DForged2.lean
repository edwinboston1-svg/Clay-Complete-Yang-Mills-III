/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

/-!
# Forged Control 2 for `Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D`

Relaxes `0 < ε₀` to `0 <= ε₀` in `superpoly_tendsto_zero_smallField_truncation_constEps` (`FOSC1c`)
on `SUNGroup 2` (`ε₀ = 0`, refuted by `p_bad = 1` for every `s : ℕ`). Must fail with
`LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged2

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 (by decide)

theorem forged2_relax_eps_pos_to_nonneg
    {ε₀ : ℝ} (hε₀_nonneg : 0 ≤ ε₀)
    (β_seq : ℕ → ℝ) (hβ_top : Tendsto β_seq atTop atTop) :
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ 0 *
        ymExpect4D (SUNGroup 2) su2F.wilsonPlaq (β_seq s) (cube4 4)
          (Set.indicator (globalPlaqSmallFieldEvent su2F ε₀ 4)ᶜ (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 0) :=
  (@superpoly_tendsto_zero_smallField_truncation_constEps
    (SUNGroup 2) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 su2F ε₀ hε₀_nonneg β_seq (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 2)
    (fun _ ↦ inferInstance) (fun _ ↦ rfl) 4 (by norm_num) 0
    (Eventually.of_forall fun _ ↦ by norm_num) hβ_top 0
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)).1

end

end Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged2
