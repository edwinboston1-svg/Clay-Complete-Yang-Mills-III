/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

/-!
# Forged Control 4 for `BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D`

Drops the coupling threshold `(FC.c_R * C_ann₀)⁻¹ * C_duh / Real.log 2 ≤ β` (passing `hβ_pos.le`)
in `spanningCutSet_hmgf_of_duhamel_and_osc_tail`.
Countermodel: for `C_duh > 0`, `osc_fluct ≡ 0`, and tiny `β > 0`,
`exp(lam * C_duh / (β * R^4)) = exp(c / β) → +∞ > 2`.

## What this file does not prove

* Negative DOKIMASIA control; must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`.
-/

set_option autoImplicit false

namespace Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

theorem forged_hmgf_without_beta_threshold
    (FC : FaithfulGaugeCarrier SU2Group 2) (ε₀ β C_ann₀ C_duh M_osc : ℝ)
    (hCann : 0 < C_ann₀) (hCduh : 0 ≤ C_duh) (hβ_pos : 0 < β)
    (M R : ℕ) [NeZero M] (hR : 1 ≤ R)
    (osc_fluct : (Link4D (cube4 M) → SU2Group) → ℝ) (hosc_cont : Continuous osc_fluct)
    (hdecomp : ∀ U ∈ spanningCutSetGoodEvent4D FC ε₀ M R,
      |annulusCondCentred SU2Group FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U| ≤
        C_duh / (β * (R : ℝ) ^ 4) + |osc_fluct U|)
    (hosc_mgf : ymExpect4D SU2Group FC.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D FC ε₀ M R)
        (fun U ↦ Real.exp (((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * |osc_fluct U|))) ≤ M_osc) :
    ymExpect4D SU2Group FC.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D FC ε₀ M R)
        (fun U ↦ Real.exp (((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred SU2Group FC.wilsonPlaq β M R
            (plaqCubeCellField FC.wilsonPlaq) 0 U|))) ≤ 2 * M_osc :=
  @spanningCutSet_hmgf_of_duhamel_and_osc_tail SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 FC ε₀ β C_ann₀ C_duh M_osc hCann hCduh hβ_pos hβ_pos.le
    M R inferInstance hR osc_fluct hosc_cont hdecomp hosc_mgf

end Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged4
