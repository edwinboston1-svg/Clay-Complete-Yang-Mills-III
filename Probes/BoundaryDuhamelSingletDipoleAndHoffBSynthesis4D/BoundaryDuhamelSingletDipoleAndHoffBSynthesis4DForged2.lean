/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

/-!
# Forged Control 2 for `BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D`

Weakens the fluctuation MGF exponent `((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)` to `(R : ℝ) ^ 2` in
`hosc_mgf` of `spanningCutSet_hmgf_of_duhamel_and_osc_tail` (`BDSD4`; unbent copy in `Probe.lean`).
Must be rejected by Lean with `LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0` at `hosc_mgf_weak`.
-/

set_option autoImplicit false

namespace Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

theorem forged_hmgf_with_quadratic_instead_of_quartic_osc_scale
    (FC : FaithfulGaugeCarrier SU2Group 2) (ε₀ β C_ann₀ C_duh M_osc : ℝ)
    (hCann : 0 < C_ann₀) (hCduh : 0 ≤ C_duh) (hβ_pos : 0 < β)
    (hβ_large : (FC.c_R * C_ann₀)⁻¹ * C_duh / Real.log 2 ≤ β)
    (M R : ℕ) [NeZero M] (hR : 1 ≤ R)
    (osc_fluct : (Link4D (cube4 M) → SU2Group) → ℝ) (hosc_cont : Continuous osc_fluct)
    (hdecomp : ∀ U ∈ spanningCutSetGoodEvent4D FC ε₀ M R,
      |annulusCondCentred SU2Group FC.wilsonPlaq β M R (plaqCubeCellField FC.wilsonPlaq) 0 U| ≤
        C_duh / (β * (R : ℝ) ^ 4) + |osc_fluct U|)
    (hosc_mgf_weak : ymExpect4D SU2Group FC.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D FC ε₀ M R)
        (fun U ↦ Real.exp (((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 2) * |osc_fluct U|))) ≤ M_osc) :
    ymExpect4D SU2Group FC.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D FC ε₀ M R)
        (fun U ↦ Real.exp (((FC.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred SU2Group FC.wilsonPlaq β M R
            (plaqCubeCellField FC.wilsonPlaq) 0 U|))) ≤ 2 * M_osc :=
  spanningCutSet_hmgf_of_duhamel_and_osc_tail FC hCann hCduh hβ_pos hβ_large
    hR hosc_cont hdecomp hosc_mgf_weak

end Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DForged2
