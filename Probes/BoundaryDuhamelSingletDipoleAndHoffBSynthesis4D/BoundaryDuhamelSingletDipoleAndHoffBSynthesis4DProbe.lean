/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

/-!
# Positive Probe for `BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D`

Instantiates `duhamelExpect_diff_eq_cov_at_mid` on `Measure.dirac ()`,
`card_plaqsTouchingLinks_le_eighteen_mul` on `cube4 4`,
`centeredCubeSites_card` and `topological_lump_volume_average_le` on `cube4 8`, and
`spanningCutSet_hmgf_of_duhamel_and_osc_tail` on `sunFaithfulGaugeCarrier 2` (`C_duh = 0`).

## What this file does not prove

* Probe instantiations verify non-vacuity of hypotheses; `(UNB)` is not proved and `hoffB` is not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4D

/-- Concrete Dirac-measure instantiation of `duhamelExpect_diff_eq_cov_at_mid`. -/
theorem probe_duhamel_dirac (β : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      duhamelExpect (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) β 1 (fun _ ↦ 2) -
        duhamelExpect (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) β 0 (fun _ ↦ 2) =
      β * duhamelConnCov (Measure.dirac ()) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) β c
        (fun _ ↦ 2) (fun _ ↦ (1 : ℝ) - 0) :=
  duhamelExpect_diff_eq_cov_at_mid (Measure.dirac ())
    measurable_const measurable_const measurable_const measurable_const
    one_pos (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num : ∀ _ : Unit, |(0 : ℝ)| ≤ 1)
    (fun _ ↦ by norm_num : ∀ _ : Unit, |(1 : ℝ)| ≤ 1)
    (fun _ ↦ by norm_num : ∀ _ : Unit, |(2 : ℝ)| ≤ 2) β

/-- Concrete plaquette-per-link cardinality instantiation on `cube4 4`. -/
theorem probe_plaqs_singleton (e₀ : Link4D (cube4 4)) :
    (plaqsTouchingLinks ({e₀} : Finset (Link4D (cube4 4)))).card ≤ 18 := by
  simpa using card_plaqsTouchingLinks_le_eighteen_mul ({e₀} : Finset (Link4D (cube4 4)))

/-- Concrete `cube4 8` (`r = 2`, `(2 * 2 + 1)^4 = 625`) topological dilution instantiation. -/
theorem probe_topological_dilution :
    (centeredCubeSites 8 2 0).card = 625 ∧
      ((centeredCubeSites 8 2 0).card : ℝ)⁻¹ *
        (∑ _x ∈ centeredCubeSites 8 2 0, (0 : ℝ)) ≤ 1 / (16 * (2 : ℝ) ^ 4) := by
  refine ⟨by simpa using centeredCubeSites_card (M := 8) (r := 2) (by omega) 0, ?_⟩
  exact topological_lump_volume_average_le (M := 8) (r := 2) (L := 3)
    (by omega) (by omega) (by omega) 0 (fun _ ↦ le_rfl)
    (by simp : (∑ _x ∈ centeredCubeSites 8 3 0, (0 : ℝ)) ≤ 1)

/-- Concrete `SU(2)` instantiation of `spanningCutSet_hmgf_of_duhamel_and_osc_tail` (`BDSD4`,
    matching header docstring and providing the unbent copy of `Forged2` and `Forged4`). -/
theorem probe_bdsd4_su2_hmgf_weld
    (FC : FaithfulGaugeCarrier SU2Group 2) (ε₀ β C_ann₀ C_duh M_osc : ℝ)
    (hCann : 0 < C_ann₀) (hCduh : 0 ≤ C_duh) (hβ_pos : 0 < β)
    (hβ_large : (FC.c_R * C_ann₀)⁻¹ * C_duh / Real.log 2 ≤ β)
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
  spanningCutSet_hmgf_of_duhamel_and_osc_tail FC hCann hCduh hβ_pos hβ_large
    hR hosc_cont hdecomp hosc_mgf

end Aperanton.BoundaryDuhamelSingletDipoleAndHoffBSynthesis4DProbe
