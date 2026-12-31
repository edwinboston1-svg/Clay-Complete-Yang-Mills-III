/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

/-!
# Forged Control 2: `0 ≤ α` Reversed to `α ≤ 0` in `NTCB2b`

Reverses `0 ≤ α` to `α ≤ 0` in `evenTorus_hybrid_relBoxCondProbLF_split_le` (`NTCB2b`).
Refuted at `α = 0` on `SU(2) → SO(3)` (`ymExpect4D ≥ 1 / 2` for all `β` via `QSIB1a`) in
`k3_compiled_countermodels_for_all_four_controls.2.1`.
Must fail with `errors=1` (application type mismatch at `hα`).
-/

set_option autoImplicit false

namespace Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged2

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

noncomputable section

theorem forged_nonpos_alpha_in_place_of_nonneg_alpha
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_cent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker]
    {δ_sc δ_lift : ℝ} (hδ_sc : 0 < δ_sc) (hδ_lift : 0 < δ_lift)
    (n_half : ℕ) [NeZero n_half] {L : ℕ} (hL : 2 ≤ L) (hM : L + 2 ≤ 2 * n_half)
    (z₀ : Site4D (cube4 (2 * n_half))) {β α : ℝ} (hβ : 1 ≤ β) (hα : α ≤ 0) :
    let _ : NeZero (2 * n_half) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    let δ_Z := centralKernelPlaqGap F_sc π
    ∃ C_tamed : ℝ, 0 < C_tamed ∧ ∃ δ_eff : ℝ,
      ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 (2 * n_half))
          ((relBoxExtBdryLFSet F_sc δ_sc (2 * n_half) L z₀).indicator (fun _ ↦ 1)) ≤
        ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
          β ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
          (Real.exp (-(β * δ_eff)) + Real.exp (-(α * (δ_Z / 2)))) := by
  obtain ⟨C_tamed, hCt, hrest⟩ :=
    evenTorus_hybrid_relBoxCondProbLF_split_le F_sc L_grp π_G hπG_cont
      π hπ_cont hπ_surj hπ_cent hcompat
  obtain ⟨δ_eff, _, _, hbd, _⟩ := hrest hδ_sc hδ_lift
  exact ⟨C_tamed, hCt, δ_eff, hbd n_half hL hM z₀ hβ hα⟩

end

end Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged2
