/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdWindowMacroscopicTailElimination4D

/-!
# Forged control 1: `CWMT1` with `0 ≤ K m` instead of `m ≤ K m`

`mesoConfCutoff_badTail_eventually_le_one` asks `∀ᶠ m in atTop, m ≤ K m` so that
`twoLoopTorusSide M₁ K m = 2 * 2 ^ K m * dyadicConfBase M₁ m` outgrows the linear multiple
`8 * mesoConfCutoff C_step C_base M₁ m + 8`. Countermodel at `K m = 0`, `M₁ = 1`, `C_step = 18`,
`C_base = 18`: `twoLoopTorusSide 1 K m = 2 * 2 ^ m` while `8 * mesoConfCutoff 18 18 1 m + 8 =
8 * (18 * m + 18) * 2 ^ m + 8 > twoLoopTorusSide 1 K m` for every `m`, so `evenBandPlaqSet` wraps
modulo the torus side and collapses.
-/
set_option autoImplicit false

namespace Aperanton.ColdWindowMacroscopicTailElimination4DForged1

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.ColdWindowMacroscopicTailElimination4D

noncomputable section

theorem forged1_meso_bad_tail_without_torus_growth
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {C_sh δ_band : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_band)
    (C_step C_base : ℕ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK_bad : ∀ᶠ m : ℕ in atTop, 0 ≤ K m)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (mesoConfCutoff C_step C_base M₁ m)),
          evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ 1 := by
  have h := mesoConfCutoff_badTail_eventually_le_one F hC_sh hδ C_step C_base (M₁ := M₁) (K := K)
  exact h hK_bad (β_sc := β_sc) hβ_top

end

end Aperanton.ColdWindowMacroscopicTailElimination4DForged1
