/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

/-!
# Forged control 3: `EB3` with `0 ≤ δ_band` instead of `0 < δ_band`

`evenCollarBand_dyadic_badTail_eventually_le_one` asks `0 < δ_band`. Countermodel at `δ_band = 0`
on `G = SU2Group` (`R = 1 < R_cut m`, so `1 ≤ dyadicStepsTo 1 hR (R_cut m)`): every plaquette has
non-negative deficit `d - F.wilsonPlaq (plaquetteHolonomy4D U p) ≥ 0` (`SCHF4a`), so
`evenCollarBandGoodEvent4D F 0 M_m 1 = ∅`, its complement is `Set.univ`, and `exp (a * |κ_1 - μ|)
≥ 1` everywhere with strict inequality on an open set, making `ymExpect4D > 1`.
-/
set_option autoImplicit false

namespace Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged3

open Filter Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

theorem forged3_zero_deficit_threshold_band_tail
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {C_sh δ_band : ℝ} (hC_sh : 0 < C_sh) (hδ_bad : 0 ≤ δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (R_cut : ℕ → ℕ)
    (hRcut_fit : ∀ᶠ m : ℕ in atTop, 8 * R_cut m + 8 ≤ twoLoopTorusSide M₁ K m) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (R_cut m)),
          evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ 1 := by
  have h := evenCollarBand_dyadic_badTail_eventually_le_one (G := G) (d := d) F
    (C_sh := C_sh) (δ_band := δ_band) hC_sh
  exact h hδ_bad hβ_top R_cut hRcut_fit

end

end Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DForged3
