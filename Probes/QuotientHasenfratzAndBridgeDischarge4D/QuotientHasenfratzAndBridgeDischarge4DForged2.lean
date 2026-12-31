/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Control `Forged2` for `Aperanton.QuotientHasenfratzAndBridgeDischarge4D`

Bends the lattice-measure coupling positivity `0 < β` in Part 2 of
`relBox_collar_locality_and_disjoint_prod_diff_le` to `hβ_bad : 0 ≤ β`. Lean must refuse `hβ_bad`
with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged2

open Set MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D

theorem forged2_relBox_decoupling_with_nonneg_beta_instead_of_pos
    (G_sc G : Type)
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker]
    (M L : ℕ) [iM : NeZero M] (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (β α : ℝ) (hβ_bad : 0 ≤ β) (hα : 0 ≤ α)
    (Φ_R : (Link4D (cube4 M) → carrierRange L_grp) → ℝ) (hΦR_cont : Continuous Φ_R)
    (B_Φ ω_col : ℝ) (hB_Φ : 0 ≤ B_Φ) (hΦ_le : ∀ R_cfg, |Φ_R R_cfg| ≤ B_Φ)
    (hosc : ∀ W₁ W₂ : Link4D (cube4 M) → G_sc,
      |relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α)
          β M L z₀ (fun U ↦ Φ_R (fun e ↦ π (U e))) W₁ -
        relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α)
          β M L z₀ (fun U ↦ Φ_R (fun e ↦ π (U e))) W₂| ≤ ω_col) :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      |ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M)
          (fun V ↦ Φ_R (fun e ↦ carrierOnto L_grp (V e))) -
        ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 M)
          (fun U ↦ Φ_R (fun e ↦ π (U e)))| ≤
        4 * B_Φ *
          (ymExpect4D G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β (cube4 M)
              (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                (fun _ ↦ 1)) +
            6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
              Real.exp (-(α * (δ_Z / 2)))) + 2 * ω_col := by
  obtain ⟨δ_sc, δ_lift, δ_Z, _, _, _, hbound⟩ :=
    (relBox_collar_locality_and_disjoint_prod_diff_le L_grp F_sc π_G hπG_cont hπG_surj
      π hπ_cont hπ_surj hcent hcompat).2
  exact ⟨δ_sc, δ_lift, δ_Z,
    @hbound M L iM hL hM z₀ β α hβ_bad hα Φ_R hΦR_cont B_Φ ω_col hB_Φ hΦ_le hosc⟩

end Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged2
