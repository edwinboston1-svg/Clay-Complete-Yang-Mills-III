/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`

Bends the lattice-measure coupling positivity `0 < β` in
`mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le` to `hβ_bad : 0 ≤ β` (`sheetTamedCoverPlaq`
divides by `β` in `β⁻¹ * log(sheetWeight)`). Lean must refuse `hβ_bad` with a single type
mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

theorem forged2_relBoxCondExpect_piG_with_nonneg_beta
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (s_G : G → ℝ) (hs_G : Continuous s_G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker]
    (M L_box : ℕ) [iM : NeZero M] (hL : 2 ≤ L_box) (hM : L_box + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (β α : ℝ) (hβ_bad : 0 ≤ β) (hα : 0 ≤ α)
    (Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ) (hΦ_cont : Continuous Φ_sc)
    (hΦ_inv : ∀ (η : Link4D (cube4 M) → π_G.ker) (U : Link4D (cube4 M) → G_sc),
      Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U)
    (B_Φ : ℝ) (hB_Φ : 0 ≤ B_Φ) (hΦ_le : ∀ U, |Φ_sc U| ≤ B_Φ)
    (W : Link4D (cube4 M) → G_sc) :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      |relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box z₀ Φ_sc W -
        relBoxCondExpect G_sc
          (sheetTamedCoverPlaq F_sc π_G s_G β α) β M L_box z₀ Φ_sc W| ≤
        4 * B_Φ *
          (mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box z₀ W +
            6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
              Real.exp (-(α * (δ_Z / 2)))) := by
  obtain ⟨δ_sc, δ_lift, δ_Z, _, _, _, hbound⟩ :=
    (mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le F_sc F_faith hs_G π_G hπG_cont
      hπG_surj hcent).2
  exact ⟨δ_sc, δ_lift, δ_Z,
    @hbound M L_box iM hL hM z₀ β α hβ_bad hα Φ_sc hΦ_cont hΦ_inv B_Φ hB_Φ hΦ_le W⟩

end Aperanton.MultiChannelCurvedUVAndOPEDischarge4DForged2
