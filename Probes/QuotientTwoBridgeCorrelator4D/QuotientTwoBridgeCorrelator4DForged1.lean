/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientTwoBridgeCorrelator4D

/-!
# Control `Forged1` for `Aperanton.QuotientTwoBridgeCorrelator4D`

Bends the lattice-measure coupling positivity `0 < β` in
`relBoxCondExpect_quotient_sub_sheetTamed_le` to `hβ_bad : 0 ≤ β` (`sheetTamedCoverPlaq` divides
by `β` in `β⁻¹ * log(sheetWeight)`). Lean must refuse `hβ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientTwoBridgeCorrelator4DForged1

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D

theorem forged1_relBoxCondExpect_with_nonneg_beta_instead_of_pos
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker]
    (M L : ℕ) [iM : NeZero M] (hL : 2 ≤ L) (hM : L + 2 ≤ M)
    (z₀ : Site4D (cube4 M)) (β α : ℝ) (hβ_bad : 0 ≤ β) (hα : 0 ≤ α)
    (Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ) (hΦ_cont : Continuous Φ_sc)
    (hΦ_inv : ∀ (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
      Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U)
    (B_Φ : ℝ) (hB_Φ : 0 ≤ B_Φ) (hΦ_le : ∀ U, |Φ_sc U| ≤ B_Φ)
    (W : Link4D (cube4 M) → G_sc) :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      |relBoxCondExpect G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β M L z₀ Φ_sc W -
        relBoxCondExpect G_sc
          (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β M L z₀ Φ_sc W| ≤
        4 * B_Φ *
          (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W +
            6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
              Real.exp (-(α * (δ_Z / 2)))) := by
  obtain ⟨δ_sc, δ_lift, δ_Z, _, _, _, hbound⟩ :=
    relBoxCondExpect_quotient_sub_sheetTamed_le L_grp F_sc π_G hπG_cont π hπ_cont hπ_surj
      hcent hcompat
  exact ⟨δ_sc, δ_lift, δ_Z,
    @hbound M L iM hL hM z₀ β α hβ_bad hα Φ_sc hΦ_cont hΦ_inv B_Φ hB_Φ hΦ_le W⟩

end Aperanton.QuotientTwoBridgeCorrelator4DForged1
