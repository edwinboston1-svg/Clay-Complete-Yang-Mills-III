/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D

/-!
# Control `Forged1` for `Aperanton.QuotientMonopoleAndTwistDecoupling4D`

Bends the lattice-coupling hypothesis `1 ≤ β` of `monopole_cochain_expect_peierls_suppression`
to `hβ_bad : 0 ≤ β` (`simple_lie_plaquette_largeField_evenBox` requires `1 ≤ β` for the `1 / √β`
small-ball radius `r ≤ 1`). Lean must refuse the argument `hβ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientMonopoleAndTwistDecoupling4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.UVOctaveScales4D
open Aperanton.MonopoleFreeOpenCylinder4D (Cube4D)
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D

theorem forged1_peierls_monopole_bound_with_nonneg_beta_instead_of_one_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    [Fintype π.ker] [DecidableEq (Additive π.ker)]
    (β α : ℝ) (hβ_bad : 0 ≤ β) (hα : 0 ≤ α) (c : Cube4D (cube4 (2 * 1))) :
    ∃ (δ_lift δ_Z C_rate : ℝ),
      ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (2 * 1))
        (fun U ↦ ∑ ω ∈ Finset.univ.filter
          (fun ω : Plaquette4D (cube4 (2 * 1)) → π.ker ↦ cochainD2 π hcent ω c ≠ 0),
          ∏ p : Plaquette4D (cube4 (2 * 1)),
            sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
      6 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ_lift)) +
        (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))) := by
  obtain ⟨δ_lift, δ_Z, C_rate, _, _, _, hsingle, _, _, _⟩ :=
    monopole_cochain_expect_peierls_suppression L F_sc π_G hπG_cont hπG_surj π hπ_cont hπ_surj
      hcent hcompat
  exact ⟨δ_lift, δ_Z, C_rate, @hsingle 1 ⟨one_ne_zero⟩ β α hβ_bad hα c⟩

end Aperanton.QuotientMonopoleAndTwistDecoupling4DForged1
