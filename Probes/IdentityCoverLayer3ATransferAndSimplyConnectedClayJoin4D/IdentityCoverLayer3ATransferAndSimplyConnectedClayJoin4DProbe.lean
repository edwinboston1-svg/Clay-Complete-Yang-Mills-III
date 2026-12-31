/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

/-!
# Positive probe (`K1`–`K4`) for
  `Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D`

- `K1`: known answer of `IC1` at the carrier of `L` itself: both ratios are `1`, the side
  condition by `rfl`.
- `K2`: `IC2` at that carrier, both side conditions by `rfl`.
- `K3`: `IC3` on `SUNGroup N`, `2 ≤ N`, with `sunFaithfulGaugeCarrier`, both side conditions by
  `rfl`, up to its cold hypothesis.
- `K4`: the kernel of the identity map of `SU2Group` is finite.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.UVOctaveScales4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

noncomputable section

/-- `K1`: both ratios are `1` at the carrier of `L` itself. -/
theorem probe_k1_ratios_ofSimpleLieGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L = 1 ∧
    killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L = 1 :=
  killingRatios_eq_one_of_same_killing L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl

/-- `K2`: `IC2` at the carrier of `L` itself. -/
theorem probe_k2_transfer_ofSimpleLieGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) (ℓ_conf : ℝ) : True := by
  have _ := layer3A_transfer_of_same_plaq_and_killing L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl ℓ_conf (M₁ := 1) (β_cross := 1)
  trivial

/-- `K3`: `IC3` on `SUNGroup N`, up to its cold hypothesis. -/
theorem probe_k3_ic3_sun (N : ℕ) (hN : 2 ≤ N)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier N hN) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier N hN) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier N hN) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80) :
    True := by
  have _ := (spanningCutSet_clayComplete4D_of_simplyConnected
    (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN) rfl rfl
    (ℓ_conf := ℓ_conf) hℓ (M₀ := M₀) (β_sc₀ := β_sc₀) hβ_sc₀
    (δβ_sc := δβ_sc) hδ_sc_lo hδ_sc_zero hcold_sc)
  trivial

/-- `K4`: the kernel of the identity map of `SU2Group` is finite. -/
theorem probe_k4_ker_id_finite :
    ((MonoidHom.id SU2Group).ker : Set SU2Group).Finite :=
  monoidHom_id_ker_finite SU2Group

end

end Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DProbe
