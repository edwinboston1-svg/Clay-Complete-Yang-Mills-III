/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

/-!
# Forged Probe 1: Violated `L¹` Remainder Ceiling `η_l1 ≤ 1` vs `η_l1 ≤ 1 / 2` on Mandatory-Cover
# Coarse Cumulant Transfer (`LEAN_RC=1`)

Hands `hl1_bad : η_l1 ≤ 1` (allowing partition collapse `Z_ex = 0` at `η_l1 = 1`) where
`η_l1 ≤ 1 / 2` is required on the coarse lattice Gibbs measure `linkHaar4D G Nc` in
`coupledCoarseDensity_expect_and_cumulant4_transfer_le` (`USCC2a`; must fail with a type mismatch).
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D

theorem forged1_violated_l1_ceiling_mandatory_cover_transfer
    (G : Type*) [i1 : Group G] [i2 : TopologicalSpace G] [i3 : IsTopologicalGroup G]
    [i4 : CompactSpace G] [i5 : T2Space G] [i6 : SecondCountableTopology G]
    [i7 : MeasurableSpace G] [i8 : BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ β_eff c_rect : ℝ)
    (Nc : Fin 4 → ℕ) [iNc : ∀ μ, NeZero (Nc μ)] (r r₀ : ℕ)
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc_cont : Continuous Φ_loc)
    {R_wrap E_lf : (Link4D Nc → G) → ℝ}
    (hR_cont : Continuous R_wrap) (hE_cont : Continuous E_lf)
    {z_vac η_wrap η_l1 : ℝ} (hz_pos : 0 < z_vac)
    (hwrap_nn : 0 ≤ η_wrap) (hl1_nn : 0 ≤ η_l1) (hl1_bad : η_l1 ≤ 1)
    (hdens : ∀ V : Link4D Nc → G,
      iterStapledBoltzmann4D G s aSeq β₀ Nc r V =
        z_vac * dressedBoltzmann4D s β_eff c_rect
          (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V') V + E_lf V)
    (hR_bd : ∀ V : Link4D Nc → G, |R_wrap V| ≤ η_wrap)
    (hE_l1 : (∫ V, |E_lf V| ∂(linkHaar4D G Nc)) ≤
      η_l1 * (z_vac * dressedPartition4D G s β_eff c_rect Nc
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V'))) :
    let ε_tr := 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1
    (∀ {Ψ : (Link4D Nc → G) → ℝ} {M_Ψ : ℝ},
      Continuous Ψ → 0 ≤ M_Ψ → (∀ V : Link4D Nc → G, |Ψ V| ≤ M_Ψ) →
      |iterCoarseExpect G s aSeq β₀ Nc r Ψ -
          dressedCoarseExpect G s β_eff c_rect Nc Φ_loc Ψ| ≤ ε_tr * M_Ψ) ∧
    (∀ {Φ : Fin 4 → (Link4D Nc → G) → ℝ} {B_obs : ℝ},
      (∀ i : Fin 4, Continuous (Φ i)) → 0 ≤ B_obs →
      (∀ (i : Fin 4) (V : Link4D Nc → G), |Φ i V| ≤ B_obs) →
      |iterCoarseCumulant4 G s aSeq β₀ Nc r Φ -
          dressedCoarseCumulant4 G s β_eff c_rect Nc Φ_loc Φ| ≤
        7 * ε_tr * B_obs ^ 4) :=
  @coupledCoarseDensity_expect_and_cumulant4_transfer_le G i1 i2 i3 i4 i5 i6 i7 i8
    s hs aSeq β₀ β_eff c_rect Nc iNc r r₀ Φ_loc hΦ_loc_cont R_wrap E_lf hR_cont hE_cont
    z_vac η_wrap η_l1 hz_pos hwrap_nn hl1_nn hl1_bad hdens hR_bd hE_l1
