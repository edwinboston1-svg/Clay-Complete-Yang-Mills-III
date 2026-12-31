/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralCoverClusterAndBridgeDischarge4D

/-!
# Forged Control 1: Cold-Box Threshold Weakened from `1 / 80` to `1 / 8`

Weakens `hcold` in `layer3B_of_centralCover_clusterFree` (`CC3a`) from `≤ 1 / 80` to `≤ 1 / 8`.
Refuted by `k3_compiled_countermodels_for_all_four_controls.1` (`68 * (1 / 8) = 17 / 2 > 1`).
Must fail with `errors=1` (application type mismatch at `hcold`).
-/

set_option autoImplicit false

namespace Aperanton.CentralCoverClusterAndBridgeDischarge4DForged1

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D

noncomputable section

theorem forged_cold_boxes_at_one_eighth
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hβ_ev : ∀ᶠ m : ℕ in atTop, 0 ≤ β_sc m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 8)
    (hcf : Layer3BCentralCoverClusterFreeHyp F_sc π_G L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BSubExpMGFWardOPEHyp F_sc π_G L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf) :=
  layer3B_of_centralCover_clusterFree F_sc π_G L F_faith hℓ β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4
    hreal hK_top hKm hβ_ev hcold hcf

end

end Aperanton.CentralCoverClusterAndBridgeDischarge4DForged1
