/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralCoverClusterAndBridgeDischarge4D

/-!
# Forged Control 3: `[SimplyConnectedSpace G]` Replaced by Label `L.quotientDatum.pi1Order = 1`

Replaces topological `[SimplyConnectedSpace G]` in `CC5a`
(`covPullbackTamedField_laws_and_simplyConnected_bridgeI_zero`) with the numeric record label
`L.quotientDatum.pi1Order = 1`. Refuted by the compiled countermodel `so3Relabelled` +
`sun2ToSO3Group` (`sun2NegOne ∈ sun2ToSO3Group.ker \ {1}`) in
`k3_compiled_countermodels_for_all_four_controls.2.2.1`.
Must fail with `errors=1` (application type mismatch at `hpi1`).
-/

set_option autoImplicit false

namespace Aperanton.CentralCoverClusterAndBridgeDischarge4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D

noncomputable section

theorem forged_label_pi1Order_in_place_of_simplyConnectedSpace
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc) [iFin : Fintype π_G.ker]
    (hpi1 : L.quotientDatum.pi1Order = 1)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (base_renorm : CurvatureRenormTower4D) :
    π_G.ker = ⊥ ∧ 0 ≤ Fintype.card π_G.ker :=
  ⟨(let h5 := (covPullbackTamedField_laws_and_simplyConnected_bridgeI_zero L F_faith π_G hπG_cont
      hπG_surj ℓ_conf M₁ K β_cross δβ base_renorm).2.2.2.2
    (@h5 L_sc hπG_cent hpi1 iFin).1), Nat.zero_le (Fintype.card π_G.ker)⟩

end

end Aperanton.CentralCoverClusterAndBridgeDischarge4DForged3
