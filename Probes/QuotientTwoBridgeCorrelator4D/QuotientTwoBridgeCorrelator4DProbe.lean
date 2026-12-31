/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientTwoBridgeCorrelator4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientTwoBridgeCorrelator4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
section 10.3:

1. `K1` (`k1_relBox_H2_exact_cube4_five_zmod2`): concrete verification of
   `plaq_touches_relBoxLink_iff_relBoxPlaq` and `relBox_H2_exact` on `cube4 5` at `L = 2` over
   `ZMod 2`.
2. `K2` (`k2_so3_physical_volume_peierls_diverges_and_free_alpha`): concrete instantiation of
   `so3_twoLoop_physical_volume_peierls_diverges_foil` and
   `free_alpha_schedule_beats_all_polynomial_scales` on `SONGroup 3`.
3. `K3` (`k3_curl_trace_sum_eq_three_and_quartic_vertex`): concrete evaluation of
   `hyperoctahedral_plaquette_curl_trace_sum_eq_three` at `k = ![1, 2, 3, 4]` (`= 3`) and
   `matched_wilsonAction_quartic_vertex_and_sixth_order_rem`.
4. `K4` (`k4_annulus_collar_oscillation_and_faithful_self_transfer`): concrete instantiation of
   `annulusCondCentred_add_const_and_collar_oscillation_le` and
   `faithful_carrier_self_quotient_transfer_exact` on `SUNGroup 2`.

Controls `Forged1`–`Forged4` bend one hypothesis each of `QTBC1c`, `QTBC1b`, `QTBC3b`, and
`QTBC1a`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientTwoBridgeCorrelator4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D Cube4D torusD1 torusD2)
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D

/-- **K1:** `plaq_touches_relBoxLink_iff_relBoxPlaq` and `relBox_H2_exact` on `cube4 5` at
    `L = 2` over `ZMod 2`. -/
theorem k1_relBox_H2_exact_cube4_five_zmod2
    (z₀ : Site4D (cube4 5))
    (ω : Plaquette4D (cube4 5) → ZMod 2)
    (hsupp : ∀ p : Plaquette4D (cube4 5), ¬ relBoxPlaqPred 5 2 z₀ p → ω p = 0)
    (hcl : ∀ c : Cube4D (cube4 5), relBoxCubePred 5 2 z₀ c → torusD2 (cube4 5) (ZMod 2) ω c = 0) :
    (∀ p : Plaquette4D (cube4 5),
      (∃ i : Fin 4, relBoxLinkPred 5 2 z₀ (plaqEdgeLink p i)) ↔ relBoxPlaqPred 5 2 z₀ p) ∧
    (∃ η : Link4D (cube4 5) → ZMod 2,
      (∀ e : Link4D (cube4 5), ¬ relBoxLinkPred 5 2 z₀ e → η e = 0) ∧
      torusD1 (cube4 5) (ZMod 2) η = ω) :=
  ⟨fun p ↦ plaq_touches_relBoxLink_iff_relBoxPlaq le_rfl (by decide) z₀ p,
    relBox_H2_exact le_rfl (by decide) z₀ ω hsupp hcl⟩

/-- **K2:** `so3_twoLoop_physical_volume_peierls_diverges_foil` at `ℓ_conf = 1, M₀ = 1` and
    `free_alpha_schedule_beats_all_polynomial_scales` at `δ_Z = 1, q = 8`. -/
theorem k2_so3_physical_volume_peierls_diverges_and_free_alpha (β_cross : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        (twoLoopSpacing 1 1 m) ^ (-(4 : ℤ)) *
          Real.exp (-24 * twoLoopBetaSchedule (SONGroup 3)
            so3IsCompactConnectedSimpleLieGroup β_cross (fun _ ↦ 0) m))
      atTop atTop ∧
    Tendsto
      (fun m : ℕ ↦
        (twoLoopSpacing 1 1 m) ^ (-(8 : ℤ)) *
          Real.exp (-(freeAlphaSchedule 1 (twoLoopSpacing 1 1) 8 m * (1 / 2 : ℝ))))
      atTop (𝓝 0) := by
  have ha_pos := (twoLoopSpacing_properties (ℓ_conf := 1) one_pos (M₀ := 1) one_pos).1
  exact ⟨so3_twoLoop_physical_volume_peierls_diverges_foil one_pos β_cross,
    (free_alpha_schedule_beats_all_polynomial_scales one_pos (twoLoopSpacing 1 1) ha_pos 8).2⟩

/-- **K3:** `hyperoctahedral_plaquette_curl_trace_sum_eq_three` at `k = ![1, 2, 3, 4]` (`= 3`)
    and positivity of the sixth-order constant in
    `matched_wilsonAction_quartic_vertex_and_sixth_order_rem`. -/
theorem k3_curl_trace_sum_eq_three_and_quartic_vertex
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (Φ : F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hΦ_brack : ∀ A B : F_sc.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1) :
    (∑ p : Plane4D,
      ((![(1 : ℝ), 2, 3, 4] p.1.1) ^ 2 + (![(1 : ℝ), 2, 3, 4] p.1.2) ^ 2) /
        ∑ ρ : Fin 4, (![(1 : ℝ), 2, 3, 4] ρ) ^ 2) = 3 ∧
    0 < killingCouplingRatio F_sc L * ((d_sc : ℝ) / 720) * Real.exp 1 +
          ((L.repDim : ℝ) / 720) * Real.exp (Real.sqrt (killingCouplingRatio F_sc L)) *
            (killingCouplingRatio F_sc L) ^ 3 := by
  have hk_ne : ∑ ρ : Fin 4, (![(1 : ℝ), 2, 3, 4] ρ) ^ 2 ≠ 0 := by
    rw [Fin.sum_univ_four]
    norm_num
  exact ⟨hyperoctahedral_plaquette_curl_trace_sum_eq_three ![(1 : ℝ), 2, 3, 4] hk_ne,
    (matched_wilsonAction_quartic_vertex_and_sixth_order_rem F_sc L Φ hΦ_brack).1⟩

/-- **K4:** `annulusCondCentred_add_const_and_collar_oscillation_le` and
    `faithful_carrier_self_quotient_transfer_exact` on `SUNGroup 2`. -/
theorem k4_annulus_collar_oscillation_and_faithful_self_transfer
    (Z β a c₀ : ℝ) (z : Site4D (cube4 4))
    (W : Link4D (cube4 4) → SUNGroup 2) (n : ℕ) (y : SpacetimeN n) :
    let L2 := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F2 := FaithfulGaugeCarrier.ofSimpleLieGroup L2 (fun _ _ h ↦ sun_ext h)
    annulusCondCentred (SUNGroup 2) L2.carrier.wilsonPlaq β 4 1
        (fun x V ↦ plaqCubeCellField L2.carrier.wilsonPlaq x V + c₀) z W =
      annulusCondCentred (SUNGroup 2) L2.carrier.wilsonPlaq β 4 1
        (plaqCubeCellField L2.carrier.wilsonPlaq) z W ∧
    killingCouplingRatio F2 L2 = 1 ∧
    killingAmplitudeRatio F2 L2 = 1 ∧
    siteCorr L2.carrier.wilsonPlaq β (cube4 4) a
        (rescaledCubeField L2.carrier Z β (cube4 4)) n y =
      siteCorr F2.wilsonPlaq (killingCouplingRatio F2 L2 * β + 0) (cube4 4) a
        (faithfulRescaledCubeField F2 (killingAmplitudeRatio F2 L2 * Z)
          (killingCouplingRatio F2 L2 * β + 0) (cube4 4)) n y := by
  intro L2 F2
  have hcont_cell : ∀ x : Site4D (cube4 4),
      Continuous (plaqCubeCellField L2.carrier.wilsonPlaq x) :=
    fun x ↦ continuous_plaqCubeCellField L2.carrier.continuous_wilsonPlaq x
  have hann := (annulusCondCentred_add_const_and_collar_oscillation_le (SUNGroup 2)
    L2.carrier.continuous_wilsonPlaq β hcont_cell).2.1 1 c₀ z W
  have hself := faithful_carrier_self_quotient_transfer_exact L2 F2
    (MonoidHom.id (SUNGroup 2)) continuous_id Function.surjective_id rfl rfl
  exact ⟨hann, hself.1, hself.2.1, hself.2.2 (cube4 4) Z β a n y⟩

end Aperanton.QuotientTwoBridgeCorrelator4DProbe
