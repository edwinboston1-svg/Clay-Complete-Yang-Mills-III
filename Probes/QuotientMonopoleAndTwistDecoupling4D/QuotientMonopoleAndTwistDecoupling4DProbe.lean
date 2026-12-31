/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Known answers `K1`–`K6` for `Aperanton.QuotientMonopoleAndTwistDecoupling4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
section 8.2:

1. `K1` (`k1_telescopic_mismatch_zmod2_cube4_two`): concrete instantiation of
   `telescopic_prod_sum_mismatch_le` on `Plaquette4D (cube4 2)` and `ZMod 2` with uniform weight
   `1 / 2` and a subset `S` of `≤ 6` plaquettes (`≤ 6` independent of the `96` torus plaquettes).
2. `K2` (`k2_su2_monopole_cochain_peierls_decay`): concrete instantiation of
   `monopole_cochain_expect_peierls_suppression` on `SU2Group`, verifying `0 < δ_lift`,
   `0 < δ_Z`, `0 < C_rate`, the `1 ≤ β` single-cube bound, and unconditional sub-box decay `→ 0`
   along `twoLoopBetaSchedule`.
3. `K3` (`k3_sun2_siteCorr_eq_at_zero_and_one`): concrete instantiation of
   `siteCorr_quotient_eq_cover_at_zero_and_one` on `SUNGroup 2` at `k = 0` (`= 1`) and `k = 1`
   (`= 0`) on `cube4 2`.
4. `K4` (`k4_quotient_hoffB_and_schwinger_transfer`): instantiation of
   `quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff` transferring `hoffB` (`C₀_sc + 1`)
   and off-diagonal `latticeSchwinger` convergence from `(G_sc, F_sc)` to `(G, L)`.
5. `K5` (`k5_hasenfratz_reindex_sun2`): concrete instantiation of
   `hasenfratz_reindex_faithfulTwoLoop_to_quotient` on `SUNGroup 2` for an arbitrary `Δβ_1loop`.
6. `K6` (`k6_antipodal_twist_cov_collapse`): instantiation of
   `boundary_twist_convex_decoupling_and_cov_collapse` on `ZMod 2`.

Controls `Forged1`–`Forged4` bend one hypothesis each of `K2`, `K4`, `K1`, and `K6`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientMonopoleAndTwistDecoupling4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.TorusH2ExactClassification4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVOctaveScales4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D (Cube4D)
open Aperanton.QuotientMonopoleAndTwistDecoupling4D

/-- **K1:** `telescopic_prod_sum_mismatch_le` on `Plaquette4D (cube4 2)` and `ZMod 2` at uniform
    weight `1 / 2`: for any subset `S` with `S.card ≤ 6`, the mismatch sum is `≤ 6`. -/
theorem k1_telescopic_mismatch_zmod2_cube4_two
    (S : Finset (Plaquette4D (cube4 2))) (hS : S.card ≤ 6)
    (z₀ : Plaquette4D (cube4 2) → ZMod 2) :
    (∑ _ω ∈ Finset.univ.filter (fun ω : Plaquette4D (cube4 2) → ZMod 2 ↦ ∃ p ∈ S, ω p ≠ z₀ p),
      ∏ _p : Plaquette4D (cube4 2), (1 / 2 : ℝ)) ≤ 6 := by
  have hw_sum : ∀ _p : Plaquette4D (cube4 2), ∑ _z : ZMod 2, (1 / 2 : ℝ) = 1 := fun _ ↦ by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card 2, nsmul_eq_mul]
    norm_num
  have h := telescopic_prod_sum_mismatch_le
    (fun (_ : Plaquette4D (cube4 2)) (_ : ZMod 2) ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ by norm_num) hw_sum S z₀ (ε := (1 / 2 : ℝ)) (by norm_num)
    (fun _ _ _ _ ↦ le_rfl)
  rw [ZMod.card 2] at h
  have hSr : (S.card : ℝ) ≤ 6 := by exact_mod_cast hS
  linarith

private noncomputable def su2Faithful : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

private noncomputable instance instFintypeCarrierOntoKerSU2 :
    Fintype (carrierOnto su2IsCompactConnectedSimpleLieGroup).ker :=
  (finite_ker_carrierOnto su2IsCompactConnectedSimpleLieGroup).fintype

private noncomputable instance instDecEqAddCarrierOntoKerSU2 :
    DecidableEq (Additive (carrierOnto su2IsCompactConnectedSimpleLieGroup).ker) :=
  Classical.typeDecidableEq _

private lemma ker_carrierOnto_su2_le_center :
    (carrierOnto su2IsCompactConnectedSimpleLieGroup).ker ≤ Subgroup.center SU2Group := by
  intro g hg
  have h1 : carrierOnto su2IsCompactConnectedSimpleLieGroup g = 1 :=
    MonoidHom.mem_ker.mp hg
  have hg1 : g = 1 :=
    su2Faithful.faithful (congrArg (fun u ↦ (u.1.1 : Matrix _ _ ℂ)) h1)
  rw [hg1]
  exact (Subgroup.center SU2Group).one_mem

/-- **K2:** `monopole_cochain_expect_peierls_suppression` instantiated on `SU2Group`: verifies
    `0 < δ_lift`, `0 < δ_Z`, `0 < C_rate`, and unconditional sub-box monopole decay `→ 0` along
    `twoLoopBetaSchedule`. -/
theorem k2_su2_monopole_cochain_peierls_decay :
    ∃ (δ_lift δ_Z C_rate : ℝ),
      0 < δ_lift ∧ 0 < δ_Z ∧ 0 < C_rate ∧
      (∀ (M : ℕ) {β_cross : ℝ},
        2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup ≤ β_cross →
        let β_seq := fun m : ℕ ↦
          twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross (fun _ ↦ 0) m
        let α_seq := fun m : ℕ ↦ (2 * δ_lift / δ_Z) * β_seq m
        Tendsto
          (fun m : ℕ ↦
            24 * (M : ℝ) ^ 4 *
              (C_rate * (β_seq m) ^ (8 * simpleLieDim su2IsCompactConnectedSimpleLieGroup) *
                  Real.exp (-(β_seq m * δ_lift)) +
                (Fintype.card (carrierOnto su2IsCompactConnectedSimpleLieGroup).ker : ℝ) *
                  Real.exp (-(α_seq m * (δ_Z / 2)))))
          atTop (𝓝 0)) := by
  obtain ⟨δ_lift, δ_Z, C_rate, hδ_l, hδ_Z, hC, _, _, _, hlim⟩ :=
    monopole_cochain_expect_peierls_suppression su2IsCompactConnectedSimpleLieGroup su2Faithful
      (MonoidHom.id SU2Group) continuous_id Function.surjective_id
      (carrierOnto su2IsCompactConnectedSimpleLieGroup)
      (continuous_carrierOnto su2IsCompactConnectedSimpleLieGroup)
      (surjective_carrierOnto su2IsCompactConnectedSimpleLieGroup)
      ker_carrierOnto_su2_le_center (fun _ ↦ rfl)
  refine ⟨δ_lift, δ_Z, C_rate, hδ_l, hδ_Z, hC, fun M {β_cross} hβc ↦ ?_⟩
  exact hlim M hβc (fun _ ↦ neg_nonpos.mpr
    (oneLoopSlope_and_dyadicStep_pos _ su2IsCompactConnectedSimpleLieGroup).1.le)

/-- **K3:** `siteCorr_quotient_eq_cover_at_zero_and_one` on `SUNGroup 2` at `cube4 2`. -/
theorem k3_sun2_siteCorr_eq_at_zero_and_one
    (Z₁ β₁ Z₂ β₂ a : ℝ) (x₀ : SpacetimeN 0) (x₁ : SpacetimeN 1) :
    let L2 := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F2 := sunFaithfulGaugeCarrier 2 le_rfl
    siteCorr L2.carrier.wilsonPlaq β₁ (cube4 2) a
      (rescaledCubeField L2.carrier Z₁ β₁ (cube4 2)) 0 x₀ = 1 ∧
    siteCorr L2.carrier.wilsonPlaq β₁ (cube4 2) a
      (rescaledCubeField L2.carrier Z₁ β₁ (cube4 2)) 1 x₁ = 0 ∧
    siteCorr L2.carrier.wilsonPlaq β₁ (cube4 2) a
        (rescaledCubeField L2.carrier Z₁ β₁ (cube4 2)) 0 x₀ =
      siteCorr F2.wilsonPlaq β₂ (cube4 2) a
        (faithfulRescaledCubeField F2 Z₂ β₂ (cube4 2)) 0 x₀ ∧
    siteCorr L2.carrier.wilsonPlaq β₁ (cube4 2) a
        (rescaledCubeField L2.carrier Z₁ β₁ (cube4 2)) 1 x₁ =
      siteCorr F2.wilsonPlaq β₂ (cube4 2) a
        (faithfulRescaledCubeField F2 Z₂ β₂ (cube4 2)) 1 x₁ := by
  intro L2 F2
  have h := siteCorr_quotient_eq_cover_at_zero_and_one F2 L2 Z₁ β₁ Z₂ β₂ a (cube4 2) x₀ x₁
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **K4:** `quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff` at its exact hypotheses. -/
theorem k4_quotient_hoffB_and_schwinger_transfer
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G Z_G β_sc Z_sc : ℕ → ℝ)
    {C₀_sc : ℝ} (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
           C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
            ε_seq m) :
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y| ≤
          (C₀_sc + 1) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) n F_s.1)
        atTop (𝓝 0)) :=
  (quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff F_sc L N_lat a_lat hIR β_G Z_G β_sc
    Z_sc hC₀_sc hoffB_sc hsite_diff_ge2).2

/-- **K5:** `hasenfratz_reindex_faithfulTwoLoop_to_quotient` instantiated on `SUNGroup 2`. -/
theorem k5_hasenfratz_reindex_sun2 (Δβ_1loop : ℝ) :
    let L2 := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F2 := sunFaithfulGaugeCarrier 2 le_rfl
    ∃ (m₁ : ℕ) (β_cross : ℝ) (δβ_G : ℕ → ℝ),
      2 * oneLoopBetaSlope4D (SUNGroup 2) L2 ≤ β_cross ∧
      Tendsto δβ_G atTop (𝓝 0) ∧
      ∀ m : ℕ,
        killingCouplingRatio F2 L2 * twoLoopBetaSchedule (SUNGroup 2) L2 β_cross δβ_G m +
            Δβ_1loop =
          faithfulTwoLoopBetaSchedule F2 (2 * faithfulOneLoopSlope F2) (fun _ ↦ 0) (m + m₁) := by
  intro L2 F2
  have hsl_nn : 0 ≤ faithfulOneLoopSlope F2 := by
    unfold faithfulOneLoopSlope
    have hc := F2.hc_R_pos
    positivity
  obtain ⟨m₁, β_cross, δβ_G, _, hβc, _, hδ0, _, _, _, heq⟩ :=
    hasenfratz_reindex_faithfulTwoLoop_to_quotient F2 L2 1 1 le_rfl
      (fun _ ↦ neg_nonpos.mpr hsl_nn) tendsto_const_nhds Δβ_1loop
  exact ⟨m₁, β_cross, δβ_G, hβc, hδ0, heq⟩

/-- **K6:** `boundary_twist_convex_decoupling_and_cov_collapse` instantiated on `ZMod 2`. -/
theorem k6_antipodal_twist_cov_collapse
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (p mF mH : ℕ → ZMod 2 → ℝ)
    (hp_nn : ∀ (m : ℕ) (f : ZMod 2), 0 ≤ p m f)
    (hp_sum : ∀ m : ℕ, ∑ f : ZMod 2, p m f = 1)
    (hsec_F : ∀ (m : ℕ) (f : ZMod 2),
      |mF m f - mF m 0| ≤ 1 * Real.exp (-1 * ((N_lat m : ℝ) * a_lat m / 4)))
    (hsec_H : ∀ (m : ℕ) (f : ZMod 2),
      |mH m f - mH m 0| ≤ 1 * Real.exp (-1 * ((N_lat m : ℝ) * a_lat m / 4))) :
    Tendsto (fun m : ℕ ↦ |(∑ f : ZMod 2, p m f * mF m f) - mF m 0|) atTop (𝓝 0) ∧
    Tendsto
      (fun m : ℕ ↦
        |∑ f : ZMod 2, p m f *
          ((mF m f - ∑ g : ZMod 2, p m g * mF m g) *
            (mH m f - ∑ g : ZMod 2, p m g * mH m g))|)
      atTop (𝓝 0) := by
  have h := boundary_twist_convex_decoupling_and_cov_collapse (0 : ZMod 2) N_lat a_lat hIR
    one_pos p mF mH hp_nn hp_sum zero_le_one zero_le_one hsec_F hsec_H
  exact ⟨h.2.2.1, h.2.2.2.1⟩

end Aperanton.QuotientMonopoleAndTwistDecoupling4DProbe
