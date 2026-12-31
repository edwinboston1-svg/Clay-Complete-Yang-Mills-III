/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralQuotientLocalEquiv4D

/-!
# Known answers `K1`–`K7` for `Aperanton.CentralQuotientLocalEquiv4D`

Written 2026-11-22 against the module's compiled statements, after the two restatements staked on
the Wall-5 page, section 7.8 (the set of 2026-11-21 named a constant `su2FaithfulGaugeCarrier` and
a conjunct about the structure's carrier that do not exist).

1. `K1` (`k1_sun_cover_with_a_faithful_carrier_of_its_own`): for `SU(N)` the cover theorem gives a
   simply connected group in `Type`, a faithful carrier OF ITS OWN, and a covering map onto `SU(N)`
   with finite central kernel. Nothing is concluded about the structure's carrier.
2. `K2` (`k2_sun_killing_ratio_one_and_lambdaYM`): when the faithful carrier is the structure's
   own, the Killing coupling ratio is `1`, and the two scales `Λ_YM` agree at the same coupling.
3. `K3` (`k3_twenty_family_census`): the census of twenty families, the two cohomology counts, the
   two bounds of `so3MonopoleMin`, and the two refusals.
4. `K4` (`k4_sun_tameSheetPlaq`): the tame sheet potential on `SU(N)`: its maximum only at `1`,
   its agreement with the Wilson plaquette near `1`, and the penalty on the kernel away from `1`.
5. `K5` (`k5_cover_pullback_partition`, `k5b_sun_univCover_partition`): the partition function of
   the action pulled back along a continuous surjective homomorphism is the partition function of
   the group; the instance on the universal cover of `SU(N)` at the torus of side `2`.
6. `K6` (`k6_sun_trivial_kernel_sheet_weight_sums_to_one`): the sheet weights over the kernel of
   the identity homomorphism of `SU(2)` sum to `1`.
7. `K7` (`k7_grounded_of_universalCover_transfer_at_its_hypotheses`): the closing theorem, with
   every hypothesis it takes written out: the cold box of the cover at the matched coupling
   (`hcold_sc`), `hdecay_sc`, `hv_floor_sc`, `hoffB`, `hrot_sc`, `hUrsell4_lb_sc`, `hschw_diff`.

The controls `Forged1`–`Forged4` repeat `K7`, `K5`, `K1` and `K4` with one bent piece each.
-/

set_option autoImplicit false

namespace Aperanton.CentralQuotientLocalEquiv4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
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
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.LatticeGroup4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PathHomotopyUniversalCover4D
open Aperanton.CentralQuotientLocalEquiv4D

/-- **K1:** a simply connected cover of `SU(N)` in `Type`, with a faithful carrier of its own and
    a covering map with finite central kernel. -/
theorem k1_sun_cover_with_a_faithful_carrier_of_its_own (N : ℕ) (hN : 2 ≤ N) :
    ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : SimplyConnectedSpace G_sc) (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (π_G : G_sc →* SUNGroup N),
      Function.Injective F_sc.rep.ρ ∧ Function.Surjective π_G ∧
      π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite := by
  obtain ⟨G_sc, _, _, _, _, _, _, _, _, _, _, d_sc, F_sc, π_G, _, _, _, hsurj, hcent, hfin, _⟩ :=
    exists_simplyConnected_universalCover_faithful_of_simple (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN)
  exact ⟨G_sc, inferInstance, inferInstance, inferInstance, d_sc, F_sc, π_G,
    F_sc.faithful, hsurj, hcent, hfin⟩

/-- **K2:** with the structure's own faithful carrier the Killing coupling ratio is `1` and the
    two scales `Λ_YM` agree at the same coupling. -/
theorem k2_sun_killing_ratio_one_and_lambdaYM (N : ℕ) (hN : 2 ≤ N)
    (ℓ_conf : ℝ) (M₀ : ℕ) (β_cross : ℝ) (δβ a_lat : ℕ → ℝ) (m : ℕ) :
    killingCouplingRatio (sunFaithfulGaugeCarrier N hN)
        (sunIsCompactConnectedSimpleLieGroup N hN) = 1 ∧
    faithfulTransmutedLambdaYM (sunFaithfulGaugeCarrier N hN) ℓ_conf M₀ β_cross =
      transmutedLambdaYM (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN)
        ℓ_conf M₀ β_cross := by
  have hr : killingCouplingRatio (sunFaithfulGaugeCarrier N hN)
      (sunIsCompactConnectedSimpleLieGroup N hN) = 1 :=
    div_self (killingRatio_pos (sunIsCompactConnectedSimpleLieGroup N hN)).ne'
  obtain ⟨_, _, _, _, hΛ, _, _⟩ := killingMatched_schedule_and_lambdaYM_identities
    (sunFaithfulGaugeCarrier N hN) (sunIsCompactConnectedSimpleLieGroup N hN)
    (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
    (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
    (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
    (finite_ker_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
    ℓ_conf M₀ β_cross δβ a_lat m
  rw [hr, one_mul] at hΛ
  exact ⟨hr, hΛ⟩

/-- **K3:** the census of twenty families, the two cohomology counts, the bounds of
    `so3MonopoleMin`, and the two refusals. -/
theorem k3_twenty_family_census :
    Fintype.card CompactSimpleFamilyTag20 = 20 ∧
    Subsingleton (BoxH2 (openCylinderDims 2 2) (ZMod 2)) ∧
    64 ≤ Nat.card (TorusH2 (boxFull4D 1) (ZMod 2)) ∧
    (1477457 : ℝ) / 1000000 < so3MonopoleMin ∧
    so3MonopoleMin < 3 / 2 ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SU2Group × SU2Group)) := by
  obtain ⟨h20, _, hbox, htorus, hlo, hhi, hso2, hprod, _⟩ :=
    twenty_family_quotient_cohomology_and_monopole_synthesis
  exact ⟨h20, hbox, htorus, hlo, hhi, hso2, hprod⟩

/-- **K4:** the tame sheet potential on `SU(N)`. -/
theorem k4_sun_tameSheetPlaq (N : ℕ) (hN : 2 ≤ N) :
    ∃ (U_exact : Set (SUNGroup N)) (δ_V : ℝ),
      IsOpen U_exact ∧ (1 : SUNGroup N) ∈ U_exact ∧ 0 < δ_V ∧
      (∀ u : SUNGroup N,
        tameSheetPlaq (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
            (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN)) δ_V u =
          ((sunIsCompactConnectedSimpleLieGroup N hN).repDim : ℝ) ↔ u = 1) ∧
      (∀ u ∈ U_exact,
        tameSheetPlaq (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
            (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN)) δ_V u =
          (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq u) ∧
      (∀ z ∈ (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN)).ker, z ≠ 1 →
        tameSheetPlaq (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
            (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN)) δ_V z ≤
          ((sunIsCompactConnectedSimpleLieGroup N hN).repDim : ℝ) - δ_V) := by
  obtain ⟨_, U_exact, δ_V, _, _, _, hU_open, h1U, _, hδ, _, _, _, _, _, hiff, _, hexact, hpen⟩ :=
    exists_tameSheetPlaq_universalCover_exact_and_penalized
      (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN)
      (carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
      (continuous_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
      (surjective_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
      (finite_ker_carrierOnto (sunIsCompactConnectedSimpleLieGroup N hN))
  exact ⟨U_exact, δ_V, hU_open, h1U, hδ, hiff, fun u hu ↦ hexact u u hu rfl, hpen⟩

/-- **K5:** the partition function of the action pulled back along a continuous surjective
    homomorphism of compact groups is the partition function of the group. -/
theorem k5_cover_pullback_partition
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G_sc →* G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (hs_cont : Continuous s) (Z β a : ℝ) :
    wilsonPartition4D G_sc (s ∘ π) β N = wilsonPartition4D G s β N := by
  obtain ⟨hZ, _⟩ := cover_pullback_rescaledCubeField_and_schwinger_eq π hπ_cont hπ_surj N s
    hs_cont Z β a
  exact hZ

/-- **K5b:** the instance of `K5` on the universal cover of `SU(N)`, at the torus of side `2`. -/
theorem k5b_sun_univCover_partition (N : ℕ) (hN : 2 ≤ N) (Z β a : ℝ) :
    wilsonPartition4D (UnivCover (sunIsCompactConnectedSimpleLieGroup N hN))
        ((sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq ∘
          univProjOntoGroup (sunIsCompactConnectedSimpleLieGroup N hN)) β (cube4 2) =
      wilsonPartition4D (SUNGroup N)
        (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 2) := by
  obtain ⟨hZ, _⟩ := univCover_pullback_rescaledCubeField_and_schwinger_eq
    (sunIsCompactConnectedSimpleLieGroup N hN) 2 Z β a
  exact hZ

private noncomputable instance instFintypeIdKer :
    Fintype (MonoidHom.id (SUNGroup 2)).ker := by
  haveI : Finite (MonoidHom.id (SUNGroup 2)).ker := by
    rw [MonoidHom.ker_id]
    infer_instance
  exact Fintype.ofFinite _

/-- **K6:** over the kernel of the identity homomorphism of `SU(2)` the sheet weights sum to `1`. -/
theorem k6_sun_trivial_kernel_sheet_weight_sums_to_one (α : ℝ) (u : SUNGroup 2) :
    ∑ z : (MonoidHom.id (SUNGroup 2)).ker,
      sheetWeight (sunFaithfulGaugeCarrier 2 le_rfl) (MonoidHom.id (SUNGroup 2)) α
        (z.1⁻¹ * u) = 1 := by
  have hker_cent : (MonoidHom.id (SUNGroup 2)).ker ≤ Subgroup.center (SUNGroup 2) := by
    rw [MonoidHom.ker_id]
    exact bot_le
  obtain ⟨_, hsum, _⟩ := tomboulis_sheet_partition_of_unity_and_cochain_invariance
    (sunFaithfulGaugeCarrier 2 le_rfl) (MonoidHom.id (SUNGroup 2)) hker_cent
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.continuous_wilsonPlaq (cube4 2)
  exact hsum α u

/-- **K7:** the closing theorem at its hypotheses. -/
theorem k7_grounded_of_universalCover_transfer_at_its_hypotheses
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        (1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m|) ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor_sc : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot_sc : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb_sc : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (fun j ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ j)
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)
    (hschw_diff : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1)
        atTop (𝓝 0)) :
    Nonempty (GroundedYangMills4D G L) :=
  (groundedYangMills4D_of_universalCover_transfer F_sc L hℓ hβc hδ_lo hδ_zero K hK_top
    hcold_sc hdecay_sc R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor_sc C₀ hC₀ hoffB hrot_sc
    T₀ hδ4 hUrsell4_lb_sc hschw_diff).2

end Aperanton.CentralQuotientLocalEquiv4DProbe
