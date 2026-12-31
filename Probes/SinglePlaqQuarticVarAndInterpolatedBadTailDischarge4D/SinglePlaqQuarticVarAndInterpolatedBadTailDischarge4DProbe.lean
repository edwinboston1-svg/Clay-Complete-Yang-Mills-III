/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D

/-!
# Probe, Verbatim Unbent Controls, & Compiled Countermodels for
# `SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D`
-/

set_option autoImplicit false

namespace Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D

noncomputable section

/-- Verbatim unbent positive copy of `Forged1` (`hβ_top : Tendsto β_m atTop atTop`). -/
theorem unbent_forged1
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {β_m : ℕ → ℝ} (hβ_top : Tendsto β_m atTop atTop)
    {M_m n_m : ℕ → ℕ} [∀ m : ℕ, NeZero (M_m m)]
    (hM : ∀ m : ℕ, M_m m = 2 * n_m m) (a : ℝ) :
    Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar F_sc L π_G (β_m m) (M_m m) a)
      atTop (𝓝 0) :=
  (plaqQuarticDefectVar_tendsto_zero_evenBox F_sc L π_G hπG_cont
    π hπ_cont hπ_surj hπ_ker_fin hcompat).2
    (β_m := β_m) hβ_top (M_m := M_m) (n_m := n_m) hM a

/-- Verbatim unbent positive copy of `Forged2` (`ht1 : t < 1`). -/
theorem unbent_forged2
    {β₀ β₁ t : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 ≤ β₁)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ u : Spin4kGroup 2,
    duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t u ≤
      duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t 1 ∧
    (duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t u =
      duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t 1 ↔
      u = 1) :=
  (duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox
      (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.continuous_wilsonPlaq
      (fun g v ↦ charPlaq_conj (Spin4kGroup 2)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep g v)
      (fun v ↦ charPlaq_inv (Spin4kGroup 2)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep v)).2.2.1
    hβ₀ hβ₁ ht0 ht1
    (fun v ↦ (le_of_abs_le (abs_charPlaq_le_dim (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep v)).trans_eq
      (Aperanton.Peristrophe.wilsonPlaq_one
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier).symm)

/-- Verbatim unbent positive copy of `Forged3` (`hasenfratzOneLoopShift`). -/
theorem unbent_forged3
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hcol_only : CollarOnlyBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_shift : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_collarOnlyBridgeII F_sc L π_G π hπG_cont hπG_surj hπG_cent hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ hcol_only (M₁ := M₁)
    hβc hδ_lo hδ_zero K hK_top hcold_shift

/-- Verbatim unbent positive copy of `Forged4` (`2 ≤ β_sc`). -/
theorem unbent_forged4
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    ∃ C_var : ℝ, 0 < C_var ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β_sc : ℝ}, 2 ≤ β_sc → ∀ (a : ℝ),
        0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc M a ∧
          plaqQuarticDefectVar F_sc L π_G β_sc M a ≤
            C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4 := by
  obtain ⟨C_var, hCvar_pos, hbd⟩ :=
    plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound F_sc L π_G hπG_cont
      π hπ_cont hπ_surj hπ_ker_fin hcompat
  exact ⟨C_var, hCvar_pos, fun {M n} [NeZero M] hM {β_sc} hβ0 a ↦
    hbd (M := M) (n := n) hM (β_sc := β_sc) hβ0 a⟩

/-- **K1:** Concrete `SU(3)` (`SUNGroup 3`) verification of `SPQV4a`:
    `SimplyConnectedSpace (SUNGroup 3)`, `killingCouplingRatio = 1`, explicit `(log β)^4 / β^4`
    bound on `plaqQuarticDefectVar` at `M = 4, a = 1`, and fixed-`a` convergence `→ 0` along
    `β_m m = (m : ℝ) + 2`. -/
theorem k1_su3_quarticVar_and_badTail_unconditional :
    SimplyConnectedSpace (SUNGroup 3) ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 3 (by decide))
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) = 1 ∧
    (∃ C_var : ℝ, 0 < C_var ∧
      ∀ {β_sc : ℝ}, 2 ≤ β_sc →
        plaqQuarticDefectVar (sunFaithfulGaugeCarrier 3 (by decide))
          (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
          (MonoidHom.id (SUNGroup 3)) β_sc 4 1 ≤
          C_var * (Real.log β_sc) ^ 4 / β_sc ^ 4) ∧
    Tendsto (fun m : ℕ ↦ plaqQuarticDefectVar (sunFaithfulGaugeCarrier 3 (by decide))
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
      (MonoidHom.id (SUNGroup 3)) ((m : ℝ) + 2) 4 1) atTop (𝓝 0) := by
  have hsu3 := su3_spqv_quarticVar_and_badTail_unconditional
  obtain ⟨C_var, hCv, hbd⟩ := hsu3.2.2.1
  have hβ_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨hsu3.1, hsu3.2.1, ⟨C_var, hCv, fun {β_sc} hβ2 ↦ ?_⟩,
    hsu3.2.2.2.1 hβ_top (M_m := fun _ ↦ 4) (n_m := fun _ ↦ 2) (fun _ ↦ rfl) 1⟩
  have h := (hbd (M := 4) (n := 2) rfl hβ2 1).2
  simpa only [abs_one, inv_one, one_pow, mul_one] using h

/-- **K2:** Concrete `SU(2) → SO(3)` verification of `SPQV4c` & `duhamelBridgeCeiling`:
    `¬ SimplyConnectedSpace (SONGroup 3)`, `Function.Injective` on `SO(3)`'s carrier,
    `killingCouplingRatio = 4`, `killingAmplitudeRatio = 32 / 3`, `hasenfratzOneLoopShift = -5 / 8`,
    and `duhamelBridgeCeiling 2 3 4 1 (1 / 2) = 11 / 2`. -/
theorem k2_su2_so3_faithful_and_ceiling_check :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    Function.Injective so3IsCompactConnectedSimpleLieGroup.carrier.rep.ρ ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 4 ∧
    killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    duhamelBridgeCeiling 2 3 4 1 (1 / 2) = 11 / 2 := by
  have hw := su2_so3_collarOnly_and_clayComplete4D_weld
  refine ⟨hw.1, hw.2.2.2.2.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
  unfold duhamelBridgeCeiling
  norm_num

/-- **K6 (Compiled Countermodel to `Forged4`):**
    At `β_sc = 1` (`0 ≤ (1 : ℝ)`, violating `2 ≤ β_sc`), `Real.log 1 = 0` collapses
    `C_var * |1|⁻¹ ^ 8 * (Real.log 1) ^ 4 / 1 ^ 4 = 0`, whereas on `SU(2) → SO(3)` (`M = 4`),
    `0 < plaqQuarticDefectVar F₂ L₃ sun2ToSO3Group 1 4 1`, refuting the bound for all
    `C_var : ℝ`. -/
theorem k6_forged4_countermodel_beta_one_rhs_zero_defect_pos :
    (0 : ℝ) ≤ 1 ∧
    (∀ C_var : ℝ, C_var * |(1 : ℝ)|⁻¹ ^ 8 * (Real.log 1) ^ 4 / (1 : ℝ) ^ 4 = 0) ∧
    0 < plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 4 1 ∧
    ∀ C_var : ℝ,
      ¬ (plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 4 1 ≤
        C_var * |(1 : ℝ)|⁻¹ ^ 8 * (Real.log 1) ^ 4 / (1 : ℝ) ^ 4) := by
  have hrhs : ∀ C_var : ℝ,
      C_var * |(1 : ℝ)|⁻¹ ^ 8 * (Real.log 1) ^ 4 / (1 : ℝ) ^ 4 = 0 :=
    fun C_var ↦ by rw [Real.log_one]; norm_num
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  let _ : Fintype sun2ToSO3Group.ker := sun2ToSO3GroupKerFin.fintype
  obtain ⟨z_sub, hz_sub_ne1⟩ :=
    (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0}
      so3_not_simplyConnectedSpace_and_guard_refusal.1 sun2ToSO3Group hpG.1 hpG.2.1).1
  let z : SUNGroup 2 := z_sub.1
  have hz_ne1 : z ≠ 1 := fun h1 ↦ hz_sub_ne1 (Subtype.ext h1)
  have hz_ker : sun2ToSO3Group z = 1 := z_sub.2
  have hlaws := faithful_wilsonPlaq_laws F₂
  have hz_lt2 : F₂.wilsonPlaq z < 2 := by
    have hle : F₂.wilsonPlaq z ≤ (2 : ℕ) := le_of_abs_le (hlaws.2.2.2.2.2.1 z)
    have hlt : F₂.wilsonPlaq z < (2 : ℕ) :=
      lt_of_le_of_ne hle fun heq ↦ hz_ne1 ((hlaws.2.2.2.2.2.2.2 z).mp heq)
    simpa only [Nat.cast_ofNat] using hlt
  have hq_z_ne : singlePlaqQuarticDefect F₂ L₃ sun2ToSO3Group 1 z ≠ 0 := by
    unfold singlePlaqQuarticDefect
    have hz1 : sun2ToSO3Group z = 1 := hz_ker
    have hw3 : L₃.carrier.wilsonPlaq 1 = (L₃.repDim : ℝ) :=
      Aperanton.Peristrophe.wilsonPlaq_one L₃.carrier
    have hd3_ne : (L₃.repDim : ℝ) ≠ 0 := by change (3 : ℝ) ≠ 0; norm_num
    rw [hz1, hw3, div_self hd3_ne, sub_self, mul_zero, zero_sub, Nat.cast_ofNat,
      inv_one, one_pow, neg_mul_neg, one_mul]
    have hamp_pos := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F₂ L₃).1
    have hcR_pos := F₂.hc_R_pos
    have hdef_pos : 0 < 1 - F₂.wilsonPlaq z / (2 : ℝ) := by linarith only [hz_lt2]
    exact (mul_pos hamp_pos (mul_pos (inv_pos.mpr hcR_pos) hdef_pos)).ne'
  have hq_1_eq : singlePlaqQuarticDefect F₂ L₃ sun2ToSO3Group 1 1 = 0 := by
    unfold singlePlaqQuarticDefect
    have hw3 : L₃.carrier.wilsonPlaq 1 = (L₃.repDim : ℝ) :=
      Aperanton.Peristrophe.wilsonPlaq_one L₃.carrier
    have hd3_ne : (L₃.repDim : ℝ) ≠ 0 := by change (3 : ℝ) ≠ 0; norm_num
    rw [map_one, hw3, div_self hd3_ne, hlaws.2.2.2.2.1, Nat.cast_ofNat,
      div_self (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  let q_obs : (Link4D (cube4 4) → SUNGroup 2) → ℝ := fun U ↦
    singlePlaqQuarticDefect F₂ L₃ sun2ToSO3Group 1 (plaquetteHolonomy4D U (originPlaq4D 4))
  have hq_cont : Continuous q_obs := by
    dsimp only [q_obs]; unfold singlePlaqQuarticDefect
    have hsP_c := L₃.carrier.continuous_wilsonPlaq.comp hpG.1
    exact continuous_const.mul
      ((continuous_const.mul (continuous_const.sub
        ((hsP_c.comp (continuous_plaquetteHolonomy4D (SUNGroup 2) _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hlaws.2.1.comp (continuous_plaquetteHolonomy4D (SUNGroup 2) _)).div_const _)))))
  let U_one : Link4D (cube4 4) → SUNGroup 2 := fun _ ↦ 1
  let e₀ : Link4D (cube4 4) := (0, 0)
  let U_z : Link4D (cube4 4) → SUNGroup 2 := fun e ↦ if e = e₀ then z else 1
  have hhol_one : plaquetteHolonomy4D U_one (originPlaq4D 4) = 1 := by
    unfold plaquetteHolonomy4D U_one; simp
  have hhol_z : plaquetteHolonomy4D U_z (originPlaq4D 4) = z := by
    unfold plaquetteHolonomy4D originPlaq4D U_z e₀
    dsimp only
    have h1 : ((shiftSite4D (0 : Site4D (cube4 4)) 0, (1 : Fin 4)) : Link4D (cube4 4)) ≠ (0, 0) :=
      fun h ↦ absurd (congrArg Prod.snd h) (by decide)
    have h2 : ((shiftSite4D (0 : Site4D (cube4 4)) 1, (0 : Fin 4)) : Link4D (cube4 4)) ≠
        (0, 0) := by
      intro h
      have hs := congrArg (fun p : Link4D (cube4 4) ↦ p.1 1) h
      dsimp only [shiftSite4D] at hs
      revert hs; decide
    have h3 : (((0 : Site4D (cube4 4)), (1 : Fin 4)) : Link4D (cube4 4)) ≠ (0, 0) :=
      fun h ↦ absurd (congrArg Prod.snd h) (by decide)
    simp only [↓reduceIte, h1, h2, h3, mul_one, inv_one]
  set m_q : ℝ := ymExpect4D (SUNGroup 2) F₂.wilsonPlaq 1 (cube4 4) q_obs
  have hex_pos : ∃ U₀ : Link4D (cube4 4) → SUNGroup 2, 0 < (q_obs U₀ - m_q) ^ 2 := by
    by_cases hm0 : m_q = 0
    · refine ⟨U_z, sq_pos_of_ne_zero ?_⟩
      rw [hm0, sub_zero]; dsimp only [q_obs]; rwa [hhol_z]
    · refine ⟨U_one, sq_pos_of_ne_zero ?_⟩
      dsimp only [q_obs]; rw [hhol_one, hq_1_eq, zero_sub, neg_ne_zero]; exact hm0
  obtain ⟨U₀, hU₀_pos⟩ := hex_pos
  let g_int : (Link4D (cube4 4) → SUNGroup 2) → ℝ := fun U ↦
    wilsonBoltzmann4D F₂.wilsonPlaq 1 U * (q_obs U - m_q) ^ 2
  have hg_cont : Continuous g_int :=
    (continuous_wilsonBoltzmann4D (SUNGroup 2) (N := cube4 4) hlaws.2.1 1).mul
      ((hq_cont.sub continuous_const).pow 2)
  have hg_pos : 0 < g_int U₀ := mul_pos (Real.exp_pos _) hU₀_pos
  set c_half : ℝ := g_int U₀ / 2
  have hc_pos : 0 < c_half := half_pos hg_pos
  have hopen : IsOpen {U : Link4D (cube4 4) → SUNGroup 2 | c_half < g_int U} :=
    isOpen_lt continuous_const hg_cont
  have hmem0 : U₀ ∈ {U : Link4D (cube4 4) → SUNGroup 2 | c_half < g_int U} :=
    half_lt_self hg_pos
  have hnhds : {U : Link4D (cube4 4) → SUNGroup 2 | c_half < g_int U} ∈ 𝓝 U₀ :=
    hopen.mem_nhds hmem0
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨_t_set, ht_mem, hnhds_all, hpi_sub⟩ := hnhds
  have hex_open : ∀ e : Link4D (cube4 4),
      ∃ V : Set (SUNGroup 2), V ⊆ ht_mem e ∧ IsOpen V ∧ U₀ e ∈ V :=
    fun e ↦ mem_nhds_iff.mp (hnhds_all e)
  let V_e : Link4D (cube4 4) → Set (SUNGroup 2) := fun e ↦ Classical.choose (hex_open e)
  have hV_spec : ∀ e, V_e e ⊆ ht_mem e ∧ IsOpen (V_e e) ∧ U₀ e ∈ V_e e :=
    fun e ↦ Classical.choose_spec (hex_open e)
  let B_box : Set (Link4D (cube4 4) → SUNGroup 2) := Set.univ.pi V_e
  have hB_meas : MeasurableSet B_box :=
    MeasurableSet.univ_pi fun e ↦ (hV_spec e).2.1.measurableSet
  have hB_sub : B_box ⊆ {U | c_half < g_int U} := fun U hU ↦
    hpi_sub fun e _ ↦ (hV_spec e).1 (hU e (Set.mem_univ e))
  have hB_pos : 0 < ((linkHaar4D (SUNGroup 2) (cube4 4)) B_box).toReal := by
    unfold linkHaar4D B_box
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun e _ ↦ ?_
    exact ENNReal.toReal_pos
      ((hV_spec e).2.1.measure_pos (probHaar (SUNGroup 2)) ⟨U₀ e, (hV_spec e).2.2⟩).ne'
      (measure_ne_top _ _)
  have hint_g : Integrable g_int (linkHaar4D (SUNGroup 2) (cube4 4)) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (B_box.indicator fun _ ↦ c_half)
      (linkHaar4D (SUNGroup 2) (cube4 4)) :=
    (integrable_const c_half).indicator hB_meas
  have hint_pos : 0 < ∫ U, g_int U ∂(linkHaar4D (SUNGroup 2) (cube4 4)) := by
    have hle := integral_mono hint_ind hint_g fun U ↦ by
      by_cases hU : U ∈ B_box
      · rw [Set.indicator_of_mem hU]; exact (hB_sub hU).le
      · rw [Set.indicator_of_notMem hU]
        exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    rw [integral_indicator_const _ hB_meas, smul_eq_mul, measureReal_def] at hle
    exact lt_of_lt_of_le (mul_pos hB_pos hc_pos) hle
  have hvar_pos : 0 < plaqQuarticDefectVar F₂ L₃ sun2ToSO3Group 1 4 1 :=
    div_pos hint_pos (wilsonPartition4D_pos (SUNGroup 2) hlaws.2.1 1 (cube4 4))
  exact ⟨zero_le_one, hrhs, hvar_pos, fun C_var hle ↦ by rw [hrhs C_var] at hle; linarith⟩

/-- **K3 (Compiled Countermodel to `Forged1` + Two-Loop Coincident Rate Divergence):**
    1. At the constant sequence `β_m m = 1` (`∀ m : ℕ, 0 ≤ (1 : ℝ)`, satisfying `Forged1`'s
       weakened hypothesis), on `SU(2) → SO(3)` (`M_m m = 4 = 2 * 2`, `a = 1`),
       `plaqQuarticDefectVar` is a strictly positive constant and does NOT tend to `0`, refuting
       `Forged1`!
    2. Along exponentially shrinking `twoLoopSpacing 1 1 m = 2 ^ (-m)` and `β_m m = (m : ℝ) + 3`,
       `|twoLoopSpacing 1 1 m|⁻¹ ^ 8 * (Real.log ((m : ℝ) + 3)) ^ 4 / ((m : ℝ) + 3) ^ 4`
       diverges to `+∞`. -/
theorem k3_forged1_countermodel_const_beta_and_twoLoop_divergence :
    ((∀ _m : ℕ, (0 : ℝ) ≤ 1) ∧
      ¬ Tendsto (fun _m : ℕ ↦ plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 4 1) atTop (𝓝 0)) ∧
    Tendsto (fun m : ℕ ↦
        |twoLoopSpacing 1 1 m|⁻¹ ^ 8 * (Real.log ((m : ℝ) + 3)) ^ 4 / ((m : ℝ) + 3) ^ 4)
      atTop atTop ∧
    ¬ Tendsto (fun m : ℕ ↦
        |twoLoopSpacing 1 1 m|⁻¹ ^ 8 * (Real.log ((m : ℝ) + 3)) ^ 4 / ((m : ℝ) + 3) ^ 4)
      atTop (𝓝 0) := by
  have hpos := k6_forged4_countermodel_beta_one_rhs_zero_defect_pos.2.2.1
  have hnot_const : ¬ Tendsto (fun _m : ℕ ↦
      plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 4 1) atTop (𝓝 0) := fun h0 ↦ by
    have heq : plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group 1 4 1 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds h0
    linarith
  have htop : Tendsto (fun m : ℕ ↦
      |twoLoopSpacing 1 1 m|⁻¹ ^ 8 * (Real.log ((m : ℝ) + 3)) ^ 4 / ((m : ℝ) + 3) ^ 4)
      atTop atTop := by
    have hlog_ge1 : ∀ m : ℕ, 1 ≤ (Real.log ((m : ℝ) + 3)) ^ 4 := fun m ↦ by
      have he_le3 : Real.exp 1 ≤ (m : ℝ) + 3 := by
        have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hlg1 : 1 ≤ Real.log ((m : ℝ) + 3) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) he_le3
      exact one_le_pow₀ hlg1
    have hpoly : ∀ m : ℕ, 2 ≤ m →
        ((m : ℝ) + 1) * ((m : ℝ) + 3) ^ 4 ≤ (256 : ℝ) ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k _hk ih =>
          push_cast
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith only [hk0]
          have h2 : (k : ℝ) + 1 + 3 ≤ 2 * ((k : ℝ) + 3) := by linarith only [hk0]
          have h2_pow : ((k : ℝ) + 1 + 3) ^ 4 ≤ (2 * ((k : ℝ) + 3)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h2 4
          have hprod : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 3) ^ 4 ≤
              (2 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 3)) ^ 4 :=
            mul_le_mul h1 h2_pow (by positivity) (by positivity)
          have hring : (2 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 3)) ^ 4 =
              32 * (((k : ℝ) + 1) * ((k : ℝ) + 3) ^ 4) := by ring
          have h32 : 32 * (((k : ℝ) + 1) * ((k : ℝ) + 3) ^ 4) ≤
              256 * (((k : ℝ) + 1) * ((k : ℝ) + 3) ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          have h256_ih : 256 * (((k : ℝ) + 1) * ((k : ℝ) + 3) ^ 4) ≤ 256 * (256 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          have hpow : (256 : ℝ) ^ (k + 1) = 256 * (256 : ℝ) ^ k := by ring
          rw [hpow]
          exact hprod.trans (hring.le.trans (h32.trans h256_ih))
    refine Filter.tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
        Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop)
    filter_upwards [eventually_ge_atTop 2] with m hm2
    have ha_eq : |twoLoopSpacing 1 1 m|⁻¹ ^ 8 = (256 : ℝ) ^ m := by
      have ht : twoLoopSpacing 1 1 m = ((2 : ℝ) ^ m)⁻¹ := by
        unfold twoLoopSpacing dyadicConfBase
        rw [Nat.mul_one, Nat.cast_pow, Nat.cast_ofNat, one_div]
      have hp : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num : (0 : ℝ) < 2) m
      rw [ht, abs_inv, abs_of_pos hp, inv_inv, ← pow_mul, mul_comm m 8, pow_mul]
      norm_num
    rw [ha_eq]
    have hden_pos : 0 < ((m : ℝ) + 3) ^ 4 := by positivity
    rw [le_div_iff₀ hden_pos]
    calc ((m : ℝ) + 1) * ((m : ℝ) + 3) ^ 4
        ≤ (256 : ℝ) ^ m * 1 := by linarith [hpoly m hm2]
      _ ≤ (256 : ℝ) ^ m * (Real.log ((m : ℝ) + 3)) ^ 4 :=
          mul_le_mul_of_nonneg_left (hlog_ge1 m) (by positivity)
  refine ⟨⟨fun _ ↦ zero_le_one, hnot_const⟩, htop, fun h0 ↦ ?_⟩
  have h1 := htop.eventually_ge_atTop 1
  have h2 := h0.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  linarith

/-- **K4 (Compiled Countermodel to `Forged2`):**
    At `t = 1 ≤ 1` on `Spin(8)` (`Spin4kGroup 2`), untamed `duhamelBridgePlaq` fails to peak
    uniquely at `1`: there exists `z_minus ≠ 1` with `duhamelBridgePlaq ... 1 z_minus =
    duhamelBridgePlaq ... 1 1`. -/
theorem k4_forged2_countermodel_spin8_tOne_degeneracy :
    (1 : ℝ) ≤ 1 ∧
    ∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧
      duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq 2 1 1 z_minus =
      duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq 2 1 1 1 := by
  obtain ⟨z_m, hne, heq⟩ := spin8_collarOnly_and_tOne_sharpness_weld.2.2.2.2.1
  exact ⟨le_rfl, z_m, hne, heq 2 1⟩

/-- **K5 (Compiled Countermodel to `Forged3`):**
    On `SU(2) → SO(3)`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`. -/
theorem k5_forged3_countermodel_su2_so3_shift_ne_zero :
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ≠ 0 := by
  have hsh := su2_so3_collarOnly_and_clayComplete4D_weld.2.2.2.1
  exact ⟨hsh, by rw [hsh]; norm_num⟩

/-- **K7:** Concrete `spqvCutRadius` exteriority & stretched-exponential checks (`spqvCutRadius 10
    0 = 32`, `d / 2 + 2 ≤ spqvCutRadius m d`) together with `all20_collarOnly_layer3A_master_weld`
    instantiated on `E₆^{ad}` (`CompactSimpleGaugeFamily.e6Ad`, `pi1Order = 3`). -/
theorem k7_spqvCutRadius_and_e6Ad_quotient_faithful_weld :
    spqvCutRadius 10 0 = 32 ∧
    (∀ m d : ℕ, d / 2 + 2 ≤ spqvCutRadius m d ∧ 2 ^ (m / 2) ≤ spqvCutRadius m d) ∧
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F),
      L_F.quotientDatum = CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum ∧
      ¬ SimplyConnectedSpace G_F ∧
      Function.Injective L_F.carrier.rep.ρ := by
  refine ⟨by unfold spqvCutRadius; decide,
    fun m d ↦ ⟨le_max_left _ _, le_max_right _ _⟩, ?_⟩
  rcases all20_collarOnly_layer3A_master_weld .e6Ad with
    ⟨hcyc, _⟩ | ⟨_, _, hsp, _⟩ | ⟨_, hex⟩
  · cases hcyc
  · cases hsp
  · obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hq, hnot_sc, hfaith, _, _⟩ := hex
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hq, hnot_sc, hfaith⟩

end

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms k1_su3_quarticVar_and_badTail_unconditional
#print axioms k2_su2_so3_faithful_and_ceiling_check
#print axioms k3_forged1_countermodel_const_beta_and_twoLoop_divergence
#print axioms k4_forged2_countermodel_spin8_tOne_degeneracy
#print axioms k5_forged3_countermodel_su2_so3_shift_ne_zero
#print axioms k6_forged4_countermodel_beta_one_rhs_zero_defect_pos
#print axioms k7_spqvCutRadius_and_e6Ad_quotient_faithful_weld

end Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4DProbe
