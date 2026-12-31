/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

set_option autoImplicit false

namespace Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Probe

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

theorem probe_slrp1_sideAfter_pureCubeCumulant
    (hpure : KlinePureDiameter2SymanzikCumulantSideAfterHyp
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl))) :
    KlineLocalCubeVarianceAndPeierlsSideAfterHyp
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)) ∧
    KlineCoarseSymanzikKPMatchSideAfterHyp
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)) ∧
    UnboundedCold
      (swapDefect4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3) (sunFundRep 3)) :=
  (unboundedCold_of_smallFieldCubeCumulant_sideAfter
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl))).2.2 hpure

theorem probe_slrp2_oneLoop_selfResetting_unb
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    (H : OneLoopSelfResettingStepHyp (SUNGroup 3) L) :
    Nonempty (SelfResettingStepUNBSystem (SUNGroup 3) L) ∧
    UnboundedCold (swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq) :=
  selfResettingSystem_and_unboundedCold_of_oneLoopStep.2.1 (SUNGroup 3) L H

theorem probe_slrp3_postBulk_stride5_clayComplete
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hpost : PostBulkWindowAndHighBetaStride5Hyp F_sc M₀ β_sc₀ δβ_sc)
    (hlayer2A : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (Δβ_1loop : ℝ)
    (h3A : CoverLayer3ATransferCleanHyp F_sc L ℓ_conf Δβ_1loop)
    (h3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have h := hcold_and_clayComplete_of_postBulkWindow_and_highBetaStride5.2.2.2
    L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_lo hδ_zero hpost
  exact ⟨h.1, h.2.1, h.2.2 hlayer2A Δβ_1loop h3A h3B⟩

theorem probe_slrp4_su2_su3_so3_and_betaZero_foil :
    1 / 2 ≤ ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 0 (boxFull4D 2)
      ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) 2
        {(0, plane01_4D)}).indicator fun _ ↦ (1 : ℝ)) ∧
    so3AdjointPlaq su2CenterNegOne = 3 ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have h := slrp_su2_su3_so3_peierls_reset_and_foils
  exact ⟨h.2.2.2.2.1.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-! ## Unbent Counterparts (`§9BY.3`) of Controls `Forged1`–`Forged4` -/

theorem unbent_forged1
    (β : ℝ) (hβ : slrpPeierlsBetaMin 2 2 4 ≤ β) :
    (4 : ℝ) ^ (1 : ℕ) *
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxFull4D 2)
        ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) 2
          {(0, plane01_4D)}).indicator fun _ ↦ (1 : ℝ)) ≤
      Real.exp (-((2 / 48) * β * ((1 : ℕ) : ℝ))) :=
  peierls_plaqAnimal_and_summedCluster_exp_le_evenBox.2.1
    (sunFaithfulGaugeCarrier 2 le_rfl) (fun _ ↦ 2) (fun μ ↦ by fin_cases μ <;> rfl)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 4) hβ
    {(0, plane01_4D)} (Finset.card_singleton _).ge

theorem unbent_forged2
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    {M₀ b_step : ℕ} {β_floor β_reset Δ C_stride : ℝ}
    (hM₀ : 0 < M₀) (hb : 1 ≤ b_step) (hΔ : 0 < Δ) (hCs : 0 ≤ C_stride)
    (hbase : ∀ (γ : ℝ), β_floor ≤ γ →
      γ ≤ max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride)) →
      swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → max 1 β_reset ≤ β_f →
      ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_f (b_step * N) ≤
          swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_c N + C_stride / β_f) :
    UnboundedCold (swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq) :=
  (selfResettingSystem_and_unboundedCold_of_oneLoopStep.1
    (SUNGroup 3) L (M₀ := M₀) (b_step := b_step) (β_floor := β_floor) (β_reset := β_reset)
    (Δ := Δ) (C_stride := C_stride) hM₀ hb hΔ hCs hbase hstep).2

theorem unbent_forged3
    {β_hi C_rect C_sym C_0 ε₀ K_anim : ℝ}
    (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect) (hCsym : 0 ≤ C_sym) (hC0 : 0 ≤ C_0)
    (hε₀ : 0 < ε₀) (hK : 1 ≤ K_anim)
    (halpha : 18 * ((2 : ℕ) : ℝ) * β_hi + 90 * ((2 : ℕ) : ℝ) * C_rect ≤ 1 / 4)
    (hstep : ∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide (C_0 + 1) (cskpCombRho C_0 (ε₀ / 48)) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (r_sym : (PatchLinkIdx 2 → SUNGroup 2) → ℝ)
        (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
          |w_peierls k P| ≤ C_0 * K_anim ^ k *
            (carrierRateConst 2 * β ^ (2 * 2 * 16) * Real.exp (-(β * ε₀))) ^ ((k + 23) / 24)) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 2,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 2)
              (sunFaithfulGaugeCarrier 2 le_rfl).rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D 2 L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep)
                β_eff V_h +
              c_rect * symanzikRectAction4D
                (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → SUNGroup 2,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 2)
              (sunFaithfulGaugeCarrier 2 le_rfl).rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D 2 L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep)
                β_eff V_f +
              c_rect * symanzikRectAction4D
                (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_f x))| ≤ η_f)) :
    UnboundedCold (swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq) :=
  ((unboundedCold_of_smallFieldCubeCumulant_sideAfter (sunFaithfulGaugeCarrier 2 le_rfl)).1
    (β_hi := β_hi) (C_rect := C_rect) (C_sym := C_sym) (C_0 := C_0) (ε₀ := ε₀)
    (K_anim := K_anim) hβ_hi hCr hCsym hC0 hε₀ hK halpha hstep).2.2.1

theorem unbent_forged4
    {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m)
    (hδ_zero : Tendsto δβ_sc atTop (𝓝 0))
    (m_reset : ℕ) {β_reset C_stride : ℝ}
    (hCs : 0 ≤ C_stride) (hβr1 : 1 ≤ β_reset) (h720 : (720 / 7) * C_stride ≤ β_reset)
    (hbase : ∀ m : ℕ, m < m_reset + 5 →
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (htail : ∀ q : ℕ, m_reset ≤ q →
      β_reset ≤ faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc q ∧
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc (q + 5))
          (2 * dyadicConfBase M₀ q) ≤
        swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc q)
          (dyadicConfBase M₀ q) +
            C_stride /
              faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc q) :
    (∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq) :=
  hcold_and_clayComplete_of_postBulkWindow_and_highBetaStride5.2.2.1
    (sunFaithfulGaugeCarrier 2 le_rfl) (M₀ := M₀) (β_sc₀ := β_sc₀) hβ_sc₀
    (δβ_sc := δβ_sc) hδ_lo hδ_zero m_reset (β_reset := β_reset) (C_stride := C_stride)
    hCs hβr1 h720 hbase htail

end Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Probe
