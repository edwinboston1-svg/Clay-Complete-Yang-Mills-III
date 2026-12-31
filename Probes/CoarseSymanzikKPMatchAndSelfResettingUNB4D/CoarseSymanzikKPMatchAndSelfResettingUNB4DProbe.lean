/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

set_option autoImplicit false

namespace Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Probe

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

theorem probe_cskp1_sideAfter_unb
    (hloc : KlineLocalCubeVarianceAndPeierlsSideAfterHyp
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl))) :
    KlineCoarseSymanzikKPMatchSideAfterHyp
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)) ∧
    UnboundedCold
      (swapDefect4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3) (sunFundRep 3)) :=
  (klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl))).2 hloc

theorem probe_cskp2_selfResetting_unb
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    (S : SelfResettingStepUNBSystem (SUNGroup 3) L) :
    UnboundedCold (swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq) :=
  ((unboundedCold_of_selfResettingStep_without_summability (SUNGroup 3) L).2 S).2.2

theorem probe_cskp3_stride5_clayComplete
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
    (hstride5 : TwoLoopStride5SelfResettingColdHyp F_sc M₀ β_sc₀ δβ_sc)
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
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  grounded_and_clayComplete_of_localCubePeierls_or_selfResetting.2.2
    L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_lo hδ_zero hstride5 hlayer2A Δβ_1loop h3A h3B

theorem probe_cskp4_su2_su3_anchor :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (103 + ((j : ℝ) + 1) * 1))
      atTop atTop ∧
    ¬ SimplyConnectedSpace (SONGroup 3) :=
  ⟨cskp_su2_su3_duhamel_selfResetting_and_harmonic_anchor.2.2.2.2.1,
    cskp_su2_su3_duhamel_selfResetting_and_harmonic_anchor.2.2.2.2.2.2⟩

/-! ## Unbent Counterparts (`§9BY.3`) of Controls `Forged1`–`Forged4` -/

theorem unbent_forged1
    {L_c : ℕ} [NeZero L_c]
    {β c_rect c₀ ε_per B_wh B_wf : ℝ} (hβ : 0 ≤ β)
    {K_half : (Link4D (boxHalf4D L_c) → SUNGroup 2) → ℝ}
    {K_full : (Link4D (boxFull4D L_c) → SUNGroup 2) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full)
    (hKh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → SUNGroup 2),
      K_half (shiftConfig v V) = K_half V)
    (hKf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → SUNGroup 2),
      K_full (shiftConfig v V) = K_full V)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → SUNGroup 2) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → SUNGroup 2) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → SUNGroup 2) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → SUNGroup 2) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V, symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_half V =
      (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V, symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_full V =
      (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → SUNGroup 2),
      r_h (x + v) (shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → SUNGroup 2),
      r_f (x + v) (shiftConfig v V) = r_f x V)
    (hper : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |tiltedExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β
          (symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_half) t (r_h 0) -
        tiltedExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β
          (symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_full) t (r_f 0)| ≤
        ε_per)
    (hwh_bd : ∀ V, |R_wind_h V| ≤ B_wh)
    (hwf_bd : ∀ V, |R_wind_f V| ≤ B_wf) :
    |dressedSwapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β c_rect L_c
        K_half K_full -
      swapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β L_c| ≤
      16 * (L_c : ℝ) ^ 4 * ε_per + 2 * B_wh + B_wf :=
  cskp_duhamel_singleCube_translation_cancel (SUNGroup 2) (L_c := L_c)
    (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
    (β := β) (c_rect := c_rect) (c₀ := c₀) (ε_per := ε_per) (B_wh := B_wh) (B_wf := B_wf)
    hβ hKh hKf hKh_inv hKf_inv
    r_h r_f R_wind_h R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont
    hRh_decomp hRf_decomp hrh_cov hrf_cov hper hwh_bd hwf_bd

theorem unbent_forged2
    {β_hi C_rect C_sym C_kp c_KP : ℝ}
    (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect) (hCsym : 0 ≤ C_sym) (hCkp : 0 ≤ C_kp)
    (hc_KP : 0 < c_KP)
    (halpha_wc : 18 * ((3 : ℕ) : ℝ) * β_hi + 90 * ((3 : ℕ) : ℝ) * C_rect ≤ 1 / 4)
    (hstep : ∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide (C_kp + 1) (cskpCombRho C_kp c_KP) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (r_sym : (PatchLinkIdx 2 → SUNGroup 3) → ℝ)
        (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
          |w_peierls k P| ≤ C_kp * Real.exp (-(c_KP * β * (k : ℝ)))) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 3,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3)
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D 3 L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → SUNGroup 3,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3)
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D 3 L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_f x))| ≤ η_f)) :
    UnboundedCold
      (swapDefect4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).wilsonPlaq) :=
  ((klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl))).1
    (β_hi := β_hi) (C_rect := C_rect) (C_sym := C_sym) (C_kp := C_kp) (c_KP := c_KP)
    hβ_hi hCr hCsym hCkp hc_KP halpha_wc hstep).2.1

theorem unbent_forged3
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    {M₀ b_step : ℕ} {β_floor β_IR Δ : ℝ}
    (hM₀ : 0 < M₀) (hb : 1 ≤ b_step) (hΔ : 0 < Δ) (hgap : β_floor + 2 * Δ ≤ β_IR)
    (hbase : ∀ (γ : ℝ), β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hreset : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_f (b_step * N) ≤
          swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_c N + 7 / 720) :
    UnboundedCold (swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq) :=
  (unboundedCold_of_selfResettingStep_without_summability (SUNGroup 3) L).1
    (M₀ := M₀) (b_step := b_step) (β_floor := β_floor) (β_IR := β_IR) (Δ := Δ)
    hM₀ hb hΔ hgap hbase hreset

theorem unbent_forged4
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
    (hbase5 : ∀ m : ℕ, m < 5 →
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hstep5 : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 5)) (2 * dyadicConfBase M₀ m) ≤
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) + 7 / 720)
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
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  grounded_and_clayComplete_of_localCubePeierls_or_selfResetting.2.1
    L_sc F_sc L π_G hπG_ker_fin (ℓ_conf := ℓ_conf) hℓ (M₀ := M₀) (β_sc₀ := β_sc₀) hβ_sc₀
    (δβ_sc := δβ_sc) hδ_lo hδ_zero hbase5 hstep5 hlayer2A Δβ_1loop h3A h3B

end Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Probe
