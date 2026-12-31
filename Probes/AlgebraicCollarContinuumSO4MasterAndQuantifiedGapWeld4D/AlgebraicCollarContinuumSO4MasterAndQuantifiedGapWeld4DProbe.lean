/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D

/-!
# Positive KAT & Axiom Probe for `AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.AlgebraicCollarQuantifiedGapProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D

noncomputable section

/-- **K1:** Certified rational bracket `0.162 < log(20/17) < 0.163` and explicit `SU(2)`
    dimensional-transmutation ratio at `ℓ_conf = 1, M₀ = 1, β_cross = 2`. -/
theorem kat1_log_bracket_and_su2_ratio :
    (81 / 500 : ℝ) < Real.log (20 / 17) ∧
    Real.log (20 / 17) < 163 / 1000 ∧
    oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) ∧
    (81 / 500 : ℝ) * Real.exp (12 * Real.pi ^ 2 / 11) <
      (Real.log (20 / 17) / 1) /
        transmutedLambdaYM SU2Group su2IsCompactConnectedSimpleLieGroup 1 1 2 ∧
    (Real.log (20 / 17) / 1) /
        transmutedLambdaYM SU2Group su2IsCompactConnectedSimpleLieGroup 1 1 2 <
      (163 / 1000 : ℝ) * Real.exp (12 * Real.pi ^ 2 / 11) := by
  have hb := log_20_div_17_certified_bounds
  have hr := su2_oneLoopBetaSlope_and_massGap_ratio one_pos Nat.one_pos 2
  dsimp only at hr
  have h12 : 6 * Real.pi ^ 2 * 2 / 11 = 12 * Real.pi ^ 2 / 11 := by ring
  have hc1 : (81 / (500 * ((1 : ℕ) : ℝ))) = (81 / 500 : ℝ) := by norm_num
  have hc2 : (163 / (1000 * ((1 : ℕ) : ℝ))) = (163 / 1000 : ℝ) := by norm_num
  rw [h12, hc1, hc2] at hr
  exact ⟨hb.1, hb.2, hr.1, hr.2.2.1, hr.2.2.2⟩

/-- **K2:** Concrete two-sided UV foil at `c_0 = 1, m_CT = 1 / 10, C_CT = 100`. -/
theorem kat2_uv_algebraic_vs_exp_foil :
    (∀ R n : ℕ,
      (1 * (R : ℝ)⁻¹ ^ 4) ^ n ≤
        1 * (1 * (R : ℝ)⁻¹ ^ 4) ^ n * (Nat.factorial n : ℝ) ^ (1 : ℕ)) ∧
    ¬ ∀ᶠ R : ℕ in atTop,
      1 * (R : ℝ)⁻¹ ^ 4 ≤ 100 * Real.exp (-((1 / 10 : ℝ) * ((R : ℝ) + 2))) := by
  have hf := algebraic_inv_pow4_satisfies_weibull_moments_not_exp_mCT one_pos
  exact ⟨hf.1, hf.2 (by norm_num) 100⟩

/-- **K3:** Uniform defect step `swapDefect4D ... (lastColdOf + δ) ≤ 1 / 75` + `SAF4a` +
    `AlgebraicCollarLayer3BAtLatticeLimitHyp` yields `∃ Q : ClayCompleteCorrelatorYangMills4D G L,
    0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM`. -/
theorem kat3_defectStep_algebraicCollar_yields_pos_gap_and_scale
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ}, 0 < M →
        ∀ {δ : ℝ}, 0 < δ →
        (∀ k : ℕ, swapDefect4D G L.carrier.wilsonPlaq
          (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          AlgebraicCollarLayer3BAtLatticeLimitHyp L
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        ∃ Q : ClayCompleteCorrelatorYangMills4D G L,
          0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_defectStep_farGeometry_twoLoop_and_algebraicCollar_layer3B L hfaith
  refine ⟨A_G, hAG,
    fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {M} hM {δ} hδ hall hfg h3B ↦ ?_⟩
  obtain ⟨Q⟩ := h F_faith hℓ hM
    (fun {B} _ ↦ ⟨δ, hδ, Filter.Frequently.of_forall fun k ↦ Or.inr (hall k)⟩) hfg h3B
  exact ⟨Q, Q.hΔ_pos, Q.jw2_asymptotic_freedom.hΛ_YM_pos⟩


end

end Aperanton.AlgebraicCollarQuantifiedGapProbe
