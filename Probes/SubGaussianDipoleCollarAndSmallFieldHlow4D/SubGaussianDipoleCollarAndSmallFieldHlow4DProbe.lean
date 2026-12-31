/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

/-!
# Positive KAT & Axiom Probe for `SubGaussianDipoleCollarAndSmallFieldHlow4D`
-/

set_option autoImplicit false

namespace Aperanton.SubGaussianDipoleCollarProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

noncomputable section

/-- **K1:** Trivial `Unit` space KAT of `SGDC2` at `X = 0, σ_sq = 1` (`exp 0 = 1 ≤ 2`). -/
theorem kat1_unit_hubbard_stratonovich :
    probGibbsExpect (Measure.dirac ()) (fun _ : Unit ↦ (1 : ℝ))
      ((Set.univ : Set Unit).indicator fun _ ↦
        Real.exp ((4 * (1 : ℝ))⁻¹ * (0 : ℝ) ^ 2)) ≤ 2 := by
  refine probGibbsExpect_exp_sq_le_two_of_linear_subGaussian
    (μ := Measure.dirac ()) continuous_const (fun _ ↦ one_pos)
    MeasurableSet.univ continuous_const one_pos fun t ↦ ?_
  have h1 : probGibbsExpect (Measure.dirac ()) (fun _ : Unit ↦ (1 : ℝ))
      ((Set.univ : Set Unit).indicator fun _ ↦ Real.exp (t * (0 : ℝ))) = 1 := by
    simp [probGibbsExpect, probGibbsZ]
  rw [h1]
  exact Real.one_le_exp (by positivity)

/-- **K2:** Concrete `d = 4` vs `d = 3` dipole scaling foil at `c_dip = 1, β = 4`. -/
theorem kat2_dipole_d4_vs_d3_foil :
    (∀ R : ℕ, 1 ≤ R →
      (4 * ((1 : ℝ) * (4 : ℝ)⁻¹ * ((R : ℝ)⁻¹) ^ 4))⁻¹ =
        ((4 : ℝ) / (4 * 1)) * (R : ℝ) ^ 4) ∧
    ¬ (∀ᶠ R : ℕ in atTop,
      (1 : ℝ) * (4 : ℝ)⁻¹ * ((R : ℝ)⁻¹) ^ 3 ≤ 100 * ((R : ℝ)⁻¹) ^ 4) := by
  have hf := dipole_d4_matches_R4_while_d3_diverges_foil (c_dip := 1) (β := 4)
    one_pos (by norm_num)
  exact ⟨hf.1, hf.2 100⟩

/-- **K3:** `SU(2)` specialization above `241 / 2000` with `SubGaussianDipoleCollarLayer2AHyp`. -/
theorem kat3_su2_subGaussianDipole_weld :
    ∃ S₀ : ℕ, 0 < S₀ ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {c : ℝ}, 0 < c →
        ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241 / 2000) S₀ c →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          SubGaussianDipoleCollarLayer2AHyp su2IsCompactConnectedSimpleLieGroup
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_rep_injective)
            ℓ_conf M₀ K
            (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          AlgebraicCollarLayer3BAtLatticeLimitHyp su2IsCompactConnectedSimpleLieGroup
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_rep_injective)
            F_faith hℓ M₀ K
            (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀)) →
        ∃ Q : ClayCompleteCorrelatorYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup,
          0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM := by
  obtain ⟨S₀, hS₀, h⟩ :=
    su2_clayCompleteCorrelator_of_coldPointRates_subGaussianDipole_and_algebraicCollar_layer3B
  refine ⟨S₀, hS₀, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {c} hc hrates hdip h3B ↦ ?_⟩
  obtain ⟨Q⟩ := h F_faith hℓ hc hrates hdip h3B
  exact ⟨Q, Q.hΔ_pos, Q.jw2_asymptotic_freedom.hΛ_YM_pos⟩


end

end Aperanton.SubGaussianDipoleCollarProbe
