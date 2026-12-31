/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D

/-!
# Positive KAT & Axiom Probe for `LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.LowEntropyWeibullCollarProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D

noncomputable section

/-- **K1:** Factorial sub-Weibull checks at `(L, n) = (2, 3)` (`720 ≤ 2304`) and `L = 1`. -/
theorem kat1_factorial_weibull :
    (2 * 3).factorial ≤ (2 ^ 2) ^ 3 * (Nat.factorial 3) ^ 2 ∧
    ∀ n : ℕ, (1 * n).factorial ≤ (1 ^ 1) ^ n * (Nat.factorial n) ^ 1 := by
  exact ⟨mul_factorial_le_pow_mul_factorial_pow 2 3,
    fun n ↦ mul_factorial_le_pow_mul_factorial_pow 1 n⟩

/-- **K2:** Concrete two-sided constant-magnetic-field foil at `c_B = 1, θ₀ = 1/2, β = 4`. -/
theorem kat2_const_magField_foil :
    ¬ (∀ᶠ R : ℕ in atTop, (1 : ℝ) * (1 / 2 : ℝ) ^ 2 ≤ 100 * ((R : ℝ)⁻¹) ^ 4) ∧
    (∀ R : ℕ, 1 ≤ R →
      (1 : ℝ) * (1 / 2 : ℝ) ^ 2 ≤
        (2 * 1 / 4 : ℝ) * ((R : ℝ)⁻¹) ^ 4 *
          (1 + (4 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * (R : ℝ) ^ 4)) := by
  have hf := const_magField_violates_pointwise_satisfies_kl_collar_foil
    (c_B := 1) (θ₀ := 1 / 2) (β := 4) one_pos (by norm_num) (by norm_num)
  exact ⟨hf.1 100, hf.2⟩

/-- **K3:** `SU(2)` specialization above `241 / 2000` with Riccati-free low-entropy collar &
    algebraic-collar Layer 3B yields `∃ Q : ClayCompleteCorrelatorYangMills4D SU2Group ...,
    0 < Q.Δ ∧ 0 < Q.jw2_asymptotic_freedom.Λ_YM`. -/
theorem kat3_su2_riccatiFree_lowEntropy_weld :
    ∃ S₀ : ℕ, 0 < S₀ ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {c : ℝ}, 0 < c →
        ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241 / 2000) S₀ c →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          RiccatiFreeLowEntropyLayer2AHyp su2IsCompactConnectedSimpleLieGroup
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
    su2_clayCompleteCorrelator_of_coldPointRates_lowEntropyCollar_and_algebraicCollar_layer3B
  refine ⟨S₀, hS₀, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {c} hc hrates h2A h3B ↦ ?_⟩
  obtain ⟨Q⟩ := h F_faith hℓ hc hrates h2A h3B
  exact ⟨Q, Q.hΔ_pos, Q.jw2_asymptotic_freedom.hΛ_YM_pos⟩


end

end Aperanton.LowEntropyWeibullCollarProbe
