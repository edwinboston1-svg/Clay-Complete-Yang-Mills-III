/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Sighted Probe for `Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`

Exercises `GSFD1`–`GSFD4` with non-trivial mathematical assertions:
1. Concrete `SU2Group` and `SU3Group` Gram-factorization probability normalization, exact
   zero-`1/λ_i` Rayleigh decomposition, `0 ≤ gramModeSpatialKL`, and `K = 0` vanishing (`GSFD4a`),
2. Tilted-Gibbs Donsker–Varadhan variational sharpness on `SU2Group` Haar measure and Bhanot–Creutz
   coexistence wing `< 1 / 75` vs volume-slope foil (`GSFD4b`),
3. Sub-Gaussian `σ * √(2 * D_KL)` transport and Young inequality (`GSFD2c`), and
4. `SU3Group` instantiation of the `CWCS1b` `(UNB)` weld (`GSFD3d`).
-/

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Probe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

theorem probe_su2_su3_gramFactorization_and_kl :
    (∃ i₃ : SliceMode (fun _ ↦ 2) 3 2,
      gramEig SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃ =
        gramTopEig SU3Group (fun _ ↦ 2) su3FundRep 1 2 ∧
      (∫ V : Link3D (fun _ ↦ 2) → SU3Group,
        gramModeDensity SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃ V
          ∂(sliceHaar3D SU3Group (fun _ ↦ 2))) = 1 ∧
      gramFactoredRayleigh SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃ /
        gramEig SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃ =
          gramModeSpatialMean SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃ +
            gramModeDegMean SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃ / 1 ∧
      0 ≤ gramModeSpatialKL SU3Group (fun _ ↦ 2) su3FundRep 1 2 i₃) ∧
    (∀ i₀ : SliceMode (fun _ ↦ 2) 3 0,
      gramFactoredRayleigh SU3Group (fun _ ↦ 2) su3FundRep 1 0 i₀ = 0) := by
  have h := su2_su3_gramFactorization_and_donsker_varadhan_checks
    (fun _ : Fin 3 ↦ 2) 2 (β := 1) zero_lt_one
  exact ⟨h.2.1, h.2.2⟩

theorem probe_dv_sharpness_and_bhanotCreutz_foil :
    (0 < (∫ g : SU2Group, Real.exp (2 * charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group)) ∧
      2 * (∫ g : SU2Group,
        charPlaq SU2Group su2FundRep g *
          tiltedGibbsDensity (probHaar SU2Group) (charPlaq SU2Group su2FundRep) 2 g
            ∂(probHaar SU2Group)) =
        densityKL (probHaar SU2Group)
          (tiltedGibbsDensity (probHaar SU2Group) (charPlaq SU2Group su2FundRep) 2)
          (fun _ ↦ 1) +
          Real.log (∫ g : SU2Group,
            Real.exp (2 * charPlaq SU2Group su2FundRep g) ∂(probHaar SU2Group))) ∧
    2 * Real.log (1 + (1 / 150 : ℝ)) - Real.log (1 + (1 / 150 : ℝ) ^ 2) < 1 / 75 := by
  have hf := twoPoint_donsker_varadhan_sharpness_and_bhanotCreutz_coexistence_foil
    (probHaar SU2Group) (continuous_charPlaq SU2Group su2FundRep) 2
    (e₀ := 1) (Δe := 1) zero_lt_one (L := 4) (M_sp := 4) (by decide) (by decide)
  exact ⟨hf.1, hf.2.1⟩

theorem probe_subgaussian_young_and_su3_cwcs_weld
    (hrates : ∀ (k : ℕ) [NeZero (2 ^ k * 2)] [NeZero (2 * (2 ^ k * 2))] (β : ℝ),
      lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * (2 * 2)) ≤ β →
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β (2 ^ k * (2 * 2)) ≤ 1 / 75 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates SU3Group (slice4 (2 ^ k * 2))
            su3IsCompactConnectedSimpleLieGroup.carrier.rep b K (2 ^ k * 2) γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.rep
              b K (2 ^ k * 2) (slice4 (2 ^ k * 2)) +
            γ_up * polyAxis0Defect SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.rep
              b K (2 * (2 ^ k * 2)) (slice4 (2 ^ k * 2)) ≤
            (b * 0 + β) * ((k : ℝ) + 1)) :
    (3 : ℝ) * Real.sqrt (2 * (2 : ℝ)) ≤ (3 : ℝ) ^ 2 / (2 * 1) + 1 * (2 : ℝ) ∧
    UnboundedCold
      (swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  have hsg := subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound (probHaar SU2Group)
    (p₁ := fun _ ↦ 1) (p₀ := fun _ ↦ 1) (q := fun _ ↦ 1) (S := fun _ ↦ 0) (σ := 3)
    (by norm_num) continuous_const (fun _ ↦ zero_le_one) (by simp)
    continuous_const (fun _ ↦ zero_le_one) (by simp)
    continuous_const (fun _ ↦ zero_lt_one) (by simp) continuous_const
    (fun η ↦ by
      have hint : (∫ _ω : SU2Group,
          Real.exp (η * ((0 : ℝ) - ∫ _z : SU2Group, (0 : ℝ) * 1 ∂(probHaar SU2Group))) * 1
            ∂(probHaar SU2Group)) = 1 := by simp
      rw [hint, Real.log_one]
      positivity)
  have hy := hsg.2.2 (D := 2) (α := 1) (by norm_num) zero_lt_one
  have hunb := unboundedCold_of_summed_factored_rayleigh_linear_slopes
    SU3Group su3IsCompactConnectedSimpleLieGroup (M := 2) two_pos (C := id) continuous_id
    (fun k inst1 inst2 β hlast h75 ↦ by
      obtain ⟨δ, hδ, hev⟩ := @hrates k inst1 inst2 β hlast h75
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hev] with K hK b hb
      obtain ⟨γ_dn, γ_up, h1, h2, h3, h4⟩ := hK b hb
      exact ⟨γ_dn, γ_up, h1, h2, h3, by simpa using h4⟩)
  exact ⟨hy, hunb⟩

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Probe
