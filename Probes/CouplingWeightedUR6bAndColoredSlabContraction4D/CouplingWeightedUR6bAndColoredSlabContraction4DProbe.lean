/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

/-!
# Positive probe for `Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D`

`K1`–`K4` exercise the three statements that conclude `(UNB)` from a hypothesis:

- `K1`: known answer: `CWCS1a` with a constant prefactor has the hypotheses and the conclusion
  of the linear-slope contract.
- `K2`: `CWCS1b` with the continuous prefactor `exp (exp β)`.
- `K3`: `CWCS2b` with amplitude `1` and the rate `exp (-β)`, which tends to `0` as the coupling
  grows and is bounded below on every `[0, B]`.
- `K4`: `CWCS2a` at `x = 4`, `γ = 1`.

`K5`–`K7` are three of the four statements of the probe written beside the module on
2026-11-24, as found (their names kept); its second statement is `K4`.
-/

set_option autoImplicit false

namespace Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.DefectSlopeLocalShift4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

noncomputable section

/-- `K1`: a constant prefactor. -/
theorem probe_k1_cwcs1a_constant_prefactor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_bounded_linear_slopes G L₀ hM (C := fun _ ↦ c)
    (fun _ _ ↦ ⟨c, hc, fun _ _ ↦ le_rfl⟩) hslope

/-- `K2`: the prefactor `exp (exp β)`. -/
theorem probe_k2_cwcs1b_double_exponential_prefactor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤
        Real.exp (Real.exp β) * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  unboundedCold_of_continuous_linear_slopes G L₀ hM (C := fun β ↦ Real.exp (Real.exp β))
    (Real.continuous_exp.comp Real.continuous_exp) hslope

/-- `K3`: the rate `exp (-β)`. -/
theorem probe_k3_cwcs2b_vanishing_rate
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hloc : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      localShift L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤
        1 * Real.exp (-Real.exp (-β) * ((2 ^ k * M : ℕ) : ℝ))) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  unboundedCold_of_localShift_exp_decay G L₀ hM (A_amp := fun _ ↦ 1)
    (γ := fun β ↦ Real.exp (-β))
    (fun _ _ ↦ zero_le_one) (fun β _ ↦ Real.exp_pos (-β))
    (fun B _ ↦ ⟨1, Real.exp (-B), zero_le_one, Real.exp_pos (-B),
      fun _ hβ ↦ ⟨le_rfl, Real.exp_le_exp.mpr (neg_le_neg hβ.2)⟩⟩) hloc

/-- `K4`: the envelope at `x = 4`, `γ = 1`. -/
theorem probe_k4_cwcs2a_at_four : (4 : ℝ) ^ 4 * Real.exp (-1 * 4) ≤ 256 / (1 : ℝ) ^ 4 :=
  pow_four_mul_exp_neg_le (by norm_num) (by norm_num)

/-- `K5` (as found, its `K1`): `holley_stroock_density_sandwich` on
    `linkHaar4D SU2Group (boxFull4D 1)`, at any plaquette `p` (as found it named the plaquette
    `default`, and `Plaquette4D (boxFull4D 1)` has no `Inhabited` instance). -/
theorem cwcs1_probe_su2_linkHaar4D_holley_stroock (p : Plaquette4D (boxFull4D 1))
    (hR_bdd : ∀ U : Link4D (boxFull4D 1) → SU2Group,
      (-2 : ℝ) ≤ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ∧
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2) :
    0 < ∫ U : Link4D (boxFull4D 1) → SU2Group,
      (1 : ℝ) * Real.exp (-charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))
      ∂linkHaar4D SU2Group (boxFull4D 1) := by
  have hw0_int : Integrable (fun _ : Link4D (boxFull4D 1) → SU2Group ↦ (1 : ℝ))
      (linkHaar4D SU2Group (boxFull4D 1)) := integrable_const 1
  have hw0_prob : (∫ _ : Link4D (boxFull4D 1) → SU2Group, (1 : ℝ)
      ∂linkHaar4D SU2Group (boxFull4D 1)) = 1 := by
    simp
  have hwR_cont : Continuous (fun U : Link4D (boxFull4D 1) → SU2Group ↦
      (1 : ℝ) * Real.exp (-charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_charPlaq SU2Group su2FundRep).comp
        (continuous_plaquetteHolonomy4D SU2Group p)).neg)
  exact (holley_stroock_density_sandwich (fun _ ↦ zero_le_one) hw0_int hw0_prob hR_bdd
    (hwR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1

/-- `K6` (as found, its `K3`): the Chebyshev pins and `cosh (3 * 0) = 1`. -/
theorem cwcs3_probe_cheb :
    chebSlabPoly 3 (Real.cosh 0) = 1 ∧ 1 / chebSlabPoly 3 (3 / 2) = 1 / 9 := by
  rw [chebSlabPoly_cosh_eq]
  refine ⟨by simp, chebSlabPoly_inv_three_halves_pins.2.2.1⟩

/-- `K7` (as found, its `K4`): a two-point sum is positive. -/
theorem cwcs4_probe_holley_stroock_fin2 :
    0 < ∑ _i : Fin 2, (1 / 2 : ℝ) * Real.exp (-(0 : ℝ)) := by
  norm_num

end

end Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DProbe
