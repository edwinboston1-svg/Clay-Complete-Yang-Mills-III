import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

namespace Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D

/-- **Forged1 (lattice-measure control on `linkHaar4D SU2Group`):**
    Weakens the hypothesis on the lattice measure `0 < ∫ ... ∂(linkHaar4D SU2Group N)` (the
    partition function of the reflected weight is positive) to `0 ≤ ∫ ...`. Must be rejected with
    a type mismatch at `hZ0_weak`. (Changed 2026-11-30: as first written this control bent the
    slice count `2 ≤ m`, which is not a statement about the measure.) -/
theorem forged1_partition_only_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    (W_half : ({e : Link4D N // isPosLink4D μ₀ m e} → SU2Group) → ℝ)
    (hW_cont : Continuous W_half) (hW_nn : ∀ U, 0 ≤ W_half U)
    (c : Plaquette4D N → ℝ) (hc : ∀ p, 0 ≤ c p)
    (hWeight_gauge : ∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      W_half (fun e ↦ gaugeTransform4D g U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ (gaugeTransform4D g U) e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (gaugeTransform4D g U) p)
          else 0) =
      W_half (fun e ↦ U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
          else 0))
    (hZ0_weak : 0 ≤ ∫ U : Link4D N → SU2Group,
      W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
          else 0) ∂(linkHaar4D SU2Group N))
    (θ : Plaquette4D N → ℝ)
    (hθ0 : ∀ p, isCrossPlaqPi4D μ₀ m p → 0 ≤ θ p)
    (hθ1 : ∀ p, isCrossPlaqPi4D μ₀ m p → θ p < 1) :
    (∫ U : Link4D N → SU2Group,
        W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
          Real.exp (∑ p : Plaquette4D N,
            if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
              c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
            else 0) *
          Real.exp (∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
            θ p * (c p * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
        ∂(linkHaar4D SU2Group N)) /
      (∫ U : Link4D N → SU2Group,
        W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
          Real.exp (∑ p : Plaquette4D N,
            if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
              c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
            else 0)
        ∂(linkHaar4D SU2Group N)) ≤
      ∏ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ p) ^ 2)⁻¹ :=
  su2_gaussian_domination_layer_mgf_4D μ₀ hN hm W_half hW_cont hW_nn c hc hWeight_gauge
    hZ0_weak θ hθ0 hθ1

end Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D
