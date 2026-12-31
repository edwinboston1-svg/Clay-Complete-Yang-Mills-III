import Aperanton.LevelsHalvingUnboundedCold4D

/-! Control 3 of `LevelsHalvingUnboundedCold4D`:
LH0 with the conclusion reversed, `q β₀ ^ 2 ≤ q β₁`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
open Aperanton.LevelsHalvingUnboundedCold4D

example {q q' : ℝ → ℝ} {β₀ β₁ γ : ℝ} (hβ : β₀ ≤ β₁)
    (hlen : γ * (β₁ - β₀) ≤ Real.log 2)
    (hpos : ∀ b ∈ Set.Icc β₀ β₁, 0 < q b) (hle : ∀ b ∈ Set.Icc β₀ β₁, q b ≤ 1)
    (hd : ∀ b ∈ Set.Icc β₀ β₁, HasDerivAt q (q' b) b)
    (hrate : ∀ b ∈ Set.Icc β₀ β₁, q' b / q b ≤ γ * Real.log (1 / q b)) :
    q β₀ ^ 2 ≤ q β₁ :=
  sq_le_of_oneSided_rate hβ hlen hpos hle hd hrate
