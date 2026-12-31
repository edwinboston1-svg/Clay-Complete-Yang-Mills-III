/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D

/-!
# Forged Control 2 for `Aperanton.CurvedSchurSaddlePushforward4D`

Passes weakened chart radius `hr_bad : r ≤ 2 * haarChartRadius ...` into
`nonTreeHaar4D_saddle_expBall_integral_eq` where `r ≤ haarChartRadius ...` is required. Must fail
with `LEAN_RC=1` and a single `Application type mismatch` error.
-/

set_option autoImplicit false

namespace Aperanton.Probes.CurvedSchurSaddlePushforward4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CurvedSchurSaddlePushforward4D

theorem forged2_weakened_haarChartRadius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r : ℝ} (hr0 : 0 < r)
    (hr_bad : r ≤ 2 * haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W₀ : NonTreeLink4D Nc Nf → carrierRange L)
    {F : (NonTreeLink4D Nc Nf → carrierRange L) → ℝ} (hF : Continuous F) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    (∫ W in {W : NonTreeLink4D Nc Nf → H |
          ∀ w : NonTreeLink4D Nc Nf, (W₀ w)⁻¹ * W w ∈ expBall H hCl r},
        F W ∂(nonTreeHaar4D H Nc Nf)) =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
        ∫ ξ in {ξ : NonTreeLink4D Nc Nf →
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) |
            ∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r},
          F (fun w ↦ W₀ w * expEucl H hCl (ξ w)) *
            (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)))
          ∂volume :=
  nonTreeHaar4D_saddle_expBall_integral_eq (G := G) L (Nc := Nc) (Nf := Nf) hNf hr0 hr_bad W₀ hF

end Aperanton.Probes.CurvedSchurSaddlePushforward4D
