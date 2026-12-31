/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdjointCompactSimpleGroup4D

/-!
# Control `Forged1` for `Aperanton.AdjointCompactSimpleGroup4D`

The probe's `K4` with one bent piece: the large-field bound of `wilsonProb4D` (a probability
under the lattice measure) is claimed for every coupling `0 ≤ β`, where
`f4_dim52_killingRatio_and_rate` gives it for `1 ≤ β`. The claim is false at `β = 0`: the right
side is `C_rate * 0 ^ 416 * 1 = 0` and the probability of a plaquette deficit is positive.
Lean must refuse the argument `hβ0` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.AdjointCompactSimpleGroup4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.AdjointCompactSimpleGroup4D

theorem forged1_f4_largeField_bound_for_every_nonneg_coupling :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 0 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D F4CompactGroup f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ (52 : ℝ) -
              f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 416 * Real.exp (-(β * δ)) := by
  obtain ⟨C_rate, hC, hbound⟩ := f4_dim52_killingRatio_and_rate.2.2.2
  refine ⟨C_rate, hC, ?_⟩
  intro N _ n hN β hβ0 p δ
  exact hbound n hN hβ0 p δ

end Aperanton.AdjointCompactSimpleGroup4DForged1
