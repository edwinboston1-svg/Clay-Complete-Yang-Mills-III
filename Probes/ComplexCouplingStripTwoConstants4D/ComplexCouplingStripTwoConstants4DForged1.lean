/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComplexCouplingStripTwoConstants4D

/-!
# Forged Control 1 of `ComplexCouplingStripTwoConstants4D`

Bends the `swapDefect4D` bar in `swapDefect4D_cold_of_hadamard_excitedTrace` from `1 / 900` to
`1 / 80`.
Real countermodel: at `A(β, N) = 1 / 80`, the half-time defect over `(4N)^3` can reach
`q0_4d (1 / 80) ≈ 0.104`, for which `D / (1 - D)^2 ≈ 0.129 > 1 / 80` fails the cold bar at `2 * N`.
Expected: `LEAN_RC=1`, single application type mismatch at `hA_bad`.
-/

set_option autoImplicit false

namespace Aperanton.ComplexCouplingStripTwoConstants4DForged1

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.TraceRung
open Aperanton.ComplexCouplingStripTwoConstants4D

theorem forged1
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {β β₀ β' β₂ : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (h02 : β₀ < β₂) (hβ'mem : β' ∈ Icc β₀ β₂)
    (N : ℕ) [NeZero N]
    (hA_bad : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80)
    (E : ℕ → ℂ → ℂ) (a_bd b_bd : ℕ → ℝ)
    (hstrip : ∀ᶠ K : ℕ in atTop,
      DiffContOnCl ℂ (E K) (Complex.HadamardThreeLines.verticalStrip β₀ β₂) ∧
      BddAbove ((norm ∘ E K) '' Complex.HadamardThreeLines.verticalClosedStrip β₀ β₂) ∧
      E K (β' : ℂ) = ((normTrace G (slice4 N) R β' K (2 * N) - 1 : ℝ) : ℂ) ∧
      (∀ z ∈ Complex.re ⁻¹' {β₀}, ‖E K z‖ ≤ a_bd K) ∧
      (∀ z ∈ Complex.re ⁻¹' {β₂}, ‖E K z‖ ≤ b_bd K) ∧
      a_bd K ^ (1 - (β' - β₀) / (β₂ - β₀)) * b_bd K ^ ((β' - β₀) / (β₂ - β₀)) ≤
        normTrace G (slice4 N) R β K N - 1) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 :=
  swapDefect4D_cold_of_hadamard_excitedTrace G R hβ hβ' h02 hβ'mem N hA_bad E a_bd b_bd hstrip

end Aperanton.ComplexCouplingStripTwoConstants4DForged1
