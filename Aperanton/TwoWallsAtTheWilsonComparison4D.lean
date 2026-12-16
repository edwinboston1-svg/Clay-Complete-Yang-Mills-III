/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.TwoWallsToClayStandard4D
import Aperanton.UnifiedColdRouteAtTheWilsonComparison4D

/-!
# The first hypothesis of root 1368 at the comparison of a faithful carrier

Namespace `Aperanton.TwoWallsAtTheWilsonComparison4D`. Root 1368
(`TwoWallsToClayStandard4D`) states its first hypothesis, `Wall1WeakCouplingColdRoute4D A c₁`,
for any function `A` of a coupling and a side. This module reads it at the comparison
`swapDefect4D G F.wilsonPlaq` of a faithful carrier `F`, with `c₁ = faithfulOneLoopSlope F`, and
joins it to the cold route of root 1369 and to the cold sequence of the library.

## What it proves
* `toUnifiedChain`, `ofUnifiedChain`: a `SummableTwoLoopColdChain` of root 1368 and one of root
  1369 hold the same data (a base side, couplings, bounds of the steps), and each gives the
  other.
* `wall1_iff_unifiedColdRoute`: for `c₁ > 0` and any `A`,
  `Wall1WeakCouplingColdRoute4D A c₁ ↔ UnifiedColdRoute4D A c₁`.
* `wall1_iff_exists_coldSequence`: for a faithful carrier `F`, the first hypothesis of root 1368
  at the comparison holds exactly when some base side `M` has
  `ColdSequenceWithSummableTwoLoopSteps F M`.
* `wall1_of_coldAlongTheOrbit`: an orbit of the comparison that is cold on a base side `M ≥ 1`
  from a seed `x > 0` gives the first hypothesis.
* `wall1_of_summableScalingViolation`: the hypotheses of
  `coldSequence_of_summableScalingViolation` of root 1367 give the first hypothesis.
* `not_wall1_of_terminal_hot`: if `1 / 80 < swapDefect4D G F.wilsonPlaq β N` for every
  `β ≥ β_c` and every `N ≥ 1`, the first hypothesis fails at the comparison.
* `grounded_of_wall1_and_clauses`: for a compact connected simple Lie group with an injective
  carrier and `ℓ > 0`: FROM the first hypothesis of root 1368 at the comparison of its faithful
  carrier and the four statements on the fields along cold two-loop schedules at the length `ℓ`
  (`ContinuumCorrelatorClauses4D L hfaith ℓ`), there is a grounded theory `T` with `0 < T.Δ` and
  `T.Δ = log (20 / 17) / ℓ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.ClayMillenniumSpec4D
open Aperanton.CurrentStateToMillennium4D (ContinuumCorrelatorClauses4D)

namespace Aperanton.TwoWallsAtTheWilsonComparison4D

noncomputable section

/-! ## Section 1. The two chains and the two routes, for any function of a coupling and a side -/

section Abstract

variable {A : ℝ → ℕ → ℝ} {c₁ : ℝ}

/-- A cold chain of root 1368 as a cold chain of root 1369: the same side, couplings and
    bounds. -/
def toUnifiedChain (ch : TwoWallsToClayStandard4D.SummableTwoLoopColdChain A c₁) :
    FinishLineUnificationAndReduction4D.SummableTwoLoopColdChain A c₁ where
  M := ch.M
  hM := ch.hM
  y := ch.y
  err := ch.err
  herr_nn := ch.herr_nn
  herr_sum := ch.herr_sum
  hy_ge := ch.hy_ge
  hcold := ch.hcold
  hstep := ch.hstep
  hy_top := ch.hy_top

/-- A cold chain of root 1369 as a cold chain of root 1368: the same side, couplings and
    bounds. -/
def ofUnifiedChain (ch : FinishLineUnificationAndReduction4D.SummableTwoLoopColdChain A c₁) :
    TwoWallsToClayStandard4D.SummableTwoLoopColdChain A c₁ where
  M := ch.M
  hM := ch.hM
  y := ch.y
  err := ch.err
  herr_nn := ch.herr_nn
  herr_sum := ch.herr_sum
  hy_ge := ch.hy_ge
  hcold := ch.hcold
  hstep := ch.hstep
  hy_top := ch.hy_top

/-- For `c₁ > 0` the first hypothesis of root 1368 and the cold route of root 1369 are
    equivalent: each gives a cold chain, and a cold chain is a case of the other. -/
theorem wall1_iff_unifiedColdRoute (hc₁ : 0 < c₁) :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D A c₁ ↔
      FinishLineUnificationAndReduction4D.UnifiedColdRoute4D A c₁ := by
  constructor
  · intro h
    obtain ⟨ch⟩ := TwoWallsToClayStandard4D.coldChain_of_wall1 hc₁ h
    exact .from_summable_cold_chain ⟨toUnifiedChain ch⟩
  · intro h
    obtain ⟨ch⟩ :=
      FinishLineUnificationAndReduction4D.summableTwoLoopColdChain_of_unified_cold_route hc₁ h
    exact .from_summable_cold_chain ⟨ofUnifiedChain ch⟩

end Abstract

/-! ## Section 2. At the comparison of a faithful carrier -/

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (F : FaithfulGaugeCarrier G d)

/-- The first hypothesis of root 1368 at the comparison of a faithful carrier holds exactly when
    some base side has a cold sequence with summable two-loop steps. -/
theorem wall1_iff_exists_coldSequence :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D (swapDefect4D G F.wilsonPlaq)
        (faithfulOneLoopSlope F) ↔
      ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M :=
  (wall1_iff_unifiedColdRoute (ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F)).trans
    (UnifiedColdRouteAtTheWilsonComparison4D.unifiedColdRoute_iff_exists_coldSequence F)

/-- An orbit of the comparison that is cold on a base side `M ≥ 1` from a seed `x > 0` gives the
    first hypothesis of root 1368. -/
theorem wall1_of_coldAlongTheOrbit {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x)
    (h : ColdBoxesAlongTheOrbitAtEverySize4D.ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq)
      (faithfulOneLoopSlope F) M x) :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D (swapDefect4D G F.wilsonPlaq)
      (faithfulOneLoopSlope F) :=
  .from_cold_orbit M x hM hx h

/-- A step of the comparison with summable violations of scaling gives the first hypothesis of
    root 1368: the hypotheses are those of `coldSequence_of_summableScalingViolation`. -/
theorem wall1_of_summableScalingViolation {x : ℝ} (hx : 0 < x) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80)
    {η κ : ℕ → ℝ} {S S' : ℝ} (hη0 : ∀ j, 0 ≤ η j) (hη1 : ∀ j, η j ≤ 1 / 2)
    (hκ0 : ∀ j, 0 ≤ κ j)
    (hηS : ∀ n, ∑ i ∈ Finset.range n, η i ≤ S) (hκS : ∀ n, ∑ i ∈ Finset.range n, κ i ≤ S')
    (hstep : ∀ r j : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 →
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x)
            (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
          Real.exp (κ j) * (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
            (2 ^ j * (2 ^ r * M₀))) ^ (1 - η j)) :
    TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D (swapDefect4D G F.wilsonPlaq)
      (faithfulOneLoopSlope F) := by
  obtain ⟨r, -, hseq⟩ :=
    ColdOrbitOfTheWilsonComparison4D.coldSequence_of_summableScalingViolation F hx hM₀ h0
      hη0 hη1 hκ0 hηS hκS hstep
  exact (wall1_iff_exists_coldSequence F).mpr ⟨_, hseq⟩

/-- If every box of every side `N ≥ 1` reads more than `1 / 80` at every coupling `β ≥ β_c`,
    the first hypothesis of root 1368 fails at the comparison. -/
theorem not_wall1_of_terminal_hot {β_c : ℝ}
    (hhot : ∀ β : ℝ, β_c ≤ β → ∀ N : ℕ, 1 ≤ N → 1 / 80 < swapDefect4D G F.wilsonPlaq β N) :
    ¬ TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D (swapDefect4D G F.wilsonPlaq)
      (faithfulOneLoopSlope F) :=
  TwoWallsToClayStandard4D.kill_switch_terminal_hot_refutes_wall1
    (ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F) hhot

variable (L : IsCompactConnectedSimpleLieGroup G)
  (hfaith : Function.Injective L.carrier.rep.ρ)

/-- **FROM THE FIRST HYPOTHESIS OF ROOT 1368 AT THE COMPARISON AND THE FOUR STATEMENTS ON THE
    FIELDS: A GROUNDED THEORY WITH ITS GAP.** For a compact connected simple Lie group with an
    injective carrier and `ℓ > 0`: FROM `Wall1WeakCouplingColdRoute4D` of the comparison of its
    faithful carrier and `ContinuumCorrelatorClauses4D L hfaith ℓ`, there is a grounded theory
    `T` with `0 < T.Δ` and `T.Δ = log (20 / 17) / ℓ`. -/
theorem grounded_of_wall1_and_clauses {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hW1 : TwoWallsToClayStandard4D.Wall1WeakCouplingColdRoute4D
      (swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq)
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)))
    (hcorr : ContinuumCorrelatorClauses4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ :=
  UnifiedColdRouteAtTheWilsonComparison4D.grounded_of_unifiedColdRoute_and_clauses L hfaith hℓ
    ((wall1_iff_unifiedColdRoute
      (ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos _)).mp hW1) hcorr

end Comparison

end

end Aperanton.TwoWallsAtTheWilsonComparison4D
