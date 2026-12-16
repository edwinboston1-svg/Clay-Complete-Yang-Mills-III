/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.TwoWallsToClayMillennium4D
import Aperanton.UnifiedColdRouteAtTheWilsonComparison4D

/-!
# The first hypothesis of `TwoWallsToClayMillennium4D` at the comparison of a faithful carrier

Namespace `Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D`. The module
`TwoWallsToClayMillennium4D` states its first hypothesis, `Wall1ColdRoute4D A c₁`, for any
function `A` of a coupling and a side. This module reads it at the comparison
`swapDefect4D G F.wilsonPlaq` of a faithful carrier `F`, with `c₁ = faithfulOneLoopSlope F`, and
joins it to the cold route of root 1369 and to the cold sequence of the library.

## What it proves
* `toUnifiedChain`, `ofUnifiedChain`: a `SummableTwoLoopColdChain` of
  `TwoWallsToClayMillennium4D` and one of root 1369 hold the same data, and each gives the
  other.
* `wall1_iff_unifiedColdRoute`: for `c₁ > 0` and any `A`,
  `Wall1ColdRoute4D A c₁ ↔ UnifiedColdRoute4D A c₁`.
* `oneLoopSlope_eq`: `oneLoopSlope F.c_R = faithfulOneLoopSlope F`.
* `wall1_iff_exists_coldSequence`: for a faithful carrier `F`, `Wall1ColdRoute4D` of the
  comparison holds exactly when some base side `M` has
  `ColdSequenceWithSummableTwoLoopSteps F M`.
* `section5RGPolymerStep_of_step`: for the comparison of a faithful carrier the structure
  `Section5RGPolymerStep4D` holds as soon as its constants have their signs and its step holds:
  the comparison is not negative, and a cold box doubles to at most `68` times its square.
* `coldSequence_of_anchor_and_rgStep`: let `β_uv₀ > 0`, `C_β, C₂, C_bd ≥ 0`, `κ > 0`. FROM one
  cold box `(y₀, M₀)`, `M₀ ≥ 1`, of the comparison with
  `y₀ ≥ section5Threshold (faithfulOneLoopSlope F) β_uv₀ C_β C₂ C_bd κ`, and the step at a
  fixed length (every cold box `(y, N)` with `N ≥ 1`, `y ≥ β_uv₀` and `2 C₂ / y ^ (3 / 2) < κ`
  has a coupling `y'` within `C_β / y²` of the two-loop step of `y` at which the box of the
  side `2 N` reads at most the reading of `(y, N)` plus `C_bd (2 C₂ / y ^ (3 / 2))`): some base
  side `M` has `ColdSequenceWithSummableTwoLoopSteps F M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D

namespace Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D

noncomputable section

/-! ## Section 1. The two chains and the two routes, for any function of a coupling and a side -/

section Abstract

variable {A : ℝ → ℕ → ℝ} {c₁ : ℝ}

/-- A cold chain of `TwoWallsToClayMillennium4D` as a cold chain of root 1369: the same side,
    couplings and bounds. -/
def toUnifiedChain (ch : TwoWallsToClayMillennium4D.SummableTwoLoopColdChain A c₁) :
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

/-- A cold chain of root 1369 as a cold chain of `TwoWallsToClayMillennium4D`: the same side,
    couplings and bounds. -/
def ofUnifiedChain (ch : FinishLineUnificationAndReduction4D.SummableTwoLoopColdChain A c₁) :
    TwoWallsToClayMillennium4D.SummableTwoLoopColdChain A c₁ where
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

/-- For `c₁ > 0` the first hypothesis of `TwoWallsToClayMillennium4D` and the cold route of root
    1369 are equivalent: each gives a cold chain, and a cold chain is a case of the other. -/
theorem wall1_iff_unifiedColdRoute (hc₁ : 0 < c₁) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D A c₁ ↔
      FinishLineUnificationAndReduction4D.UnifiedColdRoute4D A c₁ := by
  constructor
  · intro h
    obtain ⟨ch⟩ := TwoWallsToClayMillennium4D.coldChain_of_wall1 hc₁ h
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

/-- The one-loop slope of `TwoWallsToClayMillennium4D` at the constant of a faithful carrier is
    the one-loop slope of the carrier. -/
theorem oneLoopSlope_eq :
    TwoWallsToClayMillennium4D.oneLoopSlope F.c_R = faithfulOneLoopSlope F := rfl

/-- The first hypothesis of `TwoWallsToClayMillennium4D` at the comparison of a faithful carrier
    holds exactly when some base side has a cold sequence with summable two-loop steps. -/
theorem wall1_iff_exists_coldSequence :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G F.wilsonPlaq)
        (faithfulOneLoopSlope F) ↔
      ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M :=
  (wall1_iff_unifiedColdRoute (ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F)).trans
    (UnifiedColdRouteAtTheWilsonComparison4D.unifiedColdRoute_iff_exists_coldSequence F)

/-- For the comparison of a faithful carrier the structure `Section5RGPolymerStep4D` holds as
    soon as its constants have their signs and its step holds: the comparison is not negative,
    and a cold box doubles to at most `68` times its square. -/
theorem section5RGPolymerStep_of_step {β_uv₀ C_β C₂ C_bd κ_KP : ℝ}
    (hβ₀ : 0 < β_uv₀) (hCβ : 0 ≤ C_β) (hC₂ : 0 ≤ C₂) (hCbd : 0 ≤ C_bd) (hκ : 0 < κ_KP)
    (hstep : ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP →
      swapDefect4D G F.wilsonPlaq y N ≤ 1 / 80 →
      ∃ y' : ℝ, |y' - carrierTwoLoopStep F y| ≤ C_β / y ^ 2 ∧
        swapDefect4D G F.wilsonPlaq y' (2 * N) ≤
          swapDefect4D G F.wilsonPlaq y N + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))) :
    TwoWallsToClayMillennium4D.Section5RGPolymerStep4D (swapDefect4D G F.wilsonPlaq)
      (faithfulOneLoopSlope F) β_uv₀ C_β C₂ C_bd κ_KP where
  hβ₀ := hβ₀
  hCβ := hCβ
  hC₂ := hC₂
  hCbd := hCbd
  hκ := hκ
  hA_nn := fun y N ↦ (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg y N
  hA_doub68 := fun y N hc ↦
    ColdOrbitOfTheWilsonComparison4D.comparison_double_le_sixtyeight F y N hc
  hstep := hstep

/-- **One cold box above the threshold and the step at a fixed length give a cold sequence.**
    Let `β_uv₀ > 0`, `C_β, C₂, C_bd ≥ 0` and `κ_KP > 0`. FROM one cold box `(y₀, M₀)`,
    `M₀ ≥ 1`, of the comparison of a faithful carrier with
    `y₀ ≥ section5Threshold (faithfulOneLoopSlope F) β_uv₀ C_β C₂ C_bd κ_KP`, and the step at a
    fixed length above `β_uv₀`: some base side `M` has
    `ColdSequenceWithSummableTwoLoopSteps F M`. -/
theorem coldSequence_of_anchor_and_rgStep {β_uv₀ C_β C₂ C_bd κ_KP y₀ : ℝ} {M₀ : ℕ}
    (hβ₀ : 0 < β_uv₀) (hCβ : 0 ≤ C_β) (hC₂ : 0 ≤ C₂) (hCbd : 0 ≤ C_bd) (hκ : 0 < κ_KP)
    (hM₀ : 1 ≤ M₀) (hcold₀ : swapDefect4D G F.wilsonPlaq y₀ M₀ ≤ 1 / 80)
    (hanchor : TwoWallsToClayMillennium4D.section5Threshold (faithfulOneLoopSlope F) β_uv₀ C_β
      C₂ C_bd κ_KP ≤ y₀)
    (hstep : ∀ (N : ℕ) (y : ℝ), 1 ≤ N → β_uv₀ ≤ y → (2 * C₂) / y ^ (3 / 2 : ℝ) < κ_KP →
      swapDefect4D G F.wilsonPlaq y N ≤ 1 / 80 →
      ∃ y' : ℝ, |y' - carrierTwoLoopStep F y| ≤ C_β / y ^ 2 ∧
        swapDefect4D G F.wilsonPlaq y' (2 * N) ≤
          swapDefect4D G F.wilsonPlaq y N + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))) :
    ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M :=
  (wall1_iff_exists_coldSequence F).mp
    (.from_crossover_anchor_and_rgStep β_uv₀ C_β C₂ C_bd κ_KP y₀ M₀ hM₀ hcold₀ hanchor
      (section5RGPolymerStep_of_step F hβ₀ hCβ hC₂ hCbd hκ hstep))

end Comparison

end

end Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D
