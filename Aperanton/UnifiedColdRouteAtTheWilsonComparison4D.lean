/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.FinishLineUnificationAndReduction4D
import Aperanton.AssemblyLimitDataOnTheComplexNumbers4D
import Aperanton.ColdOrbitOfTheWilsonComparison4D
import Aperanton.CurrentStateToMillennium4D

/-!
# The cold route of `FinishLineUnificationAndReduction4D` read at the comparison of a faithful
# carrier, and its four structures on the complex numbers

Namespace `Aperanton.UnifiedColdRouteAtTheWilsonComparison4D`. The module imports
`FinishLineUnificationAndReduction4D`, `AssemblyLimitDataOnTheComplexNumbers4D`,
`ColdOrbitOfTheWilsonComparison4D` and `CurrentStateToMillennium4D`. In the first section `A` is
any function of a real number (a coupling) and a natural number (a side); in the second, `F` is
a faithful carrier, `c₁ = faithfulOneLoopSlope F` and the function is the comparison
`swapDefect4D G F.wilsonPlaq`.

## What it proves
* `signProductsOfLimitData`, `wilsonMatchOfLimitData`, `testFreeOfLimitData`,
  `fourPointFloorOfLimitData`. A `ContinuumSchwingerLimitData4D ℓ M y` of
  `FinalCurrentStateToClayStandard4D` gives a `SignProductsClause4D`, a
  `WilsonTwoPointMatchClause4D` of it at `ℓ` and `M`, a `TestFreeMidpointClause4D` and a
  `FourPointFloorClause4D`, with the same space, vector, maps, numbers and functions.
* `fourCorrelatorClausesOnComplex`. For every `A` and every `c₁` there is a
  `FourCorrelatorClauses4D A c₁`: at a chain `ch` and a length `ℓ > 0` its four structures are
  those of `limitDataOnComplex` (the space `ℂ` over `ℝ`, the vector `1`, the maps
  `damp (log (20 / 17) / ℓ) t`).
* `clay_standard_of_unified_cold_route`. For `c₁ > 0`: FROM an `UnifiedColdRoute4D A c₁` there
  are `ℓ_star > 0`, a `ClayStandardYangMills4D c₁ ℓ_star` named `𝒯` and a chain `ch` with
  `0 < 𝒯.Δ`, `𝒯.Δ = log (20 / 17) / ℓ_star`, and for every `ε > 0` an index `m₁` such that the
  couplings `ch.y (m₁ + k)` and the sides `2 ^ (m₁ + k) * ch.M` satisfy `ColdAlong`, `ColdScale`
  and `TunedWithin c₁ … ℓ_star ε`.
* `unifiedColdRoute_zero`. At the function `A = 0`, `UnifiedColdRoute4D A c₁` holds for every
  `c₁`.
* `chain_of_eventual`. For `c₁ > 0`, `M ≥ 1`, couplings `y` and summable numbers `err` with
  `c₁ ≤ y m`, `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m` and `A (y m) (2 ^ m * M) ≤ 1 / 80`
  for all large `m`: there are `m₀` and a `SummableTwoLoopColdChain A c₁` with the base side
  `2 ^ m₀ * M` and the couplings `y (m₀ + m)`.
* `unifiedColdRoute_of_coldAlongTheOrbit`, `unifiedColdRoute_of_unboundedCold_and_uvStep`. For
  the comparison of `F`: a cold orbit on a base side `M ≥ 1` from a seed `x > 0` gives an
  `UnifiedColdRoute4D`; so do cold boxes at unbounded couplings with an
  `UVTwoLoopDyadicStep4D F β_uv C_rem`.
* `coldSequence_of_chain`, `coldSequence_of_unifiedColdRoute`,
  `unifiedColdRoute_of_coldSequence`, `unifiedColdRoute_iff_exists_coldSequence`. A chain `ch`
  of the comparison gives `ColdSequenceWithSummableTwoLoopSteps F ch.M`; an `UnifiedColdRoute4D`
  of the comparison holds exactly when some `M` has `ColdSequenceWithSummableTwoLoopSteps F M`.
* `unifiedColdRoute_of_millennium_route`, `grounded_of_unifiedColdRoute_and_clauses`. For a
  compact connected simple Lie group `L` with an injective carrier: each of the five routes of
  `MillenniumColdRoute4D L hfaith` gives an `UnifiedColdRoute4D` of the comparison; and for
  `ℓ > 0`, FROM an `UnifiedColdRoute4D` of the comparison and a
  `ContinuumCorrelatorClauses4D L hfaith ℓ` there is a grounded theory `T` with `0 < T.Δ` and
  `T.Δ = log (20 / 17) / ℓ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.ClayMillenniumSpec4D
open Aperanton.UnboundedCold
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.FinishLineUnificationAndReduction4D
open Aperanton.FinalCurrentStateToClayStandard4D (ContinuumSchwingerLimitData4D
  ClayStandardYangMills4D)
open Aperanton.AssemblyLimitDataOnTheComplexNumbers4D (limitDataOnComplex)
open Aperanton.CurrentStateToMillennium4D (UVTwoLoopDyadicStep4D ContinuumCorrelatorClauses4D
  MillenniumColdRoute4D coldSequence_of_millennium_route)

namespace Aperanton.UnifiedColdRouteAtTheWilsonComparison4D

noncomputable section

/-! ## Section 1. The four structures of limit data, and the assembly from a cold route -/

section FourStructures

/-- The `SignProductsClause4D` of a `ContinuumSchwingerLimitData4D`: its space, its vector and
    its maps. -/
def signProductsOfLimitData {ℓ : ℝ} {M : ℕ} {y : ℕ → ℝ}
    (D : ContinuumSchwingerLimitData4D ℓ M y) : SignProductsClause4D where
  H := D.H
  Ω := D.Ω
  hΩ_norm := D.hΩ_norm
  P := D.P
  hP_zero := D.hP_zero
  hP_add := D.hP_add
  hP_symm := D.hP_symm
  hP_vac := D.hP_vac
  hP_contr := D.hP_contr

/-- The `WilsonTwoPointMatchClause4D` of a `ContinuumSchwingerLimitData4D`: its numbers and its
    functions of two and of four points. -/
def wilsonMatchOfLimitData {ℓ : ℝ} {M : ℕ} {y : ℕ → ℝ}
    (D : ContinuumSchwingerLimitData4D ℓ M y) :
    WilsonTwoPointMatchClause4D (signProductsOfLimitData D) ℓ M where
  C_lat := D.C_lat
  hC0_nn := D.hC0_lat_nn
  hC0_lim := D.hC0_lim
  hC_lim := D.hC_lim
  hlattice_gap := D.hlattice_gap
  S₂_lat := D.S₂_lat
  S₄_lat := D.S₄_lat
  S₂ := D.S₂
  S₄ := D.S₄
  hS₂_lim := D.hS₂_lim
  hS₄_lim := D.hS₄_lim
  hS₂_dim6 := D.hS₂_dim6
  hS₄_dim6 := D.hS₄_dim6

/-- The `TestFreeMidpointClause4D` of a `ContinuumSchwingerLimitData4D`: its vector orthogonal
    to `Ω`. -/
def testFreeOfLimitData {ℓ : ℝ} {M : ℕ} {y : ℕ → ℝ}
    (D : ContinuumSchwingerLimitData4D ℓ M y) :
    TestFreeMidpointClause4D (signProductsOfLimitData D) where
  ψ_exc := D.ψ_exc
  t₀ := D.t₀
  B_exc := D.B_exc
  ε_exc := D.ε_exc
  ht₀_pos := D.ht₀_pos
  hε_pos := D.hε_pos
  hψ_orth := D.hψ_orth
  hψ_norm_le := D.hψ_norm_le
  hψ_surv := D.hψ_surv

/-- The `FourPointFloorClause4D` of a `ContinuumSchwingerLimitData4D`: its point and its lower
    bound. -/
def fourPointFloorOfLimitData {ℓ : ℝ} {M : ℕ} {y : ℕ → ℝ}
    (D : ContinuumSchwingerLimitData4D ℓ M y) :
    FourPointFloorClause4D (wilsonMatchOfLimitData D) where
  x_ng := D.x_ng
  c₄ := D.c₄
  hc₄_pos := D.hc₄_pos
  hfloor := D.hursell_floor

/-- **The four structures on the complex numbers.** For every function `A` and every `c₁`: a
    `FourCorrelatorClauses4D A c₁`, whose four structures at a chain `ch` and a length `ℓ > 0`
    are those of `limitDataOnComplex` at `ℓ`, `ch.M` and `ch.y`. -/
def fourCorrelatorClausesOnComplex (A : ℝ → ℕ → ℝ) (c₁ : ℝ) : FourCorrelatorClauses4D A c₁ where
  build := fun ch _ hℓ ↦
    ⟨signProductsOfLimitData (limitDataOnComplex hℓ ch.hM ch.y),
      wilsonMatchOfLimitData (limitDataOnComplex hℓ ch.hM ch.y),
      testFreeOfLimitData (limitDataOnComplex hℓ ch.hM ch.y),
      fourPointFloorOfLimitData (limitDataOnComplex hℓ ch.hM ch.y)⟩

/-- **The assembly from a cold route.** For `c₁ > 0`: FROM an `UnifiedColdRoute4D A c₁` there
    are a number `ℓ_star > 0`, a `ClayStandardYangMills4D c₁ ℓ_star` named `𝒯` and a chain `ch`
    with `0 < 𝒯.Δ`, `𝒯.Δ = log (20 / 17) / ℓ_star`, and for every `ε > 0` an index `m₁` such
    that the couplings `ch.y (m₁ + k)` and the sides `2 ^ (m₁ + k) * ch.M` satisfy `ColdAlong`,
    `ColdScale` and `TunedWithin c₁ … ℓ_star ε`. -/
theorem clay_standard_of_unified_cold_route {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hroute : UnifiedColdRoute4D A c₁) :
    ∃ (ℓ_star : ℝ) (𝒯 : ClayStandardYangMills4D c₁ ℓ_star)
      (ch : SummableTwoLoopColdChain A c₁),
      0 < ℓ_star ∧ 0 < 𝒯.Δ ∧ 𝒯.Δ = Real.log (20 / 17) / ℓ_star ∧
      (∀ ε : ℝ, 0 < ε → ∃ m₁ : ℕ,
        let βs : ℕ → ℝ := fun k ↦ ch.y (m₁ + k)
        let Ns : ℕ → ℕ := fun k ↦ 2 ^ (m₁ + k) * ch.M
        ColdAlong A βs Ns ∧ ColdScale A βs Ns ∧ TunedWithin c₁ βs Ns ℓ_star ε) :=
  item1_and_item2_imply_clay_standard_4D hc₁ hroute (fourCorrelatorClausesOnComplex A c₁)

/-- At the function `A = 0` the orbit from `1` on the base side `1` is cold, for every `c₁`. -/
theorem unifiedColdRoute_zero (c₁ : ℝ) : UnifiedColdRoute4D (fun _ _ ↦ (0 : ℝ)) c₁ :=
  .from_cold_orbit 1 1 ⟨le_rfl, one_pos, fun _ ↦ by norm_num⟩

/-- **A chain from the statements at all large indices.** For `c₁ > 0`, `M ≥ 1`, couplings `y`
    and summable numbers `err` with `c₁ ≤ y m`, `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m` and
    `A (y m) (2 ^ m * M) ≤ 1 / 80` for all large `m`: there are an index `m₀` and a
    `SummableTwoLoopColdChain A c₁` with the base side `2 ^ m₀ * M` and the couplings
    `y (m₀ + m)`. -/
theorem chain_of_eventual {A : ℝ → ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) {M : ℕ} (hM : 1 ≤ M)
    {y err : ℕ → ℝ} (herr : Summable err)
    (hy : ∀ᶠ m : ℕ in atTop, c₁ ≤ y m)
    (hstep : ∀ᶠ m : ℕ in atTop, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ err m)
    (hcold : ∀ᶠ m : ℕ in atTop, A (y m) (2 ^ m * M) ≤ 1 / 80) :
    ∃ (ch : SummableTwoLoopColdChain A c₁) (m₀ : ℕ), ch.M = 2 ^ m₀ * M ∧
      ∀ m, ch.y m = y (m₀ + m) := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((hy.and hstep).and hcold)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  have hyge : ∀ m : ℕ, c₁ ≤ y (m₀ + m) := fun m ↦
    (hm₀ (m₀ + m) (Nat.le_add_right m₀ m)).1.1
  have hst : ∀ m : ℕ, |y (m₀ + (m + 1)) - twoLoopStep c₁ (y (m₀ + m))| ≤ err (m₀ + m) := by
    intro m
    have h := (hm₀ (m₀ + m) (Nat.le_add_right m₀ m)).1.2
    rw [Nat.add_assoc] at h
    exact h
  have herr_nn : ∀ m : ℕ, 0 ≤ err (m₀ + m) := fun m ↦ (abs_nonneg _).trans (hst m)
  have herr_sum : Summable (fun m : ℕ ↦ err (m₀ + m)) := by
    refine ((summable_nat_add_iff m₀).mpr herr).congr fun m ↦ ?_
    rw [Nat.add_comm]
  have hcd : ∀ m : ℕ, A (y (m₀ + m)) (2 ^ m * (2 ^ m₀ * M)) ≤ 1 / 80 := by
    intro m
    have h := (hm₀ (m₀ + m) (Nat.le_add_right m₀ m)).2
    have hpow : 2 ^ m * (2 ^ m₀ * M) = 2 ^ (m₀ + m) * M := by ring
    rw [hpow]
    exact h
  have hgrow : ∀ m : ℕ, y m₀ + (m : ℝ) * (c₁ * Real.log 2) -
      ∑ j ∈ Finset.range m, err (m₀ + j) ≤ y (m₀ + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := (abs_le.mp (hst m)).1
      have hpos : 0 < y (m₀ + m) := lt_of_lt_of_le hc₁ (hyge m)
      have hbp : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y (m₀ + m) := div_pos hb hpos
      have hT : twoLoopStep c₁ (y (m₀ + m)) = y (m₀ + m) + c₁ * Real.log 2 +
          (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y (m₀ + m) := rfl
      rw [hT] at h1
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hS : ∀ m : ℕ, ∑ j ∈ Finset.range m, err (m₀ + j) ≤ ∑' j : ℕ, err (m₀ + j) := fun m ↦
    herr_sum.sum_le_tsum (Finset.range m) (fun j _ ↦ herr_nn j)
  have hlin : ∀ m : ℕ, (y m₀ - ∑' j : ℕ, err (m₀ + j)) + (m : ℝ) * (c₁ * Real.log 2) ≤
      y (m₀ + m) := by
    intro m
    have h1 := hgrow m
    have h2 := hS m
    linarith
  exact ⟨
    { M := 2 ^ m₀ * M
      hM := one_le_two_pow_mul hM m₀
      y := fun m ↦ y (m₀ + m)
      err := fun m ↦ err (m₀ + m)
      herr_nn := herr_nn
      herr_sum := herr_sum
      hy_ge := hyge
      hcold := hcd
      hstep := hst
      hy_top := tendsto_atTop_of_linear ha hlin }, m₀, rfl, fun _ ↦ rfl⟩

end FourStructures

/-! ## Section 2. The comparison of a faithful carrier -/

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (F : FaithfulGaugeCarrier G d)

/-- A cold orbit of the comparison on a base side `M ≥ 1` from a seed `x > 0` is a cold
    route. -/
theorem unifiedColdRoute_of_coldAlongTheOrbit {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x)
    (h : ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) M x) :
    UnifiedColdRoute4D (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) :=
  .from_cold_orbit M x ⟨hM, hx, h⟩

/-- Cold boxes of the comparison at unbounded couplings, with the step of one scale above a
    threshold, are a cold route. -/
theorem unifiedColdRoute_of_unboundedCold_and_uvStep
    (hunb : UnboundedCold (swapDefect4D G F.wilsonPlaq)) {β_uv C_rem : ℝ}
    (huv : UVTwoLoopDyadicStep4D F β_uv C_rem) :
    UnifiedColdRoute4D (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) := by
  obtain ⟨hC, hstep⟩ := huv
  have hunb' : UnboundedColdSeq (swapDefect4D G F.wilsonPlaq) := by
    intro B
    obtain ⟨y, hy, N, hN, hA⟩ := hunb B
    exact ⟨y, hy, N, hN, hA⟩
  exact .from_unboundedCold_and_sandwich β_uv C_rem hunb'
    ⟨hC, fun N y hN hy hA ↦ hstep N y hN hy hA⟩

/-- A chain of the comparison gives a cold sequence with summable two-loop steps on its base
    side. -/
theorem coldSequence_of_chain
    (ch : SummableTwoLoopColdChain (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)) :
    ColdSequenceWithSummableTwoLoopSteps F ch.M := by
  unfold ColdSequenceWithSummableTwoLoopSteps
  refine ⟨ch.hM, ch.y, ch.err, ch.herr_sum, Filter.Eventually.of_forall ch.hy_ge,
    Filter.Eventually.of_forall fun m ↦ ?_, Filter.Eventually.of_forall fun m ↦ ch.hcold m⟩
  have e : ch.y (m + 1) - ch.y m - faithfulOneLoopSlope F * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / ch.y m =
      ch.y (m + 1) - twoLoopStep (faithfulOneLoopSlope F) (ch.y m) := by
    unfold twoLoopStep
    ring
  rw [e]
  exact ch.hstep m

/-- A cold route of the comparison gives a cold sequence with summable two-loop steps on some
    base side. -/
theorem coldSequence_of_unifiedColdRoute
    (h : UnifiedColdRoute4D (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)) :
    ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M := by
  obtain ⟨ch⟩ := summableTwoLoopColdChain_of_unified_cold_route
    (Aperanton.ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F) h
  exact ⟨ch.M, coldSequence_of_chain F ch⟩

/-- A cold sequence with summable two-loop steps is a cold route of the comparison. -/
theorem unifiedColdRoute_of_coldSequence {M : ℕ}
    (h : ColdSequenceWithSummableTwoLoopSteps F M) :
    UnifiedColdRoute4D (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) := by
  obtain ⟨hM, y, err, herr, hy, hstep, hcold⟩ := h
  have hstep' : ∀ᶠ m : ℕ in atTop,
      |y (m + 1) - twoLoopStep (faithfulOneLoopSlope F) (y m)| ≤ err m := by
    filter_upwards [hstep] with m hm
    have e : y (m + 1) - twoLoopStep (faithfulOneLoopSlope F) (y m) =
        y (m + 1) - y m - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / y m := by
      unfold twoLoopStep
      ring
    rw [e]
    exact hm
  obtain ⟨ch, -⟩ := chain_of_eventual
    (Aperanton.ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F) hM herr hy hstep'
    hcold
  exact .from_summable_cold_chain ⟨ch⟩

/-- A cold route of the comparison holds exactly when some base side has a cold sequence with
    summable two-loop steps. -/
theorem unifiedColdRoute_iff_exists_coldSequence :
    UnifiedColdRoute4D (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) ↔
      ∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M :=
  ⟨coldSequence_of_unifiedColdRoute F, fun ⟨_, h⟩ ↦ unifiedColdRoute_of_coldSequence F h⟩

variable (L : IsCompactConnectedSimpleLieGroup G)
  (hfaith : Function.Injective L.carrier.rep.ρ)

/-- Each of the five routes of `MillenniumColdRoute4D` gives a cold route of the comparison. -/
theorem unifiedColdRoute_of_millennium_route (hroute : MillenniumColdRoute4D L hfaith) :
    UnifiedColdRoute4D
      (swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq)
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  obtain ⟨M, h⟩ := coldSequence_of_millennium_route L hfaith hroute
  exact unifiedColdRoute_of_coldSequence _ h

/-- **FROM A COLD ROUTE OF THE COMPARISON AND THE FOUR STATEMENTS: A GROUNDED THEORY WITH ITS
    GAP.** For a compact connected simple Lie group with an injective carrier and `ℓ > 0`: FROM
    an `UnifiedColdRoute4D` of the comparison of its faithful carrier and the four statements on
    the fields along cold two-loop schedules at the length `ℓ`, there is a grounded theory `T`
    with `0 < T.Δ` and `T.Δ = log (20 / 17) / ℓ`. -/
theorem grounded_of_unifiedColdRoute_and_clauses {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hroute : UnifiedColdRoute4D
      (swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq)
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)))
    (hcorr : ContinuumCorrelatorClauses4D L hfaith ℓ) :
    ∃ T : GroundedYangMills4D G L, 0 < T.Δ ∧ T.Δ = Real.log (20 / 17) / ℓ := by
  obtain ⟨M, hseq⟩ := coldSequence_of_unifiedColdRoute
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hroute
  obtain ⟨T, hT⟩ := groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ hseq
    hcorr.sign_products hcorr.four_point_floor hcorr.test_free_midpoint
    hcorr.wilson_two_point_match
  exact ⟨T, hT ▸ div_pos (Real.log_pos (by norm_num)) hℓ, hT⟩

end Comparison

end

end Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
