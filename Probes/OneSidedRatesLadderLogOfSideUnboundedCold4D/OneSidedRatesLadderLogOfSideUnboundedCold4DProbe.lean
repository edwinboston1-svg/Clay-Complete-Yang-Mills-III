import Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D

/-! Known answers of `OneSidedRatesLadderLogOfSideUnboundedCold4D`, as staked in section 30.3 of the
pair-tensor page before the first compile: the schedule that does not move (the step condition
holds for every constant, and LD1 gives the cold boxes of the sides `S j` at the one coupling);
LD1 at `j = 0` is the anchor; the harmonic schedule at `0` and at `1`. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer (i): the schedule that does not move.  Every constant passes the step condition,
    and the boxes of the sides `S j` are cold at the one coupling. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b : ℝ} (hb : 0 < b) (γs : ℕ → ℝ)
    (S : ℕ → ℕ) (hS0 : 0 < S 0) (hS : ∀ j, S (j + 1) = 32 * S j)
    (hanchor : swapDefect4D G C.wilsonPlaq b (S 0) ≤ 1 / 80)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * S j)],
      swapDefect4D G C.wilsonPlaq b (16 * S j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b b,
        GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j)) (j : ℕ) :
    swapDefect4D G C.wilsonPlaq b (S j) ≤ 1 / 80 :=
  cold_of_oneSided_rates_ladder G C (fun _ ↦ b) γs S hS0 hS hb (fun _ ↦ le_rfl)
    (fun j ↦ by simp) hanchor hrates j

/-- Known answer (ii): LD1 at `j = 0` is the anchor. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs γs : ℕ → ℝ) (S : ℕ → ℕ)
    (hS0 : 0 < S 0) (hS : ∀ j, S (j + 1) = 32 * S j)
    (hβ0 : 0 < βs 0) (hmono : ∀ j, βs j ≤ βs (j + 1))
    (hγδ : ∀ j, 2 * (γs j * (βs (j + 1) - βs j)) ≤ 1)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) (S 0) ≤ 1 / 80)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * S j)],
      swapDefect4D G C.wilsonPlaq (βs j) (16 * S j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc (βs j) (βs (j + 1)),
        GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j)) :
    swapDefect4D G C.wilsonPlaq (βs 0) (S 0) ≤ 1 / 80 :=
  cold_of_oneSided_rates_ladder G C βs γs S hS0 hS hβ0 hmono hγδ hanchor hrates 0

/-- Known answer (iii): the harmonic schedule at `0` is its base. -/
example (β₀ c : ℝ) : harmonicSchedule β₀ c 0 = β₀ := harmonicSchedule_zero β₀ c

/-- Known answer (iii): the harmonic schedule at `1` is its base plus `1 / (2 c)`. -/
example (β₀ c : ℝ) : harmonicSchedule β₀ c 1 = β₀ + 1 / (2 * c) := by
  simp [harmonicSchedule]

/-- The constant at the step `j` of LD4 against its step: `2 γ δ = 1` exactly. -/
example {c : ℝ} (hc : 0 < c) (j : ℕ) :
    2 * (c * ((j : ℝ) + 1) * (1 / (2 * c) * (1 / ((j : ℝ) + 1)))) = 1 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  field_simp

end
