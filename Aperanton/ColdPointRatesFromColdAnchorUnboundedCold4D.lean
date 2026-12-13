/-
  Aperanton/ColdPointRatesFromColdAnchorUnboundedCold4D.lean -- THE ONE-SIDED RATES AT COLD POINTS,
  ANCHORED AT ANY COLD BOX; FOR SU(2), ANCHORED WHERE THE PROVED WINDOW ENDS (RA1 TO RA3).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 32.10 (staked before the first compile of this module, commit 5bb633f526).

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  This module is a weld and proves the rates on no
  lattice at any coupling.

  WHY.  RC4 of root 814 anchors its walk at `1 / (430 d)` with the side one, so its hypothesis
  asks the rates through the whole strong-coupling window, where the boxes are proved cold and the
  rates with a constant free of the slice are not proved.  The walk needs no rate below the last
  coupling where a cold box is on file.

    RA1 `ColdPointRatesFromHyp G C β₀ S₀ c`: for every `j`, every bound `B`, every large truncation
        and every coupling `β₀ ≤ β ≤ B` at which the truncated defect of the slice of the side
        `16 * (S₀ * 32 ^ j)` at the doubled time is below `log (3/2)`: the one-sided rates there
        with the constant `c (j + 1)`.
    RA2 `unboundedCold_of_coldPointRates_from`: a cold box of the side `S₀ > 0` at the coupling
        `β₀ > 0`, and RA1 for one `c > 0`, give (UNB).
    RA3 `su2_unboundedCold_of_coldPointRates_above_proved_window`: for SU(2) with its fundamental
        carrier there is a side `S₀ > 0` such that RA1 at `β₀ = 241 / 2000` (the end of the proved
        cold window, root 497), for one `c > 0`, gives (UNB).  Nothing is asked at a coupling
        below the end of the proved window.

  WHAT THIS IS NOT.  RA1 is proved for no carrier at any anchor.  The side of RA3 comes from root
  497 and is not small.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D
import Aperanton.PerfectDecimation

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
open Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D
open Aperanton.PerfectCoverDecimation4D

namespace Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **RA1 (`ColdPointRatesFromHyp`).** The rates at the cold points above the coupling `β₀`, on
    the slices of the sides `16 * (S₀ * 32 ^ j)`, with the constant `c (j + 1)`.  NOT PROVED for
    any carrier at any anchor. -/
def ColdPointRatesFromHyp {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β₀ : ℝ) (S₀ : ℕ)
    (c : ℝ) : Prop :=
  ∀ j : ℕ, ∀ [NeZero (16 * (S₀ * 32 ^ j))] [NeZero (2 * (16 * (S₀ * 32 ^ j)))], ∀ B : ℝ,
    ∀ᶠ K : ℕ in atTop, ∀ β : ℝ, β₀ ≤ β → β ≤ B →
      polyAxis0Defect G C.rep β K (2 * (16 * (S₀ * 32 ^ j))) (slice4 (16 * (S₀ * 32 ^ j))) <
          Real.log (3 / 2) →
        GramSliceOneSidedRates G (slice4 (16 * (S₀ * 32 ^ j))) C.rep β K (c * ((j : ℝ) + 1))

/-- **RA2 (`unboundedCold_of_coldPointRates_from`).** (UNB) from one cold box and the rates at the
    cold points above its coupling, with a constant times the logarithm of the side.  The harmonic
    schedule from the anchor is inside the proof. -/
theorem unboundedCold_of_coldPointRates_from
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₀ c : ℝ} {S₀ : ℕ}
    (hβ₀ : 0 < β₀) (hS₀ : 0 < S₀) (hc : 0 < c)
    (hanchor : swapDefect4D G C.wilsonPlaq β₀ S₀ ≤ 1 / 80)
    (h : ColdPointRatesFromHyp G C β₀ S₀ c) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hstep : ∀ j : ℕ, harmonicSchedule β₀ c (j + 1) - harmonicSchedule β₀ c j =
      1 / (2 * c) * (1 / ((j : ℝ) + 1)) := harmonicSchedule_succ β₀ c
  have hmono : ∀ j : ℕ, harmonicSchedule β₀ c j ≤ harmonicSchedule β₀ c (j + 1) := fun j ↦ by
    have h1 := hstep j
    have hnn : 0 ≤ 1 / (2 * c) * (1 / ((j : ℝ) + 1)) := by positivity
    linarith
  have hb0 : 0 < harmonicSchedule β₀ c 0 := by
    rw [harmonicSchedule_zero]
    exact hβ₀
  have hge : ∀ j : ℕ, β₀ ≤ harmonicSchedule β₀ c j := fun j ↦ by
    induction j with
    | zero => rw [harmonicSchedule_zero]
    | succ j ih => exact le_trans ih (hmono j)
  have hSpos : ∀ j : ℕ, 0 < S₀ * 32 ^ j := fun j ↦ Nat.mul_pos hS₀ (by positivity)
  have hcold : ∀ j : ℕ, swapDefect4D G C.wilsonPlaq (harmonicSchedule β₀ c j) (S₀ * 32 ^ j) ≤
      1 / 80 := by
    refine cold_of_oneSided_rates_ladder_at_cold G C (harmonicSchedule β₀ c)
      (fun j ↦ c * ((j : ℝ) + 1)) (fun j ↦ S₀ * 32 ^ j) (by simpa using hS₀)
      (fun j ↦ by ring) hb0 hmono ?_ ?_ ?_
    · intro j
      rw [hstep j]
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have e : 2 * (c * ((j : ℝ) + 1) * (1 / (2 * c) * (1 / ((j : ℝ) + 1)))) = 1 := by
        field_simp
      rw [e]
    · rw [harmonicSchedule_zero]
      simpa using hanchor
    · intro j _ _ _
      filter_upwards [h j (harmonicSchedule β₀ c (j + 1))] with K hK β hβ hcβ
      exact hK β (le_trans (hge j) hβ.1) hβ.2 hcβ
  intro B
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp (tendsto_harmonicSchedule β₀ hc) B).exists
  exact ⟨harmonicSchedule β₀ c J, hJ, S₀ * 32 ^ J, hSpos J, hcold J⟩

/-- **RA3 (`su2_unboundedCold_of_coldPointRates_above_proved_window`).** For SU(2) with its
    fundamental carrier: there is a side `S₀ > 0` such that the rates at the cold points above the
    coupling `241 / 2000` (the end of the proved cold window, root 497), on the slices of the
    sides `16 * (S₀ * 32 ^ j)` with the constant `c (j + 1)`, give (UNB).  NOT PROVED: the
    hypothesis. -/
theorem su2_unboundedCold_of_coldPointRates_above_proved_window :
    ∃ S₀ : ℕ, 0 < S₀ ∧ ∀ c : ℝ, 0 < c →
      ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241 / 2000) S₀ c →
      UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) := by
  obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
  refine ⟨N₁ + 1, Nat.succ_pos N₁, fun c hc h ↦ ?_⟩
  exact unboundedCold_of_coldPointRates_from SU2Group su2GaugeCarrier (by norm_num)
    (Nat.succ_pos N₁) hc
    (hN₁ (N₁ + 1) (Nat.le_succ N₁) (241 / 2000) (by norm_num) le_rfl) h

end

end Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
