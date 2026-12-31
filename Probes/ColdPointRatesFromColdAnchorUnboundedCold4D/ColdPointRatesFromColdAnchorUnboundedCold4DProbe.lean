import Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D

/-! Known answers of `ColdPointRatesFromColdAnchorUnboundedCold4D` (section 32.10 of the
pair-tensor page): RA2 at the anchor of RC4 (the coupling `1 / (430 d)`, the side one); RA1 at a
lower end gives RA1 at every higher one; RA2 with the constant zero; RA3 read at its parts. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer: the anchor of RC4 (the coupling `1 / (430 d)`, the side one) is an anchor of
    RA2. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {c : ℝ} (hc : 0 < c)
    (h : ColdPointRatesFromHyp G C (1 / (430 * (d : ℝ))) 1 c) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hd : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  exact unboundedCold_of_coldPointRates_from G C (by positivity) one_pos hc
    (Aperanton.Psychrotes.carrier_cold_side_one C (le_refl _)) h

/-- Known answer: the statement at a lower end gives the statement at every higher one. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₀ β₁ c : ℝ} {S₀ : ℕ} (h01 : β₀ ≤ β₁)
    (h : ColdPointRatesFromHyp G C β₀ S₀ c) : ColdPointRatesFromHyp G C β₁ S₀ c := by
  intro j _ _ B
  filter_upwards [h j B] with K hK β hβ hB hc
  exact hK β (le_trans h01 hβ) hB hc

/-- Known answer: with the constant zero at every cold point above the anchor (no excited level
    approaches the vacuum where the box is cold), a cold anchor gives (UNB). -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₀ : ℝ} {S₀ : ℕ}
    (hβ₀ : 0 < β₀) (hS₀ : 0 < S₀)
    (hanchor : swapDefect4D G C.wilsonPlaq β₀ S₀ ≤ 1 / 80)
    (h0 : ∀ j : ℕ, ∀ [NeZero (16 * (S₀ * 32 ^ j))] [NeZero (2 * (16 * (S₀ * 32 ^ j)))], ∀ B : ℝ,
      ∀ᶠ K : ℕ in atTop, ∀ β : ℝ, β₀ ≤ β → β ≤ B →
        polyAxis0Defect G C.rep β K (2 * (16 * (S₀ * 32 ^ j))) (slice4 (16 * (S₀ * 32 ^ j))) <
            Real.log (3 / 2) →
          GramSliceOneSidedRates G (slice4 (16 * (S₀ * 32 ^ j))) C.rep β K 0) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine unboundedCold_of_coldPointRates_from G C hβ₀ hS₀ (c := 1) one_pos hanchor ?_
  intro j _ _ B
  filter_upwards [h0 j B] with K hK β hβ hB hc
  exact gramSliceOneSidedRates_mono G _ C.rep β K (by positivity) (hK β hβ hB hc)

/-- RA3 read at its parts: a positive side, and for every positive constant the implication. -/
example : ∃ S₀ : ℕ, 0 < S₀ ∧
    (ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241 / 2000) S₀ 1 →
      UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)) := by
  obtain ⟨S₀, hS₀, h⟩ := su2_unboundedCold_of_coldPointRates_above_proved_window
  exact ⟨S₀, hS₀, h 1 one_pos⟩

end
