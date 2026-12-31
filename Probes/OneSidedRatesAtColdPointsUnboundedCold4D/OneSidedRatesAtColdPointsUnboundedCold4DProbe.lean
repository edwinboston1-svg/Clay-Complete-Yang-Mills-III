import Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D

/-! Known answers of `OneSidedRatesAtColdPointsUnboundedCold4D`, as staked in sections 32.3 and
32.8 of the pair-tensor page: RNB1 of root 810 follows from RC1 in one line (its hypothesis is
the stronger one); CP2 at the doubled time; (UNB) from the constant zero at every cold point
above `1 / (430 d)`; the rates at EVERY coupling above the lower end give the rates at the cold
ones; the statement may be asked from a higher lower end.  (The first text of this module asked
the rates down to the coupling zero; 32.8 says why that statement is expected false.) -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.MovingTimeDefectOneSidedRatesRung4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer (i): RNB1 of root 810, whose hypothesis asks the rates at every coupling of the
    stretch, is RC1 with the coldness condition dropped. -/
example {d : ℕ} (R : ContUnitaryRep G d) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {b δ γ : ℝ}
    (hb : 0 < b) (hδ : 0 ≤ δ) (hγδ : 2 * (γ * δ) ≤ 1) (K n : ℕ) [NeZero n] [NeZero (2 * n)]
    (hn : 3 ≤ n)
    (hrates : ∀ β ∈ Set.Icc b (b + δ), GramSliceOneSidedRates G M R β K γ)
    (hcold : polyAxis0Defect G R b K n M < Real.log (3 / 2)) :
    polyAxis0Defect G R (b + δ) K (2 * n) M ≤ polyAxis0Defect G R b K n M :=
  polyAxis0Defect_moving_le_of_oneSided_at_cold G R M hb hδ hγδ K n hn
    (fun β hβ _ ↦ hrates β hβ) hcold

/-- Known answer (ii): CP2 at the doubled time. -/
example {I : Type*} [Fintype I] [DecidableEq I] {T : Matrix I I ℝ} (hT : T.IsHermitian)
    (hpsd : ∀ k, 0 ≤ hT.eigenvalues k) {i₁ : I} (hpos : 0 < hT.eigenvalues i₁)
    {t : ℝ} (ht : 3 ≤ t)
    (hcold : 2 * Real.log (∑ k, hT.eigenvalues k ^ t) -
      Real.log (∑ k, hT.eigenvalues k ^ (2 * t)) < Real.log (3 / 2)) :
    2 * Real.log (∑ k, hT.eigenvalues k ^ (2 * t)) -
        Real.log (∑ k, hT.eigenvalues k ^ (2 * (2 * t))) ≤
      2 * Real.log (∑ k, hT.eigenvalues k ^ t) - Real.log (∑ k, hT.eigenvalues k ^ (2 * t)) :=
  rpowDefect_le_of_cold hT hpsd hpos ht (by linarith) le_rfl hcold

/-- Known answer (iii): if at every cold point above `1 / (430 d)` no excited level approaches
    the vacuum (the constant zero), then (UNB). -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (h0 : ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)] [NeZero (2 * (16 * 32 ^ j))], ∀ B : ℝ,
      ∀ᶠ K : ℕ in atTop, ∀ β : ℝ, 1 / (430 * (d : ℝ)) ≤ β → β ≤ B →
        polyAxis0Defect G C.rep β K (2 * (16 * 32 ^ j)) (slice4 (16 * 32 ^ j)) <
            Real.log (3 / 2) →
          GramSliceOneSidedRates G (slice4 (16 * 32 ^ j)) C.rep β K 0) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine unboundedCold_of_coldPointRates G C (c := 1) one_pos ?_
  intro j _ _ B
  filter_upwards [h0 j B] with K hK β hβ hB hc
  exact gramSliceOneSidedRates_mono G _ C.rep β K (by positivity) (hK β hβ hB hc)

/-- Known answer (iv): the rates at EVERY coupling above the lower end give the rates at the
    cold ones. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ c : ℝ}
    (hall : ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)], ∀ B : ℝ, ∀ᶠ K : ℕ in atTop,
      ∀ β : ℝ, β₁ ≤ β → β ≤ B →
        GramSliceOneSidedRates G (slice4 (16 * 32 ^ j)) C.rep β K (c * ((j : ℝ) + 1))) :
    ColdPointRatesHyp G C β₁ c := by
  intro j _ _ B
  filter_upwards [hall j B] with K hK β hβ hB _
  exact hK β hβ hB

/-- Known answer (v): the statement at a lower end gives the statement at every higher one. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ β₂ c : ℝ} (h12 : β₁ ≤ β₂)
    (h : ColdPointRatesHyp G C β₁ c) : ColdPointRatesHyp G C β₂ c := by
  intro j _ _ B
  filter_upwards [h j B] with K hK β hβ hB hc
  exact hK β (le_trans h12 hβ) hB hc

end
