import Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D

/-! Known answers of `OneSidedRatesWindowNoBudgetUnboundedCold4D`, as staked in section 29.5 of the
pair-tensor page before the first compile: RW3 read backwards (a carrier whose (UNB) fails refutes
the window form of the rates, so the hypothesis is not free); RW1b at equal constants; and the
normal form: the hypothesis gives itself with the constant `1 / (2 δ)`. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer 1: RW3 read backwards.  Where (UNB) fails, the window form of the rates fails. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hno : ¬ UnboundedCold (swapDefect4D G C.wilsonPlaq)) :
    ¬ OneSidedRatesWindowHyp G C (1 / (430 * (d : ℝ))) :=
  fun h ↦ hno (unboundedCold_of_oneSidedRatesWindow_above_strong_window G C h)

/-- Known answer 2: RW1b at equal constants is the identity. -/
example (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    {γ : ℝ} (h : GramSliceOneSidedRates G M R β K γ) : GramSliceOneSidedRates G M R β K γ :=
  gramSliceOneSidedRates_mono G M R β K le_rfl h

/-- The normal form: the hypothesis gives itself with the constant `1 / (2 δ)`, so it has one
    free number per window. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ}
    (h : OneSidedRatesWindowHyp G C β₁) :
    ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, β₁ ≤ b → b ≤ B →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, 3 ≤ N ∧ swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
          GramSliceOneSidedRates G (slice4 N) C.rep β K (1 / (2 * δ)) := by
  intro B
  obtain ⟨δ, γ, hδ, hγδ, hwin⟩ := h B
  refine ⟨δ, hδ, fun b hb hbB hc ↦ ?_⟩
  obtain ⟨N, hNZ, hN, hA, hK⟩ := hwin b hb hbB hc
  refine ⟨N, hNZ, hN, hA, hK.mono fun K hK β hβ ↦ ?_⟩
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  have hle : γ ≤ 1 / (2 * δ) := by
    rw [le_div_iff₀ h2δ]
    have e : γ * (2 * δ) = 2 * (γ * δ) := by ring
    rw [e]
    exact hγδ
  exact gramSliceOneSidedRates_mono G (slice4 N) C.rep β K hle (hK β hβ)

end
