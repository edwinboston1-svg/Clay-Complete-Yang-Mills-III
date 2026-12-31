import Aperanton.ColdGainWindowFormAndForwardStepJoin4D

/-! Known answers of `ColdGainWindowFormAndForwardStepJoin4D`:
the library's G6 accepts the same hypothesis term as WJ5's carrier form; WJ3 for the zero
defect; the uniform gain through the window form to (UNB); CG3 recovered from WJ7 at depth 1;
depth 4 with the loss 41/3600; the control function. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D

/-- The library's G6 takes the hypothesis of WJ5b, term for term. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (h : WindowForwardStep (swapDefect4D G C.wilsonPlaq)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D.unboundedCold_of_window_forward_step
    G C h

/-- WJ3 for the zero defect, threshold `0`. -/
example : UnboundedCold (fun (_ : ℝ) (_ : ℕ) ↦ (0 : ℝ)) :=
  unboundedCold_of_coldGainOn (β₁ := 0)
    (fun _ ↦ ⟨1, one_pos, fun b _ _ _ ↦ ⟨b + 1, le_rfl, 1, one_pos, by norm_num⟩⟩)
    (le_refl (0 : ℝ)) ⟨1, one_pos, by norm_num⟩

/-- The uniform gain, through the window form, to (UNB). -/
example {A : ℝ → ℕ → ℝ} {β₁ δ : ℝ} (hδ : 0 < δ) (h : ColdGain A β₁ δ) {b₀ : ℝ}
    (hb₀ : β₁ ≤ b₀) (hc : ColdCoupling A b₀) : UnboundedCold A :=
  unboundedCold_of_coldGainOn (coldGainOn_of_coldGain hδ h) hb₀ hc

/-- CG3's loss `3 / 1600` is WJ7b at depth 1. -/
example {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {β₁ δ : ℝ} (e : ℝ → ℝ)
    (he : ∀ b : ℝ, β₁ ≤ b → e b ≤ 3 / 1600)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ N : ℕ, 0 < N → A b N ≤ W9Walk.aW 1 →
      ∃ b' : ℝ, b + δ ≤ b' ∧ ∃ N' : ℕ, 0 < N' ∧ A b' N' ≤ A b N + e b) :
    ColdGain A β₁ δ :=
  coldGain_of_additive_loss_at_depth IC 1 e
    (fun b hb ↦ by have h := he b hb; rw [W9Walk.aW_one]; linarith) hstep

/-- Depth 4 admits the loss `41 / 3600`. -/
example {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {β₁ δ : ℝ}
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ N : ℕ, 0 < N → A b N ≤ W9Walk.aW 4 →
      ∃ b' : ℝ, b + δ ≤ b' ∧ ∃ N' : ℕ, 0 < N' ∧ A b' N' ≤ A b N + 41 / 3600) :
    ColdGain A β₁ δ :=
  coldGain_of_additive_loss_at_depth IC 4 (fun _ ↦ 41 / 3600) (fun _ _ ↦ depth_four_loss) hstep

/-- The control: (UNB) holds and the exact-landing form fails. -/
example : UnboundedCold pointHot ∧ ¬ WindowForwardStep pointHot :=
  ⟨pointHot_separates.1, pointHot_separates.2.2⟩
