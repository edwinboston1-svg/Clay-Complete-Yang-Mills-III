/-
  Aperanton/ColdGainWindowFormAndForwardStepJoin4D.lean -- THE GAIN JOINED TO THE FORWARD-STEP
  ROW THE LIBRARY ALREADY HELD (G6), IN ONE WINDOW FORM THAT IS EQUIVALENT TO (UNB)
  (WJ1 TO WJ8).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DS (staked before this module, commit 40ad646b65).  2026-12-05.

  (UNB) IS NOT PROVED.  Nothing here proves it.

  On file before `ColdGainOneTargetWeakCoupling4D`: G6 `unboundedCold_of_window_forward_step`
  (a forward step between cold couplings, the step allowed to depend on the window, exact
  landing, for carriers, proved through the dichotomy), and Theorem W's `rung_of_additive_loss`
  at any depth.  This module joins them to the gain.

    WJ1 `ColdGainOn`, `coldGainOn_of_coldGain`.
    WJ2 `WindowForwardStep`, `coldGainOn_of_windowForwardStep`.
    WJ3 `unboundedCold_of_coldGainOn`.
    WJ4 `coldGainOn_of_unboundedCold`, `unboundedCold_iff_coldGainOn`.
    WJ5 `unboundedCold_of_windowForwardStep`, `carrier_unboundedCold_of_windowForwardStep`.
    WJ6 `pointHot`, `pointHot_separates`.
    WJ7 `coldGain_of_rung_at_depth`, `coldGain_of_additive_loss_at_depth`, `depth_four_loss`.
    WJ8 `mem_coldCouplings_iff_coldCoupling`.

  WHAT THIS IS NOT.  `ColdGainOn` above any coupling is proved for no group.  With one cold
  coupling it is equivalent to (UNB): it is the target, not a reduction of it.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdGainOneTargetWeakCoupling4D
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.ColdGainWindowFormAndForwardStepJoin4D

noncomputable section

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.ColdGainOneTargetWeakCoupling4D

/-! ## Part 1. WJ1, WJ2: the window form, and the two forms that give it -/

/-- **THE WINDOW FORM OF THE GAIN (`ColdGainOn`).** For every bound `B` there is a step
    `δ > 0` such that every cold coupling `b` with `β₁ ≤ b ≤ B` has a cold coupling at or beyond
    `b + δ`. The step may depend on the window; the landing is free. -/
def ColdGainOn (A : ℝ → ℕ → ℝ) (β₁ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, β₁ ≤ b → b ≤ B → ColdCoupling A b →
    ∃ b' : ℝ, b + δ ≤ b' ∧ ColdCoupling A b'

/-- **WJ1 (`coldGainOn_of_coldGain`).** The uniform gain gives the window form. -/
theorem coldGainOn_of_coldGain {A : ℝ → ℕ → ℝ} {β₁ δ : ℝ} (hδ : 0 < δ)
    (h : ColdGain A β₁ δ) : ColdGainOn A β₁ :=
  fun _ ↦ ⟨δ, hδ, fun b hb _ hc ↦ h b hb hc⟩

/-- The hypothesis of the library's G6 (`unboundedCold_of_window_forward_step`), for a general
    defect function: for every bound `B` a step `δ > 0` such that every cold coupling `β ≤ B`
    has `β + δ` cold. The landing is exact. -/
def WindowForwardStep (A : ℝ → ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, β ≤ B → ColdCoupling A β → ColdCoupling A (β + δ)

/-- **WJ2 (`coldGainOn_of_windowForwardStep`).** G6's hypothesis gives the window form, at
    every threshold. -/
theorem coldGainOn_of_windowForwardStep {A : ℝ → ℕ → ℝ} (h : WindowForwardStep A) (β₁ : ℝ) :
    ColdGainOn A β₁ := by
  intro B
  obtain ⟨δ, hδ, hs⟩ := h B
  exact ⟨δ, hδ, fun b _ hbB hc ↦ ⟨b + δ, le_rfl, hs b hbB hc⟩⟩

/-! ## Part 2. WJ3, WJ4: the window form is equivalent to (UNB) -/

/-- **WJ3 (`unboundedCold_of_coldGainOn`).** The window form and one cold coupling at or above
    the threshold give (UNB), for every defect function. No dichotomy, no openness: were (UNB)
    false, every cold coupling would lie below one bound, and the walk in steps of that
    window's `δ` passes the bound. -/
theorem unboundedCold_of_coldGainOn {A : ℝ → ℕ → ℝ} {β₁ : ℝ} (hgain : ColdGainOn A β₁)
    {b₀ : ℝ} (hb₀ : β₁ ≤ b₀) (hcold : ColdCoupling A b₀) : UnboundedCold A := by
  by_contra hU
  have hU' : ∃ B : ℝ, ∀ β : ℝ, B ≤ β → ∀ N : ℕ, 0 < N → 1 / 80 < A β N := by
    by_contra hne
    apply hU
    intro B
    by_contra hB
    apply hne
    refine ⟨B, fun β hβ N hN ↦ ?_⟩
    by_contra hle
    exact hB ⟨β, hβ, N, hN, not_lt.mp hle⟩
  obtain ⟨B, hB⟩ := hU'
  have hlt : ∀ b : ℝ, ColdCoupling A b → b < B := by
    rintro b ⟨N, hN, hA⟩
    by_contra hge
    exact absurd hA (not_le.mpr (hB b (not_lt.mp hge) N hN))
  obtain ⟨δ, hδ, hstep⟩ := hgain B
  have hwalk : ∀ n : ℕ, ∃ b : ℝ, b₀ + (n : ℝ) * δ ≤ b ∧ ColdCoupling A b := by
    intro n
    induction n with
    | zero => exact ⟨b₀, by simp, hcold⟩
    | succ n ih =>
      obtain ⟨b, hb, hc⟩ := ih
      have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
      obtain ⟨b', hb', hc'⟩ := hstep b (by linarith) (hlt b hc).le hc
      refine ⟨b', ?_, hc'⟩
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((B - b₀) / δ)
  obtain ⟨b, hb, hc⟩ := hwalk n
  have h1 : B - b₀ ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn
  have h2 := hlt b hc
  linarith

/-- **WJ4a (`coldGainOn_of_unboundedCold`).** (UNB) gives the window form at every threshold. -/
theorem coldGainOn_of_unboundedCold {A : ℝ → ℕ → ℝ} (h : UnboundedCold A) (β₁ : ℝ) :
    ColdGainOn A β₁ := by
  intro _
  refine ⟨1, one_pos, fun b _ _ _ ↦ ?_⟩
  obtain ⟨b', hb', N, hN, hA⟩ := h (b + 1)
  exact ⟨b', hb', N, hN, hA⟩

/-- **WJ4b (`unboundedCold_iff_coldGainOn`).** With one cold coupling at or above the
    threshold, (UNB) and the window form are equivalent. -/
theorem unboundedCold_iff_coldGainOn {A : ℝ → ℕ → ℝ} {β₁ b₀ : ℝ} (hb₀ : β₁ ≤ b₀)
    (hcold : ColdCoupling A b₀) : UnboundedCold A ↔ ColdGainOn A β₁ :=
  ⟨fun h ↦ coldGainOn_of_unboundedCold h β₁, fun h ↦ unboundedCold_of_coldGainOn h hb₀ hcold⟩

/-! ## Part 3. WJ5: the library's G6 again, by a second proof -/

/-- **WJ5a (`unboundedCold_of_windowForwardStep`).** G6's hypothesis and one cold coupling give
    (UNB), for every defect function. -/
theorem unboundedCold_of_windowForwardStep {A : ℝ → ℕ → ℝ} (h : WindowForwardStep A)
    {b₀ : ℝ} (hcold : ColdCoupling A b₀) : UnboundedCold A :=
  unboundedCold_of_coldGainOn (coldGainOn_of_windowForwardStep h b₀) le_rfl hcold

/-- **WJ5b (`carrier_unboundedCold_of_windowForwardStep`).** For a gauge carrier: the statement
    of the library's G6, proved without the dichotomy. -/
theorem carrier_unboundedCold_of_windowForwardStep (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (h : WindowForwardStep (swapDefect4D G C.wilsonPlaq)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_windowForwardStep h (b₀ := 0)
    ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩

/-! ## Part 4. WJ6: the exact landing is not necessary -/

/-- A control: hot at the one coupling `1`, cold at every other coupling, at every side. -/
def pointHot : ℝ → ℕ → ℝ := fun β _ ↦ if β = 1 then 1 else 0

theorem coldCoupling_pointHot_iff (b : ℝ) : ColdCoupling pointHot b ↔ b ≠ 1 := by
  constructor
  · rintro ⟨N, _, hA⟩ hb
    simp only [pointHot, hb, ite_true] at hA
    norm_num at hA
  · intro hb
    refine ⟨1, one_pos, ?_⟩
    simp only [pointHot, hb, ite_false]
    norm_num

/-- **WJ6 (`pointHot_separates`).** The control has (UNB) and the window form, and the
    exact-landing form fails for it: the exact landing is sufficient and not necessary. -/
theorem pointHot_separates :
    UnboundedCold pointHot ∧ ColdGainOn pointHot 0 ∧ ¬ WindowForwardStep pointHot := by
  have hU : UnboundedCold pointHot := by
    intro B
    have h2 : max B 2 ≠ 1 := by
      have := le_max_right B 2
      intro h
      linarith
    obtain ⟨N, hN, hA⟩ := (coldCoupling_pointHot_iff _).mpr h2
    exact ⟨max B 2, le_max_left B 2, N, hN, hA⟩
  refine ⟨hU, coldGainOn_of_unboundedCold hU 0, ?_⟩
  intro h
  obtain ⟨δ, hδ, hs⟩ := h 1
  have hc : ColdCoupling pointHot (1 - δ) :=
    (coldCoupling_pointHot_iff _).mpr (by intro h1; linarith)
  have h1 := (coldCoupling_pointHot_iff _).mp (hs (1 - δ) (by linarith) hc)
  exact h1 (by ring)

/-! ## Part 5. WJ7: a forward step at any depth of the doubling law -/

/-- **WJ7a (`coldGain_of_rung_at_depth`).** For a defect with the doubling law and any depth
    `k`: if at every coupling above the threshold every box under `aW k` has a cold coupling at
    least `δ` further, the gain holds. (A cold box is under `aW k` after `k` doublings.) -/
theorem coldGain_of_rung_at_depth {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (k : ℕ)
    {β₁ δ : ℝ}
    (hrung : ∀ b : ℝ, β₁ ≤ b → ∀ N : ℕ, 0 < N → A b N ≤ W9Walk.aW k →
      ∃ b' : ℝ, b + δ ≤ b' ∧ ColdCoupling A b') :
    ColdGain A β₁ δ := by
  rintro b hb ⟨M, hM, hA⟩
  exact hrung b hb (2 ^ k * M) (Nat.mul_pos (pow_pos two_pos k) hM)
    (W9Walk.lemma_W1 IC b M hA k)

/-- **WJ7b (`coldGain_of_additive_loss_at_depth`).** The same from an additive loss of at most
    `1 / 80 - aW k` on the boxes under `aW k`, to any side. -/
theorem coldGain_of_additive_loss_at_depth {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (k : ℕ)
    {β₁ δ : ℝ} (e : ℝ → ℝ) (he : ∀ b : ℝ, β₁ ≤ b → e b ≤ 1 / 80 - W9Walk.aW k)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ N : ℕ, 0 < N → A b N ≤ W9Walk.aW k →
      ∃ b' : ℝ, b + δ ≤ b' ∧ ∃ N' : ℕ, 0 < N' ∧ A b' N' ≤ A b N + e b) :
    ColdGain A β₁ δ :=
  coldGain_of_rung_at_depth IC k fun b hb N hN hA ↦ by
    obtain ⟨b', hb', N', hN', hA'⟩ := hstep b hb N hN hA
    have hebd := he b hb
    exact ⟨b', hb', N', hN', by linarith⟩

/-- **WJ7c (`depth_four_loss`).** At depth 4 a loss of `41 / 3600` is admitted. -/
theorem depth_four_loss : (41 / 3600 : ℝ) ≤ 1 / 80 - W9Walk.aW 4 := by
  have h := aW_four_le
  linarith

/-! ## Part 6. WJ8: the library's set of cold couplings -/

/-- **WJ8 (`mem_coldCouplings_iff_coldCoupling`).** For a gauge carrier, a coupling is in the
    library's `coldCouplings C` exactly when it is a cold coupling of the Wilson defect. -/
theorem mem_coldCouplings_iff_coldCoupling {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (b : ℝ) :
    b ∈ coldCouplings C ↔ ColdCoupling (swapDefect4D G C.wilsonPlaq) b :=
  Iff.rfl

end

end Aperanton.ColdGainWindowFormAndForwardStepJoin4D
