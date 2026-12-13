/-
  Aperanton/ColdGainOneTargetWeakCoupling4D.lean -- THE WEAK-COUPLING CONTRACTS READ AGAINST
  `LevelsHalve`: WHICH IMPLIES WHICH, AND ONE TARGET STATEMENT FOR THE WEAK-COUPLING LEG
  (CG1 TO CG8).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DR (staked before this module, commit 969568b677).  2026-12-05.

  (UNB) IS NOT PROVED.  Nothing here proves it.

  The contracts on file.  `SingleStep13AryRGContract` (`BalabanDefectDescent4D`): BACKWARD, at
  ALL boxes, the factor 13.  `UVDriftConeOnBetaStar` gives it (on file).  `InterfaceIRung3`
  (`MassGapChain`): FORWARD, at cold boxes, the factor 13.  `LevelsHalve` along a schedule
  (`LevelsHalvingUnboundedCold4D`): forward, at cold boxes, the side doubled.  No one of them
  implies another as it stands.  What they share is a consequence, `ColdGain`.

    CG1 `ColdCoupling`, `ColdGain`, `unboundedCold_of_coldGain`.
    CG2 `coldGain_of_unboundedCold`, `unboundedCold_iff_coldGain`.
    CG3 `doubled_margin`, `coldGain_of_forward_step`.
    CG4 `coldGain_of_rung3`.
    CG5 `coldGain_of_levelsHalve`.
    CG6 `cold_of_singleStep13_of_cold_next`; CG7 `coldGain_of_singleStep13_of_onto`.
    CG8 `carrier_unboundedCold_iff_coldGain_from_zero`.

  WHAT THIS IS NOT.  `ColdGain` above any coupling is proved for no group.  With one cold
  coupling given, `ColdGain` is equivalent to (UNB): naming it reduces nothing; it says what the
  weak-coupling leg must deliver, and that each contract on file is a sufficient mechanism.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LevelsHalvingUnboundedCold4D
import Aperanton.RungOrbitUnboundedCold4D
import Aperanton.BalabanDefectDescent4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.ColdGainOneTargetWeakCoupling4D

noncomputable section

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.BalabanDefectDescent4D

/-! ## Part 1. CG1, CG2: the one target and its equivalence with (UNB) -/

/-- Some box is cold at the coupling `b`. -/
abbrev ColdCoupling (A : ℝ → ℕ → ℝ) (b : ℝ) : Prop := ∃ N : ℕ, 0 < N ∧ A b N ≤ 1 / 80

/-- **THE ONE TARGET (`ColdGain`).** From every cold coupling at or above `β₁` there is a cold
    coupling at least `δ` further. The sides of the boxes play no part. -/
def ColdGain (A : ℝ → ℕ → ℝ) (β₁ δ : ℝ) : Prop :=
  ∀ b : ℝ, β₁ ≤ b → ColdCoupling A b → ∃ b' : ℝ, b + δ ≤ b' ∧ ColdCoupling A b'

/-- **CG1 (`unboundedCold_of_coldGain`).** The gain with `δ > 0` and one cold coupling at or
    above `β₁` give (UNB). -/
theorem unboundedCold_of_coldGain {A : ℝ → ℕ → ℝ} {β₁ δ : ℝ} (hδ : 0 < δ)
    (hgain : ColdGain A β₁ δ) {b₀ : ℝ} (hb₀ : β₁ ≤ b₀) (hcold : ColdCoupling A b₀) :
    UnboundedCold A := by
  have hwalk : ∀ n : ℕ, ∃ b : ℝ, b₀ + (n : ℝ) * δ ≤ b ∧ ColdCoupling A b := by
    intro n
    induction n with
    | zero => exact ⟨b₀, by simp, hcold⟩
    | succ n ih =>
      obtain ⟨b, hb, hc⟩ := ih
      have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
      obtain ⟨b', hb', hc'⟩ := hgain b (by linarith) hc
      refine ⟨b', ?_, hc'⟩
      push_cast
      linarith
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge ((B - b₀) / δ)
  obtain ⟨b, hb, N, hN, hA⟩ := hwalk n
  have h1 : B - b₀ ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn
  exact ⟨b, by linarith, N, hN, hA⟩

/-- **CG2a (`coldGain_of_unboundedCold`).** (UNB) gives the gain, for every threshold and every
    step. -/
theorem coldGain_of_unboundedCold {A : ℝ → ℕ → ℝ} (h : UnboundedCold A) (β₁ δ : ℝ) :
    ColdGain A β₁ δ := by
  intro b _ _
  obtain ⟨b', hb', N, hN, hA⟩ := h (b + δ)
  exact ⟨b', hb', N, hN, hA⟩

/-- **CG2b (`unboundedCold_iff_coldGain`).** With one cold coupling at or above `β₁` and
    `δ > 0`, (UNB) and the gain are equivalent. -/
theorem unboundedCold_iff_coldGain {A : ℝ → ℕ → ℝ} {β₁ δ : ℝ} (hδ : 0 < δ) {b₀ : ℝ}
    (hb₀ : β₁ ≤ b₀) (hcold : ColdCoupling A b₀) :
    UnboundedCold A ↔ ColdGain A β₁ δ :=
  ⟨fun h ↦ coldGain_of_unboundedCold h β₁ δ,
    fun h ↦ unboundedCold_of_coldGain hδ h hb₀ hcold⟩

/-! ## Part 2. CG3, CG4: the forward contracts give the gain -/

/-- A cold box has, at the doubled side, a defect of at most `17 / 1600`: the margin
    `3 / 1600`. -/
theorem doubled_margin {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {b : ℝ} {N : ℕ}
    (h : A b N ≤ 1 / 80) : A b (2 * N) ≤ 17 / 1600 := by
  have h0 := IC.hA_nonneg b N
  have hd := IC.hdoub b N h
  have hsq : (A b N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h68 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 68)
  have e : (68 : ℝ) * (1 / 80) ^ 2 = 17 / 1600 := by norm_num
  linarith

/-- **CG3 (`coldGain_of_forward_step`).** For a defect with the doubling law: a forward step at
    cold boxes, to ANY side, with a loss of at most `3 / 1600`, gives the gain. -/
theorem coldGain_of_forward_step {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {β₁ δ : ℝ}
    (e : ℝ → ℝ) (he : ∀ b : ℝ, β₁ ≤ b → e b ≤ 3 / 1600)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ M : ℕ, 0 < M → A b M ≤ 1 / 80 →
      ∃ b' : ℝ, b + δ ≤ b' ∧ ∃ M' : ℕ, 0 < M' ∧ A b' M' ≤ A b M + e b) :
    ColdGain A β₁ δ := by
  intro b hb hc
  obtain ⟨N, hN, hA⟩ := hc
  have h2 := doubled_margin IC hA
  obtain ⟨b', hb', M', hM', hA'⟩ :=
    hstep b hb (2 * N) (Nat.mul_pos two_pos hN) (by linarith)
  have hebd := he b hb
  exact ⟨b', hb', M', hM', by linarith⟩

/-- **CG4 (`coldGain_of_rung3`).** The library's forward contract `InterfaceIRung3`, with a gain
    `b + δ ≤ step b` and a loss of at most `3 / 1600` at every coupling, gives the gain. -/
theorem coldGain_of_rung3 {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {β_UV δ : ℝ}
    (R3 : InterfaceIRung3 A β_UV)
    (hgain : ∀ b : ℝ, β_UV ≤ b → b + δ ≤ R3.step b)
    (he : ∀ b : ℝ, β_UV ≤ b → R3.ε b ≤ 3 / 1600) :
    ColdGain A β_UV δ :=
  coldGain_of_forward_step IC R3.ε he fun b hb M hM hA ↦
    ⟨R3.step b, hgain b hb, 13 * M, Nat.mul_pos (by norm_num) hM, R3.hR3 b M hb hA⟩

/-! ## Part 3. CG5: `LevelsHalve` gives the gain -/

/-- **CG5 (`coldGain_of_levelsHalve`).** If at every coupling `b ≥ β₁` and every side whose box
    is at most `aW 4`, the levels of the slice keep at least half their gap between `b` and
    `b + δ` (at every large truncation), the Wilson defect has the gain. -/
theorem coldGain_of_levelsHalve (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hlev : ∀ b : ℝ, β₁ ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ := by
  intro b hb hc
  obtain ⟨M, hM, hA⟩ := hc
  have h4 := W9Walk.lemma_W1 C.interfaceICrit_swapDefect4D b M hA 4
  have hN : 0 < 2 ^ 4 * M := Nat.mul_pos (by norm_num) hM
  have : NeZero (2 ^ 4 * M) := ⟨hN.ne'⟩
  have hb0 : 0 ≤ b := le_trans hβ₁ hb
  have hcomp : ∀ᶠ K : ℕ in atTop,
      normTrace G (slice4 (2 ^ 4 * M)) C.rep (b + δ) K (2 * (2 ^ 4 * M)) ≤
        normTrace G (slice4 (2 ^ 4 * M)) C.rep b K (2 ^ 4 * M) + 0 :=
    (hlev b hb (2 ^ 4 * M) h4).mono fun K hK ↦ by
      have h := normTrace_double_le_of_levelsHalve G (slice4 (2 ^ 4 * M)) C.rep hK (2 ^ 4 * M)
      linarith
  have hrung : swapDefect4D G C.wilsonPlaq (b + δ) (2 * (2 ^ 4 * M)) ≤ 1 / 80 :=
    swapDefect4D_rung_of_additive_trace_slack G C.rep hb0 (by linarith) (2 ^ 4 * M)
      (le_trans h4 aW_four_le) (by norm_num) hcomp
  exact ⟨b + δ, le_rfl, 2 * (2 ^ 4 * M), Nat.mul_pos two_pos hN, hrung⟩

/-! ## Part 4. CG6, CG7: what the backward contract gives -/

/-- **CG6 (`cold_of_singleStep13_of_cold_next`).** The backward contract: a box with margin at
    the coupling `bNext b` gives a cold box at `b`, at thirteen times the side. -/
theorem cold_of_singleStep13_of_cold_next {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV) {b : ℝ} (hb : β_UV < b) {M : ℕ} (hM : 0 < M)
    (h : swapDefect4D G C.wilsonPlaq (S.bNext b) M + S.C_step * Real.exp (-S.κ * b) ≤ 1 / 80) :
    swapDefect4D G C.wilsonPlaq b (13 * M) ≤ 1 / 80 :=
  le_trans (S.hone_step_defect b hb M hM) h

/-- **CG7 (`coldGain_of_singleStep13_of_onto`).** The backward contract gives the gain under one
    more condition: its coupling map is ONTO the couplings at or above `β₁`, with the gain. -/
theorem coldGain_of_singleStep13_of_onto {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV) {β₁ δ : ℝ} (hβ₁ : β_UV ≤ β₁) (hδ : 0 < δ)
    (honto : ∀ b' : ℝ, β₁ ≤ b' → ∃ b : ℝ, b' + δ ≤ b ∧ S.bNext b = b')
    (herr : ∀ b : ℝ, β₁ ≤ b → S.C_step * Real.exp (-S.κ * b) ≤ 3 / 1600) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ := by
  intro b' hb' hc
  obtain ⟨N, hN, hA⟩ := hc
  have h2 := doubled_margin C.interfaceICrit_swapDefect4D hA
  obtain ⟨b, hb, hnext⟩ := honto b' hb'
  have hbUV : β_UV < b := by linarith
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have h13 := S.hone_step_defect b hbUV (2 * N) h2N
  rw [hnext] at h13
  have herrb := herr b (by linarith)
  exact ⟨b, hb, 13 * (2 * N), Nat.mul_pos (by norm_num) h2N, by linarith⟩

/-! ## Part 5. CG8: for a carrier the coupling `0` is cold -/

/-- **CG8 (`carrier_unboundedCold_iff_coldGain_from_zero`).** For the Wilson defect of a
    carrier, (UNB) is equivalent to the gain from the coupling `0`, for any `δ > 0`. -/
theorem carrier_unboundedCold_iff_coldGain_from_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {δ : ℝ} (hδ : 0 < δ) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ↔
      ColdGain (swapDefect4D G C.wilsonPlaq) 0 δ :=
  unboundedCold_iff_coldGain hδ le_rfl
    ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩

end

end Aperanton.ColdGainOneTargetWeakCoupling4D
