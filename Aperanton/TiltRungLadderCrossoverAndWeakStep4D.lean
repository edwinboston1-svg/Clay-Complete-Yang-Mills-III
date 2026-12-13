/-
  Aperanton/TiltRungLadderCrossoverAndWeakStep4D.lean -- HYPOTHESIS 1 AS RUNGS OF ONE NAMED
  KIND: THE STRETCH X AS A FINITE LADDER, THE WEAK STEP W AS ONE FAMILY (TR1 TO TR6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DW (staked before this module, commit d59dd79367).  2026-12-05.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  A rung between two couplings is the step of `ColdTiltTransferBetweenTwoWeightPairs4D`:
  Wilson's theories at the two couplings, each blocked along a list of sharpnesses, compared
  at the cold tilts on one coarse side.

    TR1 `TiltRung`, `coldCoupling_of_tiltRung`.
    TR2 `coldGain_of_tiltRungs`.
    TR3 `coldCoupling_of_tiltLadder`.
    TR4 `unboundedCold_of_tiltLadder_and_weak_rungs`.
    TR5 `unboundedCold_of_tiltLadder_from_strong_window`.
    TR6 `coldCoupling_iff_blocked_mem_allCold`.

  WHAT THIS IS NOT.  No rung is proved at any coupling above the strong-coupling window.  TR1
  to TR5 are welds.  TR6 says that a chain of classes with a free class is the statement
  itself.  The ladder is the pattern of the library's Theorem W with the rung of root 804.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.TiltRungLadderCrossoverAndWeakStep4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

noncomputable section

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. TR1: the rung -/

/-- **TR1 (`TiltRung`).** A rung from the coupling `b` to the coupling `b'`: a coarse side `M`,
    two lists of sharpnesses and a loss `ε ≥ 0`, such that the box of the side `2 ^ n₀ * M` at
    `b` plus `ε` is under `1 / 80`, and Wilson's theory at `b` blocked along the first list and
    Wilson's theory at `b'` blocked along the second satisfy the bound at the cold tilts on the
    side `M`. -/
def TiltRung {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (b b' : ℝ) : Prop :=
  ∃ M : ℕ, ∃ _ : NeZero M, ∃ as₀ as₁ : List ℝ, ∃ ε : ℝ, 0 ≤ ε ∧
    swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) + ε < 1 / 80 ∧
    PairTiltBoundAtCold G
      (blockAlong G C.continuous_wilsonPlaq as₀
        (wilsonTheory G C.continuous_wilsonPlaq b) M)
      (blockAlong G C.continuous_wilsonPlaq as₁
        (wilsonTheory G C.continuous_wilsonPlaq b') M) ε (1 / 80)

/-- **TR1 (`coldCoupling_of_tiltRung`).** One rung gives a cold coupling at its upper end. -/
theorem coldCoupling_of_tiltRung {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (h : TiltRung G C b b') :
    ColdCoupling (swapDefect4D G C.wilsonPlaq) b' := by
  obtain ⟨M, hM, as₀, as₁, ε, hε, hgap, hbnd⟩ := h
  have hP := posTheory_blockAlong G C.continuous_wilsonPlaq as₀
    (posTheory_wilsonTheory G C.continuous_wilsonPlaq b) M
  have hQ := posTheory_blockAlong G C.continuous_wilsonPlaq as₁
    (posTheory_wilsonTheory G C.continuous_wilsonPlaq b') M
  have e0 : pairDefect G (blockAlong G C.continuous_wilsonPlaq as₀
      (wilsonTheory G C.continuous_wilsonPlaq b) M) =
      swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) :=
    (theoryDefect_blockAlong G C.continuous_wilsonPlaq as₀
      (wilsonTheory G C.continuous_wilsonPlaq b) M).trans
      (theoryDefect_wilsonTheory G C.continuous_wilsonPlaq hb (2 ^ as₀.length * M))
  have e1 : pairDefect G (blockAlong G C.continuous_wilsonPlaq as₁
      (wilsonTheory G C.continuous_wilsonPlaq b') M) =
      swapDefect4D G C.wilsonPlaq b' (2 ^ as₁.length * M) :=
    (theoryDefect_blockAlong G C.continuous_wilsonPlaq as₁
      (wilsonTheory G C.continuous_wilsonPlaq b') M).trans
      (theoryDefect_wilsonTheory G C.continuous_wilsonPlaq hb' (2 ^ as₁.length * M))
  have h := pairDefect_le_of_pairTiltBoundAtCold G _ _ hP.1 hP.2 hQ.1 hQ.2 hε
    (by rw [e0]; exact hgap) hbnd
  rw [e0, e1] at h
  exact ⟨2 ^ as₁.length * M,
    Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero (NeZero.ne M)), by linarith⟩

/-! ## Part 2. TR2, TR3: the weak step and the stretch, in the name of the rung -/

/-- **TR2 (`coldGain_of_tiltRungs`). THE WEAK STEP W.** A rung from `b` to `b + δ` at every
    cold coupling `b ≥ β₁` gives the gain. -/
theorem coldGain_of_tiltRungs {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (h : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      TiltRung G C b (b + δ)) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ := by
  intro b hb hc
  have hb0 : 0 ≤ b := le_trans hβ₁ hb
  exact ⟨b + δ, le_rfl, coldCoupling_of_tiltRung G C hb0 (by linarith) (h b hb hc)⟩

/-- **TR3 (`coldCoupling_of_tiltLadder`). THE STRETCH X.** Couplings `b 0, b 1, …`, the first
    one cold, and for every `j < J` a rung from `b j` to `b (j + 1)` asked on the condition
    that `b j` is cold: then `b J` is cold. A finite list of `J` statements of one kind. -/
theorem coldCoupling_of_tiltLadder {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hcold : ColdCoupling (swapDefect4D G C.wilsonPlaq) (b 0)) :
    ∀ J : ℕ, (∀ j < J, ColdCoupling (swapDefect4D G C.wilsonPlaq) (b j) →
      TiltRung G C (b j) (b (j + 1))) →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) (b J) := by
  intro J
  induction J with
  | zero =>
    intro _
    exact hcold
  | succ J ih =>
    intro hrung
    have hJ := ih fun j hj ↦ hrung j (Nat.lt_succ_of_lt hj)
    exact coldCoupling_of_tiltRung G C (hb J) (hb (J + 1))
      (hrung J (Nat.lt_succ_self J) hJ)

/-! ## Part 3. TR4, TR5: X and W together -/

/-- **TR4 (`unboundedCold_of_tiltLadder_and_weak_rungs`).** A ladder of `J` conditional rungs
    from a cold coupling, and above its top a rung of the step `δ > 0` at every cold coupling:
    (UNB). -/
theorem unboundedCold_of_tiltLadder_and_weak_rungs {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hcold : ColdCoupling (swapDefect4D G C.wilsonPlaq) (b 0)) (J : ℕ)
    (hX : ∀ j < J, ColdCoupling (swapDefect4D G C.wilsonPlaq) (b j) →
      TiltRung G C (b j) (b (j + 1)))
    {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ c : ℝ, b J ≤ c → ColdCoupling (swapDefect4D G C.wilsonPlaq) c →
      TiltRung G C c (c + δ)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_coldGain hδ (coldGain_of_tiltRungs G C (hb J) hδ.le hW) le_rfl
    (coldCoupling_of_tiltLadder G C b hb hcold J hX)

/-- **TR5 (`unboundedCold_of_tiltLadder_from_strong_window`).** The same with the first
    coupling `1 / (430 d)`, which is cold for every carrier: nothing is left but rungs. -/
theorem unboundedCold_of_tiltLadder_from_strong_window {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hb0 : b 0 = 1 / (430 * (d : ℝ))) (J : ℕ)
    (hX : ∀ j < J, ColdCoupling (swapDefect4D G C.wilsonPlaq) (b j) →
      TiltRung G C (b j) (b (j + 1)))
    {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ c : ℝ, b J ≤ c → ColdCoupling (swapDefect4D G C.wilsonPlaq) c →
      TiltRung G C c (c + δ)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hcold : ColdCoupling (swapDefect4D G C.wilsonPlaq) (b 0) := by
    rw [hb0]
    exact coldCoupling_strong_window G C
  exact unboundedCold_of_tiltLadder_and_weak_rungs G C b hb hcold J hX hδ hW

/-! ## Part 4. TR6: a chain of classes with a free class is the statement itself -/

/-- **TR6 (`coldCoupling_iff_blocked_mem_allCold`).** A coupling is cold exactly when Wilson's
    theory at it, blocked along some list, lies in the class of all theories cold at some
    side. So a chain of classes reduces nothing unless each class is fixed by conditions of
    its own. -/
theorem coldCoupling_iff_blocked_mem_allCold {s : G → ℝ} (hs : Continuous s) {β : ℝ}
    (hβ : 0 ≤ β) :
    ColdCoupling (swapDefect4D G s) β ↔
      ∃ L : ℕ, ∃ _ : NeZero L, ∃ as : List ℝ,
        blockAlong G hs as (wilsonTheory G hs β) ∈
          {T : SideTheory G | theoryDefect G T L ≤ 1 / 80} := by
  constructor
  · rintro ⟨N, hN, hA⟩
    have hNz : NeZero N := ⟨hN.ne'⟩
    refine ⟨N, hNz, [], ?_⟩
    change theoryDefect G (wilsonTheory G hs β) N ≤ 1 / 80
    rw [theoryDefect_wilsonTheory G hs hβ N]
    exact hA
  · rintro ⟨L, hL, as, hmem⟩
    have e := (theoryDefect_blockAlong G hs as (wilsonTheory G hs β) L).trans
      (theoryDefect_wilsonTheory G hs hβ (2 ^ as.length * L))
    refine ⟨2 ^ as.length * L,
      Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero (NeZero.ne L)), ?_⟩
    rw [← e]
    exact hmem

end

end Aperanton.TiltRungLadderCrossoverAndWeakStep4D
