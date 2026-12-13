/-
  Aperanton/StapledStepAtColdTiltsAndSelfResettingGain4D.lean -- ACT (d), THE TRANSFER, ASKED AT
  THE COLD TILTS ALONE; AND THE GAIN FROM SUCH STEPS WITH NO SUMMABILITY (TC1 TO TC6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DT (staked before this module, commit 9ffb30d0c9).  2026-12-05.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  On file: `CovariantStapledBlockGauge4D.swapDefect4D_le_of_stapled_tilted_shift` takes the
  bound of the tilted means of the polymer remainder along the WHOLE tilt `[0, 1]`
  (`GradedBridgeReduction4D.StapledStepBound`, named there the whole of the open content).
  Here the bound is asked only at the tilts where the tilted pair is still under a bar.

    TC1 `tiltDefect`, `tiltSlope`, `hasDerivAt_tiltDefect`.
    TC2 `tiltDefect_zero`, `tiltDefect_one`.
    TC3 `StapledStepBoundAtCold`, `stapledStepBoundAtCold_of_stapledStepBound`.
    TC4 `swapDefect4D_le_of_stapledStepBoundAtCold`.
    TC5 `coldGain_of_stapled_steps_at_cold_tilts`.
    TC6 `unboundedCold_of_stapled_steps_at_cold_tilts`.

  WHAT THIS IS NOT.  `StapledStepBoundAtCold` is proved at no coupling above the
  strong-coupling window, here or in any module of the library.  TC4 to TC6 are welds: they say
  that the open content need only be proved where the pair is cold.  Every row holds for every
  compact group with a carrier.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GradedBridgeReduction4D
import Aperanton.ColdGainWindowFormAndForwardStepJoin4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D

noncomputable section

/-- `2 * L` is not zero when `L` is not. -/
local instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. TC1, TC2: the tilted pair, its defect and its slope -/

/-- The polymer remainder of the stapled kernel on the half box: fine side `2 L` at the
    coupling `β`, coarse side `L` at the reference coupling `b`. -/
abbrev remHalf (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] :
    (Link4D (boxHalf4D L) → G) → ℝ :=
  polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b

/-- The same on the full box. -/
abbrev remFull (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] :
    (Link4D (boxFull4D L) → G) → ℝ :=
  polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b

/-- **TC1.** The defect of the tilted pair at the tilt `t`: the pair of weights "Wilson at `b`
    times `exp (t R)`" on the half and on the full box of the side `L`. -/
def tiltDefect (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  swapDefect4D G s b L +
    ((2 * Real.log (tiltedPartition4D G s b (remHalf G s a β b L) t) -
        Real.log (tiltedPartition4D G s b (remFull G s a β b L) t)) -
      (2 * Real.log (tiltedPartition4D G s b (remHalf G s a β b L) 0) -
        Real.log (tiltedPartition4D G s b (remFull G s a β b L) 0)))

/-- **TC1.** The slope of the tilted defect: twice the tilted mean of the remainder on the half
    box minus its tilted mean on the full box (the left side of `StapledStepBound`). -/
def tiltSlope (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  2 * tiltedExpect4D G s b (remHalf G s a β b L) t (remHalf G s a β b L) -
    tiltedExpect4D G s b (remFull G s a β b L) t (remFull G s a β b L)

/-- **TC1 (`hasDerivAt_tiltDefect`).** The tilted defect has the tilted slope as its derivative
    at every tilt. -/
theorem hasDerivAt_tiltDefect {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ) [NeZero L]
    (t : ℝ) : HasDerivAt (tiltDefect G s a β b L) (tiltSlope G s a β b L t) t := by
  have hRh := (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
    hs a β b).1
  have hRf := (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
    hs a β b).1
  have h2 : HasDerivAt (fun y : ℝ ↦ swapDefect4D G s b L +
      ((2 * Real.log (tiltedPartition4D G s b (remHalf G s a β b L) y) -
          Real.log (tiltedPartition4D G s b (remFull G s a β b L) y)) -
        (2 * Real.log (tiltedPartition4D G s b (remHalf G s a β b L) 0) -
          Real.log (tiltedPartition4D G s b (remFull G s a β b L) 0))))
      (2 * tiltedExpect4D G s b (remHalf G s a β b L) t (remHalf G s a β b L) -
        tiltedExpect4D G s b (remFull G s a β b L) t (remFull G s a β b L)) t :=
    ((((hasDerivAt_log_tiltedPartition4D G hs b hRh t).const_mul 2).sub
      (hasDerivAt_log_tiltedPartition4D G hs b hRf t)).sub_const _).const_add _
  exact h2

/-- **TC2a (`tiltDefect_zero`).** At the tilt `0` the tilted defect is the coarse defect. -/
theorem tiltDefect_zero (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] :
    tiltDefect G s a β b L 0 = swapDefect4D G s b L := by
  simp only [tiltDefect, sub_self, add_zero]

/-- **TC2b (`tiltDefect_one`).** At the tilt `1` the tilted defect is the fine defect at `β` on
    the doubled side. -/
theorem tiltDefect_one {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β)
    (hb : 0 ≤ b) (L : ℕ) [NeZero L] :
    tiltDefect G s a β b L 1 = swapDefect4D G s β (2 * L) := by
  obtain ⟨hRh_cont, hRh_id⟩ := exp_polymerRem_stapled G
    (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b
  obtain ⟨hRf_cont, hRf_id⟩ := exp_polymerRem_stapled G
    (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b
  have hZh_pos := wilsonPartition4D_pos G hs b (boxHalf4D L)
  have hZf_pos := wilsonPartition4D_pos G hs b (boxFull4D L)
  have hZ1h_pos := tiltedPartition4D_pos G hs b hRh_cont 1
  have hZ1f_pos := tiltedPartition4D_pos G hs b hRf_cont 1
  have hexp_h : ymExpect4D G s b (boxHalf4D L)
        (decoration G (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a)
          s β b) =
      tiltedPartition4D G s b (remHalf G s a β b L) 1 /
        wilsonPartition4D G s b (boxHalf4D L) := by
    rw [tiltedPartition4D_one_div_wilson G s b (remHalf G s a β b L)]
    exact congrArg (ymExpect4D G s b (boxHalf4D L)) (funext fun V ↦ (hRh_id V).symm)
  have hexp_f : ymExpect4D G s b (boxFull4D L)
        (decoration G (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a)
          s β b) =
      tiltedPartition4D G s b (remFull G s a β b L) 1 /
        wilsonPartition4D G s b (boxFull4D L) := by
    rw [tiltedPartition4D_one_div_wilson G s b (remFull G s a β b L)]
    exact congrArg (ymExpect4D G s b (boxFull4D L)) (funext fun V ↦ (hRf_id V).symm)
  rw [swapDefect4D_stapled_decoration_eq G hs a hβ hb]
  unfold tiltDefect
  rw [hexp_h, hexp_f,
    (tilted_at_zero_eq_wilson G s b (remHalf G s a β b L) (remHalf G s a β b L)).1,
    (tilted_at_zero_eq_wilson G s b (remFull G s a β b L) (remFull G s a β b L)).1,
    Real.log_div hZ1h_pos.ne' hZh_pos.ne', Real.log_div hZ1f_pos.ne' hZf_pos.ne']
  ring

/-! ## Part 2. TC3, TC4: the bound at the cold tilts, and the transfer from it -/

/-- **TC3 (`StapledStepBoundAtCold`).** The bound of the tilted slope by `ε`, asked only at the
    tilts of `[0, 1)` where the tilted defect is at most `bar`. -/
def StapledStepBoundAtCold (s : G → ℝ) (a b β ε bar : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∀ t ∈ Set.Ico (0 : ℝ) 1, tiltDefect G s a β b L t ≤ bar → tiltSlope G s a β b L t ≤ ε

/-- **TC3 (`stapledStepBoundAtCold_of_stapledStepBound`).** The library's bound along the whole
    tilt gives the bound at the cold tilts, for every bar. -/
theorem stapledStepBoundAtCold_of_stapledStepBound {s : G → ℝ} {a b β ε : ℝ} (bar : ℝ)
    {L : ℕ} [NeZero L] (h : StapledStepBound G s a b β ε L) :
    StapledStepBoundAtCold G s a b β ε bar L :=
  fun t ht _ ↦ h t ⟨ht.1, ht.2.le⟩

/-- **TC4 (`swapDefect4D_le_of_stapledStepBoundAtCold`). THE TRANSFER FROM THE COLD TILTS.**
    With `0 ≤ ε` and the coarse defect plus `ε` below the bar, the bound of the slope at the
    tilts under the bar gives the transfer: the fine defect at `β` on the doubled side is at
    most the coarse defect at `b` plus `ε`. The tilted defect cannot cross a line of slope
    `ε + η` while it is under the bar. -/
theorem swapDefect4D_le_of_stapledStepBoundAtCold {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b ε bar : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (hε : 0 ≤ ε) (L : ℕ) [NeZero L]
    (hgap : swapDefect4D G s b L + ε < bar)
    (hbnd : StapledStepBoundAtCold G s a b β ε bar L) :
    swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L + ε := by
  rw [← tiltDefect_one G hs a hβ hb L]
  have hgap' : 0 < bar - (swapDefect4D G s b L + ε) := by linarith
  have hη : ∀ η : ℝ, 0 < η → η ≤ bar - (swapDefect4D G s b L + ε) →
      tiltDefect G s a β b L 1 ≤ swapDefect4D G s b L + (ε + η) := by
    intro η hη0 hηle
    have hf : ContinuousOn (tiltDefect G s a β b L) (Set.Icc 0 1) := fun t _ ↦
      (hasDerivAt_tiltDefect G hs a β b L t).continuousAt.continuousWithinAt
    have hf' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt (tiltDefect G s a β b L)
        (tiltSlope G s a β b L x) (Set.Ici x) x := fun x _ ↦
      (hasDerivAt_tiltDefect G hs a β b L x).hasDerivWithinAt
    have ha : tiltDefect G s a β b L 0 ≤ swapDefect4D G s b L + (ε + η) * 0 := by
      rw [tiltDefect_zero, mul_zero, add_zero]
    have hB : ContinuousOn (fun t : ℝ ↦ swapDefect4D G s b L + (ε + η) * t) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hB' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
        (fun t : ℝ ↦ swapDefect4D G s b L + (ε + η) * t) (ε + η) (Set.Ici x) x := by
      intro x _
      have h := ((hasDerivAt_id' x).const_mul (ε + η)).const_add (swapDefect4D G s b L)
      rw [mul_one] at h
      exact h.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        tiltDefect G s a β b L x = swapDefect4D G s b L + (ε + η) * x →
        tiltSlope G s a β b L x < ε + η := by
      intro x hx heq
      have hx1 : (ε + η) * x ≤ ε + η := mul_le_of_le_one_right (by linarith) hx.2.le
      have hle : tiltDefect G s a β b L x ≤ bar := by
        rw [heq]
        linarith
      exact lt_of_le_of_lt (hbnd x hx hle) (by linarith)
    have key := image_le_of_deriv_right_lt_deriv_boundary'
      (f := tiltDefect G s a β b L) (f' := tiltSlope G s a β b L) (a := 0) (b := 1) hf hf'
      (B := fun t : ℝ ↦ swapDefect4D G s b L + (ε + η) * t) (B' := fun _ ↦ ε + η)
      ha hB hB' hbound
    have h1 : tiltDefect G s a β b L 1 ≤ swapDefect4D G s b L + (ε + η) * 1 :=
      key (Set.right_mem_Icc.mpr zero_le_one)
    rwa [mul_one] at h1
  refine le_of_forall_pos_le_add fun η hη0 ↦ ?_
  have h1 := hη (min η (bar - (swapDefect4D G s b L + ε))) (lt_min hη0 hgap')
    (min_le_right _ _)
  have h2 := min_le_left η (bar - (swapDefect4D G s b L + ε))
  linarith

/-! ## Part 3. TC5, TC6: the gain from steps at the cold tilts, with no summability -/

/-- **TC5 (`coldGain_of_stapled_steps_at_cold_tilts`).** For a carrier, a depth `k` and a loss
    `ε ≥ 0` with `aW k + ε < 1 / 80`: if at every coupling `b ≥ β₁` and every side `N` whose box
    is under `aW k` some sharpness has the bound at the cold tilts between `b` on the side `N`
    and `b + δ` on the side `2 N`, with the bar `1 / 80`, the gain holds. The doublings give
    the margin back at every step: no summability of the losses is asked. -/
theorem coldGain_of_stapled_steps_at_cold_tilts {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (k : ℕ) {β₁ δ ε : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hloss : W9Walk.aW k + ε < 1 / 80)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW k →
      ∃ a : ℝ, StapledStepBoundAtCold G C.wilsonPlaq a b (b + δ) ε (1 / 80) N) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ := by
  refine coldGain_of_rung_at_depth C.interfaceICrit_swapDefect4D k fun b hb N hN hA ↦ ?_
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a, ha⟩ := hstep b hb N hA
  have hb0 : 0 ≤ b := le_trans hβ₁ hb
  have h := swapDefect4D_le_of_stapledStepBoundAtCold G C.continuous_wilsonPlaq a
    (by linarith : (0 : ℝ) ≤ b + δ) hb0 hε N (by linarith) ha
  exact ⟨b + δ, le_rfl, 2 * N, Nat.mul_pos two_pos hN, by linarith⟩

/-- **TC6 (`unboundedCold_of_stapled_steps_at_cold_tilts`).** From the threshold `0`, with a
    step `δ > 0`: (UNB). -/
theorem unboundedCold_of_stapled_steps_at_cold_tilts {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (k : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hloss : W9Walk.aW k + ε < 1 / 80)
    (hstep : ∀ b : ℝ, 0 ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW k →
      ∃ a : ℝ, StapledStepBoundAtCold G C.wilsonPlaq a b (b + δ) ε (1 / 80) N) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  (carrier_unboundedCold_iff_coldGain_from_zero G C hδ).mpr
    (coldGain_of_stapled_steps_at_cold_tilts G C k le_rfl hδ.le hε hloss hstep)

end

end Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
