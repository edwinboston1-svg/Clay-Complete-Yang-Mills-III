/-
  Aperanton.AnchorRefutesTheUnreachedThresholdOfTheSandwich4D
  The anchor of the Main Theorem refutes the hypothesis under which the first statement is concluded
  for free; above a threshold that no last cold coupling reaches, the first statement says only
  that C_rem is not negative.
-/
import Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D

set_option linter.style.header false

/-!
Aperanton.AnchorRefutesTheUnreachedThresholdOfTheSandwich4D

The anchor of the Main Theorem refutes the hypothesis under which the sandwich by cold tilts
holds for free; above a threshold that no last cold coupling reaches, the sandwich says only
`0 ≤ C_rem`.

What it binds.
The last cold coupling `Aperanton.SimpleLieMatrixReduction4D.lastColdOf`, its dyadic schedule
`Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule`, the
sandwich by cold tilts
`Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp` (the first
statement, S1), the anchor `β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor` (the second
statement, S2, in the form the finish line of the named statements asks), and the theorem `FB8`
(`uvColdTiltSandwich_of_lastCold_below`) of the module
`Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D`, which
concludes the sandwich above `β_uv` from `0 ≤ C_rem` and the hypothesis
`∀ (N : ℕ) [NeZero N], lastColdOf G L N < β_uv`, called below the hypothesis of `FB8`.

What it proves.
* `AR1` (`not_lastCold_below_of_side_reaches`). From one side `N₁ ≠ 0` with
  `β ≤ lastColdOf G L N₁`: the hypothesis of `FB8` is false at `β`.
* `AR2` (`lastCold_below_iff_no_side_reaches`). From no hypothesis: at every `β` the hypothesis
  of `FB8` holds exactly when no side `N₁ ≠ 0` has `β ≤ lastColdOf G L N₁`. It is the negation
  of the one-box form of S2 at the same threshold.
* `AR3` (`not_lastCold_below_of_anchor`). From the anchor alone, with the base `M₀ ≠ 0` bound
  as the Main Theorem binds it: the hypothesis of `FB8` is false at `β_uv`. So `FB8` cannot
  supply the sandwich that the Main Theorem takes beside its anchor.
* `AR4` (`uvColdTiltSandwich_iff_nonneg_of_lastCold_below`). From the hypothesis of `FB8` at
  `β_uv`: the sandwich above `β_uv` with `C_rem` holds exactly when `0 ≤ C_rem`, for every
  faithful carrier. What `FB8` concludes holds no clause of the sandwich at any side.
* `AR5` (`not_lastCold_below_of_uv_coldTilt_sandwich_and_anchor`). From the first four
  hypotheses of the Main Theorem (the anchor, the two size conditions and the sandwich itself,
  taken as a hypothesis): the hypothesis of `FB8` is false at every real threshold.

Its strength.
`AR1`, `AR2`, `AR3` take no named statement: they are order facts about the real numbers
`lastColdOf G L N`. `AR4` uses `FB8`. `AR5` takes S1 and S2 as hypotheses and uses `FB4` and
`FB5` of the module of `FB8`. No result of the module derives the sandwich, the anchor or the
step law; nothing here is a step toward S1 itself. The count read from the finish line of the
named statements stays seven.

The domain of the theorems.
Compact connected simple Lie groups in the library's sense (`G` compact, Hausdorff, second
countable, with its Borel sets), at every universe level. `AR3` and `AR5` take a base side
`M₀ ≠ 0`; `AR4` and `AR5` take a faithful carrier of any dimension.
-/

namespace Aperanton.AnchorRefutesTheUnreachedThresholdOfTheSandwich4D

/-- **`AR1` (`not_lastCold_below_of_side_reaches`).** NO THRESHOLD THAT SOME SIDE REACHES
    CARRIES THE HYPOTHESIS OF `FB8`. It proves that
    `∀ (N : ℕ) [NeZero N], lastColdOf G L N < β`, the hypothesis of
    `uvColdTiltSandwich_of_lastCold_below`, is false at `β`. Hypotheses: one side `N₁ ≠ 0`
    whose last cold coupling is at least `β`, and nothing else. Domain: every compact
    connected simple Lie group `(G, L)` in the library's sense, every nonzero side, every
    real `β`. -/
theorem not_lastCold_below_of_side_reaches
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {N₁ : ℕ} (hN₁ : N₁ ≠ 0) {β : ℝ}
    (hβ : β ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N₁) :
    ¬ ∀ (N : ℕ) [NeZero N], Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < β := by
  intro hbelow
  have hlt : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N₁ < β :=
    @hbelow N₁ ⟨hN₁⟩
  exact absurd hβ (not_le.mpr hlt)

/-- **`AR2` (`lastCold_below_iff_no_side_reaches`).** THE HYPOTHESIS OF `FB8` IS THE NEGATION
    OF THE ONE-BOX FORM OF THE SECOND STATEMENT AT THE SAME THRESHOLD. It proves that the last
    cold couplings of all nonzero sides are below `β` exactly when no nonzero side has its
    last cold coupling at or above `β`. Hypotheses: none. Domain: every compact connected
    simple Lie group `(G, L)` in the library's sense, every real `β`. -/
theorem lastCold_below_iff_no_side_reaches
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (β : ℝ) :
    (∀ (N : ℕ) [NeZero N], Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < β) ↔
      ¬ ∃ N₁ : ℕ, N₁ ≠ 0 ∧ β ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N₁ := by
  constructor
  · rintro hbelow ⟨N₁, hN₁, hβ⟩
    exact not_lastCold_below_of_side_reaches L hN₁ hβ hbelow
  · intro hno N hN
    exact not_le.mp (fun hβ ↦ hno ⟨N, hN.out, hβ⟩)

/-- **`AR3` (`not_lastCold_below_of_anchor`).** THE ANCHOR OF THE MAIN THEOREM REFUTES THE
    HYPOTHESIS OF `FB8` AT THE SAME THRESHOLD. It proves
    `¬ ∀ (N : ℕ) [NeZero N], lastColdOf G L N < β_uv`. Hypotheses: the anchor
    `β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor` alone, with the base `M₀ ≠ 0` bound as
    `[NeZero M₀]`, as the Main Theorem
    `clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules` binds it; the side
    used is `2 ^ m_anchor * M₀`. The sandwich, the carrier, the constant `C_rem` and the simple
    connectedness of `G` are not used. Domain: every compact connected simple Lie group in the
    library's sense, every base `M₀ ≠ 0`, every level `m_anchor`, every real `β_uv`. Hence
    `uvColdTiltSandwich_of_lastCold_below` cannot supply the hypothesis `huv_sand` of that
    theorem beside its hypothesis `hanchor_uv_enter`. -/
theorem not_lastCold_below_of_anchor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] {β_uv : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor) :
    ¬ ∀ (N : ℕ) [NeZero N], Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < β_uv := by
  have hside : 2 ^ m_anchor * M₀ ≠ 0 :=
    (Nat.mul_pos (pow_pos two_pos m_anchor) (NeZero.pos M₀)).ne'
  have hreach :
      β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 ^ m_anchor * M₀) :=
    hanchor_uv_enter
  exact not_lastCold_below_of_side_reaches L hside hreach

open Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D in
/-- **`AR4` (`uvColdTiltSandwich_iff_nonneg_of_lastCold_below`).** ABOVE A THRESHOLD THAT NO
    LAST COLD COUPLING REACHES, THE SANDWICH SAYS ONLY `0 ≤ C_rem`. It proves
    `UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem ↔ 0 ≤ C_rem`. Hypotheses: the
    hypothesis of `FB8` at `β_uv`, and nothing else; the direction from `0 ≤ C_rem` is `FB8`
    itself. Domain: every compact connected simple Lie group in the library's sense, every
    faithful carrier `F_sc` of every dimension, all real `β_uv` and `C_rem`. So the sandwich
    that `FB8` concludes holds no clause at any side, for any carrier. -/
theorem uvColdTiltSandwich_iff_nonneg_of_lastCold_below
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_sc)
    {β_uv C_rem : ℝ}
    (hbelow : ∀ (N : ℕ) [NeZero N],
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < β_uv) :
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp
        L F_sc β_uv C_rem ↔ 0 ≤ C_rem :=
  ⟨fun h ↦ h.1,
    fun hC ↦
      uvColdTiltSandwich_of_lastCold_below
        L F_sc hC hbelow⟩

open Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D in
/-- **`AR5` (`not_lastCold_below_of_uv_coldTilt_sandwich_and_anchor`).** ON THE ROUTE OF THE
    MAIN THEOREM THE HYPOTHESIS OF `FB8` FAILS AT EVERY THRESHOLD. It proves, for every real
    `β'`, `¬ ∀ (N : ℕ) [NeZero N], lastColdOf G L N < β'`. Hypotheses: the first four
    hypotheses of the Main Theorem at a faithful carrier `F_sc`: the anchor at `β_uv`, the size
    conditions `faithfulOneLoopSlope F_sc ≤ β_uv` and
    `C_rem ≤ 1 / 2 * (faithfulOneLoopSlope F_sc * log 2) * β_uv ^ 2`, and the sandwich above
    `β_uv` with `C_rem`. The sandwich (S1) and the anchor (S2) are hypotheses here; neither is
    proved. The proof is `FB4` (S1 with S2 gives the step law), `FB5` (the step law puts an
    anchor above every threshold) and `AR3`. Domain: every compact connected simple Lie group
    in the library's sense, every faithful carrier of every dimension, every base `M₀ ≠ 0`. -/
theorem not_lastCold_below_of_uv_coldTilt_sandwich_and_anchor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_sc)
    {M₀ : ℕ} [NeZero M₀] {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hanchor_c1 :
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp
        L F_sc β_uv C_rem)
    (β' : ℝ) :
    ¬ ∀ (N : ℕ) [NeZero N], Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < β' := by
  obtain ⟨m, hm⟩ :=
    anchor_at_every_threshold_of_summableTwoLoopSteps
      L F_sc
      (summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor
        L F_sc hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand)
      β'
  exact not_lastCold_below_of_anchor L hm

end Aperanton.AnchorRefutesTheUnreachedThresholdOfTheSandwich4D
