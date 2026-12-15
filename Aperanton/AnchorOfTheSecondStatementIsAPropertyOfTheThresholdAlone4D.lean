/-
  Aperanton.AnchorOfTheSecondStatementIsAPropertyOfTheThresholdAlone4D
  The anchor of the second statement as a property of the threshold alone: one box of any side under
  the bar at a coupling at or above the threshold; its equivalent forms, its bed at the Dobrushin
  ceiling, and what it gives.
-/
import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D
import Aperanton.SwapDefectSublevelSlopeAll4D
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.SwapDefectEnlargement

set_option linter.style.header false

/-
  THE ANCHOR OF THE SECOND STATEMENT IS A PROPERTY OF THE THRESHOLD ALONE: ONE BOX OF ANY SIDE
  UNDER 1/75, AT ONE COUPLING AT OR ABOVE THE THRESHOLD, GIVES THE BINDER OF THE FINISH LINE ON
  EVERY BASE SIDE AND AT EVERY DEPTH FROM ONE DEPTH ON (ATA1 TO ATA10).

  ITS STRENGTH. The module changes the form in which the anchor is asked and says what an
  anchor gives. The second statement and the cold boxes at unbounded couplings are hypotheses
  of the statements that use them; no cold box above the Dobrushin ceiling is derived in it.

  WHAT IT BINDS. The swap defect `swapDefect4D` of Wilson's weight of a compact connected simple
  Lie group `(G, L)`, the last cold coupling `lastColdOf` of a box, the dyadic last cold schedule
  `dyadicLastColdSchedule` (the binder `hanchor_uv_enter` of the finish line of root 961), the
  statement `UnboundedCold`, the Dobrushin ceiling `1 / (24 d)`, the short-time defect
  `exactAxis0Defect` on the slice `cubeSlice4D`, the one-loop slope of a faithful carrier, and
  the sandwich by cold tilts `UVColdTiltTwoLoopSandwichAboveHyp` (S1).

  WHAT IT PROVES.
  ATA1  `AnchorAt G L β_uv`: some box of side `N > 0` has swap defect at most `1/75` at some
        coupling `β' ≥ β_uv`. It holds exactly when the last cold coupling of some box is at
        least `β_uv` (`anchorAt_iff_exists_le_lastColdOf`), and exactly when the last cold
        coupling of EVERY box from some side on is at least `β_uv`
        (`anchorAt_iff_eventually_le_lastColdOf`).
  ATA2  FROM `AnchorAt G L β_uv`: `β_uv ≤ dyadicLastColdSchedule G L M₀ m` at every base side
        `M₀ > 0` and every depth `m` from one depth on (`dyadic_anchor_of_anchorAt`,
        `anchor_binder_of_anchorAt`); a box of side `N` whose last cold coupling is at least
        `β_uv` serves every depth `m ≥ 32 N` (`dyadic_anchor_of_le_lastColdOf`).
  ATA3  The converse (`anchorAt_of_dyadic_anchor`): at every base side the binder at some depth
        IS `AnchorAt` (`anchorAt_iff_dyadic`).
  ATA4  The thresholds that have an anchor form a down-set (`anchorAt_mono`) with no largest
        member (`anchorAt_open`).
  ATA5  (UNB) is the anchor at every threshold (`unboundedCold_iff_forall_anchorAt`).
  ATA6  THE BED, with no hypothesis: the anchor at the Dobrushin ceiling (`anchorAt_dobrushin`),
        and the Dobrushin ceiling under the dyadic last cold schedule of EVERY base side from
        the depth 14 on (`dobrushin_le_dyadicLastColdSchedule`).
  ATA7  THE DEGENERATE CASE (`floor_le_dyadicLastColdSchedule_of_floor_le_dobrushin`): for a
        faithful carrier whose one-loop slope `c₁` is at most the Dobrushin ceiling, the binder
        holds at `β_uv = c₁` on every base side from the depth 14 on, with no hypothesis; there
        the first two hypotheses of the finish line ask nothing and what they asked sits in S1.
  ATA8  FROM one flat box (`anchorAt_of_subLogTwo_shortTime`): a short-time defect at most
        `log (2 - δ)` on the slice of side `2 N` at a time `n ≤ N`, with
        `2 (1 - δ)^(N / n) ≤ 1/80`, at a coupling `β' ≥ max β_uv 0`, gives `AnchorAt G L β_uv`.
  ATA9  WHAT AN ANCHOR GIVES (`anchorAt_necessary`): a box at the bar exactly, every side from
        32 times its side on under `1/700` at the same coupling with its last cold coupling at
        least `β_uv`, and the box itself NOT cold at the last cold coupling of the doubled box.
  ATA10 THE PAIR (`anchorAt_every_threshold_of_uv_coldTilt_sandwich`): FROM `AnchorAt G L β_uv`,
        the two size conditions and S1 above `β_uv`: the anchor at every threshold.

  FROM WHICH HYPOTHESES. ATA1 to ATA5 and ATA9: none beyond the named statement or the binder
  in the hypothesis of each. ATA6: none. ATA7: one inequality between two numbers of the
  carrier. ATA8: the flat box. ATA10: S1 and the two size conditions.

  ITS DOMAIN. Every compact connected simple Lie group `(G, L)` with its matrix carrier, every
  real threshold, every base side `M₀ > 0`; in ATA7 the faithful carrier built from `L`; in
  ATA10 every faithful carrier of `G`.

  WHAT IT IS NOT. A proof of an anchor above the Dobrushin ceiling for any group. `AnchorAt` at
  the threshold of S1 is the hypothesis S2 itself, in a form free of the base side and of the
  dyadic ladder. No proof hole and no added postulate.
-/

namespace Aperanton.AnchorOfTheSecondStatementIsAPropertyOfTheThresholdAlone4D

section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)

/-- **ATA1 (`AnchorAt`).** THE ANCHOR AT A THRESHOLD: some box of positive side has swap defect
    at most `1/75` at some coupling at or above `β_uv`. -/
def AnchorAt (β_uv : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ β' : ℝ, β_uv ≤ β' ∧
    Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq β' N ≤ 1 / 75

/-- **ATA1 (`anchorAt_iff_exists_le_lastColdOf`).** The anchor at `β_uv` holds exactly when the
    last cold coupling of some box is at least `β_uv`. -/
theorem anchorAt_iff_exists_le_lastColdOf (β_uv : ℝ) :
    AnchorAt G L β_uv ↔
      ∃ N : ℕ, 0 < N ∧ β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N := by
  constructor
  · rintro ⟨N, hN, β', hβ, h75⟩
    exact ⟨2 * N, Nat.mul_pos two_pos hN, hβ.trans
      (Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D.sublevel_le_lastColdOf_double
        G L hN h75)⟩
  · rintro ⟨N, hN, hle⟩
    have h80 : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) N ≤ 1 / 80 :=
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf_mem G L hN
    exact ⟨N, hN, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N, hle, by linarith⟩

/-- **ATA1 (`anchorAt_iff_eventually_le_lastColdOf`).** The anchor at `β_uv` holds exactly when
    the last cold coupling of every box from some side on is at least `β_uv`. -/
theorem anchorAt_iff_eventually_le_lastColdOf (β_uv : ℝ) :
    AnchorAt G L β_uv ↔
      ∃ N₁ : ℕ, ∀ M : ℕ, N₁ ≤ M →
        β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M := by
  constructor
  · intro h
    obtain ⟨N, hN, hle⟩ := (anchorAt_iff_exists_le_lastColdOf G L β_uv).mp h
    exact ⟨32 * N, fun M hM =>
      hle.trans (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_le_far G L hN hM)⟩
  · rintro ⟨N₁, h⟩
    exact (anchorAt_iff_exists_le_lastColdOf G L β_uv).mpr
      ⟨N₁ + 1, Nat.succ_pos N₁, h (N₁ + 1) (Nat.le_succ N₁)⟩

/-- **ATA2 (`dyadic_anchor_of_le_lastColdOf`).** A box of side `N` whose last cold coupling is
    at least `β_uv` gives the binder of the finish line at every base side `M₀ > 0` and every
    depth `m ≥ 32 N`. -/
theorem dyadic_anchor_of_le_lastColdOf {β_uv : ℝ} {N : ℕ} (hN : 0 < N)
    (h : β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {m : ℕ} (hm : 32 * N ≤ m) :
    β_uv ≤ Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
      G L M₀ m := by
  have hfar : 32 * N ≤ Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m :=
    calc 32 * N ≤ m := hm
      _ ≤ 2 ^ m := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ m * M₀ := Nat.le_mul_of_pos_right _ hM₀
  exact h.trans (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_le_far G L hN hfar)

/-- **ATA2 (`dyadic_anchor_of_anchorAt`).** FROM THE ANCHOR AT `β_uv`: the binder of the finish
    line at every base side `M₀ > 0`, at every depth from one depth on. -/
theorem dyadic_anchor_of_anchorAt {β_uv : ℝ} (h : AnchorAt G L β_uv) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      β_uv ≤
        Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀ m := by
  obtain ⟨N, hN, hle⟩ := (anchorAt_iff_exists_le_lastColdOf G L β_uv).mp h
  exact ⟨32 * N, fun m hm => dyadic_anchor_of_le_lastColdOf G L hN hle hM₀ hm⟩

/-- **ATA2 (`anchor_binder_of_anchorAt`).** The same at the arguments of the finish line: a
    base side with `NeZero M₀`. -/
theorem anchor_binder_of_anchorAt {β_uv : ℝ} (h : AnchorAt G L β_uv) (M₀ : ℕ) [NeZero M₀] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      β_uv ≤
        Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀ m :=
  dyadic_anchor_of_anchorAt G L h (NeZero.pos M₀)

/-- **ATA3 (`anchorAt_of_dyadic_anchor`).** The binder of the finish line at one base side and
    one depth is the anchor at its threshold. -/
theorem anchorAt_of_dyadic_anchor {β_uv : ℝ} {M₀ : ℕ} (hM₀ : 0 < M₀) {m : ℕ}
    (h : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m) :
    AnchorAt G L β_uv :=
  (anchorAt_iff_exists_le_lastColdOf G L β_uv).mpr
    ⟨2 ^ m * M₀, Nat.mul_pos (pow_pos two_pos m) hM₀, h⟩

/-- **ATA3 (`anchorAt_iff_dyadic`).** At every base side `M₀ > 0`, the anchor at `β_uv` IS the
    binder of the finish line at some depth. -/
theorem anchorAt_iff_dyadic (β_uv : ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    AnchorAt G L β_uv ↔
      ∃ m : ℕ, β_uv ≤
        Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀ m := by
  constructor
  · intro h
    obtain ⟨m₀, hm₀⟩ := dyadic_anchor_of_anchorAt G L h hM₀
    exact ⟨m₀, hm₀ m₀ le_rfl⟩
  · rintro ⟨m, hm⟩
    exact anchorAt_of_dyadic_anchor G L hM₀ hm

/-- **ATA4 (`anchorAt_mono`).** An anchor at a threshold is an anchor at every lower one. -/
theorem anchorAt_mono {β₁ β₂ : ℝ} (h12 : β₁ ≤ β₂) (h : AnchorAt G L β₂) : AnchorAt G L β₁ := by
  obtain ⟨N, hN, β', hβ, h75⟩ := h
  exact ⟨N, hN, β', h12.trans hβ, h75⟩

/-- **ATA4 (`anchorAt_open`).** An anchor at a threshold is an anchor at a strictly larger one:
    the last cold coupling of the doubled box is strictly larger. -/
theorem anchorAt_open {β_uv : ℝ} (h : AnchorAt G L β_uv) :
    ∃ ε : ℝ, 0 < ε ∧ AnchorAt G L (β_uv + ε) := by
  obtain ⟨N, hN, hle⟩ := (anchorAt_iff_exists_le_lastColdOf G L β_uv).mp h
  have hlt :=
    Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D.lastColdOf_lt_double G L hN
  refine ⟨Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) -
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N, by linarith, ?_⟩
  exact (anchorAt_iff_exists_le_lastColdOf G L _).mpr
    ⟨2 * N, Nat.mul_pos two_pos hN, by linarith⟩

/-- **ATA5 (`unboundedCold_iff_forall_anchorAt`).** (UNB) is the anchor at every threshold. -/
theorem unboundedCold_iff_forall_anchorAt :
    Aperanton.UnboundedCold.UnboundedCold
        (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq) ↔
      ∀ B : ℝ, AnchorAt G L B := by
  constructor
  · intro hU B
    obtain ⟨β, hBβ, N, hN, hcold⟩ := hU B
    exact ⟨N, hN, β, hBβ, by linarith⟩
  · intro h B
    obtain ⟨N, hN, β', hβ, h75⟩ := h B
    exact ⟨β', hβ, 2 * N, Nat.mul_pos two_pos hN,
      Aperanton.Klitys.general_double_of_le_seventy_five G L β' N h75⟩

/-- **ATA6 (`dobrushin_le_dyadicLastColdSchedule`).** THE BED: the Dobrushin ceiling is under
    the dyadic last cold schedule of every base side `M₀ > 0` from the depth 14 on. -/
theorem dobrushin_le_dyadicLastColdSchedule {M₀ : ℕ} (hM₀ : 0 < M₀) {m : ℕ} (hm : 14 ≤ m) :
    Aperanton.SimplyConnectedHeatKernelBridge4D.dobrushinColdCeiling L.repDim ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m := by
  have hside : 13728 ≤ Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m :=
    calc 13728 ≤ 2 ^ 14 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      _ ≤ 2 ^ m * M₀ := Nat.le_mul_of_pos_right _ hM₀
  exact (Aperanton.SimplyConnectedHeatKernelBridge4D.simple_dobrushin_cold_window G L).2.2.1 hside

/-- **ATA6 (`anchorAt_dobrushin`).** THE BED: the anchor at the Dobrushin ceiling, with no
    hypothesis. -/
theorem anchorAt_dobrushin :
    AnchorAt G L (Aperanton.SimplyConnectedHeatKernelBridge4D.dobrushinColdCeiling L.repDim) :=
  (anchorAt_iff_exists_le_lastColdOf G L _).mpr
    ⟨13728, by norm_num,
      (Aperanton.SimplyConnectedHeatKernelBridge4D.simple_dobrushin_cold_window G L).2.2.1
        (le_refl 13728)⟩

/-- **ATA7 (`floor_le_dyadicLastColdSchedule_of_floor_le_dobrushin`).** THE DEGENERATE CASE: for
    a faithful carrier whose one-loop slope is at most the Dobrushin ceiling, the binder of the
    finish line holds at the one-loop slope itself, on every base side from the depth 14 on. -/
theorem floor_le_dyadicLastColdSchedule_of_floor_le_dobrushin
    (hfaith : Function.Injective L.carrier.rep.ρ)
    (hfloor : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤
      Aperanton.SimplyConnectedHeatKernelBridge4D.dobrushinColdCeiling L.repDim)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {m : ℕ} (hm : 14 ≤ m) :
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m :=
  hfloor.trans (dobrushin_le_dyadicLastColdSchedule G L hM₀ hm)

open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D in
/-- **ATA8 (`anchorAt_of_subLogTwo_shortTime`).** FROM ONE FLAT BOX: a short-time defect at most
    `log (2 - δ)` on the slice of side `2 N` at a time `n ≤ N` with the aspect condition
    `2 (1 - δ)^(N / n) ≤ 1/80`, at a coupling `β' ≥ β_uv`, `β' ≥ 0`, gives the anchor at
    `β_uv`. -/
theorem anchorAt_of_subLogTwo_shortTime {β_uv β' δ : ℝ} (hβ : β_uv ≤ β') (hβ0 : 0 ≤ β')
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hratio : 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80)
    (hsub : Aperanton.LatticeGaugeModel4D.exactAxis0Defect G L.carrier.rep β' n
        (Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D.cubeSlice4D N) ≤
      Real.log (2 - δ)) :
    AnchorAt G L β_uv := by
  have h80 : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq β' N ≤ 1 / 80 :=
    swapDefect4D_cold_of_subLogTwo_shortTime
      G L.carrier.rep hβ0 hδ0 hδ1 N n hnN hratio hsub
  exact ⟨N, NeZero.pos N, β', hβ, by linarith⟩

open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D in
/-- **ATA9 (`anchorAt_necessary`).** WHAT AN ANCHOR GIVES: a box whose last cold coupling is at
    least `β_uv`, at the bar exactly at that coupling; every side from 32 times its side on
    under `1/700` at that coupling, with last cold coupling at least `β_uv`; and the box itself
    at least `1/75` at the last cold coupling of the doubled box. -/
theorem anchorAt_necessary {β_uv : ℝ} (h : AnchorAt G L β_uv) :
    ∃ N : ℕ, 0 < N ∧
      β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N ∧
      Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) N = 1 / 80 ∧
      (∀ M : ℕ, 32 * N ≤ M →
        Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
          (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) M ≤ 1 / 700 ∧
        β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L M) ∧
      (1 / 75 : ℝ) ≤ Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) N := by
  obtain ⟨N, hN, hle⟩ := (anchorAt_iff_exists_le_lastColdOf G L β_uv).mp h
  have hbar := Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L hN
  refine ⟨N, hN, hle, hbar, fun M hM => ⟨?_, ?_⟩,
    one_div_seventy_five_le_at_lastColdOf_double
      G L hN⟩
  · exact (Aperanton.SwapDefectEnlargement.carrier_far L.carrier
      (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) hN hbar.le hM).2
  · exact hle.trans (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_le_far G L hN hM)

open Aperanton.FourClausesAreTheSummableTwoLoopStepsAndTheBridgesToTheFirstTwoStatements4D in
/-- **ATA10 (`anchorAt_every_threshold_of_uv_coldTilt_sandwich`).** THE PAIR: from the anchor at
    `β_uv`, the two size conditions and the sandwich by cold tilts above `β_uv`, the anchor at
    every threshold. -/
theorem anchorAt_every_threshold_of_uv_coldTilt_sandwich {d_sc : ℕ}
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_sc)
    {β_uv C_rem : ℝ} (hanch : AnchorAt G L β_uv)
    (hc1 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hS1 : Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp
      L F_sc β_uv C_rem) (B : ℝ) :
    AnchorAt G L B := by
  obtain ⟨m₀, hm₀⟩ := dyadic_anchor_of_anchorAt G L hanch Nat.one_pos
  have hH :=
    summableTwoLoopSteps_of_uv_coldTilt_sandwich_and_anchor
      L F_sc (hm₀ m₀ le_rfl) hc1 hrem hS1
  obtain ⟨m, hm⟩ :=
    anchor_at_every_threshold_of_summableTwoLoopSteps
      L F_sc hH B
  exact anchorAt_of_dyadic_anchor G L Nat.one_pos hm

end

end Aperanton.AnchorOfTheSecondStatementIsAPropertyOfTheThresholdAlone4D
