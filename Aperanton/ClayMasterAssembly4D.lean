/-
  Aperanton.ClayMasterAssembly4D
  The assembly of the target in one file, one piece at a time. The hinge is one cold sequence
  of couplings with summable two-loop steps (root 1235). Two routes give the hinge. Route A:
  an entry box and the one-sided matching of the defects of consecutive boxes along the orbit
  of the explicit two-loop step. Route B: an anchor on the last cold schedule and the sandwich
  by cold tilts above a threshold. The premise on the gap is "Route A or Route B": if one of
  the two fails, it is ignored and the other is taken. FROM one of the two routes and the four
  statements on the fields: the grounded theory with the gap log (20 / 17) / ℓ_conf. FROM one
  of the two routes, the four statements and the statement on the tower: the complete theory.
  For SU(2): Route A from every coupling of the cold window, with the entry box of the
  decimation bound; Route B with the coarse step above the window in the place of the anchor;
  and the thick-sheet step (a cold neutral sector and twisted ratios near one on the enlarged
  box) in the place of the coarse step. For every group: the statements of root 1260 from one
  cold schedule, and what root 1260 holds with no premise, carried by name. The cold-window
  step: the coarse step asked only where the walk uses it, above a window of couplings on which
  the smaller box is cold, and only to the bar 1 / 45; FROM it, cold boxes at unbounded
  couplings for every compact connected simple Lie group with a cold base window, and for
  SU(2) with the window of the decimation bound; the thick-sheet step above a cold window.
  Route A is a cold orbit of the explicit two-loop step. The ladder of windows: the step asked
  from one window of couplings to the next and nowhere between two windows; FROM it, cold boxes
  at unbounded couplings, with the first window proved for every group and for SU(2). Cold
  boxes at unbounded couplings give the anchor of Route B at every threshold; FROM them, the
  sandwich, the four statements and the statement on the tower: the complete theory, for every
  simply connected group. The lattice half brick by brick, each brick proved for every group.
  The forms of the premises that are ruled out, by name. The anchor of Route B from root 945's
  compact window with a free landing: the premise on the gap as two statements, the free landing
  on a bounded window below the threshold and the sandwich above it.
-/
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D
import Aperanton.AnchorRefutesTheUnreachedThresholdOfTheSandwich4D
import Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D
import Aperanton.FirstStatementExactForm4D
import Aperanton.PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D
import Aperanton.FourPointFloorFailsAtTheHaarSchedule4D
import Aperanton.ColdScheduleFormsHoldTriviallyAtTheBaseSideZero4D
import Aperanton.FourPointFloorFailsAlongTheFastCoolingSchedule4D

set_option linter.style.header false

/-!
# The master assembly of the target, one piece at a time

## What it binds
The swap defect `swapDefect4D` of Wilson's weight of a faithful carrier on the dyadic sides
`dyadicConfBase`; the explicit two-loop step `carrierTwoLoopStep`; the cold sequences
`ColdSequenceWithSummableTwoLoopSteps` (root 1235); the last cold schedule
`dyadicLastColdSchedule` and the sandwich `UVColdTiltTwoLoopSandwichAboveHyp`; the four
statements on the fields along the cold faithful two-loop schedules (root 1260); the clauses
of the tower `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`; the grounded theory
`GroundedYangMills4D` and the complete theories `ClayCompleteYangMills4D`,
`ClayCompleteFaithfulYangMills4D`; for SU(2), the sectors `secH`, `secF` of the eight temporal
centre twists and the twisted partition functions `Zt`.

## The pieces, in order
* Piece 1, the hinge: one cold sequence on the index, `ColdSequenceWithSummableTwoLoopSteps`.
* Piece 2, Route A: `MatchingRoute`, `coldSequence_of_matchingRoute`.
* Piece 3, Route B: `SandwichRoute`, `coldSequence_of_sandwichRoute`.
* Piece 4, the rule of the two routes: `GapPremise` is "Route A or Route B";
  `gapPremise_of_matchingRoute`, `gapPremise_of_sandwichRoute`,
  `sandwichRoute_of_gapPremise_of_not_matchingRoute`,
  `matchingRoute_of_gapPremise_of_not_sandwichRoute`, `coldSequence_of_either_route`.
* Piece 5, the four statements on the fields: `FieldStatements`.
* Piece 6, the statement on the tower: `TowerStatement`.
* Piece 7, the grounded theory with the gap: `groundedTheory_of_either_route`.
* Piece 8, the complete theory: `completeTheory_of_either_route`.
* Piece 9, SU(2), the two routes with the entry box proved: `SU2MatchingRoute`,
  `SU2CoarseStepRoute`, `SU2GapPremise`, `su2_coldSequence_of_either_route`.
* Piece 10, SU(2): `su2_groundedTheory_of_either_route`, `su2_completeTheory_of_either_route`.
* Piece 11, SU(2), the thick-sheet step: `SU2ThickSheetStep`,
  `su2_coarseStep_of_thickSheetStep`, `su2_coarseStepRoute_of_thickSheetStep`.
* Piece 12, every group at once, and what root 1260 holds with no premise, by name.
* Piece 13, the cold-window step in the place of the coarse step: `walkSide`, `le_walkSide`,
  `unboundedCold_of_coldWindowStep`, `SU2ColdWindowStep`, `su2_coldWindowStep_of_coarseStep`,
  `su2_unboundedCold_of_coldWindowStep`, `SU2ThickSheetColdStep`,
  `su2_coldWindowStep_of_thickSheetColdStep`, `SU2ColdWindowRoute`,
  `su2_coldSequence_of_coldWindowRoute`, `su2_groundedTheory_of_coldWindowRoute`.
* Piece 14, Route A is a cold orbit: `matchingRoute_iff_cold_orbit`.
* Piece 15, the ladder of windows: `unboundedCold_of_windowLadder`,
  `everyGroup_unboundedCold_of_windowLadder`, `su2_unboundedCold_of_windowLadder`.
* Piece 16, the anchor from cold boxes at unbounded couplings:
  `sandwichRoute_of_unboundedCold`, `coldSequence_of_unboundedCold_and_sandwich`,
  `groundedTheory_of_unboundedCold_and_sandwich`,
  `completeTheory_of_unboundedCold_and_sandwich`,
  `everyGroup_completeTheory_of_windowLadder`, `su2_completeTheory_of_coldWindowRoute`.
* Piece 17, the lattice half brick by brick: `brick1_defect_zero_and_nonneg`,
  `brick2_doubling`, `brick3_entrance`, `brick4_lastCold`, `brick5_gap_along_lastCold`,
  `brick6_limit_of_lastCold`, `crossing_iff_lastCold_tendsto`.
* Piece 18, the forms that are ruled out: `anchor_refutes_unreached_threshold`,
  `sandwich_exact_form`, `bounded_sides_are_hot_beyond`, `half_side_is_hot_at_next_lastCold`,
  `pureTwoLoopSchedule_violates_stepSandwich`, `fourPointFloor_fails_at_haar_schedule`,
  `fourPointFloor_fails_along_fastCooling`, `coldSchedule_exists_at_base_zero`,
  `continuumScheduleBundle_isEmpty`.
* Piece 19, the anchor from a compact window with a free landing:
  `sandwichRoute_of_compactWindow_coldGain`, `everyGroup_coldCoupling_of_entrance`,
  `everyGroup_groundedTheory_of_compactWindow_coldGain`,
  `everyGroup_completeTheory_of_compactWindow_coldGain`.

## The premises
A statement of this module that concludes a theory takes three premises, each written in the
statement: the premise on the gap (a route; or cold boxes at unbounded couplings with the
sandwich; or the free landing on a compact window with the sandwich), the four statements on
the fields, the statement on the tower. A term of each of
the three, for one simply connected group with a faithful carrier, one length `ℓ_conf > 0` and
base sides that are not zero, makes `completeTheory_of_either_route` the complete theory of
that group. The statements of Piece 12 marked "with no premise" and the bricks of Piece 17
are proved with no premise; the doubling law among the bricks is asked of a cold box. In
Piece 15 the first window of the ladder is proved, and the step from each window to the next
is the premise.

## The domain
Pieces 2 to 8: compact connected simple Lie groups with a faithful carrier; Piece 8 asks the
group to be simply connected. Pieces 9 to 11: SU(2). Piece 12: the domains of root 1260.
Piece 13: compact connected simple Lie groups for `unboundedCold_of_coldWindowStep`, SU(2)
for the rest. Piece 14: every faithful carrier. Piece 15: compact connected simple Lie groups,
and SU(2) for its last statement. Piece 16: compact connected simple Lie groups with a
faithful carrier, simply connected for the complete theory, and SU(2) for its last statement.
Piece 17: compact connected simple Lie groups. Piece 18: the domains of the roots named.
Piece 19: compact connected simple Lie groups with a faithful carrier, simply connected for
the complete theory.
-/

set_option autoImplicit false

namespace Aperanton.ClayMasterAssembly4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D

noncomputable section

/-! ## Piece 1. The hinge

One cold sequence of couplings with summable two-loop steps, on a positive base side:
`ColdSequenceWithSummableTwoLoopSteps F M` of root 1235. Every statement below passes through
it: the two routes give it, and the theories are built from it. -/

/-! ## Piece 2. Route A: the matching on the index -/

/-- **ROUTE A (`MatchingRoute`).** One coupling `x₀ > 0` whose box of the base side `M` is
    under the bar by `Δ`, and the one-sided matching of the defects of consecutive boxes along
    the orbit of `x₀` under the explicit two-loop step, with losses `δ` whose partial sums are
    at most `Δ`. -/
def MatchingRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M : ℕ) : Prop :=
  ∃ (x₀ Δ : ℝ) (δ : ℕ → ℝ), 0 < x₀ ∧
    (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) ∧
    swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + Δ ≤ 1 / 80 ∧
    ∀ k : ℕ,
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) + δ k

/-- **PIECE 2 (`coldSequence_of_matchingRoute`).** Route A gives the hinge on its base side
    (root 1260, `ERF1`). -/
theorem coldSequence_of_matchingRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) (h : MatchingRoute F M) :
    ColdSequenceWithSummableTwoLoopSteps F M := by
  obtain ⟨x₀, Δ, δ, hx₀, hsum, hentry, hmatch⟩ := h
  exact coldSequence_of_entry_and_oneSided_matching_of_pos F hM hx₀ hsum hentry hmatch

/-! ## Piece 3. Route B: the anchor and the sandwich -/

/-- **ROUTE B (`SandwichRoute`).** An anchor, one coupling of the last cold schedule of the
    base side `M₀` at or above a threshold `β_uv`; the two size conditions on the threshold;
    and the sandwich by cold tilts above the threshold. -/
def SandwichRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) : Prop :=
  ∃ (β_uv C_rem : ℝ) (m_anchor : ℕ),
    β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor ∧
    faithfulOneLoopSlope F ≤ β_uv ∧
    C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ) ∧
    UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem

/-- **PIECE 3 (`coldSequence_of_sandwichRoute`).** Route B gives the hinge on its base side:
    the last cold schedule of that side is the cold sequence (root 1235, `CSQ3`). -/
theorem coldSequence_of_sandwichRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {M₀ : ℕ} [NeZero M₀] (h : SandwichRoute L F M₀) :
    ColdSequenceWithSummableTwoLoopSteps F M₀ := by
  obtain ⟨β_uv, C_rem, m_anchor, hanchor, hc1, hrem, hsand⟩ := h
  exact coldSequence_of_uvSandwich_and_anchor L F hplaq hanchor hc1 hrem hsand

/-! ## Piece 4. The rule of the two routes -/

/-- **THE RULE OF THE TWO ROUTES (`GapPremise`).** The premise on the gap is "Route A or
    Route B". One of the two is enough. If Route A fails (at some rung the defect of the next
    box exceeds the defect of this box by more than the margin leaves), it is ignored and
    Route B is taken. If Route B fails (no coupling of the last cold schedule reaches the
    threshold, or the sandwich fails), it is ignored and Route A is taken. -/
def GapPremise
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M M₀ : ℕ) : Prop :=
  MatchingRoute F M ∨ SandwichRoute L F M₀

/-- **PIECE 4.** Route A alone is the premise on the gap. -/
theorem gapPremise_of_matchingRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    {F : FaithfulGaugeCarrier G d} {M : ℕ} (M₀ : ℕ) (h : MatchingRoute F M) :
    GapPremise L F M M₀ :=
  Or.inl h

/-- **PIECE 4.** Route B alone is the premise on the gap. -/
theorem gapPremise_of_sandwichRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} {d : ℕ}
    {F : FaithfulGaugeCarrier G d} (M : ℕ) {M₀ : ℕ} (h : SandwichRoute L F M₀) :
    GapPremise L F M M₀ :=
  Or.inr h

/-- **PIECE 4.** IF ROUTE A FAILS, ROUTE B IS THE ONE THAT HOLDS: from the premise on the gap
    and the failure of the matching, the anchor and the sandwich. -/
theorem sandwichRoute_of_gapPremise_of_not_matchingRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} {d : ℕ}
    {F : FaithfulGaugeCarrier G d} {M M₀ : ℕ}
    (h : GapPremise L F M M₀) (hA : ¬ MatchingRoute F M) :
    SandwichRoute L F M₀ :=
  Or.resolve_left h hA

/-- **PIECE 4.** IF ROUTE B FAILS, ROUTE A IS THE ONE THAT HOLDS: from the premise on the gap
    and the failure of the anchor or of the sandwich, the matching. -/
theorem matchingRoute_of_gapPremise_of_not_sandwichRoute
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} {d : ℕ}
    {F : FaithfulGaugeCarrier G d} {M M₀ : ℕ}
    (h : GapPremise L F M M₀) (hB : ¬ SandwichRoute L F M₀) :
    MatchingRoute F M :=
  Or.resolve_right h hB

/-- **PIECE 4 (`coldSequence_of_either_route`).** EITHER ROUTE GIVES THE HINGE. From the
    premise on the gap: a cold sequence with summable two-loop steps, on the base side of the
    route that holds. The route that fails is not used. -/
theorem coldSequence_of_either_route
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {M : ℕ} (hM : 0 < M) {M₀ : ℕ} [NeZero M₀] (h : GapPremise L F M M₀) :
    ∃ M_c : ℕ, ColdSequenceWithSummableTwoLoopSteps F M_c := by
  rcases h with hA | hB
  · exact ⟨M, coldSequence_of_matchingRoute F hM hA⟩
  · exact ⟨M₀, coldSequence_of_sandwichRoute L F hplaq hB⟩

/-! ## Piece 5. The four statements on the fields -/

/-- **THE FOUR STATEMENTS ON THE FIELDS (`FieldStatements`).** Along every cold faithful
    two-loop schedule: the two products of one sign in the ultraviolet window (root 1180), the
    floor of Wilson's own four-point cumulant of the cell field (root 1224), the test-free
    midpoint statement (root 1228) and the two-loop matching of Wilson's own two-point
    function (root 1234). -/
def FieldStatements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) (ℓ_conf : ℝ) : Prop :=
  SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf ∧
    FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf ∧
    TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf ∧
    WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf

/-! ## Piece 6. The statement on the tower -/

/-- **THE STATEMENT ON THE TOWER (`TowerStatement`).** Along every cold two-loop schedule of
    the group, for every faithful carrier and every torus exponent `K` that tends to infinity
    with `m ≤ K m`: the thirteen dynamical clauses of the free-base tower class at the lattice
    limits, as root 1260's `ERF6` takes them. -/
def TowerStatement
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) (ℓ_conf : ℝ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
    Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
    ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
      2 * oneLoopBetaSlope4D G L ≤ β_cross →
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
      Tendsto δβ_G atTop (𝓝 0) →
      (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
        (twoLoopBetaSchedule G L β_cross δβ_G)

/-! ## Piece 7. The grounded theory with the gap -/

/-- **PIECE 7 (`groundedTheory_of_either_route`).** THE GROUNDED THEORY WITH THE GAP FROM
    EITHER ROUTE. For a compact connected simple Lie group whose carrier is faithful: FROM the
    premise on the gap (Route A or Route B) and the four statements on the fields: a grounded
    theory whose gap is `log (20 / 17) / ℓ_conf` (root 1260, `ERF5`). -/
theorem groundedTheory_of_either_route
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M) {M₀ : ℕ} [NeZero M₀]
    (hroute : GapPremise L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M M₀)
    (hfields : FieldStatements L hfaith ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  obtain ⟨M_c, hseq⟩ := coldSequence_of_either_route L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hM hroute
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  exact groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ hseq hS3 hS4 hS5 hS6

/-! ## Piece 8. The complete theory -/

/-- **PIECE 8 (`completeTheory_of_either_route`).** THE COMPLETE THEORY FROM EITHER ROUTE. For
    a simply connected compact connected simple Lie group whose carrier is faithful: FROM the
    premise on the gap (Route A or Route B), the four statements on the fields and the
    statement on the tower: the grounded theory, the complete theory and the complete theory
    of a faithful carrier (root 1260, `ERF6`). -/
theorem completeTheory_of_either_route
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} (hM : 0 < M) {M₀ : ℕ} [NeZero M₀]
    (hroute : GapPremise L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M M₀)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  obtain ⟨M_c, hseq⟩ := coldSequence_of_either_route L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hM hroute
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  unfold TowerStatement at htower
  exact clayComplete4D_of_coldSequence_and_reduced_forms L hfaith hℓ hseq hS3 hS4 hS5 hS6
    htower

/-! ## Piece 9. SU(2): the two routes with the entry box proved -/

/-- **ROUTE A OF SU(2) (`SU2MatchingRoute`).** One coupling `0 < x₀ ≤ 241 / 2000` and the
    one-sided matching of the defects of consecutive boxes along its orbit under the explicit
    two-loop step on the base side `M`, with losses whose partial sums are at most `Δ`. No
    entry box is asked: it is the decimation bound's (root 1260, `ERF2`). -/
def SU2MatchingRoute (Δ : ℝ) (M : ℕ) : Prop :=
  ∃ (x₀ : ℝ) (δ : ℕ → ℝ), 0 < x₀ ∧ x₀ ≤ 241 / 2000 ∧
    (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) ∧
    ∀ k : ℕ,
      swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq
          ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful))^[k + 1] x₀)
          (dyadicConfBase M (k + 1)) ≤
        swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq
          ((carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful))^[k] x₀)
          (dyadicConfBase M k) + δ k

/-- **ROUTE B OF SU(2) (`SU2CoarseStepRoute`).** For one blocking ratio `b ≥ 1`: the coarse
    step with the loss `7 / 720` above the window (at every coupling `β_f ≥ 241 / 2000` and
    every side `N ≥ 32 M₀`, some coupling `β_c` between `β_f - 241 / 2000` and
    `β_f - 241 / 4000` with `A(β_f, b N) ≤ A(β_c, N) + 7 / 720`); and, above one threshold
    `β_uv` with its two size conditions, the sandwich by cold tilts. No anchor is asked: the
    coarse step gives a cold box above every threshold (root 1260, `ERF8`). -/
def SU2CoarseStepRoute (M₀ : ℕ) : Prop :=
  ∃ (b : ℕ) (β_uv C_rem : ℝ), 1 ≤ b ∧
    (∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
      ∃ β_c : ℝ, β_f - 241 / 2000 ≤ β_c ∧ β_c ≤ β_f - 241 / 4000 ∧
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f
            (b * N) ≤
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N +
            7 / 720) ∧
    faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ≤ β_uv ∧
    C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) * Real.log 2) *
        β_uv ^ (2 : ℕ) ∧
    UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) β_uv C_rem

/-- **THE RULE OF THE TWO ROUTES FOR SU(2) (`SU2GapPremise`).** "Route A or Route B". If the
    matching fails at some rung of the orbit, it is ignored and the coarse step with the
    sandwich is taken. If the coarse step fails at some coupling (as at a coupling where every
    large box is hot) or the sandwich fails, it is ignored and the matching is taken. -/
def SU2GapPremise (Δ : ℝ) (M M₀ : ℕ) : Prop :=
  SU2MatchingRoute Δ M ∨ SU2CoarseStepRoute M₀

open Aperanton.UnboundedCold in
/-- **PIECE 9 (`su2_coldSequence_of_either_route`).** FOR SU(2) EITHER ROUTE GIVES THE HINGE.
    For every margin `Δ < 1 / 80` there are a base side `M > 0` of Route A and a side `M₀ > 0`
    of Route B such that the premise on the gap gives a cold sequence with summable two-loop
    steps: on the base `M` by the matching (root 1260, `ERF3`), on the base `1` by the coarse
    step and the sandwich (root 1260, `ERF8`, and root 1235, `CSQ3`). -/
theorem su2_coldSequence_of_either_route {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ M M₀ : ℕ, 0 < M ∧ 0 < M₀ ∧
      (SU2GapPremise Δ M M₀ →
        ∃ M_c : ℕ, ColdSequenceWithSummableTwoLoopSteps
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) M_c) := by
  obtain ⟨M, hM, hA⟩ := su2_coldSequence_of_oneSided_matching hΔ
  obtain ⟨M₀, hM₀, hU⟩ := su2_unboundedCold_of_coarse_step
  refine ⟨M, M₀, hM, hM₀, fun hroute => ?_⟩
  rcases hroute with ⟨x₀, δ, hx₀, hx₀', hsum, hmatch⟩ |
    ⟨b, β_uv, C_rem, hb, hstep, hc1, hrem, hsand⟩
  · exact ⟨M, hA hx₀ hx₀' hsum hmatch⟩
  · have htop := (unboundedCold_iff_tendsto_dyadicLastColdSchedule SU2Group
      su2IsCompactConnectedSimpleLieGroup (M₀ := 1) one_pos).mp (hU hb hstep)
    obtain ⟨m_anchor, hm⟩ := (htop.eventually_ge_atTop β_uv).exists
    exact ⟨1, coldSequence_of_uvSandwich_and_anchor su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) rfl (M₀ := 1) hm hc1 hrem hsand⟩

/-! ## Piece 10. SU(2): the theories from either route -/

/-- **PIECE 10 (`su2_groundedTheory_of_either_route`).** THE GROUNDED THEORY OF SU(2) WITH THE
    GAP, FROM EITHER ROUTE. For every margin `Δ < 1 / 80` there are sides `M, M₀ > 0` such
    that the premise on the gap (Route A or Route B) and the four statements on the fields
    give the grounded theory of SU(2) with the gap `log (20 / 17) / ℓ_conf`. -/
theorem su2_groundedTheory_of_either_route
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ M M₀ : ℕ, 0 < M ∧ 0 < M₀ ∧
      (SU2GapPremise Δ M M₀ →
        FieldStatements su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful ℓ_conf →
        ∃ T : GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup,
          T.Δ = Real.log (20 / 17) / ℓ_conf) := by
  obtain ⟨M, M₀, hM, hM₀, hseq⟩ := su2_coldSequence_of_either_route hΔ
  refine ⟨M, M₀, hM, hM₀, fun hroute hfields => ?_⟩
  obtain ⟨M_c, hcold⟩ := hseq hroute
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  exact groundedGap_of_coldSequence_and_reduced_forms su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcold hS3 hS4 hS5 hS6

/-- **PIECE 10 (`su2_completeTheory_of_either_route`).** THE COMPLETE THEORY OF SU(2) FROM
    EITHER ROUTE. For every margin `Δ < 1 / 80` there are sides `M, M₀ > 0` such that the
    premise on the gap (Route A or Route B), the four statements on the fields and the
    statement on the tower give the grounded theory, the complete theory and the complete
    theory of a faithful carrier of SU(2). -/
theorem su2_completeTheory_of_either_route [SimplyConnectedSpace SU2Group]
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ M M₀ : ℕ, 0 < M ∧ 0 < M₀ ∧
      (SU2GapPremise Δ M M₀ →
        FieldStatements su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful ℓ_conf →
        TowerStatement su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful ℓ_conf →
        Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
        (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith))) := by
  obtain ⟨M, M₀, hM, hM₀, hseq⟩ := su2_coldSequence_of_either_route hΔ
  refine ⟨M, M₀, hM, hM₀, fun hroute hfields htower => ?_⟩
  obtain ⟨M_c, hcold⟩ := hseq hroute
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  unfold TowerStatement at htower
  exact clayComplete4D_of_coldSequence_and_reduced_forms su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcold hS3 hS4 hS5 hS6 htower

/-! ## Piece 11. SU(2): the thick-sheet step in the place of the coarse step -/

section ThickSheet

open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-- **THE THICK-SHEET STEP (`SU2ThickSheetStep`).** At every coupling `β_f ≥ 241 / 2000` and
    every side `N ≥ 32 M₀`, on the enlarged box of side `b N`: the neutral sector is cold at
    some `ε` and every one of the eight twisted partition functions of the half box is at
    least `1 - y` times the untwisted one, with `ε - 2 log (1 - y)` at most the defect of the
    box of side `N` at some coupling `β_c` one step below, plus `7 / 720`. -/
def SU2ThickSheetStep (M₀ b : ℕ) : Prop :=
  ∀ (β_f : ℝ) (N : ℕ) [NeZero (b * N)], 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
    ∃ β_c ε y : ℝ, β_f - 241 / 2000 ≤ β_c ∧ β_c ≤ β_f - 241 / 4000 ∧
      0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N +
          7 / 720 ∧
      SectorCold (secH SU2Group su2FundRep β_f (b * N) su2Twist)
        (secF SU2Group su2FundRep β_f (b * N) su2Twist) 0 ε ∧
      ∀ a : SU2Twists,
        (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β_f
            (boxHalf4D (b * N)) ≤
          Zt SU2Group (charPlaq SU2Group su2FundRep) β_f (boxHalf4D (b * N)) (su2Twist a)

/-- **PIECE 11 (`su2_coarseStep_of_thickSheetStep`).** THE THICK-SHEET STEP GIVES THE COARSE
    STEP. With `M₀ > 0` and `b ≥ 1`: a cold neutral sector and twisted ratios near one on the
    enlarged box bound its swap defect by `ε - 2 log (1 - y)` (root 629, `PTWV5`), which the
    step puts under the defect of the smaller box one coupling step below, plus `7 / 720`. -/
theorem su2_coarseStep_of_thickSheetStep {M₀ b : ℕ} (hM₀ : 0 < M₀) (hb : 1 ≤ b)
    (h : SU2ThickSheetStep M₀ b) :
    ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
      ∃ β_c : ℝ, β_f - 241 / 2000 ≤ β_c ∧ β_c ≤ β_f - 241 / 4000 ∧
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f
            (b * N) ≤
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N +
            7 / 720 := by
  intro β_f N hN hβ
  have : NeZero (b * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  obtain ⟨β_c, ε, y, h1, h2, hy0, hy1, hbar, hcold, hrat⟩ := h β_f N hN hβ
  refine ⟨β_c, h1, h2, ?_⟩
  have hk := su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge
    (le_trans (by norm_num : (0 : ℝ) ≤ 241 / 2000) hβ) (b * N) hy0 hy1 hcold hrat
  rw [wilsonPlaq_eq_charPlaq] at hbar ⊢
  exact hk.trans hbar

/-- **PIECE 11 (`su2_coarseStepRoute_of_thickSheetStep`).** ROUTE B OF SU(2) FROM THE
    THICK-SHEET STEP AND THE SANDWICH. -/
theorem su2_coarseStepRoute_of_thickSheetStep {M₀ b : ℕ} (hM₀ : 0 < M₀) (hb : 1 ≤ b)
    (h : SU2ThickSheetStep M₀ b) {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) β_uv C_rem) :
    SU2CoarseStepRoute M₀ := by
  unfold SU2CoarseStepRoute
  exact ⟨b, β_uv, C_rem, hb, su2_coarseStep_of_thickSheetStep hM₀ hb h, hc1, hrem, hsand⟩

end ThickSheet

/-! ## Piece 12. Every group at once, and what root 1260 holds with no premise -/

/-- **PIECE 12.** THE GROUNDED THEORY WITH THE GAP FROM ONE COLD SCHEDULE (root 1260,
    `ERF22`): the four statements on the fields are asked at that schedule alone. -/
alias groundedTheory_of_one_cold_schedule :=
  groundedGap_of_one_cold_twoLoop_schedule_and_reduced_forms

/-- **PIECE 12.** THE COMPLETE THEORY FROM ONE COLD SCHEDULE (root 1260, `ERF27`): the four
    statements and the thirteen clauses of the tower are asked at that schedule alone. -/
alias completeTheory_of_one_cold_schedule :=
  clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms

/-- **PIECE 12.** THE TWO STATEMENTS OF THE TARGET FOR EVERY COMPACT CONNECTED SIMPLE LIE
    GROUP, FROM ONE COLD SCHEDULE PER GROUP (root 1260, `ERF28`). -/
alias clayStatements_of_one_cold_schedule_per_group :=
  clayStatements4D_of_one_cold_schedule_per_group

/-- **PIECE 12, WITH NO PREMISE.** The entry box of SU(2): every coupling of the window
    `0 ≤ β ≤ 241 / 2000` has its box under the bar by any margin (root 1260, `ERF2`). -/
alias su2_entry_box := su2_entry_box_of_decimation

/-- **PIECE 12, WITH NO PREMISE.** The entry box of every compact connected simple Lie group
    (root 1260, `ERF11`). -/
alias everyGroup_entry_box := simple_entry_box_of_oneLink

/-- **PIECE 12, WITH NO PREMISE.** For every compact connected simple Lie group: the mass gap
    of the datum of the time-slice fields along the last cold couplings, the floor of those
    couplings, and the alternative on their limit (root 1260). -/
alias everyGroup_gap_along_lastCold := simple_gap_along_lastCold_floor_and_dichotomy

/-- **PIECE 12, WITH NO PREMISE.** For every compact connected simple Lie group: the boxes of
    the last cold couplings exactly at the bar, their strict growth under doubling, their
    limit (root 1260). -/
alias everyGroup_lastCold_at_the_bar := simple_lastCold_at_the_bar_increasing_and_limit

/-! ## Piece 13. The cold-window step in the place of the coarse step

The walk that gives cold boxes at unbounded couplings calls the coarse step at one kind of
place only: at a coupling `β_f` and a side `N` such that the box of side `N` is cold on the
whole window of couplings one step below `β_f`, and it uses the outcome only to put the
enlarged box under the bar `1 / 45`. The cold-window step asks exactly that and no more. The
coarse step of Piece 9 gives it; the thick-sheet step is asked above a cold window only. -/

section ColdWindow

open Aperanton.UnboundedCold
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-- The sides of the walk: `32 M₀`, then sixteen times `b` times the side before. -/
def walkSide (b M₀ : ℕ) : ℕ → ℕ
  | 0 => 32 * M₀
  | n + 1 => 16 * (b * walkSide b M₀ n)

/-- Every side of the walk is at least `32 M₀`. -/
theorem le_walkSide {b : ℕ} (hb : 1 ≤ b) (M₀ n : ℕ) : 32 * M₀ ≤ walkSide b M₀ n := by
  induction n with
  | zero => exact le_of_eq (by simp only [walkSide])
  | succ m ih =>
    simp only [walkSide]
    exact ih.trans ((Nat.le_mul_of_pos_left _ hb).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)))

/-- **PIECE 13 (`unboundedCold_of_coldWindowStep`).** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE
    COLD-WINDOW STEP. For a compact connected simple Lie group: FROM a side `M₀ > 0` cold on a
    base window `[β_floor, β_IR]` with `β_floor + 2 Δ ≤ β_IR`, and, for one blocking ratio
    `b ≥ 1`, the step asked ONLY ABOVE A COLD WINDOW (at every coupling `β_f ≥ β_IR` and every
    side `N ≥ 32 M₀` whose box is cold at every coupling of `[β_f - 2 Δ, β_f - Δ]`, the box of
    side `b N` is at most `1 / 45` at `β_f`): cold boxes at unbounded couplings. Nothing is
    asked where the smaller box is hot, and no comparison of two defects is asked. -/
theorem unboundedCold_of_coldWindowStep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ b : ℕ} {β_floor β_IR Δ : ℝ} (hM₀ : 0 < M₀) (hb : 1 ≤ b) (hΔ : 0 < Δ)
    (hgap : β_floor + 2 * Δ ≤ β_IR)
    (hbase : ∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      (∀ γ : ℝ, β_f - 2 * Δ ≤ γ → γ ≤ β_f - Δ →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 80) →
      swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hbase_far : ∀ {γ : ℝ}, β_floor ≤ γ → γ ≤ β_IR → ∀ (N : ℕ), 32 * M₀ ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 700 := fun hlo hhi N hN ↦
    (carrier_far L.carrier _ hM₀ (hbase _ hlo hhi) hN).2
  have h32_pos : 0 < 32 * M₀ := Nat.mul_pos (by decide) hM₀
  have hind : ∀ (n : ℕ) {β : ℝ}, β_floor ≤ β → β ≤ β_IR + (n : ℝ) * Δ →
      swapDefect4D G L.carrier.wilsonPlaq β (walkSide b M₀ n) ≤ 1 / 80 := by
    intro n
    induction n with
    | zero =>
      intro β hlo hhi
      simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
      have h700 := hbase_far hlo hhi (32 * M₀) le_rfl
      simp only [walkSide]
      linarith
    | succ m ih =>
      intro β hlo hhi
      by_cases hIR : β ≤ β_IR
      · have h700 := hbase_far hlo hIR (walkSide b M₀ (m + 1)) (le_walkSide hb M₀ (m + 1))
        linarith
      · have hN'_ge : 32 * M₀ ≤ walkSide b M₀ m := le_walkSide hb M₀ m
        have hIR_le : β_IR ≤ β := (not_le.mp hIR).le
        have h45 : swapDefect4D G L.carrier.wilsonPlaq β (b * walkSide b M₀ m) ≤ 1 / 45 := by
          refine hstep β (walkSide b M₀ m) hN'_ge hIR_le fun γ hγ1 hγ2 ↦ ?_
          refine ih (by linarith) ?_
          push_cast at hhi
          linarith
        have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
        rw [hplaq] at h45
        have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G L.carrier.rep β
          (b * walkSide b M₀ m) h45
        simp only [walkSide]
        rwa [← hplaq] at h16
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge (max 0 ((max B β_floor - β_IR) / Δ))
  have hdiv : (max B β_floor - β_IR) / Δ ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hβ_le : max B β_floor ≤ β_IR + (n : ℝ) * Δ := by
    have hm := (div_le_iff₀ hΔ).mp hdiv
    linarith
  exact ⟨max B β_floor, le_max_left B β_floor, walkSide b M₀ n,
    lt_of_lt_of_le h32_pos (le_walkSide hb M₀ n), hind n (le_max_right B β_floor) hβ_le⟩

/-- **THE COLD-WINDOW STEP OF SU(2) (`SU2ColdWindowStep`).** At every coupling
    `β_f ≥ 241 / 2000` and every side `N ≥ 32 M₀` whose box is cold at every coupling of the
    window `[β_f - 241 / 2000, β_f - 241 / 4000]`: the box of side `b N` is at most `1 / 45`
    at `β_f`. -/
def SU2ColdWindowStep (M₀ b : ℕ) : Prop :=
  ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
    (∀ γ : ℝ, β_f - 241 / 2000 ≤ γ → γ ≤ β_f - 241 / 4000 →
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq γ N ≤
        1 / 80) →
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f (b * N) ≤
      1 / 45

/-- **PIECE 13 (`su2_coldWindowStep_of_coarseStep`).** THE COARSE STEP GIVES THE COLD-WINDOW
    STEP: with the smaller box cold at the coupling `β_c` of the coarse step,
    `1 / 80 + 7 / 720 = 1 / 45`. The cold-window step asks no more than the coarse step. -/
theorem su2_coldWindowStep_of_coarseStep {M₀ b : ℕ}
    (h : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
      ∃ β_c : ℝ, β_f - 241 / 2000 ≤ β_c ∧ β_c ≤ β_f - 241 / 4000 ∧
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_f
            (b * N) ≤
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_c N +
            7 / 720) :
    SU2ColdWindowStep M₀ b := by
  intro β_f N hN hβ hwin
  obtain ⟨β_c, h1, h2, h3⟩ := h β_f N hN hβ
  have h4 := hwin β_c h1 h2
  linarith

/-- **PIECE 13 (`su2_unboundedCold_of_coldWindowStep`).** FOR SU(2), COLD BOXES AT UNBOUNDED
    COUPLINGS FROM THE COLD-WINDOW STEP. There is a side `M₀ > 0` (a side of the cold window
    `β ≤ 241 / 2000` of the decimation bound) such that, for every blocking ratio `b ≥ 1`, the
    cold-window step gives cold boxes at unbounded couplings. -/
theorem su2_unboundedCold_of_coldWindowStep :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ {b : ℕ}, 1 ≤ b → SU2ColdWindowStep M₀ b →
      UnboundedCold
        (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  obtain ⟨N₁, hN₁⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  have hM : 0 < max N₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max N₁ 1, hM, ?_⟩
  intro b hb hstep
  refine unboundedCold_of_coldWindowStep su2IsCompactConnectedSimpleLieGroup
    (M₀ := max N₁ 1) (b := b) (β_floor := 0) (β_IR := 241 / 2000) (Δ := 241 / 4000)
    hM hb (by norm_num) (by norm_num) ?_ ?_
  · intro γ hγ hγ'
    exact hN₁ (max N₁ 1) (le_max_left _ _) γ hγ hγ'
  · intro β_f N hN hβ hwin
    refine hstep β_f N hN hβ fun γ h1 h2 ↦ hwin γ ?_ h2
    linarith

/-- **THE THICK-SHEET STEP ABOVE A COLD WINDOW (`SU2ThickSheetColdStep`).** At every coupling
    `β_f ≥ 241 / 2000` and every side `N ≥ 32 M₀` whose box is cold at every coupling of the
    window `[β_f - 241 / 2000, β_f - 241 / 4000]`, on the enlarged box of side `b N` at `β_f`:
    the neutral sector is cold at some `ε` and every one of the eight twisted partition
    functions of the half box is at least `1 - y` times the untwisted one, with
    `ε - 2 log (1 - y) ≤ 1 / 45`. -/
def SU2ThickSheetColdStep (M₀ b : ℕ) : Prop :=
  ∀ (β_f : ℝ) (N : ℕ) [NeZero (b * N)], 32 * M₀ ≤ N → 241 / 2000 ≤ β_f →
    (∀ γ : ℝ, β_f - 241 / 2000 ≤ γ → γ ≤ β_f - 241 / 4000 →
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq γ N ≤
        1 / 80) →
    ∃ ε y : ℝ, 0 ≤ y ∧ y < 1 ∧ ε - 2 * Real.log (1 - y) ≤ 1 / 45 ∧
      SectorCold (secH SU2Group su2FundRep β_f (b * N) su2Twist)
        (secF SU2Group su2FundRep β_f (b * N) su2Twist) 0 ε ∧
      ∀ a : SU2Twists,
        (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β_f
            (boxHalf4D (b * N)) ≤
          Zt SU2Group (charPlaq SU2Group su2FundRep) β_f (boxHalf4D (b * N)) (su2Twist a)

/-- **PIECE 13 (`su2_coldWindowStep_of_thickSheetColdStep`).** THE THICK-SHEET STEP ABOVE A
    COLD WINDOW GIVES THE COLD-WINDOW STEP (root 629, `PTWV5`). -/
theorem su2_coldWindowStep_of_thickSheetColdStep {M₀ b : ℕ} (hM₀ : 0 < M₀) (hb : 1 ≤ b)
    (h : SU2ThickSheetColdStep M₀ b) : SU2ColdWindowStep M₀ b := by
  intro β_f N hN hβ hwin
  have : NeZero (b * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  obtain ⟨ε, y, hy0, hy1, hbar, hcold, hrat⟩ := h β_f N hN hβ hwin
  have hk := su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge
    (le_trans (by norm_num : (0 : ℝ) ≤ 241 / 2000) hβ) (b * N) hy0 hy1 hcold hrat
  rw [wilsonPlaq_eq_charPlaq]
  exact hk.trans hbar

/-- **ROUTE B OF SU(2) ON THE COLD-WINDOW STEP (`SU2ColdWindowRoute`).** For one blocking ratio
    `b ≥ 1`: the cold-window step; and, above one threshold `β_uv` with its two size
    conditions, the sandwich by cold tilts. -/
def SU2ColdWindowRoute (M₀ : ℕ) : Prop :=
  ∃ (b : ℕ) (β_uv C_rem : ℝ), 1 ≤ b ∧ SU2ColdWindowStep M₀ b ∧
    faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ≤ β_uv ∧
    C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) * Real.log 2) *
        β_uv ^ (2 : ℕ) ∧
    UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful) β_uv C_rem

/-- **PIECE 13 (`su2_coldSequence_of_coldWindowRoute`).** FOR SU(2) THE COLD-WINDOW STEP AND
    THE SANDWICH GIVE THE HINGE, on the base side `1`. -/
theorem su2_coldSequence_of_coldWindowRoute :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      (SU2ColdWindowRoute M₀ →
        ColdSequenceWithSummableTwoLoopSteps
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful) 1) := by
  obtain ⟨M₀, hM₀, hU⟩ := su2_unboundedCold_of_coldWindowStep
  refine ⟨M₀, hM₀, ?_⟩
  rintro ⟨b, β_uv, C_rem, hb, hstep, hc1, hrem, hsand⟩
  have htop := (unboundedCold_iff_tendsto_dyadicLastColdSchedule SU2Group
    su2IsCompactConnectedSimpleLieGroup (M₀ := 1) one_pos).mp (hU hb hstep)
  obtain ⟨m_anchor, hm⟩ := (htop.eventually_ge_atTop β_uv).exists
  exact coldSequence_of_uvSandwich_and_anchor su2IsCompactConnectedSimpleLieGroup
    (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful) rfl (M₀ := 1) hm hc1 hrem hsand

/-- **PIECE 13 (`su2_groundedTheory_of_coldWindowRoute`).** THE GROUNDED THEORY OF SU(2) WITH
    THE GAP FROM THE COLD-WINDOW STEP, THE SANDWICH AND THE FOUR STATEMENTS ON THE FIELDS. -/
theorem su2_groundedTheory_of_coldWindowRoute {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      (SU2ColdWindowRoute M₀ →
        FieldStatements su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful ℓ_conf →
        ∃ T : GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup,
          T.Δ = Real.log (20 / 17) / ℓ_conf) := by
  obtain ⟨M₀, hM₀, hseq⟩ := su2_coldSequence_of_coldWindowRoute
  refine ⟨M₀, hM₀, fun hroute hfields => ?_⟩
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  exact groundedGap_of_coldSequence_and_reduced_forms su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ (hseq hroute) hS3 hS4 hS5 hS6

end ColdWindow

/-! ## Piece 14. Route A is a cold orbit

The losses of Route A carry no content of their own. The matching with losses of bounded
partial sums holds exactly when every box along the orbit of the explicit two-loop step is
cold. -/

/-- **PIECE 14 (`matchingRoute_iff_cold_orbit`).** ROUTE A IS A COLD ORBIT. For a faithful
    carrier and a base side `M`: Route A holds if and only if some coupling `x₀ > 0` has every
    box of its orbit under the explicit two-loop step cold, the box of the side `2 ^ k M` at
    the `k`-th point of the orbit. From a cold orbit the margin is `1 / 80` minus the defect
    of the first box, and the loss of a step is the rise of the defect over that step. -/
theorem matchingRoute_iff_cold_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M : ℕ) :
    MatchingRoute F M ↔
      ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ k : ℕ,
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀)
          (dyadicConfBase M k) ≤ 1 / 80 := by
  constructor
  · rintro ⟨x₀, Δ, δ, hx₀, hsum, hentry, hmatch⟩
    have hk : ∀ k : ℕ,
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) ≤
          swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) +
            ∑ j ∈ Finset.range k, δ j := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [hmatch m]
    exact ⟨x₀, hx₀, fun k ↦ by linarith [hk k, hsum k, hentry]⟩
  · rintro ⟨x₀, hx₀, hcold⟩
    have hsum : ∀ k : ℕ,
        ∑ j ∈ Finset.range k,
            (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j + 1] x₀)
                (dyadicConfBase M (j + 1)) -
              swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x₀)
                (dyadicConfBase M j)) ≤
          1 / 80 - swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) := by
      intro k
      rw [Finset.sum_range_sub (fun j ↦ swapDefect4D G F.wilsonPlaq
        ((carrierTwoLoopStep F)^[j] x₀) (dyadicConfBase M j)) k]
      have h := hcold k
      simp only [Function.iterate_zero, id_eq]
      linarith
    unfold MatchingRoute
    exact ⟨x₀, _, _, hx₀, hsum, by linarith, fun k ↦ by linarith⟩

/-! ## Piece 15. The ladder of windows

The cold-window step of Piece 13 is asked at every coupling above the base window, so it is
false for a group that has one coupling at which the enlarged box is above `1 / 45` while the
smaller box is cold on the window below. The ladder of windows asks the step from one window
of couplings to the next: a box that is cold on the `n`-th window gives the enlarged box at
most `1 / 45` on the window after it. It asks nothing between two windows, so such a coupling
can be left between two windows. -/

section WindowLadder

open Aperanton.UnboundedCold
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D

/-- **PIECE 15 (`unboundedCold_of_windowLadder`).** COLD BOXES AT UNBOUNDED COUPLINGS FROM A
    LADDER OF WINDOWS. For a compact connected simple Lie group: FROM windows `[lo n, hi n]`
    of couplings, none empty, whose upper ends are unbounded; a side `M₀ > 0` cold on the
    first window; and, for one blocking ratio `b ≥ 1`, the step from each window to the next
    (for every side `N ≥ 32 M₀` whose box is cold at every coupling of the `n`-th window, the
    box of side `b N` is at most `1 / 45` at every coupling of the window after it): cold
    boxes at unbounded couplings. Nothing is asked at a coupling that lies in no window. -/
theorem unboundedCold_of_windowLadder
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ b : ℕ} (hM₀ : 0 < M₀) (hb : 1 ≤ b) (lo hi : ℕ → ℝ)
    (hne : ∀ n : ℕ, lo n ≤ hi n) (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ hi n)
    (hbase : ∀ γ : ℝ, lo 0 ≤ γ → γ ≤ hi 0 →
      swapDefect4D G L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (n N : ℕ), 32 * M₀ ≤ N →
      (∀ γ : ℝ, lo n ≤ γ → γ ≤ hi n →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 80) →
      ∀ β : ℝ, lo (n + 1) ≤ β → β ≤ hi (n + 1) →
        swapDefect4D G L.carrier.wilsonPlaq β (b * N) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have h32_pos : 0 < 32 * M₀ := Nat.mul_pos (by decide) hM₀
  have hind : ∀ (n : ℕ) (β : ℝ), lo n ≤ β → β ≤ hi n →
      swapDefect4D G L.carrier.wilsonPlaq β (walkSide b M₀ n) ≤ 1 / 80 := by
    intro n
    induction n with
    | zero =>
      intro β hlo hhi
      have h700 : swapDefect4D G L.carrier.wilsonPlaq β (32 * M₀) ≤ 1 / 700 :=
        (carrier_far L.carrier _ hM₀ (hbase β hlo hhi) (le_refl (32 * M₀))).2
      simp only [walkSide]
      linarith
    | succ m ih =>
      intro β hlo hhi
      have h45 : swapDefect4D G L.carrier.wilsonPlaq β (b * walkSide b M₀ m) ≤ 1 / 45 :=
        hstep m (walkSide b M₀ m) (le_walkSide hb M₀ m) ih β hlo hhi
      have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
      rw [hplaq] at h45
      have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G L.carrier.rep β
        (b * walkSide b M₀ m) h45
      simp only [walkSide]
      rwa [← hplaq] at h16
  intro B
  obtain ⟨n, hn⟩ := hunb B
  exact ⟨hi n, hn, walkSide b M₀ n,
    lt_of_lt_of_le h32_pos (le_walkSide hb M₀ n), hind n (hi n) (hne n) le_rfl⟩

/-- **PIECE 15 (`everyGroup_unboundedCold_of_windowLadder`).** FOR EVERY COMPACT CONNECTED
    SIMPLE LIE GROUP THE FIRST WINDOW IS PROVED. With `d` the dimension of the carrier: FROM a
    ladder of windows whose first window lies in `[0, 1 / (24 d)]` and the step from each
    window to the next on the sides `N ≥ 32 · 13728`: cold boxes at unbounded couplings. The
    first window is cold at the side `13728` by the entry box of Piece 12. -/
theorem everyGroup_unboundedCold_of_windowLadder
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {b : ℕ} (hb : 1 ≤ b) (lo hi : ℕ → ℝ)
    (hne : ∀ n : ℕ, lo n ≤ hi n) (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ hi n)
    (hlo : 0 ≤ lo 0) (hhi : hi 0 ≤ 1 / (24 * (L.repDim : ℝ)))
    (hstep : ∀ (n N : ℕ), 32 * 13728 ≤ N →
      (∀ γ : ℝ, lo n ≤ γ → γ ≤ hi n →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 80) →
      ∀ β : ℝ, lo (n + 1) ≤ β → β ≤ hi (n + 1) →
        swapDefect4D G L.carrier.wilsonPlaq β (b * N) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_windowLadder L (M₀ := 13728) (by norm_num) hb lo hi hne hunb
    (fun γ h1 h2 ↦ ?_) hstep
  have h := simple_entry_box_of_oneLink L (le_trans hlo h1) (le_trans h2 hhi) (le_refl 13728)
  linarith

/-- **PIECE 15 (`su2_unboundedCold_of_windowLadder`).** FOR SU(2) THE FIRST WINDOW IS THE
    WINDOW OF THE DECIMATION BOUND. There is a side `M₀ > 0` such that, for every blocking
    ratio `b ≥ 1`, a ladder of windows whose first window lies in `[0, 241 / 2000]` and the
    step from each window to the next on the sides `N ≥ 32 M₀` give cold boxes at unbounded
    couplings. -/
theorem su2_unboundedCold_of_windowLadder :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ {b : ℕ}, 1 ≤ b → ∀ (lo hi : ℕ → ℝ),
      (∀ n : ℕ, lo n ≤ hi n) → (∀ B : ℝ, ∃ n : ℕ, B ≤ hi n) →
      0 ≤ lo 0 → hi 0 ≤ 241 / 2000 →
      (∀ (n N : ℕ), 32 * M₀ ≤ N →
        (∀ γ : ℝ, lo n ≤ γ → γ ≤ hi n →
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq γ N ≤
            1 / 80) →
        ∀ β : ℝ, lo (n + 1) ≤ β → β ≤ hi (n + 1) →
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (b * N) ≤ 1 / 45) →
      UnboundedCold
        (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  obtain ⟨N₁, hN₁⟩ := Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241
  have hM : 0 < max N₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max N₁ 1, hM, ?_⟩
  intro b hb lo hi hne hunb hlo hhi hstep
  refine unboundedCold_of_windowLadder su2IsCompactConnectedSimpleLieGroup
    (M₀ := max N₁ 1) (b := b) hM hb lo hi hne hunb ?_ hstep
  intro γ h1 h2
  exact hN₁ (max N₁ 1) (le_max_left _ _) γ (le_trans hlo h1) (le_trans h2 hhi)

end WindowLadder

/-! ## Piece 16. The anchor is given by cold boxes at unbounded couplings

Route B asks an anchor: one coupling of the last cold schedule at or above the threshold. Cold
boxes at unbounded couplings give it at every threshold, because the last cold schedule of the
base side `1` then tends to infinity. So Route B follows from three things: cold boxes at
unbounded couplings (from the cold-window step, from a ladder of windows, or from any other
statement that gives them), the two size conditions on one threshold, and the sandwich above
it. -/

section AnchorFromUnboundedCold

open Aperanton.UnboundedCold

/-- **PIECE 16 (`sandwichRoute_of_unboundedCold`).** ROUTE B FROM COLD BOXES AT UNBOUNDED
    COUPLINGS. For a compact connected simple Lie group and a faithful carrier: FROM cold boxes
    at unbounded couplings, the two size conditions on a threshold `β_uv` and the sandwich by
    cold tilts above it: Route B on the base side `1`. No anchor is asked. -/
theorem sandwichRoute_of_unboundedCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    SandwichRoute L F 1 := by
  have htop := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L (M₀ := 1) one_pos).mp hU
  obtain ⟨m_anchor, hm⟩ := (htop.eventually_ge_atTop β_uv).exists
  unfold SandwichRoute
  exact ⟨β_uv, C_rem, m_anchor, hm, hc1, hrem, hsand⟩

/-- **PIECE 16 (`coldSequence_of_unboundedCold_and_sandwich`).** THE HINGE FROM COLD BOXES AT
    UNBOUNDED COUPLINGS AND THE SANDWICH: a cold sequence with summable two-loop steps on the
    base side `1`. -/
theorem coldSequence_of_unboundedCold_and_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ColdSequenceWithSummableTwoLoopSteps F 1 :=
  coldSequence_of_sandwichRoute L F hplaq (sandwichRoute_of_unboundedCold L F hU hc1 hrem hsand)

/-- **PIECE 16 (`groundedTheory_of_unboundedCold_and_sandwich`).** THE GROUNDED THEORY WITH
    THE GAP FROM COLD BOXES AT UNBOUNDED COUPLINGS. For a compact connected simple Lie group
    whose carrier is faithful: FROM cold boxes at unbounded couplings, the two size conditions
    on a threshold, the sandwich above it and the four statements on the fields: a grounded
    theory whose gap is `log (20 / 17) / ℓ_conf`. -/
theorem groundedTheory_of_unboundedCold_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  have hseq := coldSequence_of_unboundedCold_and_sandwich L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hU hc1 hrem hsand
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  exact groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ hseq hS3 hS4 hS5 hS6

/-- **PIECE 16 (`completeTheory_of_unboundedCold_and_sandwich`).** THE COMPLETE THEORY FROM
    COLD BOXES AT UNBOUNDED COUPLINGS. For a simply connected compact connected simple Lie
    group whose carrier is faithful: FROM cold boxes at unbounded couplings, the two size
    conditions on a threshold, the sandwich above it, the four statements on the fields and
    the statement on the tower: the grounded theory, the complete theory and the complete
    theory of a faithful carrier. -/
theorem completeTheory_of_unboundedCold_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) := by
  have hseq := coldSequence_of_unboundedCold_and_sandwich L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hU hc1 hrem hsand
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  unfold TowerStatement at htower
  exact clayComplete4D_of_coldSequence_and_reduced_forms L hfaith hℓ hseq hS3 hS4 hS5 hS6
    htower

/-- **PIECE 16 (`everyGroup_completeTheory_of_windowLadder`).** THE COMPLETE THEORY OF EVERY
    GROUP FROM THE LADDER OF WINDOWS. For a simply connected compact connected simple Lie group
    whose carrier is faithful, with `d` the dimension of the carrier: FROM a ladder of windows
    whose first window lies in `[0, 1 / (24 d)]`, the step from each window to the next on the
    sides `N ≥ 32 · 13728`, the two size conditions on a threshold, the sandwich above it, the
    four statements on the fields and the statement on the tower: the grounded theory, the
    complete theory and the complete theory of a faithful carrier. The first window is proved;
    no entry box and no anchor is asked. -/
theorem everyGroup_completeTheory_of_windowLadder
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {b : ℕ} (hb : 1 ≤ b) (lo hi : ℕ → ℝ)
    (hne : ∀ n : ℕ, lo n ≤ hi n) (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ hi n)
    (hlo : 0 ≤ lo 0) (hhi : hi 0 ≤ 1 / (24 * (L.repDim : ℝ)))
    (hstep : ∀ (n N : ℕ), 32 * 13728 ≤ N →
      (∀ γ : ℝ, lo n ≤ γ → γ ≤ hi n →
        swapDefect4D G L.carrier.wilsonPlaq γ N ≤ 1 / 80) →
      ∀ β : ℝ, lo (n + 1) ≤ β → β ≤ hi (n + 1) →
        swapDefect4D G L.carrier.wilsonPlaq β (b * N) ≤ 1 / 45)
    {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) :=
  completeTheory_of_unboundedCold_and_sandwich L hfaith hℓ
    (everyGroup_unboundedCold_of_windowLadder L hb lo hi hne hunb hlo hhi hstep)
    hc1 hrem hsand hfields htower

/-- **PIECE 16 (`su2_completeTheory_of_coldWindowRoute`).** THE COMPLETE THEORY OF SU(2) FROM
    THE COLD-WINDOW STEP. There is a side `M₀ > 0` such that the cold-window step with the
    sandwich (`SU2ColdWindowRoute M₀`), the four statements on the fields and the statement on
    the tower give the grounded theory, the complete theory and the complete theory of a
    faithful carrier of SU(2). -/
theorem su2_completeTheory_of_coldWindowRoute [SimplyConnectedSpace SU2Group]
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      (SU2ColdWindowRoute M₀ →
        FieldStatements su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful ℓ_conf →
        TowerStatement su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful ℓ_conf →
        Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
        Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
        (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
          Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith))) := by
  obtain ⟨M₀, hM₀, hseq⟩ := su2_coldSequence_of_coldWindowRoute
  refine ⟨M₀, hM₀, fun hroute hfields htower => ?_⟩
  obtain ⟨hS3, hS4, hS5, hS6⟩ := hfields
  unfold TowerStatement at htower
  exact clayComplete4D_of_coldSequence_and_reduced_forms su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ (hseq hroute) hS3 hS4 hS5 hS6 htower

end AnchorFromUnboundedCold

/-! ## Piece 17. The lattice half, brick by brick

The statements of the lattice half in the order of the argument, each proved for every compact
connected simple Lie group. The one hypothesis on Wilson's weight among them is the coldness
of the box in the doubling law, which is part of that law. `A(β; N)` is the swap defect of the
box of side `N` at the coupling `β`; the box is cold when `A(β; N) ≤ 1 / 80`. -/

section Bricks

open Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-- **PIECE 17, BRICK 1.** The swap defect is `0` at the coupling `0` and is nonnegative at
    every coupling and every side. -/
theorem brick1_defect_zero_and_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : ℕ) :
    swapDefect4D G L.carrier.wilsonPlaq 0 N = 0 ∧
      0 ≤ swapDefect4D G L.carrier.wilsonPlaq β N :=
  ⟨swapDefect4D_beta_zero G L.carrier.wilsonPlaq N,
    L.carrier.interfaceICrit_swapDefect4D.hA_nonneg β N⟩

/-- **PIECE 17, BRICK 2.** The doubling law: at one coupling, a cold box of side `N` has, at
    the side `2 N`, a defect of at most `68 A²`. -/
theorem brick2_doubling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β : ℝ) (N : ℕ)
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D G L.carrier.wilsonPlaq β (2 * N) ≤
      68 * (swapDefect4D G L.carrier.wilsonPlaq β N) ^ 2 :=
  L.carrier.interfaceICrit_swapDefect4D.hdoub β N hcold

/-- **PIECE 17, BRICK 3.** The entrance: with `d` the dimension of the carrier, every box of
    side `M ≥ 13728` at every coupling `0 ≤ β ≤ 1 / (24 d)` is under the bar by `31 / 2800`. -/
theorem brick3_entrance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β)
    (hβ' : β ≤ 1 / (24 * (L.repDim : ℝ))) {M : ℕ} (hM : 13728 ≤ M) :
    swapDefect4D G L.carrier.wilsonPlaq β M + 31 / 2800 ≤ 1 / 80 :=
  simple_entry_box_of_oneLink L hβ hβ' hM

/-- **PIECE 17, BRICK 4.** The last cold coupling of a side `N > 0`: its box is exactly at the
    bar, every larger coupling is hot at that side, and it rises strictly when the side
    doubles. -/
theorem brick4_lastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N = 1 / 80 ∧
      (∀ β : ℝ, lastColdOf G L N < β → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
      lastColdOf G L N < lastColdOf G L (2 * N) :=
  ⟨lastColdOf_bar G L hN, fun _ h ↦ hot_above_lastColdOf G L hN h,
    lastColdOf_lt_double G L hN⟩

/-- **PIECE 17, BRICK 5.** The gap of the lattice theory: on every base side `M ≠ 0` and at
    every spacing `a_UV > 0`, the Osterwalder–Schrader datum of the time-slice fields along
    the last cold couplings of the sides `13 ^ m * M` has the mass gap `(13 / 80) / (M a_UV)`. -/
theorem brick5_gap_along_lastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    Aperanton.W4Bridge.OSHasMassGap
      (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
        (lastColdScheduleOf G L M) M ha).datum.toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  general_slice_gap_along_lastCold L M ha

/-- **PIECE 17, BRICK 6.** The limit of the last cold couplings: they tend to `+∞`, or they
    tend to a critical coupling `βc > 0` at and above which every box of every positive side
    is hot and just below which, for every bound `K`, every box of a side at most `K` is
    hot. -/
theorem brick6_limit_of_lastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Tendsto (lastColdOf G L) atTop atTop ∨
      ∃ βc : ℝ, 0 < βc ∧ Tendsto (lastColdOf G L) atTop (𝓝 βc) ∧
        (∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N →
          1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
        (∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, βc - ε < β → β ≤ βc →
          ∀ N : ℕ, 0 < N → N ≤ K → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) :=
  lastColdOf_tendsto_dichotomy G L

/-- **PIECE 17, THE BRICK THAT FOLLOWS.** Cold boxes at unbounded couplings are the first
    alternative of Brick 6: they hold exactly when the last cold couplings tend to `+∞`. -/
theorem crossing_iff_lastCold_tendsto
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      Tendsto (lastColdOf G L) atTop atTop :=
  unboundedCold_iff_tendsto_lastColdOf G L

end Bricks

/-! ## Piece 18. The forms that are ruled out, by name

The premises of this module are typed as they are because nearby forms are false or empty.
Each statement below is a theorem of the library, carried here by name or read in the words of
this module. -/

open Aperanton.AnchorRefutesTheUnreachedThresholdOfTheSandwich4D in
/-- **PIECE 18.** With an anchor (a coupling of the last cold schedule of a base side
    `M₀ ≠ 0` at or above `β_uv`) it is false that the last cold coupling of every side lies
    below `β_uv`: the sandwich is not had for free beside the anchor (root 1216). -/
alias anchor_refutes_unreached_threshold := not_lastCold_below_of_anchor

open Aperanton.FirstStatementIsTheWholeTiltSignAndTheUpperEndpoint4D in
/-- **PIECE 18.** The exact form of the sandwich: it holds if and only if `0 ≤ C_rem` and, at
    every side whose last cold coupling is at or above the threshold, the lower end of the step
    is nonnegative, some tilt has a slope `≤ 0` on the whole of `[0, 1]`, and the last cold
    coupling of the doubled side is at most the upper end of the step (root 1221). -/
alias sandwich_exact_form := uvColdTiltSandwich_iff_wholeTilt_and_upperEndpoint

open Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D in
/-- **PIECE 18.** For every bound `n` on the sides there is a coupling beyond which every box
    of a side `0 < N ≤ n` is hot: cold boxes at unbounded couplings ask unbounded sides
    (root 1219). -/
alias bounded_sides_are_hot_beyond := hot_beyond_of_bounded_sides

open Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D in
/-- **PIECE 18.** At the last cold coupling of the side `2 N` the box of the side `N > 0` is
    hot (root 1219). -/
alias half_side_is_hot_at_next_lastCold := half_side_not_cold_at_next_lastCold

/-- **PIECE 18.** The pure two-loop schedule of a faithful carrier (its correction term zero)
    violates the two-loop step bound with the remainder `C_rem / β ^ 2`, for every start, every
    `C_rem` and every tail: the hinge asks a summable error and not that remainder
    (root 1222). -/
theorem pureTwoLoopSchedule_violates_stepSandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β₁ C_rem : ℝ) (m₀ : ℕ) :
    ¬ ∀ m : ℕ, m₀ ≤ m →
      |faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) (m + 1) -
            faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) m -
            faithfulOneLoopSlope F * Real.log 2 -
            (51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2 /
              faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) m| ≤
        C_rem / (faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) m) ^ 2 := by
  have h := Aperanton.PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D.claim
  unfold Aperanton.PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D.Target at h
  exact h.2 G d F β₁ C_rem m₀

/-- **PIECE 18.** The floor of the four-point cumulant fails at the schedule `0`, where the
    measure is the product of Haar measures, for every carrier, scale and base side once the
    torus exponent tends to infinity: the floor is a statement about Wilson's weight
    (root 1230). -/
theorem fourPointFloor_fails_at_haar_schedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) :
    ¬ CubeFieldFourPointFloorHyp F ℓ_conf M₁ K (fun _ => (0 : ℝ)) := by
  have h := @Aperanton.FourPointFloorFailsAtTheHaarSchedule4D.claim
  unfold Aperanton.FourPointFloorFailsAtTheHaarSchedule4D.Target at h
  exact h F hℓ M₁ hK

open Aperanton.FourPointFloorFailsAlongTheFastCoolingSchedule4D in
/-- **PIECE 18.** The floor of the four-point cumulant fails along the fast-cooling schedule
    of every scale `0 < c_min ≤ c_R`; root 1239 also holds that the fast-cooling schedule of
    the scale `min c_R (killingRatio L)` tends to infinity. The floor is asked of the cold
    two-loop schedules and not of every schedule that tends to infinity (root 1239). -/
alias fourPointFloor_fails_along_fastCooling := not_cubeFieldFourPointFloor_fastCool

/-- **PIECE 18.** At the base side `0` a faithful two-loop schedule all of whose dyadic boxes
    are under the bar exists for every carrier, because the defect of the side `0` is `0`: a
    statement that asks a cold schedule binds a base side that is not zero (root 1238). -/
theorem coldSchedule_exists_at_base_zero
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ (β₁ : ℝ) (δβ : ℕ → ℝ), 2 * faithfulOneLoopSlope F ≤ β₁ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) ∧ Tendsto δβ atTop (𝓝 0) ∧
      ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
        (dyadicConfBase 0 m) ≤ 1 / 80 := by
  have h := @Aperanton.ColdScheduleFormsHoldTriviallyAtTheBaseSideZero4D.claim
  unfold Aperanton.ColdScheduleFormsHoldTriviallyAtTheBaseSideZero4D.Target at h
  exact h F

open Aperanton.GroundedScheduleBundleEmpty4D in
/-- **PIECE 18.** The bundle `GroundedContinuumScheduleHypotheses G L` of root 283 has no term,
    for any group: a theorem that takes the bundle concludes nothing (root 340). -/
alias continuumScheduleBundle_isEmpty := groundedContinuumScheduleHypotheses_isEmpty

/-! ## Piece 19. The anchor from a compact window with a free landing

Root 945 states the middle range of the dial on a bounded window: one step `δ_cross > 0` such
that every cold coupling `b` of `[β_anchor, β_uv)` has a cold coupling at least `b + δ_cross`
(`CompactWindowColdGainHyp`). With one cold coupling `β_anchor` it gives the anchor of Route B
at the threshold `β_uv`, on every base side. The premise on the gap is then two statements:
the free landing on the bounded window below the threshold, and the sandwich above the
threshold with its two size conditions. For every group the coupling `β_anchor` is cold when
it lies in `[0, 1 / (24 d)]`. -/

section CompactWindow

open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

/-- **PIECE 19 (`sandwichRoute_of_compactWindow_coldGain`).** ROUTE B FROM A COMPACT WINDOW
    WITH A FREE LANDING. For a compact connected simple Lie group, a faithful carrier and a
    base side `M₀ > 0`: FROM one cold coupling `β_anchor`, the free landing on the window
    `[β_anchor, β_uv)` (root 945's `CompactWindowColdGainHyp`), the two size conditions on
    `β_uv` and the sandwich above `β_uv`: Route B on the base side `M₀`. The anchor is root
    945's entrance of the last cold schedule (`FLG2`). -/
theorem sandwichRoute_of_compactWindow_coldGain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {β_anchor : ℝ}
    (hcold : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor)
    {β_uv C_rem : ℝ} (hgain : CompactWindowColdGainHyp L β_anchor β_uv)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    SandwichRoute L F M₀ := by
  obtain ⟨m_anchor, hm⟩ := uvEntrance_of_compactWindow_coldGain L hM₀ hcold β_uv hgain
  unfold SandwichRoute
  exact ⟨β_uv, C_rem, m_anchor, hm, hc1, hrem, hsand⟩

/-- **PIECE 19 (`everyGroup_coldCoupling_of_entrance`).** For every compact connected simple
    Lie group, with `d` the dimension of the carrier, every coupling `0 ≤ β ≤ 1 / (24 d)` is a
    cold coupling: the box of side `13728` is cold there (the entry box of Piece 12). -/
theorem everyGroup_coldCoupling_of_entrance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ} (hβ : 0 ≤ β)
    (hβ' : β ≤ 1 / (24 * (L.repDim : ℝ))) :
    ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β := by
  have h := simple_entry_box_of_oneLink L hβ hβ' (le_refl 13728)
  exact ⟨13728, by norm_num, by linarith⟩

/-- **PIECE 19 (`everyGroup_groundedTheory_of_compactWindow_coldGain`).** THE GROUNDED THEORY
    WITH THE GAP FROM THE TWO STATEMENTS ON THE GAP. For a compact connected simple Lie group
    whose carrier is faithful, with `d` the dimension of the carrier: FROM the free landing on
    a window `[β_anchor, β_uv)` with `0 ≤ β_anchor ≤ 1 / (24 d)`, the two size conditions on
    `β_uv`, the sandwich above `β_uv` and the four statements on the fields: a grounded theory
    whose gap is `log (20 / 17) / ℓ_conf`. -/
theorem everyGroup_groundedTheory_of_compactWindow_coldGain
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {β_anchor : ℝ} (hβ : 0 ≤ β_anchor) (hβ' : β_anchor ≤ 1 / (24 * (L.repDim : ℝ)))
    {β_uv C_rem : ℝ} (hgain : CompactWindowColdGainHyp L β_anchor β_uv)
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf :=
  groundedTheory_of_either_route L hfaith hℓ (M := 1) Nat.one_pos (M₀ := 1)
    (gapPremise_of_sandwichRoute 1
      (sandwichRoute_of_compactWindow_coldGain L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) Nat.one_pos
        (everyGroup_coldCoupling_of_entrance L hβ hβ') hgain hc1 hrem hsand))
    hfields

/-- **PIECE 19 (`everyGroup_completeTheory_of_compactWindow_coldGain`).** THE COMPLETE THEORY
    FROM THE TWO STATEMENTS ON THE GAP. For a simply connected compact connected simple Lie
    group whose carrier is faithful, with `d` the dimension of the carrier: FROM the free
    landing on a window `[β_anchor, β_uv)` with `0 ≤ β_anchor ≤ 1 / (24 d)`, the two size
    conditions on `β_uv`, the sandwich above `β_uv`, the four statements on the fields and the
    statement on the tower: the grounded theory, the complete theory and the complete theory
    of a faithful carrier. The coupling `β_anchor` is cold by the entrance. No entry box and no
    anchor is asked, and below the threshold the statement is asked on a bounded window. -/
theorem everyGroup_completeTheory_of_compactWindow_coldGain
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {β_anchor : ℝ} (hβ : 0 ≤ β_anchor) (hβ' : β_anchor ≤ 1 / (24 * (L.repDim : ℝ)))
    {β_uv C_rem : ℝ} (hgain : CompactWindowColdGainHyp L β_anchor β_uv)
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hfields : FieldStatements L hfaith ℓ_conf)
    (htower : TowerStatement L hfaith ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) :=
  completeTheory_of_either_route L hfaith hℓ (M := 1) Nat.one_pos (M₀ := 1)
    (gapPremise_of_sandwichRoute 1
      (sandwichRoute_of_compactWindow_coldGain L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) Nat.one_pos
        (everyGroup_coldCoupling_of_entrance L hβ hβ') hgain hc1 hrem hsand))
    hfields htower

end CompactWindow

end

end Aperanton.ClayMasterAssembly4D
