/-
  Aperanton.OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D
  The premise on the gap of the target, in the route of the anchor and the sandwich, asks an
  anchor.  One cold box at one coupling at or above the threshold of the sandwich is that anchor.
-/
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
import Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# One cold box above the threshold is the anchor of the target

## The standard
The target is the structure `ClayCompleteYangMills4D G L` of root 391: the grounded theory with
its gap, the four clauses on local fields, asymptotic freedom, the stress tensor and the operator
product expansion, and the holomorphy in the forward tube.  The statement of the target for
every compact connected simple Lie group is `ClayYangMillsStatement4D` of the same root.  A
premise on the gap is weighed here by one test only: the target follows from it.

## What it binds
`swapDefect4D`, `lastColdOf`, `dyadicLastColdSchedule`, `ColdCoupling` (root 800: some box is
cold at the coupling), `CompactWindowColdGainHyp` (root 945: the free landing on a bounded window
of couplings), `UVColdTiltTwoLoopSandwichAboveHyp` (root 942: the sandwich by cold tilts above a
threshold),
`ColdSequenceWithSummableTwoLoopSteps` (root 1235: the hinge), the four statements on the fields
and the statement on the tower as root 1260 takes them, `GroundedYangMills4D`,
`ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`.

## What it proves
* `OCA1` (`anchor_of_one_cold_box`): one cold box of side `N` at a coupling `β ≥ β_uv` puts the
  last cold schedule of the base side `N` at or above `β_uv` at the index `0`.
* `OCA2` (`coldSequence_of_one_cold_box_and_sandwich`): THE HINGE FROM ONE COLD BOX.  FROM one
  cold box at one coupling at or above `β_uv`, the two size conditions on `β_uv` and the sandwich
  above `β_uv`: a cold sequence with summable two-loop steps on the side of that box.
* `OCA3` (`exists_coldCoupling_gt`): THE COLD COUPLINGS HAVE NO LARGEST ELEMENT.  A cold box of
  side `N` at `b` makes the box of side `32 N` at most `1 / 700` at `b`, and the defect is
  continuous in the coupling: some coupling above `b` is cold.
* `OCA4` (`compactWindowColdGainHyp_of_coldCoupling_ge`), `OCA5`
  (`exists_coldCoupling_ge_of_compactWindowColdGainHyp`), `OCA6`
  (`compactWindowColdGainHyp_iff_exists_coldCoupling_ge`): THE FREE LANDING ON A BOUNDED WINDOW IS
  ONE COLD COUPLING AT OR ABOVE ITS UPPER END.  With `β_anchor` cold, root 945's
  `CompactWindowColdGainHyp L β_anchor β_uv` holds if and only if some coupling `b ≥ β_uv` is
  cold.
* `OCA7` (`everyGroup_freeLanding_iff_one_cold_coupling`): for every compact connected simple Lie
  group and every `0 ≤ β_anchor ≤ 1 / (24 d)`, `d` the dimension of the carrier, the same
  equivalence with no hypothesis on `β_anchor` (the entry box of root 1260).
* `OCA8` (`groundedTheory_of_one_cold_box_and_sandwich`): FROM one cold box at one coupling at or
  above `β_uv`, the two size conditions, the sandwich and the four statements on the fields: a
  grounded theory whose gap is `log (20 / 17) / ℓ_conf`.
* `OCA9` (`completeTheory_of_one_cold_box_and_sandwich`): for a simply connected group, FROM the
  same and the statement on the tower: the grounded theory, the target `ClayCompleteYangMills4D`
  and the target of a faithful carrier.

* `OCA10` (`clayStatements4D_of_one_cold_box_per_group`): THE STATEMENT OF THE TARGET FOR EVERY
  GROUP FROM ONE COLD BOX PER GROUP.  Suppose every compact connected simple Lie group `(G, L)`
  has a simply connected compact connected simple cover with a faithful carrier whose plaquette
  function is the cover's own, a homomorphism onto `G` with finite kernel, a length
  `ℓ_conf > 0`, ONE cold box of the cover at ONE coupling at or above a threshold, the two size
  conditions and the sandwich of the cover above the threshold, and, at every cold faithful
  two-loop schedule of the cover, a two-loop schedule of the group matched to it at every rung
  with the Layer 2A bundle, the Layer 3A transfer and the Layer 3B statement at that schedule.
  Then `ClayYangMillsUniformCarrierStatement4D` and `ClayYangMillsStatement4D` hold (root 1260's
  `ERF28` after `OCA2` and root 1235's `CSQ2`).

## From which hypotheses
`OCA1`, `OCA3` to `OCA7` have no hypothesis beyond the ones they name.  `OCA2`, `OCA8`, `OCA9`
take the sandwich as a hypothesis; `OCA8`, `OCA9` take the four statements on the fields, and
`OCA9` the statement on the tower.  `OCA10` takes, for every group, the one cold box, the
sandwich and the three layer statements as hypotheses.
The module derives none of these, and it derives no cold box
at a coupling above the window of the entry box.

## What the anchor is
By `OCA6` and `OCA7` the part of the premise on the gap that lies below the threshold is one
inequality: `swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80` for one side `N > 0` and one
coupling `β ≥ β_uv`.  The threshold is any `β_uv` at which the two size conditions and the
sandwich hold.
-/

namespace Aperanton.OneColdBoxAnchor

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
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.SimplyConnectedHeatKernelBridge4D

noncomputable section

/-! ## The anchor from one cold box -/

/-- **`OCA1`.** One cold box of side `N` at a coupling `β ≥ β_uv` puts the last cold schedule of
the base side `N` at or above `β_uv` at the index `0`. -/
theorem anchor_of_one_cold_box
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β β_uv : ℝ}
    (hβ : β_uv ≤ β)
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) :
    β_uv ≤ dyadicLastColdSchedule G L N 0 := by
  have h0 : dyadicLastColdSchedule G L N 0 = lastColdOf G L N := by
    simp [dyadicLastColdSchedule, dyadicConfBase]
  rw [h0]
  exact hβ.trans (le_lastColdOf G L hN hcold)

/-- **`OCA2`. THE HINGE FROM ONE COLD BOX.**  FROM one cold box of side `N` at one coupling
`β ≥ β_uv`, the two size conditions on `β_uv` and the sandwich by cold tilts above `β_uv`: a cold
sequence with summable two-loop steps on the base side `N`. -/
theorem coldSequence_of_one_cold_box_and_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {N : ℕ} (hN : 0 < N) {β β_uv C_rem : ℝ} (hβ : β_uv ≤ β)
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ColdSequenceWithSummableTwoLoopSteps F N := by
  have : NeZero N := ⟨hN.ne'⟩
  exact coldSequence_of_uvSandwich_and_anchor L F hplaq
    (anchor_of_one_cold_box L hN hβ hcold) hc1 hrem hsand

/-! ## The free landing on a bounded window is one cold coupling at or above its upper end -/

/-- **`OCA3`. THE COLD COUPLINGS HAVE NO LARGEST ELEMENT.**  Above every cold coupling there is
a cold coupling. -/
theorem exists_coldCoupling_gt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {b : ℝ}
    (h : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b) :
    ∃ b' : ℝ, b < b' ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b' := by
  obtain ⟨N, hN, hc⟩ := h
  have h700 : swapDefect4D G L.carrier.wilsonPlaq b (32 * N) ≤ 1 / 700 :=
    (carrier_far L.carrier b hN hc (le_refl (32 * N))).2
  have hlt : swapDefect4D G L.carrier.wilsonPlaq b (32 * N) < 1 / 80 := by
    have : (1 / 700 : ℝ) < 1 / 80 := by norm_num
    linarith
  have hcont : Continuous (fun x : ℝ => swapDefect4D G L.carrier.wilsonPlaq x (32 * N)) :=
    Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq (32 * N)
  have hnear : ∀ᶠ x in 𝓝 b, swapDefect4D G L.carrier.wilsonPlaq x (32 * N) < 1 / 80 :=
    (hcont.tendsto b).eventually (gt_mem_nhds hlt)
  have hright : ∀ᶠ x in 𝓝[>] b,
      swapDefect4D G L.carrier.wilsonPlaq x (32 * N) < 1 / 80 ∧ b < x :=
    (hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨x, hx, hbx⟩ := hright.exists
  exact ⟨x, hbx, 32 * N, Nat.mul_pos (by norm_num) hN, hx.le⟩

/-- **`OCA4`.**  A cold coupling at or above `β_uv` gives the free landing on every window
`[β_anchor, β_uv)`. -/
theorem compactWindowColdGainHyp_of_coldCoupling_ge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor : ℝ) {β_uv b : ℝ} (hb : β_uv ≤ b)
    (hc : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b) :
    CompactWindowColdGainHyp L β_anchor β_uv := by
  obtain ⟨b', hlt, hc'⟩ := exists_coldCoupling_gt L hc
  refine ⟨b' - β_uv, by linarith, fun x _ hx _ => ⟨b', by linarith, hc'⟩⟩

/-- **`OCA5`.**  FROM a cold coupling `β_anchor` and the free landing on `[β_anchor, β_uv)`: a
cold coupling at or above `β_uv`. -/
theorem exists_coldCoupling_ge_of_compactWindowColdGainHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ}
    (hcold : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor)
    (hgain : CompactWindowColdGainHyp L β_anchor β_uv) :
    ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b := by
  obtain ⟨m, hm⟩ := uvEntrance_of_compactWindow_coldGain L (M₀ := 1) one_pos hcold β_uv hgain
  refine ⟨dyadicLastColdSchedule G L 1 m, hm, dyadicConfBase 1 m,
    dyadicConfBase_pos one_pos m, ?_⟩
  exact lastColdOf_mem G L (dyadicConfBase_pos one_pos m)

/-- **`OCA6`. THE FREE LANDING ON A BOUNDED WINDOW IS ONE COLD COUPLING AT OR ABOVE ITS UPPER
END.**  With `β_anchor` cold: root 945's free landing on `[β_anchor, β_uv)` holds if and only if
some coupling `b ≥ β_uv` is cold. -/
theorem compactWindowColdGainHyp_iff_exists_coldCoupling_ge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor β_uv : ℝ}
    (hcold : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor) :
    CompactWindowColdGainHyp L β_anchor β_uv ↔
      ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b := by
  constructor
  · exact exists_coldCoupling_ge_of_compactWindowColdGainHyp L hcold
  · rintro ⟨b, hb, hc⟩
    exact compactWindowColdGainHyp_of_coldCoupling_ge L β_anchor hb hc

/-- **`OCA7`.**  For every compact connected simple Lie group, with `d` the dimension of the
carrier and `0 ≤ β_anchor ≤ 1 / (24 d)`: the free landing on `[β_anchor, β_uv)` holds if and only
if some coupling `b ≥ β_uv` is cold.  The coupling `β_anchor` is cold by the entry box of root
1260. -/
theorem everyGroup_freeLanding_iff_one_cold_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor : ℝ} (hlo : 0 ≤ β_anchor)
    (hhi : β_anchor ≤ 1 / (24 * (L.repDim : ℝ))) (β_uv : ℝ) :
    CompactWindowColdGainHyp L β_anchor β_uv ↔
      ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b := by
  have hentry := simple_entry_box_of_oneLink L hlo hhi (le_refl 13728)
  have hcold : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor :=
    ⟨13728, by norm_num, by linarith⟩
  exact compactWindowColdGainHyp_iff_exists_coldCoupling_ge L hcold

/-! ## The theories from one cold box above the threshold -/

/-- **`OCA8`. THE GROUNDED THEORY WITH THE GAP FROM ONE COLD BOX ABOVE THE THRESHOLD.**  For a
compact connected simple Lie group whose carrier is faithful: FROM one cold box of side `N` at
one coupling `β ≥ β_uv`, the two size conditions on `β_uv`, the sandwich above `β_uv` and the
four statements on the fields: a grounded theory whose gap is `log (20 / 17) / ℓ_conf`. -/
theorem groundedTheory_of_one_cold_box_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {N : ℕ} (hN : 0 < N) {β β_uv C_rem : ℝ}
    (hβ : β_uv ≤ β)
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80)
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf :=
  groundedGap_of_coldSequence_and_reduced_forms L hfaith hℓ
    (coldSequence_of_one_cold_box_and_sandwich L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hN hβ hcold hc1 hrem hsand)
    hS3 hS4 hS5 hS6

/-- **`OCA9`. THE TARGET FROM ONE COLD BOX ABOVE THE THRESHOLD.**  For a simply connected compact
connected simple Lie group whose carrier is faithful: FROM one cold box of side `N` at one
coupling `β ≥ β_uv`, the two size conditions on `β_uv`, the sandwich above `β_uv`, the four
statements on the fields and the statement on the tower: the grounded theory, the target
`ClayCompleteYangMills4D G L` and the target of a faithful carrier. -/
theorem completeTheory_of_one_cold_box_and_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {N : ℕ} (hN : 0 < N) {β β_uv C_rem : ℝ}
    (hβ : β_uv ≤ β)
    (hcold : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80)
    (hc1 : faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hS3 : SignProductsAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS4 : FourPointFloorAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS5 : TestFreeMidpointAlongColdTwoLoopSchedules
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (hS6 : WilsonTwoPointMatchAlongColdTwoLoopSchedules L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf)
    (htower : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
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
          (twoLoopBetaSchedule G L β_cross δβ_G)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) :=
  clayComplete4D_of_coldSequence_and_reduced_forms L hfaith hℓ
    (coldSequence_of_one_cold_box_and_sandwich L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hN hβ hcold hc1 hrem hsand)
    hS3 hS4 hS5 hS6 htower

/-! ## The statement of the target for every group from one cold box per group -/

section EveryGroup

open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Aperanton.UVOctaveScales4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum

/-- **`OCA10`. THE STATEMENT OF THE TARGET FOR EVERY GROUP FROM ONE COLD BOX PER GROUP.**  Suppose
every compact connected simple Lie group `(G, L)` has a simply connected compact connected simple
cover with a faithful carrier whose plaquette function is the cover's own, a homomorphism onto
`G` with finite kernel, a length `ℓ_conf > 0`, ONE cold box of the cover of side `N` at ONE
coupling `β ≥ β_uv`, the two size conditions on `β_uv`, the sandwich of the cover above `β_uv`,
and, at every cold faithful two-loop schedule of the cover, a two-loop schedule of the group
matched to it at every rung and an exponent `K_min` such that, on every torus exponent that tends
to infinity and is at least `K_min`, the Layer 2A bundle, the Layer 3A transfer and the Layer 3B
statement hold at that schedule.  Then the uniform-carrier statement and the statement of the
target hold. -/
theorem clayStatements4D_of_one_cold_box_per_group
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (_hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_hℓ : 0 < ℓ_conf) (N : ℕ) (_hN : 0 < N) (β β_uv C_rem : ℝ),
        β_uv ≤ β ∧
        swapDefect4D G_sc L_sc.carrier.wilsonPlaq β N ≤ 1 / 80 ∧
        faithfulOneLoopSlope F_sc ≤ β_uv ∧
        C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ) ∧
        UVColdTiltTwoLoopSandwichAboveHyp L_sc F_sc β_uv C_rem ∧
        ∀ (M₁ : ℕ) [NeZero M₁] (β_sc₁ : ℝ), 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
          ∀ (δβ_sc₁ : ℕ → ℝ), (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D G_sc F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ (β_cross : ℝ) (δβ_G : ℕ → ℝ) (Δβ_1loop : ℝ) (K_min : ℕ → ℕ),
            2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
            (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) ∧
            Tendsto δβ_G atTop (𝓝 0) ∧
            (∀ m : ℕ,
              killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
                faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) ∧
            (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
              CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) ∧
            (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
              ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
                ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                  ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                  ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                    y ∈ ballN k
                      ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                    let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
                    let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
                    let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                    let Z_sc := killingAmplitudeRatio F_sc L *
                      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                    |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                        (twoLoopSpacing ℓ_conf M₁ m)
                        (rescaledCubeField L.carrier Z_G β_G
                          (cube4 (twoLoopTorusSide M₁ K m))) k y -
                      siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                        (twoLoopSpacing ℓ_conf M₁ m)
                        (faithfulRescaledCubeField F_sc Z_sc β_sc
                          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
            (∀ K : ℕ → ℕ, (∀ m : ℕ, K_min m ≤ K m) → Tendsto K atTop atTop →
              Layer3BSubExpMGFAtScheduleHyp (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L
                ℓ_conf Δβ_1loop M₁ β_cross δβ_G
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K)) :
    ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D := by
  refine clayStatements4D_of_one_cold_schedule_per_group fun G _ _ _ _ _ _ _ _ L => ?_
  obtain ⟨G_sc, i1, i2, i3, i4, i5, i6, i7, i8, i9, L_sc, d_sc, F_sc, hplaq, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, N, hN, β, β_uv, C_rem, hβ, hcold, hc1, hrem, hsand, hrest⟩ := hall G L
  have hseq : ColdSequenceWithSummableTwoLoopSteps F_sc N :=
    coldSequence_of_one_cold_box_and_sandwich L_sc F_sc hplaq hN hβ hcold hc1 hrem hsand
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, h6⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence F_sc hseq
  have hM₁ : NeZero (dyadicConfBase N m₀) := ⟨(dyadicConfBase_pos hN m₀).ne'⟩
  obtain ⟨β_cross, δβ_G, Δβ_1loop, K_min, hβc, hδG_lo, hδG_zero, hmatch, h2A, h3A, h3B⟩ :=
    hrest (dyadicConfBase N m₀) β₀ h1 δβ h2 h3 h6
  exact ⟨G_sc, i1, i2, i3, i4, i5, i6, i7, i8, i9, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, dyadicConfBase N m₀, hM₁, β₀, h1, δβ, h2, β_cross, hβc, δβ_G, hδG_lo,
    hδG_zero, Δβ_1loop, K_min, h6, hmatch, h2A, h3A, h3B⟩

end EveryGroup

end

end Aperanton.OneColdBoxAnchor
