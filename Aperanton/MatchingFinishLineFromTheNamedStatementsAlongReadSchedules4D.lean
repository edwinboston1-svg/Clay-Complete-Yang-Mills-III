/-
  Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
  The finish line of the matching form from the named statements: the four clauses of S1★ on
  the last cold schedule and the statements S3 to S7 along the read schedules give the four
  finish-line structures, the first with the gap of the cold box.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D

set_option linter.style.header false

/-!
# The matching finish line from the named statements along the read schedules

## What it binds
The four clauses of the matching form `LastColdMatchingFourClauses` (S1★ as one proposition),
the read schedules `ColdReadSchedule`, the statements S3 (the annulus moment on the good event),
S4 (`SpanningCutSetCondPlanarSquareBoxHyp`), S5 (`SpanningCutSetFiniteModeO4MidpointHyp`), S6
(`SpanningCutSetLogSubgridTwoLoopCoarseHyp`) and S7
(`FreeBaseTowerClassLayer3BAtLatticeLimitHyp`), the finish lines
`clayComplete4D_of_fourClauses`, `groundedGap_of_fourClauses` and
`clayCompleteCorrelator_of_named_statements`.

## What it proves
* `MNS1` (`clayComplete4D_of_fourClauses_and_named_statements_along_read_schedules`). THE FOUR
  STRUCTURES FROM S1★ AND S3 TO S7. For a simply connected compact connected simple Lie group
  whose carrier is faithful: from the four clauses of the matching form on the last cold
  schedule, S3, S4, S5, S6 at every read schedule, and S7 at every two-loop schedule of the
  group whose dyadic boxes are cold and at the last cold schedule, the four finish-line
  structures are inhabited. The Layer 2A span and the forty-six clauses at the lattice limit
  are derived inside from S3 to S6 and from S7; no anchor and no constant of a remainder is
  asked.
* `MNS2` (`clayComplete4D_with_gap_of_fourClauses_and_named_statements_along_read_schedules`).
  The same with the gap of the first structure in the conclusion:
  `∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf`.
* `MNS3` (`groundedGap_of_fourClauses_and_named_statements_along_read_schedules`). THE
  GROUNDED THEORY WITH ITS GAP FROM S1★ AND S3 TO S6: the seventh statement is not asked.

## How it meets the other roots
The weld of the named statements along the read schedules takes S1 as the sandwich above
`β_uv` with the anchor of S2. Here the same weld is read with S1★ in the place of the
sandwich and the anchor: the divergence of the last cold coupling comes from the four clauses
(`unboundedCold_of_fourClauses`), and every reduced form of the matching form reaches the four
clauses by its lemma `fourClauses_of_…`, so each of them gives the four structures from S3 to
S7 by one composition with `MNS1`.

## Its strength
Each statement takes the four clauses and the named statements as hypotheses; none is derived
here. The count read from the finish line of the named statements stays seven; in the matching
form the statements asked are S1★ and S3 to S7, six in all for the four structures and five
for the grounded theory with its gap.

## The domain of the theorems
Simply connected compact connected simple Lie groups whose carrier is faithful, `ℓ_conf > 0`,
base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheMatchingForm4D

noncomputable section

/-- **`MNS1` (`clayComplete4D_of_fourClauses_and_named_statements_along_read_schedules`).**
    THE FOUR STRUCTURES FROM S1★ AND S3 TO S7: the four clauses of the matching form on the
    last cold schedule, S3, S4, S5, S6 at every read schedule and S7 give the four finish-line
    structures. -/
theorem clayComplete4D_of_fourClauses_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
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
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hunb := unboundedCold_of_fourClauses L F_sc h4
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) atTop atTop :=
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
    have hread : ColdReadSchedule L F_sc M₀ M₁ (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) :=
      coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hK_top hread
    exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L F_sc rfl rfl
      hℓ M₁ K hβ_top hC₀ hMm huv huv1 hε₀ hmgf'
      (hUrsHyp (M₁ := M₁) K _ hK_top hread) (hmidHyp (M₁ := M₁) K _ hK_top hread)
      (hmatchHyp (M₁ := M₁) K _ hK_top hread)).2.2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    clayComplete4D_of_fourClauses L F_sc rfl rfl hℓ h4 hlayer2A_span hlayer3B_cf
  have hread_lc : ColdReadSchedule L F_sc M₀ M₀ (dyadicLastColdSchedule G L M₀) :=
    coldReadSchedule_lastCold L F_sc M₀
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_named_statements L hfaith F_sc hℓ hM₀
      (fun {B} hB ↦ (unboundedCold_iff_frequent_compact_ceiling_step G L hM₀).mp hunb hB)
      (fun K hK_top _ ↦ hmgf (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦ hUrsHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦ hmidHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦
        hmatchHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top hKm ↦ hfb3B_lc K hK_top hKm)
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

/-- **`MNS2`
    (`clayComplete4D_with_gap_of_fourClauses_and_named_statements_along_read_schedules`).**
    The four structures from S1★ and S3 to S7, the first with the gap of the cold box. -/
theorem clayComplete4D_with_gap_of_fourClauses_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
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
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    (∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hunb := unboundedCold_of_fourClauses L F_sc h4
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) atTop atTop :=
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
    have hread : ColdReadSchedule L F_sc M₀ M₁ (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) :=
      coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hK_top hread
    exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L F_sc rfl rfl
      hℓ M₁ K hβ_top hC₀ hMm huv huv1 hε₀ hmgf'
      (hUrsHyp (M₁ := M₁) K _ hK_top hread) (hmidHyp (M₁ := M₁) K _ hK_top hread)
      (hmatchHyp (M₁ := M₁) K _ hK_top hread)).2.2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo hδ0 hcold
  obtain ⟨-, hclay, hfaith_out⟩ :=
    clayComplete4D_of_fourClauses L F_sc rfl rfl hℓ h4 hlayer2A_span hlayer3B_cf
  have hgap := groundedGap_of_fourClauses L F_sc rfl rfl hℓ h4 hlayer2A_span
  have hread_lc : ColdReadSchedule L F_sc M₀ M₀ (dyadicLastColdSchedule G L M₀) :=
    coldReadSchedule_lastCold L F_sc M₀
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_named_statements L hfaith F_sc hℓ hM₀
      (fun {B} hB ↦ (unboundedCold_iff_frequent_compact_ceiling_step G L hM₀).mp hunb hB)
      (fun K hK_top _ ↦ hmgf (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦ hUrsHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦ hmidHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top _ ↦
        hmatchHyp (M₁ := M₀) K (dyadicLastColdSchedule G L M₀) hK_top hread_lc)
      (fun K hK_top hKm ↦ hfb3B_lc K hK_top hKm)
  exact ⟨hgap, hclay, hfaith_out, hcorr⟩

/-- **`MNS3` (`groundedGap_of_fourClauses_and_named_statements_along_read_schedules`).** THE
    GROUNDED THEORY WITH ITS GAP FROM S1★ AND S3 TO S6: the seventh statement is not asked. -/
theorem groundedGap_of_fourClauses_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (h4 : LastColdMatchingFourClauses L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (β_sc m) (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc) :
    ∃ T : GroundedYangMills4D G L, T.Δ = Real.log (20 / 17) / ℓ_conf := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) atTop atTop :=
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
    have hread : ColdReadSchedule L F_sc M₀ M₁ (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) :=
      coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold
    obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ :=
      hmgf (M₁ := M₁) K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) hK_top hread
    exact (uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements L F_sc rfl rfl
      hℓ M₁ K hβ_top hC₀ hMm huv huv1 hε₀ hmgf'
      (hUrsHyp (M₁ := M₁) K _ hK_top hread) (hmidHyp (M₁ := M₁) K _ hK_top hread)
      (hmatchHyp (M₁ := M₁) K _ hK_top hread)).2.2
  exact groundedGap_of_fourClauses L F_sc rfl rfl hℓ h4 hlayer2A_span

end

end Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
