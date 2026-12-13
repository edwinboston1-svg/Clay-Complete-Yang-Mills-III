/-
  Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
  Root 960's weld of the four finish-line structures asks the named statements S3 to S7 of
  every schedule that tends to infinity; its own fast-cool bed refutes S4 and S6 there. Here:
  the two refutations as theorems, the family of schedules that the proof of the weld reads
  (the faithful two-loop schedules whose dyadic boxes are cold, and the last cold schedule),
  and the weld with every statement asked along that family only.
-/
import Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D

/-!
# The four finish-line structures from the named statements along the schedules that are read

## What it binds

Wilson's expectation `ymExpect4D` on the cubes of the two-loop torus tower along a coupling
schedule, the swap defect `swapDefect4D` and the last cold schedule
`dyadicLastColdSchedule`, the faithful two-loop schedules `faithfulTwoLoopBetaSchedule`, the
named statements of the finish line (root 942's `UVColdTiltTwoLoopSandwichAboveHyp`, the
clause hmgf on the spanning-cut-set event, the statements of roots 933, 934, 935 on the
conditioned ensemble, root 937's `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`), root 960's
fast-cool schedule, and the four finish-line structures `GroundedYangMills4D`,
`ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`,
`ClayCompleteCorrelatorYangMills4D`.

## What the module proves

* `FRS1` (`not_condPlanarSquareBox_at_every_divergent_schedule`,
  `not_logSubgridTwoLoopCoarse_at_every_divergent_schedule`). S4 AND S6 ARE STATEMENTS ABOUT
  THE RATE OF THE SCHEDULE: for every compact connected simple Lie group with a faithful
  carrier whose plaquette function is the group's, the statement
  `SpanningCutSetCondPlanarSquareBoxHyp` asked of every torus exponent that tends to infinity
  and EVERY schedule that tends to infinity is false, and so is
  `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (root 960's fast-cool schedule tends to infinity
  and both fail on it).
* `FRS2` (`ColdReadSchedule`, `coldReadSchedule_of_cold_twoLoop`,
  `coldReadSchedule_lastCold`, `coldReadSchedule_cold_dyadic_boxes`). THE SCHEDULES THAT ARE
  READ: at the base sides `M₀`, `M₁`, a schedule is read when it is a faithful two-loop
  schedule (`2 c₁ ≤ β₁`, `-c₁ ≤ δβ`, `δβ → 0`) whose dyadic boxes `2^m M₁` are cold, or when
  `M₁ = M₀` and it is the last cold schedule of the base `M₀`. At every read schedule the
  dyadic box `2^m M₁` is cold at the schedule's value at `m` (for the carrier of the group).
* `FRS3` (`clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules`). THE WELD
  OF THE FOUR STRUCTURES WITH EVERY STATEMENT ASKED WHERE IT IS READ: for a simply connected
  compact connected simple Lie group whose carrier is faithful: FROM S1 (root 942's sandwich
  above `β_uv` with remainder `C_rem`), S2 in the form of one inequality on one box
  (`β_uv ≤` the last cold schedule at one index, with `c₁ ≤ β_uv` and
  `C_rem ≤ (c₁ log 2 / 2) β_uv²`), and hmgf (S3), S4, S5, S6 at every read schedule, and S7
  at every two-loop schedule of the group whose dyadic boxes are cold and at the last cold
  schedule: the four finish-line structures are inhabited.

## How it meets the other roots

Root 960's `clayComplete4D_of_uvSandwich_and_named_statements` has the same conclusion and
the same proof; its list asks S3 to S7 of every schedule that tends to infinity, and by
`FRS1` no group meets that list. `FRS3` is that weld with the quantifier of each statement cut
down to the two families that its proof reads, so that the list is not refuted by the
fast-cool bed: a fast-cool schedule is far above the last cold value of every dyadic box,
and a read schedule keeps every dyadic box cold (`FRS2`). Root 941's scoreboard (the
correlator structure from six hypotheses along the last cold schedule) is the last step of
the proof. From this root on the count of the finish line is read here: a module counts
when it removes one of the hypotheses of `FRS3`.

## Its strength

`FRS1` and `FRS2` have no hypothesis beyond the ones they name. `FRS3` takes S1, the
inequality of S2 and the statements S3 to S7 along the read schedules as hypotheses; no
statement of the module derives one of them.

## The domain of the theorems

`FRS1`, `FRS2`: every compact connected simple Lie group with a faithful carrier (for `FRS1`
with plaquette function the group's), every `ℓ_conf > 0`. `FRS3`: simply connected compact
connected simple Lie groups whose carrier is faithful, `ℓ_conf > 0`, base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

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

noncomputable section

/-! ## Section 1 (`FRS1`). S4 and S6 asked of every divergent schedule -/

/-- **`FRS1` (`not_condPlanarSquareBox_at_every_divergent_schedule`).** S4 asked of every
    schedule that tends to infinity is false: root 960's fast-cool schedule tends to infinity
    and the conditioned planar-square statement fails on it. -/
theorem not_condPlanarSquareBox_at_every_divergent_schedule
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ¬ (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc) := by
  intro h
  have hd := fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6 L_sc F_sc hplaq hℓ 1 id
  exact hd.2.2.1 (h (M₁ := 1) id _ tendsto_id hd.1)

/-- **`FRS1` (`not_logSubgridTwoLoopCoarse_at_every_divergent_schedule`).** S6 asked of every
    schedule that tends to infinity is false, the same way. -/
theorem not_logSubgridTwoLoopCoarse_at_every_divergent_schedule
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hplaq : F_sc.wilsonPlaq = L_sc.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    ¬ (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L_sc F_sc ℓ_conf M₁ K β_sc) := by
  intro h
  have hd := fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6 L_sc F_sc hplaq hℓ 1 id
  exact hd.2.2.2.1 (h (M₁ := 1) id _ tendsto_id hd.1)

/-! ## Section 2 (`FRS2`). The schedules that the weld reads -/

/-- **`FRS2` (`ColdReadSchedule`).** The schedules that the weld reads at the base sides `M₀`
    and `M₁`: a faithful two-loop schedule whose dyadic boxes `2^m M₁` are cold, or (at
    `M₁ = M₀`) the last cold schedule of the base `M₀`. -/
def ColdReadSchedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ M₁ : ℕ) (β_sc : ℕ → ℝ) : Prop :=
  (∃ (β₁ : ℝ) (δβ : ℕ → ℝ),
      2 * faithfulOneLoopSlope F_sc ≤ β₁ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m) ∧
      Tendsto δβ atTop (𝓝 0) ∧
      (∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β₁ δβ m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
      β_sc = faithfulTwoLoopBetaSchedule F_sc β₁ δβ) ∨
    (M₁ = M₀ ∧ β_sc = dyadicLastColdSchedule G L M₀)

/-- **`FRS2` (`coldReadSchedule_of_cold_twoLoop`).** A faithful two-loop schedule whose dyadic
    boxes are cold is read. -/
theorem coldReadSchedule_of_cold_twoLoop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) {M₁ : ℕ} {β₁ : ℝ} {δβ : ℕ → ℝ}
    (hβ₁ : 2 * faithfulOneLoopSlope F_sc ≤ β₁)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (hcold : ∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β₁ δβ m) (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ColdReadSchedule L F_sc M₀ M₁ (faithfulTwoLoopBetaSchedule F_sc β₁ δβ) :=
  Or.inl ⟨β₁, δβ, hβ₁, hδ_lo, hδ_zero, hcold, rfl⟩

/-- **`FRS2` (`coldReadSchedule_lastCold`).** The last cold schedule of the base `M₀` is read at
    `M₁ = M₀`. -/
theorem coldReadSchedule_lastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) :
    ColdReadSchedule L F_sc M₀ M₀ (dyadicLastColdSchedule G L M₀) :=
  Or.inr ⟨rfl, rfl⟩

/-- **`FRS2` (`coldReadSchedule_cold_dyadic_boxes`).** A READ SCHEDULE KEEPS EVERY DYADIC BOX
    COLD: for a carrier whose plaquette function is the group's and `M₀ > 0`, at every read
    schedule the box of side `2^m M₁` has swap defect at most `1/80` at the schedule's value
    at `m`. -/
theorem coldReadSchedule_cold_dyadic_boxes
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {M₀ M₁ : ℕ} (hM₀ : 0 < M₀) {β_sc : ℕ → ℝ}
    (h : ColdReadSchedule L F_sc M₀ M₁ β_sc) (m : ℕ) :
    swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80 := by
  rcases h with ⟨β₁, δβ, _, _, _, hcold, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcold m
  · rw [hplaq]
    exact lastColdOf_mem G L (dyadicConfBase_pos hM₀ m)

/-! ## Section 3 (`FRS3`). The weld along the read schedules -/

/-- **`FRS3` (`clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules`).** THE
    WELD OF THE FOUR STRUCTURES WITH EVERY STATEMENT ASKED WHERE IT IS READ. For a simply
    connected compact connected simple Lie group whose carrier is faithful: from S1 (root
    942's sandwich above `β_uv`), S2 as one inequality on one box, hmgf (S3), S4, S5, S6 at
    every read schedule, and S7 at every two-loop schedule of the group whose dyadic boxes
    are cold and at the last cold schedule: the four finish-line structures are inhabited. -/
theorem clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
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
  obtain ⟨_, hunb, htend_lc, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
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
    clayComplete4D_of_uv_coldTilt_twoLoop_sandwich L F_sc rfl rfl hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hlayer2A_span hlayer3B_cf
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

end

end Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
