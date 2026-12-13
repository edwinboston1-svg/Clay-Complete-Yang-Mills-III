/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
import Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D

/-!
# The entry form of the matching reduces to the four clauses
(`Aperanton.EntryFormOfTheMatchingReducesToTheFourClauses4D`, `EFC1`)

Root 1144 holds the matching form S1★ as one proposition, `LastColdMatchingFourClauses`, with
five reduced forms that reach it. Each of them asks its slope clause and its window clause, or
what replaces them, at every rung along the last cold schedule. Root 1146 derives both clauses at
every rung from ONE box (the entry box) and a matching stated above a threshold in the base
coordinate. Here that is a sixth reduced form: the entry form reaches the four clauses.

## What it proves

**`EFC1` (`fourClauses_of_entry_box`).** The two-loop form of the one-step coupling `S` with a
summable remainder and the two-ladder base data with a summable oscillation, as in the four
clauses; and, in the place of the slope clause and the window clause: the box of the side
`2 ^ m₀ M₀` with a clean crossing above the threshold `X` (slope `κ₀` on the window of half-width
`w₀` about its last cold coupling, margin `η₀` beyond it), an inverse step `R` of `S` whose
iterates are bi-Lipschitz above `X` with the constants `c_lo`, `c_hi` and onto, the matching of
consecutive rungs in the base coordinate with errors adding up to `Δ < min (κ₀ t) η₀` and
increments of the errors adding up to `E < κ₀`, and the two fits `2 c_hi t ≤ c_lo (w₀ - t)` and
`c_lo (w₀ - t) ≤` the last cold coupling of the entry box. Then
`LastColdMatchingFourClauses L F_sc M₀` holds, with the slope `(κ₀ - E) / c_hi` and the window
`c_lo (w₀ - t)`.

## Its strength

A composition of root 1146 with the packing lemma of root 1144; through
`unboundedCold_of_fourClauses`
and `clayComplete4D_of_fourClauses` the entry form reaches what the four clauses reach. The entry
box, the matching, the inverse step, the two-loop form and the base data are hypotheses and are
not derived here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.EntryFormOfTheMatchingReducesToTheFourClauses4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
open Aperanton.LastColdOneStepSignFromTheWindow4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.CorrelatorFormOfTheMatchingFinishLine4D
open Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
open Aperanton.LastColdStepRemainderFromASecondOrderBound4D
open Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D
open Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D
open Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D

open Aperanton.LogSumOfLevelsCurvaturePlusSpread4D
open Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D
open Filter Topology
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D

/-- **`EFC1` (`fourClauses_of_entry_box`).** THE ENTRY FORM REDUCES TO THE FOUR CLAUSES: the slope
    clause and the window clause at every rung from the entry box and the matching above the
    threshold. -/
theorem fourClauses_of_entry_box
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (S r R : ℝ → ℝ) (δ δm ε : ℕ → ℝ) (m₀ : ℕ)
    {X w₀ κ₀ η₀ t Δ E c_lo c_hi : ℝ}
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ k x' x, X ≤ x' → x' ≤ x → c_lo * (x - x') ≤ R^[k] x - R^[k] x')
    (hhi : ∀ k x' x, X ≤ x' → x' ≤ x → R^[k] x - R^[k] x' ≤ c_hi * (x - x'))
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hSR : ∀ k x, X ≤ x → S (R^[k + 1] x) = R^[k] x)
    (hX : X ≤ lastColdOf G L (2 ^ m₀ * M₀) - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, lastColdOf G L (2 ^ m₀ * M₀) - w₀ ≤ x' → x' ≤ x →
      x ≤ lastColdOf G L (2 ^ m₀ * M₀) + w₀ →
      κ₀ * (x - x') ≤ swapDefect4D G L.carrier.wilsonPlaq x (2 ^ m₀ * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq x' (2 ^ m₀ * M₀))
    (hmargin0 : ∀ x, lastColdOf G L (2 ^ m₀ * M₀) + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x (2 ^ m₀ * M₀))
    (hmatch : ∀ k x, X ≤ x →
      |swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * (2 ^ m₀ * M₀)) -
        swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * (2 ^ m₀ * M₀))| ≤ δm k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δm j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀)
    (hlip : ∀ k x' x, X ≤ x' → x' ≤ x →
      |(swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * (2 ^ m₀ * M₀)) -
          swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * (2 ^ m₀ * M₀))) -
        (swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x') (2 ^ (k + 1) * (2 ^ m₀ * M₀)) -
          swapDefect4D G L.carrier.wilsonPlaq (R^[k] x') (2 ^ k * (2 ^ m₀ * M₀)))| ≤
        ε k * (x - x'))
    (hE : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E) (hEκ : E < κ₀)
    (hwin_fit : c_hi * (2 * t) ≤ c_lo * (w₀ - t))
    (hw_fit : c_lo * (w₀ - t) ≤ lastColdOf G L (2 ^ m₀ * M₀)) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  have hM₁ : 0 < 2 ^ m₀ * M₀ := Nat.mul_pos (pow_pos two_pos m₀) (NeZero.pos M₀)
  obtain ⟨hsl, hwn⟩ := slope_and_window_at_every_rung_of_entry_box G L hM₁ hc_lo hc_hi hlo hhi
    hsurj hSR hX ht0 ht hκ₀ hslope0 hmargin0 hmatch hΔ hΔκ hΔη hlip hE hEκ.le
  have hside : ∀ k : ℕ, 2 ^ (m₀ + k) * M₀ = 2 ^ k * (2 ^ m₀ * M₀) := fun k ↦ by
    rw [pow_add]
    ring
  have hsched : ∀ k : ℕ, dyadicLastColdSchedule G L M₀ (m₀ + k) =
      lastColdOf G L (2 ^ k * (2 ^ m₀ * M₀)) := fun k ↦ by
    change lastColdOf G L (2 ^ (m₀ + k) * M₀) = _
    rw [hside k]
  refine fourClauses_of_four_clauses L F_sc S r (κ := (κ₀ - E) / c_hi) (w := c_lo * (w₀ - t))
    δ m₀ (div_pos (by linarith) hc_hi) hδ0 hδs hrs
    hS ?_ ?_ ?_ htwo
  · intro m hm β β' hβ hβ'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hsched k] at hβ hβ'
    rw [hside k]
    exact hsl k β β' hβ hβ'
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : dyadicLastColdSchedule G L M₀ (m₀ + k + 1) =
        lastColdOf G L (2 ^ (k + 1) * (2 ^ m₀ * M₀)) := by
      have h := hsched (k + 1)
      rwa [← add_assoc] at h
    rw [h1, hsched k]
    exact (hwn k).trans hwin_fit
  · have h0 := hsched 0
    simp only [add_zero, pow_zero, one_mul] at h0
    rw [h0]
    exact hw_fit

end Aperanton.EntryFormOfTheMatchingReducesToTheFourClauses4D
