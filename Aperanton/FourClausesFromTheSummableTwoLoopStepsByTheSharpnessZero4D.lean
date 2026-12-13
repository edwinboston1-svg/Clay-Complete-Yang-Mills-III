/-
  Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
  The two-ladder base data at the sharpness zero are the one-step matching of the box tests
  themselves, and the four clauses of the matching form follow from the summable two-loop steps
  of the last cold schedule alone.
-/
import Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
import Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

set_option linter.style.header false

/-!
# The four clauses from the summable two-loop steps, by the sharpness zero

## What it binds
The stapled block kernel `stapledBlockKer` at the sharpness zero, the block ladder `blockAlong`,
the two-ladder base data `TwoLadderBaseData`, the box test `swapDefect4D`, the last cold
schedule `dyadicLastColdSchedule`, and the four clauses of the matching form
`LastColdMatchingFourClauses` (the statement S1★ as one proposition).

## What it proves
* `SZ1` (`blockTheory_zero_half`, `blockTheory_zero_full`, `blockAlong_replicate_zero_const`).
  One blocking at the sharpness zero turns any pair of weights into a pair of constants, and so
  does every ladder of at least one rung at the sharpness zero.
* `SZ2` (`pairDefect_of_const`). The defect of a pair of constant weights `h`, `f` is
  `2 log h − log f`.
* `SZ3` (`twoLadderBaseData_zero_sharpness`). THE TWO-LADDER BASE DATA AT THE SHARPNESS ZERO
  ARE THE ONE-STEP MATCHING OF THE BOX TESTS. At every depth `k + 1` and all couplings
  `βlong, βshort ≥ 0`, `TwoLadderBaseData` holds with the oscillation
  `|A (βlong, 2^(k+2) M₀) − A (βshort, 2^(k+1) M₀)|`, `A` the box test.
* `SZ4` (`twoLadderBaseData_lastCold_zero`). Between two consecutive last cold couplings the
  two-ladder base data hold with the oscillation zero: both box tests are the bar `1/80`.
* `SZ5` (`LastColdSummableTwoLoopSteps`, `twoLoopLaw_of_summableTwoLoopSteps`). THE STEP LAW AS
  ONE PROPOSITION: a summable sequence `err` with, eventually, the floor
  `c₁ ≤ β_m` and `|β_{m+1} − β_m − c₁ log 2 − (51/121) c₁² log 2 / β_m| ≤ err m`. It gives the
  unbounded cold couplings and the unique scale of the two-loop law.
* `SZ6` (`fourClauses_of_summableTwoLoopSteps`). THE FOUR CLAUSES FROM THE STEP LAW ALONE: with
  the sharpness zero on every rung, the window `w = 0`, the oscillation `δ = 0` and the map
  `S (β_{m+1}) = β_m`, the clauses of the slope, of the window and of the two ladders hold with
  no hypothesis, and the clause of the two-loop form of `S` is the step law.

## What this is not
It proves no step of the last cold coupling. It says that the STATEMENT of the four clauses
carries nothing beyond the summable two-loop steps: the widths of the two ladders, the window
and the map `S` are bound by existential quantifiers, and the sharpness zero with the window
zero is a witness. A proof of the step law by two ladders with sharp kernels, a positive window
and the two-loop map is not touched by it; such a proof has to state those three as its own
hypotheses.

## Its strength
`SZ1` to `SZ4` take no named hypothesis. `SZ6` takes the step law `SZ5`; no statement of the
module derives it. The count read from the finish line of the named statements stays seven.

## The domain of the theorems
`SZ1` to `SZ3`: every compact second-countable Hausdorff group and every continuous plaquette
function. `SZ4` to `SZ6`: compact connected simple Lie groups in the library's sense; `SZ6`
with a faithful carrier of the dimension of the group's carrier and base side `M₀ ≠ 0`.
-/

set_option autoImplicit false

namespace Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D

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
open Aperanton.GradedBridgeReduction4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D

noncomputable section

local instance instNeZeroTwoMulSZ (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMulSZ (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

section Zero

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`SZ1`, `SZ2`). Blocking at the sharpness zero -/

/-- **`SZ1` (`blockTheory_zero_half`).** One blocking at the sharpness zero: the half weight
    on the side `L` is the constant integral of the half weight on the side `2 L`. -/
theorem blockTheory_zero_half {s : G → ℝ} (hs : Continuous s) (T : SideTheory G) (L : ℕ)
    [NeZero L] (V : Link4D (boxHalf4D L) → G) :
    (blockTheory G hs 0 T L).half V =
      ∫ U : Link4D (boxHalf4D (2 * L)) → G, (T (2 * L)).half U
        ∂(linkHaar4D G (boxHalf4D (2 * L))) := by
  have h0 : (blockTheory G hs 0 T L).half V =
      ∫ U : Link4D (boxHalf4D (2 * L)) → G,
        stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s 0 U V *
          (T (2 * L)).half U ∂(linkHaar4D G (boxHalf4D (2 * L))) := rfl
  have h1 : (fun U : Link4D (boxHalf4D (2 * L)) → G ↦
      stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s 0 U V *
        (T (2 * L)).half U) = fun U ↦ (T (2 * L)).half U :=
    funext fun U ↦ by rw [stapledBlockKer_zero, one_mul]
  rw [h0, h1]

/-- **`SZ1` (`blockTheory_zero_full`).** The same for the full weight. -/
theorem blockTheory_zero_full {s : G → ℝ} (hs : Continuous s) (T : SideTheory G) (L : ℕ)
    [NeZero L] (V : Link4D (boxFull4D L) → G) :
    (blockTheory G hs 0 T L).full V =
      ∫ U : Link4D (boxFull4D (2 * L)) → G, (T (2 * L)).full U
        ∂(linkHaar4D G (boxFull4D (2 * L))) := by
  have h0 : (blockTheory G hs 0 T L).full V =
      ∫ U : Link4D (boxFull4D (2 * L)) → G,
        stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s 0 U V *
          (T (2 * L)).full U ∂(linkHaar4D G (boxFull4D (2 * L))) := rfl
  have h1 : (fun U : Link4D (boxFull4D (2 * L)) → G ↦
      stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s 0 U V *
        (T (2 * L)).full U) = fun U ↦ (T (2 * L)).full U :=
    funext fun U ↦ by rw [stapledBlockKer_zero, one_mul]
  rw [h0, h1]

/-- **`SZ1` (`blockAlong_replicate_zero_const`).** A ladder of `k + 1` rungs at the sharpness
    zero turns any theory into pairs of constant weights. -/
theorem blockAlong_replicate_zero_const {s : G → ℝ} (hs : Continuous s) (k : ℕ) :
    ∀ (T : SideTheory G) (L : ℕ) [NeZero L], ∃ h f : ℝ,
      (∀ V : Link4D (boxHalf4D L) → G,
        (blockAlong G hs (List.replicate (k + 1) (0 : ℝ)) T L).half V = h) ∧
      (∀ V : Link4D (boxFull4D L) → G,
        (blockAlong G hs (List.replicate (k + 1) (0 : ℝ)) T L).full V = f) := by
  induction k with
  | zero =>
    intro T L _
    exact ⟨_, _, fun V ↦ blockTheory_zero_half G hs T L V,
      fun V ↦ blockTheory_zero_full G hs T L V⟩
  | succ k ih =>
    intro T L _
    exact ih (blockTheory G hs 0 T) L

omit [T2Space G] [SecondCountableTopology G] in
/-- **`SZ2` (`pairDefect_of_const`).** The defect of a pair of constant weights. -/
theorem pairDefect_of_const {L : ℕ} [NeZero L] (P : BoxPair G L) {h f : ℝ}
    (hh : ∀ U, P.half U = h) (hf : ∀ V, P.full V = f) :
    pairDefect G P = 2 * Real.log h - Real.log f := by
  have : IsProbabilityMeasure (linkHaar4D G (boxHalf4D L)) :=
    linkHaar4D_isProbabilityMeasure G _
  have : IsProbabilityMeasure (linkHaar4D G (boxFull4D L)) :=
    linkHaar4D_isProbabilityMeasure G _
  unfold pairDefect
  simp only [hh, hf, integral_const, probReal_univ, one_smul]

/-! ## Section 2 (`SZ3`). The two-ladder base data at the sharpness zero -/

/-- **`SZ3` (`twoLadderBaseData_zero_sharpness`).** THE TWO-LADDER BASE DATA AT THE SHARPNESS
    ZERO ARE THE ONE-STEP MATCHING OF THE BOX TESTS: at the depth `k + 1` they hold with the
    oscillation `|A (βlong, 2^(k+2) M₀) − A (βshort, 2^(k+1) M₀)|`. -/
theorem twoLadderBaseData_zero_sharpness {s : G → ℝ} (hs : Continuous s) {M₀ : ℕ} [NeZero M₀]
    (k : ℕ) {βlong βshort : ℝ} (hlong : 0 ≤ βlong) (hshort : 0 ≤ βshort) :
    TwoLadderBaseData G hs M₀ (k + 1) βlong βshort
      |swapDefect4D G s βlong (2 ^ (k + 2) * M₀) -
        swapDefect4D G s βshort (2 ^ (k + 1) * M₀)| := by
  obtain ⟨h₁, f₁, hh₁, hf₁⟩ :=
    blockAlong_replicate_zero_const G hs (k + 1) (wilsonTheory G hs βlong) M₀
  obtain ⟨h₀, f₀, hh₀, hf₀⟩ :=
    blockAlong_replicate_zero_const G hs k (wilsonTheory G hs βshort) M₀
  have hM : (0 : ℝ) < M₀ := Nat.cast_pos.mpr (NeZero.pos M₀)
  have h8 : (8 * (M₀ : ℝ) ^ 4) ≠ 0 := (mul_pos (by norm_num) (pow_pos hM 4)).ne'
  have hd₁ : 2 * Real.log h₁ - Real.log f₁ = swapDefect4D G s βlong (2 ^ (k + 2) * M₀) := by
    have hp := pairDefect_of_const G
      (blockAlong G hs (List.replicate (k + 1 + 1) (0 : ℝ)) (wilsonTheory G hs βlong) M₀)
      hh₁ hf₁
    have h1 := (theoryDefect_blockAlong G hs (List.replicate (k + 1 + 1) (0 : ℝ))
      (wilsonTheory G hs βlong) M₀).trans
      (theoryDefect_wilsonTheory G hs hlong
        (2 ^ (List.replicate (k + 1 + 1) (0 : ℝ)).length * M₀))
    change pairDefect G
        (blockAlong G hs (List.replicate (k + 1 + 1) (0 : ℝ)) (wilsonTheory G hs βlong) M₀) =
      swapDefect4D G s βlong (2 ^ (List.replicate (k + 1 + 1) (0 : ℝ)).length * M₀) at h1
    rw [← hp]
    simpa only [List.length_replicate] using h1
  have hd₀ : 2 * Real.log h₀ - Real.log f₀ = swapDefect4D G s βshort (2 ^ (k + 1) * M₀) := by
    have hp := pairDefect_of_const G
      (blockAlong G hs (List.replicate (k + 1) (0 : ℝ)) (wilsonTheory G hs βshort) M₀)
      hh₀ hf₀
    have h1 := (theoryDefect_blockAlong G hs (List.replicate (k + 1) (0 : ℝ))
      (wilsonTheory G hs βshort) M₀).trans
      (theoryDefect_wilsonTheory G hs hshort
        (2 ^ (List.replicate (k + 1) (0 : ℝ)).length * M₀))
    change pairDefect G
        (blockAlong G hs (List.replicate (k + 1) (0 : ℝ)) (wilsonTheory G hs βshort) M₀) =
      swapDefect4D G s βshort (2 ^ (List.replicate (k + 1) (0 : ℝ)).length * M₀) at h1
    rw [← hp]
    simpa only [List.length_replicate] using h1
  have e1 : 8 * (M₀ : ℝ) ^ 4 * ((Real.log h₁ - Real.log h₀) / (8 * (M₀ : ℝ) ^ 4)) =
      Real.log h₁ - Real.log h₀ := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ h8
  have e2 : 16 * (M₀ : ℝ) ^ 4 * ((Real.log h₁ - Real.log h₀) / (8 * (M₀ : ℝ) ^ 4)) =
      2 * (Real.log h₁ - Real.log h₀) := by
    have e16 : 16 * (M₀ : ℝ) ^ 4 = 2 * (8 * (M₀ : ℝ) ^ 4) := by ring
    rw [e16, mul_assoc, e1]
  have key1 : Real.log h₁ - Real.log h₀ =
      8 * (M₀ : ℝ) ^ 4 * ((Real.log h₁ - Real.log h₀) / (8 * (M₀ : ℝ) ^ 4)) + 0 := by
    rw [e1, add_zero]
  have key2 : Real.log f₁ - Real.log f₀ =
      16 * (M₀ : ℝ) ^ 4 * ((Real.log h₁ - Real.log h₀) / (8 * (M₀ : ℝ) ^ 4)) +
        ((Real.log f₁ - Real.log f₀) - 2 * (Real.log h₁ - Real.log h₀)) := by
    rw [e2]
    ring
  have key3 : |(0 : ℝ)| ≤ |swapDefect4D G s βlong (2 ^ (k + 2) * M₀) -
      swapDefect4D G s βshort (2 ^ (k + 1) * M₀)| := by
    rw [abs_zero]
    exact abs_nonneg _
  have key4 : |(Real.log f₁ - Real.log f₀) - 2 * (Real.log h₁ - Real.log h₀)| ≤
      |swapDefect4D G s βlong (2 ^ (k + 2) * M₀) -
        swapDefect4D G s βshort (2 ^ (k + 1) * M₀)| := by
    rw [← hd₁, ← hd₀, ← abs_neg]
    refine le_of_eq ?_
    congr 1
    ring
  refine ⟨List.replicate (k + 1) 0, List.replicate (k + 1 + 1) 0, List.length_replicate,
    List.length_replicate, (Real.log h₁ - Real.log h₀) / (8 * (M₀ : ℝ) ^ 4), fun _ ↦ 0,
    fun _ ↦ (Real.log f₁ - Real.log f₀) - 2 * (Real.log h₁ - Real.log h₀),
    continuous_const, continuous_const, fun V ↦ ?_, fun V ↦ ?_, fun _ ↦ key3, fun _ ↦ key4⟩
  · rw [hh₁ V, hh₀ V]
    exact key1
  · rw [hf₁ V, hf₀ V]
    exact key2

end Zero

/-! ## Section 3 (`SZ4`). Between two consecutive last cold couplings -/

/-- **`SZ4` (`twoLadderBaseData_lastCold_zero`).** Between the last cold couplings of the sides
    `2^(k+2) M₀` and `2^(k+1) M₀` the two-ladder base data hold at the depth `k + 1` with the
    oscillation zero. -/
theorem twoLadderBaseData_lastCold_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀] (k : ℕ) :
    TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ (k + 1)
      (dyadicLastColdSchedule G L M₀ (k + 2)) (dyadicLastColdSchedule G L M₀ (k + 1)) 0 := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have h := twoLadderBaseData_zero_sharpness G L.carrier.continuous_wilsonPlaq (M₀ := M₀) k
    (dyadicLastColdSchedule_pos G L hM₀ (k + 2)).le
    (dyadicLastColdSchedule_pos G L hM₀ (k + 1)).le
  rwa [swapDefect4D_dyadicLastCold_eq_bar L hM₀ (k + 2),
    swapDefect4D_dyadicLastCold_eq_bar L hM₀ (k + 1), sub_self, abs_zero] at h

/-! ## Section 4 (`SZ5`). The step law as one proposition -/

/-- **`SZ5` (`LastColdSummableTwoLoopSteps`).** THE STEP LAW OF THE LAST COLD SCHEDULE: a
    summable sequence `err` with, eventually, the floor `c₁ ≤ β_m` and
    `|β_{m+1} − β_m − c₁ log 2 − (51/121) c₁² log 2 / β_m| ≤ err m`. -/
def LastColdSummableTwoLoopSteps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) : Prop :=
  ∃ err : ℕ → ℝ, Summable err ∧
    (∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m) ∧
    (∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m| ≤ err m)

/-- **`SZ5` (`twoLoopLaw_of_summableTwoLoopSteps`).** The step law gives the unbounded cold
    couplings and the unique scale of the two-loop law of the last cold schedule. -/
theorem twoLoopLaw_of_summableTwoLoopSteps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hH : LastColdSummableTwoLoopSteps L F_sc M₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  obtain ⟨err, hsum, hfloor, hstep⟩ := hH
  exact unboundedCold_and_transmutation_of_lastCold_summable_steps L F_sc hℓ hM₀ err hsum
    hfloor hstep

/-! ## Section 5 (`SZ6`). The four clauses from the step law alone -/

/-- **`SZ6` (`fourClauses_of_summableTwoLoopSteps`).** THE FOUR CLAUSES OF THE MATCHING FORM
    FROM THE SUMMABLE TWO-LOOP STEPS OF THE LAST COLD SCHEDULE ALONE. -/
theorem fourClauses_of_summableTwoLoopSteps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) {M₀ : ℕ} [NeZero M₀]
    (hH : LastColdSummableTwoLoopSteps L F_sc M₀) :
    LastColdMatchingFourClauses L F_sc M₀ := by
  classical
  obtain ⟨err, hsum, -, hstep⟩ := hH
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hpos : ∀ m, 0 < dyadicLastColdSchedule G L M₀ m :=
    fun m ↦ dyadicLastColdSchedule_pos G L hM₀ m
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀
  have hlt : ∀ m, dyadicLastColdSchedule G L M₀ m < dyadicLastColdSchedule G L M₀ (m + 1) := by
    intro m
    have hN : 0 < 2 ^ m * M₀ := Nat.mul_pos (pow_pos two_pos m) hM₀
    have h := lastColdOf_lt_double G L hN
    have e : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * (2 ^ m * M₀)) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      congr 1
      ring
    have e0 : dyadicLastColdSchedule G L M₀ m = lastColdOf G L (2 ^ m * M₀) := rfl
    rw [e, e0]
    exact h
  have hstrict : StrictMono (dyadicLastColdSchedule G L M₀) := strictMono_nat_of_lt_succ hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hν : 0 ≤ (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le
  have hinj : Function.Injective (fun j : ℕ ↦ dyadicLastColdSchedule G L M₀ (j + 1)) := by
    intro a b hab
    have h := hstrict.injective hab
    omega
  let S : ℝ → ℝ := Function.extend (fun j : ℕ ↦ dyadicLastColdSchedule G L M₀ (j + 1))
    (fun j : ℕ ↦ dyadicLastColdSchedule G L M₀ j)
    (fun x ↦ x - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / x)
  let r : ℝ → ℝ := fun x ↦ S x - (x - faithfulOneLoopSlope F_sc * Real.log 2 -
    ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / x)
  have hS_at : ∀ m : ℕ, S (dyadicLastColdSchedule G L M₀ (m + 1)) =
      dyadicLastColdSchedule G L M₀ m := fun m ↦ hinj.extend_apply _ _ m
  have htel : Summable (fun m : ℕ ↦ 1 / dyadicLastColdSchedule G L M₀ m -
      1 / dyadicLastColdSchedule G L M₀ (m + 1)) := by
    refine summable_of_sum_range_le (c := 1 / dyadicLastColdSchedule G L M₀ 0)
      (fun m ↦ ?_) (fun n ↦ ?_)
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (hpos m) (hmono (Nat.le_succ m)))
    · rw [Finset.sum_range_sub']
      have h0 : 0 ≤ 1 / dyadicLastColdSchedule G L M₀ n := by
        have := hpos n
        positivity
      linarith
  have hg : Summable (fun m : ℕ ↦ err m +
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) *
        (1 / dyadicLastColdSchedule G L M₀ m - 1 / dyadicLastColdSchedule G L M₀ (m + 1))) :=
    hsum.add (htel.mul_left _)
  have hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))| := by
    refine Summable.of_norm_bounded_eventually_nat hg ?_
    filter_upwards [hstep] with m hm
    rw [Real.norm_eq_abs, abs_abs]
    have hr : r (dyadicLastColdSchedule G L M₀ (m + 1)) =
        -(dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
          faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
            dyadicLastColdSchedule G L M₀ m) -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) *
          (1 / dyadicLastColdSchedule G L M₀ m -
            1 / dyadicLastColdSchedule G L M₀ (m + 1)) := by
      change S (dyadicLastColdSchedule G L M₀ (m + 1)) -
        (dyadicLastColdSchedule G L M₀ (m + 1) - faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
            dyadicLastColdSchedule G L M₀ (m + 1)) = _
      rw [hS_at m]
      ring
    have hb : 0 ≤ ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) *
        (1 / dyadicLastColdSchedule G L M₀ m -
          1 / dyadicLastColdSchedule G L M₀ (m + 1)) :=
      mul_nonneg hν
        (sub_nonneg.mpr (one_div_le_one_div_of_le (hpos m) (hmono (Nat.le_succ m))))
    rw [hr]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg hb]
    linarith
  unfold LastColdMatchingFourClauses
  refine ⟨S, r, 1, 0, fun _ ↦ 0, 1, one_pos, fun _ ↦ le_rfl, summable_zero, hrs, ?_, ?_, ?_,
    (hpos 1).le, ?_⟩
  · intro x
    change S x = x - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / x +
      (S x - (x - faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / x))
    ring
  · intro m _ x y hx hy
    have hx0 : x = dyadicLastColdSchedule G L M₀ m := by
      have := abs_nonpos_iff.mp hx
      linarith
    have hy0 : y = dyadicLastColdSchedule G L M₀ m := by
      have := abs_nonpos_iff.mp hy
      linarith
    rw [hx0, hy0, sub_self, abs_zero, mul_zero, sub_self, abs_zero]
  · intro m _
    rw [hS_at m, sub_self, abs_zero]
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hS_at (k + 1)]
    exact twoLadderBaseData_lastCold_zero L k

end

end Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
