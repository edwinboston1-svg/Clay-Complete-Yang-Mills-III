/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheThreeSmearedPairsInTheActualScalarAndCurvatureRows4D

/-!
# The joint cap and three signed averages on one reflected support

Adapt the final composition of OneJointCapForAllLaterWilsonBallAndAnnulusPredictions4D.
Choose a common test before the tower, its factors and mixing. The three
remaining scalar inequalities on this bump replace the suffix and frequent
step hypotheses. The other schedule, field and reconstruction hypotheses
are explicit.
-/

namespace Aperanton.ThreeSignedHaarTestsAndTheJointCapForSU24D

noncomputable section
open Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D
open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.FamiliesOfRows4D
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)
open Aperanton.CurvatureRowsWithFurtherMixing4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (complete_with_rows_of_cold_schedule)
open Aperanton.RowsTiedToTheirOwnTerms4D
  (RowsTied FaithfulRowsTied ClayYangMillsForGroupWithTiedRows4D faithfulRowsTied_of_rowsTied)
open Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D
  (KeepsOwnTerms tower_words_kept tower_loops_kept centredRows centredRows_polyBounded
    keepsOwnTerms_centredRows)

open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.WilsonLogarithmicTests
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (StressExcessSmearedAxisSteps)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.ColdWilsonWindows4D (windows schedule_of_windows)
open Aperanton.SwapDefectEnlargement
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D
open Aperanton.WilsonOneJointCap
open Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D
open Aperanton.TheThreeSmearedPairsInTheActualScalarAndCurvatureRows4D (measured_floor read_rows)

set_option autoImplicit false
set_option maxHeartbeats 3200000 in
-- Elaborate the full cold-schedule and reconstruction composition.
theorem su2_from_windows_and_three_smearings
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    (hstart : (∃ (C : ℕ) (B₀ : ℝ), 0 < C ∧ windows F₂ C B₀) ∨
      ∃ j, RemainingStar j) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ) (hcs : ColdSchedule F₂ M b e),
      (∀ m L q : ℕ, 1 ≤ q → q * dyadicConfBase M m ≤ L →
        swapDefect4D SU2Group (FaithfulGaugeCarrier.wilsonPlaq F₂)
          (faithfulTwoLoopBetaSchedule F₂ b e m) L ≤
            5 / 32 * (124 / 125) ^ (512 * q)) ∧
      ∀ (K : ℕ → ℕ) (_hK : ∀ m : ℕ, m ≤ K m),
      ∀ W : ℕ, ∃ j₁ w₁ : ℕ, ∃ Bump : TimePositiveSchwartz4D, W ≤ w₁ ∧
        initial ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e) Bump j₁ w₁ ∧
      ∀ (_hcell : DyadicCellTest F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (_hmid : Midpoint F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (_hpair : TwoPointStepsBeyondReach F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (_haxis : StressExcessSmearedAxisSteps F₂ hℓ M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
        (hzo_pos : ∀ m : ℕ, 0 < z_off m)
        {z_lo : ℝ} (_hz_lo : 0 < z_lo) (_hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
        (_hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
        (_hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (_hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (R : RowData)
        (_hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
          su2IsCompactConnectedSimpleLieGroup.repDim)
        (_hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ} (_hB : 1 ≤ B)
        (_hmu : ∀ m it, |mu m it| ≤ B)
        (_hf : ∀ p : ClosedLoopPoly4D, ∃ C : ℝ, ∀ m : ℕ, twoLoopSpacing ℓ_conf M m ^
          (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤
            C * R.loopFactor p m)
        {Higher : Type} (higherRank : Higher → ℕ)
        (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
        (_hsw : ∀ w : DisplacedPlaqMonomial4D,
          kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
        (_hsl : ∀ p : ClosedLoopPoly4D,
          kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
        (_haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
          (kroneckerThetaSign higherEquiv.toEmbedding) R)
        (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
        (_hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
        (_hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
          X i j k l m a b c d' = 0)
        (_hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
            C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (p_uv : FullChannelIdx4D → ℕ) {c_p_uv : ℕ}
        (_hpl : ∀ p : ClosedLoopPoly4D,
          p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
        (_s0 : remaining (some .pseudo) ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e)
          Bump j₁ w₁)
        (_s1 : remaining (some .stress) ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e)
          Bump j₁ w₁)
        (_s2 : remaining none ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e)
          Bump j₁ w₁),
        ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
          (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
          ∀ T : CurvatureRenormTower4D,
            T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
              ((centredRows R mu).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
            JointCap (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
              (twoLoopBetaSchedule SU2Group L₂ b e) p_uv
              (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv) →
            ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
              (kroneckerThetaSign higherEquiv.toEmbedding) →
            RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
            WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
            ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
              (kroneckerThetaSign (higherEquiv).toEmbedding) →
            ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
            Nonempty (GroundedYangMills4D SU2Group L₂) ∧
            ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
            ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF := by
  obtain ⟨C, B₀, hC, hw⟩ : ∃ (C : ℕ) (B₀ : ℝ), 0 < C ∧ windows F₂ C B₀ := by
    rcases hstart with hw | ⟨j, hj⟩
    · exact hw
    · exact ⟨4 * Aperanton.SignedWilsonSchedule4D.base j,
        2 * Aperanton.SignedWilsonSchedule4D.c,
        by unfold Aperanton.SignedWilsonSchedule4D.base; positivity, windows_of_remaining hj⟩
  obtain ⟨M,b,e,hM,hcs,hfast⟩ := schedule_of_windows F₂ hC hw
  let _ : NeZero M := ⟨hM.ne'⟩
  refine ⟨M, inferInstance, b, e, hcs, hfast, ?_⟩
  intro K hK W
  obtain ⟨hslope, hlo, he, -⟩ := id hcs
  rw [su2_faithfulOneLoopSlope_eq] at hslope hlo
  obtain ⟨j₁,w₁,Bump,hw₁,hi⟩ := initial_on_schedule hslope hlo he hℓ M K W
  refine ⟨j₁,w₁,Bump,hw₁,hi,?_⟩
  intro hcell hmid hpair haxis z_diag z_off z_tr hzd_pos hzo_pos z_lo hz_lo hzo_lo
    hZ_tr hzd_poly hzo_poly
    R₀ hR₀ hlow mu B hB hmu hf Higher higherRank higherEquiv hsw hsl haux
    ζs ζp ζT ζW hW hgrow X hX0 hX p_uv c_p_uv hpl s0 s1 s2
  have hbpos := (twoLoopBetaSchedule_pos_and_tendsto_atTop SU2Group L₂ hslope hlo).2.1
  have c0 := (remaining_iff (some .pseudo) hW hbpos hℓ hi).mp s0
  have c1 := (remaining_iff (some .stress) hW hbpos hℓ hi).mp s1
  have c2 := (remaining_iff none hW hbpos hℓ hi).mp s2
  let R := centredRows R₀ mu
  have hR := centredRows_polyBounded hR₀ hB hmu
  have hRk := keepsOwnTerms_centredRows hB hmu K hf
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have hpositive : ∀ m, 0 < faithfulTwoLoopBetaSchedule F₂ b e m := by
    rw [su2_faithfulTwoLoopBetaSchedule_eq b e]
    exact fun m ↦ su2_twoLoopBetaSchedule_pos hcs m
  have h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    cover_of_tests F₂ hℓ M K _ hpositive hcell hmid hpair haxis
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_furtherMixing hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T hT htest hcurv hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst T ζs ζp ζT ζW hW X hT p_uv
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  have hread := read_rows hℓ hcs K z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
    hzd_pos hzo_pos ζs ζp ζT ζW hW p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      not_isCurvatureChannel_pseudoscalar m
    rw [hT, h3]
    exact measured_floor (some .pseudo) ζW (fun _ ↦ 1) one_pos (fun _ ↦ le_rfl)
      ℓ_conf M b e K Bump _ (hread.mono fun _ h ↦ h.1) c0
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      (not_isCurvatureChannel_stress 0 1) m
    rw [hT, h3]
    rw [show tagThetaSign4D (.stress2pp 0 1) = -1 by unfold tagThetaSign4D; norm_num]
    exact measured_floor (some .stress) ζW z_off hz_lo hzo_lo
      ℓ_conf M b e K Bump _ (hread.mono fun _ h ↦ h.2.1) c1
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    have h3 := funext fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 1) (k := 2) (l := 3) (by unfold FourDifferent; decide) m
    have h4 := funext fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 2) (k := 3) (l := 1) (by unfold FourDifferent; decide) m
    rw [hT, h3, h4]
    rw [show tagThetaSign4D (.curvQuad 0 1 2 3) = -1 from
      kroneckerThetaSign_nonTag_curvQuad_0123]
    exact measured_floor none ζW (fun _ ↦ 1) one_pos (fun _ ↦ le_rfl)
      ℓ_conf M b e K Bump _ (hread.mono fun _ h ↦ h.2.2) c2
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  have hA1 : ∀ m : ℕ, 1 ≤ twoLoopSpacing ℓ_conf M 0 * (twoLoopSpacing ℓ_conf M m)⁻¹ :=
    fun m ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (ha m), one_mul]
      exact twoLoopSpacing_le_first hℓ M m
  have hR' := polyBounded_withLap hℓ M hR hlow hcw hcl
  have hβ := fun m ↦ su2_twoLoopBetaSchedule_pos hcs m
  obtain ⟨hbase, -, -, -⟩ := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0
    L₂ F₂ hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr
    (R.withLap ℓ_conf M cw cl).polySub hβ hzd_pos hzo_pos hZ_tr
    (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly hR'.polySub_le
  have hpT := polyBounded_scalarRows (β_G := twoLoopBetaSchedule SU2Group L₂ b e)
    (z_diag := z_diag) (z_off := z_off) (z_tr := z_tr)
    (ha_pos := ha) (hβ_pos := hβ) (hzd_pos := hzd_pos) (hzo_pos := hzo_pos)
    hbase hR' (ha 0).le hA1
  have hZT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) := by
    rw [hT]
    exact hZ_tr
  have hP : HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
      (twoLoopSpacing ℓ_conf M) T := by
    rw [hT]
    exact polyBounded_withFurtherMixing ha (twoLoopSpacing_le_first hℓ M)
      (polyBounded_fourKindRowsOn hℓ M hpT ζs ζp ζT ζW hW hgrow) hX
  obtain ⟨hG, Q, ν, -, hrows, -⟩ := complete_with_rows_of_cold_schedule L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBoundsOfTower_of_furtherMixing L₂ F₂ hℓ M b e K F₂ rfl rfl hz_ne _ hKtop
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      hR' ζs ζp ζT ζW hW hgrow X hX higherRank higherEquiv
      hsw hsl haux p_uv hpl T hT
      (tower_of_cap L₂ F₂ F₂ hℓ M b e K T p_uv hZT hP htest)
      hcurv hrot hward hg0 hg1 hg2 hlim hexp)
  have hQ : RowsTied Q.jw1_local_poly := by
    refine rowsTied_of_rowsOfTheTower hrows ?_ ?_
    · rw [hT]
      exact tower_words_kept hℓ hRk hcw
    · rw [hT]
      exact tower_loops_kept hℓ hRk hcl
  exact ⟨hG, ⟨Q, hQ⟩, clayComplete_to_faithful L₂ su2_carrier_faithful Q,
    faithfulRowsTied_of_rowsTied L₂ su2_carrier_faithful Q hQ⟩

end
end Aperanton.ThreeSignedHaarTestsAndTheJointCapForSU24D
