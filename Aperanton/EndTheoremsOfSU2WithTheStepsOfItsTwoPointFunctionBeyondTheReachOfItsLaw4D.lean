/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
import Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D

/-!
# The end theorems of SU(2) with the steps of its two-point function beyond the reach of its law

Namespace
`Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The steps beyond the reach `TwoPointStepsBeyondReach` and the carry from them
(`su2_twoPointCarry_of_steps_beyond_reach_twoLoop`, the module of the carry from the steps
beyond the reach); the bundle `CoverTwoAndFourPointCarryLayer2AHyp` with the two carries (root
2416) and the end theorem on it (root 2433); the bundle
`CoverSplitVarianceCarryAndStressLimitsLayer2AHyp` and the end theorem on it (root 2452).

## What it holds

* `CoverTwoPointStepsAndFourPointCarryLayer2AHyp`: the bundle of root 2416 with
  `TwoPointStepsBeyondReach` in the place of `TwoPointCarry`.
  `su2_coverTwoAndFourPointCarryLayer2AHyp_of_steps_twoLoop`: for SU(2) in the fundamental
  representation with `c_R = 4`, along every faithful schedule of two loops with first coupling
  at least twice the slope of one loop and corrections at least minus that slope tending to
  zero, it gives the bundle of root 2416.
* `CoverSplitVarianceStepsAndStressLimitsLayer2AHyp`: the bundle of root 2452 with
  `TwoPointStepsBeyondReach` in the place of `TwoPointCarry`.
  `su2_coverSplitVarianceCarryAndStressLimitsLayer2AHyp_of_steps_twoLoop`: under the same
  conditions it gives the bundle of root 2452.
* `su2_complete_of_cold_schedule_steps_and_four_point_carry`,
  `su2_complete_of_cold_schedule_split_steps_and_stress_limits`: THE END THEOREMS AT SU(2) WITH
  THE STEPS. From one cold schedule of the defining carrier of SU(2), the bundle with the steps
  beyond the reach, and the tower statement, on the tori of any `K` with `m ≤ K m`: the three
  structures of the finish line are inhabited.

## From which hypotheses

The end theorems are FROM the cold schedule, the tower statement and the members of the
bundles: in both, the midpoint clause and the steps of the two-point function over one rung at
the rungs beyond the reach of the law of the pair; in the first, the exponential moment clause
and `FourPointCarry`; in the second, the two bounds of the split of the excess variance, the
bound of the interior oscillation and the six limits `StressThreePointLimits`. No theorem of
the library concludes any of them.

## The controls

A bundle with the steps is the bundle with the carry with one member replaced by a statement
that implies it for SU(2): the other members stand as they were, letter for letter.

## The field it works towards

The premise `h2A` of the end theorem of root 1594 at SU(2): its two-point clause now rests on
the step of the two-point function over one rung at the rungs beyond the reach of the law of
the pair, with errors whose sums above a level tend to zero, and on nothing else of the
two-point function.
-/

set_option autoImplicit false

open Filter Topology Function MeasureTheory ProbabilityTheory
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
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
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
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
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
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_carry_and_stress_limits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_complete_of_cold_schedule_and_two_carries)

namespace Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D

noncomputable section

/-! ## Section 1. The bundle of the two carries with the steps of the two-point function -/

/-- The bundle `CoverTwoAndFourPointCarryLayer2AHyp` of root 2416 with the steps of the
two-point function at the rungs beyond the reach of its law, `TwoPointStepsBeyondReach`, in the
place of `TwoPointCarry`. The other members are those of that bundle. -/
def CoverTwoPointStepsAndFourPointCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc ∧
    FourPointCarry F_sc ℓ_conf M₁ K β_sc

/-- THE BUNDLE OF THE TWO CARRIES FROM THE BUNDLE WITH THE STEPS, SU(2). For SU(2) in the
fundamental representation with `c_R = 4`, along every faithful schedule of two loops with
first coupling at least twice the slope of one loop and corrections at least minus that slope
tending to zero: the bundle with the steps beyond the reach gives the bundle with the two
carries. -/
theorem su2_coverTwoAndFourPointCarryLayer2AHyp_of_steps_twoLoop
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverTwoPointStepsAndFourPointCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverTwoAndFourPointCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hM, huv, huv1, hε₀, hmgf, hmid, h2, h4⟩ := h
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hM, huv, huv1, hε₀, hmgf, hmid,
    su2_twoPointCarry_of_steps_beyond_reach_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero h2,
    h4⟩

/-! ## Section 2. The bundle of the split of the variance with the steps of the two-point
function -/

/-- The bundle `CoverSplitVarianceCarryAndStressLimitsLayer2AHyp` of root 2452 with the steps of
the two-point function at the rungs beyond the reach of its law, `TwoPointStepsBeyondReach`, in
the place of `TwoPointCarry`. The other members are those of that bundle. -/
def CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ C_c C_d D δ_uv ε₀ : ℝ)
    (W₀ : ∀ m : ℕ, Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
    1 ≤ C_ann₀ ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ j < R, ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        -C_c ≤ boxExcessVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r (W₀ m)) ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R, ∀ j < R,
      ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        condTiltVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r (W₀ m) - C_d ≤
        condTiltVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r W) ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (32 * (F_sc.c_R * C_ann₀)⁻¹ *
            |coreOsc F_sc.wilsonPlaq (β_sc m) R (plaqCubeCellField F_sc.wilsonPlaq)
              (coreBox (twoLoopTorusSide M₁ K m) R) 0 U|))) ≤ D) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc ∧
    StressThreePointLimits F_sc ℓ_conf M₁ K β_sc

/-- THE BUNDLE OF THE SPLIT, THE CARRY AND THE SIX LIMITS FROM THE BUNDLE WITH THE STEPS, SU(2).
For SU(2) in the fundamental representation with `c_R = 4`, along every faithful schedule of
two loops with first coupling at least twice the slope of one loop and corrections at least
minus that slope tending to zero: the bundle with the steps beyond the reach gives the bundle
with the carry of the two-point function. -/
theorem su2_coverSplitVarianceCarryAndStressLimitsLayer2AHyp_of_steps_twoLoop
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverSplitVarianceStepsAndStressLimitsLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverSplitVarianceCarryAndStressLimitsLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  obtain ⟨C_ann₀, C_c, C_d, D, δ_uv, ε₀, W₀, hC₀, huv_pos, huv_le1, hε₀, h0, hV, hosc, hmid,
    h2, h3⟩ := h
  exact ⟨C_ann₀, C_c, C_d, D, δ_uv, ε₀, W₀, hC₀, huv_pos, huv_le1, hε₀, h0, hV, hosc, hmid,
    su2_twoPointCarry_of_steps_beyond_reach_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero h2,
    h3⟩

/-! ## Section 3. The end theorems at SU(2) with the steps -/

/-- THE END THEOREM AT SU(2) ON THE STEPS OF THE TWO-POINT FUNCTION AND THE CARRY OF THE
FOUR-POINT FUNCTION. From one cold schedule of the defining carrier of SU(2), the bundle of the
second input with the steps of the two-point function at the rungs beyond the reach of its law
in the place of the two-point clause and `FourPointCarry` in the place of the four-point
conjunct, and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures
of the finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_steps_and_four_point_carry {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverTwoPointStepsAndFourPointCarryLayer2AHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs'
  exact su2_complete_of_cold_schedule_and_two_carries hℓ hcs K hK
    (su2_coverTwoAndFourPointCarryLayer2AHyp_of_steps_twoLoop
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful) hℓ K
      hb hlo h0 h2A) hfb

/-- THE END THEOREM AT SU(2) ON THE SPLIT OF THE VARIANCE, THE STEPS OF THE TWO-POINT FUNCTION
AND THE SIX LIMITS. From one cold schedule of the defining carrier of SU(2), the bundle of the
second input with the two bounds of the split of the excess variance, the bound of the interior
oscillation, the midpoint clause, the steps of the two-point function at the rungs beyond the
reach of its law and `StressThreePointLimits`, and the tower statement, on the tori of any `K`
with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_split_steps_and_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs'
  exact su2_complete_of_cold_schedule_split_carry_and_stress_limits hℓ hcs K hK
    (su2_coverSplitVarianceCarryAndStressLimitsLayer2AHyp_of_steps_twoLoop
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful) hℓ K
      hb hlo h0 h2A) hfb

end

end Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
