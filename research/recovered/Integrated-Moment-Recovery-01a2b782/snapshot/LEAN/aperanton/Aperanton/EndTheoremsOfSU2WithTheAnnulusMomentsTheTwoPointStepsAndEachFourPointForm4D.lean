/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2WithTheStepsOfItsTwoPointFunctionAndTwoLimitsOfItsStressField4D
import Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D

/-!
# The end theorems of SU(2) with the annulus moments, the two-point steps and each four-point
form

Namespace
`Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The second premise with moment bounds `CoverAnnulusOrdersLayer2AHyp` (root 2371) and the end
theorem on it, `complete_of_cold_schedule_and_annulus_orders` (root 2374); the two-point clause
of SU(2) from `TwoPointCarry` (`su2_two_point_clause_of_carry`, root 2391) and the carry from
the steps beyond the reach of the law (`su2_twoPointCarry_of_steps_beyond_reach_twoLoop`, root
2460); the four-point conjunct from `FourPointCarry` (`su2_hUrs_of_carry`, root 2416), from the
six limits `StressThreePointLimits` (`fourPointConjunct_of_stressThreePointLimits`, root 2452)
and the six limits from the steps and the two limits of the stress field
(`su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop`, root 2471), and from the
excess of the third cumulant with the stress field at the large rungs
(`exists_fourPointClause_of_stress_excess`, root 2451); the cold schedule and the tower
statement of the end theorems.

## What it holds

1. `CoverAnnulusOrdersWithLayer2AHyp F ℓ M₁ K β P₂ P₄`: the moment bounds of the centred annulus
   mean of the cell field (the first clause of `CoverAnnulusOrdersLayer2AHyp`, letter for
   letter) and the midpoint clause (its second clause, letter for letter), with two further
   members `P₂`, `P₄` in the places of the two-point clause and of the four-point conjunct.
   `coverAnnulusOrdersWith_mono`: the two members may be exchanged for members they give.
2. `su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor`: for SU(2) in the fundamental
   representation with `c_R = 4`, along couplings with the one-loop relation, the bundle at
   `P₂ = TwoPointCarry` and `P₄ =` the four-point lower bound at one separated test quadruple
   gives `CoverAnnulusOrdersLayer2AHyp`.
3. `StressExcessAtLargeRungs`: THE EXCESS AT THE LARGE RUNGS as one statement: three symbols
   supported in a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0`, the first two at a
   positive distance, and `δ₄ > 0`, with, at every large rung, `⟨D, D⟩ > 0` and
   `(δ₄ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩ ≤ κ₃ (A, B, D)²` (the hypotheses of
   `exists_fourPointClause_of_stress_excess`; no limit is asked).
   `fourPointConjunct_of_stressExcessAtLargeRungs`: it gives the four-point conjunct, for
   every carrier.
4. THE FOUR BUNDLES OF SU(2) WITH THE MOMENT BOUNDS, each with `TwoPointStepsBeyondReach` in
   the place of the two-point clause:
   `CoverAnnulusOrdersStepsAndFourPointCarryLayer2AHyp` (`FourPointCarry`; the first bundle of
   root 2463 with the moment bounds in the place of its exponential moment clause),
   `CoverAnnulusOrdersStepsAndStressLimitsLayer2AHyp` (`StressThreePointLimits`; the second
   bundle of root 2463 with the moment bounds in the place of the two bounds of the split of
   the excess variance and of the bound of the interior oscillation),
   `CoverAnnulusOrdersStepsAndTwoStressLimitsLayer2AHyp` (`StressTwoLimitsAtSmallSupports`; the
   bundle of root 2472 with the same exchange),
   `CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp` (`StressExcessAtLargeRungs`). Along
   every faithful schedule of two loops
   with first coupling at least twice the slope of one loop and corrections at least minus
   that slope tending to zero, each gives `CoverAnnulusOrdersLayer2AHyp`
   (`su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_four_point_carry_twoLoop`,
   `su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_limits_twoLoop`,
   `su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_two_stress_limits_twoLoop`,
   `su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_excess_twoLoop`).
5. THE END THEOREMS AT SU(2) WITH THE MOMENT BOUNDS. From one cold schedule of the defining
   carrier of SU(2), one of the four bundles, and the tower statement, on the tori of any `K`
   with `m ≤ K m`: the three structures of the finish line are inhabited
   (`su2_complete_of_cold_schedule_annulus_orders_steps_and_four_point_carry`,
   `su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_limits`,
   `su2_complete_of_cold_schedule_annulus_orders_steps_and_two_stress_limits`,
   `su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess`).

## The row

The end theorems of SU(2) of roots 2416, 2452, 2463 and 2472 read the moment part of the second
premise on the spanning cut set event: an exponential moment of `R⁴` times the centred annulus
mean on that event, or its split into two bounds of an excess variance and a bound of an
interior oscillation. The end theorems of roots 2374 and 2418 read it as moment bounds of the
annulus mean, for each order one mean and no event, and keep the two-point clause as a law and
the four-point conjunct as a floor. No statement held the moment bounds together with the steps
of the two-point function, the four-point carry or the limits of the stress field. Here they
stand in one bundle and one end theorem of SU(2) for each of four four-point forms; the excess
at the large rungs had no consumer.

## The constant at the values its hypotheses force

No new constant. `C_ann` and `δ_uv` are those of the moment bounds and pass through; the
two-point clause is taken at `aSeq = 0` and `s₁ = 0`, as in root 2391.

## The controls

`coverAnnulusOrdersWith_mono` at the two identities is the bundle itself. Along a schedule that
tends to infinity the exponential moment clause of the bundles of roots 2416 and 2463 gives the
moment bounds (`coverAnnulusOrdersLayer2AHyp_of_spanningCutSet`, root 2371), so the bundles
here ask no more of the moment part than those. The members `TwoPointStepsBeyondReach`,
`FourPointCarry`, `StressThreePointLimits` and `StressTwoLimitsAtSmallSupports` and the tower
statement stand letter for letter; `StressExcessAtLargeRungs` holds the hypotheses of
`exists_fourPointClause_of_stress_excess` letter for letter.

## The field it works towards

The premise `h2A` of the end theorem of SU(2): with this module the five hypotheses in the form
in which they are pursued stand in one statement: the cold schedule; the moment bounds of the
annulus mean (the first clause of `CoverAnnulusOrdersLayer2AHyp`); the midpoint clause; the
steps of the two-point function beyond the reach of its law; a four-point form; the tower
statement. The members of the bundles are hypotheses.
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
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real

namespace Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D

noncomputable section

/-! ## Section 1. The moment bounds and the midpoint clause with two further members -/

/-- The moment bounds of the centred annulus mean of the cell field and the midpoint clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), letter for letter, with two further members `P₂`,
`P₄` in the places of its two-point clause and of its four-point conjunct. -/
def CoverAnnulusOrdersWithLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (P₂ P₄ : Prop) : Prop :=
  ∃ (C_ann δ_uv : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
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
    P₂ ∧ P₄

/-- The two further members of the bundle may be exchanged for members they give. -/
theorem coverAnnulusOrdersWith_mono
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} {F_sc : FaithfulGaugeCarrier G_sc d_sc}
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ} {P₂ P₄ Q₂ Q₄ : Prop}
    (h : CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc P₂ P₄) (h₂ : P₂ → Q₂)
    (h₄ : P₄ → Q₄) : CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc Q₂ Q₄ := by
  obtain ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, p₂, p₄⟩ := h
  exact ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, h₂ p₂, h₄ p₄⟩

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE CARRY AND THE FLOOR, SU(2). Along couplings
with the one-loop relation, the bundle with `TwoPointCarry` and the four-point lower bound at
one separated test quadruple gives `CoverAnnulusOrdersLayer2AHyp` for SU(2) in the fundamental
representation. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
      (TwoPointCarry F_sc ℓ_conf M₁ K β_sc)
      (∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
        ∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
              β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, h2, T₀, δ4, hδ4, hUrs⟩ := h
  unfold CoverAnnulusOrdersLayer2AHyp
  exact ⟨C_ann, δ_uv, fun _ _ => 0, 0, T₀, δ4, hC, huv, huv1, hδ4, hann, hmid,
    su2_two_point_clause_of_carry L_sc F_sc hplaq hcR hdim hℓ K hAF h2 (fun _ _ => 0) 0, hUrs⟩

/-- The one-loop relation of the spacing and the coupling along a faithful schedule of two
loops, for a carrier with `c_R = 4`. -/
theorem su2_one_loop_relation_twoLoop (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hcR : F_sc.c_R = 4) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) /
      faithfulTwoLoopBetaSchedule F_sc β_cross δβ m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / (11 / (24 * π ^ 2) * 4) := by
    rw [hcR, one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact h1

/-! ## Section 2. The excess at the large rungs as one statement -/

/-- THE EXCESS OF THE THIRD CUMULANT WITH THE STRESS FIELD AT THE LARGE RUNGS. Three symbols
supported in a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0`, the first two at a
positive distance from each other, and `δ₄ > 0`: at every large rung the reflected pairing of
the smeared stress field of the third symbol is positive, and
`(δ₄ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of the third cumulant of
the reflected pair with that stress field. The hypotheses of
`exists_fourPointClause_of_stress_excess` (root 2451); no limit is asked. -/
def StressExcessAtLargeRungs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (x₀ x₁ x₂ : Sym) (R t₀ δ₀₁ δ₄ : ℝ),
    0 < R ∧ 0 < t₀ ∧ 0 < δ₀₁ ∧ R < ℓ_conf ∧ 0 < δ₄ ∧
    (∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) ∧
    ∀ᶠ m : ℕ in atTop, 0 < rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ∧
      (δ₄ + rungPairing F ℓ_conf M₁ K β_sc x₀ x₀ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₁ m +
          rungPairing F ℓ_conf M₁ K β_sc x₀ x₁ m * rungPairing F ℓ_conf M₁ K β_sc x₁ x₀ m) *
        rungStressPairing F ℓ_conf M₁ K β_sc x₂ m ≤
      rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m ^ 2

/-- **The four-point conjunct from the excess at the large rungs.** For every carrier, the
excess gives a separated test quadruple and a positive constant with the four-point lower bound
at every large rung. -/
theorem fourPointConjunct_of_stressExcessAtLargeRungs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : StressExcessAtLargeRungs F ℓ_conf M₁ K β_sc) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  obtain ⟨x₀, x₁, x₂, R, t₀, δ₀₁, δ₄, hR, ht₀, hδ₀₁, hRℓ, hδ₄, hbdd₀, hbdd₁, hbdd₂, hpos₀,
    hpos₁, hpos₂, hsep, hex⟩ := h
  exact exists_fourPointClause_of_stress_excess F hℓ M₁ K β_sc x₀ x₁ x₂ hR ht₀ hδ₀₁ hbdd₀
    hbdd₁ hbdd₂ hpos₀ hpos₁ hpos₂ hsep hRℓ hδ₄ hex

/-! ## Section 3. The four bundles of SU(2) with the moment bounds -/

/-- The first bundle of root 2463 with the moment bounds of the annulus mean in the place of
its exponential moment clause: the moment bounds, the midpoint clause, the steps of the
two-point function beyond the reach of its law and `FourPointCarry`. -/
def CoverAnnulusOrdersStepsAndFourPointCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc) (FourPointCarry F_sc ℓ_conf M₁ K β_sc)

/-- The second bundle of root 2463 with the moment bounds of the annulus mean in the place of
the two bounds of the split of the excess variance and of the bound of the interior
oscillation: the moment bounds, the midpoint clause, the steps of the two-point function and
the six limits `StressThreePointLimits`. -/
def CoverAnnulusOrdersStepsAndStressLimitsLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressThreePointLimits F_sc ℓ_conf M₁ K β_sc)

/-- The bundle of root 2472 with the moment bounds of the annulus mean in the place of the two
bounds of the split of the excess variance and of the bound of the interior oscillation: the
moment bounds, the midpoint clause, the steps of the two-point function and the two limits of
the stress field at symbols of small support. -/
def CoverAnnulusOrdersStepsAndTwoStressLimitsLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressTwoLimitsAtSmallSupports F_sc ℓ_conf M₁ K β_sc)

/-- The bundle with the moment bounds of the annulus mean, the midpoint clause, the steps of the
two-point function and the excess of the third cumulant with the stress field at the large
rungs, `StressExcessAtLargeRungs`: no limit is asked of the four-point part. -/
def CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressExcessAtLargeRungs F_sc ℓ_conf M₁ K β_sc)

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS AND THE FOUR-POINT CARRY, SU(2), along
a faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_four_point_carry_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndFourPointCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have hAF := su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  exact su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor L_sc F_sc hplaq hcR hdim hℓ K hAF
    (coverAnnulusOrdersWith_mono h
      (su2_twoPointCarry_of_steps_beyond_reach_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero)
      (su2_hUrs_of_carry F_sc hplaq hℓ K
        (by positivity : (0 : ℝ) < 11 / (24 * π ^ 2) * 4) hAF))

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS AND THE SIX LIMITS, SU(2), along a
faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_limits_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndStressLimitsLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have hAF := su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  exact su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor L_sc F_sc hplaq hcR hdim hℓ K hAF
    (coverAnnulusOrdersWith_mono h
      (su2_twoPointCarry_of_steps_beyond_reach_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero)
      (fourPointConjunct_of_stressThreePointLimits F_sc hℓ M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)))

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS AND THE TWO LIMITS OF THE STRESS FIELD,
SU(2), along a faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_two_stress_limits_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndTwoStressLimitsLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  obtain ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, h2, h3⟩ := h
  exact su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_limits_twoLoop L_sc F_sc hplaq hcR
    hdim hℓ K hβc hδ_lo hδ_zero
    ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, h2,
      su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop F_sc hplaq hcR hℓ K hβc
        hδ_lo hδ_zero h2 h3⟩

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS AND THE EXCESS AT THE LARGE RUNGS,
SU(2), along a faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_excess_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have hAF := su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  exact su2_coverAnnulusOrdersLayer2AHyp_of_carry_and_floor L_sc F_sc hplaq hcR hdim hℓ K hAF
    (coverAnnulusOrdersWith_mono h
      (su2_twoPointCarry_of_steps_beyond_reach_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero)
      (fourPointConjunct_of_stressExcessAtLargeRungs F_sc hℓ M₁ K
        (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)))

/-! ## Section 4. The end theorems at SU(2) with the moment bounds -/

/-- THE END THEOREM AT SU(2) ON THE MOMENT BOUNDS, THE STEPS OF THE TWO-POINT FUNCTION AND
THE FOUR-POINT CARRY.
From one cold schedule of the defining carrier of SU(2), the bundle with the moment bounds of
the annulus mean, the midpoint clause, the steps of the two-point function beyond the reach
of its law and `FourPointCarry`,
and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the
finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_four_point_carry {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndFourPointCarryLayer2AHyp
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
  exact complete_of_cold_schedule_and_annulus_orders su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK
    (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_four_point_carry_twoLoop
      su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      simpleLieDim_su2 hℓ K hb hlo h0 h2A) hfb

/-- THE END THEOREM AT SU(2) ON THE MOMENT BOUNDS, THE STEPS OF THE TWO-POINT FUNCTION AND
THE SIX LIMITS.
From one cold schedule of the defining carrier of SU(2), the bundle with the moment bounds of
the annulus mean, the midpoint clause, the steps of the two-point function beyond the reach
of its law and the six limits `StressThreePointLimits`,
and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the
finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressLimitsLayer2AHyp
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
  exact complete_of_cold_schedule_and_annulus_orders su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK
    (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_limits_twoLoop
      su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      simpleLieDim_su2 hℓ K hb hlo h0 h2A) hfb

/-- THE END THEOREM AT SU(2) ON THE MOMENT BOUNDS, THE STEPS OF THE TWO-POINT FUNCTION AND
THE TWO LIMITS OF THE STRESS FIELD.
From one cold schedule of the defining carrier of SU(2), the bundle with the moment bounds of
the annulus mean, the midpoint clause, the steps of the two-point function beyond the reach
of its law and the two limits of the stress field at symbols of small support,
and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the
finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_two_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndTwoStressLimitsLayer2AHyp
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
  exact complete_of_cold_schedule_and_annulus_orders su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK
    (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_two_stress_limits_twoLoop
      su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      simpleLieDim_su2 hℓ K hb hlo h0 h2A) hfb

/-- THE END THEOREM AT SU(2) ON THE MOMENT BOUNDS, THE STEPS OF THE TWO-POINT FUNCTION AND
THE EXCESS OF THE STRESS FIELD AT THE LARGE RUNGS.
From one cold schedule of the defining carrier of SU(2), the bundle with the moment bounds of
the annulus mean, the midpoint clause, the steps of the two-point function beyond the reach
of its law and the excess `StressExcessAtLargeRungs`,
and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the
finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp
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
  exact complete_of_cold_schedule_and_annulus_orders su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK
    (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_excess_twoLoop
      su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      simpleLieDim_su2 hℓ K hb hlo h0 h2A) hfb

end

end Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
