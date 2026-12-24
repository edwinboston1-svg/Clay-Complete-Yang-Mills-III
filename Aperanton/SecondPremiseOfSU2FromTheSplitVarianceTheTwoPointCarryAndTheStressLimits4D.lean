/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
import Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
import Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D

/-!
# The second premise of SU(2) from the split of the excess variance, the two-point carry and
# the limits of the three-point floor with the stress field

Namespace
`Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

`CoverSpanningCutSetLayer2AHyp` (root 626) and its form `CoverTwoPointCarryLayer2AHyp` with the
carry of the two-point function (root 2391); the moment clause from the split of the excess
conditional variance at a reference outside field (`momentClause_of_split`, root 2442); the
four-point conjunct from six limits with the stress field as the third function of a reflected
pair (`exists_fourPointClause_of_stress_limits`, the module of the stress field as the third
function); the end theorem `complete_of_cold_schedule_and_spanning_cut_set` (root 1594).

## What it holds

1. `StressThreePointLimits`: three symbols, the first two supported in a ball of a radius below
   `ℓ_conf` at positive times and at a positive distance from each other, the third in the same
   ball at positive times, and six limits along the rungs: the four reflected pairings of the
   two smeared cube fields, the reflected pairing of the smeared stress field of the third
   symbol, positive, and the third cumulant of the reflected pair with that stress field, with
   `e (a b + c c') < k²`. `fourPointConjunct_of_stressThreePointLimits`: for every carrier it
   gives the four-point conjunct of the second premise.
2. `CoverSplitVarianceCarryAndStressLimitsLayer2AHyp`: the second premise with the two bounds
   of root 2442 and the bound of the interior oscillation in the place of its moment clause,
   its midpoint clause, `TwoPointCarry` in the place of its two-point clause and
   `StressThreePointLimits` in the place of its four-point conjunct.
   `coverTwoPointCarryLayer2AHyp_of_split_and_stress_limits`: for every carrier and every
   divergent number of doublings it gives `CoverTwoPointCarryLayer2AHyp`, with the moment
   constant `max 1 (exp ((C_c + C_d) (32 (c_R C_ann₀)⁻¹)² / 2) + D / 2)`.
3. `su2_coverSpanningCutSetLayer2AHyp_of_split_carry_and_stress_limits_twoLoop`: for SU(2) in
   the fundamental representation, along every two-loop schedule with corrections that tend to
   zero, the bundle gives `CoverSpanningCutSetLayer2AHyp`.
4. `su2_h2A_of_split_carry_and_stress_limits`,
   `su2_complete_of_cold_schedule_split_carry_and_stress_limits`: THE END THEOREM AT SU(2) ON
   THIS BUNDLE. From one cold schedule of the defining carrier of SU(2), the bundle and the
   tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the finish
   line are inhabited.

## From which hypotheses

The statements of 2 to 4 are FROM the bundle: the bound of the excess conditional variance of
the box at one reference outside field of each rung, the comparison of the tilted conditional
variances on the spanning event, the bound of the interior oscillation, the midpoint clause,
`TwoPointCarry`, and the six limits with their strict inequality; 4 also from the cold schedule
and the tower statement. No theorem of the library concludes any of them.

## The controls

With `D` the first cube field in the place of the stress field the six limits are the four
limits of root 2252. The bundle of root 2432 has `FourPointCarry` where this one has
`StressThreePointLimits`, and one bound of the excess conditional variance at every outside
field of the event where this one has the two bounds of root 2442.

## The field it works towards

The premise `h2A` of the end theorem of root 1594 at SU(2): its moment clause, its two-point
clause and its four-point conjunct are here from the split, the two-point carry and the six
limits. It is the weld of the fourth and of the sixth of the eight modules of the plan of
2026-12-24 (the eighth of the plan, for the modules that stand).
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

namespace Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D

noncomputable section

/-! ## Section 1. The six limits, and the bundle -/

/-- **The six limits of the three-point floor with the stress field.** Three symbols, the first
two supported in a ball of a radius `R < ℓ_conf` at times at least `t₀ > 0` and at a positive
distance from each other, the third in the same ball at times at least `t₀`; along the rungs
the four reflected pairings of the two smeared cube fields tend to `a`, `b`, `c`, `c'`, the
reflected pairing of the smeared stress field of the third symbol tends to `e > 0`, the third
cumulant of the reflected pair with that stress field tends to `k`, and
`e (a b + c c') < k²`. -/
def StressThreePointLimits
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (x₀ x₁ x₂ : Sym) (R t₀ δ₀₁ a b c c' e k : ℝ),
    0 < R ∧ 0 < t₀ ∧ 0 < δ₀₁ ∧ R < ℓ_conf ∧
    (∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₂.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    (∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ v : Spacetime4, x₂.1 v ≠ 0 → t₀ ≤ v 0) ∧
    (∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 → δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) ∧
    Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₀) atTop (𝓝 a) ∧
    Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₁) atTop (𝓝 b) ∧
    Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₀ x₁) atTop (𝓝 c) ∧
    Tendsto (rungPairing F ℓ_conf M₁ K β_sc x₁ x₀) atTop (𝓝 c') ∧
    Tendsto (rungStressPairing F ℓ_conf M₁ K β_sc x₂) atTop (𝓝 e) ∧
    Tendsto (rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂) atTop (𝓝 k) ∧
    0 < e ∧ e * (a * b + c * c') < k ^ 2

/-- **The four-point conjunct from the six limits.** For every carrier, the six limits give a
separated test quadruple and a positive constant with the four-point lower bound at every large
rung. -/
theorem fourPointConjunct_of_stressThreePointLimits
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : StressThreePointLimits F ℓ_conf M₁ K β_sc) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  obtain ⟨x₀, x₁, x₂, R, t₀, δ₀₁, a, b, c, c', e, k, hR, ht₀, hδ₀₁, hRℓ, hbdd₀, hbdd₁, hbdd₂,
    hpos₀, hpos₁, hpos₂, hsep, hAA, hBB, hAB, hBA, hDD, h3, he, hk⟩ := h
  exact exists_fourPointClause_of_stress_limits F hℓ M₁ K β_sc x₀ x₁ x₂ hR ht₀ hδ₀₁ hbdd₀
    hbdd₁ hbdd₂ hpos₀ hpos₁ hpos₂ hsep hRℓ hAA hBB hAB hBA hDD h3 he hk

/-- The second premise with the two bounds of root 2442 and the bound of the interior
oscillation in the place of its moment clause, `TwoPointCarry` in the place of its two-point
clause and `StressThreePointLimits` in the place of its four-point conjunct. The midpoint
clause is the one of `CoverSpanningCutSetLayer2AHyp`. -/
def CoverSplitVarianceCarryAndStressLimitsLayer2AHyp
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
    TwoPointCarry F_sc ℓ_conf M₁ K β_sc ∧
    StressThreePointLimits F_sc ℓ_conf M₁ K β_sc

/-- **The bundle with the two-point carry from the split and the six limits.** For every carrier
and every divergent number of doublings, the bundle gives `CoverTwoPointCarryLayer2AHyp`, with
the moment constant `max 1 (exp ((C_c + C_d) * (32 * (c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2)`. -/
theorem coverTwoPointCarryLayer2AHyp_of_split_and_stress_limits
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ)
    (h : CoverSplitVarianceCarryAndStressLimitsLayer2AHyp F_sc ℓ_conf M₁ K β_sc) :
    CoverTwoPointCarryLayer2AHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, C_c, C_d, D, δ_uv, ε₀, W₀, hC₀, huv_pos, huv_le1, hε₀, h0, hV, hosc, hmid,
    h2, h3⟩ := h
  have hmgf := momentClause_of_split F_sc hℓ (lt_of_lt_of_le one_pos hC₀) hK β_sc W₀ h0 hV
    hosc
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    fourPointConjunct_of_stressThreePointLimits F_sc hℓ M₁ K β_sc h3
  refine ⟨C_ann₀,
    max 1 (Real.exp ((C_c + C_d) * (32 * (F_sc.c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2), δ_uv, ε₀,
    T₀, δ4, hC₀, le_max_left _ _, huv_pos, huv_le1, hε₀, hδ4, ?_, hmid, h2, hUrs⟩
  filter_upwards [hmgf] with m hm R hR hw
  exact (hm R hR hw).trans (le_max_right _ _)

/-- **The second premise of SU(2) from the split, the two-point carry and the six limits.** For
SU(2) in the fundamental representation, along every two-loop schedule with corrections that
tend to zero and every divergent number of doublings, the bundle gives
`CoverSpanningCutSetLayer2AHyp`. -/
theorem su2_coverSpanningCutSetLayer2AHyp_of_split_carry_and_stress_limits_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverSplitVarianceCarryAndStressLimitsLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop L_sc F_sc hplaq hcR hdim hℓ K hβc
    hδ_lo hδ_zero
    (coverTwoPointCarryLayer2AHyp_of_split_and_stress_limits F_sc hℓ hK
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) h)

/-! ## Section 2. The end theorem at SU(2) on this bundle -/

/-- THE SECOND INPUT OF THE END THEOREM AT SU(2) FROM THE BUNDLE. At a cold schedule of the
carrier of SU(2), the bundle with the split of the excess variance, the two-point carry and
the six limits gives `CoverSpanningCutSetLayer2AHyp` along the two-loop schedule of the cold
schedule. -/
theorem su2_h2A_of_split_carry_and_stress_limits
    (hfaith : Function.Injective su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup hfaith) M b e)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (h : CoverSplitVarianceCarryAndStressLimitsLayer2AHyp (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) b e)) :
    CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup hfaith) b e) := by
  obtain ⟨hb, hlo, h0, _⟩ := hcs
  exact su2_coverSpanningCutSetLayer2AHyp_of_split_carry_and_stress_limits_twoLoop
    su2IsCompactConnectedSimpleLieGroup
    (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup hfaith)
    (su2_carrier_wilsonPlaq hfaith) (su2_carrier_cR hfaith) simpleLieDim_su2 hℓ hK hb hlo h0 h

/-- THE END THEOREM AT SU(2) ON THE SPLIT, THE TWO-POINT CARRY AND THE SIX LIMITS. From one cold
schedule of the defining carrier of SU(2), the bundle of the second input with the two bounds
of the split of the excess variance, the bound of the interior oscillation, the midpoint
clause, `TwoPointCarry` and `StressThreePointLimits`, and the tower statement, on the tori of
any `K` with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_split_carry_and_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverSplitVarianceCarryAndStressLimitsLayer2AHyp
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
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) :=
  complete_of_cold_schedule_and_spanning_cut_set su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful hℓ hcs K hK
    (su2_h2A_of_split_carry_and_stress_limits su2_carrier_faithful hℓ hcs
      (tendsto_atTop_mono hK tendsto_id) h2A) hfb

end
end Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
