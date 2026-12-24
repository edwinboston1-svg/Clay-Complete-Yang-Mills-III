/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
import Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D

/-!
# The second premise of SU(2) from the excess variance of one box and the two carries

Namespace `Aperanton.SecondPremiseOfSU2FromTheExcessVarianceOfOneBoxAndTheTwoCarries4D`.

The second premise of the end theorem (root 1594) is `CoverSpanningCutSetLayer2AHyp`, with four
clauses: the moment clause, the midpoint clause, the two-point clause and the four-point
conjunct. Root 2302 holds the moment clause from the excess conditional variance of one box and
the moment of the interior oscillation; root 2416 holds, for SU(2), the two-point clause and the
four-point conjunct from the carries `TwoPointCarry` and `FourPointCarry`. Here the three are in
one bundle:

* `CoverExcessVarianceAndTwoCarriesLayer2AHyp`: the bound `-C_v` of the excess conditional
  variance of the box on the spanning event and the bound `D` of the exponential moment of the
  interior oscillation (the two statements of root 2302), the midpoint clause as it stands, and
  the two carries.
* `coverTwoAndFourPointCarryLayer2AHyp_of_excessVariance`: for every carrier and every divergent
  number of doublings, the bundle gives the bundle `CoverTwoAndFourPointCarryLayer2AHyp` of
  root 2416, with the moment constant `max 1 (exp (C_v * (32 * (c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2)`.
* `su2_coverSpanningCutSetLayer2AHyp_of_excessVariance_and_two_carries_twoLoop`: THE SECOND
  PREMISE OF SU(2). For SU(2) in the fundamental representation, along every two-loop schedule
  with corrections that tend to zero, the bundle gives `CoverSpanningCutSetLayer2AHyp`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the moment constant is the one of root 2302:
with `σ = 32 * (c_R * C_ann₀)⁻¹` it is `max 1 (exp (C_v σ² / 2) + D / 2)`; at `c_R = 4`,
`C_ann₀ = 1` it is `σ = 8`, and `C_v = 0`, `D = 1` give `3/2`. No other constant enters.

THE CONTROLS: the midpoint clause and the two carries pass unchanged; the three clauses of the
bundle of root 2302 that stay are taken from its text and not typed again; the bundle asks no
coarse two-point law and no floor of the four-point function.

THE FIELD IT DISCHARGES: the premise `h2A` of the end theorem of root 1594 at SU(2), FROM the
excess variance statement of root 2302, the midpoint clause and the two carries; none of the
four is concluded by a theorem of the library.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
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

namespace Aperanton.SecondPremiseOfSU2FromTheExcessVarianceOfOneBoxAndTheTwoCarries4D

noncomputable section

/-- The second premise with the two statements of root 2302 in the place of its moment clause
and the carries `TwoPointCarry`, `FourPointCarry` in the places of its two-point clause and of
its four-point conjunct. The midpoint clause is the one of `CoverSpanningCutSetLayer2AHyp`. -/
def CoverExcessVarianceAndTwoCarriesLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ C_v D δ_uv ε₀ : ℝ),
    1 ≤ C_ann₀ ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R, ∀ j < R,
      ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        -C_v ≤ boxExcessVar G_sc F_sc.wilsonPlaq (β_sc m)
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
    FourPointCarry F_sc ℓ_conf M₁ K β_sc

/-- **The bundle with the two carries from the excess conditional variance.** For every carrier
and every divergent number of doublings, the bundle with the two statements of root 2302 gives
the bundle of root 2416, with the moment constant
`max 1 (exp (C_v * (32 * (c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2)`. -/
theorem coverTwoAndFourPointCarryLayer2AHyp_of_excessVariance
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ)
    (h : CoverExcessVarianceAndTwoCarriesLayer2AHyp F_sc ℓ_conf M₁ K β_sc) :
    CoverTwoAndFourPointCarryLayer2AHyp F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, C_v, D, δ_uv, ε₀, hC₀, huv_pos, huv_le1, hε₀, hV, hosc, hmid, h2, h4⟩ := h
  have hmgf := momentClause_of_boxExcessVar F_sc hℓ (lt_of_lt_of_le one_pos hC₀) hK β_sc hV hosc
  refine ⟨C_ann₀, max 1 (Real.exp (C_v * (32 * (F_sc.c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2), δ_uv,
    ε₀, hC₀, le_max_left _ _, huv_pos, huv_le1, hε₀, ?_, hmid, h2, h4⟩
  filter_upwards [hmgf] with m hm R hR hw
  exact (hm R hR hw).trans (le_max_right _ _)

/-- **The second premise of SU(2) from the excess variance and the two carries.** For SU(2) in
the fundamental representation, along every two-loop schedule with corrections that tend to
zero and every divergent number of doublings, the bundle gives
`CoverSpanningCutSetLayer2AHyp`. -/
theorem su2_coverSpanningCutSetLayer2AHyp_of_excessVariance_and_two_carries_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverExcessVarianceAndTwoCarriesLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop L_sc F_sc hplaq hcR hdim hℓ K hβc
    hδ_lo hδ_zero
    (coverTwoAndFourPointCarryLayer2AHyp_of_excessVariance F_sc hℓ hK
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) h)

end

end Aperanton.SecondPremiseOfSU2FromTheExcessVarianceOfOneBoxAndTheTwoCarries4D
