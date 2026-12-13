/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
import Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
import Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

/-!
# The scoreboard: the correlator finish line from six named statements on the last cold schedule

A WELD of roots 883, 933, 934, 935 and 937. It binds Wilson's expectation `ymExpect4D` on the
dyadic two-loop tori along the last cold schedule `dyadicLastColdSchedule`, `swapDefect4D` and
`lastColdOf`, and the correlator finish line `ClayCompleteCorrelatorYangMills4D`.

## What the module proves

* `SCB0` (`cold_threshold_lt_step_bar`): `1/80 < 1/75`, the bar of the step row is above the
  cold threshold.
* `SCB1` (`uvWindowSpanningCutSet_of_named_statements`): on a schedule that tends to infinity,
  the short-distance bundle `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` of root 883 FROM
  four hypotheses: the clause hmgf on the spanning-cut-set event (radii `1 ≤ R` with
  `R a_m ≤ δ_uv / 16`), and the three named statements on the ensemble conditioned on that
  event, `SpanningCutSetCondPlanarSquareBoxHyp` (root 933), `SpanningCutSetFiniteModeO4MidpointHyp`
  (root 934) and `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (root 935).
* `SCB2` (`clayCompleteCorrelator_of_named_statements`), THE SCOREBOARD: for a simply connected
  compact connected simple Lie group with a faithful carrier,
  `Nonempty (ClayCompleteCorrelatorYangMills4D G L)` FROM exactly six hypotheses on the last
  cold schedule: the step row of (UNB) (frequently in `k`, the last cold coupling of the side
  `2^k M` is above `B` or the swap defect at that coupling plus `δ` is at most `1/75`); the
  clause hmgf; the three named statements; and `FreeBaseTowerClassLayer3BAtLatticeLimitHyp`
  (root 937, the thirteen dynamical clauses of Layer 3B).

## Its strength

The six hypotheses are asked; the module proves the passage from them to the finish line and
none of them. The finish line is the correlator one; the structure `ClayCompleteYangMills4D`
asks in addition the asymptotics of the last cold schedule (root 936's weld) and root 626's
bundle, which is reached from root 935's statement only with the amplitude of the two-loop
model named in its conclusion.

## The domain of the theorems

`SCB1`: compact connected simple Lie groups with a faithful matrix carrier whose plaquette
function is the group's, a positive confinement scale, a nonzero base side, schedules that
tend to infinity. `SCB2`: the same for simply connected groups with the carrier of the group
itself, on the last cold schedule.
-/

set_option autoImplicit false

namespace Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D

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

noncomputable section

local instance scoreboardTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- **`SCB0`.** The bar of the step row is above the cold threshold: `1/80 < 1/75`. -/
theorem cold_threshold_lt_step_bar : (1 : ℝ) / 80 < 1 / 75 := by norm_num

/-- **`SCB1` (`uvWindowSpanningCutSet_of_named_statements`).** On a schedule that tends to
    infinity, the short-distance bundle of root 883 with the spanning-cut-set event FROM the
    clause hmgf on that event and the three named statements of roots 933, 934 and 935 on the
    ensemble conditioned on it. -/
theorem uvWindowSpanningCutSet_of_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hUrsHyp : SpanningCutSetCondPlanarSquareBoxHyp L F_sc hℓ M₁ K β_sc)
    (hmidHyp : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmatchHyp : SpanningCutSetLogSubgridTwoLoopCoarseHyp L F_sc ℓ_conf M₁ K β_sc) :
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top hUrsHyp
  have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top hmidHyp
  obtain ⟨c_AF, Λ_YM, mdl₂, hc_AF, hΛ, hcont, hmdl_eq, hmatch⟩ :=
    hmatch_uvWindow_of_spanningCutSet_logSubgrid L F_sc hplaq hℓ M₁ K hβ_top hmatchHyp
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4,
    hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hc_AF, hΛ, hδ4,
    hmgf, hmid, hcont, hmdl_eq, hmatch, hUrs⟩

/-- **`SCB2` (`clayCompleteCorrelator_of_named_statements`), THE SCOREBOARD.** For a simply
    connected compact connected simple Lie group with a faithful carrier: the correlator
    finish line `ClayCompleteCorrelatorYangMills4D` FROM exactly six hypotheses on the last
    cold schedule: the step row of (UNB); the clause hmgf on the spanning-cut-set event; the
    three named statements on the ensemble conditioned on that event (hUrs, hmid, hmatch);
    and the thirteen dynamical clauses of Layer 3B. -/
theorem clayCompleteCorrelator_of_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ} (hM : 0 < M)
    (hstep : ∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75)
    (hmgf : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
          ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
            (dyadicLastColdSchedule G L M₀ m) (cube4 (twoLoopTorusSide M₀ K m))
            (Set.indicator
              (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
                (twoLoopTorusSide M₀ K m) R)
              (fun U ↦ Real.exp
                ((((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R * C_ann₀)⁻¹ *
                    (R : ℝ) ^ 4) *
                  |annulusCondCentred G
                    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
                    (dyadicLastColdSchedule G L M₀ m) (twoLoopTorusSide M₀ K m) R
                    (plaqCubeCellField
                      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hmidHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hmatchHyp : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (hfb3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hU := (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep
  have hβ_top := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU
  refine clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_freeBaseTower3B L hfaith
    F_faith hℓ hM hstep (fun K hK_top hKm ↦ ?_) hfb3B
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC₀, hMm, huv, huv1, hε₀, hmgf'⟩ := hmgf K hK_top hKm
  exact uvWindowSpanningCutSet_of_named_statements L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ M₀ K hβ_top hC₀ hMm huv huv1
    hε₀ hmgf' (hUrsHyp K hK_top hKm) (hmidHyp K hK_top hKm) (hmatchHyp K hK_top hKm)

end

end Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
