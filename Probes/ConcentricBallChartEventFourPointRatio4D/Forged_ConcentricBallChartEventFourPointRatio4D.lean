import Aperanton.ConcentricBallChartEventFourPointRatio4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D

/- FORGED CONTROL. A false claim that must be rejected: the four-point inequality of the ball is
   claimed WITHOUT the factor exp(2 Ω_n) (with the constant 1 in its place). -/
example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        (∀ U_H : Link4D Nf → carrierRange L, 0 ≤ Ψ_in U_H) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) Vc W_out₁ *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) Vc W_out₀ ≤
        (1 : ℝ) *
          (regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) Vc W_out₀ *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun _ ↦ (1 : ℝ)) Vc W_out₁) := by
  obtain ⟨r_0, h0, h1, h2, h⟩ := concentricBlockBall_chartEvent_fourPoint L
  refine ⟨r_0, h0, h1, h2, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ Vc Ψ_in
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    hΨ_c hΨ_nn hΨ_loc
  exact h hNf z₀ n W_bg_Λ W_out₁ W_out₀ Vc Ψ_in ha_pos ha_max hβ hrsf_pos hrplaq
    hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act hΨ_c hΨ_nn hΨ_loc
