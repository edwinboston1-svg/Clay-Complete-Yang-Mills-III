import Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D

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
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D

/- FORGED CONTROL. A false claim that must be rejected: the centred one-rung mean on the clean
   group vanishes identically (the constant 0 in the place of
   ε = L_G * chainSlopeConst κ ℓ_c lam n / κ, in both statements). -/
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
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (Λ_buf : Finset (Site4D Nc))
        (Λ_rest : Finset (Site4D Nc))
        (K : Set (NonTreeIn4D Nc Nf hNf Λ_buf → G))
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1)) Λ_buf →
        MeasurableSet K →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪ Λ_buf) → G,
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ
                (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) Λ_buf b W))) p).1.1 -
              1) ≤ 2 * r_plaq) →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪ Λ_buf) → G,
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ
                  (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) Λ_buf b W)))
                ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪ Λ_buf) Λ_rest →
        (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε := L_G * chainSlopeConst κ ℓ_c lam n / κ
        let F₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        let G₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
        (∀ U U₀ : Link4D Nf → G,
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ ≤
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U +
            0 * (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U)) ∧
        (∀ U₀ : Link4D Nf → G,
          0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ →
          ∀ U : Link4D Nf → G,
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U -
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
                  stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
                  stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U| ≤
              0 * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U) := by
  obtain ⟨r_0, h0, h1, h2, h⟩ := concentricBlockBall_stepSetCondExpect_centred_le L
  refine ⟨r_0, h0, h1, h2, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BΨ L_G W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hLG hΨ_bd hΨ_loc hdisj2 hΨ_inv Λ_ann D κ ℓ_c lam ε F₁ G₁ hΨ_lip
  exact h hNf z₀ n W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in hdisj hK_m ha_pos ha_max hβ
    hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hK_plaq hK_align hΨ_c hLG hΨ_bd
    hΨ_loc hdisj2 hΨ_inv hΨ_lip
