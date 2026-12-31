/-
  Aperanton.ConcentricBallOneRungTwoSidedRatioAtEveryConfiguration4D
  The two-sided ratio form of the one-rung conditional mean on the clean innermost group, at
  EVERY fine configuration: root 907 carried through root 905's buffer step at the cutoff 1,
  root 904's passage to the fine links and root 902's two-sided form.
-/
import Aperanton.ConcentricBallBufferedFourPointRatio4D

/-!
# The clean innermost group: the two-sided ratio form at every fine configuration

Root 891's group rule takes, for a nonnegative `g` and a cutoff `χ` of a group of shells, the
hypothesis `exp(-δ) μ E[χ] ≤ E[g χ] ≤ exp(δ) μ E[χ]` at every point. This module proves it for
the ONE-RUNG conditional mean `stepSetCondExpect` over the non-tree links of ANY region that
contains the ball of `n + 2` shells and its buffer, for a pickup of the centre block and the
cutoff `χ = 1_B · κh` of root 907, with `δ = 2 Ω_n`.

WHAT THE MODULE PROVES.

* `BTS` (`concentricBlockBall_stepSetCondExpect_two_sided`). For the ball `B`, a buffer
  `Λ_buf` and a measurable set `K` of buffer values as in root 907, any further region
  `Λ_rest` disjoint from `B ∪ Λ_buf`, and a continuous pickup `0 ≤ Ψ_in ≤ BΨ` of the centre
  block that is invariant under the gauge turns inside the blocks: with
  `S = regNonTreeLinkSet ((B ∪ Λ_buf) ∪ Λ_rest)`, `F₁ = Ψ 1_B κh`, `G₁ = 1_B κh`, a reference
  configuration `U₀` with `I_S(G₁; U₀) > 0` and `μ = I_S(F₁; U₀) / I_S(G₁; U₀)`: at EVERY fine
  configuration `U`,

      E_U[F₁] ≤ exp(2 Ω_n) · μ · E_U[G₁]   and   μ · E_U[G₁] ≤ exp(2 Ω_n) · E_U[F₁],

  `E_U = stepSetCondExpect S · Vc U` (root 894), `I_S = stepSetIntegral S` (root 902).

THE DOMAIN OF THE THEOREM. As root 907, with every region `Λ_rest` disjoint from the ball and
its buffer, a pickup invariant under the gauge turns that are trivial at the block origins,
and a reference configuration at which the cutoff's one-rung integral is positive.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricBallOneRungTwoSidedRatioAtEveryConfiguration4D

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

noncomputable section

/-- **`BTS` (`concentricBlockBall_stepSetCondExpect_two_sided`).** THE TWO-SIDED RATIO FORM OF
    THE ONE-RUNG CONDITIONAL MEAN ON THE CLEAN INNERMOST GROUP, AT EVERY FINE CONFIGURATION, WITH
    THE CONSTANT `exp(2 Ω_n)`. -/
theorem concentricBlockBall_stepSetCondExpect_two_sided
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
        {a_ker β r_sf r_plaq r_align BΨ : ℝ}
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
        (∀ U_H : Link4D Nf → carrierRange L, 0 ≤ Ψ_in U_H) →
        (∀ U_H : Link4D Nf → carrierRange L, Ψ_in U_H ≤ BΨ) →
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
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        let F₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        let G₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        ∀ U₀ : Link4D Nf → G,
          0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ →
          ∀ U : Link4D Nf → G,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U ≤
              Real.exp (2 * Ω_n) *
                (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
                  stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀) *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U ∧
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U ≤
              Real.exp (2 * Ω_n) *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hbuf⟩ := concentricBlockBall_buffered_fourPoint L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BΨ W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hΨ_nn hΨ_bd hΨ_loc hdisj2 hΨ_inv
    Λ_ann D κ ℓ_c lam Ω_n F₁ G₁ U₀ hpos U
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨hGreg_m, _, _, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hB0 : 0 ≤ BΨ := (hΨ_nn (fun _ ↦ 1)).trans (hΨ_bd (fun _ ↦ 1))
  -- root 907: the four-point inequality over the ball and its buffer, at every two exteriors
  have h907 := hbuf hNf z₀ n W_bg_Λ Λ_buf K Vc Ψ_in hdisj hK_m ha_pos ha_max hβ hrsf_pos
    hrplaq hralign hrm_le hr_cap hcollar_cap hK_plaq hK_align hΨ_c hΨ_nn hΨ_bd hΨ_loc
  -- the two integrands of root 907: measurable and bounded
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : (Link4D Nf → G) → ℝ, F₀ = fun U ↦
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : (Link4D Nf → G) → ℝ, G₀ = fun U ↦
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) := ⟨_, rfl⟩
  have hΨU_c : Continuous (fun U' : Link4D Nf → G ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hκ_m : Measurable (fun U : Link4D Nf → G ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
    (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
  have hκ_b : ∀ U : Link4D Nf → G,
      |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1 := fun U ↦ by
    by_cases hU : bufferValuesOf hNf Λ_buf U ∈ K
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hF₀_m : Measurable F₀ := by
    rw [hF₀]
    exact (hΨU_c.measurable.indicator hGreg_m).mul hκ_m
  have hG₀_m : Measurable G₀ := by
    rw [hG₀]
    exact (measurable_const.indicator hGreg_m).mul hκ_m
  have hF₀_b : ∀ U : Link4D Nf → G, |F₀ U| ≤ BΨ := fun U ↦ by
    rw [hF₀]
    change |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ BΨ
    rw [abs_mul]
    have h1 : |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U| ≤ BΨ := by
      by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
      · rw [Set.indicator_of_mem hU, abs_of_nonneg (hΨ_nn _)]
        exact hΨ_bd _
      · rw [Set.indicator_of_notMem hU, abs_zero]
        exact hB0
    calc _ ≤ BΨ * 1 := mul_le_mul h1 (hκ_b U) (abs_nonneg _) hB0
      _ = BΨ := mul_one _
  have hG₀_b : ∀ U : Link4D Nf → G, |G₀ U| ≤ 1 := fun U ↦ by
    rw [hG₀]
    change |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1
    rw [abs_mul]
    have h1 : |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun _ ↦ (1 : ℝ)) U| ≤ 1 := by
      by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
      · rw [Set.indicator_of_mem hU, abs_one]
      · rw [Set.indicator_of_notMem hU, abs_zero]
        exact zero_le_one
    calc _ ≤ 1 * 1 := mul_le_mul h1 (hκ_b U) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one _
  -- the buffer step at the cutoff 1: every larger region
  have htree : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ F₀ U * (1 : ℝ)) Vc W *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β (fun U ↦ G₀ U * (1 : ℝ)) Vc W' ≤
        Real.exp (2 * Ω_n) *
          (regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β (fun U ↦ F₀ U * (1 : ℝ)) Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β (fun U ↦ G₀ U * (1 : ℝ)) Vc W) := fun W W' ↦
    regTreeGaugeIntegral_fourPoint_buffer G hNf (Λ_ann ∪ Λ_buf) Λ_rest hdisj2 hs_c
      (a_ker * β) β (κh := fun _ ↦ (1 : ℝ)) hF₀_m hG₀_m measurable_const hF₀_b hG₀_b
      (Bκ := 1) (fun _ ↦ le_of_eq abs_one) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ rfl) Vc (Real.exp (2 * Ω_n))
      (fun b b' _ _ V V' ↦ by
        rw [hF₀, hG₀]
        exact h907 (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b V)
          (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b' V')) W W'
  -- invariance under the gauge turns inside the blocks
  have htg : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U :=
    (treeGaugeFixedNonTree_props G hNf).2.1
  have hmem : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      (gaugeTransform4D g U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf ↔
        U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf) := fun g hg U ↦ by
    unfold regNonTreeChartEvent4D
    simp only [Set.mem_ofPred_eq, htg g hg U]
  have hind : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ (h : (Link4D Nf → G) → ℝ), (∀ U', h (gaugeTransform4D g U') = h U') →
      ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h (gaugeTransform4D g U) =
        (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h U := fun g hg h hh U ↦ by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmem g hg U).mpr hU), hh U]
    · rw [Set.indicator_of_notMem hU,
        Set.indicator_of_notMem (fun h' ↦ hU ((hmem g hg U).mp h'))]
  have hbv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      bufferValuesOf hNf Λ_buf (gaugeTransform4D g U) = bufferValuesOf hNf Λ_buf U :=
    fun g hg U ↦ by
      unfold bufferValuesOf
      rw [htg g hg U]
  have hF₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, F₁ (gaugeTransform4D g U) = F₁ U := fun g hg U ↦ by
    change (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) (gaugeTransform4D g U) *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf (gaugeTransform4D g U)) *
        (1 : ℝ) =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
    rw [hind g hg _ (hΨ_inv g hg) U, hbv g hg U]
  have hG₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, G₁ (gaugeTransform4D g U) = G₁ U := fun g hg U ↦ by
    change (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
          (fun _ ↦ (1 : ℝ)) (gaugeTransform4D g U) *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf (gaugeTransform4D g U)) *
        (1 : ℝ) =
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
    rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
  -- to the fine links, then the two-sided form
  have htree' : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
            F₁ Vc W *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β G₁ Vc W' ≤
        Real.exp (2 * Ω_n) *
          (regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β F₁ Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β G₁ Vc W) := fun W W' ↦ by
    have h := htree W W'
    rw [hF₀, hG₀] at h
    exact h
  have hfine := stepSetIntegral_fourPoint_regNonTree_of_treeGauge G hNf
    ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) hs_c hs_conj (a_ker * β) β hF₁_inv hG₁_inv Vc
    (Real.exp (2 * Ω_n)) htree'
  exact stepSetCondExpect_two_sided_of_fourPoint G hs_c (a_ker * β) β
    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ G₁ Vc (Real.exp (2 * Ω_n))
    hfine U₀ hpos U

end

end Aperanton.ConcentricBallOneRungTwoSidedRatioAtEveryConfiguration4D
