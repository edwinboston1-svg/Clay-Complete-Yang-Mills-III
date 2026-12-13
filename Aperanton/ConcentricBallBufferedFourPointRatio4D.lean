/-
  Aperanton.ConcentricBallBufferedFourPointRatio4D
  The four-point ratio inequality of the clean ball with a buffer, at EVERY two exterior data:
  root 906 (the ball at two clean exteriors) composed with root 905's buffer step.
-/
import Aperanton.ConcentricBallChartEventFourPointRatio4D

/-!
# The clean ball with a buffer: the four-point ratio inequality at every two exteriors

Root 906 holds at two exteriors of the ball that satisfy root 897's collar conditions. Here a
second region `Λ_buf`, disjoint from the ball, and a measurable set `K` of its tree-gauge
values are given, such that for every `b ∈ K` the ball's exterior data glued from `b` and
ANYTHING beyond satisfy the two collar conditions. The cutoff is the indicator of `K` read on
the fine configuration.

WHAT THE MODULE PROVES.

* `BBF0` (`bufferValuesOf`, `continuous_bufferValuesOf`,
  `bufferValuesOf_extendTreeOne_patchNonTree_regGlueOut`). The tree-gauge values of a fine
  configuration on the buffer; they are continuous; on the configuration built from ball
  values, buffer values `b` and exterior data they are `b`.
* `BBF1` (`concentricBlockBall_buffered_fourPoint`). For the ball `B` of `n + 2` shells, a
  buffer `Λ_buf` disjoint from it, a measurable `K` as above, a continuous pickup
  `0 ≤ Ψ_in ≤ BΨ` reading the centre block only, with `1_B` the chart indicator of the ball
  and `κh` the indicator of `K` at the buffer values: for EVERY two exterior data `W`, `W'` of
  `B ∪ Λ_buf`,

      T(Ψ 1_B κh; W) · T(1_B κh; W') ≤ exp(2 Ω_n) · (T(Ψ 1_B κh; W') · T(1_B κh; W)),

  `T` the regional integral of root 904 over `B ∪ Λ_buf`, `Ω_n` the number of root 897.

THE DOMAIN OF THE THEOREMS. Every compact connected simple Lie group on its matrix carrier,
every doubled 4D torus `Nf = 2 Nc`, every centre block, number `n` of shells and buffer region
disjoint from the ball, `a_ker ∈ (0, 1 / (10^17 d^2)]`, `β ≥ 0`, the smallness conditions of
root 897, every measurable `K` on which the collar conditions hold for every exterior beyond,
every continuous pickup with `0 ≤ Ψ_in ≤ BΨ` reading the centre block only. The theorem does
not say how large `K` is.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricBallBufferedFourPointRatio4D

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

noncomputable section

/-! ## Section 0 (`BBF0`). The buffer values of a fine configuration -/

/-- The tree-gauge values of a fine configuration on the non-tree links of a region. -/
def bufferValuesOf {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_buf : Finset (Site4D Nc))
    (U : Link4D Nf → G) : NonTreeIn4D Nc Nf hNf Λ_buf → G :=
  fun x ↦ treeGaugeFixedNonTree hNf U x.1

/-- The buffer values are continuous in the fine configuration. -/
theorem continuous_bufferValuesOf (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_buf : Finset (Site4D Nc)) :
    Continuous (fun U : Link4D Nf → G ↦ bufferValuesOf hNf Λ_buf U) :=
  continuous_pi fun x ↦ (continuous_apply x.1).comp (treeGaugeFixedNonTree_props G hNf).1

/-- On the configuration built from values on `Λ_B`, buffer values `b` and exterior data, the
    buffer values are `b`. -/
theorem bufferValuesOf_extendTreeOne_patchNonTree_regGlueOut
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B Λ_buf : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_B Λ_buf)
    (W_B : NonTreeIn4D Nc Nf hNf Λ_B → G) (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
    (W : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) :
    bufferValuesOf hNf Λ_buf
        (extendTreeOne (patchNonTree hNf Λ_B W_B (regGlueOut hNf Λ_B Λ_buf b W))) = b := by
  funext x
  have hxB : fineBlock4D hNf x.1.1.1 ∉ Λ_B := Finset.disjoint_right.mp hdisj x.2
  unfold bufferValuesOf
  rw [(treeGaugeFixedNonTree_props G hNf).2.2.1
      (patchNonTree hNf Λ_B W_B (regGlueOut hNf Λ_B Λ_buf b W)),
    patchNonTree_of_notMem hNf Λ_B W_B _ hxB,
    regGlueOut_of_mem hNf Λ_B Λ_buf b W (⟨x.1, hxB⟩ : NonTreeOut4D Nc Nf hNf Λ_B) x.2]

/-! ## Section 1 (`BBF1`). The clean ball with a buffer -/

/-- **`BBF1` (`concentricBlockBall_buffered_fourPoint`).** THE FOUR-POINT RATIO INEQUALITY OF THE
    CLEAN BALL WITH A BUFFER, AT EVERY TWO EXTERIOR DATA, FOR A PICKUP OF THE CENTRE BLOCK, WITH
    THE CONSTANT `exp(2 Ω_n)`. -/
theorem concentricBlockBall_buffered_fourPoint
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
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        ∀ W W' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G,
          regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
              (fun U ↦ (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                  (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
                K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W *
            regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
              (fun U ↦ (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                  (fun _ ↦ (1 : ℝ)) U *
                K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W' ≤
          Real.exp (2 * Ω_n) *
            (regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
                (fun U ↦ (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                    (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
                  K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W' *
              regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
                (fun U ↦ (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                    (fun _ ↦ (1 : ℝ)) U *
                  K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hball⟩ := concentricBlockBall_chartEvent_fourPoint L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BΨ W_bg_Λ Λ_buf K Vc Ψ_in
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hΨ_nn hΨ_bd hΨ_loc
    Λ_ann D κ ℓ_c lam Ω_n W W'
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨hGreg_m, _, _, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hB0 : 0 ≤ BΨ := (hΨ_nn (fun _ ↦ 1)).trans (hΨ_bd (fun _ ↦ 1))
  -- measurability and bounds of the three functions
  have hΨU_c : Continuous (fun U' : Link4D Nf → G ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hf_m : Measurable ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
      (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e)))) :=
    hΨU_c.measurable.indicator hGreg_m
  have hg_m : Measurable ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
      (fun _ : Link4D Nf → G ↦ (1 : ℝ))) :=
    measurable_const.indicator hGreg_m
  have hκ_m : Measurable (fun U : Link4D Nf → G ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
    (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
  have hf_b : ∀ U : Link4D Nf → G,
      |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U| ≤ BΨ := fun U ↦ by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hΨ_nn _)]
      exact hΨ_bd _
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact hB0
  have hg_b : ∀ U : Link4D Nf → G,
      |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun _ ↦ (1 : ℝ)) U| ≤ 1 := fun U ↦ by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hκ_b : ∀ U : Link4D Nf → G,
      |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1 := fun U ↦ by
    by_cases hU : bufferValuesOf hNf Λ_buf U ∈ K
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ K.indicator (fun _ ↦ (1 : ℝ)) b :=
    fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b
  have hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ_ann → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (V : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf
          (extendTreeOne (patchNonTree hNf Λ_ann W_B (regGlueOut hNf Λ_ann Λ_buf b V)))) =
        K.indicator (fun _ ↦ (1 : ℝ)) b := fun W_B b V ↦ by
    rw [bufferValuesOf_extendTreeOne_patchNonTree_regGlueOut G hNf Λ_ann Λ_buf hdisj W_B b V]
  have hmemK : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G,
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → b ∈ K := fun b hb ↦ by
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hb
    exact lt_irrefl _ hb
  -- the ball's inequality at two glued exteriors with clean buffer values (root 906)
  have hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → 0 < K.indicator (fun _ ↦ (1 : ℝ)) b' →
      ∀ (V V' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc
            (regGlueOut hNf Λ_ann Λ_buf b V) *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) Vc (regGlueOut hNf Λ_ann Λ_buf b' V') ≤
        Real.exp (2 * Ω_n) *
          (regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc
              (regGlueOut hNf Λ_ann Λ_buf b' V') *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun _ ↦ (1 : ℝ)) Vc (regGlueOut hNf Λ_ann Λ_buf b V)) := by
    intro b b' hb hb' V V'
    have hbK := hmemK b hb
    have hbK' := hmemK b' hb'
    refine hball hNf z₀ n W_bg_Λ (regGlueOut hNf Λ_ann Λ_buf b V)
      (regGlueOut hNf Λ_ann Λ_buf b' V') Vc Ψ_in ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrm_le hr_cap hcollar_cap ?_ ?_ hΨ_c hΨ_nn hΨ_loc
    · intro W_out hW p hp
      rcases hW with h | h
      · rw [h]
        exact hK_plaq b hbK V p hp
      · rw [Set.mem_singleton_iff.mp h]
        exact hK_plaq b' hbK' V' p hp
    · intro W_out hW ℓ hℓ η hη σ
      rcases hW with h | h
      · rw [h]
        exact hK_align b hbK V ℓ hℓ η hη σ
      · rw [Set.mem_singleton_iff.mp h]
        exact hK_align b' hbK' V' ℓ hℓ η hη σ
  exact regTreeGaugeIntegral_fourPoint_buffer G hNf Λ_ann Λ_buf hdisj hs_c (a_ker * β) β
    hf_m hg_m hκ_m hf_b hg_b hκ_b (K.indicator (fun _ ↦ (1 : ℝ))) hκ0 hκ_eq Vc
    (Real.exp (2 * Ω_n)) hfour W W'

end

end Aperanton.ConcentricBallBufferedFourPointRatio4D
