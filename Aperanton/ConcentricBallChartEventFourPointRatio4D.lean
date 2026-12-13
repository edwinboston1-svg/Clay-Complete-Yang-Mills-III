/-
  Aperanton.ConcentricBallChartEventFourPointRatio4D
  The four-point ratio inequality of the ball's regional integrals on the chart event, at two
  exteriors that satisfy root 897's collar conditions, for a nonnegative pickup of the centre
  block: from root 897's ratio form and root 901's chart identity.
-/
import Aperanton.RegionalFourPointBufferStep4D
import Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D

/-!
# The ball's four-point ratio inequality at two clean exteriors

This is (M2) of the proof line's 16.22: the hypothesis of root 905's buffer step at the ball
`concentricBlockAnnulus4D z₀ 0 (n + 1)` of `n + 2` shells of blocks.

WHAT THE MODULE PROVES.

* `BCF` (`concentricBlockBall_chartEvent_fourPoint`). For a_ker in `(0, 1 / (10^17 d^2)]`,
  `β ≥ 0`, a small chart box, and TWO exteriors `W_out₁`, `W_out₀` of the ball with small
  collar plaquettes and aligned active coarse links (root 897's conditions); for a continuous
  pickup `Ψ_in ≥ 0` of the carrier-valued fine field that reads the centre block only; with
  `1_B` the chart indicator `regNonTreeChartEvent4D` of the ball:

      T_B(Ψ_in 1_B; W₁) · T_B(1_B; W₀) ≤ exp(2 Ω_n) · (T_B(Ψ_in 1_B; W₀) · T_B(1_B; W₁)),

  `T_B` the regional integral `regTreeGaugeIntegral` of root 904 over the ball and `Ω_n` the
  number of root 897. By root 901 each regional integral on the chart event is
  `haarChartConst ^ K` times a box integral; root 897's ratio form bounds the cross ratio of
  the box integrals. The passage from the lattice pickup to a pickup of the head coordinates
  is the one inside the proof of root 903 (restated here word for word).

THE DOMAIN OF THE THEOREM. Every compact connected simple Lie group on its matrix carrier,
every doubled 4D torus `Nf = 2 Nc`, every centre block and number `n` of shells, the smallness
conditions on `r_sf`, `r_plaq`, `r_align` of root 897, every background, coarse field and
pair of exteriors with the collar conditions, every continuous nonnegative pickup reading the
centre block only.
-/

set_option autoImplicit false

namespace Aperanton.ConcentricBallChartEventFourPointRatio4D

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

noncomputable section

private lemma dite_pos_bcf {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_bcf {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

/-- **`BCF` (`concentricBlockBall_chartEvent_fourPoint`).** THE FOUR-POINT RATIO INEQUALITY OF
    THE BALL'S REGIONAL INTEGRALS ON THE CHART EVENT, AT TWO EXTERIORS WITH ROOT 897'S COLLAR
    CONDITIONS, FOR A NONNEGATIVE PICKUP OF THE CENTRE BLOCK, WITH THE CONSTANT `exp(2 Ω_n)`. -/
theorem concentricBlockBall_chartEvent_fourPoint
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
        Real.exp (2 * Ω_n) *
          (regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) Vc W_out₀ *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
              ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                fun _ ↦ (1 : ℝ)) Vc W_out₁) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hbox_thm⟩ :=
    concentricBlockAnnulus_boxProbExpect_fading_and_ratio L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ Vc Ψ_in
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hplaq_col halign_act hΨ_c hΨ_nn hΨ_loc
    Λ_ann D κ ℓ_c lam Ω_n
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  -- the box partitions are positive (root 852), before the reference field is named
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hc_pos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  have hN1_pos : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      0 < boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
    fun W ↦ by
      have hZ : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
          boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
        (hZbox_props W Vc).1
      exact (pos_iff_pos_of_mul_pos hZ).1 hc_pos
  -- the regional integrals on the chart event as box integrals (root 901)
  have hTΨ : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
          ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
            fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) Vc W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
          boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (fun x_Λ ↦
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                (embedRegChartVec L hNf Λ_ann x_Λ)) *
              Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
    fun W ↦ regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
      hr_lt_chart W Vc hΨ_c
  have hT1 : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
          ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
            fun _ ↦ (1 : ℝ)) Vc W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
          boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
    fun W ↦ by
      have h : regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦ (1 : ℝ) * Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
        regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
          hr_lt_chart W Vc (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
      have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦ (1 : ℝ) * Real.exp
            (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) =
          fun x_Λ ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ) := by
        funext x_Λ
        rw [one_mul]
      rw [hfun] at h
      exact h
  rw [hTΨ W_out₁, hT1 W_out₀, hTΨ W_out₀, hT1 W_out₁]
  let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)
  let G_in : (Fin (D (n + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_in (blockFibreGroupField L Nc Nf V_bg₀
      (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y))
  have hGin_c : Continuous G_in := by
    dsimp only [G_in]; unfold embedSingleShellVec
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_bcf he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_bcf he]; exact continuous_const
    exact hΨ_c.comp (hbf_c.comp (embedRegChartVec_laws L hNf _).1)
  have hΨ_eq_Gin : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ),
      Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) := fun W_out x_Λ ↦ by
    refine hΨ_loc fun ef hef_z0 ↦ ?_
    have hz0_ann : z₀ ∈ Λ_ann := by
      simp [Λ_ann, concentricBlockAnnulus4D, siteInfDist_self]
    have hz0_sh : z₀ ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) := by
      rw [annulusBlockShell_zero_n_eq_singleton]; exact Finset.mem_singleton_self z₀
    have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := hef_z0 ▸ hz0_ann
    have hef_sh : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) :=
      hef_z0 ▸ hz0_sh
    have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef = V_bg₀ ef := by
      dsimp only [V_bg₀]
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_bcf hnt, dite_pos_bcf hnt]; dsimp only
        rw [dite_pos_bcf hef_ann, dite_pos_bcf hef_ann]
      · rw [dite_neg_bcf hnt, dite_neg_bcf hnt]
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedSingleShellVec
      rw [dite_pos_bcf hnt, dite_pos_bcf hnt, hbg_ef,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
        coordBlockSlice_embedRegChartVec_in L hNf _ _ ⟨ef, hnt⟩ hef_sh]
      congr 3; funext r
      have hcp : ∀ (Λ' : Finset (Site4D Nc))
          (w : Fin (regBlockFibreDim L hNf Λ') → ℝ)
          (u : NonTreeIn4D Nc Nf hNf Λ') (s : Fin (blockFibreLieDim L)),
          coordBlockSlice w (regNonTreeIndexEquiv hNf Λ' u) s =
            w (annulusCoordPairEquiv4D L hNf Λ' (u, s)) := by
        intro Λ' w u s
        unfold annulusCoordPairEquiv4D regNonTreeIndexEquiv coordBlockSlice
        rfl
      rw [hcp, hcp]
      let hef_ann' : fineBlock4D hNf ef.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 1) := hef_ann
      let p_ann : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) ×
          Fin (blockFibreLieDim L) := (⟨⟨ef, hnt⟩, hef_ann'⟩, r)
      let p_sh : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) ×
          Fin (blockFibreLieDim L) := (⟨⟨ef, hnt⟩, hef_sh⟩, r)
      have he_eq : e (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
          Fin.castAdd (flatDim D n)
            (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh) := by
        dsimp only [e, annulusChartEquivFlatDim]
        have h1 : (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm
            (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
            p_ann :=
          (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm_apply_apply p_ann
        rw [Equiv.trans_apply, h1]
        dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, p_ann, p_sh]
        generalize hw_out_pf :
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 (n + 1)).2.symm ▸ hef_ann' = hout_pf
        change finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf
              (annulusBlockShell4D z₀ 0 (n + 1) (n + 1))).sumCongr _)
            (Equiv.sumProdDistrib _ _ _
              ((if h1 : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) then
                  Sum.inl ⟨⟨ef, hnt⟩, h1⟩
                else Sum.inr _), r))) = _
        rw [dite_pos_bcf hef_sh]
        rfl
      change x_Λ (annulusCoordPairEquiv4D L hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
        x_Λ (e.symm (Fin.castAdd (flatDim D n)
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh)))
      rw [← he_eq, e.symm_apply_apply]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_bcf hnt, dite_neg_bcf hnt, hbg_ef]
  -- root 897's ratio form, for the pickup of the head coordinates
  have hratio := (hbox_thm hNf z₀ n W_bg_Λ W_out₁ W_out₀ Vc
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act).2
    hGin_c (fun y _ ↦ hΨ_nn _)
  have hfn1 : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) :=
    funext (hΨ_eq_Gin W_out₁)
  have hfn0 : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) :=
    funext (hΨ_eq_Gin W_out₀)
  have hR : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ Vc)
        (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ))) ≤
      Real.exp (2 * Ω_n) *
        boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ))) := by
    rw [hfn1, hfn0]
    exact hratio
  unfold boxProbExpect at hR
  -- names for the four box integrals
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ)) *
        Real.exp
          (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ Vc x_Λ)) :=
    ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ)) *
        Real.exp
          (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc x_Λ)) :=
    ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, N₁ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp
        (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ Vc x_Λ)) :=
    ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp
        (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc x_Λ)) :=
    ⟨_, rfl⟩
  have hN₁_pos : 0 < N₁ := by
    rw [hN₁]
    exact hN1_pos W_out₁
  have hN₀_pos : 0 < N₀ := by
    rw [hN₀]
    exact hN1_pos W_out₀
  have hR' : A₁ / N₁ ≤ Real.exp (2 * Ω_n) * (A₀ / N₀) := by
    rw [hA₁, hA₀, hN₁, hN₀]
    exact hR
  obtain ⟨cK, hcK⟩ : ∃ cK : ℝ, cK = (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) := ⟨_, rfl⟩
  have hcK_pos : 0 < cK := by
    rw [hcK]
    exact hc_pos
  rw [← hA₁, ← hA₀, ← hN₁, ← hN₀, ← hcK]
  -- from the ratio of means to the cross product
  have h1 : A₁ ≤ Real.exp (2 * Ω_n) * (A₀ / N₀) * N₁ := (div_le_iff₀ hN₁_pos).mp hR'
  have h2 : A₁ * N₀ ≤ Real.exp (2 * Ω_n) * (A₀ / N₀) * N₁ * N₀ :=
    mul_le_mul_of_nonneg_right h1 hN₀_pos.le
  have h3 : Real.exp (2 * Ω_n) * (A₀ / N₀) * N₁ * N₀ = Real.exp (2 * Ω_n) * (A₀ * N₁) := by
    field_simp
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hcK_pos.le hcK_pos.le)
  calc cK * A₁ * (cK * N₀) = cK * cK * (A₁ * N₀) := by ring
    _ ≤ cK * cK * (Real.exp (2 * Ω_n) * (A₀ * N₁)) := h4
    _ = Real.exp (2 * Ω_n) * (cK * A₀ * (cK * N₁)) := by ring

end

end Aperanton.ConcentricBallChartEventFourPointRatio4D
