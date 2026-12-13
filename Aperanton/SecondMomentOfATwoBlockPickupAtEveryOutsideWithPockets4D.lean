/-
  Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
  The second moment of a pickup that reads the core ball of radius one, about one number, under
  the one-rung mean of every slice that holds a ball around it and at every outside: the square
  of its chart Lipschitz constant over the modulus of the chart density, plus the square of the
  response of its box mean between two clean exteriors, plus the pocket weight.
-/
import Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D

set_option linter.style.header false

/-!
# The second moment of a two-block pickup at every outside, with pockets

## What it binds

The one-rung integral `stepSetIntegral` and conditional mean `stepSetCondExpect` of a slice of
fine links at a fixed coarse field, the regional chart density `regStapledChartNegLogDensity`
with its midpoint convexity at a clean exterior (root 852,
`regStapledChartNegLogDensity_collar_midpoint_strong_convex`), the box mean `boxProbExpect` with
the sharp variance bound of a midpoint convex density (root 865,
`boxProbExpect_variance_le_of_midpoint_convex`), the fat-core coordinates of root 922 with its
response of a box mean at two exteriors
(`concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le`), the buffer integration of root
910 (`regTreeGaugeIntegral_bilinear_buffer`), the clean-ball cutoff `cleanBallGroupCutoff4D`
and the joint rough weight of root 1008
(`strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`).

## What it proves

* `SMP0` (`sum_comp_injective_le`, `boxProbExpect_sq_sub_const`). A sum of nonnegative terms
  along an injective map is at most the whole sum. The box mean of `(f − c)²` is the box
  variance of `f` plus the square of the distance of its box mean from `c`.
* `SMP1` (`concentricFatBall_cleanExterior_boxVariance_le`). THE BOX VARIANCE AT ONE CLEAN
  EXTERIOR: on the ball of radius `n + 1 + r_core`, at an exterior whose collar plaquettes are
  small and whose wires are aligned with the coarse field, a pickup of the fat core that is
  `L_G`-Lipschitz in the fat-core coordinates has box variance at most
  `L_G² / kappaStapledChart L a_ker β` under the regional chart density.
* `SMP2` (`concentricFatBall_stepSetIntegral_centredSq_le`). THE SECOND MOMENT ON THE CLEAN
  BALL: under the hypotheses of root 922's centred theorem there is a number `c`, `|c| ≤ BΨ`,
  such that at every fine configuration the one-rung integral of `(Φ − c)²` on the chart event
  with a clean buffer is at most `L_G² / κ + ε²` times the one-rung integral of that event,
  `ε = L_G chainSlopeConst κ ℓ_c lam n / κ`.
* `SMP3` (`concentricTwoBlockCore_buffered_stepSetCondExpect_centredSq_allVc`). The same for a
  pickup of the core ball of radius one, with the clean-ball cutoff `χ₀`, at every coarse field
  and for every slice that holds the ball's slice with its buffer:
  `stepSetCondExpect S ((Φ − c)² χ₀) ≤ L_G² / κ + ε₁²` at every outside.
* `SMP4` (`oneRung_twoBlockCore_secondMoment_all_outsides`). THE SECOND MOMENT AT EVERY
  OUTSIDE, WITH POCKETS: on every doubled torus, for a slice that holds the ball of radius
  `m + 1 + D₀ + 4`, a coarse field with small plaquettes four cells further, `β ≥ β_c`: there
  is a number `c`, `|c| ≤ BΨ`, with
  `stepSetCondExpect S ((Φ − c)²) ≤ L_G² / κ + ε₁² + (2 BΨ)² (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)`
  at EVERY outside.

## How it meets the other roots

Root 1051 holds the FIRST moment of a two-block pickup: its one-rung mean is pinned at every
outside, and the covariance with an observable off the slice is bounded with the supremum of
that observable. For two kernel forces the supremum is of the order of the sharpness
`a = a_ker β`, so the entries of the Hessian kernel of root 1050 came out of the order `a²`
(roots 1057, 1063, 1178). The modulus `kappaStapledChart L a_ker β` is at least
`(β / 8) min(1/364, a_ker/64)`, of the order of `a`, and a kernel force is `15 |a| ‖A‖`-Lipschitz
in the chart (root 1052): its second moment here is of the order `a`, and a covariance is at
most the geometric mean of two second moments. This is the statement that the variance of the
force of one coarse link under the fibre is of the order of the sharpness (Task B1 of the plan
of the seven statements, part (d1) of the rung tool). The count read from root 961 stays seven.

## Its strength

`SMP1` to `SMP3` hold with no hypothesis on the coupling beyond `0 ≤ β`. In `SMP2` to `SMP4`
the number `c` is the box mean of the pickup at one clean reference exterior; it is the same
at every outside. The term `ε₁²` is the square of the response of the box mean between two
clean exteriors: it falls with the cushion `m` through `chainSlopeConst`. The pocket term of
`SMP4` does not fall with the radius, as in root 1008's one-ball form.

## The domain of the theorems

`SMP0`: every finite index types and every box with `a < b`. `SMP1` to `SMP4`: every compact
connected simple Lie group, every doubled four-dimensional torus, the kernel's sharpness
`0 < a_ker ≤ 1 / (10¹⁷ d²)`, a continuous bounded pickup that is unchanged by the gauge moves
trivial on the coarse sites and Lipschitz in the fat-core chart coordinates.
-/

set_option autoImplicit false

namespace Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D

open private card_regCollar3_ball_le_oswp3 blockFibreLieDim_pos_oswp3
  from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

open private dite_pos_fccr dite_neg_fccr fatOuterPairToFlatEquiv_fccr
  annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr fatOuterPair_val_lt_coreBlockDim
  coalesceFatDim_head from Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

noncomputable section

/-! ## Section 0 (`SMP0`). Two elementary facts -/

/-- **`SMP0` (`sum_comp_injective_le`).** A sum of nonnegative terms along an injective map is
    at most the whole sum. -/
theorem sum_comp_injective_le {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ}
    (hf : Function.Injective f) (g : κ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ i, g (f i) ≤ ∑ k, g k := by
  classical
  calc ∑ i, g (f i) = ∑ k ∈ Finset.univ.map ⟨f, hf⟩, g k :=
        (Finset.sum_map Finset.univ ⟨f, hf⟩ g).symm
    _ ≤ ∑ k, g k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hg k

/-- **`SMP0` (`boxProbExpect_sq_sub_const`).** The box mean of `(f − c)²` is the box variance
    of `f` plus the square of the distance of the box mean of `f` from `c`. -/
theorem boxProbExpect_sq_sub_const {D : ℕ} {a b : ℝ} (hlt : a < b)
    {W f : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hf : Continuous f) (c : ℝ) :
    boxProbExpect D a b W (fun x ↦ (f x - c) ^ 2) =
      (boxProbExpect D a b W (fun x ↦ f x ^ 2) - (boxProbExpect D a b W f) ^ 2) +
        (boxProbExpect D a b W f - c) ^ 2 := by
  have hexp : (fun x : Fin D → ℝ ↦ (f x - c) ^ 2) =
      fun x ↦ (f x ^ 2 + (-2 * c) * f x) + c ^ 2 := by
    funext x
    ring
  rw [hexp,
    boxProbExpect_add (φ := fun x ↦ f x ^ 2 + (-2 * c) * f x) (ψ := fun _ ↦ c ^ 2) hW
      ((hf.pow 2).add (continuous_const.mul hf)) continuous_const,
    boxProbExpect_add (φ := fun x ↦ f x ^ 2) (ψ := fun x ↦ (-2 * c) * f x) hW (hf.pow 2)
      (continuous_const.mul hf),
    boxProbExpect_const_mul hW hf (-2 * c), boxProbExpect_const hlt hW (c ^ 2)]
  ring

/-! ## Section 1 (`SMP1`). The box variance of a fat-core pickup at one clean exterior -/

/-- **`SMP1` (`concentricFatBall_cleanExterior_boxVariance_le`).** THE BOX VARIANCE AT ONE
    CLEAN EXTERIOR. On the fat ball of radius `n + 1 + r_core`, at an exterior with small collar
    plaquettes and wires aligned with the coarse field, a pickup of the fat core that is
    `L_G`-Lipschitz in the fat-core coordinates has box variance at most `L_G² / κ` under the
    regional chart density, `κ = kappaStapledChart L a_ker β`. -/
theorem concentricFatBall_cleanExterior_boxVariance_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let M_tot := n + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D_fat := coalesceFatDim D n r_core
        let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
        let eqv := coalesceFatEquiv D n r_core
        ∀ {G_core : (Fin (D_fat (n + 1)) → ℝ) → ℝ} {L_G : ℝ},
          0 ≤ L_G →
          Continuous G_core →
          (∀ y y' : Fin (D_fat (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
            (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            |G_core y - G_core y'| ≤
              L_G * Real.sqrt (∑ j : Fin (D_fat (n + 1)), (y j - y' j) ^ 2)) →
          boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
              (fun x_Λ ↦
                G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) ^ 2) -
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
              (fun x_Λ ↦
                G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))) ^ 2 ≤
            L_G ^ 2 / kappaStapledChart L a_ker β := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n r_core a_ker β r_sf r_plaq r_align W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hplaq_col halign_act
    M_tot Λ_ann D D_fat e eqv G_core L_G hLG hG_c hG_lip
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  let ι : Fin (D_fat (n + 1)) → Fin (regBlockFibreDim L hNf Λ_ann) := fun j ↦
    e.symm (eqv (Fin.castAdd (flatDim D_fat n) j))
  have hι : Function.Injective ι := fun j j' h ↦
    Fin.castAdd_injective _ _ (eqv.injective (e.symm.injective h))
  have hhead : ∀ (x : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ) (j : Fin (D_fat (n + 1))),
      flatHead D_fat (n + 1) (fun idx ↦ x (e.symm (eqv idx))) j = x (ι j) := fun _ _ ↦ rfl
  have hf_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))) :=
    hG_c.comp ((continuous_flatHead D_fat (n + 1)).comp
      (continuous_pi fun idx ↦ continuous_apply (e.symm (eqv idx))))
  refine boxProbExpect_variance_le_of_midpoint_convex hlt hκ_pos hLG hW_c hf_c hW_sc ?_
  intro x y hx hy
  refine (hG_lip _ _ (fun j ↦ by rw [hhead]; exact hx _)
    (fun j ↦ by rw [hhead]; exact hy _)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hLG)
  simp_rw [hhead]
  exact sum_comp_injective_le hι (fun i ↦ (x i - y i) ^ 2) (fun i ↦ sq_nonneg _)

/-! ## Section 2 (`SMP2`). The second moment on the clean ball, fat-centre form -/

/-- **`SMP2` (`concentricFatBall_stepSetIntegral_centredSq_le`).** THE SECOND MOMENT ON THE
    CLEAN BALL. Under the hypotheses of root 922's centred theorem there is a number `c`,
    `|c| ≤ BΨ`, such that at every fine configuration the one-rung integral of `(Φ − c)²` on
    the chart event with the buffer in `K` is at most `L_G² / κ + ε²` times the one-rung
    integral of that event. The number `c` is the box mean of the pickup at one clean reference
    exterior (and `0` when `K` is empty). -/
theorem concentricFatBall_stepSetIntegral_centredSq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) → G)
        (Λ_buf Λ_rest : Finset (Site4D Nc))
        (K : Set (NonTreeIn4D Nc Nf hNf Λ_buf → G))
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) Λ_buf →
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
            (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core) ∪ Λ_buf) → G,
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ
                (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core))
                  Λ_buf b W))) p).1.1 - 1) ≤ 2 * r_plaq) →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core) ∪ Λ_buf) → G,
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ
                  (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core))
                    Λ_buf b W))) ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core) ∪ Λ_buf) Λ_rest →
        (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        let M_tot := n + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D_fat := coalesceFatDim D n r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε := L_G * chainSlopeConst κ ℓ_c lam n / κ
        let G₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        (∀ y y' : Fin (D_fat (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ n r_core y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ n r_core y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D_fat (n + 1)), (y j - y' j) ^ 2)) →
        ∃ c : ℝ, |c| ≤ BΨ ∧
          ∀ U : Link4D Nf → G,
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest))
                (fun U' ↦
                  (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
                      (fun U'' ↦ (Ψ_in (fun e ↦ carrierOnto L (U'' e)) - c) ^ 2) U' *
                    K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ))
                Vc U ≤
              (L_G ^ 2 / κ + ε ^ 2) *
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
  obtain ⟨r_A, hrA_pos, hrA_lt, hrA_100, hvar_thm⟩ :=
    concentricFatBall_cleanExterior_boxVariance_le L
  obtain ⟨r_B, hrB_pos, _, _, hfat_box⟩ :=
    concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le L
  refine ⟨min r_A r_B, lt_min hrA_pos hrB_pos, lt_of_le_of_lt (min_le_left _ _) hrA_lt,
    (min_le_left _ _).trans hrA_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n r_core a_ker β r_sf r_plaq r_align BΨ L_G
    W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hLG hΨ_bd hΨ_loc hdisj2 hΨ_inv
    M_tot Λ_ann D D_fat κ ℓ_c lam ε G₁ hΨ_lip
  have hrmA : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_A :=
    hrm_le.trans (min_le_left _ _)
  have hrmB : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_B :=
    hrm_le.trans (min_le_right _ _)
  have hlt : -r_sf < r_sf := by linarith
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrmA hrA_lt
  obtain ⟨hGreg_m, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hΦ_c : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      Continuous (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc) :=
    fun W ↦ (hZbox_props W Vc).2
  have hc_pos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
  let eqv := coalesceFatEquiv D n r_core
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
  let G_core : (Fin (D_fat (n + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_in (blockFibreGroupField L Nc Nf V_bg₀ (embedFatCoreVec L hNf z₀ n r_core y))
  have hGcore_c : Continuous G_core := by
    dsimp only [G_core]; unfold embedFatCoreVec
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_fccr he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_fccr he]; exact continuous_const
    have happ_c : Continuous (fun y : Fin (D_fat (n + 1)) → ℝ ↦
        fun i : Fin (regBlockFibreDim L hNf Λ_ann) ↦
          Fin.append y (0 : Fin (flatDim D_fat n) → ℝ) (eqv.symm (e i))) :=
      continuous_pi fun i ↦ (continuous_apply _).comp
        ((continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const))
    exact hΨ_c.comp (hbf_c.comp ((embedRegChartVec_laws L hNf Λ_ann).1.comp happ_c))
  have hΨ_eq_Gcore : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ),
      Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) :=
    fun W_out x_Λ ↦ by
      refine hΨ_loc fun ef hef_core ↦ ?_
      have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := by
        simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef =
          V_bg₀ ef := by
        dsimp only [V_bg₀]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
          rw [dite_pos_fccr hef_ann, dite_pos_fccr hef_ann]
        · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          embedFatCoreVec
        rw [dite_pos_fccr hnt, dite_pos_fccr hnt, hbg_ef,
          coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
          coordBlockSlice_embedRegChartVec_in L hNf Λ_ann _ ⟨ef, hnt⟩ hef_ann]
        congr 3; funext r
        let u_ann : NonTreeIn4D Nc Nf hNf Λ_ann := ⟨⟨ef, hnt⟩, hef_ann⟩
        change x_Λ (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
          Fin.append (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))
            (0 : Fin (flatDim D_fat n) → ℝ)
            (eqv.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))))
        have hu_out : fineBlock4D hNf ef.1 ∈ annulusOuterShells4D z₀ 0 M_tot M_tot :=
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 M_tot).2.symm ▸ hef_ann
        have he_def : e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
            fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 M_tot M_tot (⟨⟨ef, hnt⟩, hu_out⟩, r) :=
          annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr L hNf z₀ M_tot
            ef hnt hef_ann hu_out r
        have hval_lt : (eqv.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))).val <
            D_fat (n + 1) := by
          change (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))).val < D_fat (n + 1)
          dsimp only [D_fat]
          rw [he_def, coalesceFatDim_head]
          exact fatOuterPair_val_lt_coreBlockDim L hNf z₀ M_tot (n + 1) r_core
            ⟨⟨ef, hnt⟩, hu_out⟩ r le_rfl (by dsimp [M_tot]; omega)
        set idx0 := eqv.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))
        have hidx_eq : idx0 = Fin.castAdd (flatDim D_fat n) ⟨idx0.val, hval_lt⟩ := Fin.ext rfl
        rw [hidx_eq, Fin.append_left]
        change _ = x_Λ (e.symm (eqv (Fin.castAdd (flatDim D_fat n) ⟨idx0.val, hval_lt⟩)))
        rw [← hidx_eq, eqv.apply_symm_apply, e.symm_apply_apply]
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_neg_fccr hnt, dite_neg_fccr hnt, hbg_ef]
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hκ_pos : 0 < κ := by
    have hc : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hk : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hbc : 0 ≤ (β / 8) * sharpNonTreeCoercivityConst a_ker :=
      mul_nonneg (by linarith) hc.le
    change 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hε_nn : 0 ≤ ε :=
    div_nonneg (mul_nonneg hLG (chainSlopeConst_nonneg hκ_pos hℓ_nn hlam_nn n)) hκ_pos.le
  have hMc_nn : 0 ≤ L_G ^ 2 / κ + ε ^ 2 :=
    add_nonneg (div_nonneg (sq_nonneg _) hκ_pos.le) (sq_nonneg _)
  have hhead_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))) :=
    hGcore_c.comp ((continuous_flatHead D_fat (n + 1)).comp
      (continuous_pi fun idx ↦ continuous_apply (e.symm (eqv idx))))
  have hGc_bd : ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ,
      |G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))| ≤ BΨ :=
    fun x_Λ ↦ by
      rw [← hΨ_eq_Gcore (fun _ ↦ 1) x_Λ]
      exact hΨ_bd _
  let mW : (NonTreeOut4D Nc Nf hNf Λ_ann → G) → ℝ := fun W ↦
    boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc)
      (fun x_Λ ↦ G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))))
  have hmW_bd : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G, |mW W| ≤ BΨ := fun W ↦ by
    have hup := boxProbExpect_mono hlt (hΦ_c W) hhead_c (continuous_const (y := BΨ))
      (fun x _ ↦ (le_abs_self _).trans (hGc_bd x))
    have hlo := boxProbExpect_mono hlt (hΦ_c W) (continuous_const (y := -BΨ)) hhead_c
      (fun x _ ↦ (neg_le_neg (hGc_bd x)).trans (neg_abs_le _))
    rw [boxProbExpect_const hlt (hΦ_c W)] at hup hlo
    exact abs_le.mpr ⟨hlo, hup⟩
  rcases Set.eq_empty_or_nonempty K with hKe | ⟨b₀, hb₀⟩
  · -- no clean buffer value: both integrands vanish
    refine ⟨0, by rw [abs_zero]; exact hB0, fun U ↦ ?_⟩
    have hz1 : (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
            (fun U'' ↦ (Ψ_in (fun ef ↦ carrierOnto L (U'' ef)) - 0) ^ 2) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) =
        fun _ ↦ (0 : ℝ) := by
      funext U'
      simp only [hKe, Set.indicator_empty, mul_zero, zero_mul]
    have hz2 : G₁ = fun _ ↦ (0 : ℝ) := by
      funext U'
      dsimp only [G₁]
      simp only [hKe, Set.indicator_empty, mul_zero, zero_mul]
    have h0 : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) (fun _ ↦ (0 : ℝ)) Vc U = 0 := by
      rw [stepSetIntegral_const, mul_zero]
    rw [hz1, hz2, h0, mul_zero]
  · -- a clean buffer value: the number `c` is the box mean at its exterior
    let W_ref : NonTreeOut4D Nc Nf hNf Λ_ann → G :=
      regGlueOut hNf Λ_ann Λ_buf b₀ (fun _ ↦ 1)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = mW W_ref := ⟨_, rfl⟩
    have hc_bd : |c| ≤ BΨ := by rw [hc]; exact hmW_bd W_ref
    refine ⟨c, hc_bd, fun U ↦ ?_⟩
    let fsq : (Link4D Nf → G) → ℝ :=
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun U' ↦ (Ψ_in (fun ef ↦ carrierOnto L (U' ef)) - c) ^ 2)
    let fM : (Link4D Nf → G) → ℝ :=
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
        (fun _ ↦ L_G ^ 2 / κ + ε ^ 2)
    let f1 : (Link4D Nf → G) → ℝ :=
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
    have hT1 : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦ Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
      fun W ↦ by
        have h := regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ
          hrsf_pos hr_lt_chart W Vc (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
        have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦ (1 : ℝ) * Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) =
            fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ) := by
          funext x_Λ; rw [one_mul]
        rwa [hfun] at h
    have hTM : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fM Vc W =
          (L_G ^ 2 / κ + ε ^ 2) *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc W :=
      fun W ↦ by
        have h : regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fM Vc W =
            (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
                Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
              boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (fun x_Λ ↦ (L_G ^ 2 / κ + ε ^ 2) * Real.exp
                  (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc
                    x_Λ)) :=
          regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
            hr_lt_chart W Vc (Ψ := fun _ ↦ L_G ^ 2 / κ + ε ^ 2) continuous_const
        rw [h, hT1 W, boxIterIntegral_const_mul_left (regBlockFibreDim L hNf Λ_ann) (-r_sf)
          r_sf (L_G ^ 2 / κ + ε ^ 2)
          (f := fun x_Λ ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ))
          (Real.continuous_exp.comp (hΦ_c W).neg)]
        ring
    have hTsq : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fsq Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦
                (G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) - c) ^ 2 *
                  Real.exp
                    (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc
                      x_Λ)) :=
      fun W ↦ by
        have h : regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fsq Vc W =
            (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
                Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
              boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (fun x_Λ ↦
                  (Ψ_in (blockFibreGroupField L Nc Nf
                    (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                    (embedRegChartVec L hNf Λ_ann x_Λ)) - c) ^ 2 *
                    Real.exp
                      (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc
                        x_Λ)) :=
          regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
            hr_lt_chart W Vc (Ψ := fun U_H ↦ (Ψ_in U_H - c) ^ 2)
            ((hΨ_c.sub continuous_const).pow 2)
        have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
              (Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                (embedRegChartVec L hNf Λ_ann x_Λ)) - c) ^ 2 *
                Real.exp
                  (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc
                    x_Λ)) =
            fun x_Λ ↦
              (G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) - c) ^ 2 *
                Real.exp
                  (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc
                    x_Λ) := by
          funext x_Λ; rw [hΨ_eq_Gcore W x_Λ]
        rw [h, hfun]
    have hT1_pos : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        0 < regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc W :=
      fun W ↦ by
        rw [hT1 W]
        exact mul_pos hc_pos (boxPartition_pos hlt (hΦ_c W))
    -- the inequality at one clean exterior
    have hball_sq : ∀ b ∈ K, ∀ V : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fsq Vc
            (regGlueOut hNf Λ_ann Λ_buf b V) ≤
          (L_G ^ 2 / κ + ε ^ 2) *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
              (regGlueOut hNf Λ_ann Λ_buf b V) := by
      intro b hb V
      obtain ⟨W, hW⟩ : ∃ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
          W = regGlueOut hNf Λ_ann Λ_buf b V := ⟨_, rfl⟩
      rw [← hW]
      have hpl : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ_ann →
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
            (patchNonTree hNf Λ_ann W_bg_Λ W)) p).1.1 - 1) ≤ 2 * r_plaq := by
        rw [hW]; exact hK_plaq b hb V
      have hal : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ_ann, ∀ η ∈ faceOffsets4D ℓ.2,
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
              (patchNonTree hNf Λ_ann W_bg_Λ W)) ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤
              2 * r_align := by
        rw [hW]; exact hK_align b hb V
      have hv : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc)
            (fun x_Λ ↦
              G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) ^ 2) -
          mW W ^ 2 ≤ L_G ^ 2 / κ :=
        hvar_thm hNf z₀ n r_core W_bg_Λ W Vc ha_pos ha_max hβ hrsf_pos hrplaq hralign hrmA
          hr_cap hpl hal hLG hGcore_c hΨ_lip
      have hm : |mW W - c| ≤ ε := by
        rw [hc]
        exact hfat_box hNf z₀ n r_core W_bg_Λ W W_ref Vc Vc (fun _ _ ↦ rfl)
          ha_pos ha_max hβ hrsf_pos hrplaq hralign hrmB hr_cap hcollar_cap
          (fun W_out hWo p hp ↦ by
            rcases hWo with h | h
            · rw [h]; exact hpl p hp
            · rw [Set.mem_singleton_iff.mp h]; exact hK_plaq b₀ hb₀ (fun _ ↦ 1) p hp)
          (fun ℓ hℓ η hη σ ↦
            ⟨hal ℓ hℓ η hη σ, hK_align b₀ hb₀ (fun _ ↦ 1) ℓ hℓ η hη σ⟩)
          hLG hGcore_c hΨ_lip
      have hEsq : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc)
          (fun x_Λ ↦
            (G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) - c) ^ 2) ≤
          L_G ^ 2 / κ + ε ^ 2 := by
        rw [boxProbExpect_sq_sub_const hlt (hΦ_c W) hhead_c c]
        have h2 : (mW W - c) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs (mW W - c)]
          exact pow_le_pow_left₀ (abs_nonneg _) hm 2
        exact add_le_add hv h2
      unfold boxProbExpect at hEsq
      have hnum := (div_le_iff₀ (boxPartition_pos hlt (hΦ_c W))).mp hEsq
      rw [hTsq W, hT1 W]
      exact (mul_le_mul_of_nonneg_left hnum hc_pos.le).trans_eq (by ring)
    -- the integration over the buffer and over the rest
    have hΨU_c : Continuous (fun U' : Link4D Nf → G ↦
        Ψ_in (fun ef ↦ carrierOnto L (U' ef))) :=
      hΨ_c.comp (continuous_pi fun ef ↦ (continuous_carrierOnto L).comp (continuous_apply ef))
    have hfsq_m : Measurable fsq :=
      ((hΨU_c.sub continuous_const).pow 2).measurable.indicator hGreg_m
    have hfM_m : Measurable fM := measurable_const.indicator hGreg_m
    have hf1_m : Measurable f1 := measurable_const.indicator hGreg_m
    have hκ_m : Measurable (fun U : Link4D Nf → G ↦
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
      (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
    have hind_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
        ∀ U : Link4D Nf → G,
        |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h U| ≤ B :=
      fun h B hB hh U ↦ by
        by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
        · rw [Set.indicator_of_mem hU]; exact hh U
        · rw [Set.indicator_of_notMem hU, abs_zero]; exact hB
    have hsq_pt : ∀ U' : Link4D Nf → G,
        (Ψ_in (fun ef ↦ carrierOnto L (U' ef)) - c) ^ 2 ≤ (2 * BΨ) ^ 2 := fun U' ↦ by
      have h1 : |Ψ_in (fun ef ↦ carrierOnto L (U' ef)) - c| ≤ 2 * BΨ :=
        (abs_sub _ _).trans (by linarith [hΨ_bd (fun ef ↦ carrierOnto L (U' ef)), hc_bd])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hfsq_b : ∀ U, |fsq U| ≤ (2 * BΨ) ^ 2 := hind_b _ _ (sq_nonneg _)
      (fun U' ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_pt U')
    have hfM_b : ∀ U, |fM U| ≤ L_G ^ 2 / κ + ε ^ 2 := hind_b _ _ hMc_nn
      (fun _ ↦ le_of_eq (abs_of_nonneg hMc_nn))
    have hf1_b : ∀ U, |f1 U| ≤ 1 := hind_b _ 1 zero_le_one (fun _ ↦ le_of_eq abs_one)
    have hκ_b : ∀ U : Link4D Nf → G,
        |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1 := fun U ↦ by
      by_cases hU : bufferValuesOf hNf Λ_buf U ∈ K
      · rw [Set.indicator_of_mem hU, abs_one]
      · rw [Set.indicator_of_notMem hU, abs_zero]; exact zero_le_one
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
    have hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G),
        0 < K.indicator (fun _ ↦ (1 : ℝ)) b → 0 < K.indicator (fun _ ↦ (1 : ℝ)) b' →
        ∀ (V V' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fsq Vc
              (regGlueOut hNf Λ_ann Λ_buf b V) *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
              (regGlueOut hNf Λ_ann Λ_buf b' V') ≤
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fM Vc
              (regGlueOut hNf Λ_ann Λ_buf b' V') *
            regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
              (regGlueOut hNf Λ_ann Λ_buf b V) := by
      intro b b' hb _ V V'
      rw [hTM]
      have h3 := mul_le_mul_of_nonneg_right (hball_sq b (hmemK b hb) V)
        (hT1_pos (regGlueOut hNf Λ_ann Λ_buf b' V')).le
      exact h3.trans_eq (by ring)
    have hA : ∀ W W' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G,
        regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
              (fun U ↦ fsq U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
              Vc W *
            regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
              Vc W' ≤
          regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
              (fun U ↦ fM U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
              Vc W' *
            regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
              Vc W :=
      fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf Λ_ann Λ_buf hdisj hs_c
        (a_ker * β) β hfsq_m hf1_m hfM_m hf1_m hκ_m hfsq_b hf1_b hfM_b hf1_b hκ_b
        (K.indicator (fun _ ↦ (1 : ℝ))) hκ0 hκ_eq Vc hfour W W'
    have hprod_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
        ∀ U : Link4D Nf → G,
        |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ B :=
      fun h B hB hh U ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hh U) (hκ_b U) (abs_nonneg _) hB).trans_eq (mul_one B)
    have hBstep : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ fsq U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W' ≤
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ fM U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β
              (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
                (1 : ℝ)) Vc W :=
      fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf (Λ_ann ∪ Λ_buf) Λ_rest hdisj2 hs_c
        (a_ker * β) β (κh := fun _ ↦ (1 : ℝ)) (hfsq_m.mul hκ_m) (hf1_m.mul hκ_m)
        (hfM_m.mul hκ_m) (hf1_m.mul hκ_m) measurable_const
        (hprod_b fsq _ (sq_nonneg _) hfsq_b) (hprod_b f1 1 zero_le_one hf1_b)
        (hprod_b fM _ hMc_nn hfM_b) (hprod_b f1 1 zero_le_one hf1_b)
        (Bκ := 1) (fun _ ↦ le_of_eq abs_one) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
        (fun _ _ _ ↦ rfl) Vc
        (fun b b' _ _ V V' ↦ hA (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b V)
          (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b' V')) W W'
    have htg : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
        treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U :=
      (treeGaugeFixedNonTree_props G hNf).2.1
    have hmem : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
        (gaugeTransform4D g U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf ↔
          U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf) := fun g hg U ↦ by
      unfold regNonTreeChartEvent4D; simp only [Set.mem_ofPred_eq, htg g hg U]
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
      fun g hg U ↦ by unfold bufferValuesOf; rw [htg g hg U]
    let Fsq : (Link4D Nf → G) → ℝ := fun U ↦
      fsq U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
    let FM : (Link4D Nf → G) → ℝ := fun U ↦
      fM U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
    have hFsq_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G, Fsq (gaugeTransform4D g U) = Fsq U := fun g hg U ↦ by
      dsimp only [Fsq, fsq]
      rw [hind g hg _ (fun U' ↦ congrArg (fun t ↦ (t - c) ^ 2) (hΨ_inv g hg U')) U,
        hbv g hg U]
    have hFM_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G, FM (gaugeTransform4D g U) = FM U := fun g hg U ↦ by
      dsimp only [FM, fM]; rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
    have hG₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G, G₁ (gaugeTransform4D g U) = G₁ U := fun g hg U ↦ by
      dsimp only [G₁]; rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
    have hFM_eq : FM = fun U ↦ (L_G ^ 2 / κ + ε ^ 2) * G₁ U := by
      funext U
      dsimp only [FM, fM, G₁]
      by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
    suffices hfin : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) Fsq Vc U ≤
        (L_G ^ 2 / κ + ε ^ 2) *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U from hfin
    have hI : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) Fsq Vc U *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U ≤
        (L_G ^ 2 / κ + ε ^ 2) *
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
      have hFMI : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) FM Vc U =
          (L_G ^ 2 / κ + ε ^ 2) *
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
        rw [hFM_eq, stepSetIntegral_const_mul]
      rw [← hFMI,
        stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
          hs_c hs_conj (a_ker * β) β hFsq_inv Vc U,
        stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
          hs_c hs_conj (a_ker * β) β hG₁_inv Vc U,
        stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
          hs_c hs_conj (a_ker * β) β hFM_inv Vc U]
      exact hBstep _ _
    have hFsq_m : Measurable Fsq := (hfsq_m.mul hκ_m).mul measurable_const
    have hG₁_m : Measurable G₁ := (hf1_m.mul hκ_m).mul measurable_const
    have h3_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
        ∀ U : Link4D Nf → G,
        |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)| ≤ B :=
      fun h B hB hh U ↦ by rw [mul_one]; exact hprod_b h B hB hh U
    have hFsq_b : ∀ U, |Fsq U| ≤ (2 * BΨ) ^ 2 := h3_b fsq _ (sq_nonneg _) hfsq_b
    have hG₁_b : ∀ U, |G₁ U| ≤ 1 := h3_b f1 1 zero_le_one hf1_b
    have hG₁_nn : ∀ U' : Link4D Nf → G, 0 ≤ G₁ U' := fun U' ↦ by
      dsimp only [G₁]
      exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U')
        (hκ0 _)) zero_le_one
    have hg_nn : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
      have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β
        (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) measurable_const hG₁_m
        (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hG₁_b hG₁_nn Vc U
      rwa [stepSetIntegral_const, mul_zero] at h0
    rcases hg_nn.eq_or_lt with h0 | hpos
    · have hle := stepSetIntegral_mono G hs_c (a_ker * β) β
        (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) hFsq_m
        (hG₁_m.const_mul ((2 * BΨ) ^ 2)) hFsq_b
        (B₂ := (2 * BΨ) ^ 2 * 1) (fun U' ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hG₁_b U') (sq_nonneg _))
        (fun U' ↦ by
          dsimp only [Fsq, fsq, G₁]
          have hk := hκ0 (bufferValuesOf hNf Λ_buf U')
          by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
            have h := mul_le_mul_of_nonneg_right (hsq_pt U') hk
            calc (Ψ_in (fun ef ↦ carrierOnto L (U' ef)) - c) ^ 2 *
                    K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * 1
                = (Ψ_in (fun ef ↦ carrierOnto L (U' ef)) - c) ^ 2 *
                    K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') := by ring
              _ ≤ (2 * BΨ) ^ 2 *
                    K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') := h
              _ = (2 * BΨ) ^ 2 *
                    (1 * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * 1) := by
                  ring
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]
            simp) Vc U
      rw [stepSetIntegral_const_mul, ← h0, mul_zero] at hle
      rw [← h0, mul_zero]
      exact hle
    · exact le_of_mul_le_mul_right hI hpos

/-! ## Section 3 (`SMP3`). The second moment on the clean ball of a two-block pickup -/

/-- **`SMP3` (`concentricTwoBlockCore_buffered_stepSetCondExpect_centredSq_allVc`).** The
    second moment, about one number `c`, of a pickup that reads the core ball of radius one,
    against the clean-ball cutoff, at every coarse field and every superset slice: on the ball
    of radius `m + 2` with the cushion `m`, at most `L_G² / κ + ε₁²` at every outside. -/
theorem concentricTwoBlockCore_buffered_stepSetCondExpect_centredSq_allVc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))) e →
          S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam m / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
        (∀ y y' : Fin (coalesceFatDim D m 1 (m + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (coalesceFatDim D m 1 (m + 1)), (y j - y' j) ^ 2)) →
        ∃ c : ℝ, |c| ≤ BΨ ∧
          ∀ U : Link4D Nf → G,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c) ^ 2 * χ₀ U') Vc U ≤
              L_G ^ 2 / κ + ε₁ ^ 2 := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hccb2⟩ :=
    concentricFatBall_stepSetIntegral_centredSq_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ m a_ker β r_sf r_plaq r_align BΨ L_G Vc Ψ_in S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
    B₀ W_bg D κ ℓ_c lam ε₁ χ₀ hΨ_lip
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  let Λ_buf := regTwoBlockBuffer4D Nc B₀
  let K := regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
  let S₁ := regNonTreeLinkSet hNf (B₀ ∪ Λ_buf)
  let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hκ_pos_nn : 0 < κ := by
    have hc : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hk : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hbc : 0 ≤ (β / 8) * sharpNonTreeCoercivityConst a_ker :=
      mul_nonneg (by linarith) hc.le
    change 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hM_nn : 0 ≤ L_G ^ 2 / κ + ε₁ ^ 2 :=
    add_nonneg (div_nonneg (sq_nonneg _) hκ_pos_nn.le) (sq_nonneg _)
  obtain ⟨_, _, _, _, _, hκ_clean⟩ :=
    regBufferCleanCutoff4D_props L hNf B₀ W_bg Vc r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ (m + 1) Vc
    hrsf_pos hr_lt_chart r_plaq r_align
  have hK_m := measurableSet_regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
  have hpos_of_mem : ∀ b ∈ K,
      0 < regBufferCleanCutoff4D L hNf B₀ W_bg Vc r_plaq r_align b := fun b hb ↦ by
    unfold regBufferCleanCutoff4D; rw [Set.indicator_of_mem hb]; exact zero_lt_one
  obtain ⟨c, hc_bd, hc_main⟩ := hccb2 hNf z₀ m 1 W_bg Λ_buf (∅ : Finset (Site4D Nc)) K Vc Ψ_in
    (disjoint_regTwoBlockBuffer4D Nc B₀) hK_m
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    (fun b hb W p hp ↦ (hκ_clean b (hpos_of_mem b hb) W).1 p hp)
    (fun b hb W ℓ hℓ η hη σ ↦ (hκ_clean b (hpos_of_mem b hb) W).2 ℓ hℓ η hη σ)
    hΨ_c hLG hΨ_bd (fun {U₁ U₂} h ↦ hΨ_loc h)
    (Finset.disjoint_empty_right (B₀ ∪ Λ_buf)) hΨ_inv hΨ_lip
  rw [Finset.union_empty] at hc_main
  refine ⟨c, hc_bd, fun U ↦ ?_⟩
  have hFsq_eq : (fun U' : Link4D Nf → G ↦
      (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun V ↦ (Φ V - c) ^ 2) U' *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) =
      fun U' ↦ (Φ U' - c) ^ 2 * χ₀ U' := by
    funext U'
    have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
    rw [hbuf]
    dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
      K, B₀, W_bg, Λ_buf]
    by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
  have hG₁_eq : (fun U' : Link4D Nf → G ↦
      (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) = χ₀ := by
    funext U'
    have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
    rw [hbuf]
    dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
      K, B₀, W_bg, Λ_buf]
    ring
  have hmain' : ∀ V : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
          (fun U' ↦ (Φ U' - c) ^ 2 * χ₀ U') Vc V ≤
        (L_G ^ 2 / κ + ε₁ ^ 2) *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            χ₀ Vc V := fun V ↦ by
    rw [← hFsq_eq, ← hG₁_eq]
    exact hc_main V
  have hsq_pt : ∀ U' : Link4D Nf → G, (Φ U' - c) ^ 2 ≤ (2 * BΨ) ^ 2 := fun U' ↦ by
    have h1 : |Φ U' - c| ≤ 2 * BΨ :=
      (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc_bd])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hg_m : Measurable (fun U' : Link4D Nf → G ↦ (Φ U' - c) ^ 2 * χ₀ U') :=
    ((hΦ_c.sub continuous_const).pow 2).measurable.mul hχ₀_m
  have hg_b : ∀ U' : Link4D Nf → G, |(Φ U' - c) ^ 2 * χ₀ U'| ≤ (2 * BΨ) ^ 2 := fun U' ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hχ₀_r U').1]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hχ₀_r U').2).trans (hsq_pt U')
  have hχ₀_b : ∀ U' : Link4D Nf → G, |χ₀ U'| ≤ 1 := fun U' ↦ by
    rw [abs_of_nonneg (hχ₀_r U').1]; exact (hχ₀_r U').2
  have hS₁_pt : ∀ U_var : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
          (fun U' ↦ (Φ U' - c) ^ 2 * χ₀ U') Vc U_var ≤ L_G ^ 2 / κ + ε₁ ^ 2 := fun U_var ↦ by
    have hP_pos := stepSetPartition_pos G hs_c (a_ker * β) β S₁ Vc U_var
    have hgu_le_Pu : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          S₁ χ₀ Vc U_var ≤
        stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
          Vc U_var := by
      rw [stepSetPartition_eq_stepSetIntegral]
      exact stepSetIntegral_mono G hs_c (a_ker * β) β S₁ hχ₀_m measurable_const
        hχ₀_b (B₂ := 1) (fun _ ↦ le_of_eq abs_one) (fun U' ↦ (hχ₀_r U').2) Vc U_var
    rw [stepSetCondExpect_eq_div, div_le_iff₀ hP_pos]
    exact (hmain' U_var).trans (mul_le_mul_of_nonneg_left hgu_le_Pu hM_nn)
  change stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
    (fun U' ↦ (Φ U' - c) ^ 2 * χ₀ U') Vc U ≤ L_G ^ 2 / κ + ε₁ ^ 2
  rw [← stepSetCondExpect_tower G hs_c (a_ker * β) β S₁ S hS_sub hg_m hg_b Vc U]
  have h := stepSetCondExpect_mono G hs_c (a_ker * β) β S
    (measurable_stepSetCondExpect G hs_c (a_ker * β) β S₁ hg_m Vc)
    (measurable_const (a := L_G ^ 2 / κ + ε₁ ^ 2))
    (abs_stepSetCondExpect_le G hs_c (a_ker * β) β S₁ hg_m hg_b Vc)
    (B₂ := L_G ^ 2 / κ + ε₁ ^ 2) (fun _ ↦ le_of_eq (abs_of_nonneg hM_nn)) hS₁_pt Vc U
  rwa [stepSetCondExpect_const G hs_c (a_ker * β) β S _ Vc U] at h

/-! ## Section 4 (`SMP4`). The second moment at every outside, with pockets -/

private lemma choose_twoBlock_secondMoment_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker) :
    ∃ (r_sf r_plaq r_align : ℝ),
      0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      0 < r_plaq ∧ 0 < r_align ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ) {β BΨ L_G : ℝ}
        (Vc : Link4D Nc → G) (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → Continuous Ψ_in → 0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))) e → S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam m / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
        (∀ y y' : Fin (coalesceFatDim D m 1 (m + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (coalesceFatDim D m 1 (m + 1)), (y j - y' j) ^ 2)) →
        ∃ c : ℝ, |c| ≤ BΨ ∧
          ∀ U : Link4D Nf → G,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c) ^ 2 * χ₀ U') Vc U ≤
              L_G ^ 2 / κ + ε₁ ^ 2) := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricTwoBlockCore_buffered_stepSetCondExpect_centredSq_allVc L
  have hm_pos : 0 < (blockFibreLieDim L : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos_oswp3 L)
  have hsm_pos : 0 < Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hcc_pos : 0 < cleanCollarPathRadius L := by
    let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
      (Classical.choose (exists_ball_subset_exp_lieTangent (carrierRange L)
        (isClosed_carrierRange L)) / 2)
    have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
    have hr_b := cleanCollarChartRadius_pos L
    have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent (carrierRange L)
      (isClosed_carrierRange L))).1
    have hgp : 0 < g_rad := lt_min (by positivity) (by positivity)
    rw [hdef]; positivity
  let cap_sc : ℝ := sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ))
  have hcap_pos : 0 < cap_sc := div_pos hc_a_pos (by positivity)
  let r_m_0 : ℝ := min r_1
    (min (1 / 100) (min (cap_sc / 8) (cleanCollarPathRadius L / 30)))
  have hrm0_pos : 0 < r_m_0 := lt_min hr1_pos
    (lt_min (by norm_num) (lt_min (div_pos hcap_pos (by norm_num))
      (div_pos hcc_pos (by norm_num))))
  let r_sf : ℝ := r_m_0 / Real.sqrt (blockFibreLieDim L : ℝ)
  have hrsf_pos : 0 < r_sf := div_pos hrm0_pos hsm_pos
  have hrm_eq : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf = r_m_0 :=
    mul_div_cancel₀ r_m_0 hsm_pos.ne'
  let r_plaq : ℝ := cap_sc / 4
  have hrplaq_pos : 0 < r_plaq := div_pos hcap_pos (by norm_num)
  let r_align : ℝ := min (cap_sc / 4) (cleanCollarPathRadius L / 4)
  have hralign_pos : 0 < r_align := lt_min (div_pos hcap_pos (by norm_num))
    (div_pos hcc_pos (by norm_num))
  have hrm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 := by
    rw [hrm_eq]; exact min_le_left _ _
  have hrm100 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 := by
    rw [hrm_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm1 hr1_lt
  have hr_cap : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤ cap_sc := by
    have h1 : r_m_0 ≤ cap_sc / 8 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 : r_align ≤ cap_sc / 4 := min_le_left _ _
    rw [mul_assoc, hrm_eq]; dsimp only [r_plaq]; linarith only [h1, h2, hcap_pos]
  have hcol_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L := by
    have h1 : r_m_0 ≤ cleanCollarPathRadius L / 30 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : r_align ≤ cleanCollarPathRadius L / 4 := min_le_right _ _
    rw [mul_assoc, hrm_eq]; linarith only [h1, h2]
  refine ⟨r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos, ?_⟩
  intro Nc Nf _ _ hNf z₀ m β BΨ L_G Vc Ψ_in S _ ha_max hβ hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
    _ _ _ _ _ _ _ _ hΨ_lip
  exact hball_thm hNf z₀ m Vc Ψ_in S ha_pos ha_max hβ hrsf_pos hrplaq_pos.le hralign_pos.le
    hrm1 hr_cap hcol_cap hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub hΨ_lip

/-- **`SMP4` (`oneRung_twoBlockCore_secondMoment_all_outsides`).** THE SECOND MOMENT OF A
    TWO-BLOCK PICKUP AT EVERY OUTSIDE, WITH POCKETS. On every doubled torus, for a slice that
    holds the ball of radius `m + 1 + D₀ + 4`, a coarse field with small plaquettes four cells
    further and `β ≥ β_c`: there is a number `c`, `|c| ≤ BΨ`, such that the one-rung mean of
    `(Φ − c)²` is at most `L_G² / κ + ε₁² + (2 BΨ)² (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)` at
    EVERY outside. -/
theorem oneRung_twoBlockCore_secondMoment_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hLG : 0 ≤ L_G)
        (_hΨ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' :
            Fin (coalesceFatDim (annulusShellDim4D L hNf z₀ 0 (m + 1 + 1)) m 1 (m + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2)),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        ∃ c : ℝ, |c| ≤ BΨ ∧
          ∀ U : Link4D Nf → G,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ (Φ U' - c) ^ 2) Vc U ≤
              L_G ^ 2 / κ + ε₁ ^ 2 +
                (2 * BΨ) ^ 2 * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
                  Real.exp (-(c_gain * β / 4))) := by
  obtain ⟨r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos, hball_w⟩ :=
    choose_twoBlock_secondMoment_radii L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ
    Ψ_in BΨ L_G hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip D_0 κ ℓ_c lam₀ ε₁ Φ
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  let B₀ := concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1)
  have hS_buf : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S e := fun e he ↦ by
    refine hS_ball e he.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rcases Finset.mem_union.mp he.2 with hB | hbuf
    · have hd := (Finset.mem_filter.mp hB).2.2; omega
    · obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hbuf
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hcol2
      have hzy := (Finset.mem_filter.mp hy).2.2
      rw [siteInfDist_symm _ y] at hwy
      exact (siteInfDist_triangle z₀ y _).trans (by omega)
  have hS₀ : ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 B₀) → S e :=
    fun e hnt he ↦ by
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp he
      obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
      have hzx := (Finset.mem_filter.mp hx).2.2
      rw [siteInfDist_symm _ y] at hwy
      rw [siteInfDist_symm y x] at hyx
      have h1 := siteInfDist_triangle z₀ x (fineBlock4D hNf e.1)
      have h2 := siteInfDist_triangle x y (fineBlock4D hNf e.1)
      have hd : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ (m + 1) + (D₀ + 4) := by omega
      exact hS_ball e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  have hVc₀ : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3 B₀) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc ↦ by
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hPc
    obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
    have hzx := (Finset.mem_filter.mp hx).2.2
    rw [siteInfDist_symm _ y] at hwy
    rw [siteInfDist_symm y x] at hyx
    have h1 := siteInfDist_triangle z₀ x P_c.1
    have h2 := siteInfDist_triangle x y P_c.1
    have hd : siteInfDist z₀ P_c.1 ≤ (m + 1) + (D₀ + 4) + 4 := by omega
    exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  obtain ⟨c, hc_bd, hclean_S⟩ := hball_w hNf z₀ m Vc Ψ_in S ha_max hβ_nn
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_buf hΨ_lip
  refine ⟨c, hc_bd, fun U ↦ ?_⟩
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ (m + 1) Vc
    hrsf_pos hrm_lt r_plaq r_align
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  let idx₀ : ℕ → ℕ := fun j ↦ (j + 1) * (D₀ + 2)
  have hg₀ := card_regCollar3_ball_le_oswp3 z₀ (m + 1)
  have hrough_at : ∀ U₀ : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
        (fun U' ↦ 1 - χ₀ U') Vc U₀ ≤
        ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := fun U₀ ↦ by
    obtain ⟨q₀, _, h2q₀, _, hj0⟩ := hjrw hNf z₀ (m + 1) (idx := idx₀) (by dsimp [idx₀]; omega)
      (fun j ↦ by dsimp [idx₀]; nlinarith) 0 hg₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      S hS₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      Vc hTc_nn hTc_le hVc₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hβ U₀
    have h0 := hj0 0 (le_refl 0)
    have hrw : (fun U' ↦ (1 - χ₀ U') * roughRangeProd
        (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ (m + 1) (idx₀ i) Vc r_sf r_plaq r_align)
          0 0 U') =
        fun U' ↦ 1 - χ₀ U' := by
      funext U'; unfold roughRangeProd; rw [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [hrw, pow_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left h2q₀ (by positivity))
  have hsq_pt : ∀ U' : Link4D Nf → G, (Φ U' - c) ^ 2 ≤ (2 * BΨ) ^ 2 := fun U' ↦ by
    have h1 : |Φ U' - c| ≤ 2 * BΨ :=
      (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc_bd])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  let f_cl : (Link4D Nf → G) → ℝ := fun U' ↦ (Φ U' - c) ^ 2 * χ₀ U'
  let f_ro : (Link4D Nf → G) → ℝ := fun U' ↦ (2 * BΨ) ^ 2 * (1 - χ₀ U')
  have hsq_m : Measurable (fun U' : Link4D Nf → G ↦ (Φ U' - c) ^ 2) :=
    ((hΦ_c.sub continuous_const).pow 2).measurable
  have hfcl_m : Measurable f_cl := hsq_m.mul hχ₀_m
  have hfro_m : Measurable f_ro := (measurable_const.sub hχ₀_m).const_mul _
  have hfcl_b : ∀ U' : Link4D Nf → G, |f_cl U'| ≤ (2 * BΨ) ^ 2 := fun U' ↦ by
    dsimp only [f_cl]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hχ₀_r U').1]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hχ₀_r U').2).trans (hsq_pt U')
  have hfro_b : ∀ U' : Link4D Nf → G, |f_ro U'| ≤ (2 * BΨ) ^ 2 := fun U' ↦ by
    dsimp only [f_ro]
    have h2 : 0 ≤ 1 - χ₀ U' := sub_nonneg.mpr (hχ₀_r U').2
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg h2]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self 1 (hχ₀_r U').1)
  have hpt : ∀ U' : Link4D Nf → G, (Φ U' - c) ^ 2 ≤ f_cl U' + f_ro U' := fun U' ↦ by
    dsimp only [f_cl, f_ro]
    have h2 : 0 ≤ 1 - χ₀ U' := sub_nonneg.mpr (hχ₀_r U').2
    have h3 := mul_le_mul_of_nonneg_right (hsq_pt U') h2
    calc (Φ U' - c) ^ 2
        = (Φ U' - c) ^ 2 * χ₀ U' + (Φ U' - c) ^ 2 * (1 - χ₀ U') := by ring
      _ ≤ (Φ U' - c) ^ 2 * χ₀ U' + (2 * BΨ) ^ 2 * (1 - χ₀ U') := by linarith
  have hsum_m : Measurable (fun U' : Link4D Nf → G ↦ f_cl U' + f_ro U') :=
    hfcl_m.add hfro_m
  have h1 := stepSetCondExpect_mono G hs_c (a_ker * β) β S hsq_m hsum_m
    (B₁ := (2 * BΨ) ^ 2) (fun U' ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_pt U')
    (B₂ := (2 * BΨ) ^ 2 + (2 * BΨ) ^ 2)
    (fun U' ↦ (abs_add_le _ _).trans (add_le_add (hfcl_b U') (hfro_b U'))) hpt Vc U
  rw [stepSetCondExpect_add G hs_c (a_ker * β) β S hfcl_m hfro_m hfcl_b hfro_b Vc U] at h1
  have h2 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
        f_ro Vc U =
      (2 * BΨ) ^ 2 *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ 1 - χ₀ U') Vc U :=
    stepSetCondExpect_const_mul G L.carrier.wilsonPlaq (a_ker * β) β S _ _ Vc U
  have h3 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
      f_cl Vc U ≤ L_G ^ 2 / κ + ε₁ ^ 2 := hclean_S U
  have h4 : (2 * BΨ) ^ 2 *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ 1 - χ₀ U') Vc U ≤
      (2 * BΨ) ^ 2 * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) :=
    mul_le_mul_of_nonneg_left (hrough_at U) (sq_nonneg _)
  rw [h2] at h1
  linarith

end

end Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
