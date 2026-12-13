/-
  Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
  On the ball of the lattice at a clean exterior, the box covariance of a pickup that reads the
  core ball with a pickup that reads a block of outer shells is at most the product of their
  two chart Lipschitz constants over the modulus of the chart density, times the factor by which
  the chain of shells contracts through the shells between the two.
-/
import Aperanton.OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D
import Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D

set_option linter.style.header false

/-!
# The box covariance of a core pickup and an outer pickup on the clean ball

## What it binds

The chart of the concentric ball `concentricBlockAnnulus4D z₀ 0 M` of the doubled lattice with
its relabelling onto the flat box of the shells (`annulusChartEquivFlatDim`), the chart density
of the ball at a clean exterior (`regStapledChartNegLogDensity`, midpoint convex with the
modulus `kappaStapledChart`), the shells' chain (`annulusInnerPot`, `annulusLayerCoupling`,
`annulusOuterPot`) with its cross-Lipschitz constant `annulusCleanCrossConst`, the fat core of
`FatCentreCoalescingAndRecursiveRoughTailContraction4D` (`embedFatCoreVec`), and the decay of
the covariance of a core pickup and a pickup of an outer block of layers of
`CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D`.

## What it proves

* `flatSplitOutVec_flatOuter_of_val_ge`: a flat vector rebuilt from its outermost layer agrees
  with the vector on the last coordinates.
* `annulusChartEquivFlatDim_val_ge_of_outerShell`: WHERE THE OUTER SHELLS SIT IN THE FLAT BOX.
  A chart coordinate of a fine link whose block lies in the `j + 1` outermost shells of the
  ball is one of the last `flatDim D j` coordinates of the flat box.
* `embedOuterBlockVec`: a chart vector of the block of the `j + 1` outermost shells, extended
  by zero to a chart vector of the whole lattice.
* `concentricFatBall_boxCov_core_outerBlock_le`: THE DECAY OF THE BOX COVARIANCE ON THE CLEAN
  BALL. On the ball of radius `j + (n + 1) + 1 + r_core` around `z₀`, at an exterior whose
  collar plaquettes are small and whose wires are aligned with the coarse field: for a
  continuous pickup `Ψ_F` that reads the fine links of the core ball of radius `r_core` and is
  `L_G`-Lipschitz in the fat-core chart coordinates, and a continuous pickup `Ψ_G` that reads
  the fine links of the `j + 1` outermost shells and is `L_H`-Lipschitz in the chart
  coordinates of that block, the covariance of the two under the chart density of the ball is
  at most `(L_G ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ`.

## How it meets the other roots

Root 1193 proves the decay on a flat chain of layers. Root 922 ties a pickup of the core ball to
the head of the flat vector of the ball's chart (the coordinates of the core's links are the
first coordinates of the flat box). Here the mirror statement is proved for the outer shells
(their coordinates are the last ones), the pickup of the outer block is tied to the outermost
layer of the chain with the block, and the flat theorem is read on the chart density of the
ball. Root 1051's decay of the covariance of a two-block pickup pairs a bound of the conditional
mean in the supremum norm with the supremum of the other pickup; here both pickups are inside
one chart, and the bound is of the order of the product of the two Lipschitz constants over the
modulus.

## Its strength

The statement is at one exterior of the ball that is clean in the sense of roots 909 and 922,
under the chart density of the ball. It says nothing about the exteriors that are not clean and
nothing about the dependence of the two box means on the exterior. The factor
`chainSlopeConst κ ℓ_c 1 n` counts the `n + 1` shells strictly between the outer block and the
core.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `0 < β`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`, the radii `r_sf`, `r_plaq`, `r_align` under the caps of root 922.
-/

set_option autoImplicit false

namespace Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D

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
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D

open private dite_pos_fccr dite_neg_fccr ite_pos_fccr fatOuterPairToFlatEquiv_fccr
  annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr fatOuterPair_val_lt_coreBlockDim
  coalesceFatDim_head annulusOuterShells4D_succ_fccr fatUnionSplitEquiv_fccr
  annulusComponents_continuous_fccr flatDim_coalesceFatDim_le
  from Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

open private fin_append_val_ge_oscm flatDim_in_add_zero_oscm
  continuous_flatSplitOutVec_pair_oscm from
  Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

noncomputable section

/-! ## Section 0 (`OBC0`). A flat vector rebuilt from its outermost layer -/

/-- **`OBC0` (`flatSplitOutVec_flatOuter_of_val_ge`).** A flat vector rebuilt from any inner
    layers and its own outermost layer agrees with the vector on the last `D' 0`
    coordinates. -/
theorem flatSplitOutVec_flatOuter_of_val_ge (D' : ℕ → ℕ) (m : ℕ)
    (w : Fin (flatDim (fun k ↦ D' (k + 1)) m) → ℝ) (z : Fin (flatDim D' (m + 1)) → ℝ)
    (idx : Fin (flatDim D' (m + 1))) (h : flatDim D' (m + 1) ≤ idx.val + D' 0) :
    flatSplitOutVec D' m w (flatOuter D' (m + 1) z) idx = z idx := by
  have hdim := flatDim_in_add_zero_oscm D' m
  have hge : flatDim (fun k ↦ D' (k + 1)) m ≤ ((flatSplitOutEquiv D' m).symm idx).val := by
    change flatDim (fun k ↦ D' (k + 1)) m ≤ idx.val
    omega
  unfold flatSplitOutVec
  rw [fin_append_val_ge_oscm w (flatOuter D' (m + 1) z) ((flatSplitOutEquiv D' m).symm idx) hge]
  exact flatOuter_apply_of_val D' (m + 1) z _ idx (by
    change idx.val = flatDim D' (m + 1) - D' 0 + (idx.val - flatDim (fun k ↦ D' (k + 1)) m)
    omega)

/-! ## Section 1 (`OBC1`). Where the outer shells sit in the flat box of a ball -/

private lemma fatOuterPair_val_ge_obc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (m j : ℕ) :
    ∀ (r : ℕ)
      (u : NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ 0 m (j + r)))
      (s : Fin (blockFibreLieDim L)),
      j + r ≤ m →
      m ≤ siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + j →
      flatDim (annulusShellDim4D L hNf z₀ 0 m) (j + r) ≤
        (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m (j + r) (u, s)).val +
          flatDim (annulusShellDim4D L hNf z₀ 0 m) j
  | 0, _, _, _, _ => Nat.le_add_left _ _
  | r + 1, u, s, hjm, hdist => by
      have hjm' : j + r + 1 ≤ m := hjm
      have hsh_iff : fineBlock4D hNf u.1.1.1 ∈ annulusBlockShell4D z₀ 0 m (j + r + 1) ↔
          siteInfDist z₀ (fineBlock4D hNf u.1.1.1) = m - (j + r + 1) := by
        unfold annulusBlockShell4D
        rw [ite_pos_fccr hjm']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add]
      have htop : fineBlock4D hNf u.1.1.1 ∉ annulusBlockShell4D z₀ 0 m (j + r + 1) := by
        rw [hsh_iff]; omega
      change flatDim (annulusShellDim4D L hNf z₀ 0 m) (j + r + 1) ≤
        (finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 m (j + r + 1))).sumCongr
            (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m (j + r)))
            (Equiv.sumProdDistrib _ _ _
              (fatUnionSplitEquiv_fccr hNf
                (annulusOuterShells4D_succ_fccr z₀ 0 m (j + r)).1
                (annulusOuterShells4D_succ_fccr z₀ 0 m (j + r)).2 u, s)))).val +
          flatDim (annulusShellDim4D L hNf z₀ 0 m) j
      unfold fatUnionSplitEquiv_fccr
      dsimp only [Equiv.coe_fn_mk]
      rw [dite_neg_fccr htop]
      have hu_rest : fineBlock4D hNf u.1.1.1 ∈ annulusOuterShells4D z₀ 0 m (j + r) := by
        have hm : fineBlock4D hNf u.1.1.1 ∈
            annulusBlockShell4D z₀ 0 m (j + r + 1) ∪ annulusOuterShells4D z₀ 0 m (j + r) :=
          (annulusOuterShells4D_succ_fccr z₀ 0 m (j + r)).1 ▸ u.2
        exact (Finset.mem_union.mp hm).resolve_left htop
      have hih := fatOuterPair_val_ge_obc L hNf z₀ m j r ⟨u.1, hu_rest⟩ s (by omega) hdist
      change flatDim (annulusShellDim4D L hNf z₀ 0 m) (j + r + 1) ≤
        annulusShellDim4D L hNf z₀ 0 m (j + r + 1) +
          (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m (j + r) (⟨u.1, hu_rest⟩, s)).val +
          flatDim (annulusShellDim4D L hNf z₀ 0 m) j
      have hsucc : flatDim (annulusShellDim4D L hNf z₀ 0 m) (j + r + 1) =
          annulusShellDim4D L hNf z₀ 0 m (j + r + 1) +
            flatDim (annulusShellDim4D L hNf z₀ 0 m) (j + r) := rfl
      omega

/-- **`OBC1` (`annulusChartEquivFlatDim_val_ge_of_outerShell`).** WHERE THE OUTER SHELLS SIT IN
    THE FLAT BOX. A chart coordinate of a fine link whose block lies in the `j + 1` outermost
    shells of the ball of radius `M_tot` is one of the last `flatDim D j` coordinates of the
    flat box of the ball. -/
theorem annulusChartEquivFlatDim_val_ge_of_outerShell
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (M_tot j : ℕ) (hj : j ≤ M_tot)
    (ef : Link4D Nf) (hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hef_ann : fineBlock4D hNf ef.1 ∈ concentricBlockAnnulus4D z₀ 0 M_tot)
    (hdist : M_tot ≤ siteInfDist z₀ (fineBlock4D hNf ef.1) + j)
    (s : Fin (blockFibreLieDim L)) :
    flatDim (annulusShellDim4D L hNf z₀ 0 M_tot) M_tot ≤
      (annulusChartEquivFlatDim L hNf z₀ 0 M_tot
        (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 M_tot)
          (⟨⟨ef, hnt⟩, hef_ann⟩, s))).val +
        flatDim (annulusShellDim4D L hNf z₀ 0 M_tot) j := by
  have hu_out : fineBlock4D hNf ef.1 ∈ annulusOuterShells4D z₀ 0 M_tot M_tot :=
    (concentricBlockAnnulus_biUnion_disjoint z₀ 0 M_tot).2.symm ▸ hef_ann
  rw [annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr L hNf z₀ M_tot ef hnt hef_ann
    hu_out s]
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, M_tot = j + r' := ⟨M_tot - j, by omega⟩
  subst hr'
  exact fatOuterPair_val_ge_obc L hNf z₀ (j + r') j r' ⟨⟨ef, hnt⟩, hu_out⟩ s le_rfl hdist

/-! ## Section 2 (`OBC2`). The chart vector of an outer block -/

/-- **`OBC2` (`embedOuterBlockVec`).** A chart vector `x_out` of the block of the `j + 1`
    outermost shells of the ball of radius `j + (n + 1) + 1 + r_core`, extended by zero to a
    chart vector of the whole lattice. -/
def embedOuterBlockVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (j n r_core : ℕ)
    (x_out : Fin (flatDim (coalesceFatDim
      (annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + r_core)) (j + (n + 1)) r_core) j) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  let M_tot := j + (n + 1) + 1 + r_core
  let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
  let D := annulusShellDim4D L hNf z₀ 0 M_tot
  let D₁ := coalesceFatDim D (j + (n + 1)) r_core
  let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
  let eF := coalesceFatEquiv D (j + (n + 1)) r_core
  let eO := outerBlockEquiv D₁ j (n + 2)
  embedRegChartVec L hNf Λ_ann
    (fun i ↦ flatSplitOutVec (outerBlockDim D₁ j) (n + 1)
      (0 : Fin (flatDim (fun k ↦ outerBlockDim D₁ j (k + 1)) (n + 1)) → ℝ) x_out
      (eO.symm (eF.symm (e i))))

/-! ## Section 3 (`OBC3`). The decay of the box covariance on the clean ball -/

private lemma abs_sub_mul_le_of_eq_obc (X Y Z X' Y' Z' C : ℝ) (h1 : X = X') (h2 : Y = Y')
    (h3 : Z = Z') (hC : |X - Y * Z| ≤ C) : |X' - Y' * Z'| ≤ C := by
  rw [← h1, ← h2, ← h3]
  exact hC

/-- **`OBC3` (`concentricFatBall_boxCov_core_outerBlock_le`).** THE DECAY OF THE BOX COVARIANCE
    ON THE CLEAN BALL. On the ball of radius `j + (n + 1) + 1 + r_core` around `z₀`, at an
    exterior whose collar plaquettes are small and whose wires are aligned with the coarse
    field: the covariance, under the chart density of the ball, of a pickup `Ψ_F` that reads
    the core ball of radius `r_core` with a pickup `Ψ_G` that reads the `j + 1` outermost
    shells is at most `(L_G ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ`, `L_G` and `L_H` the
    Lipschitz constants of the two pickups in their chart coordinates. -/
theorem concentricFatBall_boxCov_core_outerBlock_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (j n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align L_G L_H : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) → G)
        (V : Link4D Nc → G)
        (Ψ_F Ψ_G : (Link4D Nf → carrierRange L) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈
            regCollarBlocks Nc 1
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc
            (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_F → Continuous Ψ_G → 0 ≤ L_G → 0 ≤ L_H →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψ_F U₁ = Ψ_F U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + r_core ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + r_core →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂) →
        let M_tot := j + (n + 1) + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D₁ := coalesceFatDim D (j + (n + 1)) r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
        (∀ y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_F (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y)) -
              Ψ_F (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y'))| ≤
            L_G * Real.sqrt (∑ i, (y i - y' i) ^ 2)) →
        (∀ x x' : Fin (flatDim D₁ j) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n r_core x)) -
              Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n r_core x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
              (fun x_Λ ↦
                Ψ_F (blockFibreGroupField L Nc Nf
                    (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
                    (embedRegChartVec L hNf Λ_ann x_Λ)) *
                  Ψ_G (blockFibreGroupField L Nc Nf
                    (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
                    (embedRegChartVec L hNf Λ_ann x_Λ))) -
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
                (fun x_Λ ↦
                  Ψ_F (blockFibreGroupField L Nc Nf
                    (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
                    (embedRegChartVec L hNf Λ_ann x_Λ))) *
              boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
                (fun x_Λ ↦
                  Ψ_G (blockFibreGroupField L Nc Nf
                    (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
                    (embedRegChartVec L hNf Λ_ann x_Λ)))| ≤
          (L_G * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ j n r_core a_ker β r_sf r_plaq r_align L_G L_H W_bg_Λ W_out V
    Ψ_F Ψ_G
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    hΨF_c hΨG_c hLG hLH hΨF_loc hΨG_loc
    M_tot Λ_ann D D₁ κ ℓ_c V_bg₀ hΨF_lip hΨG_lip
  let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
  let J := annulusInnerPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out V
  let A := annulusLayerCoupling L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ V
  let B := annulusOuterPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out V
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ.le
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out V
    ha_pos ha_max hβ.le hrsf_pos.le hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  obtain ⟨hB_c, hJ_c, hA_c⟩ := annulusComponents_continuous_fccr L hNf z₀ 0 M_tot
    (a_ker * β) β W_bg_Λ W_out V hW_c
  have hflat : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B) 0 M_tot J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out V z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D M_tot), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1
    linarith
  have hX : ∀ k < j + (n + 1) + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ i, (y' i - y i) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 M_tot
      ha_nn hβ.le hralign W_bg_Λ V (by omega) (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap
      y y' hy hy' x x' hx hx'
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rw [h2]; unfold coarseLinkMaxShellDist at hmx
            simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
          rw [dite_pos_fccr hm_e, dite_pos_fccr hm_e]
        · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]) hη σ
    rw [hhol_eq]
    exact halign_act ℓ hact_mem η hη σ
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  let eF := coalesceFatEquiv D (j + (n + 1)) r_core
  let eO := outerBlockEquiv D₁ j (n + 2)
  let toFlat₂ : (Fin (regBlockFibreDim L hNf Λ_ann) → ℝ) →
      Fin (flatDim (outerBlockDim D₁ j) (n + 2)) → ℝ :=
    fun x_Λ i ↦ x_Λ (e.symm (eF (eO i)))
  let G_core : (Fin (D₁ (j + (n + 1) + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_F (blockFibreGroupField L Nc Nf V_bg₀ (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y))
  let H_out : (Fin (flatDim D₁ j) → ℝ) → ℝ := fun x ↦
    Ψ_G (blockFibreGroupField L Nc Nf V_bg₀ (embedOuterBlockVec L hNf z₀ j n r_core x))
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
  have hGcore_c : Continuous G_core := by
    dsimp only [G_core]; unfold embedFatCoreVec
    have happ_c : Continuous (fun y : Fin (D₁ (j + (n + 1) + 1)) → ℝ ↦
        fun i : Fin (regBlockFibreDim L hNf Λ_ann) ↦
          Fin.append y (0 : Fin (flatDim D₁ (j + (n + 1))) → ℝ) (eF.symm (e i))) :=
      continuous_pi fun i ↦ (continuous_apply _).comp
        ((continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const))
    exact hΨF_c.comp (hbf_c.comp ((embedRegChartVec_laws L hNf Λ_ann).1.comp happ_c))
  have hHout_c : Continuous H_out := by
    dsimp only [H_out]; unfold embedOuterBlockVec
    have hsplit_c : Continuous (fun x : Fin (flatDim D₁ j) → ℝ ↦
        flatSplitOutVec (outerBlockDim D₁ j) (n + 1)
          (0 : Fin (flatDim (fun k ↦ outerBlockDim D₁ j (k + 1)) (n + 1)) → ℝ) x) :=
      (continuous_flatSplitOutVec_pair_oscm (outerBlockDim D₁ j) (n + 1)).comp
        (continuous_id.prodMk continuous_const)
    have happ_c : Continuous (fun x : Fin (flatDim D₁ j) → ℝ ↦
        fun i : Fin (regBlockFibreDim L hNf Λ_ann) ↦
          flatSplitOutVec (outerBlockDim D₁ j) (n + 1)
            (0 : Fin (flatDim (fun k ↦ outerBlockDim D₁ j (k + 1)) (n + 1)) → ℝ) x
            (eO.symm (eF.symm (e i)))) :=
      continuous_pi fun i ↦ (continuous_apply (eO.symm (eF.symm (e i)))).comp hsplit_c
    exact hΨG_c.comp (hbf_c.comp ((embedRegChartVec_laws L hNf Λ_ann).1.comp happ_c))
  -- the two pickups read on the chart of the ball
  have hbg : ∀ ef : Link4D Nf, fineBlock4D hNf ef.1 ∈ Λ_ann →
      nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef = V_bg₀ ef := by
    intro ef hef_ann
    dsimp only [V_bg₀]
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
      rw [dite_pos_fccr hef_ann, dite_pos_fccr hef_ann]
    · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]
  have hF_rep : ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ,
      Ψ_F (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_core (flatHead (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ)) := fun x_Λ ↦ by
    have hcore : Ψ_F (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_core (flatHead D₁ (j + (n + 1) + 1) (fun idx ↦ x_Λ (e.symm (eF idx)))) := by
      refine hΨF_loc fun ef hef_core ↦ ?_
      have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := by
        simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hbg_ef := hbg ef hef_ann
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          embedFatCoreVec
        rw [dite_pos_fccr hnt, dite_pos_fccr hnt, hbg_ef,
          coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
          coordBlockSlice_embedRegChartVec_in L hNf Λ_ann _ ⟨ef, hnt⟩ hef_ann]
        congr 3; funext r
        let u_ann : NonTreeIn4D Nc Nf hNf Λ_ann := ⟨⟨ef, hnt⟩, hef_ann⟩
        change x_Λ (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
          Fin.append (flatHead D₁ (j + (n + 1) + 1) (fun idx ↦ x_Λ (e.symm (eF idx))))
            (0 : Fin (flatDim D₁ (j + (n + 1))) → ℝ)
            (eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))))
        have hu_out : fineBlock4D hNf ef.1 ∈ annulusOuterShells4D z₀ 0 M_tot M_tot :=
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 M_tot).2.symm ▸ hef_ann
        have he_def : e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
            fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 M_tot M_tot (⟨⟨ef, hnt⟩, hu_out⟩, r) :=
          annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr L hNf z₀ M_tot
            ef hnt hef_ann hu_out r
        have hval_lt : (eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))).val <
            D₁ (j + (n + 1) + 1) := by
          change (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))).val <
            D₁ (j + (n + 1) + 1)
          dsimp only [D₁]
          rw [he_def, coalesceFatDim_head]
          exact fatOuterPair_val_lt_coreBlockDim L hNf z₀ M_tot (j + (n + 1) + 1) r_core
            ⟨⟨ef, hnt⟩, hu_out⟩ r le_rfl (by dsimp [M_tot]; omega)
        set idx0 := eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))
        have hidx_eq : idx0 = Fin.castAdd (flatDim D₁ (j + (n + 1))) ⟨idx0.val, hval_lt⟩ :=
          Fin.ext rfl
        rw [hidx_eq, Fin.append_left]
        change _ =
          x_Λ (e.symm (eF (Fin.castAdd (flatDim D₁ (j + (n + 1))) ⟨idx0.val, hval_lt⟩)))
        rw [← hidx_eq, eF.apply_symm_apply, e.symm_apply_apply]
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_neg_fccr hnt, dite_neg_fccr hnt, hbg_ef]
    have h2 : (fun i ↦ toFlat₂ x_Λ ((outerBlockEquiv D₁ j (n + 1 + 1)).symm i)) =
        fun idx ↦ x_Λ (e.symm (eF idx)) :=
      funext fun i ↦ congrArg (fun k ↦ x_Λ (e.symm (eF k))) (eO.apply_symm_apply i)
    have h1 := flatHead_outerBlock D₁ j (n + 1) (toFlat₂ x_Λ)
    exact hcore.trans (congrArg G_core
      ((congrArg (flatHead D₁ (j + (n + 1 + 1))) h2).symm.trans h1))
  have hG_rep : ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ,
      Ψ_G (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        H_out (flatOuter (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ)) := fun x_Λ ↦ by
    refine hΨG_loc fun ef hef_far hef_in ↦ ?_
    have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := by
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hbg_ef := hbg ef hef_ann
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedOuterBlockVec
      rw [dite_pos_fccr hnt, dite_pos_fccr hnt, hbg_ef,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_ann _ ⟨ef, hnt⟩ hef_ann]
      congr 3; funext r
      let u_ann : NonTreeIn4D Nc Nf hNf Λ_ann := ⟨⟨ef, hnt⟩, hef_ann⟩
      change x_Λ (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
        flatSplitOutVec (outerBlockDim D₁ j) (n + 1)
          (0 : Fin (flatDim (fun k ↦ outerBlockDim D₁ j (k + 1)) (n + 1)) → ℝ)
          (flatOuter (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ))
          (eO.symm (eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))))
      have hge : flatDim D M_tot ≤
          (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))).val + flatDim D j :=
        annulusChartEquivFlatDim_val_ge_of_outerShell L hNf z₀ M_tot j
          (by change j ≤ j + (n + 1) + 1 + r_core; omega) ef hnt hef_ann hef_far r
      have hdim : flatDim (outerBlockDim D₁ j) (n + 1 + 1) = flatDim D M_tot :=
        Fin.equiv_iff_eq.mp ⟨eO.trans eF⟩
      have hD0 : flatDim D₁ j = flatDim D j :=
        flatDim_coalesceFatDim_le D (j + (n + 1)) r_core (by omega)
      rw [flatSplitOutVec_flatOuter_of_val_ge (outerBlockDim D₁ j) (n + 1) _ (toFlat₂ x_Λ) _
        (by
          change flatDim (outerBlockDim D₁ j) (n + 1 + 1) ≤
            (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))).val + flatDim D₁ j
          omega)]
      change x_Λ (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
        x_Λ (e.symm (eF (eO (eO.symm
          (eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))))))))
      rw [eO.apply_symm_apply, eF.apply_symm_apply, e.symm_apply_apply]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_fccr hnt, dite_neg_fccr hnt, hbg_ef]
  -- the decay on the flat box of the shells
  have hflat_cov := abs_boxCov_fatCore_outerBlock_le (D := D) (A := A) (B := fun _ ↦ B)
    (t := 0) hlt hκ_pos hℓ_nn hLG hLH j n r_core hB_c hA_c hX hJ_c hflat hGcore_c hΨF_lip
    hHout_c hΨG_lip
  -- the passage from the chart of the ball to the flat box
  have htr : ∀ {ψ : (Fin (flatDim (outerBlockDim D₁ j) (n + 2)) → ℝ) → ℝ}, Continuous ψ →
      boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
          (fun x_Λ ↦ ψ (toFlat₂ x_Λ)) =
        boxProbExpect (flatDim D M_tot) (-r_sf) r_sf
          (fun z ↦ J (flatHead D M_tot z) + flatLayeredDensity D A (fun _ ↦ B) M_tot 0 z)
          (fun z ↦ ψ (fun i ↦ z (eF (eO i)))) := by
    intro ψ hψ
    have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        ψ (toFlat₂ x_Λ)) :=
      hψ.comp (continuous_pi fun i ↦ continuous_apply (e.symm (eF (eO i))))
    have hrw := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 M_tot hrsf_pos
      (a_ker * β) β W_bg_Λ W_out V hW_c hφ_c
    have hcomp : (fun z : Fin (flatDim D M_tot) → ℝ ↦
          (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦ ψ (toFlat₂ x_Λ))
            (fun i ↦ z (e i))) =
        fun z ↦ ψ (fun i ↦ z (eF (eO i))) := by
      funext z
      change ψ (fun i ↦ z (e (e.symm (eF (eO i))))) = ψ (fun i ↦ z (eF (eO i)))
      congr 1
      funext i
      rw [e.apply_symm_apply]
    exact hrw.trans (congrArg (boxProbExpect (flatDim D M_tot) (-r_sf) r_sf
      (fun z ↦ J (flatHead D M_tot z) + flatLayeredDensity D A (fun _ ↦ B) M_tot 0 z)) hcomp)
  have hGc2 : Continuous fun z₂ : Fin (flatDim (outerBlockDim D₁ j) (n + 2)) → ℝ ↦
      G_core (flatHead (outerBlockDim D₁ j) (n + 2) z₂) :=
    hGcore_c.comp (continuous_flatHead (outerBlockDim D₁ j) (n + 2))
  have hHc2 : Continuous fun z₂ : Fin (flatDim (outerBlockDim D₁ j) (n + 2)) → ℝ ↦
      H_out (flatOuter (outerBlockDim D₁ j) (n + 2) z₂) :=
    hHout_c.comp (continuous_flatOuter (outerBlockDim D₁ j) (n + 2))
  have e1 := htr (hGc2.mul hHc2)
  have e2 := htr hGc2
  have e3 := htr hHc2
  have hFfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_F (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_core (flatHead (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ)) :=
    funext hF_rep
  have hGfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_G (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ H_out (flatOuter (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ)) :=
    funext hG_rep
  have hFGfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_F (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)) *
          Ψ_G (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_core (flatHead (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ)) *
        H_out (flatOuter (outerBlockDim D₁ j) (n + 2) (toFlat₂ x_Λ)) :=
    funext fun x_Λ ↦ by rw [hF_rep x_Λ, hG_rep x_Λ]
  have n1 := (congrArg (boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)) hFGfun).trans e1
  have n2 := (congrArg (boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)) hFfun).trans e2
  have n3 := (congrArg (boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)) hGfun).trans e3
  exact abs_sub_mul_le_of_eq_obc _ _ _ _ _ _ _ n1.symm n2.symm n3.symm hflat_cov

end

end Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
