/-
  Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
  The kernel force of a coarse link (the link action of the pairing with a matrix, at the unit
  coarse link) as a pickup of the two blocks of its link: bounded, continuous, local to the two
  blocks, unchanged by the gauge moves trivial on the coarse sites, and Lipschitz in the
  fat-core chart coordinates with an explicit constant; hence the decay of its covariances.
-/
import Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
import Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
import Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

set_option linter.style.header false

/-!
# The kernel force of a coarse link is a two-block pickup

## What it binds

The link action `stapledLinkAct` of the stapled kernel at the function `trPair L A` (the real
part of the trace against a matrix `A`; at `A = X` a tangent vector it is the kernel force of
roots 1048 and 1050), the chart field `blockFibreGroupField` on a region's chart vector, the
fat-core embedding of root 922, the shield and the covariance decay of root 1051.

## What it proves

* `KFP0` (`chartField_link_frobNorm_sub_le`). In the chart of a region, every link of the
  chart field moves by at most `3/2` times the Euclidean distance of the two chart vectors
  (the link-wise bound inside root 921's plaquette lemma, as a statement of its own).
* `KFP1` (`frobNorm_unitary_mul`, `frobNorm_mul_unitary`, `frobNorm_range_mul_sub_le`,
  `frobNorm_range_inv_sub_inv`, `frobNorm_condStepHol_sub_le`, `frobNorm_fwdTransPath_sub_le`,
  `frobNorm_longTwoStep_sub_le`, `frobNorm_stapledPathHolonomy_sub_le`). THE DISTANCE OF TWO
  STAPLED PATHS: for two fine fields of the matrix range whose links differ by at most `δ` in
  the Frobenius norm, every one of the 192 stapled paths of a coarse link differs by at most
  `10 δ` (four links out, two along, four back).
* `KFP2` (`abs_trPair_sub_le`, `abs_stapledLinkAct_trPair_sub_le`). The link action of the
  pairing with `A` at the unit coarse link differs by at most `|a| ‖A‖ 10 δ`.
* `KFP3` (`kernelForce_fatCore_chart_lipschitz`). THE CHART LIPSCHITZ CONSTANT OF THE KERNEL
  FORCE: along the fat-core chart coordinates of the core ball of radius one, the kernel force
  of the coarse link `(z₀, μ)` is Lipschitz with the constant `15 |a| ‖A‖`.
* `KFP4` (`stapledLinkAct_congr_of_twoBlocks`, `stapledLinkAct_carrierOnto_gauge`). The link
  action reads the links that start in the two blocks of its coarse link, and is unchanged by
  the gauge moves trivial on the coarse sites, through the map onto the matrix range.
* `KFP5` (`kernelForce_cov_decay_all_outsides`). THE DECAY OF THE COVARIANCES OF A KERNEL FORCE:
  on every doubled torus, at a coarse field with small plaquettes around `z₀`, for a slice
  that holds the ball of radius `m + 1 + D₀ + 4`, every slice above it and every outside, the
  covariance of the kernel force of `(z₀, μ)` with any bounded measurable observable off the
  ball's slice is at most
  `2 (2 ε₁ + 4 |a| entrySum A (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)) sup|Ψ|`,
  `ε₁ = 15 |a| ‖A‖ chainSlopeConst κ ℓ_c lam m / κ`.

## How it meets the other roots

Root 1050 writes the Hessian kernel of the integrated slice as minus the fibre covariance of
two kernel forces. `KFP5` is the decay of that covariance in the distance of the two coarse
links, in the words of the one-rung mean: the first term falls with the cushion `m` through
`chainSlopeConst`, the second is the pocket term of the one-ball shield. The link-wise chart
bound is generated from root 921's own proof text
(`unify/hand_20261210b/gen2b/assemble_kf.sh`).

## Its strength

Every statement holds with no hypothesis beyond those of the shield of root 1051 (the
sharpness of the rung's kernel `0 < a_ker ≤ 1 / (10¹⁷ d²)`, small coarse plaquettes around the
link, `β ≥ β_c`); the matrix `A` and the sharpness `a` of the force are free.

## The domain of the theorems

`KFP1`, `KFP2`, `KFP4`: the matrix range of every compact connected simple Lie group, every
doubled pair of tori. `KFP0`, `KFP3`, `KFP5`: every compact connected simple Lie group, every
doubled torus.
-/

set_option autoImplicit false

namespace Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D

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
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D

open private dite_pos_nbac dite_neg_nbac frobNorm_sub_frobNorm_le_nbac
  from Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D

noncomputable section

/-! ## Section 0 (`KFP0`). The chart field, link by link -/

/-- **`KFP0` (`chartField_link_frobNorm_sub_le`).** In the chart of a region `Λ`, at two chart
    vectors of the box of radius `r_sf`: every link of the chart field moves by at most `3/2`
    times the Euclidean distance of the two vectors, in the Frobenius norm. -/
theorem chartField_link_frobNorm_sub_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (y y' : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf)
    (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) (e : Link4D Nf) :
    frobNorm (((blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y) e).1.1 :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
        (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y') e).1.1) ≤
      (3 / 2 : ℝ) * Real.sqrt (∑ j : Fin (regBlockFibreDim L hNf Λ), (y j - y' j) ^ 2) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let D_Λ := regBlockFibreDim L hNf Λ
  let U_of : (Fin D_Λ → ℝ) → (Link4D Nf → H) :=
    fun z ↦ blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ z)
  let r_yy : ℝ := Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2)
  have hunit_left : ∀ (U : Matrix.unitaryGroup (Fin L.repDim) ℂ)
      (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (U.1 * M) = frobNorm M := fun U M ↦ by
    have hsq : frobNorm (U.1 * M) ^ 2 = frobNorm M ^ 2 := by
      have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U.1ᴴ) U.1 M, huu, Matrix.one_mul]
    nlinarith [frobNorm_nonneg (U.1 * M), frobNorm_nonneg M]
  have hlink_le : ∀ e : Link4D Nf,
      frobNorm (((U_of y e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
        (U_of y' e).1.1) ≤ (3 / 2 : ℝ) * r_yy := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hs : fineBlock4D hNf e.1 ∈ Λ
      · dsimp only [U_of]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        rw [dite_pos_nbac he, dite_pos_nbac he,
          coordBlockSlice_embedRegChartVec_in L hNf Λ y ⟨e, he⟩ hs,
          coordBlockSlice_embedRegChartVec_in L hNf Λ y' ⟨e, he⟩ hs]
        let u : NonTreeIn4D Nc Nf hNf Λ := ⟨⟨e, he⟩, hs⟩
        have hm : ((V_bg e * expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)))).1.1 -
            (V_bg e * expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u)))).1.1) =
            (V_bg e).1.1 * ((expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)))).1.1 -
            (expEucl H hCl
              (WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u)))).1.1) := by
          change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _; rw [← Matrix.mul_sub]
        rw [hm, hunit_left (V_bg e).1]
        have h10 : ∀ {v : Fin D_Λ → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
            ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf Λ u))‖ ≤ 1 / 10 := by
          intro v hv
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf Λ u))‖ ^ 2 ≤
              (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
            · change (v (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2 ≤ r_sf ^ 2
              have b := hv (annulusCoordPairEquiv4D L hNf Λ (u, r))
              nlinarith [b.1, b.2, hrsf_pos.le]
            · simp [Finset.sum_const, nsmul_eq_mul]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          exact habs.trans (hr_sf.trans (by norm_num))
        have hbi := (expEucl_biLipschitz_tenth H hCl (h10 hy) (h10 hy')).2
        have hslice_le : ‖WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)) -
              WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u))‖ ≤ r_yy := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          have hpt : ‖WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)) -
                WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u))‖ ^ 2 =
              ∑ r : Fin (blockFibreLieDim L),
                (y (annulusCoordPairEquiv4D L hNf Λ (u, r)) -
                  y' (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; rfl
          rw [hpt, ← Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ)
            (fun j ↦ (y j - y' j) ^ 2), Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun u' : NonTreeIn4D Nc Nf hNf Λ ↦
              ∑ r : Fin (blockFibreLieDim L),
                (y (annulusCoordPairEquiv4D L hNf Λ (u', r)) -
                  y' (annulusCoordPairEquiv4D L hNf Λ (u', r))) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
        exact hbi.trans (mul_le_mul_of_nonneg_left hslice_le (by norm_num))
      · dsimp only [U_of]
        rw [((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y e hs).2,
          ((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y' e hs).2,
          sub_self, frobNorm_zero]
        dsimp [r_yy]; positivity
    · dsimp only [U_of]
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_nbac he, dite_neg_nbac he, expEucl_zero, mul_one, sub_self, frobNorm_zero]
      dsimp [r_yy]; positivity
  exact hlink_le e

/-! ## Section 1 (`KFP1`). The distance of two stapled paths -/

/-- **`KFP1` (`frobNorm_unitary_mul`).** A unitary factor on the left keeps the Frobenius
    norm. -/
theorem frobNorm_unitary_mul (d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : frobNorm (U.1 * M) = frobNorm M := by
  have hsq : frobNorm (U.1 * M) ^ 2 = frobNorm M ^ 2 := by
    have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U.1ᴴ) U.1 M, huu, Matrix.one_mul]
  nlinarith [frobNorm_nonneg (U.1 * M), frobNorm_nonneg M]

/-- **`KFP1` (`frobNorm_mul_unitary`).** A unitary factor on the right keeps the Frobenius
    norm. -/
theorem frobNorm_mul_unitary (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : frobNorm (M * U.1) = frobNorm M := by
  rw [← frobNorm_conjTranspose (M * U.1), Matrix.conjTranspose_mul,
    frobNorm_unitary_mul d ⟨U.1ᴴ, (U⁻¹).2⟩ Mᴴ, frobNorm_conjTranspose]

/-- **`KFP1` (`frobNorm_range_mul_sub_le`).** THE PRODUCT RULE: the distance of two products is
    at most the sum of the distances of the factors. -/
theorem frobNorm_range_mul_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (A₁ A₂ B₁ B₂ : carrierRange L) :
    frobNorm ((A₁ * B₁).1.1 - (A₂ * B₂).1.1) ≤
      frobNorm (A₁.1.1 - A₂.1.1) + frobNorm (B₁.1.1 - B₂.1.1) := by
  have hid : (A₁ * B₁).1.1 - (A₂ * B₂).1.1 =
      (A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1) := by
    change A₁.1.1 * B₁.1.1 - A₂.1.1 * B₂.1.1 = _
    noncomm_ring
  have htri := frobNorm_sub_frobNorm_le_nbac
    ((A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1))
    (A₂.1.1 * (B₁.1.1 - B₂.1.1))
  rw [add_sub_cancel_right] at htri
  have hle := (abs_le.mp htri).2
  rw [hid]
  linarith [frobNorm_mul_unitary L.repDim (A₁.1.1 - A₂.1.1) B₁.1,
    frobNorm_unitary_mul L.repDim A₂.1 (B₁.1.1 - B₂.1.1)]

/-- **`KFP1` (`frobNorm_range_inv_sub_inv`).** The inverse keeps the distance. -/
theorem frobNorm_range_inv_sub_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (A B : carrierRange L) :
    frobNorm ((A⁻¹).1.1 - (B⁻¹).1.1) = frobNorm (A.1.1 - B.1.1) := by
  change frobNorm (A.1.1ᴴ - B.1.1ᴴ) = _
  rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]

/-- **`KFP1` (`frobNorm_condStepHol_sub_le`).** One conditional step. -/
theorem frobNorm_condStepHol_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    frobNorm ((condStepHol U y ν b).1.1 - (condStepHol U' y ν b).1.1) ≤ δ := by
  cases b
  · change frobNorm ((1 : carrierRange L).1.1 - (1 : carrierRange L).1.1) ≤ δ
    rw [sub_self, frobNorm_zero]
    exact hδ0
  · exact hδ (y, ν)

/-- **`KFP1` (`frobNorm_fwdTransPath_sub_le`).** A transport of a cell: four conditional
    steps. -/
theorem frobNorm_fwdTransPath_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((fwdTransPath U z η σ).1.1 - (fwdTransPath U' z η σ).1.1) ≤ 4 * δ := by
  unfold fwdTransPath
  dsimp only
  refine (frobNorm_range_mul_sub_le L _ _ _ _).trans ?_
  refine (add_le_add ((frobNorm_range_mul_sub_le L _ _ _ _).trans
    (add_le_add ((frobNorm_range_mul_sub_le L _ _ _ _).trans
      (add_le_add (frobNorm_condStepHol_sub_le L U U' hδ0 hδ _ _ _)
        (frobNorm_condStepHol_sub_le L U U' hδ0 hδ _ _ _)))
      (frobNorm_condStepHol_sub_le L U U' hδ0 hδ _ _ _)))
    (frobNorm_condStepHol_sub_le L U U' hδ0 hδ _ _ _)).trans_eq ?_
  ring

/-- **`KFP1` (`frobNorm_longTwoStep_sub_le`).** A wire: two links. -/
theorem frobNorm_longTwoStep_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ : ℝ}
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ)
    (z : Site4D Nf) (μ : Fin 4) :
    frobNorm ((longTwoStep U z μ).1.1 - (longTwoStep U' z μ).1.1) ≤ 2 * δ := by
  unfold longTwoStep
  refine (frobNorm_range_mul_sub_le L _ _ _ _).trans ?_
  linarith [hδ (z, μ), hδ (shiftSite4D z μ, μ)]

/-- **`KFP1` (`frobNorm_stapledPathHolonomy_sub_le`).** THE DISTANCE OF TWO STAPLED PATHS: four
    links out, two along, four back. -/
theorem frobNorm_stapledPathHolonomy_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U U' : Link4D Nf → carrierRange L) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((stapledPathHolonomy U ℓ η σ).1.1 - (stapledPathHolonomy U' ℓ η σ).1.1) ≤
      10 * δ := by
  unfold stapledPathHolonomy
  refine (frobNorm_range_mul_sub_le L _ _ _ _).trans ?_
  rw [frobNorm_range_inv_sub_inv]
  refine (add_le_add ((frobNorm_range_mul_sub_le L _ _ _ _).trans
    (add_le_add (frobNorm_fwdTransPath_sub_le L U U' hδ0 hδ _ η σ)
      (frobNorm_longTwoStep_sub_le L U U' hδ _ ℓ.2)))
    (frobNorm_fwdTransPath_sub_le L U U' hδ0 hδ _ η σ)).trans_eq ?_
  ring

/-! ## Section 2 (`KFP2`). The link action of a trace pairing at two fields -/

/-- **`KFP2` (`abs_trPair_sub_le`).** The pairing with `A` is Lipschitz in the Frobenius
    distance, with the constant `‖A‖`. -/
theorem abs_trPair_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V V' : carrierRange L) :
    |trPair L A V - trPair L A V'| ≤ frobNorm A * frobNorm (V.1.1 - V'.1.1) := by
  unfold trPair
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  exact abs_re_trace_mul_le_frobNorm A (V.1.1 - V'.1.1)

/-- **`KFP2` (`abs_stapledLinkAct_trPair_sub_le`).** The link action of the pairing with `A`
    at the unit coarse link, at two fine fields whose links differ by at most `δ`. -/
theorem abs_stapledLinkAct_trPair_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
    (U U' : Link4D Nf → carrierRange L) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : Link4D Nf, frobNorm ((U e).1.1 - (U' e).1.1) ≤ δ) (ℓ : Link4D Nc) :
    |stapledLinkAct (trPair L A) a U ℓ 1 - stapledLinkAct (trPair L A) a U' ℓ 1| ≤
      |a| * (frobNorm A * (10 * δ)) := by
  have hterm : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      |trPair L A ((stapledPathHolonomy U ℓ η σ)⁻¹ * 1) -
          trPair L A ((stapledPathHolonomy U' ℓ η σ)⁻¹ * 1)| ≤ frobNorm A * (10 * δ) :=
    fun η σ ↦ by
      refine (abs_trPair_sub_le L A _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (frobNorm_nonneg A))
      rw [mul_one, mul_one, frobNorm_range_inv_sub_inv]
      exact frobNorm_stapledPathHolonomy_sub_le L U U' hδ0 hδ ℓ η σ
  have hEq : stapledLinkAct (trPair L A) a U ℓ 1 - stapledLinkAct (trPair L A) a U' ℓ 1 =
      (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          trPair L A ((stapledPathHolonomy U ℓ η σ)⁻¹ * 1) -
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          trPair L A ((stapledPathHolonomy U' ℓ η σ)⁻¹ * 1)) := by
    rw [stapledLinkAct_def, stapledLinkAct_def]
    ring
  have hinner : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          trPair L A ((stapledPathHolonomy U ℓ η σ)⁻¹ * 1) -
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          trPair L A ((stapledPathHolonomy U' ℓ η σ)⁻¹ * 1)| ≤
      192 * (frobNorm A * (10 * δ)) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ η ∈ faceOffsets4D ℓ.2, (∑ σ : Equiv.Perm (Fin 4),
              trPair L A ((stapledPathHolonomy U ℓ η σ)⁻¹ * 1) -
            ∑ σ : Equiv.Perm (Fin 4),
              trPair L A ((stapledPathHolonomy U' ℓ η σ)⁻¹ * 1))|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4),
              trPair L A ((stapledPathHolonomy U ℓ η σ)⁻¹ * 1) -
            ∑ σ : Equiv.Perm (Fin 4),
              trPair L A ((stapledPathHolonomy U' ℓ η σ)⁻¹ * 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), frobNorm A * (10 * δ) :=
          Finset.sum_le_sum fun η _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun σ _ ↦ hterm η σ)
      _ = 192 * (frobNorm A * (10 * δ)) := by
          simp only [Finset.sum_const, Finset.card_univ, card_faceOffsets4D, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num [Nat.factorial]
          ring
  have h192 : |a / 192| * (192 * (frobNorm A * (10 * δ))) =
      |a| * (frobNorm A * (10 * δ)) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
    ring
  rw [hEq, abs_mul]
  exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq h192

/-! ## Section 3 (`KFP3`). The chart Lipschitz constant of the kernel force -/

private lemma sum_append_zero_sub_sq {p q : ℕ} (u u' : Fin p → ℝ) :
    ∑ k : Fin (p + q),
        (Fin.append u (0 : Fin q → ℝ) k - Fin.append u' (0 : Fin q → ℝ) k) ^ 2 =
      ∑ j : Fin p, (u j - u' j) ^ 2 := by
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- **`KFP3` (`kernelForce_fatCore_chart_lipschitz`).** THE CHART LIPSCHITZ CONSTANT OF THE
    KERNEL FORCE: along the fat-core chart coordinates of the core ball of radius one, the
    link action of the pairing with `A` at the coarse link `(z₀, μ)` and the unit coarse link
    is Lipschitz with the constant `15 |a| ‖A‖`. -/
theorem kernelForce_fatCore_chart_lipschitz
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (μ : Fin 4) (m : ℕ)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
    (V_bg : Link4D Nf → carrierRange L)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (y y' : Fin (coalesceFatDim (annulusShellDim4D L hNf z₀ 0 (m + 1 + 1)) m 1 (m + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) :
    |stapledLinkAct (trPair L A) a
          (blockFibreGroupField L Nc Nf V_bg (embedFatCoreVec L hNf z₀ m 1 y)) (z₀, μ) 1 -
        stapledLinkAct (trPair L A) a
          (blockFibreGroupField L Nc Nf V_bg (embedFatCoreVec L hNf z₀ m 1 y')) (z₀, μ) 1| ≤
      (15 * |a| * frobNorm A) * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
  let Λ := concentricBlockAnnulus4D z₀ 0 (m + 1 + 1)
  let D := annulusShellDim4D L hNf z₀ 0 (m + 1 + 1)
  let D_fat := coalesceFatDim D m 1
  let e := annulusChartEquivFlatDim L hNf z₀ 0 (m + 1 + 1)
  let eqv := coalesceFatEquiv D m 1
  let ext : (Fin (D_fat (m + 1)) → ℝ) → Fin (regBlockFibreDim L hNf Λ) → ℝ :=
    fun w i ↦ Fin.append w (0 : Fin (flatDim D_fat m) → ℝ) (eqv.symm (e i))
  have hemb : ∀ w : Fin (D_fat (m + 1)) → ℝ,
      embedFatCoreVec L hNf z₀ m 1 w = embedRegChartVec L hNf Λ (ext w) := fun _ ↦ rfl
  have hbox : ∀ w : Fin (D_fat (m + 1)) → ℝ, (∀ j, w j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ i, ext w i ∈ Set.Icc (-r_sf) r_sf := fun w hw i ↦ by
    change Fin.append w (0 : Fin (flatDim D_fat m) → ℝ) (eqv.symm (e i)) ∈ Set.Icc (-r_sf) r_sf
    refine Fin.addCases (motive := fun k ↦
      Fin.append w (0 : Fin (flatDim D_fat m) → ℝ) k ∈ Set.Icc (-r_sf) r_sf)
      (fun j ↦ ?_) (fun l ↦ ?_) (eqv.symm (e i))
    · rw [Fin.append_left]
      exact hw j
    · rw [Fin.append_right]
      exact ⟨by simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; linarith⟩
  have hnorm : ∑ i, (ext y i - ext y' i) ^ 2 = ∑ j, (y j - y' j) ^ 2 := by
    have h1 : ∑ i, (ext y i - ext y' i) ^ 2 =
        ∑ k : Fin (D_fat (m + 1) + flatDim D_fat m),
          (Fin.append y (0 : Fin (flatDim D_fat m) → ℝ) k -
            Fin.append y' (0 : Fin (flatDim D_fat m) → ℝ) k) ^ 2 :=
      Equiv.sum_comp (e.trans eqv.symm)
        (fun k : Fin (D_fat (m + 1) + flatDim D_fat m) ↦
          (Fin.append y (0 : Fin (flatDim D_fat m) → ℝ) k -
            Fin.append y' (0 : Fin (flatDim D_fat m) → ℝ) k) ^ 2)
    rw [h1]
    exact sum_append_zero_sub_sq y y'
  have hδ0 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (∑ i, (ext y i - ext y' i) ^ 2) := by positivity
  have hlink : ∀ e' : Link4D Nf,
      frobNorm (((blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext y))) e').1.1 -
          ((blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext y'))) e').1.1) ≤
        (3 / 2 : ℝ) * Real.sqrt (∑ i, (ext y i - ext y' i) ^ 2) := fun e' ↦
    chartField_link_frobNorm_sub_le L hNf Λ V_bg hrsf_pos hr_sf (ext y) (ext y')
      (hbox y hy) (hbox y' hy') e'
  have h := abs_stapledLinkAct_trPair_sub_le L A a
    (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext y)))
    (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext y'))) hδ0 hlink
    ((z₀, μ) : Link4D Nc)
  rw [hnorm] at h
  rw [hemb y, hemb y']
  exact h.trans_eq (by ring)

/-! ## Section 4 (`KFP4`). Locality to the two blocks, and the gauge law -/

/-- **`KFP4` (`stapledLinkAct_congr_of_twoBlocks`).** The link action of a coarse link reads
    the fine links that start in the block of the link or in the next block. -/
theorem stapledLinkAct_congr_of_twoBlocks {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (r : G → ℝ) (a : ℝ)
    {U₁ U₂ : Link4D Nf → G} (ℓ : Link4D Nc)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e) (v : G) :
    stapledLinkAct r a U₁ ℓ v = stapledLinkAct r a U₂ ℓ v := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [stapledPathHolonomy_congr_pair hNf ℓ hU hη σ]

/-- **`KFP4` (`stapledLinkAct_carrierOnto_gauge`).** Through the map onto the matrix range, the
    link action is unchanged by a gauge move that is trivial on the coarse sites. -/
theorem stapledLinkAct_carrierOnto_gauge {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (r : carrierRange L → ℝ) (a : ℝ) (γ : Site4D Nf → G)
    (hγ : coarseGaugeOf (Nc := Nc) γ = 1) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v : carrierRange L) :
    stapledLinkAct r a (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) ℓ v =
      stapledLinkAct r a (fun e ↦ carrierOnto L (U e)) ℓ v := by
  have hfun : (fun e : Link4D Nf ↦ carrierOnto L (gaugeTransform4D γ U e)) =
      gaugeTransform4D (fun x ↦ carrierOnto L (γ x)) (fun e ↦ carrierOnto L (U e)) := by
    funext e
    change carrierOnto L (γ e.1 * U e * (γ (shiftSite4D e.1 e.2))⁻¹) =
      carrierOnto L (γ e.1) * carrierOnto L (U e) * (carrierOnto L (γ (shiftSite4D e.1 e.2)))⁻¹
    rw [map_mul, map_mul, map_inv]
  have hc : coarseGaugeOf (Nc := Nc) (fun x : Site4D Nf ↦ carrierOnto L (γ x)) = 1 := by
    funext x
    have h : γ (dblSite4D x) = 1 := congrFun hγ x
    change carrierOnto L (γ (dblSite4D x)) = 1
    rw [h, map_one]
  rw [hfun, stapledLinkAct_gaugeTransform4D_of_coarseGauge_one hNf r a hc]

/-! ## Section 5 (`KFP5`). The decay of the covariances of a kernel force -/

/-- **`KFP5` (`kernelForce_cov_decay_all_outsides`).** THE DECAY OF THE COVARIANCES OF A KERNEL
    FORCE. On every doubled torus, at a coarse field with small plaquettes around `z₀`: for a
    slice `S` that holds the ball of radius `m + 1 + D₀ + 4`, every slice `S'` that holds `S`
    and every bounded measurable `Ψ'` that is unchanged by a patch of `S`, the covariance of
    the kernel force of the coarse link `(z₀, μ)` (the link action of the pairing with `A` at
    the unit coarse link, the sharpness `a`) and `Ψ'` under the one-rung mean of `S'` is at
    most `2 (2 ε₁ + 4 |a| entrySum A (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)) sup|Ψ'|`, with
    `ε₁ = 15 |a| ‖A‖ chainSlopeConst κ ℓ_c lam m / κ`, at every outside of `S'`. -/
theorem kernelForce_cov_decay_all_outsides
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
        (z₀ : Site4D Nc) (μ : Fin 4) (m : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U| ≤
          2 * (2 * ε₁ + 4 * (|a| * entrySum A) * ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
            Real.exp (-(c_gain * β / 4))) * B' := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hdec⟩ :=
    oneRung_twoBlockCore_cov_decay_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ A a S' _ hSS'
    Ψ' B' hΨ'_m hΨ'_b hΨ'_off U D_0 κ ℓ_c lam₀ ε₁ Φ
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := h2.trans (by norm_num)
  exact hdec hNf z₀ m S hS_ball Vc hTc_nn hTc_le hVc hβ
    (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L A) a U_H ((z₀, μ) : Link4D Nc) 1)
    (BΨ := |a| * entrySum A) (L_G := 15 * |a| * frobNorm A)
    (continuous_stapledLinkAct_fineField (continuous_trPair L A) a ((z₀, μ) : Link4D Nc) 1)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a)) (frobNorm_nonneg A))
    (fun U_H ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A g) a U_H
      ((z₀, μ) : Link4D Nc) 1)
    (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L A) a
      ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
        rcases he with he | he
        · have he' : fineBlock4D hNf e.1 = z₀ := he
          rw [he', siteInfDist_self]
          omega
        · have he' : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
          rw [he']
          exact siteInfDist_shiftSite4D_le_one z₀ μ)) 1)
    (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf (trPair L A) a γ hγ U'
      ((z₀, μ) : Link4D Nc) 1)
    (fun y y' hy hy' ↦ kernelForce_fatCore_chart_lipschitz L hNf z₀ μ m A a _ h1 hr16
      y y' hy hy')
    S' hSS' Ψ' hΨ'_m hΨ'_b hΨ'_off U

end

end Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
