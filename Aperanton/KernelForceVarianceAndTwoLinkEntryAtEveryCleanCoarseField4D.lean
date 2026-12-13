/-
  Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
  At every coarse field with small plaquette deficits in a ball: the fibre variance of the
  kernel force of a coarse link, the entry of the Hessian kernel from two fibre variances, and
  the entry at two links of one clean ball; a kernel force at the value of the coarse field is
  the force at the unit of the matrix turned by that value.
-/
import Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D

set_option linter.style.header false

/-!
# The variance of a kernel force and the entry at two links, at every clean coarse field

## What it binds

The kernel of the Hessian form at a coarse field (`hessKernelAt`), the link action of the
pairing with a matrix (`stapledLinkAct` of `trPair`), the second moment of a kernel force at
every outside (`kernelForce_secondMoment_all_outsides`), the covariance of two kernel forces in
one clean ball (`kernelForces_cov_all_outsides`), the fibre variance (`softFibreVar`), the
Frobenius norm and the entry sum of a matrix (`frobNorm`, `entrySum`).

## What it proves

* `trPair_mul_right`, `stapledLinkAct_trPair_value`: THE FORCE AT A VALUE IS THE FORCE AT THE
  UNIT OF THE TURNED MATRIX: `act_{tr(A ·)}(v) = act_{tr((v A) ·)}(1)`.
* `kernelForce_fibreVar_at_le`: THE FIBRE VARIANCE OF A KERNEL FORCE AT A CLEAN COARSE FIELD:
  root 1191's bound of the variance at the unit coarse field, at every coarse field whose
  plaquettes in the ball of radius `(m + 1) + (D₀ + 4) + 4` have pair deficits at most
  `T_c_max`.
* `abs_hessKernelAt_le_of_fibreVar_le`: FROM a bound `B` of the fibre variances of the kernel
  forces of two coarse links at the values of the coarse field, the entry of the Hessian
  kernel at that field is at most `B`, plus the bound of the mean of the second force on the
  diagonal.
* `hessKernelAt_abs_le_twoLinks_inOneBall`: THE ENTRY AT TWO LINKS OF ONE CLEAN BALL, at a
  coarse field with small deficits in the ball and for a field of tangent vectors: root 1198's
  bound, with the Frobenius norms of the two tangent vectors and the entry sums of the two
  turned matrices.

## How it meets the other roots

Roots 1191 and 1198 prove their bounds of the one-rung mean at every coarse field with small
deficits and for the forces of general matrices at the unit value; their statements about the
Hessian kernel are taken at the unit coarse field. Root 1205 holds the Hessian kernel at every
coarse field, with forces at the values of the field. The trace is cyclic, so those forces are
forces at the unit of turned matrices, and the Frobenius norm does not see the unitary turn.
It is item (iv′) of part (d1) of the rung tool for the near entries, its first half; the far
entries are root 1206's.

## Its strength

The coarse field is asked small deficits in one ball around the link. The bounds are root
1191's and root 1198's, with their constants; the closed forms in the radius (the order of the
sharpness, the decay) are not taken here.

## The domain of the theorems

Every compact connected simple Lie group, `0 < a_ker ≤ 1 / (10¹⁷ d²)`, every doubled torus,
`β ≥ β_c`, every such coarse field, every field of tangent vectors of the matrix range.
-/

set_option autoImplicit false

namespace Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D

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
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D (softFibreMean_cauchy_schwarz)
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
open Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D

noncomputable section

/-! ## Section 0 (`KVC0`). The force at a value is the force at the unit of the turned matrix -/

/-- **`KVC0` (`trPair_mul_right`).** The pairing of `A` with a product `h v` is the pairing of
    the turned matrix `v A` with `h`: the trace is cyclic. -/
theorem trPair_mul_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (h v : carrierRange L) :
    trPair L A (h * v) = trPair L (v.1.1 * A) h := by
  unfold trPair
  have hmul : ((h * v : carrierRange L).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      h.1.1 * v.1.1 := rfl
  rw [hmul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- **`KVC0` (`stapledLinkAct_trPair_value`).** THE FORCE AT A VALUE IS THE FORCE AT THE UNIT OF
    THE TURNED MATRIX: the link action of the pairing with `A` at the value `v` is the link
    action of the pairing with `v A` at the unit. -/
theorem stapledLinkAct_trPair_value {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (v : carrierRange L) :
    stapledLinkAct (trPair L A) a U ℓ v = stapledLinkAct (trPair L (v.1.1 * A)) a U ℓ 1 := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_one]
  exact trPair_mul_right L A _ v

/-! ## Section 1 (`KVC1`). The fibre variance of a kernel force at a clean coarse field -/

/-- **`KVC1` (`kernelForce_fibreVar_at_le`).** THE FIBRE VARIANCE OF A KERNEL FORCE AT A CLEAN
    COARSE FIELD, on every doubled torus, for every cushion `m` and `β ≥ β_c`: at a coarse field
    whose plaquettes in the ball of radius `(m + 1) + (D₀ + 4) + 4` around `z₀` have pair
    deficits at most `T_c_max`, the variance of the kernel force of sharpness `a_ker β` of the
    coarse link `(z₀, μ)`, under Wilson's measure of the whole fine lattice weighted by the
    stapled kernel at the image of that coarse field, has the bound of root 1191. -/
theorem kernelForce_fibreVar_at_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ), 0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (m : ℕ) (Vc : Link4D Nc → G)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max)
        {β : ℝ} (_hβ : β_c ≤ β)
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a_ker * β| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        softFibreVar (carrierRange L) (matrixPlaq L) β
            (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
              (a_ker * β) U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
            (fun U_H ↦ stapledLinkAct (trPair L A) (a_ker * β) U_H
              ((z₀, μ) : Link4D Nc) 1) ≤
          (15 * |a_ker * β| * frobNorm A) ^ 2 / κ + ε₁ ^ 2 +
            (2 * (|a_ker * β| * entrySum A)) ^ 2 * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
              Real.exp (-(c_gain * β / 4))) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, _, _, hD₀, hcg, hTc_pos, hβc, hkf⟩ :=
    kernelForce_secondMoment_all_outsides L ha_pos ha_max
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc_pos, hβc, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m Vc hVc β hβ A D_0 κ ℓ_c lam₀ ε₁
  obtain ⟨c, _, hc⟩ := hkf hNf z₀ μ m (fun _ ↦ True) (fun _ _ _ ↦ trivial) Vc
    (T_c := T_c_max) hTc_pos.le le_rfl hVc hβ A (a_ker * β)
  have hF_c : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L A) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1) :=
    continuous_stapledLinkAct_fineField (continuous_trPair L A) (a_ker * β)
      ((z₀, μ) : Link4D Nc) 1
  have hκc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) (a_ker * β) U_H
        (fun ℓ ↦ carrierOnto L (Vc ℓ))) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) (a_ker * β) _
  have hκpos : ∀ U_H : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) (a_ker * β)
        U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)) := fun U_H ↦
    stapledBlockKer_pos (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) U_H _
  have h1 := softFibreVar_le_secondMoment_sub_const (continuous_matrixPlaq L) β hκc hκpos
    hF_c c
  rw [softFibreMean_matrixRange_eq_oneRung_at L (a_ker * β) β Vc
    (F := fun U_H ↦
      (stapledLinkAct (trPair L A) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1 - c) ^ 2)
    ((hF_c.sub continuous_const).pow 2) (fun _ ↦ 1)] at h1
  exact h1.trans (hc (fun _ ↦ 1))

/-! ## Section 2 (`KVC2`). The entry of the Hessian kernel from two fibre variances -/

/-- **`KVC2` (`abs_hessKernelAt_le_of_fibreVar_le`).** FROM a bound `B` of the fibre variances
    of the kernel forces of two coarse links, each at the value of the coarse field at its
    link, the entry of the Hessian kernel at that coarse field at the two links is at most
    `B`, plus the bound `|a| entrySum (X X)` of the mean of the second force when the two links
    are equal. -/
theorem abs_hessKernelAt_le_of_fibreVar_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (Xf : Link4D Nc → rangeTangent L) (Vc : Link4D Nc → G) (e e' : Link4D Nc) {B : ℝ}
    (hB : 0 ≤ B)
    (hVe : softFibreVar (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
        (fun U_H ↦ stapledLinkAct (trPair L ((Xf e).1 * 1)) a U_H e
          (carrierOnto L (Vc e))) ≤ B)
    (hVe' : softFibreVar (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
        (fun U_H ↦ stapledLinkAct (trPair L ((Xf e').1 * 1)) a U_H e'
          (carrierOnto L (Vc e'))) ≤ B) :
    |hessKernelAt (carrierRange L) a β Nf (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ))
        (fun ℓ ↦ carrierOnto L (Vc ℓ)) e e'| ≤
      B + (if e' = e then |a| * entrySum ((Xf e').1 * ((Xf e').1 * 1)) else 0) := by
  have hs1 : ∀ ℓ : Link4D Nc,
      (simpleGroupOneParamRegular L (Xf ℓ)).s₁ = trPair L ((Xf ℓ).1 * 1) := fun _ ↦ rfl
  have hs2 : (simpleGroupOneParamRegular L (Xf e')).s₂ =
      trPair L ((Xf e').1 * ((Xf e').1 * 1)) := rfl
  have hc : ∀ ℓ : Link4D Nc, Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L ((Xf ℓ).1 * 1)) a U_H ℓ (carrierOnto L (Vc ℓ))) := fun ℓ ↦
    continuous_stapledLinkAct_fineField (continuous_trPair L ((Xf ℓ).1 * 1)) a ℓ _
  have hκc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun ℓ ↦ carrierOnto L (Vc ℓ))) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) a _
  have hκpos : ∀ U_H : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)) := fun U_H ↦
    stapledBlockKer_pos (carrierRange L) (continuous_matrixPlaq L) a U_H _
  have hcov := softFibreMean_cov_sq_le (continuous_matrixPlaq L) β hκc hκpos (hc e) (hc e')
  have hVe'0 := softFibreVar_nonneg (continuous_matrixPlaq L) β hκc hκpos (hc e')
  have hcov_abs : |softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
        (fun U_H ↦ stapledLinkAct (trPair L ((Xf e).1 * 1)) a U_H e (carrierOnto L (Vc e)) *
          stapledLinkAct (trPair L ((Xf e').1 * 1)) a U_H e' (carrierOnto L (Vc e'))) -
      softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
          (fun U_H ↦ stapledLinkAct (trPair L ((Xf e).1 * 1)) a U_H e
            (carrierOnto L (Vc e))) *
        softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
          (fun U_H ↦ stapledLinkAct (trPair L ((Xf e').1 * 1)) a U_H e'
            (carrierOnto L (Vc e')))| ≤ B := by
    refine abs_le_of_sq_le_sq ?_ hB
    exact hcov.trans ((mul_le_mul hVe hVe' hVe'0 hB).trans_eq (by ring))
  have hsec : |softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
        (fun U_H ↦ stapledLinkAct (trPair L ((Xf e').1 * ((Xf e').1 * 1))) a U_H e'
          (carrierOnto L (Vc e')))| ≤
      |a| * entrySum ((Xf e').1 * ((Xf e').1 * 1)) := by
    have hc2 : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
        stapledLinkAct (trPair L ((Xf e').1 * ((Xf e').1 * 1))) a U_H e'
          (carrierOnto L (Vc e'))) :=
      continuous_stapledLinkAct_fineField
        (continuous_trPair L ((Xf e').1 * ((Xf e').1 * 1))) a e' _
    have hm2 : Measurable (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L ((Xf e').1 * ((Xf e').1 * 1))) a
          (fun ℓ ↦ carrierOnto L (U' ℓ)) e' (carrierOnto L (Vc e'))) :=
      (hc2.comp (continuous_pi fun ℓ ↦
        (continuous_carrierOnto L).comp (continuous_apply ℓ))).measurable
    rw [softFibreMean_matrixRange_eq_oneRung_at L a β Vc hc2 (fun _ ↦ 1)]
    exact abs_stepSetCondExpect_le G L.carrier.continuous_wilsonPlaq a β (fun _ ↦ True)
      hm2
      (fun U' ↦ abs_stapledLinkAct_le
        (fun g ↦ abs_trPair_le L ((Xf e').1 * ((Xf e').1 * 1)) g) a _ e' _)
      Vc (fun _ ↦ 1)
  rw [hessKernelAt_eq, hs1 e, hs1 e', hs2]
  by_cases h : e' = e
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ hsec)
    rw [abs_neg]
    exact hcov_abs
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, sub_zero, abs_neg, add_zero]
    exact hcov_abs

/-! ## Section 3 (`KVC3`). The entry at two links of one clean ball -/

/-- **`KVC3` (`hessKernelAt_abs_le_twoLinks_inOneBall`).** THE ENTRY OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE AT TWO LINKS OF ONE CLEAN BALL, AT A CLEAN COARSE FIELD: for the coarse
    link `(z₀, μ)` and a coarse link `ℓ'` whose two blocks lie in the `j + 1` outermost shells
    of the ball of radius `j + (n + 1) + 1 + 1`, at a coarse field whose plaquettes in the ball
    of radius `(j + (n + 1) + 1) + (D₀ + 4) + 4` have pair deficits at most `T_c_max`, the
    entry is at most root 1198's bound at `a = a_ker β`, with the Frobenius norms of the two
    tangent vectors and the entry sums of the two matrices turned by the values of the coarse
    field. -/
theorem hessKernelAt_abs_le_twoLinks_inOneBall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ), 0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (j n : ℕ) (ℓ' : Link4D Nc)
        (_hd1 : j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ ℓ'.1 + j)
        (_hd2 : siteInfDist z₀ ℓ'.1 ≤ j + (n + 1) + 1 + 1)
        (_hd3 : j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (shiftSite4D ℓ'.1 ℓ'.2) + j)
        (_hd4 : siteInfDist z₀ (shiftSite4D ℓ'.1 ℓ'.2) ≤ j + (n + 1) + 1 + 1)
        (Vc : Link4D Nc → G)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((j + (n + 1) + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max)
        {β : ℝ} (_hβ : β_c ≤ β) (Xf : Link4D Nc → rangeTangent L),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let F₀ := frobNorm ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)
        let F' := frobNorm ((Xf ℓ').1 * 1)
        let E₀ := entrySum ((carrierOnto L (Vc ((z₀, μ) : Link4D Nc))).1.1 *
          ((Xf ((z₀, μ) : Link4D Nc)).1 * 1))
        let E' := entrySum ((carrierOnto L (Vc ℓ')).1.1 * ((Xf ℓ').1 * 1))
        let ε₁ := (15 * |a_ker * β| * F₀) * chainSlopeConst κ ℓ_c lam₀ (j + (n + 1)) / κ
        let C_box := ((15 * |a_ker * β| * F₀) * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) *
          (15 * |a_ker * β| * F') / κ
        let P := ((2 * (j + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))
        |hessKernelAt (carrierRange L) (a_ker * β) β Nf
            (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) (fun ℓ ↦ carrierOnto L (Vc ℓ))
            ((z₀, μ) : Link4D Nc) ℓ'| ≤
          C_box + 2 * ε₁ * (|a_ker * β| * E') +
            4 * (|a_ker * β| * E₀) * (|a_ker * β| * E') * P := by
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc_pos, hβc, hkc⟩ :=
    kernelForces_cov_all_outsides L ha_pos ha_max
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc_pos, hβc, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ j n ℓ' hd1 hd2 hd3 hd4 Vc hVc β hβ Xf D_0 κ ℓ_c lam₀ F₀ F' E₀ E'
    ε₁ C_box P
  have hcov := hkc hNf z₀ μ j n ℓ' hd1 hd2 hd3 hd4 (fun _ ↦ True) (fun _ _ _ ↦ trivial)
    Vc (T_c := T_c_max) hTc_pos.le le_rfl hVc hβ
    ((carrierOnto L (Vc ((z₀, μ) : Link4D Nc))).1.1 * ((Xf ((z₀, μ) : Link4D Nc)).1 * 1))
    ((carrierOnto L (Vc ℓ')).1.1 * ((Xf ℓ').1 * 1)) (a_ker * β) (fun _ ↦ 1)
  rw [frobNorm_unitary_mul_left (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))).1
      ((Xf ((z₀, μ) : Link4D Nc)).1 * 1),
    frobNorm_unitary_mul_left (carrierOnto L (Vc ℓ')).1 ((Xf ℓ').1 * 1)] at hcov
  have hne : ℓ' ≠ ((z₀, μ) : Link4D Nc) := by
    intro h
    have h0 : siteInfDist z₀ ℓ'.1 = 0 := by
      rw [h]
      exact siteInfDist_self z₀
    omega
  have hΦ : (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
          (carrierOnto L (Vc ((z₀, μ) : Link4D Nc)))) =
      fun U' ↦ stapledLinkAct
        (trPair L ((carrierOnto L (Vc ((z₀, μ) : Link4D Nc))).1.1 *
          ((Xf ((z₀, μ) : Link4D Nc)).1 * 1))) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc) 1 :=
    funext fun U' ↦ stapledLinkAct_trPair_value L _ (a_ker * β) _ _ _
  have hΦ' : (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L ((Xf ℓ').1 * 1)) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ' (carrierOnto L (Vc ℓ'))) =
      fun U' ↦ stapledLinkAct
        (trPair L ((carrierOnto L (Vc ℓ')).1.1 * ((Xf ℓ').1 * 1))) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ' 1 :=
    funext fun U' ↦ stapledLinkAct_trPair_value L _ (a_ker * β) _ _ _
  have hΦΦ' : (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
            (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
            (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))) *
          stapledLinkAct (trPair L ((Xf ℓ').1 * 1)) (a_ker * β)
            (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ' (carrierOnto L (Vc ℓ'))) =
      fun U' ↦ stapledLinkAct
          (trPair L ((carrierOnto L (Vc ((z₀, μ) : Link4D Nc))).1.1 *
            ((Xf ((z₀, μ) : Link4D Nc)).1 * 1))) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc) 1 *
        stapledLinkAct
          (trPair L ((carrierOnto L (Vc ℓ')).1.1 * ((Xf ℓ').1 * 1))) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ' 1 :=
    funext fun U' ↦ by
      rw [stapledLinkAct_trPair_value L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
          (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))),
        stapledLinkAct_trPair_value L ((Xf ℓ').1 * 1) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ' (carrierOnto L (Vc ℓ'))]
  rw [hessKernelAt_offDiag_eq_oneRung L (a_ker * β) β Xf Vc ((z₀, μ) : Link4D Nc) ℓ' hne
    (fun _ ↦ 1), abs_neg, hΦΦ', hΦ, hΦ']
  exact hcov

end

end Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
