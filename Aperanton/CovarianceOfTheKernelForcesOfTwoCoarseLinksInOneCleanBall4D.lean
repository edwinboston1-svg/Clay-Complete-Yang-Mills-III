/-
  Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
  The kernel forces of two coarse links as a core pickup and an outer pickup of one ball: the
  chart Lipschitz constant of a kernel force along the outer block, the covariance of the two
  forces at every outside, and the entry of the Hessian kernel of the integrated slice at the
  two links.
-/
import Aperanton.OneRungCovarianceOfACoreAndAnOuterPickupAtEveryOutsideWithPockets4D
import Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

set_option linter.style.header false

/-!
# The covariance of the kernel forces of two coarse links in one clean ball

## What it binds

The link action of a trace pairing (`stapledLinkAct (trPair L A) a`), the chart vector of an
outer block of shells (`embedOuterBlockVec`), the covariance at every outside of
`OneRungCovarianceOfACoreAndAnOuterPickupAtEveryOutsideWithPockets4D`, the fibre mean at the
unit coarse field (`softFibreMean`), and the Hessian kernel of the integrated slice
(`hessKernel`).

## What it proves

* `kernelForce_outerBlock_chart_lipschitz`: THE CHART LIPSCHITZ CONSTANT OF A KERNEL FORCE
  ALONG THE OUTER BLOCK. Along the chart coordinates of the block of the `j + 1` outermost
  shells of the ball of radius `j + (n + 1) + 1 + 1`, the link action of the pairing with `A`
  at ANY coarse link is Lipschitz with the constant `15 |a| ‖A‖`.
* `kernelForces_cov_all_outsides`: THE COVARIANCE OF TWO KERNEL FORCES AT EVERY OUTSIDE. For
  the coarse link `(z₀, μ)` and a coarse link `ℓ'` whose two blocks lie in the `j + 1`
  outermost shells of the ball of radius `j + (n + 1) + 1 + 1` around `z₀`, the covariance of
  the two link actions under the one-rung mean is at most
  `((15 |a| ‖A‖) ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) (15 |a| ‖A'‖) / κ +
  2 ε₁ |a| entrySum A' + 4 (|a| entrySum A) (|a| entrySum A') P`.
* `hessKernel_abs_le_twoLinks_inOneBall`: THE ENTRY OF THE HESSIAN KERNEL AT THE TWO LINKS, at
  the unit coarse field on every doubled torus: the same bound with `a = a_ker β` and
  `A = A' = X`.

## How it meets the other roots

Root 1052 gives the chart Lipschitz constant of the kernel force of the central link along the
fat-core coordinates; the same proof gives it for any coarse link along the outer block,
because an outer-block vector is extended by zero and every link of the chart field moves by
at most `3/2` of the distance of the two chart vectors. With the two constants, the bounds of
the two forces, their locality to two blocks and their gauge law (root 1052), root 1197 gives
the covariance at every outside. Off the diagonal the Hessian kernel is minus the fibre
covariance of the two forces (`hessKernel_eq`), and the fibre mean at the unit coarse field is
the one-rung mean over all the fine links (root 1054). Roots 1057 and 1191 bound the entry by
terms that carry the square of the sharpness at every distance; here the first term is
`225 a² ‖X‖² / κ` times the factor of the `n + 1` shells between the two links, and `κ` is of
the order of the sharpness.

## Its strength

The statement is at the unit coarse field of the first rung. The second link has to sit in the
outer block of the ball: its two blocks at distance at least `n + 3` and at most
`j + (n + 1) + 2` from `z₀`. The last two terms of the bound carry the square of the sharpness
with a slope through `j + (n + 1)` shells and with the pocket weight.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_c`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D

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
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D
open Aperanton.OneRungCovarianceOfACoreAndAnOuterPickupAtEveryOutsideWithPockets4D
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

noncomputable section

/-! ## Section 0 (`KCB0`). The chart Lipschitz constant of a kernel force along the outer block -/

private lemma sum_zero_append_sub_sq_kcb {p q : ℕ} (u u' : Fin q → ℝ) :
    ∑ k : Fin (p + q),
        (Fin.append (0 : Fin p → ℝ) u k - Fin.append (0 : Fin p → ℝ) u' k) ^ 2 =
      ∑ i : Fin q, (u i - u' i) ^ 2 := by
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- **`KCB0` (`kernelForce_outerBlock_chart_lipschitz`).** THE CHART LIPSCHITZ CONSTANT OF A
    KERNEL FORCE ALONG THE OUTER BLOCK: along the chart coordinates of the block of the `j + 1`
    outermost shells of the ball of radius `j + (n + 1) + 1 + 1`, the link action of the
    pairing with `A` at any coarse link and the unit coarse link is Lipschitz with the constant
    `15 |a| ‖A‖`. -/
theorem kernelForce_outerBlock_chart_lipschitz
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (j n : ℕ) (ℓ' : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
    (V_bg : Link4D Nf → carrierRange L)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (x x' : Fin (flatDim (coalesceFatDim
      (annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)) (j + (n + 1)) 1) j) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) :
    |stapledLinkAct (trPair L A) a
          (blockFibreGroupField L Nc Nf V_bg (embedOuterBlockVec L hNf z₀ j n 1 x)) ℓ' 1 -
        stapledLinkAct (trPair L A) a
          (blockFibreGroupField L Nc Nf V_bg (embedOuterBlockVec L hNf z₀ j n 1 x')) ℓ' 1| ≤
      (15 * |a| * frobNorm A) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
  let Λ := concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)
  let D := annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)
  let D₁ := coalesceFatDim D (j + (n + 1)) 1
  let e := annulusChartEquivFlatDim L hNf z₀ 0 (j + (n + 1) + 1 + 1)
  let eF := coalesceFatEquiv D (j + (n + 1)) 1
  let eO := outerBlockEquiv D₁ j (n + 2)
  let eS := flatSplitOutEquiv (outerBlockDim D₁ j) (n + 1)
  let p₀ : ℕ := flatDim (fun k ↦ outerBlockDim D₁ j (k + 1)) (n + 1)
  let ext : (Fin (flatDim D₁ j) → ℝ) → Fin (regBlockFibreDim L hNf Λ) → ℝ :=
    fun w i ↦ Fin.append (0 : Fin p₀ → ℝ) w (eS.symm (eO.symm (eF.symm (e i))))
  have hemb : ∀ w : Fin (flatDim D₁ j) → ℝ,
      embedOuterBlockVec L hNf z₀ j n 1 w = embedRegChartVec L hNf Λ (ext w) := fun _ ↦ rfl
  have hbox : ∀ w : Fin (flatDim D₁ j) → ℝ, (∀ i, w i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ i, ext w i ∈ Set.Icc (-r_sf) r_sf := fun w hw i ↦ by
    change Fin.append (0 : Fin p₀ → ℝ) w (eS.symm (eO.symm (eF.symm (e i)))) ∈
      Set.Icc (-r_sf) r_sf
    refine Fin.addCases (motive := fun k ↦
      Fin.append (0 : Fin p₀ → ℝ) w k ∈ Set.Icc (-r_sf) r_sf)
      (fun l ↦ ?_) (fun i' ↦ ?_) (eS.symm (eO.symm (eF.symm (e i))))
    · rw [Fin.append_left]
      exact ⟨by simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; linarith⟩
    · rw [Fin.append_right]
      exact hw i'
  have hnorm : ∑ i, (ext x i - ext x' i) ^ 2 = ∑ i, (x i - x' i) ^ 2 := by
    have h1 : ∑ i, (ext x i - ext x' i) ^ 2 =
        ∑ k : Fin (p₀ + flatDim D₁ j),
          (Fin.append (0 : Fin p₀ → ℝ) x k - Fin.append (0 : Fin p₀ → ℝ) x' k) ^ 2 :=
      Equiv.sum_comp (((e.trans eF.symm).trans eO.symm).trans eS.symm)
        (fun k : Fin (p₀ + flatDim D₁ j) ↦
          (Fin.append (0 : Fin p₀ → ℝ) x k - Fin.append (0 : Fin p₀ → ℝ) x' k) ^ 2)
    rw [h1]
    exact sum_zero_append_sub_sq_kcb x x'
  have hδ0 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (∑ i, (ext x i - ext x' i) ^ 2) := by positivity
  have hlink : ∀ e' : Link4D Nf,
      frobNorm (((blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext x))) e').1.1 -
          ((blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext x'))) e').1.1) ≤
        (3 / 2 : ℝ) * Real.sqrt (∑ i, (ext x i - ext x' i) ^ 2) := fun e' ↦
    chartField_link_frobNorm_sub_le L hNf Λ V_bg hrsf_pos hr_sf (ext x) (ext x')
      (hbox x hx) (hbox x' hx') e'
  have h := abs_stapledLinkAct_trPair_sub_le L A a
    (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext x)))
    (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ (ext x'))) hδ0 hlink ℓ'
  rw [hnorm] at h
  rw [hemb x, hemb x']
  exact h.trans_eq (by ring)

/-! ## Section 1 (`KCB1`). The covariance of two kernel forces at every outside -/

/-- **`KCB1` (`kernelForces_cov_all_outsides`).** THE COVARIANCE OF TWO KERNEL FORCES AT EVERY
    OUTSIDE: root 1197's covariance of a core pickup and an outer pickup, for the link actions
    of the pairings with `A` at the coarse link `(z₀, μ)` and with `A'` at a coarse link `ℓ'`
    whose two blocks lie in the `j + 1` outermost shells of the ball of radius
    `j + (n + 1) + 1 + 1`, with the chart Lipschitz constants `15 |a| ‖A‖`, `15 |a| ‖A'‖` and
    the bounds `|a| entrySum A`, `|a| entrySum A'`. -/
theorem kernelForces_cov_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (j n : ℕ) (ℓ' : Link4D Nc)
        (_hd1 : j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ ℓ'.1 + j)
        (_hd2 : siteInfDist z₀ ℓ'.1 ≤ j + (n + 1) + 1 + 1)
        (_hd3 : j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (shiftSite4D ℓ'.1 ℓ'.2) + j)
        (_hd4 : siteInfDist z₀ (shiftSite4D ℓ'.1 ℓ'.2) ≤ j + (n + 1) + 1 + 1)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((j + (n + 1) + 1) + (D₀ + 4)) →
          S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((j + (n + 1) + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ (j + (n + 1)) / κ
        let C_box := ((15 * |a| * frobNorm A) * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) *
          (15 * |a| * frobNorm A') / κ
        let P := ((2 * (j + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        let Φ' : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A') a (fun e ↦ carrierOnto L (U' e)) ℓ' 1
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ Φ U' * Φ' U') Vc U -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                  Φ Vc U *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                  Φ' Vc U| ≤
            C_box + 2 * ε₁ * (|a| * entrySum A') +
              4 * (|a| * entrySum A) * (|a| * entrySum A') * P := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hcov⟩ :=
    oneRung_core_outerBlock_covariance_all_outsides L ha_pos ha_max
  refine ⟨D₀, c_gain, T_c_max, β_c, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ j n ℓ' hd1 hd2 hd3 hd4 S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ
    A A' a D_0 κ ℓ_c lam₀ ε₁ C_box P Φ Φ'
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := h2.trans (by norm_num)
  exact hcov hNf z₀ j n S hS_ball Vc hTc_nn hTc_le hVc hβ
    (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L A) a U_H ((z₀, μ) : Link4D Nc) 1)
    (fun U_H : Link4D Nf → carrierRange L ↦ stapledLinkAct (trPair L A') a U_H ℓ' 1)
    (B_F := |a| * entrySum A) (B_G := |a| * entrySum A')
    (L_F := 15 * |a| * frobNorm A) (L_H := 15 * |a| * frobNorm A')
    (continuous_stapledLinkAct_fineField (continuous_trPair L A) a ((z₀, μ) : Link4D Nc) 1)
    (continuous_stapledLinkAct_fineField (continuous_trPair L A') a ℓ' 1)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a)) (frobNorm_nonneg A))
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a)) (frobNorm_nonneg A'))
    (fun U_H ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A g) a U_H
      ((z₀, μ) : Link4D Nc) 1)
    (fun U_H ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A' g) a U_H ℓ' 1)
    (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L A) a
      ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
        rcases he with he | he
        · have he' : fineBlock4D hNf e.1 = z₀ := he
          rw [he', siteInfDist_self]
          omega
        · have he' : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
          rw [he']
          exact siteInfDist_shiftSite4D_le_one z₀ μ)) 1)
    (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L A') a ℓ'
      (fun e he ↦ by
        rcases he with he | he
        · exact hU e (by rw [he]; exact hd1) (by rw [he]; exact hd2)
        · exact hU e (by rw [he]; exact hd3) (by rw [he]; exact hd4)) 1)
    (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf (trPair L A) a γ hγ U'
      ((z₀, μ) : Link4D Nc) 1)
    (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf (trPair L A') a γ hγ U' ℓ' 1)
    (fun y y' hy hy' ↦ kernelForce_fatCore_chart_lipschitz L hNf z₀ μ (j + (n + 1)) A a _
      h1 hr16 y y' hy hy')
    (fun x x' hx hx' ↦ kernelForce_outerBlock_chart_lipschitz L hNf z₀ j n ℓ' A' a _
      h1 hr16 x x' hx hx')

/-! ## Section 2 (`KCB2`). The entry of the Hessian kernel at the two links -/

/-- **`KCB2` (`hessKernel_abs_le_twoLinks_inOneBall`).** THE ENTRY OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE AT TWO LINKS OF ONE BALL, at the unit coarse field on every doubled torus
    and for `β ≥ β_c`: for the coarse link `(z₀, μ)` and a coarse link `ℓ'` whose two blocks
    lie in the `j + 1` outermost shells of the ball of radius `j + (n + 1) + 1 + 1`, the entry
    is at most the bound of `KCB1` at `a = a_ker β` and `A = A' = X`. -/
theorem hessKernel_abs_le_twoLinks_inOneBall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (c_gain β_c : ℝ), 0 < c_gain ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (j n : ℕ) (ℓ' : Link4D Nc)
        (_hd1 : j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ ℓ'.1 + j)
        (_hd2 : siteInfDist z₀ ℓ'.1 ≤ j + (n + 1) + 1 + 1)
        (_hd3 : j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (shiftSite4D ℓ'.1 ℓ'.2) + j)
        (_hd4 : siteInfDist z₀ (shiftSite4D ℓ'.1 ℓ'.2) ≤ j + (n + 1) + 1 + 1)
        {β : ℝ} (_hβ : β_c ≤ β) (X : rangeTangent L),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a_ker * β| * frobNorm (X.1 * 1)) *
          chainSlopeConst κ ℓ_c lam₀ (j + (n + 1)) / κ
        let C_box := ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * ℓ_c *
          chainSlopeConst κ ℓ_c 1 n / κ) * (15 * |a_ker * β| * frobNorm (X.1 * 1)) / κ
        let P := ((2 * (j + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) ℓ'| ≤
          C_box + 2 * ε₁ * (|a_ker * β| * entrySum (X.1 * 1)) +
            4 * (|a_ker * β| * entrySum (X.1 * 1)) * (|a_ker * β| * entrySum (X.1 * 1)) *
              P := by
  obtain ⟨D₀, c_gain, T_c_max, β_c, _, hcg, hTc_pos, hβc, hkc⟩ :=
    kernelForces_cov_all_outsides L ha_pos ha_max
  refine ⟨c_gain, β_c, hcg, hβc, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ j n ℓ' hd1 hd2 hd3 hd4 β hβ X D_0 κ ℓ_c lam₀ ε₁ C_box P
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  have hcov := hkc hNf z₀ μ j n ℓ' hd1 hd2 hd3 hd4 (fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun _ ↦ 1) (T_c := 0) le_rfl hTc_pos.le (fun P_c _ ↦ hplaq P_c) hβ (X.1 * 1) (X.1 * 1)
    (a_ker * β) (fun _ ↦ 1)
  have hne : ℓ' ≠ ((z₀, μ) : Link4D Nc) := by
    intro h
    have h0 : siteInfDist z₀ ℓ'.1 = 0 := by
      rw [h]
      exact siteInfDist_self z₀
    omega
  have hs1 : (simpleGroupOneParamRegular L X).s₁ = trPair L (X.1 * 1) := rfl
  have hc : ∀ ℓ : Link4D Nc, Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H ℓ 1) := fun ℓ ↦
    continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β) ℓ 1
  have hprod_c : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1 *
        stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H ℓ' 1) :=
    (hc ((z₀, μ) : Link4D Nc)).mul (hc ℓ')
  rw [hessKernel_eq, hs1, ite_eq_right hne, zero_mul, sub_zero, abs_neg,
    softFibreMean_matrixRange_eq_oneRung L (a_ker * β) β hprod_c (fun _ ↦ 1),
    softFibreMean_matrixRange_eq_oneRung L (a_ker * β) β (hc ((z₀, μ) : Link4D Nc))
      (fun _ ↦ 1),
    softFibreMean_matrixRange_eq_oneRung L (a_ker * β) β (hc ℓ') (fun _ ↦ 1)]
  exact hcov

end

end Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
