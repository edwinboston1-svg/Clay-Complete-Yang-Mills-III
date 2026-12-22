/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D
/-!
# The second variation at a coarse link of the mean of the plaquette deficits of a region

Namespace
`Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D`.

## What it binds

The second variation, along a one-parameter subgroup at one coarse link, of the mean of a sum of
local terms on the clean ball with no size of the ball (root 2009), the Lipschitz constant of a
plaquette term in the chart coordinates of a region
(`centreBlock_plaquette_lipschitz_and_deficit_sq_mgf`), the chart vector of an outer block
(`embedOuterBlockVec`, root 1195) and the split of a flat vector into its outermost layer and the
rest (`flatSplitOutVec`).

## What it proves

1. `pickOf`, `pickOf_mem`, `sum_range_card_pickOf`, `card_filter_range_pickOf`: a finite set with
   a given member is listed by the naturals below its number of members; a sum over the set is
   the sum over the list, and the number of the members with a property is the number of the
   places of the list with it.
2. `concentricBall_second_variation_along_oneParam_family_le`: the statement of root 2009 with the
   index type of the family of local terms bound after the lattice, so that the family may be
   indexed by objects of the lattice (plaquettes, links, sites). The radius `r_0` is the radius
   of root 2009 at the index type of the naturals.
3. `sum_sq_flatSplitOutVec_zero_sub`, `flatSplitOutVec_zero_mem_Icc`: the extension by zero of a
   vector of the outermost layer keeps the Euclidean distance of two vectors and the box.
4. `plaquette_outerBlock_chart_lipschitz`: for every fine plaquette `p`, every background and all
   numbers of shells `j`, `n`, the plaquette function `Re tr` of the holonomy of `p` at the chart
   field of an outer block is Lipschitz in the chart coordinates of the block with the constant
   `6 * sqrt d`, on the box of a radius `r_sf` with `sqrt (blockFibreLieDim L) * r_sf <= 1 / 16`.
5. `abs_repDim_sub_matrixPlaq_le`: the deficit `d - Re tr u` of a member of the matrix range is
   at most `d + entrySum 1` in absolute value.
6. `concentricBall_second_variation_of_plaquetteDeficits_le`: on the chart of the clean ball of a
   radius `M` around a coarse site `z₀`, along a curve of coarse fields that moves the link
   `(z₀, μ)` alone with the link matrix `v₀ exp (s X)`: for a finite set `P` of fine plaquettes,
   each with numbers of shells `jj p`, `nn p`, `M = jj p + (nn p + 1) + 1 + 1`, whose three
   corner sites that carry its links lie in blocks at a distance between `M - jj p` and `M` from
   `z₀`, and with at most `Nn (k + 1) ^ q` plaquettes at each number `k = nn p`: the second
   difference of the box mean of the sum of the deficits `d - Re tr U_p` over `P` is at most
   `(60 |a| ‖X‖² + 240 d² |a|² ‖X‖²) l_c (l_c / kappa) / kappa * (6 sqrt d) / kappa * Nn *
   shellConst q theta * t ^ 2`, `a = a_ker beta`, `theta = sqrt (l_c ^ 2 / (l_c ^ 2 + kappa ^ 2))`.
   No radius of the ball and no number of plaquettes enters the bound.

## The field it works towards

The action of a region is its coupling times the sum of the deficits of its plaquettes, so the
response of the stiffness of a coarse link to a dial of the fine weight in a region is the second
variation in that link of the mean of the sum of the deficits. The statement bounds the part of
that response that comes from the plaquettes at least three shells from the link. It works
towards the dial share errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and,
through them, the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Statements 1, 3 and 5 hold for every finite set, every sequence of dimensions and every member of
the matrix range. Statements 2, 4 and 6 hold for every compact connected simple Lie group on the
four-dimensional periodic lattices with the fine sides twice the coarse sides, under the
hypotheses of root 2009 on the clean ball.
-/

set_option autoImplicit false

namespace Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D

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
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D

noncomputable section

/-! ## Section 1. A finite set listed by the naturals below its number of members -/

/-- The member of a finite set at a place of its list, and a given member at the places past
    the end of the list. -/
def pickOf {ι : Type*} (I : Finset ι) (d : ι) (i : ℕ) : ι :=
  if h : i < I.card then (I.equivFin.symm ⟨i, h⟩).1 else d

/-- Every place of the list holds a member of the set, when the given member is one. -/
theorem pickOf_mem {ι : Type*} {I : Finset ι} {d : ι} (hd : d ∈ I) (i : ℕ) :
    pickOf I d i ∈ I := by
  unfold pickOf
  split_ifs with h
  · exact (I.equivFin.symm ⟨i, h⟩).2
  · exact hd

/-- A sum over a finite set is the sum over its list. -/
theorem sum_range_card_pickOf {ι : Type*} (I : Finset ι) (d : ι) {M : Type*}
    [AddCommMonoid M] (g : ι → M) :
    ∑ i ∈ Finset.range I.card, g (pickOf I d i) = ∑ i ∈ I, g i := by
  have h1 : ∀ i : Fin I.card, g (pickOf I d i) = g (I.equivFin.symm i).1 := fun i ↦ by
    unfold pickOf
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  calc ∑ i ∈ Finset.range I.card, g (pickOf I d i)
      = ∑ i : Fin I.card, g (pickOf I d i) := Finset.sum_range (fun i ↦ g (pickOf I d i))
    _ = ∑ i : Fin I.card, g (I.equivFin.symm i).1 := Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ∑ x : I, g x.1 := Equiv.sum_comp I.equivFin.symm (fun x : I ↦ g x.1)
    _ = ∑ i ∈ I, g i := Finset.sum_coe_sort I g

/-- The number of the members with a property is the number of the places of the list whose
    member has it. -/
theorem card_filter_range_pickOf {ι : Type*} (I : Finset ι) (d : ι) (pr : ι → Prop)
    [DecidablePred pr] :
    ((Finset.range I.card).filter fun i ↦ pr (pickOf I d i)).card = (I.filter pr).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_range_card_pickOf I d (fun i ↦ if pr i then 1 else 0)

/-! ## Section 2. The index type of the family bound after the lattice -/

/-- **The second variation over a region for a family indexed by any type.** The statement
    of root 2009 with the index type of the family of local terms bound after the lattice. -/
theorem concentricBall_second_variation_along_oneParam_family_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (M : ℕ)
        {a_ker β r_sf r_plaq r_align t Lmax Nn : ℝ} {p : ℕ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (Vc : ℝ → Link4D Nc → G) (v₀ : carrierRange L) (X : rangeTangent L)
        {ι : Type} (I : Finset ι) (jj nn : ι → ℕ)
        (Ψ : ι → (Link4D Nf → carrierRange L) → ℝ) (LH aG : ι → ℝ),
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
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 M) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 M),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ (s : ℝ) (ℓ : Link4D Nc), ℓ ≠ ((z₀, μ) : Link4D Nc) → Vc s ℓ = Vc 0 ℓ) →
        (∀ s : ℝ, carrierOnto L (Vc s ((z₀, μ) : Link4D Nc)) = v₀ * oneParam L X s) →
        t * frobNorm X.1 ≤ 1 / 2 →
        0 ≤ t →
        (∀ i ∈ I, M = jj i + (nn i + 1) + 1 + 1) →
        (∀ i ∈ I, Continuous (Ψ i)) → (∀ i ∈ I, 0 ≤ LH i) →
        (∀ i ∈ I, ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            M ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + jj i →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ M →
            U₁ e = U₂ e) →
          Ψ i U₁ = Ψ i U₂) →
        (∀ i ∈ I, ∀ U : Link4D Nf → carrierRange L, |Ψ i U| ≤ aG i) →
        (∀ i ∈ I, ∀ x x' : Fin (flatDim (coalesceFatDim
            (annulusShellDim4D L hNf z₀ 0 (jj i + (nn i + 1) + 1 + 1))
            (jj i + (nn i + 1)) 1) (jj i)) → ℝ,
          (∀ k, x k ∈ Set.Icc (-r_sf) r_sf) → (∀ k, x' k ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ i (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ (fun _ ↦ 1)))
                (embedOuterBlockVec L hNf z₀ (jj i) (nn i) 1 x)) -
              Ψ i (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ (fun _ ↦ 1)))
                (embedOuterBlockVec L hNf z₀ (jj i) (nn i) 1 x'))| ≤
            LH i * Real.sqrt (∑ k, (x k - x' k) ^ 2)) →
        (∀ i ∈ I, LH i ≤ Lmax) → 0 ≤ Lmax → 0 ≤ Nn →
        (∀ k : ℕ, ((I.filter fun i ↦ nn i = k).card : ℝ) ≤ Nn * ((k : ℝ) + 1) ^ p) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc t))
              (fun x ↦ ∑ i ∈ I, Ψ i (fld x)) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (-t)))
              (fun x ↦ ∑ i ∈ I, Ψ i (fld x)) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc 0))
              (fun x ↦ ∑ i ∈ I, Ψ i (fld x))| ≤
          (((15 * |a_ker * β| * (4 * frobNorm X.1 ^ 2) +
                4 * (|a_ker * β| * ((L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1))) *
                  (15 * |a_ker * β| * (2 * frobNorm X.1))) *
              ℓ_c * (ℓ_c / κ) / κ * Lmax / κ) * Nn *
            shellConst p (Real.sqrt (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)))) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hreg⟩ :=
    concentricBall_second_variation_along_oneParam_region_le L (ι := ℕ)
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t Lmax Nn p
    W_bg_Λ W_out Vc v₀ X ι I jj nn Ψ LH aG
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi hΨc hLH hΨloc hΨb hΨlip hLmax hLmax0 hNn hcard
  rcases I.eq_empty_or_nonempty with hI | ⟨d, hd⟩
  · -- the empty family
    subst hI
    have h := hreg hNf z₀ μ M (Lmax := Lmax) (Nn := Nn) (p := p) W_bg_Λ W_out Vc v₀ X
      (∅ : Finset ℕ) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
      hoff hcurve hX ht
      (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi)
      (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi)
      (fun i hi ↦ by simp at hi) hLmax0 hNn
      (fun k ↦ by
        simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hNn (pow_nonneg (by positivity) p))
    simpa only [Finset.sum_empty] using h
  · -- the family listed by the naturals below its number of members
    have hpick : ∀ i : ℕ, pickOf I d i ∈ I := pickOf_mem hd
    have h := hreg hNf z₀ μ M (Lmax := Lmax) (Nn := Nn) (p := p) W_bg_Λ W_out Vc v₀ X
      (Finset.range I.card)
      (fun i ↦ jj (pickOf I d i)) (fun i ↦ nn (pickOf I d i)) (fun i ↦ Ψ (pickOf I d i))
      (fun i ↦ LH (pickOf I d i)) (fun i ↦ aG (pickOf I d i))
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
      hoff hcurve hX ht
      (fun i _ ↦ hMi _ (hpick i)) (fun i _ ↦ hΨc _ (hpick i)) (fun i _ ↦ hLH _ (hpick i))
      (fun i _ ↦ hΨloc _ (hpick i)) (fun i _ ↦ hΨb _ (hpick i))
      (fun i _ ↦ hΨlip _ (hpick i)) (fun i _ ↦ hLmax _ (hpick i)) hLmax0 hNn
      (fun k ↦ (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
        (card_filter_range_pickOf I d (fun i ↦ nn i = k)))).trans (hcard k))
    have hs : ∀ U : Link4D Nf → carrierRange L,
        ∑ i ∈ Finset.range I.card, Ψ (pickOf I d i) U = ∑ i ∈ I, Ψ i U :=
      fun U ↦ sum_range_card_pickOf I d (fun i ↦ Ψ i U)
    simpa only [hs] using h

/-! ## Section 3. The plaquette function at the chart field of an outer block -/

/-- The split vector at the image of a place of the appended index is the appended vector. -/
theorem flatSplitOutVec_apply_equiv (D : ℕ → ℕ) (m : ℕ)
    (w : Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ) (x₀ : Fin (D 0) → ℝ)
    (q : Fin (flatDim (fun k ↦ D (k + 1)) m + D 0)) :
    flatSplitOutVec D m w x₀ (flatSplitOutEquiv D m q) = Fin.append w x₀ q := by
  change Fin.append w x₀ ((flatSplitOutEquiv D m).symm (flatSplitOutEquiv D m q)) =
    Fin.append w x₀ q
  rw [Equiv.symm_apply_apply]

/-- The extension by zero of a vector of the outermost layer keeps the Euclidean distance of
    two vectors. -/
theorem sum_sq_flatSplitOutVec_zero_sub (D : ℕ → ℕ) (m : ℕ) (x x' : Fin (D 0) → ℝ) :
    ∑ idx : Fin (flatDim D (m + 1)),
        (flatSplitOutVec D m 0 x idx - flatSplitOutVec D m 0 x' idx) ^ 2 =
      ∑ k : Fin (D 0), (x k - x' k) ^ 2 := by
  have hL : ∀ i : Fin (flatDim (fun k ↦ D (k + 1)) m),
      (flatSplitOutVec D m 0 x (flatSplitOutEquiv D m (Fin.castAdd (D 0) i)) -
        flatSplitOutVec D m 0 x' (flatSplitOutEquiv D m (Fin.castAdd (D 0) i))) ^ 2 =
        (0 : ℝ) := fun i ↦ by
    rw [flatSplitOutVec_apply_equiv, flatSplitOutVec_apply_equiv, Fin.append_left,
      Fin.append_left, sub_self]
    norm_num
  have hR : ∀ k : Fin (D 0),
      (flatSplitOutVec D m 0 x
          (flatSplitOutEquiv D m (Fin.natAdd (flatDim (fun k ↦ D (k + 1)) m) k)) -
        flatSplitOutVec D m 0 x'
          (flatSplitOutEquiv D m (Fin.natAdd (flatDim (fun k ↦ D (k + 1)) m) k))) ^ 2 =
        (x k - x' k) ^ 2 := fun k ↦ by
    rw [flatSplitOutVec_apply_equiv, flatSplitOutVec_apply_equiv, Fin.append_right,
      Fin.append_right]
  calc ∑ idx : Fin (flatDim D (m + 1)),
        (flatSplitOutVec D m 0 x idx - flatSplitOutVec D m 0 x' idx) ^ 2
      = ∑ i : Fin (flatDim (fun k ↦ D (k + 1)) m + D 0),
          (flatSplitOutVec D m 0 x (flatSplitOutEquiv D m i) -
            flatSplitOutVec D m 0 x' (flatSplitOutEquiv D m i)) ^ 2 :=
        (Equiv.sum_comp (flatSplitOutEquiv D m)
          (fun idx ↦ (flatSplitOutVec D m 0 x idx - flatSplitOutVec D m 0 x' idx) ^ 2)).symm
    _ = ∑ i : Fin (flatDim (fun k ↦ D (k + 1)) m),
          (flatSplitOutVec D m 0 x (flatSplitOutEquiv D m (Fin.castAdd (D 0) i)) -
            flatSplitOutVec D m 0 x' (flatSplitOutEquiv D m (Fin.castAdd (D 0) i))) ^ 2 +
        ∑ k : Fin (D 0),
          (flatSplitOutVec D m 0 x
              (flatSplitOutEquiv D m (Fin.natAdd (flatDim (fun k ↦ D (k + 1)) m) k)) -
            flatSplitOutVec D m 0 x'
              (flatSplitOutEquiv D m (Fin.natAdd (flatDim (fun k ↦ D (k + 1)) m) k))) ^ 2 :=
        Fin.sum_univ_add _
    _ = ∑ _i : Fin (flatDim (fun k ↦ D (k + 1)) m), (0 : ℝ) +
        ∑ k : Fin (D 0), (x k - x' k) ^ 2 :=
        congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hL i)
          (Finset.sum_congr rfl fun k _ ↦ hR k)
    _ = ∑ k : Fin (D 0), (x k - x' k) ^ 2 := by rw [Finset.sum_const_zero, zero_add]

/-- The extension by zero of a vector of the outermost layer in the box is in the box. -/
theorem flatSplitOutVec_zero_mem_Icc (D : ℕ → ℕ) (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : Fin (D 0) → ℝ) (hx : ∀ k, x k ∈ Set.Icc (-r) r) (idx : Fin (flatDim D (m + 1))) :
    flatSplitOutVec D m 0 x idx ∈ Set.Icc (-r) r := by
  obtain ⟨q, rfl⟩ := (flatSplitOutEquiv D m).surjective idx
  rw [flatSplitOutVec_apply_equiv]
  induction q using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact ⟨by simpa using hr, by simpa using hr⟩
  | right k =>
    rw [Fin.append_right]
    exact hx k

/-- **The plaquette function at the chart field of an outer block is Lipschitz in the chart
    coordinates of the block, with the constant `6 √d`.** For every fine plaquette, every
    background and all numbers of shells. -/
theorem plaquette_outerBlock_chart_lipschitz
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (j n : ℕ)
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (x x' : Fin (flatDim (coalesceFatDim
      (annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)) (j + (n + 1)) 1) j) → ℝ)
    (hx : ∀ k, x k ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ k, x' k ∈ Set.Icc (-r_sf) r_sf) :
    |matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
          (embedOuterBlockVec L hNf z₀ j n 1 x)) p) -
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
          (embedOuterBlockVec L hNf z₀ j n 1 x')) p)| ≤
      (6 * Real.sqrt (L.repDim : ℝ)) * Real.sqrt (∑ k, (x k - x' k) ^ 2) := by
  let M_tot := j + (n + 1) + 1 + 1
  let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
  let D := annulusShellDim4D L hNf z₀ 0 M_tot
  let D₁ := coalesceFatDim D (j + (n + 1)) 1
  let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
  let eF := coalesceFatEquiv D (j + (n + 1)) 1
  let eO := outerBlockEquiv D₁ j (n + 2)
  let F : (Fin (flatDim D₁ j) → ℝ) → Fin (flatDim (outerBlockDim D₁ j) (n + 1 + 1)) → ℝ :=
    fun w ↦ flatSplitOutVec (outerBlockDim D₁ j) (n + 1)
      (0 : Fin (flatDim (fun k ↦ outerBlockDim D₁ j (k + 1)) (n + 1)) → ℝ) w
  let y : (Fin (flatDim D₁ j) → ℝ) → Fin (regBlockFibreDim L hNf Λ_ann) → ℝ :=
    fun w i ↦ F w (eO.symm (eF.symm (e i)))
  have hbox : ∀ w : Fin (flatDim D₁ j) → ℝ, (∀ k, w k ∈ Set.Icc (-r_sf) r_sf) →
      ∀ i, y w i ∈ Set.Icc (-r_sf) r_sf := fun w hw i ↦
    flatSplitOutVec_zero_mem_Icc (outerBlockDim D₁ j) (n + 1) hrsf_pos.le w hw _
  have hsum : ∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (y x i - y x' i) ^ 2 =
      ∑ k, (x k - x' k) ^ 2 := by
    have h1 := Equiv.sum_comp e
      (fun b ↦ (F x (eO.symm (eF.symm b)) - F x' (eO.symm (eF.symm b))) ^ 2)
    have h2 := Equiv.sum_comp eF.symm
      (fun c ↦ (F x (eO.symm c) - F x' (eO.symm c)) ^ 2)
    have h3 := Equiv.sum_comp eO.symm (fun idx ↦ (F x idx - F x' idx) ^ 2)
    exact h1.trans (h2.trans (h3.trans
      (sum_sq_flatSplitOutVec_zero_sub (outerBlockDim D₁ j) (n + 1) x x')))
  obtain ⟨-, -, hlip, -⟩ :=
    centreBlock_plaquette_lipschitz_and_deficit_sq_mgf L hNf Λ_ann V_bg p hrsf_pos hr_sf
  exact (hlip (y x) (y x') (hbox x hx) (hbox x' hx')).1.trans
    (le_of_eq (congrArg (fun s ↦ 6 * Real.sqrt (L.repDim : ℝ) * Real.sqrt s) hsum))

/-- The deficit of a member of the matrix range is at most `d + entrySum 1` in absolute
    value. -/
theorem abs_repDim_sub_matrixPlaq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (u : carrierRange L) :
    |(L.repDim : ℝ) - matrixPlaq L u| ≤
      (L.repDim : ℝ) + entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
  have h1 : |matrixPlaq L u| ≤ entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
    rw [matrixPlaq_eq_trPair (L := L) u]
    exact abs_trPair_le L 1 u
  have h0 : (0 : ℝ) ≤ (L.repDim : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ## Section 4. The plaquette deficits of a region -/

/-- **The second variation at a coarse link of the mean of the plaquette deficits of a
    region.** For a finite set of fine plaquettes at least three shells from the link, with
    at most `Nn (k + 1) ^ q` of them at each number of shells: no radius of the ball and no
    number of plaquettes enters the bound. -/
theorem concentricBall_second_variation_of_plaquetteDeficits_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (M : ℕ)
        {a_ker β r_sf r_plaq r_align t Nn : ℝ} {q : ℕ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (Vc : ℝ → Link4D Nc → G) (v₀ : carrierRange L) (X : rangeTangent L)
        (P : Finset (Plaquette4D Nf)) (jj nn : Plaquette4D Nf → ℕ),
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
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 M) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 M),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ (s : ℝ) (ℓ : Link4D Nc), ℓ ≠ ((z₀, μ) : Link4D Nc) → Vc s ℓ = Vc 0 ℓ) →
        (∀ s : ℝ, carrierOnto L (Vc s ((z₀, μ) : Link4D Nc)) = v₀ * oneParam L X s) →
        t * frobNorm X.1 ≤ 1 / 2 →
        0 ≤ t →
        (∀ p ∈ P, M = jj p + (nn p + 1) + 1 + 1) →
        (∀ p ∈ P, ∀ s : Site4D Nf,
          s = p.1 ∨ s = shiftSite4D p.1 p.2.1.1 ∨ s = shiftSite4D p.1 p.2.1.2 →
          M ≤ siteInfDist z₀ (fineBlock4D hNf s) + jj p ∧
            siteInfDist z₀ (fineBlock4D hNf s) ≤ M) →
        0 ≤ Nn →
        (∀ k : ℕ, ((P.filter fun p ↦ nn p = k).card : ℝ) ≤ Nn * ((k : ℝ) + 1) ^ q) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc t))
              (fun x ↦ ∑ p ∈ P,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p))) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (-t)))
              (fun x ↦ ∑ p ∈ P,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p))) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc 0))
              (fun x ↦ ∑ p ∈ P,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p)))| ≤
          (((15 * |a_ker * β| * (4 * frobNorm X.1 ^ 2) +
                4 * (|a_ker * β| * ((L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1))) *
                  (15 * |a_ker * β| * (2 * frobNorm X.1))) *
              ℓ_c * (ℓ_c / κ) / κ * (6 * Real.sqrt (L.repDim : ℝ)) / κ) * Nn *
            shellConst q (Real.sqrt (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)))) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hreg⟩ :=
    concentricBall_second_variation_along_oneParam_family_le L
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t Nn q
    W_bg_Λ W_out Vc v₀ X P jj nn
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi hsites hNn hcard
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := by linarith
  have key : ∀ a b c : ℝ, |(c - a) - (c - b)| = |a - b| := fun a b c ↦ by
    rw [show (c - a) - (c - b) = -(a - b) by ring, abs_neg]
  exact hreg hNf z₀ μ M (Lmax := 6 * Real.sqrt (L.repDim : ℝ)) (Nn := Nn) (p := q)
    W_bg_Λ W_out Vc v₀ X P jj nn
    (fun p U ↦ (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))
    (fun _ ↦ 6 * Real.sqrt (L.repDim : ℝ))
    (fun _ ↦ (L.repDim : ℝ) + entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi
    (fun p _ ↦ continuous_const.sub
      ((continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D (carrierRange L) p)))
    (fun _ _ ↦ by positivity)
    (fun p hp {U₁ U₂} hU ↦ by
      have hs := hsites p hp
      have e1 := hU (p.1, p.2.1.1) (hs p.1 (Or.inl rfl)).1 (hs p.1 (Or.inl rfl)).2
      have e2 := hU (shiftSite4D p.1 p.2.1.1, p.2.1.2)
        (hs _ (Or.inr (Or.inl rfl))).1 (hs _ (Or.inr (Or.inl rfl))).2
      have e3 := hU (shiftSite4D p.1 p.2.1.2, p.2.1.1)
        (hs _ (Or.inr (Or.inr rfl))).1 (hs _ (Or.inr (Or.inr rfl))).2
      have e4 := hU (p.1, p.2.1.2) (hs p.1 (Or.inl rfl)).1 (hs p.1 (Or.inl rfl)).2
      have hh : plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
        unfold plaquetteHolonomy4D
        simp only [e1, e2, e3, e4]
      rw [hh])
    (fun p _ U ↦ abs_repDim_sub_matrixPlaq_le L (plaquetteHolonomy4D U p))
    (fun p _ x x' hx hx' ↦ (key _ _ _).trans_le
      (plaquette_outerBlock_chart_lipschitz L hNf z₀ (jj p) (nn p) _ p hrsf_pos hr16
        x x' hx hx'))
    (fun _ _ ↦ le_rfl) (by positivity) hNn hcard

end

end Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D
