/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D

/-!
# The regional chart coordinates of the links of the shells of a ring group, and the covariance
# of two functions of the chart that read the inner and the outer shells

Namespace
`Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The relabelling `puncturedChartEquivFlatDim` of the regional chart of a punctured ring group
onto the flat box of its shells and the pair relabelling `annulusCoordPairEquiv4D` of a chart
coordinate as a non-tree link of the region and a coordinate of the Lie algebra; the statement
of the module of the punctured shell rule that a flat vector, read at the coordinate of a link
of the shell `k`, is its layer `k` (`puncturedOuterPairEquiv_reads_flatLayerProj`, opened
private); the layers by positions (`flatLayerProj_congr_of_inner`,
`flatLayerProj_congr_of_outer`, root 2154); the decay of the covariance by positions on the
chart (`puncturedChartLaw_boxCov_inner_outer_le_sharp`, root 2151); the embedding
`embedRegChartVec` of a regional chart vector in the chart of the whole lattice with its slices
(`coordBlockSlice_embedRegChartVec_in`, `coordBlockSlice_embedRegChartVec_out`).

## What it proves

1. `puncturedChart_apply_eq_outerPair`: the relabelling onto the flat box at the coordinate of
   a link is the relabelling of the pairs of the outer shells.
   `puncturedCoord_eq_of_inner`, `puncturedCoord_eq_of_outer`: WHERE THE COORDINATES OF A LINK
   SIT. Two flat vectors that agree on the inner positions (`i + flatDim D N' < flatDim D n`)
   agree at every chart coordinate of every non-tree link of the region whose block lies at a
   distance `d` from `z₀` with `d + N' < r_in + n`; two that agree on the outer positions
   (`flatDim D n ≤ i + flatDim D j`) agree at the coordinates of the links with
   `r_in + n ≤ d + j`.
2. `puncturedChartLaw_boxCov_innerLinks_outerLinks_le_sharp`: THE COVARIANCE OF TWO FUNCTIONS
   OF THE REGIONAL CHART. For a group with `SharpChartConvexity`, on the ring group of the
   shells `0, …, j + (n + 1) + 1 + (rc + 1)` at one clean exterior, with `0 < a_ker ≤ 1`,
   `a_ker β ≥ 4` and `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18`: a continuous
   function `φ` of the regional chart vector that reads the coordinates of the links of the
   blocks at a distance at most `r_in + (rc + 1)` from `z₀` alone, and a continuous function
   `ψ` that reads the coordinates of the links of the blocks at a distance `d` with
   `r_in + (j + (n + 1) + 1 + (rc + 1)) ≤ d + j` alone, `L_F`- and `L_G`-Lipschitz on the chart
   box, have under the chart law a covariance of at most
   `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_G / κ`.
3. `regionalTerm_congr_of_slices`: A TERM OF THE CHART OF THE WHOLE LATTICE, READ ON THE
   REGION. A function of the chart vector of the whole lattice that reads the slices of a set
   of non-tree links alone, composed with the embedding of the regional chart vector, takes the
   same value at two regional vectors that agree at the coordinates of the links of the set
   that lie in the region.

## Its place

Root 2154 is statement 2 for functions of the fine field. The terms of the dilation defect of
a chart potential (root 2141) are functions of the chart vector that are not functions of the
fine field at that vector: they hold the field at the dilated vector, the linear parts, and the
Jacobian of the exponential chart at the coordinates of one link. Statement 2 takes them, with
statement 3 for a term written on the chart of the whole lattice. It works towards the
hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1, 3: every compact connected simple Lie group, every punctured ring group (3: every region).
2: groups with `SharpChartConvexity` (SU(2): `su2_sharpChartConvexity`, root 2132); punctured
ring groups with a clean collar; `0 < a_ker ≤ 1`, `a_ker β ≥ 4`.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D

open private puncturedOuterShells4D puncturedOuterShells4D_top puncturedOuterPairToFlatEquiv
  puncturedOuterPairEquiv_reads_flatLayerProj from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. Where the chart coordinates of a link sit in the flat box -/

/-- The relabelling of the regional chart onto the flat box, at the coordinate of a link, is
    the relabelling of the pairs of the outer shells. -/
theorem puncturedChart_apply_eq_outerPair (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H))
    (hout : fineBlock4D hNf u.1.1.1 ∈ puncturedOuterShells4D z₀ r_in n H n)
    (r : Fin (blockFibreLieDim L)) :
    puncturedChartEquivFlatDim L hNf z₀ r_in n H
        (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r)) =
      puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H n (⟨u.1, hout⟩, r) := by
  dsimp [puncturedChartEquivFlatDim]
  rw [(annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H)).symm_apply_apply]
  rfl

/-- **THE COORDINATES OF THE LINKS OF THE INNER SHELLS SIT IN THE INNER POSITIONS.** On a
    punctured ring group of the shells `0, …, n`, two flat vectors that agree on the positions
    `i` with `i + flatDim D N' < flatDim D n` agree at every chart coordinate of every non-tree
    link of the region whose block lies at a distance `d` from `z₀` with
    `d + N' < r_in + n`. -/
theorem puncturedCoord_eq_of_inner (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (N' : ℕ)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (h : ∀ i : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n),
      i.val + flatDim (puncturedShellDim4D L hNf z₀ r_in n H) N' <
        flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n → z i = z' i)
    (u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H))
    (hd : siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + N' < r_in + n)
    (r : Fin (blockFibreLieDim L)) :
    z (puncturedChartEquivFlatDim L hNf z₀ r_in n H
        (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r))) =
      z' (puncturedChartEquivFlatDim L hNf z₀ r_in n H
        (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r))) := by
  obtain ⟨hr1, hr2, hshell⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H u.2
  have hu' : fineBlock4D hNf u.1.1.1 ∈ concentricBlockAnnulus4D z₀ r_in n \ H := u.2
  have hH : fineBlock4D hNf u.1.1.1 ∉ H := (Finset.mem_sdiff.mp hu').2
  have hk_le : r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ≤ n := by omega
  have hsh_p : fineBlock4D hNf u.1.1.1 ∈ puncturedShell4D z₀ r_in n H
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1)) :=
    Finset.mem_sdiff.mpr ⟨hshell, hH⟩
  have hout_p : fineBlock4D hNf u.1.1.1 ∈ puncturedOuterShells4D z₀ r_in n H n := by
    rw [puncturedOuterShells4D_top z₀ r_in n H]
    exact u.2
  rw [puncturedChart_apply_eq_outerPair L hNf z₀ r_in n H u hout_p r,
    puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z _ hk_le u.1 hsh_p
      hout_p r,
    puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z' _ hk_le u.1 hsh_p
      hout_p r,
    flatLayerProj_congr_of_inner (puncturedShellDim4D L hNf z₀ r_in n H) n z z' N'
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1)) (by omega) hk_le h]

/-- **THE COORDINATES OF THE LINKS OF THE OUTER SHELLS SIT IN THE OUTER POSITIONS.** On a
    punctured ring group of the shells `0, …, n`, two flat vectors that agree on the positions
    `i` with `flatDim D n ≤ i + flatDim D j`, `j ≤ n`, agree at every chart coordinate of every
    non-tree link of the region whose block lies at a distance `d` from `z₀` with
    `r_in + n ≤ d + j`. -/
theorem puncturedCoord_eq_of_outer (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (j : ℕ) (hj : j ≤ n)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (h : ∀ i : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n),
      flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n ≤
        i.val + flatDim (puncturedShellDim4D L hNf z₀ r_in n H) j → z i = z' i)
    (u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H))
    (hd : r_in + n ≤ siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + j)
    (r : Fin (blockFibreLieDim L)) :
    z (puncturedChartEquivFlatDim L hNf z₀ r_in n H
        (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r))) =
      z' (puncturedChartEquivFlatDim L hNf z₀ r_in n H
        (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r))) := by
  obtain ⟨hr1, hr2, hshell⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H u.2
  have hu' : fineBlock4D hNf u.1.1.1 ∈ concentricBlockAnnulus4D z₀ r_in n \ H := u.2
  have hH : fineBlock4D hNf u.1.1.1 ∉ H := (Finset.mem_sdiff.mp hu').2
  have hk_le : r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ≤ n := by omega
  have hsh_p : fineBlock4D hNf u.1.1.1 ∈ puncturedShell4D z₀ r_in n H
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1)) :=
    Finset.mem_sdiff.mpr ⟨hshell, hH⟩
  have hout_p : fineBlock4D hNf u.1.1.1 ∈ puncturedOuterShells4D z₀ r_in n H n := by
    rw [puncturedOuterShells4D_top z₀ r_in n H]
    exact u.2
  rw [puncturedChart_apply_eq_outerPair L hNf z₀ r_in n H u hout_p r,
    puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z _ hk_le u.1 hsh_p
      hout_p r,
    puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z' _ hk_le u.1 hsh_p
      hout_p r,
    flatLayerProj_congr_of_outer (puncturedShellDim4D L hNf z₀ r_in n H) n z z' j
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1)) (by omega) hj h]

/-! ## Section 2. The covariance of two functions of the regional chart -/

/-- **THE COVARIANCE OF A FUNCTION OF THE CHART THAT READS THE INNER SHELLS AND ONE THAT READS
    THE OUTER SHELLS, AT A SHARPNESS OF THE ORDER ONE.** For a group with
    `SharpChartConvexity`, on the ring group of the shells `0, …, j + (n + 1) + 1 + (rc + 1)`
    at one clean exterior: a continuous function `φ` of the regional chart vector that reads the
    coordinates of the links of the blocks at a distance at most `r_in + (rc + 1)` from `z₀`
    alone and a continuous function `ψ` that reads the coordinates of the links of the blocks
    at a distance `d` with `r_in + (j + (n + 1) + 1 + (rc + 1)) ≤ d + j` alone, `L_F`- and
    `L_G`-Lipschitz on the chart box, have under the chart law a covariance of at most
    `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_G / κ`. -/
theorem puncturedChartLaw_boxCov_innerLinks_outerLinks_le_sharp
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in j n rc : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align L_F L_G : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf
          (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 → 4 ≤ a_ker * β →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1
                (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) W_bg W_out))
                p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc
            (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H) W_bg W_out))
                  ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_p := puncturedAnnulus4D z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
        let N_ch := regBlockFibreDim L hNf Λ_p
        ∀ {φ ψ : (Fin N_ch → ℝ) → ℝ}, Continuous φ → Continuous ψ →
        0 ≤ L_F → 0 ≤ L_G →
        (∀ x x' : Fin N_ch → ℝ,
          (∀ u : NonTreeIn4D Nc Nf hNf Λ_p,
            siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ≤ r_in + (rc + 1) →
            ∀ r : Fin (blockFibreLieDim L),
              x (annulusCoordPairEquiv4D L hNf Λ_p (u, r)) =
                x' (annulusCoordPairEquiv4D L hNf Λ_p (u, r))) →
          φ x = φ x') →
        (∀ x x' : Fin N_ch → ℝ,
          (∀ u : NonTreeIn4D Nc Nf hNf Λ_p,
            r_in + (j + (n + 1) + 1 + (rc + 1)) ≤
              siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + j →
            ∀ r : Fin (blockFibreLieDim L),
              x (annulusCoordPairEquiv4D L hNf Λ_p (u, r)) =
                x' (annulusCoordPairEquiv4D L hNf Λ_p (u, r))) →
          ψ x = ψ x') →
        (∀ x x' : Fin N_ch → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |φ x - φ x'| ≤ L_F * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        (∀ x x' : Fin N_ch → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |ψ x - ψ x'| ≤ L_G * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        |boxCov N_ch (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out V) φ ψ| ≤
          (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_G / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hcov⟩ :=
    puncturedChartLaw_boxCov_inner_outer_le_sharp L hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in j n rc H a_ker β r_sf r_plaq r_align L_F L_G W_bg W_out V
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col
    halign_act Λ_p N_ch φ ψ hφc hψc hLF hLG hφ_loc hψ_loc hφ_lip hψ_lip κ ℓ_c
  let e := puncturedChartEquivFlatDim L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
  let D := puncturedShellDim4D L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
  let f : (Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ) → ℝ :=
    fun z ↦ φ (fun i ↦ z (e i))
  let g : (Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ) → ℝ :=
    fun z ↦ ψ (fun i ↦ z (e i))
  have hre_c : Continuous fun z : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ ↦
      fun i : Fin N_ch ↦ z (e i) := continuous_pi fun i ↦ continuous_apply (e i)
  have hf : Continuous f := hφc.comp hre_c
  have hg : Continuous g := hψc.comp hre_c
  have hf_loc : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))),
        i.val + flatDim D (j + (n + 1)) < flatDim D (j + (n + 1) + 1 + (rc + 1)) →
        z i = z' i) → f z = f z' := by
    intro z z' h
    refine hφ_loc _ _ fun u hd r ↦ ?_
    exact puncturedCoord_eq_of_inner L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
      (j + (n + 1)) z z' h u (by omega) r
  have hg_loc : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))),
        flatDim D (j + (n + 1) + 1 + (rc + 1)) ≤ i.val + flatDim D j → z i = z' i) →
      g z = g z' := by
    intro z z' h
    refine hψ_loc _ _ fun u hd r ↦ ?_
    exact puncturedCoord_eq_of_outer L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H j
      (by omega) z z' h u hd r
  have hsum : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      ∑ i : Fin N_ch, (z (e i) - z' (e i)) ^ 2 = ∑ k, (z k - z' k) ^ 2 :=
    fun z z' ↦ Equiv.sum_comp e (fun k ↦ (z k - z' k) ^ 2)
  have hf_lip : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) →
      |f z - f z'| ≤ L_F * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
    intro z z' hz hz'
    have h := hφ_lip (fun i ↦ z (e i)) (fun i ↦ z' (e i)) (fun i ↦ hz (e i))
      (fun i ↦ hz' (e i))
    rw [hsum z z'] at h
    exact h
  have hg_lip : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) →
      |g z - g z'| ≤ L_G * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
    intro z z' hz hz'
    have h := hψ_lip (fun i ↦ z (e i)) (fun i ↦ z' (e i)) (fun i ↦ hz (e i))
      (fun i ↦ hz' (e i))
    rw [hsum z z'] at h
    exact h
  have key : |boxCov N_ch (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out V)
      (fun x ↦ f (fun i ↦ x (e.symm i))) (fun x ↦ g (fun i ↦ x (e.symm i)))| ≤
      (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_G / κ :=
    hcov hNf z₀ r_in j n rc H W_bg W_out V ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le
      hr_cap hcollar_cap hplaq_col halign_act hf hg hLF hLG hf_loc hg_loc hf_lip hg_lip
  have eF : (fun x : Fin N_ch → ℝ ↦ f (fun i ↦ x (e.symm i))) = φ :=
    funext fun x ↦ congrArg φ
      (funext fun i ↦ congrArg x (e.symm_apply_apply i) :
        (fun i ↦ x (e.symm (e i))) = x)
  have eG : (fun x : Fin N_ch → ℝ ↦ g (fun i ↦ x (e.symm i))) = ψ :=
    funext fun x ↦ congrArg ψ
      (funext fun i ↦ congrArg x (e.symm_apply_apply i) :
        (fun i ↦ x (e.symm (e i))) = x)
  rw [eF, eG] at key
  exact key

/-! ## Section 3. A term of the chart of the whole lattice, read on a region -/

/-- **A TERM OF THE CHART OF THE WHOLE LATTICE THAT READS A SET OF LINKS, ON A REGION.** A
    function `τ` of the chart vector of the whole lattice that reads the slices of the
    non-tree links with a property `Pw` alone takes the same value at the embeddings of two
    regional chart vectors that agree at the coordinates of the links of the region with the
    property. -/
theorem regionalTerm_congr_of_slices (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (τ : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ) (Pw : NonTreeLink4D Nc Nf → Prop)
    (hτ : ∀ y y' : Fin (blockFibreDim L Nc Nf) → ℝ,
      (∀ w : NonTreeLink4D Nc Nf, Pw w →
        coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
          coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) → τ y = τ y')
    (x x' : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (h : ∀ u : NonTreeIn4D Nc Nf hNf Λ, Pw u.1 → ∀ r : Fin (blockFibreLieDim L),
      x (annulusCoordPairEquiv4D L hNf Λ (u, r)) =
        x' (annulusCoordPairEquiv4D L hNf Λ (u, r))) :
    τ (embedRegChartVec L hNf Λ x) = τ (embedRegChartVec L hNf Λ x') := by
  refine hτ _ _ fun w hw ↦ ?_
  by_cases hm : fineBlock4D hNf w.1.1 ∈ Λ
  · rw [coordBlockSlice_embedRegChartVec_in L hNf Λ x w hm,
      coordBlockSlice_embedRegChartVec_in L hNf Λ x' w hm]
    funext r
    exact h ⟨w, hm⟩ hw r
  · rw [coordBlockSlice_embedRegChartVec_out L hNf Λ x w hm,
      coordBlockSlice_embedRegChartVec_out L hNf Λ x' w hm]

end

end Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
