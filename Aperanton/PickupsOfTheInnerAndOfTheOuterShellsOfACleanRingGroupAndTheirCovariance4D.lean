/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D

/-!
# Pickups of the inner shells and of the outer shells of a clean ring group, and their
# covariance

Namespace
`Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The projection `flatLayerProj` of a flat vector onto a layer; the relabelling
`puncturedChartEquivFlatDim` of the regional chart of a punctured ring group onto the flat box
of its shells, and the statement of the module of the punctured shell rule that the fine field
of the regional chart reads, on the links of the shell `k`, the layer `k` of the flat vector
alone (`groupField_punctured_eq_on_shell`); the decay of the covariance by positions on the
chart of a clean punctured ring group (`puncturedChartLaw_boxCov_inner_outer_le_sharp`, root
2151).

## What it proves

1. `flatDim_le_flatDim_of_le`; `flatLayerProj_congr_of_outer`, `flatLayerProj_congr_of_inner`:
   WHERE A LAYER SITS IN THE FLAT BOX. Two flat vectors of the layers `0, …, M` that agree on the
   last `flatDim D j` coordinates have the same layers `k ≤ j`; two that agree on the
   coordinates `i` with `i + flatDim D N' < flatDim D M` have the same layers `k > N'`.
2. `puncturedField_eq_of_inner`, `puncturedField_eq_of_outer`: THE FINE FIELD OF THE CHART READS
   THE SHELLS. On a punctured ring group of the shells `0, …, n` around `z₀` from the radius
   `r_in`, at every background: two flat vectors that agree on the inner positions give the
   same fine field on every link whose block lies at a distance `d` from `z₀` with
   `d + N' < r_in + n` (the shells after `N'`, and the blocks inside the ring group); two that
   agree on the outer positions give the same fine field on every link with
   `r_in + n ≤ d + j` (the shells `0, …, j`, and the blocks outside the ring group). On the
   blocks that are not of the ring group (the holes among them) the fine field is the
   background.
3. `puncturedChartLaw_boxCov_innerShells_outerShells_le_sharp`: THE COVARIANCE OF TWO PICKUPS
   OF THE FINE FIELD. For a group with `SharpChartConvexity`, on the ring group of the shells
   `0, …, j + (n + 1) + 1 + (rc + 1)` at one clean exterior, with `0 < a_ker ≤ 1`,
   `a_ker β ≥ 4` and `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18`: a pickup `Ψ_F` of
   the fine field that reads the links of the blocks at a distance at most `r_in + (rc + 1)`
   from `z₀` alone (the `rc + 2` innermost shells and what lies inside them) and a pickup `Ψ_G`
   that reads the links of the blocks at a distance at least `r_in + (n + 1) + 1 + (rc + 1)`
   alone (the `j + 1` outermost shells and what lies outside them), both continuous on the
   chart and `L_F`-, `L_G`-Lipschitz on the chart box in the Euclidean distance of the regional
   chart coordinates, have under the chart law the covariance at most
   `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_G / κ`.

## The constant at the values its hypotheses force

As in root 2151: `L_F L_G (ℓ_c / κ)² θ ^ n / κ`, `θ = ℓ_c / sqrt (ℓ_c² + κ²) < 1`, with
`κ = kappaSharpChart L a_ker β` and `ℓ_c = annulusCleanCrossConst L (a_ker β) β` both of the
first degree in `β`: it falls like `θ ^ n` in the number `n + 1` of the shells strictly between
the two pickups, and holds no number of the shells and no dimension of the chart.

## The fields it works towards

The hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066)
for the family `regPotentialFam` (root 2116) at the exact frames of a stencil (root 2150): the
terms of the dilation defect of a chart potential (root 2141) are functions of the fine field
at the links of one plaquette or of the paths of one coarse link, and so are the terms of the
change of the potential between two frames; statement 3 is the bound of the covariance of two
of them on shells that are `n + 3` apart, in the form `MovingStep` of root 2153 sums over the
pairs.

## Domain of the theorems

1: every sequence of dimensions. 2: every compact connected simple Lie group, every punctured
ring group and every background. 3: groups with `SharpChartConvexity` (SU(2):
`su2_sharpChartConvexity`, root 2132); punctured ring groups with a clean collar;
`0 < a_ker ≤ 1`, `a_ker β ≥ 4`.
-/

set_option autoImplicit false

namespace Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D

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

open private flatLayerProj_succ_pos_pasr flatLayerProj_succ_neg_pasr
  groupField_punctured_eq_on_shell from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

noncomputable section

/-! ## Section 1. Where a layer sits in the flat box -/

/-- The flat box of more layers has more coordinates. -/
theorem flatDim_le_flatDim_of_le (D : ℕ → ℕ) {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → flatDim D a ≤ flatDim D b
  | 0, h => by
      have ha : a = 0 := Nat.le_zero.mp h
      rw [ha]
  | b + 1, h => by
      rcases Nat.eq_or_lt_of_le h with hab | hlt
      · rw [hab]
      · have ih : flatDim D a ≤ flatDim D b :=
          flatDim_le_flatDim_of_le D (Nat.lt_succ_iff.mp hlt)
        change flatDim D a ≤ D (b + 1) + flatDim D b
        omega

/-- **The layers `k ≤ j` sit in the last `flatDim D j` coordinates.** Two flat vectors of the
    layers `0, …, M` that agree on the coordinates `i` with `flatDim D M ≤ i + flatDim D j`
    have the same layer `k` for every `k ≤ j`. -/
theorem flatLayerProj_congr_of_outer (D : ℕ → ℕ) :
    ∀ (M : ℕ) (z z' : Fin (flatDim D M) → ℝ) (j k : ℕ), k ≤ j → j ≤ M →
      (∀ i : Fin (flatDim D M), flatDim D M ≤ i.val + flatDim D j → z i = z' i) →
      flatLayerProj D M k z = flatLayerProj D M k z'
  | 0, z, z', j, k, _, hjM, h => by
      have hj : j = 0 := Nat.le_zero.mp hjM
      subst hj
      have hzz : z = z' := funext fun i ↦ h i (Nat.le_add_left _ _)
      rw [hzz]
  | M + 1, z, z', j, k, hkj, hjM, h => by
      rcases Nat.eq_or_lt_of_le hjM with hj | hj
      · subst hj
        have hzz : z = z' := funext fun i ↦ h i (Nat.le_add_left _ _)
        rw [hzz]
      · have hk : k ≠ M + 1 := by omega
        rw [flatLayerProj_succ_neg_pasr D M hk z, flatLayerProj_succ_neg_pasr D M hk z']
        refine flatLayerProj_congr_of_outer D M _ _ j k hkj (by omega) fun i hi ↦ ?_
        change z (Fin.natAdd (D (M + 1)) i) = z' (Fin.natAdd (D (M + 1)) i)
        refine h _ ?_
        change D (M + 1) + flatDim D M ≤ D (M + 1) + i.val + flatDim D j
        omega

/-- **The layers `k > N'` sit in the first coordinates.** Two flat vectors of the layers
    `0, …, M` that agree on the coordinates `i` with `i + flatDim D N' < flatDim D M` have the
    same layer `k` for every `N' < k ≤ M`. -/
theorem flatLayerProj_congr_of_inner (D : ℕ → ℕ) :
    ∀ (M : ℕ) (z z' : Fin (flatDim D M) → ℝ) (N' k : ℕ), N' < k → k ≤ M →
      (∀ i : Fin (flatDim D M), i.val + flatDim D N' < flatDim D M → z i = z' i) →
      flatLayerProj D M k z = flatLayerProj D M k z'
  | 0, _, _, N', k, hNk, hkM, _ => by
      exfalso
      omega
  | M + 1, z, z', N', k, hNk, hkM, h => by
      have hmono : flatDim D N' ≤ flatDim D M := flatDim_le_flatDim_of_le D (by omega)
      by_cases hk : k = M + 1
      · rw [flatLayerProj_succ_pos_pasr D M hk z, flatLayerProj_succ_pos_pasr D M hk z']
        funext i
        change z (Fin.castAdd (flatDim D M) (Fin.cast (congrArg D hk) i)) =
          z' (Fin.castAdd (flatDim D M) (Fin.cast (congrArg D hk) i))
        refine h _ ?_
        have hi := (Fin.cast (congrArg D hk) i).isLt
        change (Fin.cast (congrArg D hk) i).val + flatDim D N' < D (M + 1) + flatDim D M
        omega
      · rw [flatLayerProj_succ_neg_pasr D M hk z, flatLayerProj_succ_neg_pasr D M hk z']
        refine flatLayerProj_congr_of_inner D M _ _ N' k hNk (by omega) fun i hi ↦ ?_
        change z (Fin.natAdd (D (M + 1)) i) = z' (Fin.natAdd (D (M + 1)) i)
        refine h _ ?_
        change D (M + 1) + i.val + flatDim D N' < D (M + 1) + flatDim D M
        omega

/-! ## Section 2. The fine field of the chart of a punctured ring group reads the shells -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A block of a punctured ring group lies in the shell of its distance. -/
theorem mem_annulusBlockShell_of_mem_punctured {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) {z : Site4D Nc}
    (hm : z ∈ puncturedAnnulus4D z₀ r_in n H) :
    r_in ≤ siteInfDist z₀ z ∧ siteInfDist z₀ z ≤ r_in + n ∧
      z ∈ annulusBlockShell4D z₀ r_in n (r_in + n - siteInfDist z₀ z) := by
  have hm' : z ∈ concentricBlockAnnulus4D z₀ r_in n \ H := hm
  have hann : z ∈ concentricBlockAnnulus4D z₀ r_in n := (Finset.mem_sdiff.mp hm').1
  simp only [concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and] at hann
  have hk_le : r_in + n - siteInfDist z₀ z ≤ n := by omega
  refine ⟨hann.1, hann.2, ?_⟩
  simp only [annulusBlockShell4D, hk_le, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and]
  omega

/-- **THE FINE FIELD READS THE INNER SHELLS THROUGH THE INNER POSITIONS.** On a punctured ring
    group of the shells `0, …, n`, two flat vectors that agree on the coordinates `i` with
    `i + flatDim D N' < flatDim D n` give the same fine field on every link whose block lies at
    a distance `d` from `z₀` with `d + N' < r_in + n`. -/
theorem puncturedField_eq_of_inner (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (N' : ℕ)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (h : ∀ i : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n),
      i.val + flatDim (puncturedShellDim4D L hNf z₀ r_in n H) N' <
        flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n → z i = z' i)
    (e_f : Link4D Nf) (hd : siteInfDist z₀ (fineBlock4D hNf e_f.1) + N' < r_in + n) :
    blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) e_f =
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
          (fun i ↦ z' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) e_f := by
  obtain ⟨hout, hsh⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg z
  obtain ⟨hout', hsh'⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg z'
  by_cases hm : fineBlock4D hNf e_f.1 ∈ puncturedAnnulus4D z₀ r_in n H
  · obtain ⟨hr1, hr2, hshell⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hm
    have hk_le : r_in + n - siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ n := by omega
    have e1 := hsh _ hk_le e_f hshell
    have e2 := hsh' _ hk_le e_f hshell
    rw [flatLayerProj_congr_of_inner (puncturedShellDim4D L hNf z₀ r_in n H) n z z' N'
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf e_f.1)) (by omega) hk_le h] at e1
    exact e1.trans e2.symm
  · exact (hout e_f hm).trans (hout' e_f hm).symm

/-- **THE FINE FIELD READS THE OUTER SHELLS THROUGH THE OUTER POSITIONS.** On a punctured ring
    group of the shells `0, …, n`, two flat vectors that agree on the coordinates `i` with
    `flatDim D n ≤ i + flatDim D j`, `j ≤ n`, give the same fine field on every link whose
    block lies at a distance `d` from `z₀` with `r_in + n ≤ d + j`. -/
theorem puncturedField_eq_of_outer (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (j : ℕ) (hj : j ≤ n)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (h : ∀ i : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n),
      flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n ≤
        i.val + flatDim (puncturedShellDim4D L hNf z₀ r_in n H) j → z i = z' i)
    (e_f : Link4D Nf) (hd : r_in + n ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) + j) :
    blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) e_f =
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
          (fun i ↦ z' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) e_f := by
  obtain ⟨hout, hsh⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg z
  obtain ⟨hout', hsh'⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg z'
  by_cases hm : fineBlock4D hNf e_f.1 ∈ puncturedAnnulus4D z₀ r_in n H
  · obtain ⟨hr1, hr2, hshell⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hm
    have hk_le : r_in + n - siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ n := by omega
    have e1 := hsh _ hk_le e_f hshell
    have e2 := hsh' _ hk_le e_f hshell
    rw [flatLayerProj_congr_of_outer (puncturedShellDim4D L hNf z₀ r_in n H) n z z' j
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf e_f.1)) (by omega) hj h] at e1
    exact e1.trans e2.symm
  · exact (hout e_f hm).trans (hout' e_f hm).symm

/-! ## Section 3. The covariance of a pickup of the inner shells and a pickup of the outer
shells -/

/-- **THE COVARIANCE OF A PICKUP OF THE INNER SHELLS AND A PICKUP OF THE OUTER SHELLS ON THE
    CHART OF A CLEAN PUNCTURED RING GROUP, AT A SHARPNESS OF THE ORDER ONE.** For a group with
    `SharpChartConvexity`, on the ring group of the shells `0, …, j + (n + 1) + 1 + (rc + 1)`
    at one clean exterior: a pickup `Ψ_F` of the fine field that reads the links of the blocks
    at a distance at most `r_in + (rc + 1)` from `z₀` alone and a pickup `Ψ_G` that reads the
    links of the blocks at a distance `d` with `r_in + (j + (n + 1) + 1 + (rc + 1)) ≤ d + j`
    alone, continuous on the chart and `L_F`-, `L_G`-Lipschitz on the chart box, have under the
    chart law a covariance of at most `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_G / κ`. -/
theorem puncturedChartLaw_boxCov_innerShells_outerShells_le_sharp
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
        (V : Link4D Nc → G)
        (Ψ_F Ψ_G : (Link4D Nf → carrierRange L) → ℝ),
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
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out))
            (embedRegChartVec L hNf Λ_p x)
        Continuous (fun x ↦ Ψ_F (fld x)) → Continuous (fun x ↦ Ψ_G (fld x)) →
        0 ≤ L_F → 0 ≤ L_G →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e_f : Link4D Nf,
            siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ r_in + (rc + 1) → U₁ e_f = U₂ e_f) →
          Ψ_F U₁ = Ψ_F U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e_f : Link4D Nf,
            r_in + (j + (n + 1) + 1 + (rc + 1)) ≤
              siteInfDist z₀ (fineBlock4D hNf e_f.1) + j → U₁ e_f = U₂ e_f) →
          Ψ_G U₁ = Ψ_G U₂) →
        (∀ x x' : Fin N_ch → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_F (fld x) - Ψ_F (fld x')| ≤ L_F * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        (∀ x x' : Fin N_ch → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (fld x) - Ψ_G (fld x')| ≤ L_G * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        |boxCov N_ch (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out V)
            (fun x ↦ Ψ_F (fld x)) (fun x ↦ Ψ_G (fld x))| ≤
          (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_G / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hcov⟩ :=
    puncturedChartLaw_boxCov_inner_outer_le_sharp L hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in j n rc H a_ker β r_sf r_plaq r_align L_F L_G W_bg W_out V
    Ψ_F Ψ_G ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col
    halign_act Λ_p N_ch fld hFc hGc hLF hLG hF_loc hG_loc hF_lip hG_lip κ ℓ_c
  let e := puncturedChartEquivFlatDim L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
  let D := puncturedShellDim4D L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H
  let f : (Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ) → ℝ :=
    fun z ↦ Ψ_F (fld (fun i ↦ z (e i)))
  let g : (Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ) → ℝ :=
    fun z ↦ Ψ_G (fld (fun i ↦ z (e i)))
  have hre_c : Continuous fun z : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ ↦
      fun i : Fin N_ch ↦ z (e i) := continuous_pi fun i ↦ continuous_apply (e i)
  have hf : Continuous f := hFc.comp hre_c
  have hg : Continuous g := hGc.comp hre_c
  have hf_loc : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))),
        i.val + flatDim D (j + (n + 1)) < flatDim D (j + (n + 1) + 1 + (rc + 1)) →
        z i = z' i) → f z = f z' := by
    intro z z' h
    refine hF_loc fun e_f hd ↦ ?_
    exact puncturedField_eq_of_inner L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H _
      (j + (n + 1)) z z' h e_f (by omega)
  have hg_loc : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))),
        flatDim D (j + (n + 1) + 1 + (rc + 1)) ≤ i.val + flatDim D j → z i = z' i) →
      g z = g z' := by
    intro z z' h
    refine hG_loc fun e_f hd ↦ ?_
    exact puncturedField_eq_of_outer L hNf z₀ r_in (j + (n + 1) + 1 + (rc + 1)) H _ j
      (by omega) z z' h e_f hd
  have hsum : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      ∑ i : Fin N_ch, (z (e i) - z' (e i)) ^ 2 = ∑ k, (z k - z' k) ^ 2 :=
    fun z z' ↦ Equiv.sum_comp e (fun k ↦ (z k - z' k) ^ 2)
  have hf_lip : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) →
      |f z - f z'| ≤ L_F * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
    intro z z' hz hz'
    have h := hF_lip (fun i ↦ z (e i)) (fun i ↦ z' (e i)) (fun i ↦ hz (e i))
      (fun i ↦ hz' (e i))
    rw [hsum z z'] at h
    exact h
  have hg_lip : ∀ z z' : Fin (flatDim D (j + (n + 1) + 1 + (rc + 1))) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) →
      |g z - g z'| ≤ L_G * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
    intro z z' hz hz'
    have h := hG_lip (fun i ↦ z (e i)) (fun i ↦ z' (e i)) (fun i ↦ hz (e i))
      (fun i ↦ hz' (e i))
    rw [hsum z z'] at h
    exact h
  have key : |boxCov N_ch (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out V)
      (fun x ↦ f (fun i ↦ x (e.symm i))) (fun x ↦ g (fun i ↦ x (e.symm i)))| ≤
      (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_G / κ :=
    hcov hNf z₀ r_in j n rc H W_bg W_out V ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le
      hr_cap hcollar_cap hplaq_col halign_act hf hg hLF hLG hf_loc hg_loc hf_lip hg_lip
  have eF : (fun x : Fin N_ch → ℝ ↦ f (fun i ↦ x (e.symm i))) = fun x ↦ Ψ_F (fld x) :=
    funext fun x ↦ congrArg (fun y ↦ Ψ_F (fld y))
      (funext fun i ↦ congrArg x (e.symm_apply_apply i) :
        (fun i ↦ x (e.symm (e i))) = x)
  have eG : (fun x : Fin N_ch → ℝ ↦ g (fun i ↦ x (e.symm i))) = fun x ↦ Ψ_G (fld x) :=
    funext fun x ↦ congrArg (fun y ↦ Ψ_G (fld y))
      (funext fun i ↦ congrArg x (e.symm_apply_apply i) :
        (fun i ↦ x (e.symm (e i))) = x)
  rw [eF, eG] at key
  exact key

end Lattice

end

end Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
