/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

/-!
# The one-rung mean reads the tree gauge of its collar; stride cutoffs leave inner means

Namespace
`Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The one-rung conditional mean `stepSetCondExpect` over the non-tree links
`regNonTreeLinkSet hNf Λ` of a region of blocks, at a class function `s`, a coarse field and a
fine configuration; the tree-gauge values `treeGaugeFixedNonTree`; the functions
`ReadsTreeGaugeOn` of root 930; the cutoff `strideAnnulusGroupCutoff4D` of a stride annulus
group (root 929).

## What it proves

1. `extendTreeOne_of_mem`, `extendTreeOne_of_notMem`: the values of `extendTreeOne`.
2. `readsTreeGaugeOn_stepSetCondExpect_regNonTree`: THE READING OF A ONE-RUNG MEAN. If `Y` reads
   the tree-gauge values at the blocks of `ΛY`, and `Λ'` holds `ΛY` and the 2-collar of `Λ`,
   then `U ↦ stepSetCondExpect (regNonTreeLinkSet hNf Λ) Y Vc U` reads the tree-gauge values at
   the blocks of `Λ'`.
3. `strideAnnulusGroupCutoff4D_patchLinks_inner`: THE CUTOFF OF A STRIDE GROUP DOES NOT READ AN
   INNER REGION. If every block `z` of `Λ` has `siteInfDist z₀ z + 2 < q (n + 9)`, the cutoff
   of the stride group `q` has the same value at a fine configuration and at the configuration
   patched on the non-tree links of `Λ`.
4. `stepSetCondExpect_mul_strideCutoff_of_inner`: for such `Λ` the cutoff leaves the one-rung
   conditional mean over the non-tree links of `Λ`:
   `stepSetCondExpect (regNonTreeLinkSet hNf Λ) (Y · χ) Vc U = χ U · stepSetCondExpect … Y Vc U`.

## The proofs

2: the covariance of the one-rung mean under a gauge function (root 931,
`stepSetCondExpect_gaugeTransform`) at the tree gauge of the block trees, whose coarse gauge is
`1`, carries the fine configuration to `extendTreeOne` of its tree-gauge values; two such
configurations agree at the links of the 2-collar, and `stepSetCondExpect_regNonTree_congr_exterior`
(root 931) reads the fine configuration there only. 3: the three factors of the cutoff read the
tree-gauge values at the blocks of the annulus, at the blocks of the hole with
`q (n + 9) ≤ siteInfDist z₀ z + 2` (`annulusInnerOuterCollarCutoff4D_props`) and at the outer
buffer; `treeGaugeFixedNonTree_patchLinks_of_notMem` leaves those values. 4: 3 and
`stepSetCondExpect_pull_out_off_set`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the top level difference of the dial corrected cell field (roots 2290, 2296) and
the screened contraction of roots 2315 and its certificate form: 2 is the hypothesis that the
two-sided ratio of a ring group (root 929) may be applied to the conditional mean of an inner
function, and 4 is the rule that takes a screen out of an inner conditional mean.

## The controls

In 2 with `Λ = ∅` the mean is `Y` and the statement is the hypothesis on `Y`. In 3 the bound on
the blocks of `Λ` is used: a block of the annulus or of its two inner shells is read by the
cutoff.

## Domain of the theorems

Every compact group with the standing instances; in 3 and 4 a compact connected simple Lie
group in the sense of `IsCompactConnectedSimpleLieGroup`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

/-! ## Section 1. The reading of a one-rung mean -/

theorem extendTreeOne_of_mem {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) : extendTreeOne W e = 1 := by
  simp [extendTreeOne, he]

theorem extendTreeOne_of_notMem {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) {e : Link4D Nf}
    (he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) : extendTreeOne W e = W ⟨e, he⟩ := by
  simp [extendTreeOne, he]

/-- **THE READING OF A ONE-RUNG MEAN.** The one-rung conditional mean over the non-tree links of
    a region, of a function that reads the tree-gauge values of a set of blocks, reads the
    tree-gauge values at the blocks of every set that holds that set and the 2-collar of the
    region. -/
theorem readsTreeGaugeOn_stepSetCondExpect_regNonTree (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {Λ ΛY Λ' : Finset (Site4D Nc)} (hcollar : regCollarBlocks Nc 2 Λ ⊆ Λ') (hYsub : ΛY ⊆ Λ')
    {Y : (Link4D Nf → G) → ℝ} (hY : ReadsTreeGaugeOn hNf ΛY Y) (Vc : Link4D Nc → G) :
    ReadsTreeGaugeOn hNf Λ' (fun U ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Y Vc U) := by
  intro U₁ U₂ hagree
  have hinv : ∀ U U' : Link4D Nf → G,
      Y (gaugeTransform4D (intraBlockTreeGauge hNf U) U') = Y U' := fun U U' ↦
    hY _ _ fun w _ ↦ congrFun ((treeGaugeFixedNonTree_props G hNf).2.1
      (intraBlockTreeGauge hNf U) (coarseGaugeOf_intraBlockTreeGauge hNf U) U') w
  have hkey : ∀ U : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Y Vc
          (gaugeTransform4D (intraBlockTreeGauge hNf U) U) =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Y Vc U := by
    intro U
    have h := stepSetCondExpect_gaugeTransform G hNf hs hs_conj a β (regNonTreeLinkSet hNf Λ)
      Y (intraBlockTreeGauge hNf U) Vc U
    have e : (fun U' : Link4D Nf → G ↦
        Y (gaugeTransform4D (intraBlockTreeGauge hNf U) U')) = Y :=
      funext fun U' ↦ hinv U U'
    rw [coarseGaugeOf_intraBlockTreeGauge hNf U, gaugeTransform4D_one, e] at h
    exact h
  obtain ⟨V₁, hV₁⟩ : ∃ V : Link4D Nf → G,
      V = gaugeTransform4D (intraBlockTreeGauge hNf U₁) U₁ := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ V : Link4D Nf → G,
      V = gaugeTransform4D (intraBlockTreeGauge hNf U₂) U₂ := ⟨_, rfl⟩
  have hE₁ : V₁ = extendTreeOne (treeGaugeFixedNonTree hNf U₁) := by
    rw [hV₁]
    exact (treeGaugeFixedNonTree_props G hNf).2.2.2 U₁
  have hE₂ : V₂ = extendTreeOne (treeGaugeFixedNonTree hNf U₂) := by
    rw [hV₂]
    exact (treeGaugeFixedNonTree_props G hNf).2.2.2 U₂
  have hG₁ := hkey U₁
  have hG₂ := hkey U₂
  rw [← hV₁] at hG₁
  rw [← hV₂] at hG₂
  change stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Y Vc U₁ =
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Y Vc U₂
  rw [← hG₁, ← hG₂]
  refine stepSetCondExpect_regNonTree_congr_exterior G hNf hs a β Λ Y Vc ?_ ?_
  · intro e he
    rw [hE₁, hE₂]
    by_cases het : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [extendTreeOne_of_mem _ het, extendTreeOne_of_mem _ het]
    · rw [extendTreeOne_of_notMem _ het, extendTreeOne_of_notMem _ het]
      exact hagree ⟨e, het⟩ (hcollar he)
  · intro v
    refine hY _ _ fun w hw ↦ ?_
    have ht : ∀ V : Link4D Nf → G, treeGaugeFixedNonTree hNf V w =
        intraBlockTreeGauge hNf V w.1.1 * V w.1 *
          (intraBlockTreeGauge hNf V (shiftSite4D w.1.1 w.1.2))⁻¹ := fun V ↦ rfl
    have hγ : intraBlockTreeGauge hNf (patchLinks (regNonTreeLinkSet hNf Λ) v V₁) =
        intraBlockTreeGauge hNf (patchLinks (regNonTreeLinkSet hNf Λ) v V₂) :=
      intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦ by
        rw [patchLinks_of_neg (regNonTreeLinkSet hNf Λ) v V₁ (fun hS ↦ hS.1 he),
          patchLinks_of_neg (regNonTreeLinkSet hNf Λ) v V₂ (fun hS ↦ hS.1 he), hE₁, hE₂,
          extendTreeOne_of_mem _ he, extendTreeOne_of_mem _ he]
    have hval : patchLinks (regNonTreeLinkSet hNf Λ) v V₁ w.1 =
        patchLinks (regNonTreeLinkSet hNf Λ) v V₂ w.1 := by
      by_cases hS : regNonTreeLinkSet hNf Λ w.1
      · rw [patchLinks_of_pos (regNonTreeLinkSet hNf Λ) v V₁ hS,
          patchLinks_of_pos (regNonTreeLinkSet hNf Λ) v V₂ hS]
      · rw [patchLinks_of_neg (regNonTreeLinkSet hNf Λ) v V₁ hS,
          patchLinks_of_neg (regNonTreeLinkSet hNf Λ) v V₂ hS, hE₁, hE₂,
          extendTreeOne_of_notMem _ w.2, extendTreeOne_of_notMem _ w.2]
        exact hagree w (hYsub hw)
    rw [ht, ht, hγ, hval]

/-! ## Section 2. The cutoff of a stride group and an inner region -/

/-- **THE CUTOFF OF A STRIDE GROUP DOES NOT READ AN INNER REGION.** -/
theorem strideAnnulusGroupCutoff4D_patchLinks_inner
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n q : ℕ)
    (Vc : Link4D Nc → G) (r_sf r_plaq r_align : ℝ) (Λ : Finset (Site4D Nc))
    (hΛ : ∀ z ∈ Λ, siteInfDist z₀ z + 2 < q * (n + 9))
    (v : Subtype (regNonTreeLinkSet hNf Λ) → G) (U : Link4D Nf → G) :
    strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) =
      strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U := by
  have htg : ∀ w : NonTreeLink4D Nc Nf,
      q * (n + 9) ≤ siteInfDist z₀ (fineBlock4D hNf w.1.1) + 2 →
      treeGaugeFixedNonTree hNf (patchLinks (regNonTreeLinkSet hNf Λ) v U) w =
        treeGaugeFixedNonTree hNf U w := fun w hw ↦
    treeGaugeFixedNonTree_patchLinks_of_notMem G hNf Λ v U fun hmem ↦ by
      have h := hΛ _ hmem
      omega
  have hin : annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) =
      annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U := by
    obtain ⟨-, -, -, -, -, -, -, -, hloc, -⟩ :=
      annulusInnerOuterCollarCutoff4D_props L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align
    unfold annulusInnerCollarLift4D
    exact hloc fun u hu ↦ htg u.1 hu
  have hout : annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) =
      annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U := by
    unfold annulusOuterCollarLift4D
    congr 1
    funext u
    refine htg u.1 ?_
    have h := (Finset.mem_filter.mp u.2).2
    omega
  have hmem : patchLinks (regNonTreeLinkSet hNf Λ) v U ∈
        regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf ↔
      U ∈ regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
          (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf := by
    unfold regNonTreeChartEvent4D
    refine forall_congr' fun w ↦ ?_
    have h := (Finset.mem_filter.mp w.2).2.1
    rw [htg w.1 (by omega)]
  have hind : (regNonTreeChartEvent4D L hNf
        (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ))
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) =
      (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ)) U := by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf
        (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf
    · rw [Set.indicator_of_mem (hmem.mpr hU), Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem (fun h ↦ hU (hmem.mp h)), Set.indicator_of_notMem hU]
  change (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ))
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) *
      annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) *
      annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align
        (patchLinks (regNonTreeLinkSet hNf Λ) v U) =
    (regNonTreeChartEvent4D L hNf (concentricBlockAnnulus4D z₀ (q * (n + 9)) (n + 1))
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
      annulusInnerCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U *
      annulusOuterCollarLift4D L hNf z₀ (q * (n + 9)) (n + 1)
        (fun u ↦ canonicalCoarseBg hNf Vc u.1) Vc r_plaq r_align U
  rw [hind, hin, hout]

/-- **THE CUTOFF OF A STRIDE GROUP LEAVES AN INNER ONE-RUNG MEAN.** -/
theorem stepSetCondExpect_mul_strideCutoff_of_inner
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n q : ℕ)
    (Vc : Link4D Nc → G) (r_sf r_plaq r_align : ℝ) (s : G → ℝ) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (hΛ : ∀ z ∈ Λ, siteInfDist z₀ z + 2 < q * (n + 9))
    (Y : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ)
        (fun U' ↦ Y U' * strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U')
        Vc U =
      strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align U *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Y Vc U :=
  stepSetCondExpect_pull_out_off_set G s a β (regNonTreeLinkSet hNf Λ) Y
    (strideAnnulusGroupCutoff4D L hNf z₀ n q Vc r_sf r_plaq r_align) Vc U
    (fun v ↦ strideAnnulusGroupCutoff4D_patchLinks_inner L hNf z₀ n q Vc r_sf r_plaq r_align
      Λ hΛ v U)

end

end Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D
