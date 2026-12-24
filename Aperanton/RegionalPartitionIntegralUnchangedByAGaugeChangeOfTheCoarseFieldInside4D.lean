/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
/-!
# The regional partition integral is unchanged by a gauge change of the coarse field inside

Namespace
`Aperanton.RegionalPartitionIntegralUnchangedByAGaugeChangeOfTheCoarseFieldInside4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regTreeGaugePartition`, `regTreeGaugeCondExpect` (root 898), the partition integral and the
conditional mean of the fine field of a region in the tree gauge at one exterior;
`regFreeSecondDiff` (root 2253); `stapledBlockKer_gauge_covariant`, `fineLiftGauge`,
`coarseGaugeOf`, `treeLinkFinset`, `extendTreeOne` of the stapled block step;
`wilsonBoltzmann4D_gauge_invariant`; `gaugeTransform4D`; `patchNonTree`, `fineBlock4D`,
`nonTreeInHaar4D` (root 852).

## What it proves

1. `fineBlock4D_shiftSite4D_of_mem_treeLinkFinset`: the two ends of a tree link are sites of
   one block. `fineLiftGauge_apply_eq`: the block-constant lift of a coarse gauge function
   reads the coarse function at the block of the fine site.
2. `InsideGauge Λ g`: a coarse gauge function INSIDE a region: the unit at every site outside
   the region and at every forward neighbour of a site outside the region.
   `extendTreeOne_patchNonTree_gauge`: for such a `g`, moving the interior values link by
   link by the lifted gauge function is the gauge change of the whole fine field in the tree
   gauge: the tree links and the exterior values are not moved.
3. `integral_regFineField_gauge`: for a continuous function `Φ` of the fine field, the
   integral of `Φ` over the interior links at one exterior is the integral of `Φ` at the
   gauge change of the fine field by the lifted gauge function.
4. `regTreeGaugePartition_gaugeTransform4D`: THE REGIONAL PARTITION INTEGRAL IS UNCHANGED BY A
   GAUGE CHANGE OF THE COARSE FIELD INSIDE THE REGION, for every continuous class function as
   the plaquette function, every sharpness and coupling, at one exterior.
   `regTreeGaugeCondExpect_gaugeTransform4D`: the same for the conditional mean of a
   continuous observable that the lifted gauge change does not move.
5. `regFreeSecondDiff_gaugeTransform4D`, `le_regFreeSecondDiff_of_gauge_moved`: the second
   difference of the regional free energy over three coarse fields is unchanged when each of
   the three fields is moved by its own gauge function inside the region; a lower bound at the
   moved triple is a lower bound at the triple.

## The row

Roots 2377, 2386, 2389 and 2392 bound the second difference of the regional free energy at a
triple of coarse fields from below by a form of the displacement of the triple less errors of
the kind of a mass, a constant times the squared norm of the displacement. The part of a
displacement that is a gauge direction carries a squared norm and no curl. By statement 5 the
three fields may each be moved by a gauge function inside the region before the bound is
applied: the bound is then charged on the displacement of the moved triple, and the choice of
the three gauge functions is free.

## The constants at the values the hypotheses force

No constant: the five statements are equalities.

## The controls

`g = 1`: `insideGauge_one`, and every statement is an identity of a term with itself. The
condition at the forward neighbours cannot be dropped: a fine link based in a block outside
the region whose head lies in a block of the region is an exterior link, and a gauge function
that is not the unit at that block moves it. For the empty region the one gauge function
inside is the unit.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
second difference of the free energy of a level along a displacement is charged on the part
of the displacement that no gauge change inside the region removes, so an error of the kind of
a mass of the level below is paid by the curl form of the level and is not passed on as a
mass.

## The names it supplies

`shiftSite4D_blockSite4D_false_gci`; `fineBlock4D_shiftSite4D_of_mem_treeLinkFinset`;
`fineLiftGauge_apply_eq`; `InsideGauge`; `insideGauge_one`;
`extendTreeOne_patchNonTree_gauge`; `integral_regFineField_gauge`;
`regTreeGaugePartition_gaugeTransform4D`; `regTreeGaugeCondExpect_gaugeTransform4D`;
`regFreeSecondDiff_gaugeTransform4D`; `le_regFreeSecondDiff_of_gauge_moved`.

## The proofs

(1) A tree link steps from a site of a block whose bit along the link is `false`. (2) Link by
link: a tree link has both ends in one block, an exterior link has its base outside the
region and its head outside it or at a forward neighbour of a site outside. (3) The map of
the interior values is a product of two-sided translations, which preserve the product Haar
measure (`measurePreserving_bilateral_mul`); (2) under the integral. (4) (3) for the kernel
times Wilson's weight (times the observable), the joint covariance of the block kernel under
a fine gauge change and its coarse reading, and the invariance of Wilson's weight. (5) (4)
three times.
-/

set_option autoImplicit false

namespace Aperanton.RegionalPartitionIntegralUnchangedByAGaugeChangeOfTheCoarseFieldInside4D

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
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D

noncomputable section


/-! ## Section 1. A tree link lies in one block -/

/-- A fine site of a block with the bit `false` along `ν`, moved one step along `ν`, is the
    site of the same block with that bit `true`. -/
theorem shiftSite4D_blockSite4D_false_gci {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

/-- **A TREE LINK LIES IN ONE BLOCK.** The two ends of a link of the spanning trees of the
    blocks are sites of one block. -/
theorem fineBlock4D_shiftSite4D_of_mem_treeLinkFinset {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    fineBlock4D hNf (shiftSite4D e.1 e.2) = fineBlock4D hNf e.1 := by
  unfold treeLinkFinset at he
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
  have hf : treeParentParity t.parity.1 (lastTrueAxis t.parity.1) = false := by
    unfold treeParentParity
    exact Function.update_self _ _ _
  unfold intraBlockTreeLink
  dsimp only
  rw [shiftSite4D_blockSite4D_false_gci t.coarse hf, fineBlock4D_blockSite4D,
    fineBlock4D_blockSite4D]

/-- The lift of a coarse gauge function that is constant on every block reads, at a fine
    site, the coarse function at the block of the site. -/
theorem fineLiftGauge_apply_eq {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Site4D Nc → G) (y : Site4D Nf) :
    fineLiftGauge (Nf := Nf) g y = g (fineBlock4D hNf y) := by
  unfold fineLiftGauge fineBlock4D
  rfl

/-! ## Section 2. The gauge changes of the coarse field inside a region -/

/-- A coarse gauge function INSIDE a region: it is the unit at every site outside the region
    and at every forward neighbour of a site outside the region. -/
def InsideGauge {G : Type*} [One G] {Nc : Fin 4 → ℕ} (Λ : Finset (Site4D Nc))
    (g : Site4D Nc → G) : Prop :=
  (∀ x : Site4D Nc, x ∉ Λ → g x = 1) ∧
    ∀ (x : Site4D Nc) (μ : Fin 4), x ∉ Λ → g (shiftSite4D x μ) = 1

/-- The unit gauge function is inside every region. -/
theorem insideGauge_one {G : Type*} [One G] {Nc : Fin 4 → ℕ} (Λ : Finset (Site4D Nc)) :
    InsideGauge Λ (fun _ : Site4D Nc ↦ (1 : G)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **THE FINE FIELD OF A REGION UNDER THE BLOCK-CONSTANT GAUGE CHANGE.** For a coarse gauge
    function inside the region: the fine field in the tree gauge whose interior values are
    moved link by link by the lifted gauge function is the gauge change of the fine field;
    the tree links and the exterior values are not moved. -/
theorem extendTreeOne_patchNonTree_gauge {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {g : Site4D Nc → G}
    (hg : InsideGauge Λ g)
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    extendTreeOne (patchNonTree hNf Λ
        (fun w ↦ fineLiftGauge (Nf := Nf) g w.1.1.1 * W_in w *
          (fineLiftGauge (Nf := Nf) g (shiftSite4D w.1.1.1 w.1.1.2))⁻¹) W_out) =
      gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) := by
  funext e
  unfold gaugeTransform4D extendTreeOne patchNonTree
  dsimp only
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have hne : ¬ (e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) := not_not.mpr he
    have h1 : fineLiftGauge (Nf := Nf) g (shiftSite4D e.1 e.2) =
        fineLiftGauge (Nf := Nf) g e.1 := by
      rw [fineLiftGauge_apply_eq hNf g, fineLiftGauge_apply_eq hNf g,
        fineBlock4D_shiftSite4D_of_mem_treeLinkFinset hNf he]
    rw [dite_eq_right hne, dite_eq_right hne, h1]
    group
  · rw [dite_eq_left he, dite_eq_left he]
    by_cases hw : fineBlock4D hNf e.1 ∈ Λ
    · rw [dite_eq_left hw, dite_eq_left hw]
    · have h1 : fineLiftGauge (Nf := Nf) g e.1 = 1 := by
        rw [fineLiftGauge_apply_eq hNf g]
        exact hg.1 _ hw
      have h2 : fineLiftGauge (Nf := Nf) g (shiftSite4D e.1 e.2) = 1 := by
        rw [fineLiftGauge_apply_eq hNf g]
        rcases fineBlock4D_shiftSite4D_eq_or_shift hNf e.1 e.2 with h | h
        · rw [h]
          exact hg.1 _ hw
        · rw [h]
          exact hg.2 _ _ hw
      rw [dite_eq_right hw, dite_eq_right hw, h1, h2]
      group

/-! ## Section 3. The integral over the interior links under the gauge change -/

/-- **THE INTEGRAL OVER THE INTERIOR LINKS OF A REGION UNDER A GAUGE CHANGE INSIDE.** For a
    continuous function `Φ` of the fine field and a coarse gauge function inside the region:
    the integral of `Φ` over the interior links of the region, at one exterior, is the
    integral of `Φ` at the gauge change of the fine field by the lifted gauge function. -/
theorem integral_regFineField_gauge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {g : Site4D Nc → G}
    (hg : InsideGauge Λ g) {Φ : (Link4D Nf → G) → ℝ} (hΦ : Continuous Φ)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        Φ (extendTreeOne (patchNonTree hNf Λ W_in W_out)) ∂(nonTreeInHaar4D G Nc Nf hNf Λ) =
      ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        Φ (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
  have hfld := continuous_regFineField G hNf Λ W_out
  obtain ⟨T, hT⟩ : ∃ T : (NonTreeIn4D Nc Nf hNf Λ → G) → NonTreeIn4D Nc Nf hNf Λ → G,
      T = fun W w ↦ fineLiftGauge (Nf := Nf) g w.1.1.1 * W w *
        (fineLiftGauge (Nf := Nf) g (shiftSite4D w.1.1.1 w.1.1.2))⁻¹ := ⟨_, rfl⟩
  have hmp : MeasurePreserving T (nonTreeInHaar4D G Nc Nf hNf Λ)
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    rw [hT]
    unfold nonTreeInHaar4D
    exact MeasureTheory.measurePreserving_pi
      (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar G)
      (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar G)
      (fun w : NonTreeIn4D Nc Nf hNf Λ ↦
        measurePreserving_bilateral_mul G (fineLiftGauge (Nf := Nf) g w.1.1.1)
          (fineLiftGauge (Nf := Nf) g (shiftSite4D w.1.1.1 w.1.1.2))⁻¹)
  have hTU : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      extendTreeOne (patchNonTree hNf Λ (T W_in) W_out) =
        gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) := fun W_in ↦ by
    rw [hT]
    exact extendTreeOne_patchNonTree_gauge hNf Λ hg W_in W_out
  have hc : Continuous fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      Φ (extendTreeOne (patchNonTree hNf Λ W_in W_out)) := hΦ.comp hfld
  have hsm : AEStronglyMeasurable
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        Φ (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (Measure.map T (nonTreeInHaar4D G Nc Nf hNf Λ)) := by
    rw [hmp.map_eq]
    exact hc.aestronglyMeasurable
  have hmap := integral_map hmp.measurable.aemeasurable hsm
  rw [hmp.map_eq] at hmap
  calc ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        Φ (extendTreeOne (patchNonTree hNf Λ W_in W_out)) ∂(nonTreeInHaar4D G Nc Nf hNf Λ)
      = ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          Φ (extendTreeOne (patchNonTree hNf Λ (T W_in) W_out))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := hmap
    _ = ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          Φ (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ by
          change Φ (extendTreeOne (patchNonTree hNf Λ (T W_in) W_out)) = _
          rw [hTU W_in])

/-! ## Section 4. The partition integral, the conditional mean and the second difference -/

/-- **THE REGIONAL PARTITION INTEGRAL IS UNCHANGED BY A GAUGE CHANGE OF THE COARSE FIELD
    INSIDE THE REGION.** For a continuous plaquette function that is a class function, every
    sharpness and coupling, one exterior, and a coarse gauge function inside the region. -/
theorem regTreeGaugePartition_gaugeTransform4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {g : Site4D Nc → G} (hg : InsideGauge Λ g)
    (V : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugePartition G hNf Λ s a β (gaugeTransform4D g V) W_out =
      regTreeGaugePartition G hNf Λ s a β V W_out := by
  have hΦ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D g V) *
        wilsonBoltzmann4D s β U :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
      (continuous_id.prodMk continuous_const)).mul (continuous_wilsonBoltzmann4D G hs β)
  have h := integral_regFineField_gauge G hNf Λ hg hΦ W_out
  have hcg : coarseGaugeOf (Nc := Nc) (fineLiftGauge (Nf := Nf) g) = g :=
    coarseGaugeOf_fineLiftGauge hNf g
  unfold regTreeGaugePartition
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_))
  have hk := stapledBlockKer_gauge_covariant (G := G) hNf hs hs_conj a
    (fineLiftGauge (Nf := Nf) g) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V
  rw [hcg] at hk
  change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out))) (gaugeTransform4D g V) *
      wilsonBoltzmann4D s β (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
        (extendTreeOne (patchNonTree hNf Λ W_in W_out))) = _
  rw [hk, wilsonBoltzmann4D_gauge_invariant s hs_conj β]

/-- **THE REGIONAL CONDITIONAL MEAN OF A GAUGE-INVARIANT OBSERVABLE IS UNCHANGED BY A GAUGE
    CHANGE OF THE COARSE FIELD INSIDE THE REGION.** For a continuous observable `F` of the
    fine field that the gauge change by the lifted gauge function does not move. -/
theorem regTreeGaugeCondExpect_gaugeTransform4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {g : Site4D Nc → G} (hg : InsideGauge Λ g)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F)
    (hFg : ∀ U : Link4D Nf → G, F (gaugeTransform4D (fineLiftGauge (Nf := Nf) g) U) = F U)
    (V : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β F (gaugeTransform4D g V) W_out =
      regTreeGaugeCondExpect G hNf Λ s a β F V W_out := by
  have hΦ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D g V) *
        wilsonBoltzmann4D s β U * F U :=
    (((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
      (continuous_id.prodMk continuous_const)).mul (continuous_wilsonBoltzmann4D G hs β)).mul
        hF
  have h := integral_regFineField_gauge G hNf Λ hg hΦ W_out
  have hcg : coarseGaugeOf (Nc := Nc) (fineLiftGauge (Nf := Nf) g) = g :=
    coarseGaugeOf_fineLiftGauge hNf g
  have hnum : ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) (gaugeTransform4D g V) *
          wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ) =
      ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V *
          wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          F (extendTreeOne (patchNonTree hNf Λ W_in W_out))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
    refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_))
    have hk := stapledBlockKer_gauge_covariant (G := G) hNf hs hs_conj a
      (fineLiftGauge (Nf := Nf) g) (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V
    rw [hcg] at hk
    change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))) (gaugeTransform4D g V) *
        wilsonBoltzmann4D s β (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out))) *
        F (gaugeTransform4D (fineLiftGauge (Nf := Nf) g)
          (extendTreeOne (patchNonTree hNf Λ W_in W_out))) = _
    rw [hk, wilsonBoltzmann4D_gauge_invariant s hs_conj β, hFg]
  unfold regTreeGaugeCondExpect
  rw [hnum, regTreeGaugePartition_gaugeTransform4D G hNf Λ hs hs_conj a β hg V W_out]

/-- **THE SECOND DIFFERENCE OF THE REGIONAL FREE ENERGY AT GAUGE-MOVED COARSE FIELDS.** The
    second difference over three coarse fields of minus the logarithm of the partition
    integral of a region is unchanged when each of the three fields is moved by its own
    gauge function inside the region. -/
theorem regFreeSecondDiff_gaugeTransform4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {gm g0 gp : Site4D Nc → G} (hgm : InsideGauge Λ gm) (hg0 : InsideGauge Λ g0)
    (hgp : InsideGauge Λ gp) (Vm V₀ Vp : Link4D Nc → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regFreeSecondDiff G hNf Λ s a β (gaugeTransform4D gm Vm) (gaugeTransform4D g0 V₀)
        (gaugeTransform4D gp Vp) W_out =
      regFreeSecondDiff G hNf Λ s a β Vm V₀ Vp W_out := by
  unfold regFreeSecondDiff
  rw [regTreeGaugePartition_gaugeTransform4D G hNf Λ hs hs_conj a β hgp Vp W_out,
    regTreeGaugePartition_gaugeTransform4D G hNf Λ hs hs_conj a β hgm Vm W_out,
    regTreeGaugePartition_gaugeTransform4D G hNf Λ hs hs_conj a β hg0 V₀ W_out]

/-- **A LOWER BOUND OF THE SECOND DIFFERENCE AT A GAUGE-MOVED TRIPLE IS ONE AT THE TRIPLE.** -/
theorem le_regFreeSecondDiff_of_gauge_moved (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {gm g0 gp : Site4D Nc → G} (hgm : InsideGauge Λ gm) (hg0 : InsideGauge Λ g0)
    (hgp : InsideGauge Λ gp) (Vm V₀ Vp : Link4D Nc → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) {c : ℝ}
    (h : c ≤ regFreeSecondDiff G hNf Λ s a β (gaugeTransform4D gm Vm)
      (gaugeTransform4D g0 V₀) (gaugeTransform4D gp Vp) W_out) :
    c ≤ regFreeSecondDiff G hNf Λ s a β Vm V₀ Vp W_out := by
  rw [← regFreeSecondDiff_gaugeTransform4D G hNf Λ hs hs_conj a β hgm hg0 hgp Vm V₀ Vp W_out]
  exact h

end

end Aperanton.RegionalPartitionIntegralUnchangedByAGaugeChangeOfTheCoarseFieldInside4D
