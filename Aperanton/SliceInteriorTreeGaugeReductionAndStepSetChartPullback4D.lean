/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
import Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

/-!
# Regional Slice Intra-Block Tree-Gauge Reduction and Step-Set Chart Pullback in 4D

## What this file proves

This module resolves both parts of the one-rung clean-slice reduction on the dyadic block-step
ladder:
1. Eliminating all fifteen intra-block spanning-tree links per block of an interior block region
   inside any fine-link slice covering the region's non-root incident links, without touching any
   link outside the slice; and
2. Decomposing Root 898's regional tree-gauge partition and conditional mean pointwise in the
   exterior configuration into its Euclidean Lie-chart box integral plus an explicit off-box
   weight ratio, welded directly to Root 897's concentric-annulus exterior-fading bound.

Specifically:

1. **Regional slice intra-block tree-gauge reduction**
   (`SliceCoversBlockInterior4D`, `regInTreeLinkSet`, `sliceRimPred4D`, `sliceRimInducedOut4D`,
   `continuous_sliceRimInducedOut4D`, `stepSetIntegral_eq_rim_nonTreeIn_integral`,
   `stepSetPartition_eq_rim_regTreeGaugePartition`,
   `stepSetCondExpect_eq_rim_regTreeGauge_ratio`):
   - Whenever the slice covers the interior region's non-root incident links, rotating each
     interior block along its fifteen spanning-tree links while keeping the gauge equal to one at
     all block origins and at all sites outside the interior region eliminates all interior tree
     links with unit Jacobian one and reduces the full slice integral to the outer rim integral of
     the interior non-tree integral at the induced exterior data.

2. **One-block collar criterion and pyramid finest-slice coverage**
   (`sliceCoversBlockInterior_of_blockCollar`, `pyrFinestSlice_covers_of_coarseProj_collar`,
   `pyrFinestSlice_covers_concentricBlockBall`,
   `pyrFinestSlice_covers_concentricBlockBall_origin`):
   - Proves that the interior slice-coverage condition holds whenever the slice contains all fine
     links starting in the one-block collar of the interior region, and instantiates this on the
     finest slice of the pyramid both for arbitrary centers and with the full dyadic halving gain
     at the origin.

3. **Pointwise Lie-chart pullback and explicit off-box weight decomposition**
   (`regInChartSet4D`, `regChartBoxPartition`, `regOffBoxPartition`, `regOffBoxWeight`,
   `nonTreeIn_regInChartSet_integral_eq_boxProbExpect`,
   `regTreeGaugePartition_eq_box_add_offBox`,
   `regTreeGaugeCondExpect_sub_boxProbExpect_le`):
   - Pulls the interior non-tree Haar integral over the regional chart cube back onto the regional
     chart-box partition times the Euclidean box conditional mean pointwise at every coarse and
     exterior configuration, splits the regional tree-gauge partition into its positive chart-box
     part plus its nonnegative off-box complement, and bounds the difference between the regional
     tree-gauge conditional mean and the chart-box mean by twice the pickup bound times the
     off-box weight share.

4. **Root-897 clean-annulus two-exterior fading with explicit off-box weights**
   (`concentricBlockAnnulus_regTreeGaugeCondExpect_twoExteriors_le`,
   `concentricBlockAnnulus_stepSetCondExpect_regNonTree_twoConfigs_le`):
   - Welds Root 897 and Root 898 to bound the difference of the regional tree-gauge conditional
     mean (and of the one-rung non-tree conditional mean) between any two clean-collar exteriors
     by the concentric-annulus shell-fading bound plus twice the pickup bound times the sum of the
     two exteriors' off-box weight shares.

## Domain of the theorems

Sections 1 and 2 hold for every compact topological group with its Haar probability measure across
all doubled four-dimensional tori. Sections 3 and 4 hold for every compact connected simple Lie
group on arbitrary doubled four-dimensional tori.
GRADE AT ENTRY (2026-12-08, the desk; root 903).

WHAT IT BINDS. The lattice's one-rung objects themselves: stepSetPartition and
stepSetCondExpect of roots 896 and 894 on a slice of fine links, the pyramid's finest slice
(finestLinkSet (pyrSlicePred ...)), regTreeGaugePartition and regTreeGaugeCondExpect of root
898, boxProbExpect of regStapledChartNegLogDensity (root 852), and root 897's box theorem.

WHAT IT PROVES.
(1) SITG1 (SliceCoversBlockInterior4D, regInTreeLinkSet, sliceRimPred4D,
    sliceRimInducedOut4D, continuous_sliceRimInducedOut4D,
    stepSetIntegral_eq_rim_nonTreeIn_integral,
    stepSetPartition_eq_rim_regTreeGaugePartition,
    stepSetCondExpect_eq_rim_regTreeGauge_ratio). A slice S COVERS a region of blocks when
    it holds every fine link that starts in the region and every fine link that enters a
    site of the region other than a block origin. For such a slice and a continuous function
    invariant under the gauge turns inside the blocks, the integral over ALL the links of S
    (tree links included) equals the integral, over the RIM (the links of S that start
    outside the region), of the integral over the region's non-tree bonds in the tree gauge
    at the exterior data induced by the rim values and the configuration off S. The fifteen
    tree links of each block of the region are integrated away with Jacobian one. Hence
    stepSetPartition S is the rim integral of regTreeGaugePartition, and stepSetCondExpect S
    is the ratio of the rim integrals of regTreeGaugePartition * regTreeGaugeCondExpect and
    of regTreeGaugePartition.
(2) SITG2 (sliceCoversBlockInterior_of_blockCollar,
    pyrFinestSlice_covers_of_coarseProj_collar, pyrFinestSlice_covers_concentricBlockBall,
    pyrFinestSlice_covers_concentricBlockBall_origin). A slice that holds every fine link
    based in the one-block collar of a region covers it; the pyramid's finest slice covers
    the ball of m blocks around a block when m + 1 <= R', and around the origin when
    m + 1 <= 2^r R'.
(3) SITG3 (regInChartSet4D, regChartBoxPartition, regOffBoxPartition, regOffBoxWeight,
    nonTreeIn_regInChartSet_integral_eq_boxProbExpect,
    regTreeGaugePartition_eq_box_add_offBox, regTreeGaugeCondExpect_sub_boxProbExpect_le).
    At ONE exterior: the region's tree-gauge integral over the chart cube is the chart-box
    partition times boxProbExpect; the partition integral is the positive box part plus the
    nonnegative off-box part, and the off-box share is in [0, 1); for a continuous pickup
    bounded by BG, |regTreeGaugeCondExpect - boxProbExpect| <= 2 BG regOffBoxWeight.
(4) SITG4 (concentricBlockAnnulus_regTreeGaugeCondExpect_twoExteriors_le,
    concentricBlockAnnulus_stepSetCondExpect_regNonTree_twoConfigs_le). On the ball of
    n + 2 shells of blocks, for two exteriors with small collar plaquettes and aligned
    active coarse links and a continuous pickup of the centre block bounded by BG:
    the two regional means differ by at most
    2 BG (exp(2 Omega_n) - 1) + 2 BG (off-box share at W1 + off-box share at W0),
    Omega_n of root 897; and the same for stepSetCondExpect over the non-tree links of the
    ball at two fine configurations with such exterior data (by root 898).

HOW IT MEETS THE OTHER ROOTS. Its first part is the reduction of the pyramid's own finest
slice (all its links): the proof line's 16.14 (E1), with the mixture over gauge turns of
16.15 written as the rim integral. Its third part states, under its own names
(regInChartSet4D, regChartBoxPartition), the chart identity at one exterior that root 901
states as regChartSetIn and regChartBoxWeight; both are in the library, and a later module
uses one of them. Its fourth part is the proof line's 16.16 (iv) (b).

ITS STRENGTH (the proof line's 16.19 (ii)). In SITG4 the off-box shares enter by their SIZE.
The bound gives a fading where the off-box share of the ball of n + 2 shells is below the
precision asked; on the upper part of the window the precision is of the order R^-4 and the
off-box share of a region is of the order of its number of cells times exp(-c beta), far
above it. For that range the statement is the ratio form across a clean group of shells
(the proof line's 16.20: the four-point inequality of root 902 and its base statement).

THE DOMAIN OF ITS THEOREMS. SITG1 and SITG2: every compact group with its Haar measure,
every doubled 4D torus Nf = 2 Nc, every slice that covers the region, every continuous
function invariant under the gauge turns that are trivial at the block origins; the
pyramid statements on the coarsest boxes cube4 M, every number r + 1 of block steps.
SITG3 and SITG4: every compact connected simple Lie group on its matrix carrier, every
chart radius 0 < r_sf with sqrt(dim) r_sf below the Haar chart radius; SITG4 a_ker in
(0, 1 / (10^17 d^2)], beta >= 0, every number n of shells, the smallness conditions on
r_sf, r_plaq, r_align of root 897.

THE CONTROL WORKS: the forged file claims that the empty slice covers the block at the
origin; the claim is false (a covering slice holds every link that starts in the block) and
it is rejected, LEAN_RC=1.

Every one of the twenty-one names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D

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
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

noncomputable section

private lemma dite_pos_sitg {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_sitg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

/-! ## Section 1. Regional slice intra-block tree-gauge reduction -/

/-- A fine-link slice `S` covers the interior gauge degrees of freedom of a block region `Λ_int`
    when every fine link starting in `Λ_int` belongs to `S` and every fine link entering a
    non-root site of `Λ_int` belongs to `S`. -/
def SliceCoversBlockInterior4D {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) (Λ_int : Finset (Site4D Nc)) : Prop :=
  (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ_int → S e) ∧
  (∀ e : Link4D Nf, fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ_int →
    (∀ z : Site4D Nc, shiftSite4D e.1 e.2 ≠ dblSite4D z) → S e)

/-- The `15 * |Λ_int|` intra-block spanning-tree links based in the blocks of `Λ_int`. -/
def regInTreeLinkSet {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ_int : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧ fineBlock4D hNf e.1 ∈ Λ_int

instance instDecidablePredRegInTreeLinkSet {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_int : Finset (Site4D Nc)) :
    DecidablePred (regInTreeLinkSet hNf Λ_int) :=
  fun e ↦ inferInstanceAs
    (Decidable (e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧ fineBlock4D hNf e.1 ∈ Λ_int))

/-- The rim fine links of `S` starting in blocks outside `Λ_int`. -/
def sliceRimPred4D {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) (Λ_int : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  S e ∧ fineBlock4D hNf e.1 ∉ Λ_int

instance instDecidablePredSliceRimPred4D {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc)) :
    DecidablePred (sliceRimPred4D hNf S Λ_int) :=
  fun e ↦ inferInstanceAs (Decidable (S e ∧ fineBlock4D hNf e.1 ∉ Λ_int))

/-- Exterior intra-block-tree-gauge non-tree field on `Λ_intᶜ` induced by a rim assignment
    `u_rim` on `sliceRimPred4D hNf S Λ_int` and the frozen exterior configuration `U` off `S`
    (with interior tree links of `Λ_int` set to `1`). -/
def sliceRimInducedOut4D {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc))
    (u_rim : Subtype (sliceRimPred4D hNf S Λ_int) → G)
    (U : Link4D Nf → G) : NonTreeOut4D Nc Nf hNf Λ_int → G :=
  regOutProj hNf Λ_int
    (patchLinks (regInTreeLinkSet hNf Λ_int) (fun _ ↦ 1)
      (patchLinks (sliceRimPred4D hNf S Λ_int) u_rim U))

/-- Joint continuity of `sliceRimInducedOut4D` in `(u_rim, U)`. -/
theorem continuous_sliceRimInducedOut4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc)) :
    Continuous (fun p : (Subtype (sliceRimPred4D hNf S Λ_int) → G) × (Link4D Nf → G) ↦
      sliceRimInducedOut4D hNf S Λ_int p.1 p.2) := by
  have hc_proj := (treeGaugeFixedNonTree_props G hNf).1
  have hc_patch1 : Continuous
      (fun p : (Subtype (sliceRimPred4D hNf S Λ_int) → G) × (Link4D Nf → G) ↦
        patchLinks (sliceRimPred4D hNf S Λ_int) p.1 p.2) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchLinks
    by_cases h : sliceRimPred4D hNf S Λ_int e
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply (⟨e, h⟩ : Subtype (sliceRimPred4D hNf S Λ_int))).comp continuous_fst
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_snd
  have hc_patch2 : Continuous
      (fun U' : Link4D Nf → G ↦
        patchLinks (regInTreeLinkSet hNf Λ_int) (fun _ ↦ (1 : G)) U') := by
    refine continuous_pi fun e ↦ ?_
    unfold patchLinks
    by_cases h : regInTreeLinkSet hNf Λ_int e
    · simp only [h, ↓reduceDIte]; exact continuous_const
    · simp only [h, ↓reduceDIte]; exact continuous_apply e
  refine continuous_pi fun v ↦ ?_
  unfold sliceRimInducedOut4D regOutProj
  exact (continuous_apply v.1).comp (hc_proj.comp (hc_patch2.comp hc_patch1))

private def sliceRestPred {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) (Λ_int : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  sliceRimPred4D hNf S Λ_int e ∨ regNonTreeLinkSet hNf Λ_int e

private instance instDecidablePredSliceRestPred {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc)) :
    DecidablePred (sliceRestPred hNf S Λ_int) :=
  fun e ↦ inferInstanceAs
    (Decidable (sliceRimPred4D hNf S Λ_int e ∨ regNonTreeLinkSet hNf Λ_int e))

private lemma integral_patchLinks_disjoint_union
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S Q₁ Q₂ : Link4D N → Prop) [DecidablePred S] [DecidablePred Q₁] [DecidablePred Q₂]
    (hunion : ∀ e : Link4D N, S e ↔ Q₁ e ∨ Q₂ e)
    (hdisj : ∀ e : Link4D N, Q₁ e → ¬ Q₂ e)
    {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) (U : Link4D N → G) :
    (∫ u : Subtype S → G, Φ (patchLinks S u U)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G))) =
      ∫ u₁ : Subtype Q₁ → G,
        (∫ u₂ : Subtype Q₂ → G,
          Φ (patchLinks Q₂ u₂ (patchLinks Q₁ u₁ U))
          ∂(Measure.pi (fun _ : Subtype Q₂ ↦ probHaar G)))
        ∂(Measure.pi (fun _ : Subtype Q₁ ↦ probHaar G)) := by
  let e₁ : {x : Subtype S // Q₁ x.1} ≃ Subtype Q₁ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, (hunion y.1).mpr (Or.inl y.2)⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {x : Subtype S // ¬ Q₁ x.1} ≃ Subtype Q₂ :=
    { toFun := fun x ↦ ⟨x.1.1, ((hunion x.1.1).mp x.1.2).resolve_left x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, (hunion y.1).mpr (Or.inr y.2)⟩, fun h1 ↦ hdisj y.1 h1 y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let me_split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Subtype S ↦ G) (fun x : Subtype S ↦ Q₁ x.1)
  let me₁ := MeasurableEquiv.piCongrLeft (fun _ : {x : Subtype S // Q₁ x.1} ↦ G) e₁.symm
  let me₂ := MeasurableEquiv.piCongrLeft (fun _ : {x : Subtype S // ¬ Q₁ x.1} ↦ G) e₂.symm
  let me_in := (me₁.prodCongr me₂).trans me_split.symm
  let μS : Measure (Subtype S → G) := Measure.pi (fun _ : Subtype S ↦ probHaar G)
  let μ₁ : Measure (Subtype Q₁ → G) := Measure.pi (fun _ : Subtype Q₁ ↦ probHaar G)
  let μ₂ : Measure (Subtype Q₂ → G) := Measure.pi (fun _ : Subtype Q₂ ↦ probHaar G)
  have : IsProbabilityMeasure μ₁ := by unfold μ₁; infer_instance
  have : IsProbabilityMeasure μ₂ := by unfold μ₂; infer_instance
  have hmp_split : MeasurePreserving me_split μS
      ((Measure.pi (fun _ : {x : Subtype S // Q₁ x.1} ↦ probHaar G)).prod
        (Measure.pi (fun _ : {x : Subtype S // ¬ Q₁ x.1} ↦ probHaar G))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Subtype S ↦ probHaar G) (fun x : Subtype S ↦ Q₁ x.1)
  have hmp₁ : MeasurePreserving me₁ μ₁
      (Measure.pi (fun _ : {x : Subtype S // Q₁ x.1} ↦ probHaar G)) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : {x : Subtype S // Q₁ x.1} ↦ probHaar G) e₁.symm
  have hmp₂ : MeasurePreserving me₂ μ₂
      (Measure.pi (fun _ : {x : Subtype S // ¬ Q₁ x.1} ↦ probHaar G)) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : {x : Subtype S // ¬ Q₁ x.1} ↦ probHaar G) e₂.symm
  have hmp_in : MeasurePreserving me_in (μ₁.prod μ₂) μS :=
    hmp_split.symm.comp (hmp₁.prod hmp₂)
  have hpatch_eq : ∀ p : (Subtype Q₁ → G) × (Subtype Q₂ → G),
      patchLinks S (me_in p) U = patchLinks Q₂ p.2 (patchLinks Q₁ p.1 U) := by
    rintro ⟨u₁, u₂⟩
    funext e
    by_cases h1 : Q₁ e
    · have h2 : ¬ Q₂ e := hdisj e h1
      have hS : S e := (hunion e).mpr (Or.inl h1)
      rw [patchLinks_of_pos S _ U hS, patchLinks_of_neg Q₂ u₂ _ h2, patchLinks_of_pos Q₁ u₁ U h1]
      change (if h : Q₁ e then me₁ u₁ ⟨⟨e, hS⟩, h⟩ else me₂ u₂ ⟨⟨e, hS⟩, h⟩) = u₁ ⟨e, h1⟩
      rw [dite_pos_sitg h1]
      change Equiv.piCongrLeft (fun _ : {x : Subtype S // Q₁ x.1} ↦ G) e₁.symm u₁
        (e₁.symm ⟨e, h1⟩) = u₁ ⟨e, h1⟩
      exact Equiv.piCongrLeft_apply_apply (fun _ : {x : Subtype S // Q₁ x.1} ↦ G) e₁.symm u₁
        ⟨e, h1⟩
    · by_cases h2 : Q₂ e
      · have hS : S e := (hunion e).mpr (Or.inr h2)
        rw [patchLinks_of_pos S _ U hS, patchLinks_of_pos Q₂ u₂ _ h2]
        change (if h : Q₁ e then me₁ u₁ ⟨⟨e, hS⟩, h⟩ else me₂ u₂ ⟨⟨e, hS⟩, h⟩) = u₂ ⟨e, h2⟩
        rw [dite_neg_sitg h1]
        change Equiv.piCongrLeft (fun _ : {x : Subtype S // ¬ Q₁ x.1} ↦ G) e₂.symm u₂
          (e₂.symm ⟨e, h2⟩) = u₂ ⟨e, h2⟩
        exact Equiv.piCongrLeft_apply_apply (fun _ : {x : Subtype S // ¬ Q₁ x.1} ↦ G) e₂.symm u₂
          ⟨e, h2⟩
      · have hS : ¬ S e := fun h ↦ by
          rcases (hunion e).mp h with hq1 | hq2
          · exact h1 hq1
          · exact h2 hq2
        rw [patchLinks_of_neg S _ U hS, patchLinks_of_neg Q₂ u₂ _ h2,
          patchLinks_of_neg Q₁ u₁ U h1]
  have hc_joint : Continuous
      (fun p : (Subtype Q₁ → G) × (Subtype Q₂ → G) ↦
        patchLinks Q₂ p.2 (patchLinks Q₁ p.1 U)) := by
    refine continuous_pi fun e ↦ ?_
    by_cases h2 : Q₂ e
    · simp_rw [patchLinks_of_pos Q₂ _ _ h2]
      exact (continuous_apply (⟨e, h2⟩ : Subtype Q₂)).comp continuous_snd
    · simp_rw [patchLinks_of_neg Q₂ _ _ h2]
      by_cases h1 : Q₁ e
      · simp_rw [patchLinks_of_pos Q₁ _ _ h1]
        exact (continuous_apply (⟨e, h1⟩ : Subtype Q₁)).comp continuous_fst
      · simp_rw [patchLinks_of_neg Q₁ _ _ h1]
        exact continuous_const
  rw [show Measure.pi (fun _ : Subtype S ↦ probHaar G) = μS from rfl,
    ← hmp_in.map_eq, me_in.measurableEmbedding.integral_map]
  simp_rw [hpatch_eq]
  have hint : Integrable
      (fun p : (Subtype Q₁ → G) × (Subtype Q₂ → G) ↦
        Φ (patchLinks Q₂ p.2 (patchLinks Q₁ p.1 U))) (μ₁.prod μ₂) :=
    (hΦ.comp hc_joint).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_prod _ hint

private lemma condStepSite_blockSite4D_prefix_sitg {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (b₀ b₁ b₂ : Bool) :
    condStepSite (dblSite4D (Nf := Nf) x) 0 b₀ = blockSite4D x ![b₀, false, false, false] ∧
    condStepSite (condStepSite (dblSite4D (Nf := Nf) x) 0 b₀) 1 b₁ =
      blockSite4D x ![b₀, b₁, false, false] ∧
    condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) 0 b₀) 1 b₁) 2 b₂ =
      blockSite4D x ![b₀, b₁, b₂, false] := by
  have hcs : ∀ (w : Site4D Nf) (ν ρ : Fin 4) (b : Bool),
      condStepSite w ν b ρ =
        w ρ + (if ρ = ν then (boolStep b : ZMod (Nf ρ)) else 0) := by
    intro w ν ρ b
    cases b
    · simp [condStepSite, boolStep]
    · by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · simp [condStepSite, shiftSite4D, h]
  refine ⟨?_, ?_, ?_⟩
  · funext ρ; rw [hcs]; fin_cases ρ <;> simp [blockSite4D, fineOffset, boolStep]
  · funext ρ; rw [hcs, hcs]
    fin_cases ρ <;> simp [blockSite4D, fineOffset, boolStep]
  · funext ρ; rw [hcs, hcs, hcs]
    fin_cases ρ <;> simp [blockSite4D, fineOffset, boolStep]

private lemma intraBlockTreeGauge_patchInTree_out_eq_one
    {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_int : Finset (Site4D Nc))
    (u_tr : Subtype (regInTreeLinkSet hNf Λ_int) → G)
    {y : Site4D Nf} (hy : fineBlock4D hNf y ∉ Λ_int) :
    intraBlockTreeGauge hNf
      (patchLinks (regInTreeLinkSet hNf Λ_int) u_tr (fun _ ↦ 1)) y = 1 := by
  set U_tr := patchLinks (regInTreeLinkSet hNf Λ_int) u_tr (fun _ ↦ (1 : G))
  unfold intraBlockTreeGauge
  set p := (blockSiteEquiv hNf).symm y
  have hp : p.1 ∉ Λ_int := hy
  obtain ⟨hw1, hw2, hw3⟩ := condStepSite_blockSite4D_prefix_sitg (Nf := Nf) p.1
    (p.2 0) (p.2 1) (p.2 2)
  have h1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      condStepHol U_tr (blockSite4D p.1 ξ) ν b = 1 := by
    intro ξ ν b
    cases b
    · rfl
    · change U_tr (blockSite4D p.1 ξ, ν) = 1
      refine patchLinks_of_neg (regInTreeLinkSet hNf Λ_int) u_tr _ fun hmem ↦ hp ?_
      have hm2 := hmem.2
      rwa [fineBlock4D_blockSite4D hNf p.1 ξ] at hm2
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [hw3, hw2, hw1, ← blockSite4D_zeroParity (Nc := Nc) (Nf := Nf) p.1,
    h1, h1, h1, h1, mul_one, mul_one, mul_one]

/-- **`SITG1` (`stepSetIntegral_eq_rim_nonTreeIn_integral`).**
    Exact two-step intra-block tree-gauge elimination on any slice `S` covering `Λ_int`:
    integrating any continuous intra-block-gauge-invariant observable `Φ (patchLinks S u U)` over
    all `u : Subtype S → G` equals the rim integral over `sliceRimPred4D hNf S Λ_int` of the
    `NonTreeIn4D` integral at `sliceRimInducedOut4D hNf S Λ_int u_rim U`, eliminating all
    `15 * |Λ_int|` interior spanning-tree links with exact unit Jacobian `1`. -/
theorem stepSetIntegral_eq_rim_nonTreeIn_integral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc))
    (hcov : SliceCoversBlockInterior4D hNf S Λ_int)
    {Φ : (Link4D Nf → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G, Φ (gaugeTransform4D g U') = Φ U')
    (U : Link4D Nf → G) :
    (∫ u : Subtype S → G, Φ (patchLinks S u U)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G))) =
      ∫ u_rim : Subtype (sliceRimPred4D hNf S Λ_int) → G,
        (∫ W_in : NonTreeIn4D Nc Nf hNf Λ_int → G,
          Φ (extendTreeOne
            (patchNonTree hNf Λ_int W_in (sliceRimInducedOut4D hNf S Λ_int u_rim U)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_int))
        ∂(Measure.pi (fun _ : Subtype (sliceRimPred4D hNf S Λ_int) ↦ probHaar G)) := by
  let S_tr := regInTreeLinkSet hNf Λ_int
  let S_rim := sliceRimPred4D hNf S Λ_int
  let S_nt := regNonTreeLinkSet hNf Λ_int
  let S_rest := sliceRestPred hNf S Λ_int
  have hunion1 : ∀ e : Link4D Nf, S e ↔ S_tr e ∨ S_rest e := fun e ↦ by
    constructor
    · intro hS
      by_cases hfb : fineBlock4D hNf e.1 ∈ Λ_int
      · by_cases htr : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · exact Or.inl ⟨htr, hfb⟩
        · exact Or.inr (Or.inr ⟨htr, hfb⟩)
      · exact Or.inr (Or.inl ⟨hS, hfb⟩)
    · rintro (htr | (hrim | hnt))
      · exact hcov.1 e htr.2
      · exact hrim.1
      · exact hcov.1 e hnt.2
  have hdisj1 : ∀ e : Link4D Nf, S_tr e → ¬ S_rest e := by
    rintro e ⟨htr, hfb⟩ (⟨_, hnot⟩ | ⟨hnot_tr, _⟩)
    · exact hnot hfb
    · exact hnot_tr htr
  have hdisj2 : ∀ e : Link4D Nf, S_rim e → ¬ S_nt e :=
    fun _ hrim hnt ↦ hrim.2 hnt.2
  -- Step A: Split `S = S_tr ⊔ S_rest` and gauge away `u_tr` via `g_in(u_tr)`
  rw [integral_patchLinks_disjoint_union G S S_tr S_rest hunion1 hdisj1 hΦ_cont U]
  have htr_const : ∀ u_tr : Subtype S_tr → G,
      (∫ u_rest : Subtype S_rest → G,
        Φ (patchLinks S_rest u_rest (patchLinks S_tr u_tr U))
        ∂(Measure.pi (fun _ : Subtype S_rest ↦ probHaar G))) =
      (∫ u_rest : Subtype S_rest → G,
        Φ (patchLinks S_rest u_rest (patchLinks S_tr (fun _ ↦ 1) U))
        ∂(Measure.pi (fun _ : Subtype S_rest ↦ probHaar G))) := by
    intro u_tr
    set U_tr := patchLinks S_tr u_tr (fun _ ↦ (1 : G))
    set g := intraBlockTreeGauge hNf U_tr
    have hgc : coarseGaugeOf (Nc := Nc) g = 1 := coarseGaugeOf_intraBlockTreeGauge hNf U_tr
    let bilat : (Subtype S_rest → G) ≃ᵐ (Subtype S_rest → G) :=
      MeasurableEquiv.piCongrRight fun x : Subtype S_rest ↦
        (MeasurableEquiv.mulLeft (g x.1.1)).trans
          (MeasurableEquiv.mulRight (g (shiftSite4D x.1.1 x.1.2))⁻¹)
    have hmp_bilat : MeasurePreserving bilat
        (Measure.pi (fun _ : Subtype S_rest ↦ probHaar G))
        (Measure.pi (fun _ : Subtype S_rest ↦ probHaar G)) :=
      MeasureTheory.measurePreserving_pi
        (fun _ : Subtype S_rest ↦ probHaar G)
        (fun _ : Subtype S_rest ↦ probHaar G)
        (fun x : Subtype S_rest ↦
          measurePreserving_bilateral_mul G (g x.1.1) (g (shiftSite4D x.1.1 x.1.2))⁻¹)
    have hg_off : ∀ {y : Site4D Nf},
        (fineBlock4D hNf y ∉ Λ_int ∨ ∃ z : Site4D Nc, y = dblSite4D z) → g y = 1 := by
      rintro y (hout | ⟨z, rfl⟩)
      · exact intraBlockTreeGauge_patchInTree_out_eq_one hNf Λ_int u_tr hout
      · exact congrFun hgc z
    have hgt_eq : ∀ u_rest : Subtype S_rest → G,
        gaugeTransform4D g (patchLinks S_rest u_rest (patchLinks S_tr u_tr U)) =
          patchLinks S_rest (bilat u_rest) (patchLinks S_tr (fun _ ↦ 1) U) := by
      intro u_rest
      funext e
      by_cases hr : S_rest e
      · rw [patchLinks_of_pos S_rest (bilat u_rest) _ hr]
        change g e.1 * patchLinks S_rest u_rest (patchLinks S_tr u_tr U) e *
            (g (shiftSite4D e.1 e.2))⁻¹ =
          g e.1 * u_rest ⟨e, hr⟩ * (g (shiftSite4D e.1 e.2))⁻¹
        rw [patchLinks_of_pos S_rest u_rest _ hr]
      · rw [patchLinks_of_neg S_rest (bilat u_rest) _ hr]
        by_cases ht : S_tr e
        · rw [patchLinks_of_pos S_tr (fun _ ↦ 1) U ht]
          have hval : patchLinks S_rest u_rest (patchLinks S_tr u_tr U) e = U_tr e := by
            rw [patchLinks_of_neg S_rest u_rest _ hr, patchLinks_of_pos S_tr u_tr U ht]
            dsimp only [U_tr]
            rw [patchLinks_of_pos S_tr u_tr _ ht]
          unfold gaugeTransform4D
          rw [hval]
          change gaugeTransform4D (intraBlockTreeGauge hNf U_tr) U_tr e = 1
          obtain ⟨t_idx, _, rfl⟩ := Finset.mem_image.mp ht.1
          exact intraBlockTreeGauge_fixes_tree hNf U_tr t_idx
        · rw [patchLinks_of_neg S_tr (fun _ ↦ 1) U ht]
          have hnotS : ¬ S e := fun hS ↦ by
            rcases (hunion1 e).mp hS with h1 | h2
            · exact ht h1
            · exact hr h2
          have hsrc : g e.1 = 1 :=
            hg_off (Or.inl fun hfb ↦ hnotS (hcov.1 e hfb))
          have hdst : g (shiftSite4D e.1 e.2) = 1 := by
            by_cases hfb_d : fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ_int
            · refine hg_off (Or.inr ?_)
              by_contra hno_root
              exact hnotS (hcov.2 e hfb_d fun z hzd ↦ hno_root ⟨z, hzd⟩)
            · exact hg_off (Or.inl hfb_d)
          unfold gaugeTransform4D
          rw [patchLinks_of_neg S_rest u_rest _ hr, patchLinks_of_neg S_tr u_tr U ht,
            hsrc, hdst, one_mul, inv_one, mul_one]
    calc (∫ u_rest : Subtype S_rest → G,
          Φ (patchLinks S_rest u_rest (patchLinks S_tr u_tr U))
          ∂(Measure.pi (fun _ : Subtype S_rest ↦ probHaar G)))
        = ∫ u_rest : Subtype S_rest → G,
            Φ (patchLinks S_rest (bilat u_rest) (patchLinks S_tr (fun _ ↦ 1) U))
            ∂(Measure.pi (fun _ : Subtype S_rest ↦ probHaar G)) := by
          refine integral_congr_ae (Eventually.of_forall fun u_rest ↦ ?_)
          dsimp only
          rw [← hΦ_inv g hgc, hgt_eq u_rest]
      _ = ∫ u_rest : Subtype S_rest → G,
            Φ (patchLinks S_rest u_rest (patchLinks S_tr (fun _ ↦ 1) U))
            ∂(Measure.pi (fun _ : Subtype S_rest ↦ probHaar G)) :=
          hmp_bilat.integral_comp'
            (fun u_rest : Subtype S_rest → G ↦
              Φ (patchLinks S_rest u_rest (patchLinks S_tr (fun _ ↦ 1) U)))
  have : IsProbabilityMeasure (Measure.pi (fun _ : Subtype S_tr ↦ probHaar G)) :=
    inferInstance
  simp_rw [htr_const, integral_const, probReal_univ, one_smul]
  -- Step B: Split `S_rest = S_rim ⊔ S_nt` and apply Root 898 `ONT2`
  rw [integral_patchLinks_disjoint_union G S_rest S_rim S_nt (fun _ ↦ Iff.rfl) hdisj2 hΦ_cont
    (patchLinks S_tr (fun _ ↦ 1) U)]
  refine integral_congr_ae (Eventually.of_forall fun u_rim ↦ ?_)
  dsimp only
  have hcomm : patchLinks S_rim u_rim (patchLinks S_tr (fun _ ↦ 1) U) =
      patchLinks S_tr (fun _ ↦ 1) (patchLinks S_rim u_rim U) := by
    funext e
    by_cases hrim : S_rim e
    · have hnot_tr : ¬ S_tr e := fun htr ↦ hrim.2 htr.2
      rw [patchLinks_of_pos S_rim u_rim _ hrim, patchLinks_of_neg S_tr _ _ hnot_tr,
        patchLinks_of_pos S_rim u_rim U hrim]
    · rw [patchLinks_of_neg S_rim u_rim _ hrim]
      by_cases htr : S_tr e
      · rw [patchLinks_of_pos S_tr _ U htr, patchLinks_of_pos S_tr _ _ htr]
      · rw [patchLinks_of_neg S_tr _ U htr, patchLinks_of_neg S_tr _ _ htr,
          patchLinks_of_neg S_rim u_rim U hrim]
  rw [hcomm]
  exact integral_patchLinks_regNonTree_eq_treeGauge G hNf Λ_int hΦ_inv
    (patchLinks S_tr (fun _ ↦ 1) (patchLinks S_rim u_rim U))

/-- **`SITG1` (`stepSetPartition_eq_rim_regTreeGaugePartition`).**
    On any slice `S` covering `Λ_int`, `stepSetPartition` (Root 896) equals the rim integral over
    `sliceRimPred4D hNf S Λ_int` of Root 898's `regTreeGaugePartition` at
    `sliceRimInducedOut4D hNf S Λ_int u_rim U`. -/
theorem stepSetPartition_eq_rim_regTreeGaugePartition
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc))
    (hcov : SliceCoversBlockInterior4D hNf S Λ_int)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U =
      ∫ u_rim : Subtype (sliceRimPred4D hNf S Λ_int) → G,
        regTreeGaugePartition G hNf Λ_int s a β Vc
          (sliceRimInducedOut4D hNf S Λ_int u_rim U)
        ∂(Measure.pi (fun _ : Subtype (sliceRimPred4D hNf S Λ_int) ↦ probHaar G)) := by
  unfold stepSetPartition regTreeGaugePartition
  exact stepSetIntegral_eq_rim_nonTreeIn_integral G hNf S Λ_int hcov
    (Φ := fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U')
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β))
    (fun g hg U' ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hg U' Vc,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β g U'])
    U

/-- **`SITG1` (`stepSetCondExpect_eq_rim_regTreeGauge_ratio`).**
    On any slice `S` covering `Λ_int` and any continuous intra-block-gauge-invariant pickup `F`,
    `stepSetCondExpect` (Root 894) equals the rim-weighted ratio of Root 898's
    `regTreeGaugePartition * regTreeGaugeCondExpect` over `regTreeGaugePartition`. -/
theorem stepSetCondExpect_eq_rim_regTreeGauge_ratio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Λ_int : Finset (Site4D Nc))
    (hcov : SliceCoversBlockInterior4D hNf S Λ_int)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {F : (Link4D Nf → G) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U' : Link4D Nf → G, F (gaugeTransform4D g U') = F U')
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U =
      (∫ u_rim : Subtype (sliceRimPred4D hNf S Λ_int) → G,
        (∫ W_in : NonTreeIn4D Nc Nf hNf Λ_int → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
              (extendTreeOne (patchNonTree hNf Λ_int W_in
                (sliceRimInducedOut4D hNf S Λ_int u_rim U))) Vc *
            wilsonBoltzmann4D s β
              (extendTreeOne (patchNonTree hNf Λ_int W_in
                (sliceRimInducedOut4D hNf S Λ_int u_rim U))) *
            F (extendTreeOne (patchNonTree hNf Λ_int W_in
              (sliceRimInducedOut4D hNf S Λ_int u_rim U)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_int))
        ∂(Measure.pi (fun _ : Subtype (sliceRimPred4D hNf S Λ_int) ↦ probHaar G))) /
      (∫ u_rim : Subtype (sliceRimPred4D hNf S Λ_int) → G,
        regTreeGaugePartition G hNf Λ_int s a β Vc
          (sliceRimInducedOut4D hNf S Λ_int u_rim U)
        ∂(Measure.pi (fun _ : Subtype (sliceRimPred4D hNf S Λ_int) ↦ probHaar G))) := by
  have hnum := stepSetIntegral_eq_rim_nonTreeIn_integral G hNf S Λ_int hcov
    (Φ := fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * F U')
    (((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)).mul hF_cont)
    (fun g hg U' ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hg U' Vc,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β g U', hF_inv g hg U'])
    U
  have hden := stepSetPartition_eq_rim_regTreeGaugePartition G hNf S Λ_int hcov
    hs hs_conj a β Vc U
  unfold stepSetPartition at hden
  unfold stepSetCondExpect
  rw [hnum, hden]

/-! ## Section 2. One-block collar criterion and pyramid finest-slice coverage -/

/-- **`SITG2` (`sliceCoversBlockInterior_of_blockCollar`).**
    Any fine-link slice `S` containing all fine links based in the `1`-block collar
    `regCollarBlocks Nc 1 Λ_int` satisfies `SliceCoversBlockInterior4D hNf S Λ_int`. -/
theorem sliceCoversBlockInterior_of_blockCollar
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (S : Link4D Nf → Prop) (Λ_int : Finset (Site4D Nc))
    (hcol : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 1 Λ_int → S e) :
    SliceCoversBlockInterior4D hNf S Λ_int := by
  refine ⟨fun e he ↦ hcol e (subset_regCollarBlocks 1 Λ_int he), fun e he _ ↦ hcol e ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineBlock4D hNf (shiftSite4D e.1 e.2), he, ?_⟩
  exact (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf e.1 e.2).2

/-- **`SITG2` (`pyrFinestSlice_covers_of_coarseProj_collar`).**
    At the finest level of a ladder of `r + 1` block steps over `cube4 M`,
    `finestLinkSet (pyrSlicePred M (r + 1) R' z)` covers `Λ_int` whenever every block in the
    `1`-block collar of `Λ_int` projects within `R'` of `z` on `cube4 M`. -/
theorem pyrFinestSlice_covers_of_coarseProj_collar
    {M r R' : ℕ} [NeZero M] (z : Site4D (cube4 M))
    (Λ_int : Finset (Site4D (scaleBox4D r (cube4 M))))
    (hproj : ∀ w ∈ regCollarBlocks (scaleBox4D r (cube4 M)) 1 Λ_int,
      torusInfDist M z (coarseProjSite r w) ≤ R') :
    SliceCoversBlockInterior4D (fun _ ↦ rfl)
      (finestLinkSet (pyrSlicePred M (r + 1) R' z)) Λ_int := by
  refine sliceCoversBlockInterior_of_blockCollar (fun _ ↦ rfl)
    (finestLinkSet (pyrSlicePred M (r + 1) R' z)) Λ_int fun e he ↦ ?_
  change torusInfDist M z (coarseProjSite (r + 1) e.1) ≤ R' ∧ r + 1 = r + 1
  refine ⟨?_, rfl⟩
  change torusInfDist M z (coarseProjSite r (halfSite4D e.1)) ≤ R'
  rw [← fineBlock4D_eq_halfSite4D e.1]
  exact hproj _ he

/-- **`SITG2` (`pyrFinestSlice_covers_concentricBlockBall`).**
    For every level-`r` center `z_r` and every radius `m` with `m + 1 ≤ R'`,
    `finestLinkSet (pyrSlicePred M (r + 1) R' (coarseProjSite r z_r))` covers
    `concentricBlockBall4D z_r m`. -/
theorem pyrFinestSlice_covers_concentricBlockBall
    {M r m R' : ℕ} [NeZero M] (z_r : Site4D (scaleBox4D r (cube4 M)))
    (hm : m + 1 ≤ R') :
    SliceCoversBlockInterior4D (fun _ ↦ rfl)
      (finestLinkSet (pyrSlicePred M (r + 1) R' (coarseProjSite r z_r)))
      (concentricBlockBall4D z_r m) := by
  refine pyrFinestSlice_covers_of_coarseProj_collar (coarseProjSite r z_r)
    (concentricBlockBall4D z_r m) fun w hw ↦ ?_
  obtain ⟨_, w₀, hw₀, hdist1⟩ := Finset.mem_filter.mp hw
  have hw₀_m : siteInfDist z_r w₀ ≤ m := (Finset.mem_filter.mp hw₀).2
  have hzw : siteInfDist z_r w ≤ m + 1 := by
    have htr := siteInfDist_triangle z_r w₀ w
    rw [siteInfDist_symm w w₀] at hdist1
    omega
  rw [← siteInfDist_cube4]
  exact (siteInfDist_coarseProjSite_le r z_r w).trans (hzw.trans hm)

private lemma torusCoordDist_zero_half_le_of_le_two_mul {N D : ℕ} [NeZero N]
    (u : ZMod (2 * N)) (h : torusCoordDist (2 * N) 0 u ≤ 2 * D) :
    torusCoordDist N 0 (((u.val / 2 : ℕ) : ZMod N)) ≤ D := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : NeZero (2 * N) := ⟨by omega⟩
  have hval_cast : ∀ (k : ℕ), ((k : ZMod N).val) ≤ k := fun k ↦ by
    rw [ZMod.val_natCast]; exact Nat.mod_le k N
  by_cases hDN : N ≤ D
  · unfold torusCoordDist
    exact (min_le_left _ _).trans ((ZMod.val_lt _).le.trans hDN)
  · have hDN' : D < N := Nat.lt_of_not_le hDN
    unfold torusCoordDist at h
    simp only [zero_sub, sub_zero] at h
    rcases le_total (-u).val u.val with hneg | hpos
    · rw [min_eq_left hneg] at h
      by_cases hu0 : u = 0
      · subst hu0
        unfold torusCoordDist
        simp
      · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun hv ↦ hu0 (by
          rw [← ZMod.natCast_zmod_val u, hv, Nat.cast_zero])
        have hu_lt : u.val < 2 * N := ZMod.val_lt u
        have hneg_val : (-u).val = 2 * N - u.val := by
          have heq : (-u) = ((2 * N - u.val : ℕ) : ZMod (2 * N)) := by
            have hsum : u + ((2 * N - u.val : ℕ) : ZMod (2 * N)) = 0 := by
              conv_lhs => arg 1; rw [← ZMod.natCast_zmod_val u]
              rw [← Nat.cast_add, show u.val + (2 * N - u.val) = 2 * N by omega, ZMod.natCast_self]
            exact neg_eq_iff_add_eq_zero.mpr hsum
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
        have hq_ge : N - D ≤ u.val / 2 := by omega
        have hq_lt : u.val / 2 < N := by omega
        set q := u.val / 2
        unfold torusCoordDist
        have hsub : (0 : ZMod N) - ((q : ℕ) : ZMod N) = ((N - q : ℕ) : ZMod N) := by
          rw [zero_sub, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
            show q + (N - q) = N by omega, ZMod.natCast_self]
        refine (min_le_left _ _).trans ?_
        rw [hsub]
        exact (hval_cast (N - q)).trans (by omega)
    · rw [min_eq_right hpos] at h
      unfold torusCoordDist
      rw [sub_zero]
      exact (min_le_right _ _).trans ((hval_cast (u.val / 2)).trans (by omega))

private lemma siteInfDist_zero_coarseProjSite_le_of_le_two_pow_mul :
    ∀ (r : ℕ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
      (w : Site4D (scaleBox4D r Nc)) {R' : ℕ},
      siteInfDist (0 : Site4D (scaleBox4D r Nc)) w ≤ 2 ^ r * R' →
      siteInfDist (0 : Site4D Nc) (coarseProjSite r w) ≤ R'
  | 0, _, _, _, _, h => by
      rw [Nat.pow_zero, Nat.one_mul] at h
      exact h
  | r + 1, Nc, _, w, R', h => by
      have hhalf : siteInfDist (0 : Site4D (scaleBox4D r Nc)) (halfSite4D w) ≤ 2 ^ r * R' := by
        unfold siteInfDist
        refine Finset.sup_le fun μ _ ↦ ?_
        have hμ : torusCoordDist (2 * scaleBox4D r Nc μ) 0 (w μ) ≤ 2 * (2 ^ r * R') := by
          have hle : torusCoordDist (scaleBox4D (r + 1) Nc μ) 0 (w μ) ≤
              siteInfDist (0 : Site4D (scaleBox4D (r + 1) Nc)) w :=
            Finset.le_sup
              (f := fun ν : Fin 4 ↦
                torusCoordDist (scaleBox4D (r + 1) Nc ν)
                  ((0 : Site4D (scaleBox4D (r + 1) Nc)) ν) (w ν))
              (Finset.mem_univ μ)
          have hmul : 2 ^ (r + 1) * R' = 2 * (2 ^ r * R') := by rw [pow_succ]; ring
          exact hle.trans (hmul ▸ h)
        exact torusCoordDist_zero_half_le_of_le_two_mul (w μ) hμ
      exact siteInfDist_zero_coarseProjSite_le_of_le_two_pow_mul r (halfSite4D w) hhalf

/-- **`SITG2` (`pyrFinestSlice_covers_concentricBlockBall_origin`).**
    Sharp dyadic-gain coverage at the origin: whenever `m + 1 ≤ 2 ^ r * R'`,
    `finestLinkSet (pyrSlicePred M (r + 1) R' 0)` covers `concentricBlockBall4D 0 m` on
    `scaleBox4D r (cube4 M)` (giving `2 ^ r - 1` concentric block shells even at `R' = 1`). -/
theorem pyrFinestSlice_covers_concentricBlockBall_origin
    {M r m R' : ℕ} [NeZero M] (hm : m + 1 ≤ 2 ^ r * R') :
    SliceCoversBlockInterior4D (fun _ ↦ rfl)
      (finestLinkSet (pyrSlicePred M (r + 1) R' (0 : Site4D (cube4 M))))
      (concentricBlockBall4D (0 : Site4D (scaleBox4D r (cube4 M))) m) := by
  refine pyrFinestSlice_covers_of_coarseProj_collar (0 : Site4D (cube4 M))
    (concentricBlockBall4D (0 : Site4D (scaleBox4D r (cube4 M))) m) fun w hw ↦ ?_
  obtain ⟨_, w₀, hw₀, hdist1⟩ := Finset.mem_filter.mp hw
  have hw₀_m : siteInfDist 0 w₀ ≤ m := (Finset.mem_filter.mp hw₀).2
  have h0w : siteInfDist (0 : Site4D (scaleBox4D r (cube4 M))) w ≤ 2 ^ r * R' := by
    have htr := siteInfDist_triangle (0 : Site4D (scaleBox4D r (cube4 M))) w₀ w
    rw [siteInfDist_symm w w₀] at hdist1
    omega
  rw [← siteInfDist_cube4]
  exact siteInfDist_zero_coarseProjSite_le_of_le_two_pow_mul r w h0w

/-! ## Section 3. Pointwise Lie-chart pullback and off-box weight -/

/-- Interior non-tree Lie-chart cube around `W_bg_Λ` on `NonTreeIn4D Nc Nf hNf Λ → G`. -/
def regInChartSet4D {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ) :
    Set (NonTreeIn4D Nc Nf hNf Λ → G) :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  { W_in : NonTreeIn4D Nc Nf hNf Λ → G |
    ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      carrierOnto L (W_in u) ∈
        (fun g : H ↦ carrierOnto L (W_bg_Λ u) * g) '' expCubeSet H hCl r_sf }

/-- In-box part of `regTreeGaugePartition` on `[-r_sf, r_sf] ^ {regBlockFibreDim L hNf Λ}`. -/
def regChartBoxPartition {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
    boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ))

/-- Off-box complement part of `regTreeGaugePartition` outside `regInChartSet4D`. -/
def regOffBoxPartition {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  ∫ W_in in (regInChartSet4D L hNf Λ W_bg_Λ r_sf)ᶜ,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (extendTreeOne (patchNonTree hNf Λ W_in W_out))
    ∂(nonTreeInHaar4D G Nc Nf hNf Λ)

/-- Off-box weight share `Z_off / Z_tot ∈ [0, 1)` of `regTreeGaugePartition` outside the chart
    box `[-r_sf, r_sf] ^ {regBlockFibreDim L hNf Λ}`. -/
def regOffBoxWeight {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  regOffBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out /
    regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out

private lemma cubeIterIntegral_eq_boxIterIntegral_sitg :
    ∀ (n : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → ℝ),
      cubeIterIntegral n a b f = boxIterIntegral n a b f
  | 0, _, _, _ => rfl
  | d + 1, a, b, f => by
      simp only [cubeIterIntegral, boxIterIntegral]
      congr 1; funext x₀
      exact cubeIterIntegral_eq_boxIterIntegral_sitg d a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma boxIterIntegral_congr_on_sitg :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f g : (Fin n → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin n → ℝ, (∀ i : Fin n, x i ∈ Set.Icc a b) → f x = g x) →
      boxIterIntegral n a b f = boxIterIntegral n a b g
  | 0, _, _, _, _, _, _, _, hfg => hfg Fin.elim0 fun i ↦ i.elim0
  | d + 1, a, b, hab, f, g, hf, hg, hfg => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le hab] at hx₀
      have hc_cons : Continuous (fun xs : Fin d → ℝ ↦ @Fin.cons d (fun _ ↦ ℝ) x₀ xs) := by
        refine continuous_pi fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_const
        · exact continuous_apply j
      refine boxIterIntegral_congr_on_sitg d hab (hf.comp hc_cons) (hg.comp hc_cons)
        fun xs hxs ↦ hfg (Fin.cons x₀ xs) fun i ↦ ?_
      refine Fin.cases hx₀ (fun j ↦ hxs j) i

private lemma exp_neg_regStapledChartNegLogDensity_on_box_sitg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx_Λ : ∀ i : Fin (regBlockFibreDim L hNf Λ), x_Λ i ∈ Set.Icc (-r_sf) r_sf) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ) =
      stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ))
          (fun ℓ ↦ carrierOnto L (Vc ℓ)) *
        wilsonBoltzmann4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
        ∏ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) := by
  intro H hCl V_bg
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
  let D := blockFibreDim L Nc Nf
  let eqvIn := regNonTreeIndexEquiv hNf Λ
  let eqvNT := nonTreeIndexEquiv Nc Nf
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨_, _, _, hemb_box, _, _⟩ := embedRegChartVec_laws L hNf Λ
  set x := embedRegChartVec L hNf Λ x_Λ
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hr_pos.le x_Λ hx_Λ
  have hnorm_k : ∀ k : Fin K,
      frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1 ≤ 1 / 10 := by
    intro k
    rw [frobNorm_chartToLie]
    have hsq : ‖WithLp.toLp 2 (coordBlockSlice x k)‖ ^ 2 ≤
        (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc ∑ i : Fin m, (coordBlockSlice x k i) ^ 2
          = ∑ i : Fin m, |coordBlockSlice x k i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx _)) 2
        _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr_pos.le)).2.trans
      (hr_lt.le.trans (haarChartRadius_le_tenth H hCl))
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity
  dsimp only
  change Real.exp (-((-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)) -
      Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (Vc ℓ))) -
      ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))))) = _
  have hsum_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) =
      ∑ k : Fin K, Real.log
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_k k))]
  rw [hsum_eq]
  set A_w := wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)
  set L_k := Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
    (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (Vc ℓ)))
  set S_j := ∑ k : Fin K, Real.log
    (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))
  have halg : -(-A_w - L_k - S_j) = L_k + A_w + S_j := by ring
  rw [halg, Real.exp_add, Real.exp_add,
    Real.exp_log (stapledBlockKer_pos H hH_cont a _ _), Real.exp_sum]
  unfold wilsonBoltzmann4D
  congr 1
  rw [Finset.prod_congr rfl (fun k _ ↦ Real.exp_log (haarExpJacobian_pos (hnorm_k k))),
    ← Equiv.prod_comp eqvNT
      (fun k : Fin K ↦
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))),
    ← Equiv.prod_comp eqvIn
      (fun k : Fin K_Λ ↦ haarExpJacobian
        (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))))]
  have hprod_split : (∏ w : NonTreeLink4D Nc Nf,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x (eqvNT w))))) =
      ∏ w : NonTreeLink4D Nc Nf,
        if hw : fineBlock4D hNf w.1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨w, hw⟩))))
        else 1 := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · rw [dite_pos_sitg hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ w hw]
    · rw [dite_neg_sitg hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedRegChartVec_out L hNf Λ x_Λ w hw]
      have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext j; rfl
      rw [h0, map_zero, haarExpJacobian_zero]
  rw [hprod_split]
  let eqvSplit := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ)
  rw [← Equiv.prod_comp eqvSplit, Fintype.prod_sum_type]
  have hp1 : (∏ u : NonTreeIn4D Nc Nf hNf Λ,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inl u)).1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨eqvSplit (Sum.inl u), hw⟩))))
        else 1) =
      ∏ u : NonTreeIn4D Nc Nf hNf Λ,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn u)))) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    change (if hw : fineBlock4D hNf u.1.1.1 ∈ Λ then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨u.1, hw⟩))))
      else 1) = _
    rw [dite_pos_sitg u.2]
  have hp2 : (∏ v : NonTreeOut4D Nc Nf hNf Λ,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inr v)).1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨eqvSplit (Sum.inr v), hw⟩))))
        else 1) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    change (if hw : fineBlock4D hNf v.1.1.1 ∈ Λ then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨v.1, hw⟩))))
      else 1) = 1
    rw [dite_neg_sitg v.2]
  rw [hp1, hp2, mul_one]

set_option maxHeartbeats 400000 in
-- Pointwise regional product-Haar / Lie-chart pullback (`mathlibStandardSet` post-check `whnf`).
/-- **`SITG3` (`nonTreeIn_regInChartSet_integral_eq_boxProbExpect`).**
    Pointwise-in-`(Vc, W_out)` regional Lie-chart pullback on `NonTreeIn4D Nc Nf hNf Λ → G`:
    for every `W_bg_Λ`, `0 < r_sf` with `√m * r_sf < haarChartRadius H hCl`, every `(Vc, W_out)`,
    and every continuous `Ψ_H : (Link4D Nf → carrierRange L) → ℝ`, the `nonTreeInHaar4D` integral
    over `regInChartSet4D L hNf Λ W_bg_Λ r_sf` equals `regChartBoxPartition * boxProbExpect`. -/
theorem nonTreeIn_regInChartSet_integral_eq_boxProbExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    let D_Λ := regBlockFibreDim L hNf Λ
    let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    MeasurableSet (regInChartSet4D L hNf Λ W_bg_Λ r_sf) ∧
    0 < regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc) ∧
    (∀ {Ψ_H : (Link4D Nf → carrierRange L) → ℝ}, Continuous Ψ_H →
      (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
          Ψ_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out *
        boxProbExpect D_Λ (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc)
          (fun x_Λ ↦ Ψ_H (blockFibreGroupField L Nc Nf V_bg
            (embedRegChartVec L hNf Λ x_Λ)))) := by
  intro D_Λ V_bg
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
  let m := blockFibreLieDim L
  have hlt : -r_sf < r_sf := by linarith
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨_, _, hZ_glob, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt
  obtain ⟨hZ_pos, hWreg_c⟩ := hZ_glob W_out Vc
  let eqvIn := regNonTreeIndexEquiv hNf Λ
  let ψ_in : (NonTreeIn4D Nc Nf hNf Λ → G) → (Fin K_Λ → H) :=
    fun W_in k ↦ carrierOnto L (W_in (eqvIn.symm k))
  have hψ_in_c : Continuous ψ_in :=
    continuous_pi fun k ↦ (continuous_carrierOnto L).comp (continuous_apply (eqvIn.symm k))
  have hψ_in_mp : MeasurePreserving ψ_in (nonTreeInHaar4D G Nc Nf hNf Λ)
      (Measure.pi fun _ : Fin K_Λ ↦ probHaar H) := by
    let ψ_1 : (NonTreeIn4D Nc Nf hNf Λ → G) → (NonTreeIn4D Nc Nf hNf Λ → H) :=
      fun W_in u ↦ carrierOnto L (W_in u)
    have hmp1 : MeasurePreserving ψ_1 (nonTreeInHaar4D G Nc Nf hNf Λ)
        (Measure.pi fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar H) := by
      unfold nonTreeInHaar4D
      exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
    let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K_Λ ↦ H) eqvIn
    have hmp2 : MeasurePreserving me_k
        (Measure.pi fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar H)
        (Measure.pi fun _ : Fin K_Λ ↦ probHaar H) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin K_Λ ↦ probHaar H) eqvIn
    have hcomp : me_k ∘ ψ_1 = ψ_in := by
      funext W_in k
      change (me_k (ψ_1 W_in)) k = carrierOnto L (W_in (eqvIn.symm k))
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K_Λ ↦ H) eqvIn (ψ_1 W_in)
        (eqvIn.symm k)
      rwa [eqvIn.apply_symm_apply] at h
    simpa [hcomp] using hmp2.comp hmp1
  let U_bgK : Fin K_Λ → H := fun k ↦ carrierOnto L (W_bg_Λ (eqvIn.symm k))
  let S_K : Set (Fin K_Λ → H) :=
    { u : Fin K_Λ → H |
      ∀ k : Fin K_Λ, u k ∈ (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf }
  have hSK_m : MeasurableSet S_K :=
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_Λ U_bgK
      (F := fun _ ↦ 0) continuous_const hr_pos hr_lt).1
  have hSin_eq : regInChartSet4D L hNf Λ W_bg_Λ r_sf = ψ_in ⁻¹' S_K := by
    ext W_in
    change (∀ u : NonTreeIn4D Nc Nf hNf Λ, _) ↔ (∀ k : Fin K_Λ, _)
    refine ⟨fun h k ↦ h (eqvIn.symm k), fun h u ↦ ?_⟩
    have hu := h (eqvIn u)
    dsimp only [ψ_in, U_bgK] at hu
    rwa [eqvIn.symm_apply_apply] at hu
  have hSin_m : MeasurableSet (regInChartSet4D L hNf Λ W_bg_Λ r_sf) := by
    rw [hSin_eq]; exact hSK_m.preimage hψ_in_c.measurable
  refine ⟨hSin_m, hZ_pos, hWreg_c, fun {Ψ_H} hΨ_c ↦ ?_⟩
  obtain ⟨hemb_c, _, _, _, _, hemb_ext⟩ := embedRegChartVec_laws L hNf Λ
  let liftIn : (Fin K_Λ → H) → (Link4D Nf → H) := fun u ↦
    extendTreeOne fun w : NonTreeLink4D Nc Nf ↦
      if hw : fineBlock4D hNf w.1.1 ∈ Λ then u (eqvIn ⟨w, hw⟩)
      else carrierOnto L (W_out ⟨w, hw⟩)
  have hliftIn_c : Continuous liftIn := by
    refine continuous_pi fun e ↦ ?_
    dsimp only [liftIn]
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_sitg he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_pos_sitg hw]; exact continuous_apply (eqvIn ⟨⟨e, he⟩, hw⟩)
      · simp_rw [dite_neg_sitg hw]; exact continuous_const
    · simp_rw [dite_neg_sitg he]; exact continuous_const
  let F_K : (Fin K_Λ → H) → ℝ := fun u ↦
    stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (liftIn u)
        (fun ℓ ↦ carrierOnto L (Vc ℓ)) *
      wilsonBoltzmann4D (matrixPlaq L) β (liftIn u) *
      Ψ_H (liftIn u)
  have hFK_c : Continuous F_K :=
    (((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (Vc ℓ))).comp hliftIn_c).mul
      ((continuous_wilsonBoltzmann4D H hH_cont β).comp hliftIn_c)).mul
      (hΨ_c.comp hliftIn_c)
  have hlift_onto : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      (fun e : Link4D Nf ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) =
        liftIn (ψ_in W_in) := fun W_in ↦ by
    funext e
    dsimp only [liftIn, ψ_in]
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_sitg he, dite_pos_sitg he]
      dsimp only
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · rw [dite_pos_sitg hw, dite_pos_sitg hw, eqvIn.symm_apply_apply]
      · rw [dite_neg_sitg hw, dite_neg_sitg hw]
    · rw [dite_neg_sitg he, dite_neg_sitg he, map_one]
  have hwb_onto : ∀ U' : Link4D Nf → G,
      wilsonBoltzmann4D L.carrier.wilsonPlaq β U' =
        wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U' e)) := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) ?_)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold plaquetteHolonomy4D
    have hhom : carrierOnto L
        (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹) =
        carrierOnto L (U' (p.1, p.2.1.1)) *
          carrierOnto L (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
          (carrierOnto L (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)))⁻¹ *
          (carrierOnto L (U' (p.1, p.2.1.2)))⁻¹ := by
      simp [map_mul, map_inv]
    rw [← hhom]; rfl
  rw [← integral_indicator hSin_m, hSin_eq]
  have hpt : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      (ψ_in ⁻¹' S_K).indicator
        (fun W_in' ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
              (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β
              (extendTreeOne (patchNonTree hNf Λ W_in' W_out)) *
            Ψ_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in' W_out) e)))
        W_in = S_K.indicator F_K (ψ_in W_in) := fun W_in ↦ by
    have hval : stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        Ψ_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) =
      F_K (ψ_in W_in) := by
      dsimp only [F_K]
      rw [stapledBlockKer_carrierOnto_eq L a (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc,
        hwb_onto (extendTreeOne (patchNonTree hNf Λ W_in W_out)), hlift_onto W_in]
    by_cases hm : ψ_in W_in ∈ S_K
    · have hm' : W_in ∈ ψ_in ⁻¹' S_K := hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hval]
    · have hm' : W_in ∉ ψ_in ⁻¹' S_K := hm
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
  simp_rw [hpt]
  have hsm_K : AEStronglyMeasurable (S_K.indicator F_K)
      (Measure.map ψ_in (nonTreeInHaar4D G Nc Nf hNf Λ)) := by
    rw [hψ_in_mp.map_eq]
    exact (hFK_c.measurable.indicator hSK_m).aestronglyMeasurable
  have hmap_K := integral_map (μ := nonTreeInHaar4D G Nc Nf hNf Λ)
    hψ_in_mp.measurable.aemeasurable hsm_K
  rw [hψ_in_mp.map_eq] at hmap_K
  rw [← hmap_K, integral_indicator hSK_m,
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_Λ U_bgK
      hFK_c hr_pos hr_lt).2,
    cubeIterIntegral_eq_boxIterIntegral_sitg]
  have hlift_x : ∀ x_Λ : Fin D_Λ → ℝ,
      liftIn (fun k : Fin K_Λ ↦ U_bgK k *
        expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) =
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ) := fun x_Λ ↦ by
    funext e
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · dsimp only [liftIn, U_bgK, V_bg]
        unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
          extendTreeOne extendTreeZero nonTreeVecToEucl patchNonTree
        rw [dite_pos_sitg he, dite_pos_sitg he, dite_pos_sitg he]
        dsimp only
        rw [dite_pos_sitg hw, dite_pos_sitg hw, eqvIn.symm_apply_apply,
          coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ ⟨e, he⟩ hw]
      · rw [(hemb_ext V_bg x_Λ e hw).2]
        dsimp only [liftIn, V_bg]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        rw [dite_pos_sitg he, dite_pos_sitg he]
        dsimp only
        rw [dite_neg_sitg hw, dite_neg_sitg hw]
    · dsimp only [liftIn, V_bg]
      unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
        extendTreeOne extendTreeZero
      rw [dite_neg_sitg he, dite_neg_sitg he, dite_neg_sitg he, expEucl_zero, mul_one]
  have hslice_in_c : ∀ k : Fin K_Λ,
      Continuous (fun x_Λ : Fin (K_Λ * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x_Λ k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hslice_all : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Continuous (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_full_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_sitg he]
      exact continuous_const.mul
        ((continuous_expEucl H hCl).comp (hslice_all (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_neg_sitg he]; exact continuous_const
  have hgrp_reg_c : Continuous
      (fun x_Λ : Fin D_Λ → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) :=
    hgrp_full_c.comp hemb_c
  have hint1_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) *
        ∏ k : Fin K_Λ,
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k)))) :=
    (hFK_c.comp (continuous_pi fun k ↦
      (continuous_const : Continuous fun _ : Fin D_Λ → ℝ ↦ U_bgK k).mul
        ((continuous_expEucl H hCl).comp (hslice_in_c k)))).mul
      (continuous_finsetProd Finset.univ fun k _ ↦
        (continuous_jacEucl H hCl).comp (hslice_in_c k))
  have hint2_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      Ψ_H (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
        Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ)) :=
    (hΨ_c.comp hgrp_reg_c).mul (Real.continuous_exp.comp hWreg_c.neg)
  have hnum_eq : boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ : Fin D_Λ → ℝ ↦
          F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) *
            ∏ k : Fin K_Λ,
              haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k)))) =
      boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ : Fin D_Λ → ℝ ↦
          Ψ_H (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ)) :=
    boxIterIntegral_congr_on_sitg D_Λ hlt.le hint1_c hint2_c fun x_Λ hx_Λ ↦ by
      rw [exp_neg_regStapledChartNegLogDensity_on_box_sitg L hNf Λ a β W_bg_Λ W_out Vc
        hr_pos hr_lt x_Λ hx_Λ]
      dsimp only [F_K]
      rw [hlift_x x_Λ]
      ring
  rw [hnum_eq]
  unfold regChartBoxPartition boxProbExpect
  have hden_pos : 0 < boxIterIntegral D_Λ (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc x_Λ)) :=
    boxPartition_pos hlt hWreg_c
  rw [mul_assoc, mul_div_cancel₀ _ hden_pos.ne']

/-- **`SITG3` (`regTreeGaugePartition_eq_box_add_offBox`).**
    Exact decomposition of Root 898's `regTreeGaugePartition` into its positive chart-box part
    `regChartBoxPartition` plus its nonnegative complement `regOffBoxPartition`, with
    `0 ≤ regOffBoxWeight < 1`. -/
theorem regTreeGaugePartition_eq_box_add_offBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    0 < regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    0 ≤ regOffBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out =
      regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out +
        regOffBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    0 < regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out ∧
    0 ≤ regOffBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    regOffBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out < 1 := by
  have hlt : -r_sf < r_sf := by linarith
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  obtain ⟨hSin_m, hZ_pos, hWreg_c, hpull⟩ :=
    nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hc_ext : Continuous (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      extendTreeOne (patchNonTree hNf Λ W_in W_out)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_sitg he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_pos_sitg hw]
        exact continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)
      · simp_rw [dite_neg_sitg hw]; exact continuous_const
    · simp_rw [dite_neg_sitg he]; exact continuous_const
  let w_fn : (NonTreeIn4D Nc Nf hNf Λ → G) → ℝ := fun W_in ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (extendTreeOne (patchNonTree hNf Λ W_in W_out))
  have hw_c : Continuous w_fn :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs_c a Vc).comp hc_ext).mul
      ((continuous_wilsonBoltzmann4D G hs_c β).comp hc_ext)
  have hw_int : Integrable w_fn (nonTreeInHaar4D G Nc Nf hNf Λ) :=
    hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw_nn : ∀ W_in, 0 ≤ w_fn W_in := fun W_in ↦
    mul_nonneg (stapledBlockKer_pos G hs_c a _ _).le (Real.exp_pos _).le
  have hoff_nn : 0 ≤ regOffBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out :=
    setIntegral_nonneg hSin_m.compl fun W_in _ ↦ hw_nn W_in
  have hbox_eq : (∫ W_in in regInChartSet4D L hNf Λ W_bg_Λ r_sf, w_fn W_in
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out := by
    have h1 := hpull (Ψ_H := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [mul_one] at h1
    rw [h1, boxProbExpect_const hlt hWreg_c (1 : ℝ), mul_one]
  have hsplit : regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out =
      regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out +
        regOffBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out := by
    unfold regTreeGaugePartition regOffBoxPartition
    change (∫ W_in, w_fn W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) = _ +
      ∫ W_in in (regInChartSet4D L hNf Λ W_bg_Λ r_sf)ᶜ, w_fn W_in
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)
    rw [← integral_add_compl hSin_m hw_int, hbox_eq]
  have htot_pos : 0 < regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out := by
    linarith
  refine ⟨hZ_pos, hoff_nn, hsplit, htot_pos,
    div_nonneg hoff_nn htot_pos.le, (div_lt_one htot_pos).mpr (by linarith)⟩

/-- **`SITG3` (`regTreeGaugeCondExpect_sub_boxProbExpect_le`).**
    For any bounded continuous pickup `Ψ_H` (`|Ψ_H| ≤ BG`), Root 898's `regTreeGaugeCondExpect`
    differs from its Lie-chart `boxProbExpect` by at most `2 * BG * regOffBoxWeight`. -/
theorem regTreeGaugeCondExpect_sub_boxProbExpect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf BG : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (_hBG : 0 ≤ BG)
    {Ψ_H : (Link4D Nf → carrierRange L) → ℝ} (hΨ_c : Continuous Ψ_H)
    (hΨ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_H U_H| ≤ BG)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    let D_Λ := regBlockFibreDim L hNf Λ
    let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    |regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
        (fun U' ↦ Ψ_H (fun e ↦ carrierOnto L (U' e))) Vc W_out -
      boxProbExpect D_Λ (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc)
        (fun x_Λ ↦ Ψ_H (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf Λ x_Λ)))| ≤
      2 * BG * regOffBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out := by
  intro D_Λ V_bg
  have hlt : -r_sf < r_sf := by linarith
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  obtain ⟨hSin_m, hZ_pos, hWreg_c, hpull⟩ :=
    nonTreeIn_regInChartSet_integral_eq_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  obtain ⟨_, hoff_nn, hZ_split, hZtot_pos, _, _⟩ :=
    regTreeGaugePartition_eq_box_add_offBox L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hc_ext : Continuous (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      extendTreeOne (patchNonTree hNf Λ W_in W_out)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_sitg he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_pos_sitg hw]
        exact continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)
      · simp_rw [dite_neg_sitg hw]; exact continuous_const
    · simp_rw [dite_neg_sitg he]; exact continuous_const
  let w_fn : (NonTreeIn4D Nc Nf hNf Λ → G) → ℝ := fun W_in ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β
        (extendTreeOne (patchNonTree hNf Λ W_in W_out))
  let F_fn : (NonTreeIn4D Nc Nf hNf Λ → G) → ℝ := fun W_in ↦
    Ψ_H (fun e ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e))
  have hw_c : Continuous w_fn :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs_c a Vc).comp hc_ext).mul
      ((continuous_wilsonBoltzmann4D G hs_c β).comp hc_ext)
  have hF_c : Continuous F_fn :=
    hΨ_c.comp (continuous_pi fun e ↦
      (continuous_carrierOnto L).comp ((continuous_apply e).comp hc_ext))
  have hwF_int : Integrable (fun W_in ↦ w_fn W_in * F_fn W_in)
      (nonTreeInHaar4D G Nc Nf hNf Λ) :=
    (hw_c.mul hF_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw_int : Integrable w_fn (nonTreeInHaar4D G Nc Nf hNf Λ) :=
    hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set E_box := boxProbExpect D_Λ (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc)
    (fun x_Λ ↦ Ψ_H (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)))
  set Z_box := regChartBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out
  set Z_off := regOffBoxPartition L hNf Λ a β W_bg_Λ r_sf Vc W_out
  set Z_tot := regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out
  set N_off := ∫ W_in in (regInChartSet4D L hNf Λ W_bg_Λ r_sf)ᶜ,
    w_fn W_in * F_fn W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)
  have hnum_split : (∫ W_in, w_fn W_in * F_fn W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      Z_box * E_box + N_off := by
    rw [← integral_add_compl hSin_m hwF_int, hpull hΨ_c]
  have hNoff_le : |N_off| ≤ BG * Z_off := by
    have hnorm : ‖N_off‖ ≤ ∫ W_in in (regInChartSet4D L hNf Λ W_bg_Λ r_sf)ᶜ,
        BG * w_fn W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hwF_int.norm.integrableOn)
        ((hw_int.const_mul BG).integrableOn) hSin_m.compl fun W_in _ ↦ ?_
      have hw_nn : 0 ≤ w_fn W_in :=
        mul_nonneg (stapledBlockKer_pos G hs_c a _ _).le (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΨ_bd _) hw_nn
    rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hnorm
    exact hnorm
  have hEbox_le : |E_box| ≤ BG := by
    obtain ⟨hemb_c, _, _, _, _, _⟩ := embedRegChartVec_laws L hNf Λ
    have hslice_all : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
        Continuous (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
          WithLp.toLp 2 (coordBlockSlice x k)) :=
      fun k ↦ (EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_apply _)
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
      refine continuous_pi fun e ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_sitg he]
        exact continuous_const.mul
          ((continuous_expEucl _ _).comp (hslice_all (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
      · simp_rw [dite_neg_sitg he]; exact continuous_const
    have hgrp_c : Continuous
        (fun x_Λ : Fin D_Λ → ℝ ↦
          Ψ_H (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ))) :=
      hΨ_c.comp (hbf_c.comp hemb_c)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := boxProbExpect_mono hlt hWreg_c continuous_const hgrp_c
        (fun x_Λ _ ↦ (abs_le.mp (hΨ_bd _)).1)
      rwa [boxProbExpect_const hlt hWreg_c (-BG)] at h1
    · have h2 := boxProbExpect_mono hlt hWreg_c hgrp_c continuous_const
        (fun x_Λ _ ↦ (abs_le.mp (hΨ_bd _)).2)
      rwa [boxProbExpect_const hlt hWreg_c BG] at h2
  have hident : regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
        (fun U' ↦ Ψ_H (fun e ↦ carrierOnto L (U' e))) Vc W_out - E_box =
      (N_off - E_box * Z_off) / Z_tot := by
    change (∫ W_in, w_fn W_in * F_fn W_in ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) / Z_tot - E_box = _
    rw [hnum_split, div_sub' hZtot_pos.ne']
    congr 1
    rw [hZ_split]
    ring
  rw [hident, abs_div, abs_of_pos hZtot_pos]
  unfold regOffBoxWeight
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZtot_pos.le
  have htri : |N_off - E_box * Z_off| ≤ |N_off| + |E_box| * Z_off := by
    calc |N_off - E_box * Z_off|
        ≤ |N_off| + |E_box * Z_off| := abs_sub _ _
      _ = |N_off| + |E_box| * Z_off := by rw [abs_mul, abs_of_nonneg hoff_nn]
  have hmul_eb : |E_box| * Z_off ≤ BG * Z_off :=
    mul_le_mul_of_nonneg_right hEbox_le hoff_nn
  linarith

/-! ## Section 4. Clean-annulus two-exterior fading with explicit off-box weights -/

/-- **`SITG4` (`concentricBlockAnnulus_regTreeGaugeCondExpect_twoExteriors_le`).**
    Welds Root 897 (`concentricBlockAnnulus_boxProbExpect_fading_and_ratio`) with `SITG3` onto
    Root 898's `regTreeGaugeCondExpect` over `concentricBlockAnnulus4D z₀ 0 (n + 1)`:
    for any two clean-collar exteriors `W_out₁, W_out₀` and any center-block pickup `Ψ_in` bounded
    by `BG`, the regional tree-gauge conditional expectations differ by at most
    `2 * BG * (Real.exp (2 * Ω_n) - 1) + 2 * BG * (offBox(W_out₁) + offBox(W_out₀))`. -/
theorem concentricBlockAnnulus_regTreeGaugeCondExpect_twoExteriors_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align BG : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ BG →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BG) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        |regTreeGaugeCondExpect G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc W_out₁ -
          regTreeGaugeCondExpect G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc W_out₀| ≤
          2 * BG * (Real.exp (2 * Ω_n) - 1) +
            2 * BG * (regOffBoxWeight L hNf Λ_ann (a_ker * β) β W_bg_Λ r_sf Vc W_out₁ +
              regOffBoxWeight L hNf Λ_ann (a_ker * β) β W_bg_Λ r_sf Vc W_out₀) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hbox_thm⟩ :=
    concentricBlockAnnulus_boxProbExpect_fading_and_ratio L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BG W_bg_Λ W_out₁ W_out₀ Vc Ψ_in
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hBG hrm_le hr_cap hcollar_cap
    hplaq_col halign_act hΨ_c hΨ_bd hΨ_loc
    Λ_ann D κ ℓ_c lam Ω_n
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hoff1 := regTreeGaugeCondExpect_sub_boxProbExpect_le L hNf Λ_ann (a_ker * β) β W_bg_Λ
    hrsf_pos hr_lt_chart hBG hΨ_c hΨ_bd Vc W_out₁
  have hoff0 := regTreeGaugeCondExpect_sub_boxProbExpect_le L hNf Λ_ann (a_ker * β) β W_bg_Λ
    hrsf_pos hr_lt_chart hBG hΨ_c hΨ_bd Vc W_out₀
  let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)
  let G_in : (Fin (D (n + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_in (blockFibreGroupField L Nc Nf V_bg₀
      (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y))
  have hGin_c : Continuous G_in := by
    dsimp only [G_in]; unfold embedSingleShellVec
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_sitg he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_sitg he]; exact continuous_const
    exact hΨ_c.comp (hbf_c.comp (embedRegChartVec_laws L hNf _).1)
  have hΨ_eq_Gin : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ),
      Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) := fun W_out x_Λ ↦ by
    refine hΨ_loc fun ef hef_z0 ↦ ?_
    have hz0_ann : z₀ ∈ Λ_ann := by
      simp [Λ_ann, concentricBlockAnnulus4D, siteInfDist_self]
    have hz0_sh : z₀ ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) := by
      rw [annulusBlockShell_zero_n_eq_singleton]; exact Finset.mem_singleton_self z₀
    have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := hef_z0 ▸ hz0_ann
    have hef_sh : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) :=
      hef_z0 ▸ hz0_sh
    have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef = V_bg₀ ef := by
      dsimp only [V_bg₀]
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_sitg hnt, dite_pos_sitg hnt]; dsimp only
        rw [dite_pos_sitg hef_ann, dite_pos_sitg hef_ann]
      · rw [dite_neg_sitg hnt, dite_neg_sitg hnt]
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        embedSingleShellVec
      rw [dite_pos_sitg hnt, dite_pos_sitg hnt, hbg_ef,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
        coordBlockSlice_embedRegChartVec_in L hNf _ _ ⟨ef, hnt⟩ hef_sh]
      congr 3; funext r
      have hcp : ∀ (Λ' : Finset (Site4D Nc))
          (w : Fin (regBlockFibreDim L hNf Λ') → ℝ)
          (u : NonTreeIn4D Nc Nf hNf Λ') (s : Fin (blockFibreLieDim L)),
          coordBlockSlice w (regNonTreeIndexEquiv hNf Λ' u) s =
            w (annulusCoordPairEquiv4D L hNf Λ' (u, s)) := by
        intro Λ' w u s
        unfold annulusCoordPairEquiv4D regNonTreeIndexEquiv coordBlockSlice
        rfl
      rw [hcp, hcp]
      let hef_ann' : fineBlock4D hNf ef.1 ∈ concentricBlockAnnulus4D z₀ 0 (n + 1) := hef_ann
      let p_ann : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) ×
          Fin (blockFibreLieDim L) := (⟨⟨ef, hnt⟩, hef_ann'⟩, r)
      let p_sh : NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) ×
          Fin (blockFibreLieDim L) := (⟨⟨ef, hnt⟩, hef_sh⟩, r)
      have he_eq : e (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
          Fin.castAdd (flatDim D n)
            (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh) := by
        dsimp only [e, annulusChartEquivFlatDim]
        have h1 : (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm
            (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
            p_ann :=
          (annulusCoordPairEquiv4D L hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1))).symm_apply_apply p_ann
        rw [Equiv.trans_apply, h1]
        dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, p_ann, p_sh]
        generalize hw_out_pf :
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 (n + 1)).2.symm ▸ hef_ann' = hout_pf
        change finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf
              (annulusBlockShell4D z₀ 0 (n + 1) (n + 1))).sumCongr _)
            (Equiv.sumProdDistrib _ _ _
              ((if h1 : fineBlock4D hNf ef.1 ∈ annulusBlockShell4D z₀ 0 (n + 1) (n + 1) then
                  Sum.inl ⟨⟨ef, hnt⟩, h1⟩
                else Sum.inr _), r))) = _
        rw [dite_pos_sitg hef_sh]
        rfl
      change x_Λ (annulusCoordPairEquiv4D L hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1)) p_ann) =
        x_Λ (e.symm (Fin.castAdd (flatDim D n)
          (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 (n + 1) (n + 1)) p_sh)))
      rw [← he_eq, e.symm_apply_apply]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_sitg hnt, dite_neg_sitg hnt, hbg_ef]
  have hbox_fade := (hbox_thm hNf z₀ n W_bg_Λ W_out₁ W_out₀ Vc
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act).1
    hGin_c (fun y _ ↦ hΨ_bd _)
  have hfn1 : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) :=
    funext (hΨ_eq_Gin W_out₁)
  have hfn0 : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
          (embedRegChartVec L hNf Λ_ann x_Λ))) =
      fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))) :=
    funext (hΨ_eq_Gin W_out₀)
  dsimp only at hoff1 hoff0
  rw [hfn1] at hoff1
  rw [hfn0] at hoff0
  set R₁ := regTreeGaugeCondExpect G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
    (fun U' ↦ Ψ_in (fun ef ↦ carrierOnto L (U' ef))) Vc W_out₁
  set R₀ := regTreeGaugeCondExpect G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
    (fun U' ↦ Ψ_in (fun ef ↦ carrierOnto L (U' ef))) Vc W_out₀
  set B₁ := boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ Vc)
    (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))
  set B₀ := boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
    (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))
  have htri : |R₁ - R₀| ≤ |R₁ - B₁| + |B₁ - B₀| + |R₀ - B₀| := by
    have h1 := abs_add_le (R₁ - B₁) (B₁ - R₀)
    have heq : (R₁ - B₁) + (B₁ - R₀) = R₁ - R₀ := by ring
    rw [heq] at h1
    have h3 : |B₁ - R₀| ≤ |B₁ - B₀| + |B₀ - R₀| := by
      have ha := abs_add_le (B₁ - B₀) (B₀ - R₀)
      have heq2 : (B₁ - B₀) + (B₀ - R₀) = B₁ - R₀ := by ring
      rwa [heq2] at ha
    have h4 : |B₀ - R₀| = |R₀ - B₀| := abs_sub_comm B₀ R₀
    linarith
  linarith

/-- **`SITG4` (`concentricBlockAnnulus_stepSetCondExpect_regNonTree_twoConfigs_le`).**
    Direct corollary via Root 898 (`stepSetCondExpect_regNonTree_eq_treeGauge`) for two fine
    configurations `U₁, U₀` whose exterior tree-gauge data `regOutProj hNf Λ_ann U_i` satisfy the
    clean-collar hypotheses. -/
theorem concentricBlockAnnulus_stepSetCondExpect_regNonTree_twoConfigs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align BG : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (U₁ U₀ : Link4D Nf → G)
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ BG →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({regOutProj hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) U₁,
            regOutProj hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) U₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({regOutProj hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) U₁,
            regOutProj hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) U₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e))) →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BG) →
        (∀ {U_a U_b : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U_a e = U_b e) →
          Ψ_in U_a = Ψ_in U_b) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf Λ_ann)
            (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U₁ -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf Λ_ann)
            (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U₀| ≤
          2 * BG * (Real.exp (2 * Ω_n) - 1) +
            2 * BG * (regOffBoxWeight L hNf Λ_ann (a_ker * β) β W_bg_Λ r_sf Vc
                (regOutProj hNf Λ_ann U₁) +
              regOffBoxWeight L hNf Λ_ann (a_ker * β) β W_bg_Λ r_sf Vc
                (regOutProj hNf Λ_ann U₀)) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hthm⟩ :=
    concentricBlockAnnulus_regTreeGaugeCondExpect_twoExteriors_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align BG W_bg_Λ U₁ U₀ Vc Ψ_in
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hBG hrm_le hr_cap hcollar_cap
    hplaq_col halign_act hΨ_c hΨ_inv hΨ_bd hΨ_loc
    Λ_ann D κ ℓ_c lam Ω_n
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  rw [stepSetCondExpect_regNonTree_eq_treeGauge G hNf Λ_ann hs_c hs_conj (a_ker * β) β
      hΨ_inv Vc U₁,
    stepSetCondExpect_regNonTree_eq_treeGauge G hNf Λ_ann hs_c hs_conj (a_ker * β) β
      hΨ_inv Vc U₀]
  exact hthm hNf z₀ n W_bg_Λ (regOutProj hNf Λ_ann U₁) (regOutProj hNf Λ_ann U₀) Vc Ψ_in
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hBG hrm_le hr_cap hcollar_cap
    hplaq_col halign_act hΨ_c hΨ_bd hΨ_loc

end

end Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
