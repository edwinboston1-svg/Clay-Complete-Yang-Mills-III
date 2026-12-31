/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
import Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D

/-!
# A ladder of block steps with any link kernels and any costs: its levels and its blocks

Namespace
`Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D`.

## What it binds

`kerOf`, `heldWeight`, `LinkKernel`, `kerStepWeight`, `kerStepMean`, `LinkAction`, `actFactor` (root
2803): the kernel with one factor for each coarse link, the fine weight that holds it, the weight
and the mean of a step with it, and the kernel of a link action; `RelativeW` (root 2624), the
relative mixing of a step at any fine weight; `wilsonBoltzmann4D`, `gaugeTransform4D`,
`coarseGaugeOf`; `towerLevelWeight`: the weights of the tower of stapled steps; `scaleBox4D`.

## What it proves

1. THE KERNEL OF A STEP (`StepKernel G hNf k Rd`): the laws of a kernel with link factors, the
   continuity in both fields together, the mass one in the coarse field, and the same value when
   both fields are turned by one gauge change. For such a kernel the weight of the step at every
   integrable fine weight is continuous (`StepKernel.continuous_weight_of_integrable`), A STEP KEEPS
   THE MASS (`StepKernel.integral_weight_of_integrable`), a function of the coarse field under the
   weight of the step is its mean over the coarse fields under the fine weight
   (`StepKernel.transpose_of_integrable`), and the weight is gauge invariant when the fine one is.
2. A STEP WITH A FACTOR `E` OF THE COARSE FIELD, a cost that the step adds: `facMass`, the integral
   of the factor under the kernel, a function of the fine field; `facFine`, the fine weight over
   this mass; and

       facStepWeight V = E V * (the weight of the step with the kernel at `facFine`) .

   For `E` continuous and positive the weight is continuous and positive, IT KEEPS THE MASS OF THE
   FINE WEIGHT (`StepKernel.integral_facStepWeight`), the kernel times the factor over the mass is a
   density in the coarse field (`StepKernel.integral_facKer`) and gives the transpose
   (`StepKernel.facStep_transpose`); the weight is gauge invariant when the factor and the fine
   weight are, and unchanged by every pair of Haar-preserving moves of the two fields that keeps the
   kernel, the factor and the fine weight (`facStepWeight_move`); the factor one gives the step of
   the kernel (`StepKernel.facStepWeight_one`).
3. THE MEAN AND THE LAW OF ONE STEP: the mean of a bounded function is bounded by the same number,
   the mean of a nonnegative function is nonnegative, the mean of a continuous function is
   continuous; `kerLaw`, the law of the fine field given the coarse one, a probability measure whose
   integrals are the means; the split of a covariance into three.
4. `KerMixing`: THE RELATIVE MIXING OF A STEP WITH A KERNEL, the relative mixing of the weight that
   holds the kernel. From it: the covariance of a function that reads the tree gauge on a region and
   of one constant along the links of a set is at most `exp (2 δ) - 1` times the product of the
   means of their absolute values (`KerMixing.abs_cov_step_le`); A CHANGE OF THE COARSE FIELD at
   links whose factors read the region changes the mean of the second function by at most
   `exp (2 δ) - 1` times the mean of its absolute value (`abs_kerStepMean_sub_le_of_inside_change`),
   and so does its Haar mean over those links (`abs_insideMean_kerStepMean_sub_le`).
5. THE LADDER (`LadderSteps`, `LadderReads`, `LadderLaws`, `ladWeight`): one kernel and one cost for
   each step and the weight of every level, Wilson's weight at the finest level. Every weight is
   continuous, positive (`ladWeight_props`) and gauge invariant (`ladWeight_gauge`), and THE
   PARTITION FUNCTION IS THE SAME AT EVERY LEVEL, WHATEVER THE COSTS (`integral_ladWeight`). The
   kernel of a link action that turns with the gauge changes is the kernel of a step
   (`stepKernel_of_linkAction`). THE TOWER OF STAPLED STEPS IS THE LADDER OF ITS KERNELS WITH THE
   COSTS ONE (`ladderLaws_stapled`, `ladWeight_stapled`).
6. THE LEVELS OF A LADDER: `ladMean`, the mean under the law of a level, `ladStep`, the mean of
   one step at its fine weight `ladFine`, `ladBack`, the mean of a function of the field of a level
   given the field of the level above, `ladBlock`, the mean of a function of the finest field given
   the field of a level, and `ladCov`, the covariance of two blocks at a level: the transposition
   (`integral_ladWeight_mul_ladStep`), one step (`ladMean_succ`), linearity, positivity and
   monotonicity, and `ladCov_eq_sub`: the covariance of a level is the increment of the mean of the
   product of the blocks.

## The proof

A step with a kernel is the stapled step of sharpness zero at the weight that holds the kernel (root
2803), so the statements on one step at any fine weight apply; the change of the coarse field is a
quotient of two kernels, a function that reads the tree gauge on the region of the changed links,
and its covariance with the second function is the difference of the two means. A factor of the
coarse field cancels in the mean of a step, so a step with a factor is a step with the kernel at the
fine weight over the mass. The levels follow roots 2589, 2612 and 2649, with the kernel in the place
of the stapled one and with one transposition for all their steps.

## The row

Roots 2589, 2612 and 2649 have the levels, the blocks and their covariances for the tower of stapled
steps. Here the kernel of every step is free, so a ladder whose averages keep the symmetries of the
lattice has the same statements; and every step may add a cost, a function of the coarse field, with
no change of the partition function and of the means of the finest field.

## The controls

With the stapled link factors and the costs one every weight is the weight of the tower
(`ladWeight_stapled`). At the finest level the mean is Wilson's (`ladMean_top`). The forged claim
states that a step with a factor doubles the mass; at the fine weight `1` the two sides are `1` and
`2`.

## The field it works towards

The levels of the ladder whose averages are the means over the sixteen reflections (root 2799),
whose weights have the 384 symmetries of the lattice at every level, with a cost of the rough
plaquettes at every step: the class of a level and the moments of the annulus means along it, for
the statement on annulus orders `CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp` (roots
2460, 2489, 2565), the second premise of the end theorem of SU(2) (root 2769), which names no rule
of averaging.

## The names it supplies

`StepKernel`; `StepKernel.continuous_weight_of_integrable`;
`StepKernel.integral_weight_of_integrable`; `StepKernel.continuous_weight`;
`StepKernel.integral_weight`; `StepKernel.transpose_of_integrable`; `StepKernel.transpose`;
`StepKernel.weight_gauge`; `facMass`; `facKer`; `facFine`; `facStepWeight`;
`StepKernel.continuous_facMass`; `StepKernel.facMass_pos`; `StepKernel.continuous_facFine`;
`StepKernel.facFine_pos`; `StepKernel.continuous_facKer`; `StepKernel.facKer_pos`;
`StepKernel.integral_facKer`; `StepKernel.continuous_facStepWeight`;
`StepKernel.facStepWeight_pos`; `StepKernel.facStep_transpose`;
`StepKernel.integral_facStepWeight`; `StepKernel.facMass_gauge`; `StepKernel.facStepWeight_gauge`;
`facStepWeight_move`; `StepKernel.facMass_one`; `StepKernel.facFine_one`;
`StepKernel.facStepWeight_one`; `kerStepMean_eq_quot`; `kerStepMean_eq_held`;
`abs_kerStepMean_le_of_abs_le`; `kerStepMean_nonneg_of_nonneg`; `StepKernel.continuous_mean`;
`kerLaw`; `kerLaw_isProbabilityMeasure`; `integral_kerLaw`; `integrable_kerLaw_of_bounded`;
`kerStepMean_cov_split`; `KerMixing`; `kerMixing_of_relativeW`; `KerMixing.abs_cov_step_le`;
`abs_sub_le_of_scaled`; `abs_kerStepMean_sub_le_of_inside_change`;
`abs_insideMean_kerStepMean_sub_le`; `LadderFactors`; `LadderReads`; `LadderSteps`; `plainSteps`;
`LadderLaws`; `ladderLaws_plain`; `ladWeight`; `ladFine`; `ladWeight_top`; `ladWeight_step`;
`ladWeight_step_apply`; `ladWeight_props`; `ladFine_props`; `ladWeight_gauge`;
`integral_ladWeight_succ`; `integral_ladWeight`; `stepKernel_of_linkAction`; `stapledFactors`;
`stapledReads`; `ladderLaws_stapled`; `ladWeight_plain_step`; `ladWeight_stapled`; `ladMean`;
`ladStep`; `ladStep_eq_quot`; `ladMean_top`; `ladBack`; `ladBack_one`;
`integral_ladWeight_mul_ladStep`; `ladMean_mul_ladStep_of_integrable`;
`ladMean_succ_of_integrable`; `ladMean_succ`; `ladMean_sub`; `continuous_ladStep`; `ladBlock`;
`ladBlock_top`; `ladBlock_step`; `continuous_ladBlock`; `ladStep_mul_sub`; `ladCov`;
`ymExpect4D_mul_sub_eq_sum_ladCov`; `ladStep_eq_div`; `ladStep_const_mul`; `ladStep_nonneg`;
`ladMean_add`; `ladMean_const_mul`; `ladMean_nonneg`; `ladCov_eq_sub`; `ladMean_mono`;
`continuous_haarMean_ladStep`; `abs_haarMean_ladStep_le`.

## The domain of the statements

Every compact group with a second countable Hausdorff topology, every pair of lattices
`Nf = 2 Nc` for one step, the lattices `scaleBox4D j Nc` over every box `Nc` for a ladder, every
plaquette function that is continuous (for the gauge statements one that is unchanged under
conjugation), every coupling, every family of kernels with the laws, and every family of continuous
positive costs (for the gauge statements unchanged by the gauge changes).
-/

set_option autoImplicit false

namespace Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
  (weightCondFluctExpect towerLevelWeight towerLevelWeight_step)
open Aperanton.RegionConditionalExpectation4D
  (regionCondExpect continuous_regionCondExpect abs_regionCondExpect_le)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepLaw stepLaw_isProbabilityMeasure integral_stepLaw integrable_stepLaw_of_bounded)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D (density_mean_mul_sub)
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (density_mean_add density_mean_const_mul density_mean_nonneg)
open Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
  (abs_weightCondFluctExpect_le_of_abs_le weightCondFluctExpect_nonneg_of_nonneg)
open Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D
  (abs_regionCondExpect_zero_sub_le)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
  (weightCondFluctExpect_cov_split)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D

noncomputable section

/-! ## Section 1. The kernel of one step -/

section Step

/-- **THE LAWS OF THE KERNEL OF A STEP**: the laws of a kernel with one factor for each coarse link
    (root 2803: positive, continuous, local, unchanged under the gauge changes that are the unit
    at the corners); it is continuous in both fields together, it is a density in the coarse
    field, and it keeps its value when the two fields are turned by one gauge change. -/
structure StepKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (Rd : Link4D Nc → Finset (Site4D Nc)) : Prop where
  link : LinkKernel hNf k Rd
  cont : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦ kerOf k p.1 p.2
  mass : ∀ U : Link4D Nf → G, ∫ V : Link4D Nc → G, kerOf k U V ∂(linkHaar4D G Nc) = 1
  turn : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G) (V : Link4D Nc → G),
    kerOf k (gaugeTransform4D g U) (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) V) =
      kerOf k U V

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {k : Link4D Nc → (Link4D Nf → G) → G → ℝ}
  {Rd : Link4D Nc → Finset (Site4D Nc)}

/-- The weight of a step at an integrable fine weight is continuous in the coarse field. -/
theorem StepKernel.continuous_weight_of_integrable (h : StepKernel G hNf k Rd)
    {W : (Link4D Nf → G) → ℝ} (hW : Integrable W (linkHaar4D G Nf)) :
    Continuous (kerStepWeight G k W) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont.continuousOn
  unfold kerStepWeight
  refine continuous_of_dominated (bound := fun U ↦ C * ‖W U‖)
    (fun V ↦ (h.link.continuous_kerOf V).aestronglyMeasurable.mul hW.aestronglyMeasurable)
    (fun V ↦ Filter.Eventually.of_forall fun U ↦ ?_) (hW.norm.const_mul C)
    (Filter.Eventually.of_forall fun U ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (U, V) (Set.mem_univ _)) (norm_nonneg _)
  · exact (h.cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const

omit [T2Space G] in
/-- **A STEP KEEPS THE MASS** of every integrable fine weight. -/
theorem StepKernel.integral_weight_of_integrable (h : StepKernel G hNf k Rd)
    {W : (Link4D Nf → G) → ℝ} (hW : Integrable W (linkHaar4D G Nf)) :
    (∫ V : Link4D Nc → G, kerStepWeight G k W V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont.continuousOn
  have hw := hW.comp_snd (linkHaar4D G Nc)
  have hi : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ kerOf k p.2 p.1 * W p.2)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
    refine (hw.norm.const_mul C).mono'
      ((h.cont.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (p.2, p.1) (Set.mem_univ _)) (norm_nonneg _)
  unfold kerStepWeight
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [integral_mul_const, h.mass U, one_mul]

/-- The weight of a step at a continuous fine weight is continuous. -/
theorem StepKernel.continuous_weight (h : StepKernel G hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) : Continuous (kerStepWeight G k W) :=
  h.continuous_weight_of_integrable (integrable_continuous_linkHaar4D G hW)

/-- A step keeps the mass of a continuous fine weight. -/
theorem StepKernel.integral_weight (h : StepKernel G hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) :
    (∫ V : Link4D Nc → G, kerStepWeight G k W V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf) :=
  h.integral_weight_of_integrable (integrable_continuous_linkHaar4D G hW)

omit [T2Space G] in
/-- **THE STEP AND ITS TRANSPOSE**: a function of the coarse field under the weight of the step is
    its mean over the coarse fields under the fine weight, for every integrable fine weight. -/
theorem StepKernel.transpose_of_integrable (h : StepKernel G hNf k Rd)
    {W : (Link4D Nf → G) → ℝ} (hW : Integrable W (linkHaar4D G Nf))
    {H : (Link4D Nc → G) → ℝ} (hH : Continuous H) :
    (∫ V : Link4D Nc → G, kerStepWeight G k W V * H V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U * (∫ V : Link4D Nc → G, kerOf k U V * H V ∂(linkHaar4D G Nc))
        ∂(linkHaar4D G Nf) := by
  have hc : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ kerOf k p.2 p.1 * H p.1 :=
    (h.cont.comp (continuous_snd.prodMk continuous_fst)).mul (hH.comp continuous_fst)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hw := hW.comp_snd (linkHaar4D G Nc)
  have e : (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ kerOf k p.2 p.1 * W p.2 * H p.1) =
      fun p ↦ kerOf k p.2 p.1 * H p.1 * W p.2 := by
    funext p
    ring
  have hi : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      kerOf k p.2 p.1 * W p.2 * H p.1) ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
    rw [e]
    refine (hw.norm.const_mul C).mono' (hc.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC p (Set.mem_univ _)) (norm_nonneg _)
  unfold kerStepWeight
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  ring

/-- The transpose at a continuous fine weight. -/
theorem StepKernel.transpose (h : StepKernel G hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) {H : (Link4D Nc → G) → ℝ} (hH : Continuous H) :
    (∫ V : Link4D Nc → G, kerStepWeight G k W V * H V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U * (∫ V : Link4D Nc → G, kerOf k U V * H V ∂(linkHaar4D G Nc))
        ∂(linkHaar4D G Nf) :=
  h.transpose_of_integrable (integrable_continuous_linkHaar4D G hW) hH

omit [T2Space G] in
/-- **THE WEIGHT OF A STEP IS GAUGE INVARIANT** when the fine weight is. -/
theorem StepKernel.weight_gauge (h : StepKernel G hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (γ : Site4D Nc → G) (V : Link4D Nc → G) :
    kerStepWeight G k W (gaugeTransform4D γ V) = kerStepWeight G k W V := by
  unfold kerStepWeight
  let g : Site4D Nf → G := fineLiftGauge γ
  have hgc : coarseGaugeOf (Nc := Nc) g = γ := coarseGaugeOf_fineLiftGauge hNf γ
  let me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
    measurePreserving_gaugeTransform4D G (N := Nf) g
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change kerOf k (gaugeTransform4D g U) (gaugeTransform4D γ V) * W (gaugeTransform4D g U) = _
  rw [← hgc, h.turn g U V, hWi g U]

/-! ## Section 2. A step with a factor of the coarse field -/

/-- **THE MASS OF A FACTOR `E` OF THE COARSE FIELD** under the kernel, a function of the fine
    field. -/
def facMass (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (E : (Link4D Nc → G) → ℝ) (U : Link4D Nf → G) : ℝ :=
  ∫ V : Link4D Nc → G, kerOf k U V * E V ∂(linkHaar4D G Nc)

/-- **THE KERNEL OF A STEP WITH A FACTOR**: the kernel times the factor over the mass, a density in
    the coarse field at every fine field. -/
def facKer (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (E : (Link4D Nc → G) → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  kerOf k U V * E V / facMass G k E U

/-- **THE FINE WEIGHT THAT A STEP WITH A FACTOR TAKES**: the weight over the mass of the factor. -/
def facFine (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (E : (Link4D Nc → G) → ℝ) (W : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G) : ℝ :=
  W U / facMass G k E U

/-- **THE WEIGHT OF A STEP WITH A FACTOR**: the factor times the weight of the step at the fine
    weight over the mass. -/
def facStepWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (E : (Link4D Nc → G) → ℝ) (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  E V * kerStepWeight G k (facFine G k E W) V

theorem StepKernel.continuous_facMass (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) : Continuous (facMass G k E) := by
  unfold facMass
  exact continuous_integral_compact (linkHaar4D G Nc)
    (fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦ kerOf k U V * E V)
    (h.cont.mul (hE.comp continuous_snd))

/-- The mass of a positive factor is positive. -/
theorem StepKernel.facMass_pos (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) (U : Link4D Nf → G) : 0 < facMass G k E U := by
  obtain ⟨V₀, -, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hE.continuousOn
  have hk : Continuous fun V : Link4D Nc → G ↦ kerOf k U V :=
    h.cont.comp (continuous_const.prodMk continuous_id)
  have h1 : (∫ V : Link4D Nc → G, kerOf k U V * E V₀ ∂(linkHaar4D G Nc)) ≤ facMass G k E U :=
    integral_mono (integrable_continuous_linkHaar4D G (hk.mul continuous_const))
      (integrable_continuous_linkHaar4D G (hk.mul hE)) fun V ↦
        mul_le_mul_of_nonneg_left (hV₀ (Set.mem_univ V)) (h.link.kerOf_pos U V).le
  rw [integral_mul_const, h.mass U, one_mul] at h1
  exact (hE0 V₀).trans_le h1

theorem StepKernel.continuous_facFine (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) :
    Continuous (facFine G k E W) :=
  hW.div (h.continuous_facMass hE) fun U ↦ (h.facMass_pos hE hE0 U).ne'

theorem StepKernel.facFine_pos (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) {W : (Link4D Nf → G) → ℝ} (hWpos : ∀ U, 0 < W U)
    (U : Link4D Nf → G) : 0 < facFine G k E W U :=
  div_pos (hWpos U) (h.facMass_pos hE hE0 U)

/-- The kernel of a step with a factor is continuous in both fields together. -/
theorem StepKernel.continuous_facKer (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) :
    Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦ facKer G k E p.1 p.2 :=
  (h.cont.mul (hE.comp continuous_snd)).div ((h.continuous_facMass hE).comp continuous_fst)
    fun p ↦ (h.facMass_pos hE hE0 p.1).ne'

theorem StepKernel.facKer_pos (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    0 < facKer G k E U V :=
  div_pos (mul_pos (h.link.kerOf_pos U V) (hE0 V)) (h.facMass_pos hE hE0 U)

/-- **THE KERNEL OF A STEP WITH A FACTOR HAS THE MASS ONE.** -/
theorem StepKernel.integral_facKer (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, facKer G k E U V ∂(linkHaar4D G Nc) = 1 := by
  unfold facKer
  rw [integral_div]
  exact div_self (h.facMass_pos hE hE0 U).ne'

theorem StepKernel.continuous_facStepWeight (h : StepKernel G hNf k Rd)
    {E : (Link4D Nc → G) → ℝ} (hE : Continuous E) (hE0 : ∀ V, 0 < E V)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) : Continuous (facStepWeight G k E W) :=
  hE.mul (h.continuous_weight (h.continuous_facFine hE hE0 hW))

theorem StepKernel.facStepWeight_pos (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G) : 0 < facStepWeight G k E W V :=
  mul_pos (hE0 V) (h.link.kerStepWeight_pos G (h.continuous_facFine hE hE0 hW)
    (h.facFine_pos hE hE0 hWpos) V)

/-- **A STEP WITH A FACTOR AND ITS TRANSPOSE**: a function of the coarse field under the weight of
    the step is its mean under the kernel with the factor, under the fine weight. -/
theorem StepKernel.facStep_transpose (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hE : Continuous E) (hE0 : ∀ V, 0 < E V) {W : (Link4D Nf → G) → ℝ}
    (hW : Integrable W (linkHaar4D G Nf)) {g : (Link4D Nc → G) → ℝ} (hg : Continuous g) :
    (∫ V : Link4D Nc → G, facStepWeight G k E W V * g V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U *
        (∫ V : Link4D Nc → G, facKer G k E U V * g V ∂(linkHaar4D G Nc)) ∂(linkHaar4D G Nf) := by
  have hNc : Continuous fun U : Link4D Nf → G ↦ (facMass G k E U)⁻¹ :=
    (h.continuous_facMass hE).inv₀ fun U ↦ (h.facMass_pos hE hE0 U).ne'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hNc.continuousOn
  have hF : Integrable (facFine G k E W) (linkHaar4D G Nf) := by
    refine (hW.norm.const_mul C).mono' (hW.aestronglyMeasurable.mul hNc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold facFine
    rw [div_eq_mul_inv, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC U (Set.mem_univ _)) (norm_nonneg _)
  calc (∫ V : Link4D Nc → G, facStepWeight G k E W V * g V ∂(linkHaar4D G Nc))
      = ∫ V : Link4D Nc → G, kerStepWeight G k (facFine G k E W) V * (E V * g V)
          ∂(linkHaar4D G Nc) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        dsimp only
        unfold facStepWeight
        ring
    _ = ∫ U : Link4D Nf → G, facFine G k E W U *
          (∫ V : Link4D Nc → G, kerOf k U V * (E V * g V) ∂(linkHaar4D G Nc))
          ∂(linkHaar4D G Nf) := h.transpose_of_integrable hF (hE.mul hg)
    _ = ∫ U : Link4D Nf → G, W U *
          (∫ V : Link4D Nc → G, facKer G k E U V * g V ∂(linkHaar4D G Nc))
          ∂(linkHaar4D G Nf) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        have e : ∀ V : Link4D Nc → G, facKer G k E U V * g V =
            kerOf k U V * (E V * g V) / facMass G k E U := fun V ↦ by
          unfold facKer
          ring
        dsimp only
        simp only [e]
        rw [integral_div]
        unfold facFine
        ring

/-- **A STEP WITH A FACTOR KEEPS THE MASS.** -/
theorem StepKernel.integral_facStepWeight (h : StepKernel G hNf k Rd)
    {E : (Link4D Nc → G) → ℝ} (hE : Continuous E) (hE0 : ∀ V, 0 < E V)
    {W : (Link4D Nf → G) → ℝ} (hW : Integrable W (linkHaar4D G Nf)) :
    (∫ V : Link4D Nc → G, facStepWeight G k E W V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf) := by
  have h1 := h.facStep_transpose hE hE0 hW (g := fun _ ↦ 1) continuous_const
  simp only [mul_one, h.integral_facKer hE hE0] at h1
  exact h1

omit [T2Space G] in
/-- The mass of a gauge invariant factor is gauge invariant. -/
theorem StepKernel.facMass_gauge (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hEi : ∀ (γ : Site4D Nc → G) (V : Link4D Nc → G), E (gaugeTransform4D γ V) = E V)
    (g : Site4D Nf → G) (U : Link4D Nf → G) :
    facMass G k E (gaugeTransform4D g U) = facMass G k E U := by
  unfold facMass
  let me := (gaugeHomeomorph4D G (N := Nc) (coarseGaugeOf (Nc := Nc) g)).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G Nc) (linkHaar4D G Nc) :=
    measurePreserving_gaugeTransform4D G (N := Nc) (coarseGaugeOf (Nc := Nc) g)
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change kerOf k (gaugeTransform4D g U) (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) V) *
    E (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) V) = _
  rw [h.turn g U V, hEi]

omit [T2Space G] in
/-- **THE WEIGHT OF A STEP WITH A FACTOR IS GAUGE INVARIANT** when the factor and the fine weight
    are. -/
theorem StepKernel.facStepWeight_gauge (h : StepKernel G hNf k Rd) {E : (Link4D Nc → G) → ℝ}
    (hEi : ∀ (γ : Site4D Nc → G) (V : Link4D Nc → G), E (gaugeTransform4D γ V) = E V)
    {W : (Link4D Nf → G) → ℝ}
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (γ : Site4D Nc → G) (V : Link4D Nc → G) :
    facStepWeight G k E W (gaugeTransform4D γ V) = facStepWeight G k E W V := by
  have h1 : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      facFine G k E W (gaugeTransform4D g U) = facFine G k E W U := fun g U ↦ by
    unfold facFine
    rw [hWi, h.facMass_gauge hEi]
  unfold facStepWeight
  rw [hEi, h.weight_gauge h1]

omit [T2Space G] [SecondCountableTopology G] in
/-- **A MOVE OF BOTH FIELDS**: when the kernel keeps its value under a move `A` of the fine field
    with a move `B` of the coarse one, both of which keep the Haar measures, and the factor and the
    fine weight are unchanged by them, the weight of the step is unchanged by `B`. -/
theorem facStepWeight_move {A : (Link4D Nf → G) ≃ᵐ (Link4D Nf → G)}
    {B : (Link4D Nc → G) ≃ᵐ (Link4D Nc → G)}
    (hA : MeasurePreserving A (linkHaar4D G Nf) (linkHaar4D G Nf))
    (hB : MeasurePreserving B (linkHaar4D G Nc) (linkHaar4D G Nc))
    (hk : ∀ U V, kerOf k (A U) (B V) = kerOf k U V) {E : (Link4D Nc → G) → ℝ}
    (hE : ∀ V, E (B V) = E V) {W : (Link4D Nf → G) → ℝ} (hW : ∀ U, W (A U) = W U)
    (V : Link4D Nc → G) : facStepWeight G k E W (B V) = facStepWeight G k E W V := by
  have h1 : ∀ U : Link4D Nf → G, facMass G k E (A U) = facMass G k E U := fun U ↦ by
    unfold facMass
    rw [← hB.integral_comp' fun V' : Link4D Nc → G ↦ kerOf k (A U) V' * E V']
    refine integral_congr_ae (Filter.Eventually.of_forall fun V' ↦ ?_)
    dsimp only
    rw [hk U V', hE V']
  have h2 : ∀ U : Link4D Nf → G, facFine G k E W (A U) = facFine G k E W U := fun U ↦ by
    unfold facFine
    rw [hW U, h1 U]
  unfold facStepWeight kerStepWeight
  rw [hE V, ← hA.integral_comp' fun U : Link4D Nf → G ↦ kerOf k U (B V) * facFine G k E W U]
  simp only [hk, h2]

omit [T2Space G] [SecondCountableTopology G] in
theorem StepKernel.facMass_one (h : StepKernel G hNf k Rd) (U : Link4D Nf → G) :
    facMass G k (fun _ ↦ 1) U = 1 := by
  unfold facMass
  simp only [mul_one]
  exact h.mass U

omit [T2Space G] [SecondCountableTopology G] in
theorem StepKernel.facFine_one (h : StepKernel G hNf k Rd) (W : (Link4D Nf → G) → ℝ) :
    facFine G k (fun _ ↦ 1) W = W := by
  funext U
  unfold facFine
  rw [h.facMass_one, div_one]

omit [T2Space G] [SecondCountableTopology G] in
/-- With the factor one the step is the step of the kernel. -/
theorem StepKernel.facStepWeight_one (h : StepKernel G hNf k Rd) (W : (Link4D Nf → G) → ℝ) :
    facStepWeight G k (fun _ ↦ 1) W = kerStepWeight G k W := by
  funext V
  unfold facStepWeight
  rw [h.facFine_one, one_mul]

/-! ## Section 3. The mean of one step -/

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of a step is the quotient of two weights of the step. -/
theorem kerStepMean_eq_quot (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (W F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    kerStepMean G k W F V =
      kerStepWeight G k (fun U ↦ W U * F U) V / kerStepWeight G k W V := by
  unfold kerStepMean
  congr 1
  unfold kerStepWeight
  simp only [mul_assoc]

/-- The mean of a step at a coarse field is the mean of the stapled step of sharpness zero at the
    weight that holds the kernel (root 2803). -/
theorem kerStepMean_eq_held (k : Link4D Nc → (Link4D Nf → G) → G → ℝ)
    (W F : (Link4D Nf → G) → ℝ) (V V' : Link4D Nc → G) :
    kerStepMean G k W F V = weightCondFluctExpect G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
      (heldWeight k W V) F V' :=
  (weightCondFluctExpect_held G (fun _ ↦ (0 : ℝ)) k W F V V').symm

/-- The mean of a step of a function bounded by `C` is bounded by `C`. -/
theorem abs_kerStepMean_le_of_abs_le (h : LinkKernel hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {f : (Link4D Nf → G) → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ U, |f U| ≤ C) (V : Link4D Nc → G) : |kerStepMean G k W f V| ≤ C := by
  rw [kerStepMean_eq_held k W f V V]
  exact abs_weightCondFluctExpect_le_of_abs_le G continuous_const 0 (h.continuous_held hW V)
    (h.held_pos hWpos V) hf hb V

/-- The mean of a step of a nonnegative function is nonnegative. -/
theorem kerStepMean_nonneg_of_nonneg (h : LinkKernel hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {f : (Link4D Nf → G) → ℝ} (hf0 : ∀ U, 0 ≤ f U)
    (V : Link4D Nc → G) : 0 ≤ kerStepMean G k W f V := by
  rw [kerStepMean_eq_held k W f V V]
  exact weightCondFluctExpect_nonneg_of_nonneg G continuous_const 0 (h.continuous_held hW V)
    (h.held_pos hWpos V) hf0 V

/-- The mean of a step of a continuous function is continuous in the coarse field. -/
theorem StepKernel.continuous_mean (h : StepKernel G hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {P : (Link4D Nf → G) → ℝ} (hP : Continuous P) :
    Continuous fun V : Link4D Nc → G ↦ kerStepMean G k W P V := by
  simp only [kerStepMean_eq_quot]
  exact (h.continuous_weight (hW.mul hP)).div (h.continuous_weight hW)
    fun V ↦ (h.link.kerStepWeight_pos G hW hWpos V).ne'

/-- **THE LAW OF THE FINE FIELD OF A STEP** given the coarse field. -/
def kerLaw (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (W : (Link4D Nf → G) → ℝ)
    (V : Link4D Nc → G) : Measure (Link4D Nf → G) :=
  stepLaw G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V) V

theorem kerLaw_isProbabilityMeasure (h : LinkKernel hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G) :
    IsProbabilityMeasure (kerLaw k W V) :=
  stepLaw_isProbabilityMeasure G continuous_const 0 (h.continuous_held hW V)
    (h.held_pos hWpos V) V

theorem integral_kerLaw (h : LinkKernel hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G)
    (f : (Link4D Nf → G) → ℝ) : ∫ U, f U ∂(kerLaw k W V) = kerStepMean G k W f V := by
  rw [kerStepMean_eq_held k W f V V]
  exact integral_stepLaw G continuous_const 0 (h.continuous_held hW V) (h.held_pos hWpos V) V f

theorem integrable_kerLaw_of_bounded (h : LinkKernel hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) (V : Link4D Nc → G)
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    Integrable f (kerLaw k W V) :=
  integrable_stepLaw_of_bounded G continuous_const 0 (h.continuous_held hW V)
    (h.held_pos hWpos V) V hf hb

/-- **THE SPLIT OF THE COVARIANCE OF A STEP**: the covariance of `A`, `B` is the covariance of `P`,
    `Q` plus that of `A - P`, `B` plus that of `P`, `B - Q`. -/
theorem kerStepMean_cov_split (h : LinkKernel hNf k Rd) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {A B P Q : (Link4D Nf → G) → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hP : Measurable P) (hQ : Measurable Q)
    {CA CB CP CQ : ℝ} (hAb : ∀ U, |A U| ≤ CA) (hBb : ∀ U, |B U| ≤ CB) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ CQ) (V : Link4D Nc → G) :
    kerStepMean G k W (fun U ↦ A U * B U) V - kerStepMean G k W A V * kerStepMean G k W B V =
      (kerStepMean G k W (fun U ↦ P U * Q U) V -
            kerStepMean G k W P V * kerStepMean G k W Q V) +
          (kerStepMean G k W (fun U ↦ (A U - P U) * B U) V -
            kerStepMean G k W (fun U ↦ A U - P U) V * kerStepMean G k W B V) +
        (kerStepMean G k W (fun U ↦ P U * (B U - Q U)) V -
          kerStepMean G k W P V * kerStepMean G k W (fun U ↦ B U - Q U) V) := by
  simp only [kerStepMean_eq_held k W _ V V]
  exact weightCondFluctExpect_cov_split G continuous_const 0 (h.continuous_held hW V)
    (h.held_pos hWpos V) hA hB hP hQ hAb hBb hPb hQb V

/-! ## Section 4. The relative mixing of a step -/

/-- **THE RELATIVE MIXING OF A STEP WITH A KERNEL** at the coarse field `V`: the relative mixing
    (root 2624) of the weight that holds the kernel at `V`, between the functions that read the
    tree gauge on the region `Λ_F` and the links of the set `T`. -/
def KerMixing (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Link4D Nc → (Link4D Nf → G) → G → ℝ) (W : (Link4D Nf → G) → ℝ)
    (Λ_F : Finset (Site4D Nc)) (T : Link4D Nf → Prop) [DecidablePred T] (δ : ℝ)
    (V : Link4D Nc → G) : Prop :=
  RelativeW G hNf (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V) Λ_F T δ V

/-- The relative mixing of the held weight, in the form in which the roots on a step at any fine
    weight give it. -/
theorem kerMixing_of_relativeW {s : G → ℝ} (hs : Continuous s) {W : (Link4D Nf → G) → ℝ}
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ}
    {V V' : Link4D Nc → G} (hr : RelativeW G hNf s 0 (heldWeight k W V) Λ_F T δ V') :
    KerMixing G hNf k W Λ_F T δ V :=
  relativeW_zero_congr G hs continuous_const hr

/-- The covariance of a step at a field of relative mixing. -/
theorem KerMixing.abs_cov_step_le {W : (Link4D Nf → G) → ℝ} {Λ_F : Finset (Site4D Nc)}
    {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ} {V : Link4D Nc → G}
    (hr : KerMixing G hNf k W Λ_F T δ V) (h : LinkKernel hNf k Rd) (hW : Continuous W)
    (hWpos : ∀ U, 0 < W U) (hδ : 0 ≤ δ) {f H : (Link4D Nf → G) → ℝ} (hf_m : Measurable f)
    {X : ℝ} (hf_b : ∀ U, |f U| ≤ X) (hf_reads : ReadsTreeGaugeOn hNf Λ_F f) (hH_m : Measurable H)
    {Y : ℝ} (hH_b : ∀ U, |H U| ≤ Y)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), H (patchLinks T u U) = H U) :
    |kerStepMean G k W (fun U ↦ f U * H U) V - kerStepMean G k W f V * kerStepMean G k W H V| ≤
      (Real.exp (2 * δ) - 1) *
        (kerStepMean G k W (fun U ↦ |f U|) V * kerStepMean G k W (fun U ↦ |H U|) V) :=
  h.abs_cov_kerStep_le G continuous_const hW hWpos hr hδ hf_m hf_b hf_reads hH_m hH_b hH_off

/-- From `|x r - r y| ≤ c (r M)` and `0 < r`: `|x - y| ≤ c M`. -/
theorem abs_sub_le_of_scaled {x y r c M : ℝ} (hr : 0 < r)
    (h : |x * r - r * y| ≤ c * (r * M)) : |x - y| ≤ c * M := by
  have e : x * r - r * y = r * (x - y) := by ring
  have e' : c * (r * M) = r * (c * M) := by ring
  rw [e, abs_mul, abs_of_pos hr, e'] at h
  exact le_of_mul_le_mul_left h hr

/-- **THE CHANGE OF THE COARSE FIELD INSIDE THE REGION**: at a field `V` of relative mixing, a
    function constant along the links of `T` has at every field `V'` that differs from `V` only at
    links whose factors read `Λ_F` the mean at `V`, up to `exp (2 δ) - 1` times the mean of its
    absolute value. -/
theorem abs_kerStepMean_sub_le_of_inside_change (h : LinkKernel hNf k Rd)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ} (hδ : 0 ≤ δ)
    {H : (Link4D Nf → G) → ℝ} (hH_m : Measurable H) {Y : ℝ} (hH_b : ∀ U, |H U| ≤ Y)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), H (patchLinks T u U) = H U)
    {V V' : Link4D Nc → G} (hV : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → Rd ℓ ⊆ Λ_F)
    (hr : KerMixing G hNf k W Λ_F T δ V) :
    |kerStepMean G k W H V' - kerStepMean G k W H V| ≤
      (Real.exp (2 * δ) - 1) * kerStepMean G k W (fun U ↦ |H U|) V := by
  have hqc : Continuous fun U : Link4D Nf → G ↦ kerOf k U V' / kerOf k U V :=
    (h.continuous_kerOf V').div (h.continuous_kerOf V) fun U ↦ (h.kerOf_pos U V).ne'
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hqc.continuousOn
  have hq0 : ∀ U : Link4D Nf → G, 0 < kerOf k U V' / kerOf k U V := fun U ↦
    div_pos (h.kerOf_pos U V') (h.kerOf_pos U V)
  have hqb : ∀ U : Link4D Nf → G, |kerOf k U V' / kerOf k U V| ≤ B := fun U ↦ by
    have h1 := hB U (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at h1
  have hc := hr.abs_cov_step_le h hW hWpos hδ hqc.measurable hqb (h.kerQuot_reads Λ_F hV)
    hH_m hH_b hH_off
  have hZ := h.kerStepWeight_pos G hW hWpos V
  have hZ' := h.kerStepWeight_pos G hW hWpos V'
  have e0 : ∀ U : Link4D Nf → G, kerOf k U V * (kerOf k U V' / kerOf k U V) = kerOf k U V' :=
    fun U ↦ mul_div_cancel₀ _ (h.kerOf_pos U V).ne'
  have e1 : kerStepMean G k W (fun U ↦ kerOf k U V' / kerOf k U V) V =
      kerStepWeight G k W V' / kerStepWeight G k W V := kerStepMean_eq_div G e0
  have e2 : kerStepMean G k W (fun U ↦ kerOf k U V' / kerOf k U V * H U) V =
      kerStepMean G k W H V' * (kerStepWeight G k W V' / kerStepWeight G k W V) := by
    have e3 : ∀ U : Link4D Nf → G, kerOf k U V * W U * (kerOf k U V' / kerOf k U V * H U) =
        kerOf k U V' * W U * H U := fun U ↦ by
      calc kerOf k U V * W U * (kerOf k U V' / kerOf k U V * H U) =
          kerOf k U V * (kerOf k U V' / kerOf k U V) * W U * H U := by ring
        _ = kerOf k U V' * W U * H U := by rw [e0 U]
    unfold kerStepMean
    simp only [e3]
    field_simp
  have e4 : (fun U : Link4D Nf → G ↦ |kerOf k U V' / kerOf k U V|) =
      fun U ↦ kerOf k U V' / kerOf k U V := funext fun U ↦ abs_of_pos (hq0 U)
  rw [e4, e1, e2] at hc
  exact abs_sub_le_of_scaled (div_pos hZ' hZ) hc

/-- **THE HAAR MEAN OVER THE COARSE LINKS OF A SET** whose factors read `Λ_F`, of the mean of a
    step, is the mean of the step at the field itself, up to the same relative error. -/
theorem abs_insideMean_kerStepMean_sub_le (h : StepKernel G hNf k Rd) (s : G → ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {Λ_F : Finset (Site4D Nc)} {T : Link4D Nf → Prop} [DecidablePred T] {δ : ℝ} (hδ : 0 ≤ δ)
    {H : (Link4D Nf → G) → ℝ} (hH : Continuous H) {Y : ℝ} (hH_b : ∀ U, |H U| ≤ Y)
    (hH_off : ∀ (U : Link4D Nf → G) (u : Subtype T → G), H (patchLinks T u U) = H U)
    (S : Link4D Nc → Prop) [DecidablePred S] (hS : ∀ ℓ : Link4D Nc, S ℓ → Rd ℓ ⊆ Λ_F)
    (V : Link4D Nc → G) (hr : KerMixing G hNf k W Λ_F T δ V) :
    |regionCondExpect G s 0 S (fun V' ↦ kerStepMean G k W H V') V - kerStepMean G k W H V| ≤
      (Real.exp (2 * δ) - 1) * kerStepMean G k W (fun U ↦ |H U|) V := by
  refine abs_regionCondExpect_zero_sub_le G s S (h.continuous_mean hW hWpos hH) V
    fun V' hV' ↦ ?_
  have hch : ∀ ℓ : Link4D Nc, V' ℓ ≠ V ℓ → Rd ℓ ⊆ Λ_F := fun ℓ hne ↦ by
    by_contra hfar
    exact hne (hV' ℓ fun hSℓ ↦ hfar (hS ℓ hSℓ))
  exact abs_kerStepMean_sub_le_of_inside_change h.link hW hWpos hδ hH.measurable hH_b hH_off
    hch hr

end Step

/-! ## Section 5. The ladder of block steps, and the weights of its levels -/

section Ladder

/-- **THE LINK FACTORS OF THE KERNELS OF A LADDER**, one family for each step: the step `j` averages
    the field of the level `j + 1` to a field of the level `j`. -/
abbrev LadderFactors (G : Type*) (Nc : Fin 4 → ℕ) :=
  (j : ℕ) → Link4D (scaleBox4D j Nc) → (Link4D (scaleBox4D (j + 1) Nc) → G) → G → ℝ

/-- For each step and each coarse link of it the blocks that the factor of the link reads. -/
abbrev LadderReads (Nc : Fin 4 → ℕ) :=
  (j : ℕ) → Link4D (scaleBox4D j Nc) → Finset (Site4D (scaleBox4D j Nc))

/-- **THE STEPS OF A LADDER**: for each step `j` the link factors of its kernel, and a factor of the
    field of the level `j`, the cost that the step adds. -/
structure LadderSteps (G : Type*) (Nc : Fin 4 → ℕ) where
  ker : LadderFactors G Nc
  cost : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ

/-- The steps with the kernels `k` and the cost one. -/
def plainSteps {G : Type*} {Nc : Fin 4 → ℕ} (k : LadderFactors G Nc) : LadderSteps G Nc where
  ker := k
  cost := fun _ _ ↦ 1

/-- **THE LAWS OF A LADDER**: the kernel of every step has the laws of the kernel of a step, and
    every cost is continuous, positive and gauge invariant. -/
structure LadderLaws (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (Rd : LadderReads Nc) : Prop where
  step : ∀ j : ℕ, StepKernel G (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
    (fun _ ↦ rfl) (Kr.ker j) (Rd j)
  cost_cont : ∀ j : ℕ, Continuous (Kr.cost j)
  cost_pos : ∀ (j : ℕ) (V : Link4D (scaleBox4D j Nc) → G), 0 < Kr.cost j V
  cost_gauge : ∀ (j : ℕ) (γ : Site4D (scaleBox4D j Nc) → G)
    (V : Link4D (scaleBox4D j Nc) → G), Kr.cost j (gaugeTransform4D γ V) = Kr.cost j V

/-- The laws of a ladder with the costs one are the laws of its kernels. -/
theorem ladderLaws_plain (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {k : LadderFactors G Nc} {Rd : LadderReads Nc}
    (hk : ∀ j : ℕ, StepKernel G (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl) (k j) (Rd j)) : LadderLaws G Nc (plainSteps k) Rd where
  step := hk
  cost_cont _ := continuous_const
  cost_pos _ _ := zero_lt_one
  cost_gauge _ _ _ := rfl

/-- **THE WEIGHT OF THE LEVEL `k` OF THE LADDER** of depth `r`: Wilson's weight at the level `r`,
    and at a level `k < r` the weight of one step with the kernel and the cost of the step `k` from
    the level `k + 1`. -/
def ladWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) (r k : ℕ) :
    (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then
    facStepWeight G (Kr.ker k) (Kr.cost k) (ladWeight G s β₀ Nc Kr r (k + 1))
  else wilsonBoltzmann4D s β₀
termination_by r - k

/-- **THE FINE WEIGHT OF THE STEP `k`**: the weight of the level `k + 1` over the mass of the cost
    of the step, a function of the field of the level `k + 1`. -/
def ladFine (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) (r k : ℕ) :
    (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ :=
  facFine G (Kr.ker k) (Kr.cost k) (ladWeight G s β₀ Nc Kr r (k + 1))

theorem ladWeight_top (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) (r : ℕ) :
    ladWeight G s β₀ Nc Kr r r = wilsonBoltzmann4D s β₀ := by
  rw [ladWeight]
  simp

theorem ladWeight_step (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) {r k : ℕ} (hk : k < r) :
    ladWeight G s β₀ Nc Kr r k =
      facStepWeight G (Kr.ker k) (Kr.cost k) (ladWeight G s β₀ Nc Kr r (k + 1)) := by
  conv_lhs => rw [ladWeight]
  simp [hk]

/-- The weight of a level below the finest at a field. -/
theorem ladWeight_step_apply (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) {r k : ℕ} (hk : k < r)
    (X : Link4D (scaleBox4D k Nc) → G) :
    ladWeight G s β₀ Nc Kr r k X =
      Kr.cost k X * kerStepWeight G (Kr.ker k) (ladFine G s β₀ Nc Kr r k) X := by
  rw [ladWeight_step G s β₀ Nc Kr hk]
  rfl

/-- **THE WEIGHT OF EVERY LEVEL IS CONTINUOUS AND POSITIVE.** -/
theorem ladWeight_props (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc} (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) :
    Continuous (ladWeight G s β₀ Nc Kr r k) ∧
      ∀ V : Link4D (scaleBox4D k Nc) → G, 0 < ladWeight G s β₀ Nc Kr r k V := by
  by_cases hk : k < r
  · obtain ⟨hc1, hp1⟩ := ladWeight_props G hs β₀ Nc hKr r (k + 1)
    rw [ladWeight_step G s β₀ Nc Kr hk]
    exact ⟨(hKr.step k).continuous_facStepWeight (hKr.cost_cont k) (hKr.cost_pos k) hc1,
      (hKr.step k).facStepWeight_pos (hKr.cost_cont k) (hKr.cost_pos k) hc1 hp1⟩
  · have heq : ladWeight G s β₀ Nc Kr r k = wilsonBoltzmann4D s β₀ := by
      rw [ladWeight]
      simp [hk]
    rw [heq]
    exact ⟨continuous_wilsonBoltzmann4D G hs β₀, fun _ ↦ Real.exp_pos _⟩
termination_by r - k

/-- The fine weight of every step is continuous and positive. -/
theorem ladFine_props (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc} (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) :
    Continuous (ladFine G s β₀ Nc Kr r k) ∧
      ∀ U : Link4D (scaleBox4D (k + 1) Nc) → G, 0 < ladFine G s β₀ Nc Kr r k U := by
  obtain ⟨hc, hp⟩ := ladWeight_props G hs β₀ Nc hKr r (k + 1)
  exact ⟨(hKr.step k).continuous_facFine (hKr.cost_cont k) (hKr.cost_pos k) hc,
    (hKr.step k).facFine_pos (hKr.cost_cont k) (hKr.cost_pos k) hp⟩

/-- **THE WEIGHT OF EVERY LEVEL IS GAUGE INVARIANT.** -/
theorem ladWeight_gauge (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) (γ : Site4D (scaleBox4D k Nc) → G)
    (V : Link4D (scaleBox4D k Nc) → G) :
    ladWeight G s β₀ Nc Kr r k (gaugeTransform4D γ V) = ladWeight G s β₀ Nc Kr r k V := by
  by_cases hk : k < r
  · rw [ladWeight_step G s β₀ Nc Kr hk]
    exact (hKr.step k).facStepWeight_gauge (hKr.cost_gauge k)
      (ladWeight_gauge G hs_conj β₀ Nc hKr r (k + 1)) γ V
  · have heq : ladWeight G s β₀ Nc Kr r k = wilsonBoltzmann4D s β₀ := by
      rw [ladWeight]
      simp [hk]
    rw [heq]
    exact wilsonBoltzmann4D_gauge_invariant s hs_conj β₀ γ V
termination_by r - k

/-- The integral of the weight of a level is the one of the level above it. -/
theorem integral_ladWeight_succ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc} (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ}
    (hk : k < r) :
    (∫ X : Link4D (scaleBox4D k Nc) → G, ladWeight G s β₀ Nc Kr r k X
        ∂(linkHaar4D G (scaleBox4D k Nc))) =
      ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G, ladWeight G s β₀ Nc Kr r (k + 1) U
        ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)) := by
  rw [ladWeight_step G s β₀ Nc Kr hk]
  exact (hKr.step k).integral_facStepWeight (hKr.cost_cont k) (hKr.cost_pos k)
    (integrable_continuous_linkHaar4D G (ladWeight_props G hs β₀ Nc hKr r (k + 1)).1)

/-- **THE PARTITION FUNCTION IS THE SAME AT EVERY LEVEL**: the integral of the weight of a level is
    the integral of Wilson's weight at the finest level. -/
theorem integral_ladWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc} (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) :
    ∀ n k : ℕ, k + n = r →
      (∫ V : Link4D (scaleBox4D k Nc) → G, ladWeight G s β₀ Nc Kr r k V
          ∂(linkHaar4D G (scaleBox4D k Nc))) =
        ∫ U : Link4D (scaleBox4D r Nc) → G, wilsonBoltzmann4D s β₀ U
          ∂(linkHaar4D G (scaleBox4D r Nc)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = r := by omega
    rw [ladWeight_top]
  | succ n ih =>
    intro k hk
    rw [integral_ladWeight_succ G hs β₀ Nc hKr (by omega : k < r)]
    exact ih (k + 1) (by omega)

/-- **THE KERNEL OF A LINK ACTION THAT TURNS WITH THE GAUGE CHANGES IS THE KERNEL OF A STEP.** -/
theorem stepKernel_of_linkAction (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ}
    {A : Link4D Nc → (Link4D Nf → G) → G → ℝ} {Rd : Link4D Nc → Finset (Site4D Nc)}
    (h : LinkAction hNf A Rd)
    (hturn : ∀ (g : Site4D Nf → G) (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G),
      A ℓ (gaugeTransform4D g U) (coarseGaugeOf (Nc := Nc) g ℓ.1 * v *
        (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹) = A ℓ U v) :
    StepKernel G hNf (actFactor G A) Rd where
  link := h.linkKernel G
  cont := by
    unfold kerOf actFactor
    refine continuous_finsetProd _ fun ℓ _ ↦ ?_
    have h1 : Continuous fun U : Link4D Nf → G ↦ actNorm G A ℓ U :=
      continuous_integral_compact (probHaar G)
        (fun (U : Link4D Nf → G) (v : G) ↦ Real.exp (A ℓ U v))
        (Real.continuous_exp.comp (h.cont ℓ))
    exact (Real.continuous_exp.comp ((h.cont ℓ).comp (continuous_fst.prodMk
      ((continuous_apply ℓ).comp continuous_snd)))).div (h1.comp continuous_fst)
        fun p ↦ (h.actNorm_pos G ℓ p.1).ne'
  mass := h.integral_kerOf G
  turn g U V := by
    unfold kerOf
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    have hn : actNorm G A ℓ (gaugeTransform4D g U) = actNorm G A ℓ U := by
      unfold actNorm
      calc (∫ v : G, Real.exp (A ℓ (gaugeTransform4D g U) v) ∂(probHaar G))
          = ∫ v : G, Real.exp (A ℓ (gaugeTransform4D g U)
              (v * (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹)) ∂(probHaar G) :=
            (integral_mul_right_eq_self
              (fun v : G ↦ Real.exp (A ℓ (gaugeTransform4D g U) v)) _).symm
        _ = ∫ v : G, Real.exp (A ℓ (gaugeTransform4D g U)
              (coarseGaugeOf (Nc := Nc) g ℓ.1 * v *
                (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹)) ∂(probHaar G) :=
            (integral_mul_left_eq_self
              (fun v : G ↦ Real.exp (A ℓ (gaugeTransform4D g U)
                (v * (coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2))⁻¹))) _).symm
        _ = ∫ v : G, Real.exp (A ℓ U v) ∂(probHaar G) := by simp only [hturn]
    unfold actFactor
    rw [hn]
    exact congrArg (fun x : ℝ ↦ Real.exp x / actNorm G A ℓ U) (hturn g ℓ U (V ℓ))

/-- The link factors of the stapled averages with the sharpnesses `aSeq`. -/
def stapledFactors (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : LadderFactors G Nc := fun j ↦
  actFactor G (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
    fun (ℓ : Link4D (scaleBox4D j Nc)) (U : Link4D (scaleBox4D (j + 1) Nc) → G) (v : G) ↦
      stapledLinkAct s (aSeq j) U ℓ v

/-- The blocks of a coarse link and of the next site of its axis. -/
def stapledReads (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : LadderReads Nc :=
  fun _ ℓ ↦ {ℓ.1, shiftSite4D ℓ.1 ℓ.2}

/-- **THE TOWER OF STAPLED STEPS IS A LADDER.** -/
theorem ladderLaws_stapled (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    LadderLaws G Nc (plainSteps (stapledFactors G s aSeq Nc)) (stapledReads Nc) :=
  ladderLaws_plain G Nc fun j ↦
    { link := (linkAction_stapled (fun _ ↦ rfl) hs (aSeq j)).linkKernel G
      cont := continuous_stapledBlockKer G hs (aSeq j)
      mass := integral_stapledBlockKer G hs (aSeq j)
      turn := stapledBlockKer_gauge_covariant G (fun _ ↦ rfl) hs hs_conj (aSeq j) }

/-- The weight of a level below the finest of a ladder with the costs one is the weight of the step
    of its kernel at the weight of the level above. -/
theorem ladWeight_plain_step (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {k : LadderFactors G Nc}
    {Rd : LadderReads Nc} (hk : LadderLaws G Nc (plainSteps k) Rd) {r j : ℕ} (hj : j < r) :
    ladWeight G s β₀ Nc (plainSteps k) r j =
      kerStepWeight G (k j) (ladWeight G s β₀ Nc (plainSteps k) r (j + 1)) := by
  rw [ladWeight_step G s β₀ Nc (plainSteps k) hj]
  exact (hk.step j).facStepWeight_one (ladWeight G s β₀ Nc (plainSteps k) r (j + 1))

/-- The weights of the ladder of stapled steps are the weights of the tower. -/
theorem ladWeight_stapled (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ) :
    ladWeight G s β₀ Nc (plainSteps (stapledFactors G s aSeq Nc)) r k =
      towerLevelWeight G s aSeq β₀ Nc r k := by
  by_cases hk : k < r
  · rw [ladWeight_plain_step G s β₀ Nc (ladderLaws_stapled G hs hs_conj aSeq Nc) hk,
      towerLevelWeight_step G s aSeq β₀ Nc hk,
      ladWeight_stapled G hs hs_conj aSeq β₀ Nc r (k + 1)]
    rfl
  · rw [ladWeight, towerLevelWeight]
    simp [hk]
termination_by r - k

end Ladder

/-! ## Section 6. The means of the levels, the mean of one step and the blocks -/

section Levels

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **`ladMean`.** THE MEAN OF A FUNCTION OF THE FIELD OF THE LEVEL `k` under the law of
    that level of the ladder of depth `r`: the density `ladWeight … r k` against the
    Haar measure, normalised. -/
def ladMean (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc)
    (r k : ℕ) (g : (Link4D (scaleBox4D k Nc) → G) → ℝ) : ℝ :=
  (∫ X : Link4D (scaleBox4D k Nc) → G,
      ladWeight G s β₀ Nc Kr r k X * g X ∂(linkHaar4D G (scaleBox4D k Nc))) /
    (∫ X : Link4D (scaleBox4D k Nc) → G,
      ladWeight G s β₀ Nc Kr r k X ∂(linkHaar4D G (scaleBox4D k Nc)))

/-- **`ladStep`.** THE MEAN OF ONE BLOCK STEP AT THE FINE WEIGHT OF THE STEP `k`: the mean of a
    function `P` of the field of the level `k + 1` given the field `X` of the level `k`. -/
def ladStep (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc)
    (r k : ℕ) (P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) : ℝ :=
  kerStepMean G (Kr.ker k) (ladFine G s β₀ Nc Kr r k) P X

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of one step is the quotient of two weights of the step. -/
theorem ladStep_eq_quot (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r k : ℕ) (P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) :
    ladStep s β₀ Nc Kr r k P X =
      kerStepWeight G (Kr.ker k) (fun U ↦ ladFine G s β₀ Nc Kr r k U * P U) X /
        kerStepWeight G (Kr.ker k) (ladFine G s β₀ Nc Kr r k) X :=
  kerStepMean_eq_quot (Kr.ker k) (ladFine G s β₀ Nc Kr r k) P X

omit [T2Space G] [SecondCountableTopology G] in
/-- **`ladMean_top`.** At the finest level the mean of the level is Wilson's mean. -/
theorem ladMean_top (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ) (g : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    ladMean s β₀ Nc Kr r r g = ymExpect4D G s β₀ (scaleBox4D r Nc) g := by
  unfold ladMean ymExpect4D wilsonPartition4D
  rw [ladWeight_top G s β₀ Nc Kr r]

/-- **`ladBack`.** THE UPWARD MEAN OF ONE BLOCK STEP: the mean of a function `g` of the field of the
    level `j` under the kernel of the step `j` with its cost, at a field `U` of the level
    `j + 1`. -/
def ladBack (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc) (j : ℕ)
    (g : (Link4D (scaleBox4D j Nc) → G) → ℝ) (U : Link4D (scaleBox4D (j + 1) Nc) → G) : ℝ :=
  ∫ V : Link4D (scaleBox4D j Nc) → G, facKer G (Kr.ker j) (Kr.cost j) U V * g V
    ∂(linkHaar4D G (scaleBox4D j Nc))

/-- The upward mean of the function one is one. -/
theorem ladBack_one (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc}
    {Rd : LadderReads Nc} (hKr : LadderLaws G Nc Kr Rd) (j : ℕ)
    (U : Link4D (scaleBox4D (j + 1) Nc) → G) : ladBack Nc Kr j (fun _ ↦ 1) U = 1 := by
  unfold ladBack
  simp only [mul_one]
  exact (hKr.step j).integral_facKer (hKr.cost_cont j) (hKr.cost_pos j) U

/-- **`integral_ladWeight_mul_ladStep`.** THE TRANSPOSITION OF ONE STEP: the integral over the
    fields of the level `k` of the weight times `g` times the one-step mean of `P` is the integral
    over the fields of the level `k + 1` of the weight times `P` times the upward mean of `g`. -/
theorem integral_ladWeight_mul_ladStep {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ} (hk : k < r)
    {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Integrable (fun U ↦ ladWeight G s β₀ Nc Kr r (k + 1) U * P U)
      (linkHaar4D G (scaleBox4D (k + 1) Nc)))
    {g : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg : Continuous g) :
    (∫ X : Link4D (scaleBox4D k Nc) → G,
        ladWeight G s β₀ Nc Kr r k X * (g X * ladStep s β₀ Nc Kr r k P X)
        ∂(linkHaar4D G (scaleBox4D k Nc))) =
      ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
        ladWeight G s β₀ Nc Kr r (k + 1) U * P U * ladBack Nc Kr k g U
        ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)) := by
  obtain ⟨hFc, hFpos⟩ := ladFine_props G hs β₀ Nc hKr r k
  have e : facFine G (Kr.ker k) (Kr.cost k)
        (fun U ↦ ladWeight G s β₀ Nc Kr r (k + 1) U * P U) =
      fun U ↦ ladFine G s β₀ Nc Kr r k U * P U := by
    funext U
    unfold ladFine facFine
    ring
  have hpt : ∀ X : Link4D (scaleBox4D k Nc) → G,
      ladWeight G s β₀ Nc Kr r k X * (g X * ladStep s β₀ Nc Kr r k P X) =
        facStepWeight G (Kr.ker k) (Kr.cost k)
          (fun U ↦ ladWeight G s β₀ Nc Kr r (k + 1) U * P U) X * g X := fun X ↦ by
    have hpos := (hKr.step k).link.kerStepWeight_pos G hFc hFpos X
    unfold facStepWeight
    rw [e, ladWeight_step_apply G s β₀ Nc Kr hk X, ladStep_eq_quot s β₀ Nc Kr r k P X]
    generalize kerStepWeight G (Kr.ker k) (fun U ↦ ladFine G s β₀ Nc Kr r k U * P U) X = y
    generalize kerStepWeight G (Kr.ker k) (ladFine G s β₀ Nc Kr r k) X = z at hpos ⊢
    calc Kr.cost k X * z * (g X * (y / z)) = Kr.cost k X * (z * (y / z)) * g X := by ring
      _ = Kr.cost k X * y * g X := by rw [mul_div_cancel₀ _ hpos.ne']
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    ((hKr.step k).facStep_transpose (hKr.cost_cont k) (hKr.cost_pos k) hP hg)

/-- **`ladMean_mul_ladStep_of_integrable`.** For `k < r`, a continuous `g` of the field of the
    level `k` and a function `P` of the field of the level `k + 1` integrable against the weight,
    the mean at the level `k` of `g` times the one-step mean of `P` is the mean at the level
    `k + 1` of the upward mean of `g` times `P`. -/
theorem ladMean_mul_ladStep_of_integrable {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ} (hk : k < r)
    {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Integrable (fun U ↦ ladWeight G s β₀ Nc Kr r (k + 1) U * P U)
      (linkHaar4D G (scaleBox4D (k + 1) Nc)))
    {g : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg : Continuous g) :
    ladMean s β₀ Nc Kr r k (fun X ↦ g X * ladStep s β₀ Nc Kr r k P X) =
      ladMean s β₀ Nc Kr r (k + 1) (fun U ↦ ladBack Nc Kr k g U * P U) := by
  have hnum := integral_ladWeight_mul_ladStep hs β₀ Nc hKr hk hP hg
  have e : (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
        ladWeight G s β₀ Nc Kr r (k + 1) U * P U * ladBack Nc Kr k g U
        ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) =
      ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
        ladWeight G s β₀ Nc Kr r (k + 1) U * (ladBack Nc Kr k g U * P U)
        ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      dsimp only
      ring)
  exact congrArg₂ (fun a b : ℝ ↦ a / b) (hnum.trans e)
    (integral_ladWeight_succ G hs β₀ Nc hKr hk)

/-- **`ladMean_succ_of_integrable`.** ONE STEP for a function integrable against the weight. -/
theorem ladMean_succ_of_integrable {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ} (hk : k < r)
    {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Integrable (fun U ↦ ladWeight G s β₀ Nc Kr r (k + 1) U * P U)
      (linkHaar4D G (scaleBox4D (k + 1) Nc))) :
    ladMean s β₀ Nc Kr r (k + 1) P =
      ladMean s β₀ Nc Kr r k (fun X ↦ ladStep s β₀ Nc Kr r k P X) := by
  have h := ladMean_mul_ladStep_of_integrable hs β₀ Nc hKr hk hP (g := fun _ ↦ 1)
    continuous_const
  simp only [one_mul, ladBack_one Nc hKr k] at h
  exact h.symm

/-- **`ladMean_succ`.** ONE STEP: for `k < r` and a continuous `P` of the field of the
    level `k + 1`, the mean of `P` at the level `k + 1` is the mean at the level `k` of the
    one-step mean of `P`. -/
theorem ladMean_succ {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r k : ℕ} (hk : k < r)
    {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ} (hP : Continuous P) :
    ladMean s β₀ Nc Kr r (k + 1) P =
      ladMean s β₀ Nc Kr r k (fun X ↦ ladStep s β₀ Nc Kr r k P X) :=
  ladMean_succ_of_integrable hs β₀ Nc hKr hk (integrable_continuous_linkHaar4D G
    ((ladWeight_props G hs β₀ Nc hKr r (k + 1)).1.mul hP))

/-- The difference of two continuous functions of the field of a level has the difference of
    their means. -/
theorem ladMean_sub {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ)
    {g₁ g₂ : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ladMean s β₀ Nc Kr r k (fun X ↦ g₁ X - g₂ X) =
      ladMean s β₀ Nc Kr r k g₁ - ladMean s β₀ Nc Kr r k g₂ := by
  obtain ⟨hWc, _⟩ := ladWeight_props G hs β₀ Nc hKr r k
  have h1 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      ladWeight G s β₀ Nc Kr r k X * g₁ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₁)
  have h2 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      ladWeight G s β₀ Nc Kr r k X * g₂ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₂)
  have e : (fun X : Link4D (scaleBox4D k Nc) → G ↦
        ladWeight G s β₀ Nc Kr r k X * (g₁ X - g₂ X)) =
      fun X ↦ ladWeight G s β₀ Nc Kr r k X * g₁ X -
        ladWeight G s β₀ Nc Kr r k X * g₂ X := by
    funext X
    ring
  unfold ladMean
  rw [e, integral_sub h1 h2, sub_div]

/-- **`continuous_ladStep`.** The one-step mean of a continuous function is continuous
    in the field of the lower level. -/
theorem continuous_ladStep {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Continuous P) :
    Continuous (fun X ↦ ladStep s β₀ Nc Kr r k P X) := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r k
  exact (hKr.step k).continuous_mean hW1c hW1pos hP

/-- **`ladBlock`.** THE BLOCK OF A FUNCTION OF THE FINEST FIELD AT THE LEVEL `k`: `F` at
    the level `r`, and at a level `k < r` the one-step mean, at the weight of the level
    `k + 1`, of the block at the level `k + 1`. -/
def ladBlock (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc)
    (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (k : ℕ) :
    (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then
    fun X ↦ ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r F (k + 1)) X
  else if h : k = r then cast (by rw [h]) F
  else fun _ ↦ 0
termination_by r - k

omit [T2Space G] [SecondCountableTopology G] in
/-- **`ladBlock_top`.** The block at the finest level is the function. -/
theorem ladBlock_top (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    ladBlock s β₀ Nc Kr r F r = F := by
  rw [ladBlock]
  simp

omit [T2Space G] [SecondCountableTopology G] in
/-- **`ladBlock_step`.** Below the finest level the block is the one-step mean of the
    block one level up. -/
theorem ladBlock_step (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) {r k : ℕ} (hk : k < r) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    ladBlock s β₀ Nc Kr r F k =
      fun X ↦ ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r F (k + 1)) X := by
  conv_lhs => rw [ladBlock]
  simp [hk]

/-- **`continuous_ladBlock`.** The blocks of a continuous function are continuous. -/
theorem continuous_ladBlock {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : Continuous F) (k : ℕ) (hk : k ≤ r) :
    Continuous (ladBlock s β₀ Nc Kr r F k) := by
  rcases Nat.lt_or_ge k r with hlt | hge
  · rw [ladBlock_step s β₀ Nc Kr hlt F]
    exact continuous_ladStep hs β₀ Nc hKr r k
      (continuous_ladBlock hs β₀ Nc hKr r hF (k + 1) hlt)
  · obtain rfl : k = r := le_antisymm hk hge
    rw [ladBlock_top]
    exact hF
termination_by r - k

/-- **`ladStep_mul_sub`.** THE COVARIANCE OF ONE STEP: at every field `X` of the level
    `k`, the one-step mean of `P (Q - c)` is `p (q - c)` plus the one-step mean of
    `(P - p) (Q - q)`, `p` and `q` the one-step means of `P` and `Q` at `X`. -/
theorem ladStep_mul_sub {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {P Q : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (c : ℝ) (X : Link4D (scaleBox4D k Nc) → G) :
    ladStep s β₀ Nc Kr r k (fun U ↦ P U * (Q U - c)) X =
      ladStep s β₀ Nc Kr r k P X * (ladStep s β₀ Nc Kr r k Q X - c) +
        ladStep s β₀ Nc Kr r k
          (fun U ↦ (P U - ladStep s β₀ Nc Kr r k P X) *
            (Q U - ladStep s β₀ Nc Kr r k Q X)) X := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r k
  have hKc : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      kerOf (Kr.ker k)
        U X) :=
    (hKr.step k).link.continuous_kerOf X
  have hDc : Continuous (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
      kerOf (Kr.ker k)
          U X *
        ladFine G s β₀ Nc Kr r k U) := hKc.mul hW1c
  have hZ : 0 < ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
      kerOf (Kr.ker k)
          U X *
        ladFine G s β₀ Nc Kr r k U
      ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)) :=
    (hKr.step k).link.kerStepWeight_pos G hW1c hW1pos X
  have hform : ∀ R : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ,
      ladStep s β₀ Nc Kr r k R X =
        (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
            kerOf (Kr.ker k) U X *
              ladFine G s β₀ Nc Kr r k U * R U
            ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) /
          (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
            kerOf (Kr.ker k) U X *
              ladFine G s β₀ Nc Kr r k U
            ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) := by
    intro R
    rfl
  have h := density_mean_mul_sub (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (D := fun U ↦ kerOf (Kr.ker k) U X * ladFine G s β₀ Nc Kr r k U) (P := P) (Q := Q)
    (integrable_continuous_linkHaar4D G hDc)
    (integrable_continuous_linkHaar4D G (hDc.mul hP))
    (integrable_continuous_linkHaar4D G (hDc.mul hQ))
    (integrable_continuous_linkHaar4D G (hDc.mul (hP.mul hQ))) hZ rfl rfl rfl c
  rw [hform (fun U ↦ (P U - ladStep s β₀ Nc Kr r k P X) *
      (Q U - ladStep s β₀ Nc Kr r k Q X)),
    hform (fun U ↦ P U * (Q U - c)), hform P, hform Q]
  exact h

/-- **`ladCov`.** THE COVARIANCE OF THE LEVEL `j`: the mean over the fields `X` of the
    level `j` of the one-step mean, given `X`, of the product of the blocks of `H` and of `F`
    at the level `j + 1`, each less its block at `X`. -/
def ladCov (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc)
    (r : ℕ) (H F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (j : ℕ) : ℝ :=
  ladMean s β₀ Nc Kr r j (fun X ↦ ladStep s β₀ Nc Kr r j
    (fun U ↦ (ladBlock s β₀ Nc Kr r H (j + 1) U - ladBlock s β₀ Nc Kr r H j X) *
      (ladBlock s β₀ Nc Kr r F (j + 1) U - ladBlock s β₀ Nc Kr r F j X)) X)

/-- **`ymExpect4D_mul_sub_eq_sum_ladCov`.** THE SPLIT: Wilson's mean of `H (F - c)` is
    the mean at the level `0` of (the block of `H`) times (the block of `F` less `c`), plus
    the sum over `j < r` of the covariances of the levels. -/
theorem ymExpect4D_mul_sub_eq_sum_ladCov {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) (hF : Continuous F) (c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ H U * (F U - c)) =
      ladMean s β₀ Nc Kr r 0 (fun X ↦ ladBlock s β₀ Nc Kr r H 0 X *
        (ladBlock s β₀ Nc Kr r F 0 X - c)) +
        ∑ j ∈ Finset.range r, ladCov s β₀ Nc Kr r H F j := by
  have hstep : ∀ k, k ≤ r →
      ladMean s β₀ Nc Kr r k (fun X ↦ ladBlock s β₀ Nc Kr r H k X *
          (ladBlock s β₀ Nc Kr r F k X - c)) =
        ladMean s β₀ Nc Kr r 0 (fun X ↦ ladBlock s β₀ Nc Kr r H 0 X *
          (ladBlock s β₀ Nc Kr r F 0 X - c)) +
          ∑ j ∈ Finset.range k, ladCov s β₀ Nc Kr r H F j := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk1
      have hk : k < r := Nat.lt_of_succ_le hk1
      have hHk1 := continuous_ladBlock hs β₀ Nc hKr r hH (k + 1) hk1
      have hFk1 := continuous_ladBlock hs β₀ Nc hKr r hF (k + 1) hk1
      have hHk := continuous_ladBlock hs β₀ Nc hKr r hH k hk.le
      have hFk := continuous_ladBlock hs β₀ Nc hKr r hF k hk.le
      have h1 := ladMean_succ hs β₀ Nc hKr hk
        (P := fun U ↦ ladBlock s β₀ Nc Kr r H (k + 1) U *
          (ladBlock s β₀ Nc Kr r F (k + 1) U - c))
        (hHk1.mul (hFk1.sub continuous_const))
      have eH : ∀ X : Link4D (scaleBox4D k Nc) → G,
          ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r H (k + 1)) X =
            ladBlock s β₀ Nc Kr r H k X := fun X ↦ by
        rw [ladBlock_step s β₀ Nc Kr hk H]
      have eF : ∀ X : Link4D (scaleBox4D k Nc) → G,
          ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r F (k + 1)) X =
            ladBlock s β₀ Nc Kr r F k X := fun X ↦ by
        rw [ladBlock_step s β₀ Nc Kr hk F]
      have hpt : ∀ X : Link4D (scaleBox4D k Nc) → G,
          ladStep s β₀ Nc Kr r k
              (fun U ↦ (ladBlock s β₀ Nc Kr r H (k + 1) U -
                  ladBlock s β₀ Nc Kr r H k X) *
                (ladBlock s β₀ Nc Kr r F (k + 1) U -
                  ladBlock s β₀ Nc Kr r F k X)) X =
            ladStep s β₀ Nc Kr r k
                (fun U ↦ ladBlock s β₀ Nc Kr r H (k + 1) U *
                  (ladBlock s β₀ Nc Kr r F (k + 1) U - c)) X -
              ladBlock s β₀ Nc Kr r H k X *
                (ladBlock s β₀ Nc Kr r F k X - c) := fun X ↦ by
        have h := ladStep_mul_sub hs β₀ Nc hKr r k hHk1 hFk1 c X
        rw [eH X, eF X] at h
        linarith [h]
      have hA : Continuous (fun X : Link4D (scaleBox4D k Nc) → G ↦
          ladBlock s β₀ Nc Kr r H k X * (ladBlock s β₀ Nc Kr r F k X - c)) :=
        hHk.mul (hFk.sub continuous_const)
      have hC : Continuous (fun X : Link4D (scaleBox4D k Nc) → G ↦
          ladStep s β₀ Nc Kr r k
            (fun U ↦ ladBlock s β₀ Nc Kr r H (k + 1) U *
              (ladBlock s β₀ Nc Kr r F (k + 1) U - c)) X) :=
        continuous_ladStep hs β₀ Nc hKr r k
          (hHk1.mul (hFk1.sub continuous_const))
      have hcov : ladCov s β₀ Nc Kr r H F k =
          ladMean s β₀ Nc Kr r k (fun X ↦ ladStep s β₀ Nc Kr r k
              (fun U ↦ ladBlock s β₀ Nc Kr r H (k + 1) U *
                (ladBlock s β₀ Nc Kr r F (k + 1) U - c)) X) -
            ladMean s β₀ Nc Kr r k (fun X ↦ ladBlock s β₀ Nc Kr r H k X *
              (ladBlock s β₀ Nc Kr r F k X - c)) := by
        unfold ladCov
        rw [funext hpt]
        exact ladMean_sub hs β₀ Nc hKr r k hC hA
      rw [Finset.sum_range_succ, ← add_assoc, ← ih hk.le, hcov, ← h1]
      ring
  have hr := hstep r le_rfl
  rw [ladBlock_top s β₀ Nc Kr r H, ladBlock_top s β₀ Nc Kr r F, ladMean_top] at hr
  exact hr

/-- **`ladStep_eq_div`.** The mean of one block step at its fine weight is the integral of kernel
    times weight times the function over the integral of kernel times weight. -/
theorem ladStep_eq_div
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r k : ℕ) (R : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) :
    ladStep s β₀ Nc Kr r k R X =
      (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          kerOf (Kr.ker k) U X *
            ladFine G s β₀ Nc Kr r k U * R U
          ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) /
        (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
          kerOf (Kr.ker k) U X *
            ladFine G s β₀ Nc Kr r k U
          ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) := by
  rfl

/-- **`ladStep_const_mul`.** The mean of one block step is homogeneous. -/
theorem ladStep_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r k : ℕ) (c : ℝ) (P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D k Nc) → G) :
    ladStep s β₀ Nc Kr r k (fun U ↦ c * P U) X = c * ladStep s β₀ Nc Kr r k P X := by
  rw [ladStep_eq_div s β₀ Nc Kr r k (fun U ↦ c * P U) X,
    ladStep_eq_div s β₀ Nc Kr r k P X]
  exact density_mean_const_mul (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (fun U ↦ kerOf (Kr.ker k) U X *
      ladFine G s β₀ Nc Kr r k U) P c

/-- **`ladStep_nonneg`.** The mean of one block step of a nonnegative function is
    nonnegative. -/
theorem ladStep_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {P : (Link4D (scaleBox4D (k + 1) Nc) → G) → ℝ}
    (hP : ∀ U, 0 ≤ P U) (X : Link4D (scaleBox4D k Nc) → G) :
    0 ≤ ladStep s β₀ Nc Kr r k P X := by
  obtain ⟨_, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r k
  rw [ladStep_eq_div s β₀ Nc Kr r k P X]
  exact density_mean_nonneg (linkHaar4D G (scaleBox4D (k + 1) Nc))
    (D := fun U ↦ kerOf (Kr.ker k) U X *
      ladFine G s β₀ Nc Kr r k U)
    (fun U ↦ (mul_pos ((hKr.step k).link.kerOf_pos U X) (hW1pos U)).le) hP

/-- **`ladMean_add`.** The mean of a level is additive on continuous functions. -/
theorem ladMean_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ)
    {g₁ g₂ : (Link4D (scaleBox4D k Nc) → G) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ladMean s β₀ Nc Kr r k (fun X ↦ g₁ X + g₂ X) =
      ladMean s β₀ Nc Kr r k g₁ + ladMean s β₀ Nc Kr r k g₂ := by
  obtain ⟨hWc, _⟩ := ladWeight_props G hs β₀ Nc hKr r k
  have h1 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      ladWeight G s β₀ Nc Kr r k X * g₁ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₁)
  have h2 : Integrable (fun X : Link4D (scaleBox4D k Nc) → G ↦
      ladWeight G s β₀ Nc Kr r k X * g₂ X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_continuous_linkHaar4D G (hWc.mul hg₂)
  unfold ladMean
  exact density_mean_add (linkHaar4D G (scaleBox4D k Nc)) h1 h2

/-- **`ladMean_const_mul`.** The mean of a level is homogeneous. -/
theorem ladMean_const_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r k : ℕ) (c : ℝ) (g : (Link4D (scaleBox4D k Nc) → G) → ℝ) :
    ladMean s β₀ Nc Kr r k (fun X ↦ c * g X) = c * ladMean s β₀ Nc Kr r k g := by
  unfold ladMean
  exact density_mean_const_mul (linkHaar4D G (scaleBox4D k Nc))
    (ladWeight G s β₀ Nc Kr r k) g c

/-- **`ladMean_nonneg`.** The mean of a level of a nonnegative function is nonnegative. -/
theorem ladMean_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hg : ∀ X, 0 ≤ g X) : 0 ≤ ladMean s β₀ Nc Kr r k g := by
  obtain ⟨_, hWpos⟩ := ladWeight_props G hs β₀ Nc hKr r k
  unfold ladMean
  exact density_mean_nonneg (linkHaar4D G (scaleBox4D k Nc)) (fun X ↦ (hWpos X).le) hg

/-- **`ladCov_eq_sub`.** THE COVARIANCE OF A LEVEL IS THE INCREMENT OF THE MEAN OF THE
    PRODUCT OF THE BLOCKS: for `j < r` and continuous `H`, `F`, `ladCov H F j` is the mean at
    the level `j + 1` of the product of the blocks of `H` and `F`, less the mean at the level
    `j` of the product of their blocks. -/
theorem ladCov_eq_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    ladCov s β₀ Nc Kr r H F j =
      ladMean s β₀ Nc Kr r (j + 1)
          (fun U ↦ ladBlock s β₀ Nc Kr r H (j + 1) U *
            ladBlock s β₀ Nc Kr r F (j + 1) U) -
        ladMean s β₀ Nc Kr r j
          (fun X ↦ ladBlock s β₀ Nc Kr r H j X * ladBlock s β₀ Nc Kr r F j X) := by
  have hH1 := continuous_ladBlock hs β₀ Nc hKr r hH (j + 1) hj
  have hF1 := continuous_ladBlock hs β₀ Nc hKr r hF (j + 1) hj
  have hHj := continuous_ladBlock hs β₀ Nc hKr r hH j hj.le
  have hFj := continuous_ladBlock hs β₀ Nc hKr r hF j hj.le
  have eH : ∀ X : Link4D (scaleBox4D j Nc) → G,
      ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r H (j + 1)) X =
        ladBlock s β₀ Nc Kr r H j X := fun X ↦ by
    rw [ladBlock_step s β₀ Nc Kr hj H]
  have eF : ∀ X : Link4D (scaleBox4D j Nc) → G,
      ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r F (j + 1)) X =
        ladBlock s β₀ Nc Kr r F j X := fun X ↦ by
    rw [ladBlock_step s β₀ Nc Kr hj F]
  have hpt : ∀ X : Link4D (scaleBox4D j Nc) → G,
      ladStep s β₀ Nc Kr r j
          (fun U ↦ (ladBlock s β₀ Nc Kr r H (j + 1) U - ladBlock s β₀ Nc Kr r H j X) *
            (ladBlock s β₀ Nc Kr r F (j + 1) U - ladBlock s β₀ Nc Kr r F j X)) X =
        ladStep s β₀ Nc Kr r j
            (fun U ↦ ladBlock s β₀ Nc Kr r H (j + 1) U *
              ladBlock s β₀ Nc Kr r F (j + 1) U) X -
          ladBlock s β₀ Nc Kr r H j X * ladBlock s β₀ Nc Kr r F j X := fun X ↦ by
    have h := ladStep_mul_sub hs β₀ Nc hKr r j hH1 hF1 0 X
    simp only [sub_zero] at h
    rw [eH X, eF X] at h
    linarith [h]
  have hA : Continuous (fun X : Link4D (scaleBox4D j Nc) → G ↦
      ladBlock s β₀ Nc Kr r H j X * ladBlock s β₀ Nc Kr r F j X) := hHj.mul hFj
  have hC : Continuous (fun X : Link4D (scaleBox4D j Nc) → G ↦
      ladStep s β₀ Nc Kr r j
        (fun U ↦ ladBlock s β₀ Nc Kr r H (j + 1) U *
          ladBlock s β₀ Nc Kr r F (j + 1) U) X) :=
    continuous_ladStep hs β₀ Nc hKr r j (hH1.mul hF1)
  unfold ladCov
  rw [funext hpt, ladMean_sub hs β₀ Nc hKr r j hC hA,
    ← ladMean_succ hs β₀ Nc hKr hj
      (P := fun U ↦ ladBlock s β₀ Nc Kr r H (j + 1) U *
        ladBlock s β₀ Nc Kr r F (j + 1) U) (hH1.mul hF1)]

/-- **`ladMean_mono`.** The mean of a level is monotone on continuous functions. -/
theorem ladMean_mono {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ X, f X ≤ g X) :
    ladMean s β₀ Nc Kr r k f ≤ ladMean s β₀ Nc Kr r k g := by
  have h := ladMean_nonneg hs β₀ Nc hKr r k (g := fun X ↦ g X - f X)
    (fun X ↦ sub_nonneg.mpr (hfg X))
  rw [ladMean_sub hs β₀ Nc hKr r k hg hf] at h
  linarith

/-- **`continuous_haarMean_ladStep`.** The Haar mean over the links of a set of the mean
    of one step of a continuous function is continuous. -/
theorem continuous_haarMean_ladStep {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S] :
    Continuous (fun V ↦ regionCondExpect G s 0 S
      (fun V' ↦ ladStep s β₀ Nc Kr r j P V') V) :=
  (continuous_regionCondExpect G hs 0 S
    (continuous_ladStep hs β₀ Nc hKr r j hP)).2

/-- **`abs_haarMean_ladStep_le`.** A bound of a continuous function is a bound of the
    Haar mean over the links of a set of its one-step mean. -/
theorem abs_haarMean_ladStep_le {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {CP : ℝ} (hPb : ∀ U, |P U| ≤ CP)
    (S : Link4D (scaleBox4D j Nc) → Prop) [DecidablePred S]
    (V : Link4D (scaleBox4D j Nc) → G) :
    |regionCondExpect G s 0 S (fun V' ↦ ladStep s β₀ Nc Kr r j P V') V| ≤ CP := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  exact abs_regionCondExpect_le G hs 0 S (continuous_ladStep hs β₀ Nc hKr r j hP)
    (fun V' ↦ abs_kerStepMean_le_of_abs_le (hKr.step j).link hW1c hW1pos
      hP.measurable hPb V') V

end Levels

end

end Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
