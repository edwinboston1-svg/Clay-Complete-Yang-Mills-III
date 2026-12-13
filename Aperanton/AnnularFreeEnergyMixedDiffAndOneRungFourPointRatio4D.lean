/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricBallChartEventFourPointRatio4D

/-!
# Annular Free-Energy Mixed Difference, Two-Block Clean-Collar Buffer Cutoffs, and
# One-Rung Two-Sided Conditional Ratios for Ball and Outer Shell Groups

## What this file proves

* AFMD1 (`regTreeGaugeIntegral_fourPoint_innerSide_of_measurable`,
  `integrable_stepSet_prod_of_measurable`, `stepSetIntegral_union_eq_of_measurable`,
  `stepSetIntegral_fourPoint_union_of_measurable`,
  `stepSetIntegral_fourPoint_of_subset_measurable`).
  Proves the bounded-measurable inner-side four-point step in the tree gauge and the
  bounded-measurable fine-link superset enlargement of one-rung four-point inequalities,
  allowing hard regional chart and collar indicator cutoffs to pass directly to two-sided
  one-rung conditional ratios on every superset slice.
* AFMD2 (`regTwoBlockBuffer4D`, `disjoint_regTwoBlockBuffer4D`, `regBufferCleanEvent4D`,
  `measurableSet_regBufferCleanEvent4D`, `regBufferCleanCutoff4D`, `regBufferCleanLift4D`,
  `regBufferCleanCutoff4D_props`, `annulusHoleBlocks4D`, `annulusOuterTwoBuffer4D`,
  `disjoint_annulus_hole_outerBuffer4D`, `annulusInnerCollarEvent4D`,
  `annulusOuterCollarEvent4D`, `annulusInnerCollarCutoff4D`, `annulusOuterCollarCutoff4D`,
  `annulusInnerCollarLift4D`, `annulusOuterCollarLift4D`,
  `annulusInnerOuterCollarCutoff4D_props`).
  Constructs the measurable two-block buffer clean-collar cutoff for arbitrary coarse block
  regions and the factorized inner/outer two-block collar cutoffs for concentric annuli,
  leaving rough blocks deeper than two blocks inside the inner radius and outside the outer
  buffer completely unconstrained.
* AFMD3 (`annulusInnerPot_congr_hole`, `annulusOuterPot_congr_outside`,
  `annulusExtConst_fourPoint_add_eq`).
  Proves at arbitrary inner radius that the innermost-shell potential reads the exterior only
  inside the inner hole, the outermost-shell potential reads the exterior only outside the
  annulus, and the exterior constant has identically zero mixed difference between inner and
  outer exterior data.
* AFMD4 (`annulusComponents_continuous`,
  `concentricBlockAnnulus_general_boxProbExpect_fading_and_ratio`,
  `concentricBlockAnnulus_chartEvent_fourPoint_mixed`).
  Generalizes the concentric-annulus box fading and nonnegative-pickup ratio theorem to every
  inner radius whenever two exteriors agree inside the inner hole, and applies its ratio arm
  to the strictly positive innermost-shell Boltzmann ratio pickup to establish the regional
  chart-event mixed four-point inequality with exponential slope factor.
* AFMD5 (`concentricBlockBall_buffered_stepSetCondExpect_two_sided`,
  `concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided`).
  Welds Root 906, AFMD2, AFMD4, Root 905, AFMD1, Root 904, and Root 902 to prove the two-sided
  one-rung conditional ratio at every fine configuration on every superset slice for both the
  center ball and every concentric outer shell group with unrestricted rough inner holes and
  rough exteriors.

## Domain of the theorems

AFMD1 holds for every compact topological group with its Haar probability measure on every
doubled 4D torus. AFMD2 through AFMD5 hold for every compact connected simple Lie group on
every doubled 4D torus under the chart and clean-collar radius conditions of Root 897.
GRADE AT ENTRY (2026-12-08, the desk; root 913).

WHAT IT BINDS. The lattice's one-rung objects: stepSetIntegral and stepSetCondExpect of
roots 902 and 894 on sets of fine links, the regional tree-gauge integral
regTreeGaugeIntegral and the glued exterior data regGlueOut of root 904, the chart event
regNonTreeChartEvent4D and density regStapledChartNegLogDensity of root 852, the annulus
potentials annulusInnerPot, annulusOuterPot, annulusExtConst and the layer couplings of
root 886, and root 897's collar conditions and constants.

WHAT IT PROVES.
(1) AFMD1 (regTreeGaugeIntegral_fourPoint_innerSide_of_measurable,
    integrable_stepSet_prod_of_measurable, stepSetIntegral_union_eq_of_measurable,
    stepSetIntegral_fourPoint_union_of_measurable,
    stepSetIntegral_fourPoint_of_subset_measurable). For BOUNDED MEASURABLE functions: the
    inner-side four-point step in the tree gauge (root 904's for continuous functions);
    Fubini for the one-rung integral over a disjoint union of two sets of fine links; the
    four-point ratio inequality passes from a set of fine links to their union with a
    disjoint set, and to every set that contains it.
(2) AFMD2 (regTwoBlockBuffer4D, disjoint_regTwoBlockBuffer4D, regBufferCleanEvent4D,
    measurableSet_regBufferCleanEvent4D, regBufferCleanCutoff4D, regBufferCleanLift4D,
    regBufferCleanCutoff4D_props, annulusHoleBlocks4D, annulusOuterTwoBuffer4D,
    disjoint_annulus_hole_outerBuffer4D, annulusInnerCollarEvent4D,
    annulusOuterCollarEvent4D, annulusInnerCollarCutoff4D, annulusOuterCollarCutoff4D,
    annulusInnerCollarLift4D, annulusOuterCollarLift4D,
    annulusInnerOuterCollarCutoff4D_props). THE BUFFER CUTOFF. For a region of blocks, the
    two-block buffer is the blocks within two of the region and outside it; the clean event
    is the set of its tree-gauge values for which root 897's two collar conditions hold at
    the reference exterior 1; it is measurable, and for a value in it the two conditions
    hold at EVERY exterior beyond (the conditions read fine links based within two blocks of
    the region). Its indicator and the lift to fine configurations: measurable, between 0
    and 1, invariant under the gauge turns inside the blocks, equal to the cutoff of the
    buffer values on a glued configuration. For a concentric annulus: the hole (the blocks
    inside the inner radius), the outer two-block buffer, and two cutoffs, one of the hole's
    values and one of the outer buffer's, with the same properties; the blocks more than two
    inside the inner radius and beyond the outer buffer are not constrained.
(3) AFMD3 (annulusInnerPot_congr_hole, annulusOuterPot_congr_outside,
    annulusExtConst_fourPoint_add_eq). At EVERY inner radius: the potential of the
    innermost shell reads the exterior only inside the hole; the potential of the outermost
    shell reads it only outside the annulus; the exterior constant has mixed difference
    zero between inner and outer exterior data.
(4) AFMD4 (annulusComponents_continuous,
    concentricBlockAnnulus_general_boxProbExpect_fading_and_ratio,
    concentricBlockAnnulus_chartEvent_fourPoint_mixed). Root 897's shell rule (the bounded
    form and the ratio form of the box means) on the annulus of n + 2 shells at every inner
    radius, for two exteriors with the collar conditions that agree inside the hole. And
    THE MIXED FOUR-POINT INEQUALITY: for four exteriors with the collar conditions, equal in
    pairs inside the hole and in pairs outside the annulus, the regional integrals of the
    chart indicator satisfy T(W11) T(W00) <= exp(2 Omega_n) T(W10) T(W01).
(5) AFMD5 (concentricBlockBall_buffered_stepSetCondExpect_two_sided,
    concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided). THE TWO-SIDED RATIO OF
    THE ONE-RUNG CONDITIONAL MEAN AT EVERY FINE CONFIGURATION, on every set of fine links
    that contains the group: for the ball with the two-block buffer cutoff and a pickup of
    the centre block; and for every annulus group, with the cutoff (chart indicator of the
    annulus) times (hole cutoff) times (outer buffer cutoff), for every bounded measurable
    F >= 0 invariant under the gauge turns inside the blocks whose value reads the hole's
    tree-gauge values only: with mu0 the ratio of the one-rung integrals of F chi and chi
    at a reference configuration, stepSetCondExpect (F chi) <= exp(2 Omega_n) mu0
    stepSetCondExpect chi and mu0 stepSetCondExpect chi <= exp(2 Omega_n)
    stepSetCondExpect (F chi).

HOW IT MEETS THE OTHER ROOTS. (2) is the cutoff (M3) of the proof line's 16.24, with the
set K of roots 907, 908 and 910 made the clean event of the two-block buffer. (3) and (4)
are (A1), (A2) and (MIX) of 16.21 and 16.22. (5) is the hypothesis form of root 891's
multiplicative rule (root 912's on a class of functions) for every group of shells; its
ball statement is root 908's with the canonical buffer. (1) holds the measurable Fubini
that the tower rule of the one-rung conditional means needs (16.29).

ITS STRENGTH. The constant is exp(2 Omega_n) with Omega_n = chainSlopeConst kappa l_c lam n
(sqrt(D(n+1)) 2 r_sf), of the order of beta r_sf sqrt(q^n) (16.27): the factor is near 1
when the number of shells is of the order of log beta, and its place is the weights of
rough groups. The statements do not say how large the conditional mean of a cutoff is.

THE DOMAIN OF ITS THEOREMS. (1): every compact group with its Haar measure, every doubled
4D torus, bounded measurable functions. (2) to (5): every compact connected simple Lie
group on its matrix carrier, every doubled 4D torus Nf = 2 Nc, every centre block, inner
radius and number n of shells, a_ker in (0, 1 / (10^17 d^2)], beta >= 0, the smallness
conditions of root 897 on r_sf, r_plaq, r_align; in (5) every set of fine links that
contains the non-tree links of the group and its hole, and a reference configuration at
which the cutoff's one-rung integral is positive.

THE CONTROL WORKS: the forged file claims that the one-rung integral of the constant 1
over all the links of a 4^4 lattice of SU(2) is at most 0; it is positive, and the claim
is rejected, LEAN_RC=1.

Every one of the thirty names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.SharpNonTreeCombesThomas4D

noncomputable section

private lemma dite_pos_afmd {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_afmd {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

private lemma plaquetteHolonomy4D_congr_four_afmd {H : Type*} [Group H]
    {Nf : Fin 4 → ℕ} {U₁ U₂ : Link4D Nf → H} (p : Plaquette4D Nf)
    (h1 : U₁ (p.1, p.2.1.1) = U₂ (p.1, p.2.1.1))
    (h2 : U₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = U₂ (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (h3 : U₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1) = U₂ (shiftSite4D p.1 p.2.1.2, p.2.1.1))
    (h4 : U₁ (p.1, p.2.1.2) = U₂ (p.1, p.2.1.2)) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  unfold plaquetteHolonomy4D; dsimp only
  rw [h1, h2, h3, h4]

private lemma continuous_frobNorm_afmd {d : ℕ} :
    Continuous (frobNorm : Matrix (Fin d) (Fin d) ℂ → ℝ) := by
  have heq : (frobNorm : Matrix (Fin d) (Fin d) ℂ → ℝ) =
      fun A ↦ Real.sqrt (frobInner A A) := rfl
  rw [heq]
  refine Real.continuous_sqrt.comp ?_
  unfold frobInner Matrix.trace Matrix.diag
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ ?_)
  have hmul_entry : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ (Aᴴ * A) i i) := by
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun k _ ↦ ?_
    have hki : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A k i) :=
      (continuous_apply i).comp (continuous_apply k)
    exact (continuous_star.comp hki).mul hki
  exact hmul_entry

/-! ## Section 1 (AFMD1). Bounded-measurable inner-side and superset enlargement -/

/-- **`AFMD1` (`regTreeGaugeIntegral_fourPoint_innerSide_of_measurable`).**
    Bounded-measurable counterpart of Root 904 (`ISS2`): from the mixed four-point inequality
    of a bounded measurable cutoff `χ` over `Λ_m`, for every bounded measurable `F ≥ 0` whose
    tree-gauge value reads only the inner region `Λ_i`, the four-point ratio inequality of
    `(F · χ, χ)` holds over `Λ_m ∪ Λ_i` at every two exterior data with the same constant `C`. -/
theorem regTreeGaugeIntegral_fourPoint_innerSide_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F χ : (Link4D Nf → G) → ℝ}
    (hF_m : Measurable F) (hχ_m : Measurable χ)
    {BF Bχ : ℝ} (hF_b : ∀ U, |F U| ≤ BF) (hχ_b : ∀ U, |χ U| ≤ Bχ)
    (hF0 : ∀ U : Link4D Nf → G, 0 ≤ F U)
    (hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Λ_m W_m' (regGlueOut hNf Λ_m Λ_i W_i W_o'))))
    (Vc : Link4D Nc → G) (C : ℝ)
    (hmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o') ≤
        C * (regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o)))
    (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W_o *
        regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W_o' ≤
      C * (regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W_o' *
        regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W_o) := by
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
    unfold nonTreeInHaar4D; infer_instance
  have hFχ_m : Measurable (fun U : Link4D Nf → G ↦ F U * χ U) := hF_m.mul hχ_m
  have hFχ_b : ∀ U : Link4D Nf → G, |F U * χ U| ≤ |BF| * |Bχ| := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hF_b U).trans (le_abs_self BF)) ((hχ_b U).trans (le_abs_self Bχ))
      (abs_nonneg _) (abs_nonneg _)
  let Fi : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ := fun W_i ↦
    F (extendTreeOne (patchNonTree hNf Λ_m (fun _ ↦ (1 : G))
      (regGlueOut hNf Λ_m Λ_i W_i W_o)))
  have hFi_apply : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) =
        Fi W_i := fun W_m W_i W ↦ hF_loc W_m (fun _ ↦ (1 : G)) W_i W W_o
  have hFi0 : ∀ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, 0 ≤ Fi W_i := fun W_i ↦ hF0 _
  let J : (NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) →
      (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ := fun W W_i ↦
    regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W)
  let JF : (NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) →
      (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ := fun W W_i ↦
    regTreeGaugeIntegral G hNf Λ_m s a β (fun U ↦ F U * χ U) Vc
      (regGlueOut hNf Λ_m Λ_i W_i W)
  have hJi : ∀ W, Integrable (J W) (nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun W ↦
    (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_m Λ_i hdisj hs a β hχ_m hχ_b Vc W).1
  have hJFi : ∀ W, Integrable (JF W) (nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun W ↦
    (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_m Λ_i hdisj hs a β hFχ_m hFχ_b Vc W).1
  have hT1 : ∀ W, regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W =
      ∫ W_i, J W W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun W ↦
    (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_m Λ_i hdisj hs a β hχ_m hχ_b Vc W).2
  have hTF : ∀ W, regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W =
      ∫ W_i, JF W W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun W ↦
    (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_m Λ_i hdisj hs a β hFχ_m hFχ_b Vc W).2
  have hJF_eq : ∀ W W_i, JF W W_i = Fi W_i * J W W_i := fun W W_i ↦ by
    dsimp only [JF, J]
    unfold regTreeGaugeIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W_m ↦ ?_)
    change _ * _ * (F (extendTreeOne (patchNonTree hNf Λ_m W_m
      (regGlueOut hNf Λ_m Λ_i W_i W))) * _) = Fi W_i * (_ * _ * _)
    rw [hFi_apply W_m W_i W]
    ring
  have hpt : ∀ z : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
      JF W_o z.1 * J W_o' z.2 ≤ C * (JF W_o' z.1 * J W_o z.2) := fun z ↦ by
    rw [hJF_eq W_o z.1, hJF_eq W_o' z.1]
    have h := mul_le_mul_of_nonneg_left (hmix z.1 z.2 W_o W_o') (hFi0 z.1)
    calc Fi z.1 * J W_o z.1 * J W_o' z.2 = Fi z.1 * (J W_o z.1 * J W_o' z.2) := by ring
      _ ≤ Fi z.1 * (C * (J W_o' z.1 * J W_o z.2)) := h
      _ = C * (Fi z.1 * J W_o' z.1 * J W_o z.2) := by ring
  have hL : (∫ W_i, JF W_o W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) *
      (∫ W_i, J W_o' W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) =
      ∫ z, JF W_o z.1 * J W_o' z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (MeasureTheory.integral_prod_mul (JF W_o) (J W_o')).symm
  have hR : (∫ W_i, JF W_o' W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) *
      (∫ W_i, J W_o W_i ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) =
      ∫ z, JF W_o' z.1 * J W_o z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (MeasureTheory.integral_prod_mul (JF W_o') (J W_o)).symm
  have hintL : Integrable (fun z : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦ JF W_o z.1 * J W_o' z.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (hJFi W_o).mul_prod (hJi W_o')
  have hintR : Integrable (fun z : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦ JF W_o' z.1 * J W_o z.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (hJFi W_o').mul_prod (hJi W_o)
  rw [hTF W_o, hT1 W_o', hTF W_o', hT1 W_o, hL, hR, ← integral_const_mul]
  exact integral_mono hintL (hintR.const_mul C) hpt

/-- **`AFMD1` (`integrable_stepSet_prod_of_measurable`).**
    For a bounded measurable `h` on `Link4D Nf → G`, the pullback of
    `stapledBlockKer · wilsonBoltzmann4D · h` to `(Subtype S_a → G) × (Subtype S_b → G)` is
    integrable under the product Haar probability measure. -/
theorem integrable_stepSet_prod_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b]
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hh_b : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    Integrable (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (patchLinks S_a p.1 (patchLinks S_b p.2 U)) Vc *
        wilsonBoltzmann4D s β (patchLinks S_a p.1 (patchLinks S_b p.2 U)) *
        h (patchLinks S_a p.1 (patchLinks S_b p.2 U)))
      ((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) := by
  have hin : Continuous (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      patchLinks S_b p.2 U) :=
    (continuous_patchLinks_pair G S_b).comp
      ((continuous_const : Continuous
        fun _ : (Subtype S_a → G) × (Subtype S_b → G) ↦ U).prodMk continuous_snd)
  have hout : Continuous (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      patchLinks S_a p.1 (patchLinks S_b p.2 U)) :=
    (continuous_patchLinks_pair G S_a).comp (hin.prodMk continuous_fst)
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U') :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hwp : Continuous (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (patchLinks S_a p.1 (patchLinks S_b p.2 U)) Vc *
        wilsonBoltzmann4D s β (patchLinks S_a p.1 (patchLinks S_b p.2 U))) :=
    hw.comp hout
  have hdom : Integrable (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (patchLinks S_a p.1 (patchLinks S_b p.2 U)) Vc *
        wilsonBoltzmann4D s β (patchLinks S_a p.1 (patchLinks S_b p.2 U))) * Bh)
      ((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
    (hwp.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmeas : Measurable (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (patchLinks S_a p.1 (patchLinks S_b p.2 U)) Vc *
        wilsonBoltzmann4D s β (patchLinks S_a p.1 (patchLinks S_b p.2 U)) *
        h (patchLinks S_a p.1 (patchLinks S_b p.2 U))) :=
    hwp.measurable.mul (hh_m.comp hout.measurable)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  have hwpos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (patchLinks S_a p.1 (patchLinks S_b p.2 U)) Vc *
      wilsonBoltzmann4D s β (patchLinks S_a p.1 (patchLinks S_b p.2 U)) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hwpos]
  exact mul_le_mul_of_nonneg_left (hh_b _) hwpos.le

/-- **`AFMD1` (`stepSetIntegral_union_eq_of_measurable`).**
    Fubini decomposition of `stepSetIntegral` over a disjoint union `S_a ∨ S_b` for any bounded
    measurable `h`. -/
theorem stepSetIntegral_union_eq_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b]
    (hdisj : ∀ e : Link4D Nf, S_a e → ¬ S_b e)
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hh_b : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    Integrable (fun u_b : Subtype S_b → G ↦
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a h Vc (patchLinks S_b u_b U))
      (Measure.pi fun _ : Subtype S_b ↦ probHaar G) ∧
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) h Vc U =
      ∫ u_b : Subtype S_b → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a h Vc (patchLinks S_b u_b U)
        ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) := by
  have hint := integrable_stepSet_prod_of_measurable G hs a β S_a S_b hh_m hh_b Vc U
  refine ⟨hint.integral_prod_right, ?_⟩
  let idx : Subtype S_a ⊕ Subtype S_b ≃ Subtype (fun e ↦ S_a e ∨ S_b e) :=
    unionLinkEquiv S_a S_b hdisj
  let Θ : ((Subtype S_a → G) × (Subtype S_b → G)) ≃ᵐ
      (Subtype (fun e ↦ S_a e ∨ S_b e) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Subtype S_a ⊕ Subtype S_b ↦ G)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ G) idx)
  have hΘ : MeasurePreserving Θ
      ((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G))
      (Measure.pi fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G) :=
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G) idx).comp
      (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Subtype S_a ⊕ Subtype S_b ↦ probHaar G))
  have hpatch : ∀ (u_a : Subtype S_a → G) (u_b : Subtype S_b → G),
      patchLinks (fun e ↦ S_a e ∨ S_b e) (Θ (u_a, u_b)) U =
        patchLinks S_a u_a (patchLinks S_b u_b U) := by
    intro u_a u_b
    funext e
    by_cases ha : S_a e
    · rw [patchLinks_of_pos (fun e ↦ S_a e ∨ S_b e) _ U (Or.inl ha),
        patchLinks_of_pos S_a u_a _ ha]
      change Equiv.piCongrLeft (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ G) idx
        ((Equiv.sumPiEquivProdPi (fun _ : Subtype S_a ⊕ Subtype S_b ↦ G)).symm (u_a, u_b))
        (idx (Sum.inl ⟨e, ha⟩)) = u_a ⟨e, ha⟩
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · by_cases hb : S_b e
      · rw [patchLinks_of_pos (fun e ↦ S_a e ∨ S_b e) _ U (Or.inr hb),
          patchLinks_of_neg S_a u_a _ ha, patchLinks_of_pos S_b u_b U hb]
        change Equiv.piCongrLeft (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ G) idx
          ((Equiv.sumPiEquivProdPi (fun _ : Subtype S_a ⊕ Subtype S_b ↦ G)).symm (u_a, u_b))
          (idx (Sum.inr ⟨e, hb⟩)) = u_b ⟨e, hb⟩
        rw [Equiv.piCongrLeft_apply_apply]
        rfl
      · rw [patchLinks_of_neg (fun e ↦ S_a e ∨ S_b e) _ U (fun h ↦ h.elim ha hb),
          patchLinks_of_neg S_a u_a _ ha, patchLinks_of_neg S_b u_b U hb]
  let g_wt : (Link4D Nf → G) → ℝ := fun U' ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * h U'
  unfold stepSetIntegral
  calc (∫ u : Subtype (fun e ↦ S_a e ∨ S_b e) → G,
        g_wt (patchLinks (fun e ↦ S_a e ∨ S_b e) u U)
        ∂(Measure.pi fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G))
      = ∫ p : (Subtype S_a → G) × (Subtype S_b → G),
          g_wt (patchLinks (fun e ↦ S_a e ∨ S_b e) (Θ p) U)
          ∂((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
            (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
        (hΘ.integral_comp' (fun u : Subtype (fun e ↦ S_a e ∨ S_b e) → G ↦
          g_wt (patchLinks (fun e ↦ S_a e ∨ S_b e) u U))).symm
    _ = ∫ p : (Subtype S_a → G) × (Subtype S_b → G),
          g_wt (patchLinks S_a p.1 (patchLinks S_b p.2 U))
          ∂((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
            (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        change g_wt (patchLinks (fun e ↦ S_a e ∨ S_b e) (Θ (p.1, p.2)) U) =
          g_wt (patchLinks S_a p.1 (patchLinks S_b p.2 U))
        rw [hpatch p.1 p.2]
    _ = ∫ u_b : Subtype S_b → G, ∫ u_a : Subtype S_a → G,
          g_wt (patchLinks S_a u_a (patchLinks S_b u_b U))
          ∂(Measure.pi fun _ : Subtype S_a ↦ probHaar G)
          ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) :=
        MeasureTheory.integral_prod_symm _ hint

/-- **`AFMD1` (`stepSetIntegral_fourPoint_union_of_measurable`).**
    Bounded-measurable counterpart of Root 902 (`FPR2`): if the four-point ratio inequality of
    `stepSetIntegral` holds over `S_a` for bounded measurable `f, g`, it holds over `S_a ∨ S_b`
    with the same constant `C`. -/
theorem stepSetIntegral_fourPoint_union_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b]
    (hdisj : ∀ e : Link4D Nf, S_a e → ¬ S_b e)
    {f g : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    {Bf Bg : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ U₁ U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₀ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₁))
    (U₁ U₀ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U₀ ≤
      C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U₁) := by
  let φ : (Link4D Nf → G) → (Subtype S_b → G) → ℝ := fun U u ↦
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc (patchLinks S_b u U)
  let γ : (Link4D Nf → G) → (Subtype S_b → G) → ℝ := fun U u ↦
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc (patchLinks S_b u U)
  have hφi : ∀ U, Integrable (φ U) (Measure.pi fun _ : Subtype S_b ↦ probHaar G) := fun U ↦
    (stepSetIntegral_union_eq_of_measurable G hs a β S_a S_b hdisj hf_m hf_b Vc U).1
  have hγi : ∀ U, Integrable (γ U) (Measure.pi fun _ : Subtype S_b ↦ probHaar G) := fun U ↦
    (stepSetIntegral_union_eq_of_measurable G hs a β S_a S_b hdisj hg_m hg_b Vc U).1
  have hF : ∀ U, stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U =
      ∫ u, φ U u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) := fun U ↦
    (stepSetIntegral_union_eq_of_measurable G hs a β S_a S_b hdisj hf_m hf_b Vc U).2
  have hG : ∀ U, stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U =
      ∫ u, γ U u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) := fun U ↦
    (stepSetIntegral_union_eq_of_measurable G hs a β S_a S_b hdisj hg_m hg_b Vc U).2
  have hpt : ∀ z : (Subtype S_b → G) × (Subtype S_b → G),
      φ U₁ z.1 * γ U₀ z.2 ≤ C * (γ U₁ z.1 * φ U₀ z.2) := fun z ↦ by
    have h := hfour (patchLinks S_b z.1 U₁) (patchLinks S_b z.2 U₀)
    dsimp only [φ, γ]
    linarith
  have hL : (∫ u, φ U₁ u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) *
      (∫ u, γ U₀ u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) =
      ∫ z, φ U₁ z.1 * γ U₀ z.2
        ∂((Measure.pi fun _ : Subtype S_b ↦ probHaar G).prod
          (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
    (MeasureTheory.integral_prod_mul (φ U₁) (γ U₀)).symm
  have hR : (∫ u, φ U₀ u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) *
      (∫ u, γ U₁ u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) =
      ∫ z, γ U₁ z.1 * φ U₀ z.2
        ∂((Measure.pi fun _ : Subtype S_b ↦ probHaar G).prod
          (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) := by
    rw [mul_comm]
    exact (MeasureTheory.integral_prod_mul (γ U₁) (φ U₀)).symm
  have hintL := (hφi U₁).mul_prod (hγi U₀)
  have hintR := (hγi U₁).mul_prod (hφi U₀)
  rw [hF U₁, hG U₀, hF U₀, hG U₁, hL, hR, ← integral_const_mul]
  exact integral_mono hintL (hintR.const_mul C) hpt

private lemma stepSetIntegral_congr_pred_afmd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S S' : Link4D Nf → Prop)
    [i₁ : DecidablePred S] [i₂ : DecidablePred S']
    (h : ∀ e : Link4D Nf, S e ↔ S' e)
    (f : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S' f Vc U := by
  have hS : S = S' := funext fun e ↦ propext (h e)
  subst hS
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

/-- **`AFMD1` (`stepSetIntegral_fourPoint_of_subset_measurable`).**
    Superset enlargement of the one-rung four-point inequality from `S_a` to any decidable
    superset `S` (`∀ e, S_a e → S e`) for bounded measurable `f, g`. -/
theorem stepSetIntegral_fourPoint_of_subset_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {f g : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    {Bf Bg : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ U₁ U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₀ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₁))
    (U₁ U₀ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀ ≤
      C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₁) := by
  let S_b : Link4D Nf → Prop := fun e ↦ S e ∧ ¬ S_a e
  have hiff : ∀ e : Link4D Nf, (S_a e ∨ S_b e) ↔ S e := fun e ↦
    ⟨fun h ↦ h.elim (hsub e) And.left,
     fun hS ↦ if ha : S_a e then Or.inl ha else Or.inr ⟨hS, ha⟩⟩
  have hu := stepSetIntegral_fourPoint_union_of_measurable G hs a β S_a S_b
    (fun _ ha hb ↦ hb.2 ha) hf_m hg_m hf_b hg_b Vc C hfour U₁ U₀
  rwa [stepSetIntegral_congr_pred_afmd G s a β _ S hiff f Vc U₁,
    stepSetIntegral_congr_pred_afmd G s a β _ S hiff g Vc U₀,
    stepSetIntegral_congr_pred_afmd G s a β _ S hiff f Vc U₀,
    stepSetIntegral_congr_pred_afmd G s a β _ S hiff g Vc U₁] at hu

/-! ## Section 2 (AFMD2). Two-block clean-collar buffer cutoffs for regions and annuli -/

/-- Two-block outer collar buffer `regCollarBlocks Nc 2 Λ \ Λ` around any coarse region `Λ`. -/
def regTwoBlockBuffer4D (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) : Finset (Site4D Nc) :=
  regCollarBlocks Nc 2 Λ \ Λ

/-- **`AFMD2` (`disjoint_regTwoBlockBuffer4D`).**
    `Λ` and `regTwoBlockBuffer4D Nc Λ` are disjoint. -/
theorem disjoint_regTwoBlockBuffer4D (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) :
    Disjoint Λ (regTwoBlockBuffer4D Nc Λ) :=
  Finset.disjoint_sdiff

/-- Closed measurable event on the two-block buffer `regTwoBlockBuffer4D Nc Λ` requiring
    Root 897's two collar conditions (`2 * r_plaq` on `regCollarBlocks Nc 1 Λ` and `2 * r_align`
    on `regActiveCoarseLinks Nc Λ`) at the reference exterior `fun _ ↦ 1` outside the buffer. -/
def regBufferCleanEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
    (r_plaq r_align : ℝ) :
    Set (NonTreeIn4D Nc Nf hNf (regTwoBlockBuffer4D Nc Λ) → G) :=
  { b |
    (∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf Λ W_bg_Λ
          (regGlueOut hNf Λ (regTwoBlockBuffer4D Nc Λ) b (fun _ ↦ 1)))) p).1.1 - 1) ≤
        2 * r_plaq) ∧
    (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg_Λ
            (regGlueOut hNf Λ (regTwoBlockBuffer4D Nc Λ) b (fun _ ↦ 1)))) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) }

private lemma continuous_condStepHol_afmd
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → H ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

private lemma continuous_fwdTransPath_afmd
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol_afmd _ _ _).mul (continuous_condStepHol_afmd _ _ _)).mul
    (continuous_condStepHol_afmd _ _ _)).mul (continuous_condStepHol_afmd _ _ _)

private lemma continuous_stapledPathHolonomy_afmd
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  have hl : Continuous fun U : Link4D Nf → H ↦
      U (blockSite4D ℓ.1 η, ℓ.2) * U (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2) :=
    (continuous_apply (blockSite4D ℓ.1 η, ℓ.2)).mul
      (continuous_apply (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
  exact ((continuous_fwdTransPath_afmd _ η σ).mul hl).mul
    (continuous_fwdTransPath_afmd _ η σ).inv

private lemma opensMeasurableSpace_nonTreeIn_afmd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    OpensMeasurableSpace (NonTreeIn4D Nc Nf hNf Λ → G) :=
  inferInstance

private lemma opensMeasurableSpace_linkField_afmd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] :
    OpensMeasurableSpace (Link4D Nf → G) :=
  inferInstance

private lemma measurableSet_collarFilter_afmd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    {Φ : Ξ → NonTreeLink4D Nc Nf → G} (hΦ : Continuous Φ)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ)
    (P_pl : Plaquette4D Nf → Prop) (P_lk : Link4D Nc → Prop) :
    MeasurableSet
      { ξ : Ξ |
        (∀ p : Plaquette4D Nf, P_pl p →
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L (Φ ξ)) p).1.1 - 1) ≤
            2 * r_plaq) ∧
        (∀ ℓ : Link4D Nc, P_lk ℓ →
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (Φ ξ)) ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) } := by
  have hbg_c : Continuous (fun ξ : Ξ ↦ nonTreeBgToGroupField L (Φ ξ)) := by
    refine continuous_pi fun e ↦ ?_
    unfold nonTreeBgToGroupField extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_afmd he]
      have hΦe : Continuous (fun ξ : Ξ ↦ Φ ξ ⟨e, he⟩) :=
        (continuous_apply (i := (⟨e, he⟩ : NonTreeLink4D Nc Nf))).comp hΦ
      exact (continuous_carrierOnto L).comp hΦe
    · simp_rw [dite_neg_afmd he]; exact continuous_const
  let H := carrierRange L
  have hval_c : Continuous (fun u : H ↦ u.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hm1 : MeasurableSet
      { ξ : Ξ | ∀ p : Plaquette4D Nf, P_pl p →
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L (Φ ξ)) p).1.1 - 1) ≤
          2 * r_plaq } := by
    have heq : { ξ : Ξ | ∀ p : Plaquette4D Nf, P_pl p →
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L (Φ ξ)) p).1.1 - 1) ≤
            2 * r_plaq } =
        ⋂ p : Plaquette4D Nf, ⋂ (_ : P_pl p),
          (fun ξ : Ξ ↦ frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (Φ ξ)) p).1.1 - 1)) ⁻¹' Set.Iic (2 * r_plaq) := by
      ext ξ
      change (∀ p : Plaquette4D Nf, P_pl p → _) ↔ _
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    rw [heq]
    refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hc : Continuous (fun ξ : Ξ ↦
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L (Φ ξ)) p).1.1 - 1)) :=
      continuous_frobNorm_afmd.comp
        ((hval_c.comp ((continuous_plaquetteHolonomy4D H p).comp hbg_c)).sub continuous_const)
    exact hc.measurable measurableSet_Iic
  have hm2 : MeasurableSet
      { ξ : Ξ | ∀ ℓ : Link4D Nc, P_lk ℓ →
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy
            (nonTreeBgToGroupField L (Φ ξ)) ℓ η σ)⁻¹ *
            carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align } := by
    have heq : { ξ : Ξ | ∀ ℓ : Link4D Nc, P_lk ℓ →
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (Φ ξ)) ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align } =
        ⋂ ℓ : Link4D Nc, ⋂ (_ : P_lk ℓ), ⋂ η : Fin 4 → Bool, ⋂ (_ : η ∈ faceOffsets4D ℓ.2),
          ⋂ σ : Equiv.Perm (Fin 4),
            (fun ξ : Ξ ↦ frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (Φ ξ)) ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ)).1.1) - 1)) ⁻¹' Set.Iic (2 * r_align) := by
      ext ξ
      change (∀ ℓ : Link4D Nc, P_lk ℓ → _) ↔ _
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    rw [heq]
    refine MeasurableSet.iInter fun ℓ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun η ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun σ ↦ ?_
    have hc : Continuous (fun ξ : Ξ ↦
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (Φ ξ)) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1)) :=
      continuous_frobNorm_afmd.comp
        ((hval_c.comp ((((continuous_stapledPathHolonomy_afmd ℓ η σ).comp hbg_c).inv).mul
          continuous_const)).sub continuous_const)
    exact hc.measurable measurableSet_Iic
  exact hm1.inter hm2

private lemma continuous_patchNonTree_comp_afmd {G : Type*} [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {Ξ : Type*} [TopologicalSpace Ξ]
    {f : Ξ → NonTreeIn4D Nc Nf hNf Λ → G} {g : Ξ → NonTreeOut4D Nc Nf hNf Λ → G}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun ξ : Ξ ↦ patchNonTree hNf Λ (f ξ) (g ξ)) :=
  (continuous_patchNonTree_pair G hNf Λ).comp (hf.prodMk hg)

private lemma continuous_regGlueOut_comp_afmd {G : Type*} [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    {Ξ : Type*} [TopologicalSpace Ξ]
    {f : Ξ → NonTreeIn4D Nc Nf hNf Λ_i → G}
    {g : Ξ → NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun ξ : Ξ ↦ regGlueOut hNf Λ_m Λ_i (f ξ) (g ξ)) :=
  (continuous_regGlueOut_pair G hNf Λ_m Λ_i).comp (hf.prodMk hg)

/-- **`AFMD2` (`measurableSet_regBufferCleanEvent4D`).**
    `regBufferCleanEvent4D` is measurable on the product Haar space of the two-block buffer. -/
theorem measurableSet_regBufferCleanEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
    (r_plaq r_align : ℝ) :
    MeasurableSet (regBufferCleanEvent4D L hNf Λ W_bg_Λ Vc r_plaq r_align) := by
  have : OpensMeasurableSpace (NonTreeIn4D Nc Nf hNf (regTwoBlockBuffer4D Nc Λ) → G) :=
    opensMeasurableSpace_nonTreeIn_afmd G hNf (regTwoBlockBuffer4D Nc Λ)
  have hΦ : Continuous (fun b : NonTreeIn4D Nc Nf hNf (regTwoBlockBuffer4D Nc Λ) → G ↦
      patchNonTree hNf Λ W_bg_Λ
        (regGlueOut hNf Λ (regTwoBlockBuffer4D Nc Λ) b (fun _ ↦ 1))) :=
    continuous_patchNonTree_comp_afmd hNf Λ continuous_const
      (continuous_regGlueOut_comp_afmd hNf Λ (regTwoBlockBuffer4D Nc Λ)
        continuous_id continuous_const)
  exact measurableSet_collarFilter_afmd L hNf hΦ Vc r_plaq r_align
    (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ)
    (fun ℓ ↦ ℓ ∈ regActiveCoarseLinks Nc Λ)

/-- `{0, 1}` measurable buffer cutoff on `NonTreeIn4D Nc Nf hNf (regTwoBlockBuffer4D Nc Λ) → G`. -/
def regBufferCleanCutoff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
    (r_plaq r_align : ℝ)
    (b : NonTreeIn4D Nc Nf hNf (regTwoBlockBuffer4D Nc Λ) → G) : ℝ :=
  (regBufferCleanEvent4D L hNf Λ W_bg_Λ Vc r_plaq r_align).indicator (fun _ ↦ (1 : ℝ)) b

/-- Intra-block-gauge-invariant fine-field lift of `regBufferCleanCutoff4D`. -/
def regBufferCleanLift4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
    (r_plaq r_align : ℝ) (U : Link4D Nf → G) : ℝ :=
  regBufferCleanCutoff4D L hNf Λ W_bg_Λ Vc r_plaq r_align
    (fun u ↦ treeGaugeFixedNonTree hNf U u.1)

private lemma plaquette_collar1_corners_mem_collar2_afmd
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {p : Plaquette4D Nf} (hp : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ) :
    fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ ∧
    fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ regCollarBlocks Nc 2 Λ ∧
    fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ regCollarBlocks Nc 2 Λ := by
  obtain ⟨_, z₁, hz₁, hd₁⟩ := Finset.mem_filter.mp hp
  have h0 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₁, hz₁, by omega⟩
  have hsh : ∀ α : Fin 4, fineBlock4D hNf (shiftSite4D p.1 α) ∈ regCollarBlocks Nc 2 Λ :=
    fun α ↦ by
      rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 α with heq | heq
      · rwa [heq]
      · rw [heq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₁, hz₁, ?_⟩
        have hs : siteInfDist (shiftSite4D (fineBlock4D hNf p.1) α) (fineBlock4D hNf p.1) ≤ 1 := by
          rw [siteInfDist_symm]; exact siteInfDist_shiftSite4D_le_one _ α
        exact (siteInfDist_triangle _ (fineBlock4D hNf p.1) z₁).trans (by omega)
  exact ⟨h0, hsh p.2.1.1, hsh p.2.1.2⟩

private lemma activeCoarseLink_ends_mem_collar2_afmd
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (Λ : Finset (Site4D Nc))
    {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ) :
    ℓ.1 ∈ regCollarBlocks Nc 2 Λ ∧ shiftSite4D ℓ.1 ℓ.2 ∈ regCollarBlocks Nc 2 Λ := by
  rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
  · refine ⟨subset_regCollarBlocks 2 Λ h1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.1, h1, ?_⟩⟩
    rw [siteInfDist_symm]
    exact (siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2).trans (by omega)
  · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftSite4D ℓ.1 ℓ.2, h2,
      (siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2).trans (by omega)⟩,
      subset_regCollarBlocks 2 Λ h2⟩

/-- **`AFMD2` (`regBufferCleanCutoff4D_props`).**
    Complete `(M3)` package for `regBufferCleanCutoff4D` and `regBufferCleanLift4D`:
    measurability, `[0, 1]` bounds, intra-block gauge invariance, buffer projection on glued
    configurations, and two-block finite-range collar enforcement at **every** exterior `W`
    whenever `0 < regBufferCleanCutoff4D ... b`. -/
theorem regBufferCleanCutoff4D_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (Vc : Link4D Nc → G)
    (r_plaq r_align : ℝ) :
    let Λ_buf := regTwoBlockBuffer4D Nc Λ
    let κ := regBufferCleanCutoff4D L hNf Λ W_bg_Λ Vc r_plaq r_align
    let κh := regBufferCleanLift4D L hNf Λ W_bg_Λ Vc r_plaq r_align
    Measurable κh ∧
    (∀ U, |κh U| ≤ 1) ∧
    (∀ b, 0 ≤ κ b) ∧
    (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, κh (gaugeTransform4D γ U) = κh U) ∧
    (∀ (W_B : NonTreeIn4D Nc Nf hNf Λ → G) (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (W : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G),
      κh (extendTreeOne (patchNonTree hNf Λ W_B (regGlueOut hNf Λ Λ_buf b W))) = κ b) ∧
    (∀ (b : NonTreeIn4D Nc Nf hNf Λ_buf → G), 0 < κ b →
      ∀ (W : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G),
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
            (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b W))) p).1.1 - 1) ≤
            2 * r_plaq) ∧
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
              (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b W))) ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align)) := by
  intro Λ_buf κ κh
  have : OpensMeasurableSpace (Link4D Nf → G) := opensMeasurableSpace_linkField_afmd G Nf
  have hE_m := measurableSet_regBufferCleanEvent4D L hNf Λ W_bg_Λ Vc r_plaq r_align
  have hproj_c : Continuous (fun U : Link4D Nf → G ↦
      fun u : NonTreeIn4D Nc Nf hNf Λ_buf ↦ treeGaugeFixedNonTree hNf U u.1) :=
    continuous_pi fun u ↦ (continuous_apply u.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hκ_m : Measurable κ := measurable_const.indicator hE_m
  have hκh_m : Measurable κh := hκ_m.comp hproj_c.measurable
  have hκ_b : ∀ b, |κ b| ≤ 1 := fun b ↦ by
    dsimp only [κ, regBufferCleanCutoff4D]
    by_cases hb : b ∈ regBufferCleanEvent4D L hNf Λ W_bg_Λ Vc r_plaq r_align
    · rw [Set.indicator_of_mem hb, abs_one]
    · rw [Set.indicator_of_notMem hb, abs_zero]; exact zero_le_one
  have hκ_nn : ∀ b, 0 ≤ κ b := fun b ↦ by
    dsimp only [κ, regBufferCleanCutoff4D]
    by_cases hb : b ∈ regBufferCleanEvent4D L hNf Λ W_bg_Λ Vc r_plaq r_align
    · rw [Set.indicator_of_mem hb]; exact zero_le_one
    · rw [Set.indicator_of_notMem hb]
  have hinv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, κh (gaugeTransform4D γ U) = κh U := fun γ hγ U ↦ by
    dsimp only [κh, regBufferCleanLift4D]
    congr 1; funext u
    exact congrFun ((treeGaugeFixedNonTree_props G hNf).2.1 γ hγ U) u.1
  have hglue_proj : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (W : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G),
      κh (extendTreeOne (patchNonTree hNf Λ W_B (regGlueOut hNf Λ Λ_buf b W))) = κ b :=
    fun W_B b W ↦ by
      dsimp only [κh, regBufferCleanLift4D]
      congr 1; funext u
      have hext := (treeGaugeFixedNonTree_props G hNf).2.2.1
        (patchNonTree hNf Λ W_B (regGlueOut hNf Λ Λ_buf b W))
      rw [congrFun hext u.1]
      have hnot_Λ : fineBlock4D hNf u.1.1.1 ∉ Λ := (Finset.mem_sdiff.mp u.2).2
      rw [patchNonTree_of_notMem hNf Λ W_B _ hnot_Λ,
        regGlueOut_of_mem hNf Λ Λ_buf b W ⟨u.1, hnot_Λ⟩ u.2]
  refine ⟨hκh_m, fun U ↦ hκ_b _, hκ_nn, hinv, hglue_proj, fun b hb_pos W ↦ ?_⟩
  have hb_mem : b ∈ regBufferCleanEvent4D L hNf Λ W_bg_Λ Vc r_plaq r_align := by
    by_contra hnot
    dsimp only [κ, regBufferCleanCutoff4D] at hb_pos
    rw [Set.indicator_of_notMem hnot] at hb_pos
    exact lt_irrefl 0 hb_pos
  have hcol2_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b W)) e =
        nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b (fun _ ↦ 1))) e := fun e he2 ↦ by
    unfold nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only
      congr 1
      by_cases hΛ : fineBlock4D hNf e.1 ∈ Λ
      · rw [patchNonTree_of_mem hNf Λ W_bg_Λ _ hΛ, patchNonTree_of_mem hNf Λ W_bg_Λ _ hΛ]
      · have hbuf : fineBlock4D hNf e.1 ∈ Λ_buf := Finset.mem_sdiff.mpr ⟨he2, hΛ⟩
        rw [patchNonTree_of_notMem hNf Λ W_bg_Λ _ hΛ, patchNonTree_of_notMem hNf Λ W_bg_Λ _ hΛ,
          regGlueOut_of_mem hNf Λ Λ_buf b W ⟨⟨e, hnt⟩, hΛ⟩ hbuf,
          regGlueOut_of_mem hNf Λ Λ_buf b (fun _ ↦ 1) ⟨⟨e, hnt⟩, hΛ⟩ hbuf]
    · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
  refine ⟨fun p hp ↦ ?_, fun ℓ hℓ η hη σ ↦ ?_⟩
  · obtain ⟨hc0, hc1, hc2⟩ := plaquette_collar1_corners_mem_collar2_afmd hNf Λ hp
    have hpl_eq : plaquetteHolonomy4D (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b W))) p =
        plaquetteHolonomy4D (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b (fun _ ↦ 1)))) p := by
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hcol2_eq (p.1, p.2.1.1) hc0, hcol2_eq (shiftSite4D p.1 p.2.1.1, p.2.1.2) hc1,
        hcol2_eq (shiftSite4D p.1 p.2.1.2, p.2.1.1) hc2, hcol2_eq (p.1, p.2.1.2) hc0]
    rw [hpl_eq]
    exact hb_mem.1 p hp
  · obtain ⟨he1, he2⟩ := activeCoarseLink_ends_mem_collar2_afmd Λ hℓ
    have hst_eq : stapledPathHolonomy (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b W))) ℓ η σ =
        stapledPathHolonomy (nonTreeBgToGroupField L
          (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b (fun _ ↦ 1)))) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ
        (fun ef hef ↦ hcol2_eq ef (hef.elim (fun h ↦ h ▸ he1) (fun h ↦ h ▸ he2))) hη σ
    rw [hst_eq]
    exact hb_mem.2 ℓ hℓ η hη σ

/-- All coarse blocks inside the inner hole `{ z | siteInfDist z₀ z < r_in }` of an annulus. -/
def annulusHoleBlocks4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in : ℕ) : Finset (Site4D Nc) :=
  Finset.univ.filter fun z ↦ siteInfDist z₀ z < r_in

/-- Outer two-block buffer `{ z ∈ regTwoBlockBuffer4D Γ | r_in + m < siteInfDist z₀ z }` around
    `Γ = concentricBlockAnnulus4D z₀ r_in m`. -/
def annulusOuterTwoBuffer4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in m : ℕ) : Finset (Site4D Nc) :=
  (regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ r_in m)).filter
    fun z ↦ r_in + m < siteInfDist z₀ z

/-- **`AFMD2` (`disjoint_annulus_hole_outerBuffer4D`).**
    Pairwise disjointness of `Γ = concentricBlockAnnulus4D z₀ r_in m`,
    `annulusHoleBlocks4D z₀ r_in`, and `annulusOuterTwoBuffer4D z₀ r_in m`. -/
theorem disjoint_annulus_hole_outerBuffer4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in m : ℕ) :
    let Γ := concentricBlockAnnulus4D z₀ r_in m
    Disjoint Γ (annulusHoleBlocks4D z₀ r_in) ∧
    Disjoint (Γ ∪ annulusHoleBlocks4D z₀ r_in) (annulusOuterTwoBuffer4D z₀ r_in m) := by
  intro Γ
  constructor
  · refine Finset.disjoint_left.mpr fun z hzΓ hzh ↦ ?_
    have h1 := (Finset.mem_filter.mp hzΓ).2.1
    have h2 := (Finset.mem_filter.mp hzh).2
    omega
  · refine Finset.disjoint_left.mpr fun z hzu hzo ↦ ?_
    have hgt := (Finset.mem_filter.mp hzo).2
    rcases Finset.mem_union.mp hzu with hzΓ | hzh
    · have hle := (Finset.mem_filter.mp hzΓ).2.2
      omega
    · have hlt := (Finset.mem_filter.mp hzh).2
      omega

/-- Inner collar clean event on `NonTreeIn4D ... (annulusHoleBlocks4D z₀ r_in) → G`: checks only
    collar plaquettes and active coarse links of `Γ` with `minShellDist < r_in` (which read only
    `r_in ≤ siteInfDist z₀ + 2`, leaving `{ siteInfDist z₀ + 2 < r_in }` unconstrained). -/
def annulusInnerCollarEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ) :
    Set (NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G) :=
  let Γ := concentricBlockAnnulus4D z₀ r_in m
  let Λ_i := annulusHoleBlocks4D z₀ r_in
  { W_i |
    (∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ ∧ plaquetteMinShellDist hNf z₀ p < r_in →
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1)))) p).1.1 - 1) ≤
        2 * r_plaq) ∧
    (∀ ℓ : Link4D Nc,
      ℓ ∈ regActiveCoarseLinks Nc Γ ∧ coarseLinkMinShellDist z₀ ℓ < r_in →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
          (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1)))) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) }

/-- Outer collar clean event on `NonTreeIn4D ... (annulusOuterTwoBuffer4D z₀ r_in m) → G`: checks
    only collar plaquettes and active coarse links of `Γ` with `r_in ≤ minShellDist`. -/
def annulusOuterCollarEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ) :
    Set (NonTreeIn4D Nc Nf hNf (annulusOuterTwoBuffer4D z₀ r_in m) → G) :=
  let Γ := concentricBlockAnnulus4D z₀ r_in m
  let Λ_i := annulusHoleBlocks4D z₀ r_in
  let Γ_bo := annulusOuterTwoBuffer4D z₀ r_in m
  { b_out |
    (∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ ∧ r_in ≤ plaquetteMinShellDist hNf z₀ p →
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf Γ W_bg_Γ
          (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
            (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1))))) p).1.1 - 1) ≤
        2 * r_plaq) ∧
    (∀ ℓ : Link4D Nc,
      ℓ ∈ regActiveCoarseLinks Nc Γ ∧ r_in ≤ coarseLinkMinShellDist z₀ ℓ →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
          (patchNonTree hNf Γ W_bg_Γ
            (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
              (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1))))) ℓ η σ)⁻¹ *
          carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) }

/-- `{0, 1}` measurable inner collar cutoff on
    `NonTreeIn4D ... (annulusHoleBlocks4D z₀ r_in) → G`. -/
def annulusInnerCollarCutoff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ)
    (W_i : NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G) : ℝ :=
  (annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align).indicator
    (fun _ ↦ (1 : ℝ)) W_i

/-- `{0, 1}` measurable outer collar cutoff on
    `NonTreeIn4D ... (annulusOuterTwoBuffer4D ...) → G`. -/
def annulusOuterCollarCutoff4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ)
    (b_out : NonTreeIn4D Nc Nf hNf (annulusOuterTwoBuffer4D z₀ r_in m) → G) : ℝ :=
  (annulusOuterCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align).indicator
    (fun _ ↦ (1 : ℝ)) b_out

/-- Intra-block-gauge-invariant fine-field lift of `annulusInnerCollarCutoff4D`. -/
def annulusInnerCollarLift4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ) (U : Link4D Nf → G) : ℝ :=
  annulusInnerCollarCutoff4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    (fun u ↦ treeGaugeFixedNonTree hNf U u.1)

/-- Intra-block-gauge-invariant fine-field lift of `annulusOuterCollarCutoff4D`. -/
def annulusOuterCollarLift4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ) (U : Link4D Nf → G) : ℝ :=
  annulusOuterCollarCutoff4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    (fun u ↦ treeGaugeFixedNonTree hNf U u.1)

/-- **`AFMD2` (`annulusInnerOuterCollarCutoff4D_props`).**
    Factorized inner/outer two-block collar cutoff package on
    `Γ = concentricBlockAnnulus4D z₀ r_in m`: whenever `0 < κ_in W_i` and `0 < κ_out b_out`, the
    doubly glued exterior `regGlueOut hNf Γ Λ_i W_i (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out W_far)`
    satisfies **both** Root-897 collar bounds at every far exterior `W_far`, while `κ_in` depends
    only on links in `r_in ≤ siteInfDist z₀ + 2` (leaving `{ siteInfDist z₀ + 2 < r_in }`
    completely unconstrained). -/
theorem annulusInnerOuterCollarCutoff4D_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (Vc : Link4D Nc → G) (r_plaq r_align : ℝ) :
    let Γ := concentricBlockAnnulus4D z₀ r_in m
    let Λ_i := annulusHoleBlocks4D z₀ r_in
    let Γ_bo := annulusOuterTwoBuffer4D z₀ r_in m
    let κ_in := annulusInnerCollarCutoff4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    let κ_out := annulusOuterCollarCutoff4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    let κh_in := annulusInnerCollarLift4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    let κh_out := annulusOuterCollarLift4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    Measurable κh_in ∧ Measurable κh_out ∧
    (∀ U, |κh_in U| ≤ 1) ∧ (∀ U, |κh_out U| ≤ 1) ∧
    (∀ W_i, 0 ≤ κ_in W_i) ∧ (∀ b_out, 0 ≤ κ_out b_out) ∧
    (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U, κh_in (gaugeTransform4D γ U) = κh_in U ∧
        κh_out (gaugeTransform4D γ U) = κh_out U) ∧
    (∀ (W_Γ : NonTreeIn4D Nc Nf hNf Γ → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (b_out : NonTreeIn4D Nc Nf hNf Γ_bo → G)
      (W_far : NonTreeOut4D Nc Nf hNf ((Γ ∪ Λ_i) ∪ Γ_bo) → G),
      let U_gl := extendTreeOne (patchNonTree hNf Γ W_Γ
        (regGlueOut hNf Γ Λ_i W_i (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out W_far)))
      κh_in U_gl = κ_in W_i ∧ κh_out U_gl = κ_out b_out) ∧
    (∀ {W_i₁ W_i₂ : NonTreeIn4D Nc Nf hNf Λ_i → G},
      (∀ u : NonTreeIn4D Nc Nf hNf Λ_i, r_in ≤ siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + 2 →
        W_i₁ u = W_i₂ u) →
      κ_in W_i₁ = κ_in W_i₂) ∧
    (∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (b_out : NonTreeIn4D Nc Nf hNf Γ_bo → G)
      (W_far : NonTreeOut4D Nc Nf hNf ((Γ ∪ Λ_i) ∪ Γ_bo) → G),
      0 < κ_in W_i → 0 < κ_out b_out →
      let W_tot := regGlueOut hNf Γ Λ_i W_i (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out W_far)
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot)) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      (∀ ℓ ∈ regActiveCoarseLinks Nc Γ,
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot)) ℓ η σ)⁻¹ *
            carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align)) := by
  intro Γ Λ_i Γ_bo κ_in κ_out κh_in κh_out
  have : OpensMeasurableSpace (NonTreeIn4D Nc Nf hNf Λ_i → G) :=
    opensMeasurableSpace_nonTreeIn_afmd G hNf Λ_i
  have : OpensMeasurableSpace (NonTreeIn4D Nc Nf hNf Γ_bo → G) :=
    opensMeasurableSpace_nonTreeIn_afmd G hNf Γ_bo
  have : OpensMeasurableSpace (Link4D Nf → G) := opensMeasurableSpace_linkField_afmd G Nf
  obtain ⟨hdisj_Γi, hdisj_uo⟩ := disjoint_annulus_hole_outerBuffer4D z₀ r_in m
  have hΦ_in : Continuous (fun W_i : NonTreeIn4D Nc Nf hNf Λ_i → G ↦
      patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1))) :=
    continuous_patchNonTree_comp_afmd hNf Γ continuous_const
      (continuous_regGlueOut_comp_afmd hNf Γ Λ_i continuous_id continuous_const)
  have hΦ_out : Continuous (fun b_out : NonTreeIn4D Nc Nf hNf Γ_bo → G ↦
      patchNonTree hNf Γ W_bg_Γ
        (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
          (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1)))) :=
    continuous_patchNonTree_comp_afmd hNf Γ continuous_const
      (continuous_regGlueOut_comp_afmd hNf Γ Λ_i continuous_const
        (continuous_regGlueOut_comp_afmd hNf (Γ ∪ Λ_i) Γ_bo continuous_id continuous_const))
  have hEin_m :
      MeasurableSet (annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align) :=
    measurableSet_collarFilter_afmd L hNf hΦ_in Vc r_plaq r_align
      (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ ∧ plaquetteMinShellDist hNf z₀ p < r_in)
      (fun ℓ ↦ ℓ ∈ regActiveCoarseLinks Nc Γ ∧ coarseLinkMinShellDist z₀ ℓ < r_in)
  have hEout_m :
      MeasurableSet (annulusOuterCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align) :=
    measurableSet_collarFilter_afmd L hNf hΦ_out Vc r_plaq r_align
      (fun p ↦ fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ ∧ r_in ≤ plaquetteMinShellDist hNf z₀ p)
      (fun ℓ ↦ ℓ ∈ regActiveCoarseLinks Nc Γ ∧ r_in ≤ coarseLinkMinShellDist z₀ ℓ)
  have hpin_c : Continuous (fun U : Link4D Nf → G ↦
      fun u : NonTreeIn4D Nc Nf hNf Λ_i ↦ treeGaugeFixedNonTree hNf U u.1) :=
    continuous_pi fun u ↦ (continuous_apply u.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hpout_c : Continuous (fun U : Link4D Nf → G ↦
      fun u : NonTreeIn4D Nc Nf hNf Γ_bo ↦ treeGaugeFixedNonTree hNf U u.1) :=
    continuous_pi fun u ↦ (continuous_apply u.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hκin_m : Measurable κh_in := (measurable_const.indicator hEin_m).comp hpin_c.measurable
  have hκout_m : Measurable κh_out := (measurable_const.indicator hEout_m).comp hpout_c.measurable
  have hκin_b : ∀ W_i, |κ_in W_i| ≤ 1 := fun W_i ↦ by
    dsimp only [κ_in, annulusInnerCollarCutoff4D]
    by_cases h : W_i ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  have hκout_b : ∀ b_out, |κ_out b_out| ≤ 1 := fun b_out ↦ by
    dsimp only [κ_out, annulusOuterCollarCutoff4D]
    by_cases h : b_out ∈ annulusOuterCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  have hκin_nn : ∀ W_i, 0 ≤ κ_in W_i := fun W_i ↦ by
    dsimp only [κ_in, annulusInnerCollarCutoff4D]
    by_cases h : W_i ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  have hκout_nn : ∀ b_out, 0 ≤ κ_out b_out := fun b_out ↦ by
    dsimp only [κ_out, annulusOuterCollarCutoff4D]
    by_cases h : b_out ∈ annulusOuterCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  have hinv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U, κh_in (gaugeTransform4D γ U) = κh_in U ∧
        κh_out (gaugeTransform4D γ U) = κh_out U := fun γ hγ U ↦ by
    have htg := (treeGaugeFixedNonTree_props G hNf).2.1 γ hγ U
    exact ⟨by dsimp only [κh_in, annulusInnerCollarLift4D]; congr 1; funext u; rw [htg],
           by dsimp only [κh_out, annulusOuterCollarLift4D]; congr 1; funext u; rw [htg]⟩
  have hgl : ∀ (W_Γ : NonTreeIn4D Nc Nf hNf Γ → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (b_out : NonTreeIn4D Nc Nf hNf Γ_bo → G)
      (W_far : NonTreeOut4D Nc Nf hNf ((Γ ∪ Λ_i) ∪ Γ_bo) → G),
      let U_gl := extendTreeOne (patchNonTree hNf Γ W_Γ
        (regGlueOut hNf Γ Λ_i W_i (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out W_far)))
      κh_in U_gl = κ_in W_i ∧ κh_out U_gl = κ_out b_out := fun W_Γ W_i b_out W_far ↦ by
    have hext := (treeGaugeFixedNonTree_props G hNf).2.2.1
      (patchNonTree hNf Γ W_Γ
        (regGlueOut hNf Γ Λ_i W_i (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out W_far)))
    constructor
    · dsimp only [κh_in, annulusInnerCollarLift4D]
      congr 1; funext u
      rw [congrFun hext u.1]
      have hnot_Γ : fineBlock4D hNf u.1.1.1 ∉ Γ := Finset.disjoint_right.mp hdisj_Γi u.2
      rw [patchNonTree_of_notMem hNf Γ W_Γ _ hnot_Γ,
        regGlueOut_of_mem hNf Γ Λ_i W_i _ ⟨u.1, hnot_Γ⟩ u.2]
    · dsimp only [κh_out, annulusOuterCollarLift4D]
      congr 1; funext u
      rw [congrFun hext u.1]
      have hnot_u : fineBlock4D hNf u.1.1.1 ∉ Γ ∪ Λ_i := Finset.disjoint_right.mp hdisj_uo u.2
      have hnot_Γ : fineBlock4D hNf u.1.1.1 ∉ Γ := fun h ↦ hnot_u (Finset.mem_union_left _ h)
      have hnot_i : fineBlock4D hNf u.1.1.1 ∉ Λ_i := fun h ↦ hnot_u (Finset.mem_union_right _ h)
      rw [patchNonTree_of_notMem hNf Γ W_Γ _ hnot_Γ,
        regGlueOut_of_notMem hNf Γ Λ_i W_i _ ⟨u.1, hnot_Γ⟩ hnot_i,
        regGlueOut_of_mem hNf (Γ ∪ Λ_i) Γ_bo b_out W_far ⟨u.1, hnot_u⟩ u.2]
  have hcol2_dist : ∀ z ∈ regCollarBlocks Nc 2 Γ, r_in ≤ siteInfDist z₀ z + 2 := fun z hz ↦ by
    obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hz
    have h1 := (Finset.mem_filter.mp hw).2.1
    have htri := siteInfDist_triangle z₀ z w
    omega
  have hloc_in : ∀ {W_i₁ W_i₂ : NonTreeIn4D Nc Nf hNf Λ_i → G},
      (∀ u : NonTreeIn4D Nc Nf hNf Λ_i, r_in ≤ siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + 2 →
        W_i₁ u = W_i₂ u) →
      κ_in W_i₁ = κ_in W_i₂ := fun {W_i₁ W_i₂} hagree ↦ by
    have hfield_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Γ →
        nonTreeBgToGroupField L
            (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i₁ (fun _ ↦ 1))) e =
          nonTreeBgToGroupField L
            (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i₂ (fun _ ↦ 1))) e := fun e he2 ↦ by
      unfold nonTreeBgToGroupField extendTreeOne
      by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
        by_cases hΓ : fineBlock4D hNf e.1 ∈ Γ
        · rw [patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ]
        · by_cases hi : fineBlock4D hNf e.1 ∈ Λ_i
          · rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_notMem hNf Γ W_bg_Γ _ hΓ,
              regGlueOut_of_mem hNf Γ Λ_i W_i₁ _ ⟨⟨e, hnt⟩, hΓ⟩ hi,
              regGlueOut_of_mem hNf Γ Λ_i W_i₂ _ ⟨⟨e, hnt⟩, hΓ⟩ hi]
            exact hagree ⟨⟨e, hnt⟩, hi⟩ (hcol2_dist _ he2)
          · rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_notMem hNf Γ W_bg_Γ _ hΓ,
              regGlueOut_of_notMem hNf Γ Λ_i W_i₁ _ ⟨⟨e, hnt⟩, hΓ⟩ hi,
              regGlueOut_of_notMem hNf Γ Λ_i W_i₂ _ ⟨⟨e, hnt⟩, hΓ⟩ hi]
      · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
    have hmem_iff : W_i₁ ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align ↔
        W_i₂ ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align := by
      have hsym : ∀ {A B : NonTreeIn4D Nc Nf hNf Λ_i → G},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Γ →
            nonTreeBgToGroupField L
                (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i A (fun _ ↦ 1))) e =
              nonTreeBgToGroupField L
                (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i B (fun _ ↦ 1))) e) →
          A ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align →
          B ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align :=
        fun {A B} hfe hA ↦
          ⟨fun p hp ↦ by
            obtain ⟨hc0, hc1, hc2⟩ := plaquette_collar1_corners_mem_collar2_afmd hNf Γ hp.1
            have hp_eq : plaquetteHolonomy4D (nonTreeBgToGroupField L
                  (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i B (fun _ ↦ 1)))) p =
                plaquetteHolonomy4D (nonTreeBgToGroupField L
                  (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i A (fun _ ↦ 1)))) p :=
              plaquetteHolonomy4D_congr_four_afmd p
                (hfe _ hc0).symm (hfe _ hc1).symm (hfe _ hc2).symm (hfe _ hc0).symm
            rw [hp_eq]; exact hA.1 p hp,
           fun ℓ hℓ η hη σ ↦ by
            obtain ⟨he1, he2⟩ := activeCoarseLink_ends_mem_collar2_afmd Γ hℓ.1
            have hs_eq : stapledPathHolonomy (nonTreeBgToGroupField L
                  (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i B (fun _ ↦ 1)))) ℓ η σ =
                stapledPathHolonomy (nonTreeBgToGroupField L
                  (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i A (fun _ ↦ 1)))) ℓ η σ :=
              stapledPathHolonomy_congr_pair hNf ℓ
                (fun ef hef ↦ (hfe ef (hef.elim (fun h ↦ h ▸ he1) (fun h ↦ h ▸ he2))).symm) hη σ
            rw [hs_eq]; exact hA.2 ℓ hℓ η hη σ⟩
      exact ⟨hsym hfield_eq, hsym fun e he ↦ (hfield_eq e he).symm⟩
    dsimp only [κ_in, annulusInnerCollarCutoff4D]
    by_cases h1 : W_i₁ ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem_iff.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem_iff.mpr h2))]
  refine ⟨hκin_m, hκout_m, fun _ ↦ hκin_b _, fun _ ↦ hκout_b _, hκin_nn, hκout_nn,
    hinv, hgl, hloc_in, fun W_i b_out W_far hpos_i hpos_o ↦ ?_⟩
  intro W_tot
  have hmem_i : W_i ∈ annulusInnerCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align := by
    by_contra hnot
    dsimp only [κ_in, annulusInnerCollarCutoff4D] at hpos_i
    rw [Set.indicator_of_notMem hnot] at hpos_i
    exact lt_irrefl 0 hpos_i
  have hmem_o : b_out ∈ annulusOuterCollarEvent4D L hNf z₀ r_in m W_bg_Γ Vc r_plaq r_align := by
    by_contra hnot
    dsimp only [κ_out, annulusOuterCollarCutoff4D] at hpos_o
    rw [Set.indicator_of_notMem hnot] at hpos_o
    exact lt_irrefl 0 hpos_o
  have hle_rin_eq : ∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_in →
      nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot) e =
        nonTreeBgToGroupField L
          (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1))) e := fun e hd ↦ by
    unfold nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
      by_cases hlt : siteInfDist z₀ (fineBlock4D hNf e.1) < r_in
      · have hi : fineBlock4D hNf e.1 ∈ Λ_i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hnot_Γ : fineBlock4D hNf e.1 ∉ Γ := Finset.disjoint_right.mp hdisj_Γi hi
        dsimp only [W_tot]
        rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot_Γ,
          patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot_Γ,
          regGlueOut_of_mem hNf Γ Λ_i W_i _ ⟨⟨e, hnt⟩, hnot_Γ⟩ hi,
          regGlueOut_of_mem hNf Γ Λ_i W_i _ ⟨⟨e, hnt⟩, hnot_Γ⟩ hi]
      · have heq_r : siteInfDist z₀ (fineBlock4D hNf e.1) = r_in := by omega
        have hΓ : fineBlock4D hNf e.1 ∈ Γ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        rw [patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ]
    · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
  have hge_rin_eq : ∀ e : Link4D Nf,
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Γ →
      r_in ≤ siteInfDist z₀ (fineBlock4D hNf e.1) →
      nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot) e =
        nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ
          (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
            (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1)))) e := fun e he2 hd ↦ by
    unfold nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
      by_cases hΓ : fineBlock4D hNf e.1 ∈ Γ
      · rw [patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ]
      · have hgt : r_in + m < siteInfDist z₀ (fineBlock4D hNf e.1) := by
          by_contra hle
          exact hΓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, by omega⟩)
        have hnot_i : fineBlock4D hNf e.1 ∉ Λ_i := fun hi ↦ by
          have h1 := (Finset.mem_filter.mp hi).2; omega
        have hnot_u : fineBlock4D hNf e.1 ∉ Γ ∪ Λ_i :=
          fun hu ↦ (Finset.mem_union.mp hu).elim hΓ hnot_i
        have hbo : fineBlock4D hNf e.1 ∈ Γ_bo :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he2, hΓ⟩, hgt⟩
        dsimp only [W_tot]
        rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_notMem hNf Γ W_bg_Γ _ hΓ,
          regGlueOut_of_notMem hNf Γ Λ_i W_i _ ⟨⟨e, hnt⟩, hΓ⟩ hnot_i,
          regGlueOut_of_notMem hNf Γ Λ_i (fun _ ↦ 1) _ ⟨⟨e, hnt⟩, hΓ⟩ hnot_i,
          regGlueOut_of_mem hNf (Γ ∪ Λ_i) Γ_bo b_out W_far ⟨⟨e, hnt⟩, hnot_u⟩ hbo,
          regGlueOut_of_mem hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1) ⟨⟨e, hnt⟩, hnot_u⟩ hbo]
    · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
  refine ⟨fun p hp ↦ ?_, fun ℓ hℓ η hη σ ↦ ?_⟩
  · rcases lt_or_ge (plaquetteMinShellDist hNf z₀ p) r_in with hlt | hge
    · have hmx : plaquetteMaxShellDist hNf z₀ p ≤ r_in := by
        have h1 := (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2; omega
      have d0 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d1 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d2 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have hp_eq : plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot)) p =
          plaquetteHolonomy4D (nonTreeBgToGroupField L
            (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1)))) p :=
        plaquetteHolonomy4D_congr_four_afmd p
          (hle_rin_eq _ d0) (hle_rin_eq _ d1) (hle_rin_eq _ d2) (hle_rin_eq _ d0)
      rw [hp_eq]; exact hmem_i.1 p ⟨hp, hlt⟩
    · obtain ⟨hc0, hc1, hc2⟩ := plaquette_collar1_corners_mem_collar2_afmd hNf Γ hp
      have d0 : r_in ≤ siteInfDist z₀ (fineBlock4D hNf p.1) := by
        unfold plaquetteMinShellDist at hge; omega
      have d1 : r_in ≤ siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) := by
        unfold plaquetteMinShellDist at hge; omega
      have d2 : r_in ≤ siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) := by
        unfold plaquetteMinShellDist at hge; omega
      have hp_eq : plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot)) p =
          plaquetteHolonomy4D (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ
            (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
              (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1))))) p :=
        plaquetteHolonomy4D_congr_four_afmd p
          (hge_rin_eq _ hc0 d0) (hge_rin_eq _ hc1 d1) (hge_rin_eq _ hc2 d2) (hge_rin_eq _ hc0 d0)
      rw [hp_eq]; exact hmem_o.1 p ⟨hp, hge⟩
  · rcases lt_or_ge (coarseLinkMinShellDist z₀ ℓ) r_in with hlt | hge
    · have hmx : coarseLinkMaxShellDist z₀ ℓ ≤ r_in := by
        have h1 := (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2; omega
      have hs_eq : stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot)) ℓ η σ =
          stapledPathHolonomy (nonTreeBgToGroupField L
            (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i (fun _ ↦ 1)))) ℓ η σ :=
        stapledPathHolonomy_congr_pair hNf ℓ (fun ef hef ↦ hle_rin_eq ef (by
          unfold coarseLinkMaxShellDist at hmx
          rcases hef with h1 | h2
          · rw [h1]; omega
          · rw [h2]; omega)) hη σ
      rw [hs_eq]; exact hmem_i.2 ℓ ⟨hℓ, hlt⟩ η hη σ
    · obtain ⟨he1, he2⟩ := activeCoarseLink_ends_mem_collar2_afmd Γ hℓ
      have hs_eq : stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_tot)) ℓ η σ =
          stapledPathHolonomy (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ
            (regGlueOut hNf Γ Λ_i (fun _ ↦ 1)
              (regGlueOut hNf (Γ ∪ Λ_i) Γ_bo b_out (fun _ ↦ 1))))) ℓ η σ :=
        stapledPathHolonomy_congr_pair hNf ℓ (fun ef hef ↦ hge_rin_eq ef
          (hef.elim (fun h ↦ h ▸ he1) (fun h ↦ h ▸ he2))
          (by
            unfold coarseLinkMinShellDist at hge
            rcases hef with h1 | h2
            · rw [h1]; omega
            · rw [h2]; omega)) hη σ
      rw [hs_eq]; exact hmem_o.2 ℓ ⟨hℓ, hge⟩ η hη σ

/-! ## Section 3 (AFMD3). General inner-radius annular potential locality and mixed difference -/

/-- **`AFMD3` (`annulusInnerPot_congr_hole`).**
    `(A1)` inner locality: `annulusInnerPot` on `concentricBlockAnnulus4D z₀ r_in m` depends on
    `W_out` **only** via `{ v | siteInfDist z₀ (fineBlock4D hNf v.1.1) < r_in }`. -/
theorem annulusInnerPot_congr_hole
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (a β : ℝ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    {W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G}
    (hagree : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m),
      siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W_out₁ v = W_out₀ v)
    (V : Link4D Nc → G)
    (y_m : Fin (annulusShellDim4D L hNf z₀ r_in m m) → ℝ) :
    annulusInnerPot L hNf z₀ r_in m a β W_bg_Γ W_out₁ V y_m =
      annulusInnerPot L hNf z₀ r_in m a β W_bg_Γ W_out₀ V y_m := by
  let Γ := concentricBlockAnnulus4D z₀ r_in m
  have hU_in : ∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_in →
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁))
          (embedSingleShellVec L hNf z₀ r_in m m y_m) e =
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀))
          (embedSingleShellVec L hNf z₀ r_in m m y_m) e := fun e hd ↦ by
    have hbg : nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁) e =
        nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀) e := by
      unfold nonTreeBgToGroupField extendTreeOne
      by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
        by_cases hlt : siteInfDist z₀ (fineBlock4D hNf e.1) < r_in
        · have hnot : fineBlock4D hNf e.1 ∉ Γ := fun hΓ ↦ by
            have h1 := (Finset.mem_filter.mp hΓ).2.1; omega
          rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot,
            patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot]
          exact hagree ⟨⟨e, hnt⟩, hnot⟩ hlt
        · have hΓ : fineBlock4D hNf e.1 ∈ Γ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          rw [patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ]
      · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
    unfold blockFibreGroupField
    rw [hbg]
  unfold annulusInnerPot
  dsimp only
  have hp_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁))
          (embedSingleShellVec L hNf z₀ r_in m m y_m)) p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀))
          (embedSingleShellVec L hNf z₀ r_in m m y_m)) p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hmx : plaquetteMaxShellDist hNf z₀ p = r_in := (Finset.mem_filter.mp hp).2
      have d0 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d1 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d2 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      exact congrArg (matrixPlaq L) (plaquetteHolonomy4D_congr_four_afmd p
        (hU_in _ d0) (hU_in _ d1) (hU_in _ d2) (hU_in _ d0))
  have hl_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁))
          (embedSingleShellVec L hNf z₀ r_in m m y_m)) ℓ (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀))
          (embedSingleShellVec L hNf z₀ r_in m m y_m)) ℓ (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hmx : coarseLinkMaxShellDist z₀ ℓ = r_in := (Finset.mem_filter.mp hℓ).2
      refine congrArg Real.log ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun ef he ↦ hU_in ef (by
          unfold coarseLinkMaxShellDist at hmx
          rcases he with h1 | h2
          · rw [h1]; omega
          · rw [h2]; omega)) _).2.2)
  dsimp only [Γ] at hp_eq hl_eq
  rw [hp_eq, hl_eq]

/-- **`AFMD3` (`annulusOuterPot_congr_outside`).**
    `(A1)` outer locality: `annulusOuterPot` on `concentricBlockAnnulus4D z₀ r_in m` depends on
    `W_out` **only** through links outside the annulus
    `{ v | r_in + m < siteInfDist z₀ (fineBlock4D hNf v.1.1) }`. -/
theorem annulusOuterPot_congr_outside
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (a β : ℝ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    {W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G}
    (hagree : ∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m),
      r_in + m < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W_out₁ v = W_out₀ v)
    (V : Link4D Nc → G)
    (x₀ : Fin (annulusShellDim4D L hNf z₀ r_in m 0) → ℝ) :
    annulusOuterPot L hNf z₀ r_in m a β W_bg_Γ W_out₁ V x₀ =
      annulusOuterPot L hNf z₀ r_in m a β W_bg_Γ W_out₀ V x₀ := by
  let Γ := concentricBlockAnnulus4D z₀ r_in m
  have hU_out : ∀ e : Link4D Nf, r_in + m ≤ siteInfDist z₀ (fineBlock4D hNf e.1) →
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁))
          (embedSingleShellVec L hNf z₀ r_in m 0 x₀) e =
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀))
          (embedSingleShellVec L hNf z₀ r_in m 0 x₀) e := fun e hd ↦ by
    have hbg : nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁) e =
        nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀) e := by
      unfold nonTreeBgToGroupField extendTreeOne
      by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
        by_cases hgt : r_in + m < siteInfDist z₀ (fineBlock4D hNf e.1)
        · have hnot : fineBlock4D hNf e.1 ∉ Γ := fun hΓ ↦ by
            have h2 := (Finset.mem_filter.mp hΓ).2.2; omega
          rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot,
            patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot]
          exact hagree ⟨⟨e, hnt⟩, hnot⟩ hgt
        · have hΓ : fineBlock4D hNf e.1 ∈ Γ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          rw [patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ, patchNonTree_of_mem hNf Γ W_bg_Γ _ hΓ]
      · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
    unfold blockFibreGroupField
    rw [hbg]
  unfold annulusOuterPot
  dsimp only
  have hp_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧
          r_in + m < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁))
          (embedSingleShellVec L hNf z₀ r_in m 0 x₀)) p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧
          r_in + m < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀))
          (embedSingleShellVec L hNf z₀ r_in m 0 x₀)) p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hpr := (Finset.mem_filter.mp hp).2
      have hmn : r_in + m ≤ plaquetteMinShellDist hNf z₀ p := by
        have hstep := (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2; omega
      have d0 : r_in + m ≤ siteInfDist z₀ (fineBlock4D hNf p.1) := by
        unfold plaquetteMinShellDist at hmn; omega
      have d1 : r_in + m ≤ siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) := by
        unfold plaquetteMinShellDist at hmn; omega
      have d2 : r_in + m ≤ siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) := by
        unfold plaquetteMinShellDist at hmn; omega
      exact congrArg (matrixPlaq L) (plaquetteHolonomy4D_congr_four_afmd p
        (hU_out _ d0) (hU_out _ d1) (hU_out _ d2) (hU_out _ d0))
  have hl_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₁))
          (embedSingleShellVec L hNf z₀ r_in m 0 x₀)) ℓ (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W_out₀))
          (embedSingleShellVec L hNf z₀ r_in m 0 x₀)) ℓ (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hpr := (Finset.mem_filter.mp hℓ).2
      have hmn : r_in + m ≤ coarseLinkMinShellDist z₀ ℓ := by
        have hstep := (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2; omega
      refine congrArg Real.log ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun ef he ↦ hU_out ef (by
          unfold coarseLinkMinShellDist at hmn
          rcases he with h1 | h2
          · rw [h1]; omega
          · rw [h2]; omega)) _).2.2)
  dsimp only [Γ] at hp_eq hl_eq
  rw [hp_eq, hl_eq]

/-- **`AFMD3` (`annulusExtConst_fourPoint_add_eq`).**
    `(A1)` zero mixed difference of `annulusExtConst`: for any four exteriors
    `W_{1,1}, W_{1,0}, W_{0,1}, W_{0,0}` whose pairs `(W_{1,1}, W_{1,0})` and `(W_{0,1}, W_{0,0})`
    agree inside `< r_in` and whose pairs `(W_{1,1}, W_{0,1})` and `(W_{1,0}, W_{0,0})` agree
    outside `> r_in + m`,
    `annulusExtConst W_{1,1} + annulusExtConst W_{0,0} =
      annulusExtConst W_{1,0} + annulusExtConst W_{0,1}`. -/
theorem annulusExtConst_fourPoint_add_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    (a β : ℝ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    {W₁₁ W₁₀ W₀₁ W₀₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G}
    (hin₁ : ∀ v, siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W₁₁ v = W₁₀ v)
    (hin₀ : ∀ v, siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W₀₁ v = W₀₀ v)
    (hout₁ : ∀ v, r_in + m < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W₁₁ v = W₀₁ v)
    (hout₀ : ∀ v, r_in + m < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W₁₀ v = W₀₀ v)
    (V : Link4D Nc → G) :
    annulusExtConst L hNf z₀ r_in m a β W_bg_Γ W₁₁ V +
        annulusExtConst L hNf z₀ r_in m a β W_bg_Γ W₀₀ V =
      annulusExtConst L hNf z₀ r_in m a β W_bg_Γ W₁₀ V +
        annulusExtConst L hNf z₀ r_in m a β W_bg_Γ W₀₁ V := by
  let Γ := concentricBlockAnnulus4D z₀ r_in m
  let Ubg : (NonTreeOut4D Nc Nf hNf Γ → G) → Link4D Nf → carrierRange L :=
    fun W ↦ nonTreeBgToGroupField L (patchNonTree hNf Γ W_bg_Γ W)
  have hbg_lt : ∀ {Wa Wb : NonTreeOut4D Nc Nf hNf Γ → G},
      (∀ v, siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → Wa v = Wb v) →
      ∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) < r_in →
        Ubg Wa e = Ubg Wb e := fun {Wa Wb} hag e hlt ↦ by
    dsimp only [Ubg]; unfold nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
      have hnot : fineBlock4D hNf e.1 ∉ Γ := fun hΓ ↦ by
        have h1 := (Finset.mem_filter.mp hΓ).2.1; omega
      rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot,
        patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot]
      exact hag ⟨⟨e, hnt⟩, hnot⟩ hlt
    · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
  have hbg_gt : ∀ {Wa Wb : NonTreeOut4D Nc Nf hNf Γ → G},
      (∀ v, r_in + m < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → Wa v = Wb v) →
      ∀ e : Link4D Nf, r_in + m < siteInfDist z₀ (fineBlock4D hNf e.1) →
        Ubg Wa e = Ubg Wb e := fun {Wa Wb} hag e hgt ↦ by
    dsimp only [Ubg]; unfold nonTreeBgToGroupField extendTreeOne
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
      have hnot : fineBlock4D hNf e.1 ∉ Γ := fun hΓ ↦ by
        have h2 := (Finset.mem_filter.mp hΓ).2.2; omega
      rw [patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot,
        patchNonTree_of_notMem hNf Γ W_bg_Γ _ hnot]
      exact hag ⟨⟨e, hnt⟩, hnot⟩ hgt
    · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]
  have hp_four : ∀ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + m < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (Ubg W₁₁) p) +
          matrixPlaq L (plaquetteHolonomy4D (Ubg W₀₀) p) =
        matrixPlaq L (plaquetteHolonomy4D (Ubg W₁₀) p) +
          matrixPlaq L (plaquetteHolonomy4D (Ubg W₀₁) p) := fun p hp ↦ by
    rcases (Finset.mem_filter.mp hp).2 with hlt | hgt
    · have d0 : siteInfDist z₀ (fineBlock4D hNf p.1) < r_in := by
        unfold plaquetteMaxShellDist at hlt; omega
      have d1 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) < r_in := by
        unfold plaquetteMaxShellDist at hlt; omega
      have d2 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) < r_in := by
        unfold plaquetteMaxShellDist at hlt; omega
      have h1 : plaquetteHolonomy4D (Ubg W₁₁) p = plaquetteHolonomy4D (Ubg W₁₀) p :=
        plaquetteHolonomy4D_congr_four_afmd p
          (hbg_lt hin₁ _ d0) (hbg_lt hin₁ _ d1) (hbg_lt hin₁ _ d2) (hbg_lt hin₁ _ d0)
      have h0 : plaquetteHolonomy4D (Ubg W₀₁) p = plaquetteHolonomy4D (Ubg W₀₀) p :=
        plaquetteHolonomy4D_congr_four_afmd p
          (hbg_lt hin₀ _ d0) (hbg_lt hin₀ _ d1) (hbg_lt hin₀ _ d2) (hbg_lt hin₀ _ d0)
      rw [h1, h0]
    · have d0 : r_in + m < siteInfDist z₀ (fineBlock4D hNf p.1) := by
        unfold plaquetteMinShellDist at hgt; omega
      have d1 : r_in + m < siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) := by
        unfold plaquetteMinShellDist at hgt; omega
      have d2 : r_in + m < siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) := by
        unfold plaquetteMinShellDist at hgt; omega
      have h1 : plaquetteHolonomy4D (Ubg W₁₁) p = plaquetteHolonomy4D (Ubg W₀₁) p :=
        plaquetteHolonomy4D_congr_four_afmd p
          (hbg_gt hout₁ _ d0) (hbg_gt hout₁ _ d1) (hbg_gt hout₁ _ d2) (hbg_gt hout₁ _ d0)
      have h0 : plaquetteHolonomy4D (Ubg W₁₀) p = plaquetteHolonomy4D (Ubg W₀₀) p :=
        plaquetteHolonomy4D_congr_four_afmd p
          (hbg_gt hout₀ _ d0) (hbg_gt hout₀ _ d1) (hbg_gt hout₀ _ d2) (hbg_gt hout₀ _ d0)
      rw [h1, ← h0]; ring
  have hl_four : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + m < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (Ubg W₁₁) ℓ (carrierOnto L (V ℓ))) +
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (Ubg W₀₀) ℓ (carrierOnto L (V ℓ))) =
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (Ubg W₁₀) ℓ (carrierOnto L (V ℓ))) +
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (Ubg W₀₁) ℓ (carrierOnto L (V ℓ))) :=
    fun ℓ hℓ ↦ by
      rcases (Finset.mem_filter.mp hℓ).2 with hlt | hgt
      · have h1 := (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun ef he ↦ hbg_lt hin₁ ef (by
            unfold coarseLinkMaxShellDist at hlt
            rcases he with e1 | e2
            · rw [e1]; omega
            · rw [e2]; omega)) (carrierOnto L (V ℓ))).2.2
        have h0 := (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun ef he ↦ hbg_lt hin₀ ef (by
            unfold coarseLinkMaxShellDist at hlt
            rcases he with e1 | e2
            · rw [e1]; omega
            · rw [e2]; omega)) (carrierOnto L (V ℓ))).2.2
        rw [h1, h0]
      · have h1 := (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun ef he ↦ hbg_gt hout₁ ef (by
            unfold coarseLinkMinShellDist at hgt
            rcases he with e1 | e2
            · rw [e1]; omega
            · rw [e2]; omega)) (carrierOnto L (V ℓ))).2.2
        have h0 := (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun ef he ↦ hbg_gt hout₀ ef (by
            unfold coarseLinkMinShellDist at hgt
            rcases he with e1 | e2
            · rw [e1]; omega
            · rw [e2]; omega)) (carrierOnto L (V ℓ))).2.2
        rw [h1, ← h0]; ring
  unfold annulusExtConst
  dsimp only [Γ, Ubg] at hp_four hl_four ⊢
  have hsp : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + m < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₁₁)) p)) +
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + m < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₀₀)) p)) =
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + m < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₁₀)) p)) +
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨ r_in + m < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₀₁)) p)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hp_four
  have hsl : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + m < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (nonTreeBgToGroupField L
          (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₁₁)) ℓ
        (carrierOnto L (V ℓ)))) +
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + m < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (nonTreeBgToGroupField L
          (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₀₀)) ℓ
        (carrierOnto L (V ℓ)))) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + m < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (nonTreeBgToGroupField L
          (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₁₀)) ℓ
        (carrierOnto L (V ℓ)))) +
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨ r_in + m < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (nonTreeBgToGroupField L
          (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Γ W₀₁)) ℓ
        (carrierOnto L (V ℓ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hl_four
  linarith only [congrArg (fun t ↦ -β * t) hsp, hsl]

/-! ## Section 4 (AFMD4). General-r_in annular box ratio and chart-event mixed four-point bound -/

private lemma continuous_finAppend_afmd {D₁ D₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin D₁ → ℝ} {g : X → Fin D₂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inl i))) =
          fun x ↦ f x i := funext fun x ↦ by simp
      rw [h]; exact (continuous_apply i).comp hf
  | inr i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inr i))) =
          fun x ↦ g x i := funext fun x ↦ by simp
      rw [h]; exact (continuous_apply i).comp hg

private lemma boxIterIntegral_const_mul_afmd :
    ∀ (n : ℕ) (a b c : ℝ) (f : (Fin n → ℝ) → ℝ),
      boxIterIntegral n a b (fun x ↦ c * f x) = c * boxIterIntegral n a b f
  | 0, _, _, _, _ => rfl
  | d + 1, a, b, c, f => by
      dsimp only [boxIterIntegral]
      simp_rw [boxIterIntegral_const_mul_afmd d a b c]
      exact intervalIntegral.integral_const_mul c _

/-- **`AFMD4` (`annulusComponents_continuous`).**
    Continuity of `annulusOuterPot`, `annulusInnerPot`, and all consecutive-shell couplings
    `annulusLayerCoupling ... k` (`k < M`) at arbitrary inner radius `r_in : ℕ`. -/
theorem annulusComponents_continuous
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (V : Link4D Nc → G)
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V)) :
    let D := annulusShellDim4D L hNf z₀ r_in M
    Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    (∀ k < M, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V k p.1 p.2)) := by
  intro D
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hgrp_vec_c : ∀ (V_bg : Link4D Nf → H),
      Continuous (blockFibreGroupField L Nc Nf V_bg) := fun V_bg ↦ by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_afmd he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_neg_afmd he]; exact continuous_const
  have hker_link_c : ∀ (ℓ : Link4D Nc) (v₀ : H),
      Continuous (fun U : Link4D Nf → H ↦
        Real.log (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)) := fun ℓ v₀ ↦ by
    have hact_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_c.comp ((continuous_stapledPathHolonomy_afmd ℓ η σ).inv.mul continuous_const))
    have hnorm_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkNorm H (matrixPlaq L) a U ℓ) :=
      continuous_stapledLinkNorm H Nf Nc hs_c a ℓ
    have hker_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkKer H (matrixPlaq L) a U ℓ v₀) := by
      unfold stapledLinkKer
      exact (Real.continuous_exp.comp hact_c).div hnorm_c fun U ↦
        (stapledLinkNorm_pos H hs_c a U ℓ).ne'
    exact hker_c.log fun U ↦ (stapledLinkKer_pos H hs_c a U ℓ v₀).ne'
  have hBout_c : Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    unfold annulusOuterPot embedSingleShellVec
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ W_out)
    have hU_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (annulusBlockShell4D z₀ r_in M 0) x₀)) :=
      (hgrp_vec_c V_bg).comp (embedRegChartVec_laws L hNf _).1
    refine (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_c.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU_c)
  let A_fn := annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V
  have hAdiff_c : ∀ k : ℕ,
      Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2 - A_fn k 0 p.2) := fun k ↦ by
    set V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ (fun _ ↦ 1))
    have hcancel : (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A_fn k p.1 p.2 - A_fn k 0 p.2) =
        fun p ↦
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) ℓ
                (carrierOnto L (V ℓ))))) -
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) ℓ
                (carrierOnto L (V ℓ))))) := by
      funext p; dsimp only [A_fn, V_bg₁]; unfold annulusLayerCoupling; ring
    rw [hcancel]
    have hemb2_c : Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        embedTwoShellVec L hNf z₀ r_in M k p.1 p.2) := by
      unfold embedTwoShellVec embedSingleShellVec
      exact ((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
        ((embedRegChartVec_laws L hNf _).1.comp continuous_snd)
    have hU1_c := (hgrp_vec_c V_bg₁).comp hemb2_c
    have h0_c : Continuous fun _ : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        (0 : Fin (D (k + 1)) → ℝ) := continuous_const
    have hU0_c := (hgrp_vec_c V_bg₁).comp (hemb2_c.comp (h0_c.prodMk continuous_snd))
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU1_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU1_c)).sub
      ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU0_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU0_c))
  have hAy0_c : ∀ (k : ℕ) (x₀ : Fin (D k) → ℝ),
      Continuous (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) := fun k x₀ ↦ by
    have h : (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) =
        fun y ↦ (A_fn k y x₀ - A_fn k 0 x₀) + A_fn k 0 x₀ := by funext y; ring
    rw [h]
    exact ((hAdiff_c k).comp (continuous_id.prodMk continuous_const)).add continuous_const
  let e := annulusChartEquivFlatDim L hNf z₀ r_in M
  have hFtot_c : Continuous (fun z : Fin (flatDim D M) → ℝ ↦
      regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V
        (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hJin_c : Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    cases M with
    | zero =>
        have h : annulusInnerPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V =
            fun y : Fin (D 0) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in 0)
                  a β W_bg_Λ W_out V (fun i ↦ y (e i)) -
                annulusExtConst L hNf z₀ r_in 0 a β W_bg_Λ W_out V -
                annulusOuterPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V y := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in 0 a β W_bg_Λ W_out V y
          dsimp only [flatHead, flatLayeredDensity] at hlay
          linarith
        rw [h]
        exact (hFtot_c.sub continuous_const).sub hBout_c
    | succ m =>
        have h : annulusInnerPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V =
            fun y : Fin (D (m + 1)) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1))
                  a β W_bg_Λ W_out V
                  (fun i ↦ Fin.append y (0 : Fin (flatDim D m) → ℝ) (e i)) -
                annulusExtConst L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V -
                A_fn m y (flatHead D m 0) -
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V) m 0 0 := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V
            (Fin.append y (0 : Fin (flatDim D m) → ℝ))
          dsimp only at hlay
          rw [flatHead_succ_append, flatLayeredDensity_succ_append] at hlay
          dsimp only [A_fn]
          linarith
        rw [h]
        have happ_c : Continuous (fun y : Fin (D (m + 1)) → ℝ ↦
            Fin.append y (0 : Fin (flatDim D m) → ℝ)) :=
          continuous_finAppend_afmd continuous_id continuous_const
        exact (((hFtot_c.comp happ_c).sub continuous_const).sub
          (hAy0_c m (flatHead D m 0))).sub continuous_const
  have hFlat_M_c : Continuous (flatLayeredDensity D A_fn
      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0) := by
    have h : flatLayeredDensity D A_fn
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0 =
        fun z : Fin (flatDim D M) → ℝ ↦
          regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M)
              a β W_bg_Λ W_out V (fun i ↦ z (e i)) -
            annulusExtConst L hNf z₀ r_in M a β W_bg_Λ W_out V -
            annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V (flatHead D M z) := by
      funext z
      have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in M a β W_bg_Λ W_out V z
      dsimp only [A_fn] at hlay ⊢
      linarith
    rw [h]
    exact (hFtot_c.sub continuous_const).sub (hJin_c.comp (continuous_flatHead D M))
  have hind : ∀ j : ℕ,
      Continuous (flatLayeredDensity D A_fn
        (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) →
      ∀ k < j, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2) := by
    intro j
    induction j with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ j ih =>
        intro hFj1
        have hslice_w : Continuous (fun w : Fin (flatDim D j) → ℝ ↦
            A_fn j 0 (flatHead D j w) +
              flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) := by
          have heq : (fun w : Fin (flatDim D j) → ℝ ↦
                A_fn j 0 (flatHead D j w) +
                  flatLayeredDensity D A_fn
                    (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) =
              fun w ↦ flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) (j + 1) 0
                (Fin.append (0 : Fin (D (j + 1)) → ℝ) w) := by
            funext w; exact (flatLayeredDensity_succ_append D A_fn _ j 0 0 w).symm
          rw [heq]
          exact hFj1.comp (continuous_finAppend_afmd continuous_const continuous_id)
        have hAj0_c : Continuous (fun x : Fin (D j) → ℝ ↦ A_fn j 0 x) := by
          cases j with
          | zero =>
              have heq : (fun x : Fin (D 0) → ℝ ↦ A_fn 0 0 x) =
                  fun x ↦ (A_fn 0 0 (flatHead D 0 x) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) 0 0 x) -
                    annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V x := by
                funext x; dsimp only [flatHead, flatLayeredDensity]; ring
              rw [heq]; exact hslice_w.sub hBout_c
          | succ j' =>
              let emb : (Fin (D (j' + 1)) → ℝ) → (Fin (flatDim D (j' + 1)) → ℝ) :=
                fun x ↦ Fin.append x (0 : Fin (flatDim D j') → ℝ)
              have hemb_c : Continuous emb :=
                continuous_finAppend_afmd continuous_id continuous_const
              have heq : (fun x : Fin (D (j' + 1)) → ℝ ↦ A_fn (j' + 1) 0 x) =
                  fun x ↦ (A_fn (j' + 1) 0 (flatHead D (j' + 1) (emb x)) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V)
                      (j' + 1) 0 (emb x)) -
                    A_fn j' x (flatHead D j' 0) -
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j' 0 0 := by
                funext x; dsimp only [emb]
                rw [flatHead_succ_append, flatLayeredDensity_succ_append]
                ring
              rw [heq]
              exact ((hslice_w.comp hemb_c).sub (hAy0_c j' (flatHead D j' 0))).sub
                continuous_const
        have hAj_c : Continuous (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦
            A_fn j p.1 p.2) := by
          have heq : (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦ A_fn j p.1 p.2) =
              fun p ↦ (A_fn j p.1 p.2 - A_fn j 0 p.2) + A_fn j 0 p.2 := by
            funext p; ring
          rw [heq]
          exact (hAdiff_c j).add (hAj0_c.comp continuous_snd)
        have hFj_c : Continuous (flatLayeredDensity D A_fn
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) := by
          have heq : flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 =
              fun w ↦ (A_fn j 0 (flatHead D j w) +
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) -
                A_fn j 0 (flatHead D j w) := by funext w; ring
          rw [heq]
          exact hslice_w.sub (hAj0_c.comp (continuous_flatHead D j))
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact hAj_c
        · exact ih hFj_c k hlt
  exact ⟨hBout_c, hJin_c, hind M hFlat_M_c⟩

/-- **`AFMD4` (`concentricBlockAnnulus_general_boxProbExpect_fading_and_ratio`).**
    `(A2)` of the proof line (§16.22): generalizes Root 897 (`CCCL3`) from `r_in = 0` to **every
    inner radius `r_in : ℕ`** on `concentricBlockAnnulus4D z₀ r_in (n + 1)` whenever `W_out₁` and
    `W_out₀` agree inside the hole `{ v | siteInfDist z₀ (fineBlock4D hNf v.1.1) < r_in }`. -/
theorem concentricBlockAnnulus_general_boxProbExpect_fading_and_ratio
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ v : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)),
          siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W_out₁ v = W_out₀ v) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ r_in (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ r_in (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_ann := concentricBlockAnnulus4D z₀ r_in (n + 1)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let e := annulusChartEquivFlatDim L hNf z₀ r_in (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        (∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ} {BG : ℝ},
          Continuous G_in →
          (∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → |G_in y| ≤ BG) →
          |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) -
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))| ≤
            2 * BG * (Real.exp (2 * Ω_n) - 1)) ∧
        (∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ},
          Continuous G_in →
          (∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ G_in y) →
          boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V)
              (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) ≤
            Real.exp (2 * Ω_n) *
              boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V)
                (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hagree_hole
    hplaq_col halign_act Λ_ann D e κ ℓ_c lam Ω_n
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  have hlt : -r_sf < r_sf := by linarith
  have h2rsf : r_sf - (-r_sf) = 2 * r_sf := by ring
  obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₁ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₁ (Set.mem_insert _ _))
    (halign_act W_out₁ (Set.mem_insert _ _)) hr_cap
  obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₀ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hr_cap
  obtain ⟨hB1_c, _, hA_c⟩ := annulusComponents_continuous L hNf z₀ r_in (n + 1)
    (a_ker * β) β W_bg_Λ W_out₁ V hW1_c
  obtain ⟨hB0_c, hJ0_c, _⟩ := annulusComponents_continuous L hNf z₀ r_in (n + 1)
    (a_ker * β) β W_bg_Λ W_out₀ V hW0_c
  set J := annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V
  set A := annulusLayerCoupling L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ V
  set B₁ := annulusOuterPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V
  set B₀ := annulusOuterPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V
  have hJ1_eq : annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V = J :=
    funext fun y ↦ annulusInnerPot_congr_hole L hNf z₀ r_in (n + 1)
      (a_ker * β) β W_bg_Λ hagree_hole V y
  have hflat_of : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (hJ_eq : annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ W_out V = J)
      (hsc : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V
            (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V x_Λ +
            regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V y_Λ) / 2 -
            (κ / 8) * ∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (x_Λ i - y_Λ i) ^ 2),
      FlatChainConvex D (-r_sf) r_sf κ A
        (fun _ ↦ annulusOuterPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Λ W_out V)
        0 (n + 1) J := fun W_out hJ_eq hsc z₁ z₂ hz₁ hz₂ ↦ by
    have h1 := hsc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) (a_ker * β) β
        W_bg_Λ W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) (a_ker * β) β
        W_bg_Λ W_out V z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) (a_ker * β) β
        W_bg_Λ W_out V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hJ_eq, hnorm_e] at h1
    dsimp only [A] at h1 ⊢
    linarith
  have hflat1 := hflat_of W_out₁ hJ1_eq hW1_sc
  have hflat0 := hflat_of W_out₀ rfl hW0_sc
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ r_in (n + 1)
      ha_nn hβ hralign W_bg_Λ V hk (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap y y' hy hy' x x' hx hx'
    have hmn_step := (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      unfold coarseLinkMinShellDist coarseLinkMaxShellDist at hmn_step
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h2_in : shiftSite4D ℓ.1 ℓ.2 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      unfold coarseLinkMinShellDist coarseLinkMaxShellDist at hmn_step
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rwa [h2]
        unfold nonTreeBgToGroupField extendTreeOne
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_afmd hnt, dite_pos_afmd hnt]; dsimp only; congr 1
          rw [patchNonTree_of_mem hNf Λ_ann W_bg_Λ _ hm_e,
            patchNonTree_of_mem hNf Λ_ann W_bg_Λ _ hm_e]
        · rw [dite_neg_afmd hnt, dite_neg_afmd hnt]) hη σ
    rw [hhol_eq]
    exact halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ℓ hact_mem η hη σ
  have hB_diff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y hx hy ↦ by
    have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
      hrm_le.trans (hr_0_100.trans (by norm_num))
    have hb := annulusOuterPot_twoExteriors_lip_le L hNf z₀ r_in (n + 1) (a := a_ker * β)
      hβ hr16 W_bg_Λ W_out₁ W_out₀ V x y hx hy
    rwa [abs_of_nonneg ha_nn] at hb
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  refine ⟨fun {G_in BG} hG_c hGb ↦ ?_, fun {G_in} hG_c hG_nn ↦ ?_⟩
  · have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₁ V hW1_c hφ_c
    have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₀ V hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    rw [hJ1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    have hfjc := boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat
      hlt hκ_pos hℓ_nn hlam_nn n hA_c hX hB0_c hB1_c hB_diff hflat0 hflat1 hJ0_c hG_c hGb
    rwa [h2rsf] at hfjc
  · have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₁ V hW1_c hφ_c
    have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ r_in (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₀ V hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    rw [hJ1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    have hnpr := (boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors
      hlt hκ_pos hℓ_nn hlam_nn n hA_c hX hB0_c hB1_c hB_diff
      (fun y hy ↦ flatChainConvex_slice hflat0 y hy)
      (fun y hy ↦ flatChainConvex_slice hflat1 y hy) hJ0_c hG_c hG_nn).1
    rwa [h2rsf] at hnpr

/-- **`AFMD4` (`concentricBlockAnnulus_chartEvent_fourPoint_mixed`).**
    `(MIX)` of the proof line (§16.21–16.22): on any concentric annulus
    `Γ = concentricBlockAnnulus4D z₀ r_in (n + 1)`, for any four clean-collar exteriors
    `W₁₁, W₁₀, W₀₁, W₀₀` matching inside `< r_in` and outside `> r_in + (n + 1)`, the regional
    integrals of `1_Γ = (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator 1`
    satisfy the mixed four-point ratio inequality with constant `exp(2 * Ω_n)`. -/
theorem concentricBlockAnnulus_chartEvent_fourPoint_mixed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
        (W₁₁ W₁₀ W₀₁ W₀₀ :
          NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
        (Vc : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ v, siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W₁₁ v = W₁₀ v) →
        (∀ v, siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in → W₀₁ v = W₀₀ v) →
        (∀ v, r_in + (n + 1) < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W₁₁ v = W₀₁ v) →
        (∀ v, r_in + (n + 1) < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → W₁₀ v = W₀₀ v) →
        (∀ W_out ∈ ({W₁₁, W₁₀, W₀₁, W₀₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ r_in (n + 1)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_bg_Γ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W₁₁, W₁₀, W₀₁, W₀₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ r_in (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_bg_Γ W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Γ := concentricBlockAnnulus4D z₀ r_in (n + 1)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        let ind_Γ := (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator fun _ ↦ (1 : ℝ)
        regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc W₁₁ *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc W₀₀ ≤
        Real.exp (2 * Ω_n) *
          (regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc W₁₀ *
            regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc W₀₁) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hbox_thm⟩ :=
    concentricBlockAnnulus_general_boxProbExpect_fading_and_ratio L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n a_ker β r_sf r_plaq r_align W_bg_Γ W₁₁ W₁₀ W₀₁ W₀₀ Vc
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hin₁ hin₀ hout₁ hout₀ hplaq_col halign_act
    Γ D κ ℓ_c lam Ω_n ind_Γ
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ (a_ker * β) β W_bg_Γ
      hrsf_pos hr_lt_chart
  let c_haar : ℝ := (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
    Fintype.card (NonTreeIn4D Nc Nf hNf Γ)
  have hc_pos : 0 < c_haar :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  let Zbox : (NonTreeOut4D Nc Nf hNf Γ → G) → ℝ := fun W ↦
    boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
      (fun x_Γ ↦ Real.exp
        (-regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W Vc x_Γ))
  have hZbox_pos : ∀ W, 0 < Zbox W := fun W ↦
    (pos_iff_pos_of_mul_pos (hZbox_props W Vc).1).1 hc_pos
  have hW_c_of : ∀ W, Continuous
      (regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W Vc) :=
    fun W ↦ (hZbox_props W Vc).2
  have hT_eq : ∀ W,
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc W =
        c_haar * Zbox W := fun W ↦ by
    have h := regTreeGauge_chartEvent_numerator_eq L hNf Γ (a_ker * β) β W_bg_Γ hrsf_pos
      hr_lt_chart W Vc (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
    have hfun : (fun x_Γ : Fin (regBlockFibreDim L hNf Γ) → ℝ ↦ (1 : ℝ) *
          Real.exp (-regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W Vc x_Γ)) =
        fun x_Γ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W Vc x_Γ) := by
      funext x_Γ; rw [one_mul]
    rw [hfun] at h
    exact h
  rw [hT_eq W₁₁, hT_eq W₀₀, hT_eq W₁₀, hT_eq W₀₁]
  let e := annulusChartEquivFlatDim L hNf z₀ r_in (n + 1)
  let J₁ := annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₁₀ Vc
  let J₀ := annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₀₀ Vc
  have hJ₁_c : Continuous J₁ :=
    (annulusComponents_continuous L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₁₀ Vc
      (hW_c_of W₁₀)).2.1
  have hJ₀_c : Continuous J₀ :=
    (annulusComponents_continuous L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₀₀ Vc
      (hW_c_of W₀₀)).2.1
  let G_in : (Fin (D (n + 1)) → ℝ) → ℝ := fun y ↦ Real.exp (-(J₁ y - J₀ y))
  have hGin_c : Continuous G_in := Real.continuous_exp.comp (hJ₁_c.sub hJ₀_c).neg
  have hGin_nn : ∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ G_in y :=
    fun _ _ ↦ (Real.exp_pos _).le
  -- Pickup factorization on the inner shell potential difference
  have hZ_pickup : ∀ (Wa Wb : NonTreeOut4D Nc Nf hNf Γ → G)
      (_hJa : ∀ y, annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wa Vc y = J₁ y)
      (_hJb : ∀ y, annulusInnerPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wb Vc y = J₀ y)
      (_hBout : ∀ v, r_in + (n + 1) < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) → Wa v = Wb v),
      Zbox Wa =
        Real.exp (-(annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wa Vc -
            annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wb Vc)) *
          (Zbox Wb *
            boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ Wb Vc)
              (fun x_Γ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Γ (e.symm j))))) :=
    fun Wa Wb hJa hJb hBout ↦ by
      have hden_ne : (Zbox Wb) ≠ 0 := (hZbox_pos Wb).ne'
      unfold boxProbExpect
      change Zbox Wa =
        Real.exp (-(annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wa Vc -
            annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wb Vc)) *
          (Zbox Wb *
            (boxIterIntegral (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
              (fun x_Γ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Γ (e.symm j))) *
                Real.exp (-regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ Wb Vc x_Γ)) /
              Zbox Wb))
      rw [mul_div_cancel₀ _ hden_ne, ← boxIterIntegral_const_mul_afmd]
      dsimp only [Zbox]
      congr 1; funext x_Γ
      let z_Γ : Fin (flatDim D (n + 1)) → ℝ := fun j ↦ x_Γ (e.symm j)
      have hx_eq : x_Γ = fun i ↦ z_Γ (e i) := by
        funext i; dsimp only [z_Γ]; rw [e.symm_apply_apply]
      have hlay_a := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wa Vc z_Γ
      have hlay_b := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wb Vc z_Γ
      dsimp only at hlay_a hlay_b
      dsimp only [e] at hx_eq
      rw [← hx_eq] at hlay_a hlay_b
      have hB_eq : annulusOuterPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wa Vc =
          annulusOuterPot L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ Wb Vc :=
        funext fun x₀ ↦ annulusOuterPot_congr_outside L hNf z₀ r_in (n + 1)
          (a_ker * β) β W_bg_Γ hBout Vc x₀
      rw [hJa, hB_eq] at hlay_a
      rw [hJb] at hlay_b
      dsimp only [G_in, J₁, J₀, z_Γ, Γ, D, e] at hlay_a hlay_b ⊢
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith only [hlay_a, hlay_b]
  have hZ₁₁ := hZ_pickup W₁₁ W₀₁
    (fun y ↦ annulusInnerPot_congr_hole L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ hin₁ Vc y)
    (fun y ↦ annulusInnerPot_congr_hole L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ hin₀ Vc y)
    hout₁
  have hZ₁₀ := hZ_pickup W₁₀ W₀₀ (fun _ ↦ rfl) (fun _ ↦ rfl) hout₀
  have hC_diff :
      annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₁₁ Vc -
        annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₀₁ Vc =
      annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₁₀ Vc -
        annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₀₀ Vc := by
    have h4 := annulusExtConst_fourPoint_add_eq L hNf z₀ r_in (n + 1) (a_ker * β) β
      W_bg_Γ hin₁ hin₀ hout₁ hout₀ Vc
    linarith only [h4]
  rw [hC_diff] at hZ₁₁
  have hmem₀₁ : W₀₁ ∈ ({W₁₁, W₁₀, W₀₁, W₀₀} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hmem₀₀ : W₀₀ ∈ ({W₁₁, W₁₀, W₀₁, W₀₀} : Set _) :=
    Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hratio := (hbox_thm hNf z₀ r_in n W_bg_Γ W₀₁ W₀₀ Vc
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hin₀
    (fun W hW ↦ hplaq_col W (by
      rcases hW with rfl | h0
      · exact hmem₀₁
      · rcases Set.mem_singleton_iff.mp h0 with rfl; exact hmem₀₀))
    (fun W hW ↦ halign_act W (by
      rcases hW with rfl | h0
      · exact hmem₀₁
      · rcases Set.mem_singleton_iff.mp h0 with rfl; exact hmem₀₀))).2 hGin_c hGin_nn
  set c_ext := Real.exp (-(annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₁₀ Vc -
    annulusExtConst L hNf z₀ r_in (n + 1) (a_ker * β) β W_bg_Γ W₀₀ Vc))
  have hpref_nn : 0 ≤ c_haar * c_haar * c_ext * Zbox W₀₁ * Zbox W₀₀ := by
    have hc_ext_pos : 0 < c_ext := Real.exp_pos _
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le hc_pos.le) hc_ext_pos.le) (hZbox_pos W₀₁).le)
      (hZbox_pos W₀₀).le
  rw [hZ₁₁, hZ₁₀]
  have hm := mul_le_mul_of_nonneg_left hratio hpref_nn
  calc (c_haar * (c_ext * (Zbox W₀₁ * boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W₀₁ Vc)
            (fun x_Γ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Γ (e.symm j))))))) *
        (c_haar * Zbox W₀₀)
      = (c_haar * c_haar * c_ext * Zbox W₀₁ * Zbox W₀₀) *
          boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W₀₁ Vc)
            (fun x_Γ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Γ (e.symm j)))) := by ring
    _ ≤ (c_haar * c_haar * c_ext * Zbox W₀₁ * Zbox W₀₀) *
          (Real.exp (2 * Ω_n) *
            boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W₀₀ Vc)
              (fun x_Γ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Γ (e.symm j))))) := hm
    _ = Real.exp (2 * Ω_n) *
          ((c_haar * (c_ext * (Zbox W₀₀ * boxProbExpect (regBlockFibreDim L hNf Γ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Γ (a_ker * β) β W_bg_Γ W₀₀ Vc)
              (fun x_Γ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Γ (e.symm j))))))) *
            (c_haar * Zbox W₀₁)) := by ring

/-! ## Section 5 (AFMD5). Buffered ball and buffered annular two-sided one-rung ratios (TR_0) -/

private lemma indicator_chartEvent_gaugeInv_afmd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (γ : Site4D Nf → G) (hγ : coarseGaugeOf (Nc := Nc) γ = 1) (U : Link4D Nf → G) :
    (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
        (gaugeTransform4D γ U) =
      (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U := by
  have htg : treeGaugeFixedNonTree hNf (gaugeTransform4D γ U) = treeGaugeFixedNonTree hNf U :=
    (treeGaugeFixedNonTree_props G hNf).2.1 γ hγ U
  have hiff : gaugeTransform4D γ U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf ↔
      U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := by
    unfold regNonTreeChartEvent4D
    change (∀ u : NonTreeIn4D Nc Nf hNf Λ, _) ↔ ∀ u : NonTreeIn4D Nc Nf hNf Λ, _
    simp only [htg]
  by_cases h : U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
  · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (fun hm ↦ h (hiff.mp hm)), Set.indicator_of_notMem h]

/-- **`AFMD5` (`concentricBlockBall_buffered_stepSetCondExpect_two_sided`).**
    Closes the center-ball chain of §16.24 (`Root 906` + `(M3)` + `Root 905` + `Root 904 ISS3` +
    `AFMD1` + `Root 902 FPR3`): for `Λ_B = concentricBlockAnnulus4D z₀ 0 (n + 1)` and
    `χ_B U := 1_B U * regBufferCleanLift4D L hNf Λ_B W_bg_B Vc r_plaq r_align U`, on **every**
    decidable slice `S` containing `regNonTreeLinkSet hNf (Λ_B ∪ regTwoBlockBuffer4D Nc Λ_B)`
    and every reference configuration `U₀` with `0 < stepSetIntegral ... S χ_B Vc U₀`, the
    two-sided conditional ratio with constant `exp(2 * Ω_n)` holds at **every** fine configuration
    `U : Link4D Nf → G` (rough cells outside the `2`-block buffer unrestricted). -/
theorem concentricBlockBall_buffered_stepSetCondExpect_two_sided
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
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_B : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        (∀ U_H : Link4D Nf → carrierRange L, 0 ≤ Ψ_in U_H) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 (n + 1))) e →
          S e) →
        let Λ_B := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        let χ_B : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            regBufferCleanLift4D L hNf Λ_B W_bg_B Vc r_plaq r_align U
        let f_B : (Link4D Nf → G) → ℝ := fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e)) * χ_B U
        ∀ (U₀ : Link4D Nf → G),
          0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S χ_B Vc U₀ →
          ∀ (U : Link4D Nf → G),
            let μ₀ := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S f_B Vc U₀ /
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S χ_B Vc U₀
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S f_B Vc U ≤
              Real.exp (2 * Ω_n) * μ₀ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S χ_B Vc U ∧
            μ₀ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S χ_B Vc U ≤
              Real.exp (2 * Ω_n) *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S f_B Vc U := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hball⟩ := concentricBlockBall_chartEvent_fourPoint L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align W_bg_B Vc Ψ_in S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hΨ_nn hΨ_loc hΨ_inv hS_sub
    Λ_B D κ_mod ℓ_c lam Ω_n χ_B f_B U₀ hpos_U₀ U
  have : OpensMeasurableSpace (Link4D Nf → G) := opensMeasurableSpace_linkField_afmd G Nf
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have h1B_m : MeasurableSet (regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_B (a_ker * β) β W_bg_B
      hrsf_pos hr_lt_chart).1
  obtain ⟨hκh_m, hκh_b, hκ_nn, hκh_inv, hκ_glue, hκ_clean⟩ :=
    regBufferCleanCutoff4D_props L hNf Λ_B W_bg_B Vc r_plaq r_align
  let F_G : (Link4D Nf → G) → ℝ := fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))
  have hFG_c : Continuous F_G :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  obtain ⟨M_F, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFG_c.continuousOn
  have hMF_nn : 0 ≤ M_F := (norm_nonneg _).trans (hMF (fun _ ↦ 1) (Set.mem_univ _))
  let f₀ : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf).indicator F_G
  let g₀ : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf).indicator fun _ ↦ (1 : ℝ)
  have hf₀_m : Measurable f₀ := hFG_c.measurable.indicator h1B_m
  have hg₀_m : Measurable g₀ := measurable_const.indicator h1B_m
  have hf₀_b : ∀ U', |f₀ U'| ≤ M_F := fun U' ↦ by
    dsimp only [f₀]
    by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf
    · rw [Set.indicator_of_mem h]; simpa only [Real.norm_eq_abs] using hMF U' (Set.mem_univ U')
    · rw [Set.indicator_of_notMem h, abs_zero]; exact hMF_nn
  have hg₀_b : ∀ U', |g₀ U'| ≤ 1 := fun U' ↦ by
    dsimp only [g₀]
    by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  have hfB_eq : f_B = fun U' ↦
      f₀ U' * regBufferCleanLift4D L hNf Λ_B W_bg_B Vc r_plaq r_align U' := by
    funext U'; dsimp only [f_B, χ_B, f₀, F_G]
    by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Λ_B W_bg_B r_sf
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul, mul_zero]
  let Λ_buf := regTwoBlockBuffer4D Nc Λ_B
  have hfour_tg : ∀ W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β f_B Vc W *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β χ_B Vc W' ≤
      Real.exp (2 * Ω_n) *
        (regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β f_B Vc W' *
          regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            χ_B Vc W) := by
    intro W W'
    rw [hfB_eq]
    exact regTreeGaugeIntegral_fourPoint_buffer G hNf Λ_B Λ_buf
      (disjoint_regTwoBlockBuffer4D Nc Λ_B) hs (a_ker * β) β
      hf₀_m hg₀_m hκh_m hf₀_b hg₀_b hκh_b
      (regBufferCleanCutoff4D L hNf Λ_B W_bg_B Vc r_plaq r_align) hκ_nn hκ_glue
      Vc (Real.exp (2 * Ω_n))
      (fun b b' hb hb' W₁ W₀ ↦ by
        obtain ⟨hp₁, ha₁⟩ := hκ_clean b hb W₁
        obtain ⟨hp₀, ha₀⟩ := hκ_clean b' hb' W₀
        exact hball hNf z₀ n W_bg_B
          (regGlueOut hNf Λ_B Λ_buf b W₁) (regGlueOut hNf Λ_B Λ_buf b' W₀) Vc Ψ_in
          ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
          (fun W_x hWx ↦ by
            rcases hWx with rfl | h0
            · exact hp₁
            · rcases Set.mem_singleton_iff.mp h0 with rfl; exact hp₀)
          (fun W_x hWx ↦ by
            rcases hWx with rfl | h0
            · exact ha₁
            · rcases Set.mem_singleton_iff.mp h0 with rfl; exact ha₀)
          hΨ_c hΨ_nn hΨ_loc)
      W W'
  have hχB_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U', χ_B (gaugeTransform4D γ U') = χ_B U' := fun γ hγ U' ↦ by
    dsimp only [χ_B]
    rw [indicator_chartEvent_gaugeInv_afmd L hNf Λ_B W_bg_B r_sf γ hγ U', hκh_inv γ hγ U']
  have hfB_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U', f_B (gaugeTransform4D γ U') = f_B U' := fun γ hγ U' ↦ by
    dsimp only [f_B]
    rw [hΨ_inv γ hγ U', hχB_inv γ hγ U']
  have hfB_m : Measurable f_B := by rw [hfB_eq]; exact hf₀_m.mul hκh_m
  have hχB_m : Measurable χ_B := hg₀_m.mul hκh_m
  have hfB_b : ∀ U', |f_B U'| ≤ M_F := fun U' ↦ by
    rw [hfB_eq]; dsimp only
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hκh_b U')).trans (hf₀_b U')
  have hχB_b : ∀ U', |χ_B U'| ≤ 1 := fun U' ↦ by
    dsimp only [χ_B]; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hκh_b U')).trans (hg₀_b U')
  have hfour_S : ∀ U₁ U₂ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f_B Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S χ_B Vc U₂ ≤
        Real.exp (2 * Ω_n) *
          (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f_B Vc U₂ *
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S χ_B Vc U₁) :=
    fun U₁ U₂ ↦ stepSetIntegral_fourPoint_of_subset_measurable G hs (a_ker * β) β
      (regNonTreeLinkSet hNf (Λ_B ∪ Λ_buf)) S hS_sub hfB_m hχB_m hfB_b hχB_b Vc (Real.exp (2 * Ω_n))
      (fun V₁ V₂ ↦ stepSetIntegral_fourPoint_regNonTree_of_treeGauge G hNf (Λ_B ∪ Λ_buf)
        hs hs_conj (a_ker * β) β hfB_inv hχB_inv Vc (Real.exp (2 * Ω_n)) hfour_tg V₁ V₂)
      U₁ U₂
  exact stepSetCondExpect_two_sided_of_fourPoint G hs (a_ker * β) β S f_B χ_B Vc
    (Real.exp (2 * Ω_n)) hfour_S U₀ hpos_U₀ U

/-- **`AFMD5` (`concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided`).**
    Closes `(TR_0)` of §16.20–16.22 for every concentric outer shell group
    `Γ = concentricBlockAnnulus4D z₀ r_in (n + 1)`: with the factorized cutoff
    `χ_Γ U := 1_Γ U * annulusInnerCollarLift4D ... U * annulusOuterCollarLift4D ... U`, for
    **every** bounded measurable intra-block-gauge-invariant `F ≥ 0` whose tree-gauge value reads
    only `annulusHoleBlocks4D z₀ r_in` (so rough cells inside `{ b | siteInfDist z₀ b + 2 < r_in }`
    are 100% unconstrained!) and every decidable fine-link slice `S` containing
    `regNonTreeLinkSet hNf (Γ ∪ annulusHoleBlocks4D z₀ r_in)`,
    the two-sided one-rung conditional ratio with constant `exp(2 * Ω_n)` holds at **every** fine
    configuration `U : Link4D Nf → G`. -/
theorem concentricBlockAnnulus_buffered_stepSetCondExpect_two_sided
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ)
        {a_ker β r_sf r_plaq r_align BF : ℝ}
        (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
        (Vc : Link4D Nc → G)
        (F : (Link4D Nf → G) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Measurable F →
        (∀ U' : Link4D Nf → G, |F U'| ≤ BF) →
        (∀ U' : Link4D Nf → G, 0 ≤ F U') →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G, F (gaugeTransform4D γ U') = F U') →
        (∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) → G)
          (W_i : NonTreeIn4D Nc Nf hNf (annulusHoleBlocks4D z₀ r_in) → G)
          (W_o W_o' : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ r_in (n + 1) ∪ annulusHoleBlocks4D z₀ r_in) → G),
          F (extendTreeOne (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_m
            (regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
              (annulusHoleBlocks4D z₀ r_in) W_i W_o))) =
            F (extendTreeOne (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in (n + 1)) W_m'
              (regGlueOut hNf (concentricBlockAnnulus4D z₀ r_in (n + 1))
                (annulusHoleBlocks4D z₀ r_in) W_i W_o')))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ r_in (n + 1) ∪ annulusHoleBlocks4D z₀ r_in) e →
          S e) →
        let Γ := concentricBlockAnnulus4D z₀ r_in (n + 1)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let Ω_n := chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        let χ_Γ : (Link4D Nf → G) → ℝ := fun U' ↦
          (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
            annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U' *
            annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U'
        let f_Γ : (Link4D Nf → G) → ℝ := fun U' ↦ F U' * χ_Γ U'
        ∀ (U₀ : Link4D Nf → G),
          0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S χ_Γ Vc U₀ →
          ∀ (U : Link4D Nf → G),
            let μ₀ := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S f_Γ Vc U₀ /
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S χ_Γ Vc U₀
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S f_Γ Vc U ≤
              Real.exp (2 * Ω_n) * μ₀ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S χ_Γ Vc U ∧
            μ₀ *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S χ_Γ Vc U ≤
              Real.exp (2 * Ω_n) *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  S f_Γ Vc U := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmix_thm⟩ :=
    concentricBlockAnnulus_chartEvent_fourPoint_mixed L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n a_ker β r_sf r_plaq r_align BF W_bg_Γ Vc F S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hF_m hF_b hF_nn hF_inv hF_loc hS_sub
    Γ D κ_mod ℓ_c lam Ω_n χ_Γ f_Γ U₀ hpos_U₀ U
  have : OpensMeasurableSpace (Link4D Nf → G) := opensMeasurableSpace_linkField_afmd G Nf
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨hdisj_Γi, hdisj_uo⟩ := disjoint_annulus_hole_outerBuffer4D z₀ r_in (n + 1)
  let Λ_i := annulusHoleBlocks4D z₀ r_in
  let Γ_bo := annulusOuterTwoBuffer4D z₀ r_in (n + 1)
  let ind_Γ : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf).indicator fun _ ↦ (1 : ℝ)
  have h1Γ_m : MeasurableSet (regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Γ (a_ker * β) β W_bg_Γ
      hrsf_pos hr_lt_chart).1
  have hindΓ_m : Measurable ind_Γ := measurable_const.indicator h1Γ_m
  have hindΓ_b : ∀ U', |ind_Γ U'| ≤ 1 := fun U' ↦ by
    dsimp only [ind_Γ]
    by_cases h : U' ∈ regNonTreeChartEvent4D L hNf Γ W_bg_Γ r_sf
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  obtain ⟨hκin_m, hκout_m, hκin_b, hκout_b, hκin_nn, hκout_nn,
    hκ_inv, hκ_gl, _, hκ_clean⟩ :=
    annulusInnerOuterCollarCutoff4D_props L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align
  let κ_in := annulusInnerCollarCutoff4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align
  let κ_out := annulusOuterCollarCutoff4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align
  have hχΓ_m : Measurable χ_Γ := (hindΓ_m.mul hκin_m).mul hκout_m
  have hχΓ_b : ∀ U', |χ_Γ U'| ≤ 1 := fun U' ↦ by
    dsimp only [χ_Γ]; rw [abs_mul, abs_mul]
    have h12 : |ind_Γ U'| *
        |annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align U'| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (hκin_b U')).trans (hindΓ_b U')
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (hκout_b U')).trans h12
  let bOf : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) → (NonTreeIn4D Nc Nf hNf Γ_bo → G) :=
    fun W_o u ↦ W_o ⟨u.1, Finset.disjoint_right.mp hdisj_uo u.2⟩
  let farOf : (NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G) →
      (NonTreeOut4D Nc Nf hNf ((Γ ∪ Λ_i) ∪ Γ_bo) → G) :=
    fun W_o v ↦ W_o ⟨v.1, fun h ↦ v.2 (Finset.mem_union_left _ h)⟩
  have hWo_split : ∀ W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G,
      W_o = regGlueOut hNf (Γ ∪ Λ_i) Γ_bo (bOf W_o) (farOf W_o) := fun W_o ↦ by
    funext x
    by_cases hx : fineBlock4D hNf x.1.1.1 ∈ Γ_bo
    · rw [regGlueOut_of_mem hNf (Γ ∪ Λ_i) Γ_bo (bOf W_o) (farOf W_o) x hx]
    · rw [regGlueOut_of_notMem hNf (Γ ∪ Λ_i) Γ_bo (bOf W_o) (farOf W_o) x hx]
  have hT_χ : ∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc
          (regGlueOut hNf Γ Λ_i W_i W_o) =
        (κ_in W_i * κ_out (bOf W_o)) *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
            (regGlueOut hNf Γ Λ_i W_i W_o) := fun W_i W_o ↦ by
    unfold regTreeGaugeIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W_Γ ↦ ?_)
    have hgl_w := hκ_gl W_Γ W_i (bOf W_o) (farOf W_o)
    dsimp only at hgl_w
    rw [← hWo_split W_o] at hgl_w
    change _ * _ * (ind_Γ _ *
      annulusInnerCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align _ *
      annulusOuterCollarLift4D L hNf z₀ r_in (n + 1) W_bg_Γ Vc r_plaq r_align _) =
      (κ_in W_i * κ_out (bOf W_o)) * (_ * _ * ind_Γ _)
    rw [hgl_w.1, hgl_w.2]
    ring
  have hclean_pair : ∀ (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      0 < κ_in W_i → 0 < κ_out (bOf W_o) →
      (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Γ →
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
          (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i W_o))) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      (∀ ℓ ∈ regActiveCoarseLinks Nc Γ,
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
            (patchNonTree hNf Γ W_bg_Γ (regGlueOut hNf Γ Λ_i W_i W_o))) ℓ η σ)⁻¹ *
            carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) :=
    fun W_i W_o hi ho ↦ by
      have hc := hκ_clean W_i (bOf W_o) (farOf W_o) hi ho
      dsimp only at hc
      rwa [← hWo_split W_o] at hc
  have hmix_χ : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc
          (regGlueOut hNf Γ Λ_i W_i W_o) *
        regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc
          (regGlueOut hNf Γ Λ_i W_i' W_o') ≤
      Real.exp (2 * Ω_n) *
        (regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc
            (regGlueOut hNf Γ Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc
            (regGlueOut hNf Γ Λ_i W_i' W_o)) := fun W_i W_i' W_o W_o' ↦ by
    rw [hT_χ W_i W_o, hT_χ W_i' W_o', hT_χ W_i W_o', hT_χ W_i' W_o]
    dsimp only [κ_in, κ_out]
    rcases (hκin_nn W_i).eq_or_lt with hi | hi
    · rw [← hi]; simp
    · rcases (hκin_nn W_i').eq_or_lt with hi' | hi'
      · rw [← hi']; simp
      · rcases (hκout_nn (bOf W_o)).eq_or_lt with ho | ho
        · rw [← ho]; simp
        · rcases (hκout_nn (bOf W_o')).eq_or_lt with ho' | ho'
          · rw [← ho']; simp
          · obtain ⟨hp₁₁, ha₁₁⟩ := hclean_pair W_i W_o hi ho
            obtain ⟨hp₁₀, ha₁₀⟩ := hclean_pair W_i W_o' hi ho'
            obtain ⟨hp₀₁, ha₀₁⟩ := hclean_pair W_i' W_o hi' ho
            obtain ⟨hp₀₀, ha₀₀⟩ := hclean_pair W_i' W_o' hi' ho'
            have hin_match : ∀ (Wi : NonTreeIn4D Nc Nf hNf Λ_i → G)
                (Wa Wb : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G)
                (v : NonTreeOut4D Nc Nf hNf Γ),
                siteInfDist z₀ (fineBlock4D hNf v.1.1.1) < r_in →
                regGlueOut hNf Γ Λ_i Wi Wa v = regGlueOut hNf Γ Λ_i Wi Wb v :=
              fun Wi Wa Wb v hlt ↦ by
                have hvi : fineBlock4D hNf v.1.1.1 ∈ Λ_i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                rw [regGlueOut_of_mem hNf Γ Λ_i Wi Wa v hvi,
                  regGlueOut_of_mem hNf Γ Λ_i Wi Wb v hvi]
            have hout_match : ∀ (Wia Wib : NonTreeIn4D Nc Nf hNf Λ_i → G)
                (Wo : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G)
                (v : NonTreeOut4D Nc Nf hNf Γ),
                r_in + (n + 1) < siteInfDist z₀ (fineBlock4D hNf v.1.1.1) →
                regGlueOut hNf Γ Λ_i Wia Wo v = regGlueOut hNf Γ Λ_i Wib Wo v :=
              fun Wia Wib Wo v hgt ↦ by
                have hvni : fineBlock4D hNf v.1.1.1 ∉ Λ_i := fun hvi ↦ by
                  have hlt := (Finset.mem_filter.mp hvi).2; omega
                rw [regGlueOut_of_notMem hNf Γ Λ_i Wia Wo v hvni,
                  regGlueOut_of_notMem hNf Γ Λ_i Wib Wo v hvni]
            have h4 := hmix_thm hNf z₀ r_in n W_bg_Γ
              (regGlueOut hNf Γ Λ_i W_i W_o) (regGlueOut hNf Γ Λ_i W_i W_o')
              (regGlueOut hNf Γ Λ_i W_i' W_o) (regGlueOut hNf Γ Λ_i W_i' W_o') Vc
              ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
              (hin_match W_i W_o W_o') (hin_match W_i' W_o W_o')
              (hout_match W_i W_i' W_o) (hout_match W_i W_i' W_o')
              (fun W_x hWx ↦ by
                rcases hWx with rfl | h1
                · exact hp₁₁
                · rcases h1 with rfl | h2
                  · exact hp₁₀
                  · rcases h2 with rfl | h3
                    · exact hp₀₁
                    · rcases Set.mem_singleton_iff.mp h3 with rfl; exact hp₀₀)
              (fun W_x hWx ↦ by
                rcases hWx with rfl | h1
                · exact ha₁₁
                · rcases h1 with rfl | h2
                  · exact ha₁₀
                  · rcases h2 with rfl | h3
                    · exact ha₀₁
                    · rcases Set.mem_singleton_iff.mp h3 with rfl; exact ha₀₀)
            have hpref : 0 ≤ κ_in W_i * κ_in W_i' * κ_out (bOf W_o) * κ_out (bOf W_o') :=
              mul_nonneg (mul_nonneg (mul_nonneg hi.le hi'.le) ho.le) ho'.le
            have hm := mul_le_mul_of_nonneg_left h4 hpref
            calc (κ_in W_i * κ_out (bOf W_o)) *
                    regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                      (regGlueOut hNf Γ Λ_i W_i W_o) *
                  ((κ_in W_i' * κ_out (bOf W_o')) *
                    regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                      (regGlueOut hNf Γ Λ_i W_i' W_o'))
                = (κ_in W_i * κ_in W_i' * κ_out (bOf W_o) * κ_out (bOf W_o')) *
                    (regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                        (regGlueOut hNf Γ Λ_i W_i W_o) *
                      regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                        (regGlueOut hNf Γ Λ_i W_i' W_o')) := by ring
              _ ≤ (κ_in W_i * κ_in W_i' * κ_out (bOf W_o) * κ_out (bOf W_o')) *
                    (Real.exp (2 * Ω_n) *
                      (regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                          (regGlueOut hNf Γ Λ_i W_i W_o') *
                        regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                          (regGlueOut hNf Γ Λ_i W_i' W_o))) := hm
              _ = Real.exp (2 * Ω_n) *
                    (((κ_in W_i * κ_out (bOf W_o')) *
                        regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                          (regGlueOut hNf Γ Λ_i W_i W_o')) *
                      ((κ_in W_i' * κ_out (bOf W_o)) *
                        regTreeGaugeIntegral G hNf Γ L.carrier.wilsonPlaq (a_ker * β) β ind_Γ Vc
                          (regGlueOut hNf Γ Λ_i W_i' W_o))) := by ring
  have hfour_tg : ∀ W_o W_o' : NonTreeOut4D Nc Nf hNf (Γ ∪ Λ_i) → G,
      regTreeGaugeIntegral G hNf (Γ ∪ Λ_i) L.carrier.wilsonPlaq (a_ker * β) β f_Γ Vc W_o *
          regTreeGaugeIntegral G hNf (Γ ∪ Λ_i) L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc W_o' ≤
        Real.exp (2 * Ω_n) *
          (regTreeGaugeIntegral G hNf (Γ ∪ Λ_i) L.carrier.wilsonPlaq (a_ker * β) β f_Γ Vc W_o' *
            regTreeGaugeIntegral G hNf (Γ ∪ Λ_i) L.carrier.wilsonPlaq (a_ker * β) β χ_Γ Vc W_o) :=
    regTreeGaugeIntegral_fourPoint_innerSide_of_measurable G hNf Γ Λ_i hdisj_Γi
      hs (a_ker * β) β hF_m hχΓ_m hF_b hχΓ_b hF_nn hF_loc Vc (Real.exp (2 * Ω_n)) hmix_χ
  have hχΓ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U', χ_Γ (gaugeTransform4D γ U') = χ_Γ U' := fun γ hγ U' ↦ by
    dsimp only [χ_Γ]
    rw [indicator_chartEvent_gaugeInv_afmd L hNf Γ W_bg_Γ r_sf γ hγ U',
      (hκ_inv γ hγ U').1, (hκ_inv γ hγ U').2]
  have hfΓ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U', f_Γ (gaugeTransform4D γ U') = f_Γ U' := fun γ hγ U' ↦ by
    dsimp only [f_Γ]; rw [hF_inv γ hγ U', hχΓ_inv γ hγ U']
  have hfΓ_m : Measurable f_Γ := hF_m.mul hχΓ_m
  have hfΓ_b : ∀ U', |f_Γ U'| ≤ |BF| := fun U' ↦ by
    dsimp only [f_Γ]; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχΓ_b U')).trans
      ((hF_b U').trans (le_abs_self BF))
  have hfour_S : ∀ U₁ U₂ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f_Γ Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S χ_Γ Vc U₂ ≤
        Real.exp (2 * Ω_n) *
          (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f_Γ Vc U₂ *
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S χ_Γ Vc U₁) :=
    fun U₁ U₂ ↦ stepSetIntegral_fourPoint_of_subset_measurable G hs (a_ker * β) β
      (regNonTreeLinkSet hNf (Γ ∪ Λ_i)) S hS_sub hfΓ_m hχΓ_m hfΓ_b hχΓ_b Vc (Real.exp (2 * Ω_n))
      (fun V₁ V₂ ↦ stepSetIntegral_fourPoint_regNonTree_of_treeGauge G hNf (Γ ∪ Λ_i)
        hs hs_conj (a_ker * β) β hfΓ_inv hχΓ_inv Vc (Real.exp (2 * Ω_n)) hfour_tg V₁ V₂)
      U₁ U₂
  exact stepSetCondExpect_two_sided_of_fourPoint G hs (a_ker * β) β S f_Γ χ_Γ Vc
    (Real.exp (2 * Ω_n)) hfour_S U₀ hpos_U₀ U

end

end Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
