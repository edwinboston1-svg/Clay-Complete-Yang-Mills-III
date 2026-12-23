/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
import Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
import Aperanton.RegionalChartIntegralAtFixedExterior4D

/-!
# Multiscale Top-Step Tower Collapse, Clean-Collar Off-Chart Weight, and Curved Plaquette-Dial
# Midpoint Strong Convexity in 4D

## What this file proves

This module resolves three curved multiscale bridges on the dyadic block-step ladder:

1. **Multiscale top-step marginal collapse and bad-cell / spanning-pocket lift**
   (`topStepPairOfTower`, `measurePreserving_topStepPairOfTower`,
   `iterTowerExpect4D_topStep_bddMeasurable_eq`, `iterTowerExpect4D_topStep_indicator_eq`,
   `iterTowerExpect4D_topStep_perCell_bad_and_collar_compl_le`,
   `iterTowerExpect4D_topStep_badCellSet_and_spanningPocket_le`):
   - Integrating out the lower transitions of an (r + 1)-rung ladder collapses the ladder
     mean of any bounded measurable observable of the top block step identically to the
     one-rung tower mean on the level below, with zero box-equality casts;
   - Lifts Root 852's per-cell bad-step and regional collar-complement bounds to every (r + 1)-
     rung ladder, and lifts Root 869's all-classes multi-cell joint bad-event bound and Root 878's
     spanning bad-pocket bound unconditionally to every ladder of at least two rungs on any base
     torus (since every intermediate dyadic box has even sides automatically).

2. **Exact measurable off-chart tower identity and volume-free clean-collar off-box tail**
   (`regOffChartRatio`, `regChartBoxWeight_add_regOffChartRatio_eq_one`,
   `regTreeGaugeCondExpect_sub_boxProbExpect_le_offChartRatio`,
   `iterTowerExpect4D_mul_regOffChartRatio_eq_indicator`,
   `iterTowerExpect4D_cleanCollar_offChartRatio_le`):
   - Defines the conditional off-chart weight share on Root 898's regional tree-gauge partition
     (complementing Root 901's chart box weight to one) and bounds the difference between the
     regional tree-gauge mean and the Lie-chart box mean by twice the pickup bound times the
     off-chart share;
   - Proves by intra-block tree-gauge Fubini and top-step collapse that the (r + 1)-rung ladder
     mean of any exterior-conditioned nonnegative weight times the off-chart share equals the
     one-rung tower mean of that weight times the bare off-chart indicator, bounded strictly by
     the three-collar block count times the exponential bare-coupling factor with zero torus
     volume factor.

3. **Curved plaquette-dial regional midpoint strong convexity and local tilt free-energy sandwich**
   (`tiltRadius4D`, `tiltRadius4D_pos`, `regTiltedStapledChartNegLogDensity`,
   `regPlaqTiltPickup`, `regTiltedStapledChartNegLogDensity_collar_midpoint_strong_convex`,
   `regTiltedFreeEnergy_localPlaq_diffQuot_sandwich`):
   - Proves via unitary matrix-exponential second-difference telescoping and four-corner plaquette
     summation that for all square-varying plaquette-dial perturbations (both signs, arbitrary
     support) within an explicit positive radius free of the bare coupling, region size, and box
     volume, Root 852's curved regional density retains half of its full midpoint strong-convexity
     modulus;
   - Welds Root 900's tilted free-energy difference-quotient sandwich with Root 865's convex-family
     mean-response theorem to sandwich the regional chart mean of any local plaquette pickup
     between forward and backward tilted free-energy difference quotients with explicit linear-in-
     tilt width.

## Domain of the theorems

Section 1's top-step collapse holds for every compact topological group with its Haar probability
measure across all base four-dimensional tori and all ladder heights. The multiscale bad-cell,
off-chart, and curved plaquette-dial theorems hold for every compact connected simple Lie group.
GRADE AT ENTRY (2026-12-08, the desk; root 911).

WHAT IT BINDS. The ladder's expectation iterTowerExpect4D of every height (root 845), the
events of root 852 (cellBadStepEvent, regPatchedCollarEvent, the canonical background
canonicalCoarseBg), the joint and spanning-pocket bounds of roots 869 and 878, the regional
tree-gauge mean regTreeGaugeCondExpect of root 898, the chart event regNonTreeChartEvent4D
and box weight regChartBoxWeight of roots 852 and 901, and boxProbExpect and boxFreeEnergy
of root 852's regional chart density regStapledChartNegLogDensity.

WHAT IT PROVES.
(1) CSWO1 (topStepPairOfTower, measurePreserving_topStepPairOfTower,
    iterTowerExpect4D_topStep_bddMeasurable_eq, iterTowerExpect4D_topStep_indicator_eq,
    iterTowerExpect4D_topStep_perCell_bad_and_collar_compl_le,
    iterTowerExpect4D_topStep_badCellSet_and_spanningPocket_le). THE TOP STEP OF A LADDER IS
    ONE BLOCK STEP: for every bounded measurable function of the top pair (the level r and
    the finest level r + 1) of a ladder of r + 1 block steps, the ladder's mean is the mean
    of the one-step tower on the box of the level r at the sharpness aSeq r, an identity
    (the kernels of the lower steps integrate to one). Hence, at the top pair of every
    ladder with aSeq r = a_ker beta0 and beta0 >= 1: the weight of one bad cell is at most
    C_lf exp(-c_lf beta0); the weight of the complement of root 852's patched collar event
    of a region is at most (the number of blocks of its 3-collar) C_lf exp(-c_lf beta0);
    the weight that every cell of a set B is bad is at most (C_bad exp(-c_bad beta0))^|B|;
    and the weight of a spanning bad pocket of radius R >= 7 has root 878's bound. The last
    two for ladders of at least two steps, with no parity condition on the base box.
(2) CSWO2 (regOffChartRatio, regChartBoxWeight_add_regOffChartRatio_eq_one,
    regTreeGaugeCondExpect_sub_boxProbExpect_le_offChartRatio,
    iterTowerExpect4D_mul_regOffChartRatio_eq_indicator,
    iterTowerExpect4D_cleanCollar_offChartRatio_le). regOffChartRatio is the regional
    tree-gauge mean of the indicator of the complement of the chart event, at a fixed coarse
    field and exterior. It is nonnegative and with root 901's box weight it adds up to 1.
    For a continuous pickup bounded by BG the regional mean differs from the box mean by at
    most 2 BG regOffChartRatio. ON THE LADDER: the mean of (a measurable event of the coarse
    field and the exterior data, times a continuous weight of them, times the off-chart
    share around the canonical background) EQUALS the one-step mean of the same factor times
    the indicator of the complement of the chart event; for a weight between 0 and M_chi it
    is at most M_chi (the number of blocks of the 3-collar) C_lf exp(-c_lf beta0), with no
    factor of the volume of the box.
(3) CSWO3 (tiltRadius4D, tiltRadius4D_pos, regPlaqTiltPickup,
    regTiltedStapledChartNegLogDensity,
    regTiltedStapledChartNegLogDensity_collar_midpoint_strong_convex,
    regTiltedFreeEnergy_localPlaq_diffQuot_sandwich). THE PLAQUETTE DIAL ON THE REGION'S
    CHART BOX. regPlaqTiltPickup is beta times the sum over the plaquettes of eta_p times
    the plaquette's deficit at the chart point; the tilted density is root 852's regional
    density plus that pickup with the dial delta_w. Under root 852's collar hypotheses, for
    EVERY dial with |delta_w p| <= tiltRadius4D L a_ker =
    sharpNonTreeCoercivityConst a_ker / (65536 d) (both signs, any support; a number free of
    beta, of the region and of the box), the tilted density is continuous and midpoint
    convex with the modulus kappaStapledChart L a_ker beta / 2. And for t > 0 with
    t |eta_p| <= tiltRadius4D: the box mean of the pickup lies between the forward and the
    backward difference quotients of the tilted box free energy, each within
    768 beta^2 d (sum of eta_p^2) t / kappaStapledChart L a_ker beta of it.

HOW IT MEETS THE OTHER ROOTS. (1) carries the weights of roots 852, 869 and 878, proved
for one block step, to the top pair of every ladder; root 891's bound for disjoint rough
regions is the one-step form of the third. (2) is the weight of the complement of the chart
event of roots 901 and 906 to 910 (the proof line's 16.26 (1)), in the mean over the
ladder with any weight of the exterior; its third statement is root 903's with the share
named as a conditional mean. (3) is the proof line's 16.9 (iii) on one rung's chart box:
the mean of a plaquette pickup as the derivative of the box free energy in the dial, with
root 900's sandwich and root 865's mean response on root 852's density.

ITS STRENGTH. (1) and (2) are statements about the TOP pair of a ladder, where the finest
level carries Wilson's weight at beta0; the pairs of levels below the top are not in them.
In (2) the bound is of the mean over the ladder, with the factor of the number of blocks of
the 3-collar; it does not bound the off-chart share at one exterior. In (3) the free energy
is the box's (the chart event of one region at one exterior and one coarse field), and the
width of the sandwich is of the order beta t.

THE DOMAIN OF ITS THEOREMS. The collapse of (1): every compact group with its Haar measure,
continuous s, every base box and every height. The weights of (1) and (2): every compact
connected simple Lie group on its matrix carrier, a_ker > 0, 0 < delta_f, 0 < delta_w,
512 delta_f <= delta_w, beta0 >= 1, the top step at the sharpness a_ker beta0, the radius
conditions of root 852 between delta_f, delta_w and r_sf, r_plaq, r_align. (3): a_ker in
(0, 1 / (10^17 d^2)], beta >= 0, every region of blocks, root 852's collar hypotheses and
its smallness conditions.

THE CONTROL WORKS: the forged file claims that the tilt radius of SU(2) at a_ker = 10^-19
is at most 0; the module proves it positive, and the claim is rejected, LEAN_RC=1.

Every one of the seventeen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D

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

noncomputable section

private lemma dite_pos_cswo {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_cswo {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

private def towerOne (G : Type*) [One G] (Nc : Fin 4 → ℕ) :
    (r : ℕ) → ScaleTower4D G Nc r
  | 0 => fun _ ↦ 1
  | r + 1 => (towerOne G Nc r, fun _ ↦ 1)

/-! ## Section 1. Multiscale top-step marginal collapse and bad-cell / spanning-pocket lift -/

/-- Extracts the top block-step pair `(V_r, U_{r+1})` of an `(r + 1)`-rung tower trajectory,
    landing directly in `ScaleTower4D G (scaleBox4D r Nc) 1` with zero dependent casts. -/
def topStepPairOfTower {G : Type*} {Nc : Fin 4 → ℕ} (r : ℕ)
    (tr : ScaleTower4D G Nc (r + 1)) :
    ScaleTower4D G (scaleBox4D r Nc) 1 :=
  (towerTopConfig r tr.1, tr.2)

private lemma measurePreserving_towerTopConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, MeasurePreserving (towerTopConfig (G := G) (Nc := Nc) r)
      (towerHaar4D G Nc r) (linkHaar4D G (scaleBox4D r Nc))
  | 0 => MeasurePreserving.id (linkHaar4D G Nc)
  | r + 1 => by
      dsimp only [towerHaar4D, towerTopConfig]
      have : IsProbabilityMeasure (towerHaar4D G Nc r) := instIsProbTowerHaar4D G Nc r
      have : IsProbabilityMeasure (linkHaar4D G (scaleBox4D (r + 1) Nc)) :=
        linkHaar4D_isProbabilityMeasure G (scaleBox4D (r + 1) Nc)
      exact MeasureTheory.measurePreserving_snd

/-- **`CSWO1` (`measurePreserving_topStepPairOfTower`).**
    Projecting `ScaleTower4D G Nc (r + 1)` onto its top block-step pair `(V_r, U_{r+1})` preserves
    the product Haar probability measure `towerHaar4D`. -/
theorem measurePreserving_topStepPairOfTower (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    MeasurePreserving (topStepPairOfTower (G := G) (Nc := Nc) r)
      (towerHaar4D G Nc (r + 1)) (towerHaar4D G (scaleBox4D r Nc) 1) := by
  dsimp only [towerHaar4D]
  unfold topStepPairOfTower
  have : IsProbabilityMeasure (towerHaar4D G Nc r) := instIsProbTowerHaar4D G Nc r
  have : IsProbabilityMeasure (linkHaar4D G (scaleBox4D r Nc)) :=
    linkHaar4D_isProbabilityMeasure G (scaleBox4D r Nc)
  have : IsProbabilityMeasure (linkHaar4D G (scaleBox4D (r + 1) Nc)) :=
    linkHaar4D_isProbabilityMeasure G (scaleBox4D (r + 1) Nc)
  exact (measurePreserving_towerTopConfig G Nc r).prod
    (MeasurePreserving.id (linkHaar4D G (scaleBox4D (r + 1) Nc)))

private lemma integral_iterTowerKerProd_top_cont (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {g : (Link4D (scaleBox4D r Nc) → G) → ℝ} (_hg : Continuous g),
      (∫ tr : ScaleTower4D G Nc r,
          iterTowerKerProd G s aSeq Nc r tr * g (towerTopConfig r tr)
            ∂(towerHaar4D G Nc r)) =
        ∫ U : Link4D (scaleBox4D r Nc) → G,
          g U ∂(linkHaar4D G (scaleBox4D r Nc))
  | 0, g, _ => by
      dsimp only [scaleBox4D] at g ⊢
      change (∫ tr : Link4D Nc → G, (1 : ℝ) * g tr ∂linkHaar4D G Nc) =
        ∫ U : Link4D Nc → G, g U ∂linkHaar4D G Nc
      simp only [one_mul]
  | r + 1, g, hg => by
      let P := ScaleTower4D G Nc r × (Link4D (scaleBox4D (r + 1) Nc) → G)
      let μ_r := towerHaar4D G Nc r
      let μ_u := linkHaar4D G (scaleBox4D (r + 1) Nc)
      have : IsProbabilityMeasure μ_r := instIsProbTowerHaar4D G Nc r
      have : IsProbabilityMeasure μ_u := linkHaar4D_isProbabilityMeasure G (scaleBox4D (r + 1) Nc)
      change (∫ p : P,
          iterTowerKerProd G s aSeq Nc (r + 1) p * g p.2 ∂(μ_r.prod μ_u)) =
        ∫ U : Link4D (scaleBox4D (r + 1) Nc) → G, g U ∂μ_u
      have hprod_c : Continuous (fun p : P ↦
          iterTowerKerProd G s aSeq Nc (r + 1) p * g p.2) :=
        (continuous_iterTowerKerProd G hs aSeq Nc (r + 1)).mul (hg.comp continuous_snd)
      have hint : Integrable (fun p : P ↦
          iterTowerKerProd G s aSeq Nc (r + 1) p * g p.2) (μ_r.prod μ_u) :=
        hprod_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_prod_symm _ hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      have hmul_eq : (fun tr' : ScaleTower4D G Nc r ↦
            iterTowerKerProd G s aSeq Nc (r + 1) (tr', U) * g U) =
          fun tr' ↦ (iterTowerKerProd G s aSeq Nc r tr' *
            stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
              s (aSeq r) U (towerTopConfig r tr')) * g U := funext fun _ ↦ rfl
      have hV_c : Continuous (fun V : Link4D (scaleBox4D r Nc) → G ↦
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U V) :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
          (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) hs (aSeq r)).comp
          ((continuous_const :
            Continuous fun _ : Link4D (scaleBox4D r Nc) → G ↦ U).prodMk continuous_id)
      rw [hmul_eq, integral_mul_const, integral_iterTowerKerProd_top_cont G hs aSeq Nc r hV_c,
        CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs (aSeq r) U, one_mul]

/-- **`CSWO1` (`iterTowerExpect4D_topStep_bddMeasurable_eq`).**
    Exact top-step marginal collapse of `iterTowerExpect4D` for every bounded measurable function
    `Φ` of the top block-step pair `(V_r, U_{r+1})`: integrating out all lower transitions
    `0, …, r - 1` reproduces the one-rung tower mean on `scaleBox4D r Nc` at sharpness `aSeq r`
    with zero error and zero dependent box casts. -/
theorem iterTowerExpect4D_topStep_bddMeasurable_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Φ : ScaleTower4D G (scaleBox4D r Nc) 1 → ℝ} (hΦ_m : Measurable Φ)
    {M_Φ : ℝ} (hΦ_b : ∀ p, |Φ p| ≤ M_Φ) :
    iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Φ (topStepPairOfTower r tr)) =
      iterTowerExpect4D G s (fun _ ↦ aSeq r) β₀ (scaleBox4D r Nc) 1 Φ := by
  unfold iterTowerExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc (r + 1),
    iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ aSeq r) β₀ (scaleBox4D r Nc) 1]
  have hpart_eq : wilsonPartition4D G s β₀ (scaleBox4D (r + 1) Nc) =
      wilsonPartition4D G s β₀ (scaleBox4D 1 (scaleBox4D r Nc)) := rfl
  rw [hpart_eq]
  congr 1
  cases r with
  | zero =>
      dsimp only [scaleBox4D, topStepPairOfTower, towerTopConfig]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      rfl
  | succ k =>
      let T_k := ScaleTower4D G Nc k
      let C_r := Link4D (scaleBox4D (k + 1) Nc) → G
      let F_top := Link4D (scaleBox4D (k + 2) Nc) → G
      let μ_k := towerHaar4D G Nc k
      let μ_c := linkHaar4D G (scaleBox4D (k + 1) Nc)
      let μ_f := linkHaar4D G (scaleBox4D (k + 2) Nc)
      have : IsProbabilityMeasure μ_k := instIsProbTowerHaar4D G Nc k
      have : IsProbabilityMeasure μ_c := linkHaar4D_isProbabilityMeasure G (scaleBox4D (k + 1) Nc)
      have : IsProbabilityMeasure μ_f := linkHaar4D_isProbabilityMeasure G (scaleBox4D (k + 2) Nc)
      have hM_nn : 0 ≤ max M_Φ 0 := le_max_right _ _
      have hB2_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc (k + 2)) :=
        (continuous_iterTowerKerProd G hs aSeq Nc (k + 2)).mul
          ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig (k + 2)))
      obtain ⟨M_B, hMB⟩ := isCompact_univ.exists_bound_of_continuousOn hB2_c.continuousOn
      have hMB_nn : 0 ≤ M_B :=
        (norm_nonneg _).trans (hMB (towerOne G Nc (k + 2)) (Set.mem_univ _))
      let f_full : (T_k × C_r) × F_top → ℝ := fun tr ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc (k + 2) tr * Φ (tr.1.2, tr.2)
      have hf_m : Measurable f_full :=
        hB2_c.measurable.mul
          (hΦ_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hf_int : Integrable f_full ((μ_k.prod μ_c).prod μ_f) := by
        refine Integrable.of_bound hf_m.aestronglyMeasurable (M_B * max M_Φ 0)
          (Filter.Eventually.of_forall fun tr ↦ ?_)
        dsimp only [f_full]
        rw [Real.norm_eq_abs, abs_mul]
        have hb1 : |iterTowerBoltzmann4D G s aSeq β₀ Nc (k + 2) tr| ≤ M_B := by
          simpa only [Real.norm_eq_abs] using hMB tr (Set.mem_univ tr)
        exact mul_le_mul hb1 ((hΦ_b _).trans (le_max_left _ _)) (abs_nonneg _) hMB_nn
      change (∫ tr : (T_k × C_r) × F_top, f_full tr ∂((μ_k.prod μ_c).prod μ_f)) =
        ∫ p : C_r × F_top,
          iterTowerBoltzmann4D G s (fun _ ↦ aSeq (k + 1)) β₀ (scaleBox4D (k + 1) Nc) 1 p * Φ p
            ∂(μ_c.prod μ_f)
      have hB1_c : Continuous
          (iterTowerBoltzmann4D G s (fun _ ↦ aSeq (k + 1)) β₀ (scaleBox4D (k + 1) Nc) 1) :=
        (continuous_iterTowerKerProd G hs (fun _ ↦ aSeq (k + 1)) (scaleBox4D (k + 1) Nc) 1).mul
          ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig 1))
      obtain ⟨M_B1, hMB1⟩ := isCompact_univ.exists_bound_of_continuousOn hB1_c.continuousOn
      have hMB1_nn : 0 ≤ M_B1 :=
        (norm_nonneg _).trans (hMB1 (towerOne G (scaleBox4D (k + 1) Nc) 1) (Set.mem_univ _))
      let g_one : C_r × F_top → ℝ := fun p ↦
        iterTowerBoltzmann4D G s (fun _ ↦ aSeq (k + 1)) β₀ (scaleBox4D (k + 1) Nc) 1 p * Φ p
      have hg_m : Measurable g_one := hB1_c.measurable.mul hΦ_m
      have hg_int : Integrable g_one (μ_c.prod μ_f) := by
        refine Integrable.of_bound hg_m.aestronglyMeasurable (M_B1 * max M_Φ 0)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only [g_one]
        rw [Real.norm_eq_abs, abs_mul]
        have hb1 : |iterTowerBoltzmann4D G s (fun _ ↦ aSeq (k + 1)) β₀
            (scaleBox4D (k + 1) Nc) 1 p| ≤ M_B1 := by
          simpa only [Real.norm_eq_abs] using hMB1 p (Set.mem_univ p)
        exact mul_le_mul hb1 ((hΦ_b _).trans (le_max_left _ _)) (abs_nonneg _) hMB1_nn
      rw [MeasureTheory.integral_prod_symm _ hf_int, MeasureTheory.integral_prod_symm _ hg_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U_top ↦ ?_)
      dsimp only
      let h_slice : T_k × C_r → ℝ := fun q ↦ f_full (q, U_top)
      have hh_m : Measurable h_slice := hf_m.comp (measurable_id.prodMk measurable_const)
      have hh_int : Integrable h_slice (μ_k.prod μ_c) := by
        refine Integrable.of_bound hh_m.aestronglyMeasurable (M_B * max M_Φ 0)
          (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp only [h_slice, f_full]
        rw [Real.norm_eq_abs, abs_mul]
        have hb1 : |iterTowerBoltzmann4D G s aSeq β₀ Nc (k + 2) (q, U_top)| ≤ M_B := by
          simpa only [Real.norm_eq_abs] using hMB (q, U_top) (Set.mem_univ _)
        exact mul_le_mul hb1 ((hΦ_b _).trans (le_max_left _ _)) (abs_nonneg _) hMB_nn
      change (∫ q : T_k × C_r, h_slice q ∂(μ_k.prod μ_c)) = ∫ V_r : C_r, g_one (V_r, U_top) ∂μ_c
      rw [MeasureTheory.integral_prod_symm _ hh_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V_r ↦ ?_)
      dsimp only [h_slice, f_full, g_one]
      have hfactor : (fun tr_k : T_k ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc (k + 2) ((tr_k, V_r), U_top) * Φ (V_r, U_top)) =
          fun tr_k ↦
            (iterTowerKerProd G s aSeq Nc k tr_k *
              stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
                s (aSeq k) V_r (towerTopConfig k tr_k)) *
            (iterTowerBoltzmann4D G s (fun _ ↦ aSeq (k + 1)) β₀
              (scaleBox4D (k + 1) Nc) 1 (V_r, U_top) * Φ (V_r, U_top)) := by
        funext tr_k
        change ((iterTowerKerProd G s aSeq Nc k tr_k *
              stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
                s (aSeq k) V_r (towerTopConfig k tr_k)) *
            stapledBlockKer G (Nf := scaleBox4D (k + 2) Nc) (Nc := scaleBox4D (k + 1) Nc)
              s (aSeq (k + 1)) U_top V_r) *
            wilsonBoltzmann4D s β₀ U_top * Φ (V_r, U_top) =
          (iterTowerKerProd G s aSeq Nc k tr_k *
              stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
                s (aSeq k) V_r (towerTopConfig k tr_k)) *
            (((1 : ℝ) *
              stapledBlockKer G (Nf := scaleBox4D (k + 2) Nc) (Nc := scaleBox4D (k + 1) Nc)
                s (aSeq (k + 1)) U_top V_r) *
              wilsonBoltzmann4D s β₀ U_top * Φ (V_r, U_top))
        ring
      have hker_c : Continuous (fun V : Link4D (scaleBox4D k Nc) → G ↦
          stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
            s (aSeq k) V_r V) :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
          (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc) hs (aSeq k)).comp
          ((continuous_const :
            Continuous fun _ : Link4D (scaleBox4D k Nc) → G ↦ V_r).prodMk continuous_id)
      rw [hfactor, integral_mul_const,
        integral_iterTowerKerProd_top_cont G hs aSeq Nc k hker_c,
        CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs (aSeq k) V_r, one_mul]
      rfl

/-- **`CSWO1` (`iterTowerExpect4D_topStep_indicator_eq`).**
    Top-step collapse specialized to any measurable event `E` and continuous observable `F` on
    `ScaleTower4D G (scaleBox4D r Nc) 1`. -/
theorem iterTowerExpect4D_topStep_indicator_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {E : Set (ScaleTower4D G (scaleBox4D r Nc) 1)} (hE : MeasurableSet E)
    {F : ScaleTower4D G (scaleBox4D r Nc) 1 → ℝ} (hF : Continuous F) :
    iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ E.indicator F (topStepPairOfTower r tr)) =
      iterTowerExpect4D G s (fun _ ↦ aSeq r) β₀ (scaleBox4D r Nc) 1 (E.indicator F) := by
  obtain ⟨M_F, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hMF_nn : 0 ≤ M_F :=
    (norm_nonneg _).trans (hMF (towerOne G (scaleBox4D r Nc) 1) (Set.mem_univ _))
  refine iterTowerExpect4D_topStep_bddMeasurable_eq G hs aSeq β₀ Nc r
    (hF.measurable.indicator hE) (M_Φ := M_F) fun p ↦ ?_
  by_cases hp : p ∈ E
  · rw [Set.indicator_of_mem hp]
    simpa only [Real.norm_eq_abs] using hMF p (Set.mem_univ p)
  · rw [Set.indicator_of_notMem hp, abs_zero]
    exact hMF_nn

/-- **`CSWO1` (`iterTowerExpect4D_topStep_perCell_bad_and_collar_compl_le`).**
    Lifts Root 852's per-cell bad-step bound and regional `3`-collar complement bound directly to
    the top step `(V_r, U_{r+1})` of any `(r + 1)`-rung ladder over any base torus `Nc`. -/
theorem iterTowerExpect4D_topStep_perCell_bad_and_collar_compl_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
        (aSeq : ℕ → ℝ) {β₀ : ℝ},
        1 ≤ β₀ → aSeq r = a_ker * β₀ →
        (∀ z : Site4D (scaleBox4D r Nc),
          iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc (r + 1)
            (fun tr ↦
              (cellBadStepEvent L (Nf := scaleBox4D (r + 1) Nc) (ladderDouble r Nc) δ_f δ_w z)
                |>.indicator (fun _ ↦ (1 : ℝ)) (topStepPairOfTower r tr)) ≤
            C_lf * Real.exp (-c_lf * β₀)) ∧
        (∀ (Λ : Finset (Site4D (scaleBox4D r Nc))) {r_sf r_plaq r_align : ℝ},
          Real.sqrt (6112 * δ_f + 8 * δ_w) <
            frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
          2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
          7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
          5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
          iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc (r + 1)
            (fun tr ↦
              (regPatchedCollarEvent L (Nf := scaleBox4D (r + 1) Nc) (ladderDouble r Nc) Λ
                r_sf r_plaq r_align)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (topStepPairOfTower r tr)) ≤
            ((regCollarBlocks (scaleBox4D r Nc) 3 Λ).card : ℝ) * C_lf *
              Real.exp (-c_lf * β₀)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hcell⟩ := perCell_badStepEvent_prob_le L ha hδf hδw h512
  obtain ⟨C₂, c₂, hC₂, hc₂, hcol⟩ :=
    iterTowerExpect4D_localCollarGoodEvent_compl_le L ha hδf hδw h512
  let C_lf := max C₁ C₂
  let c_lf := min c₁ c₂
  refine ⟨C_lf, c_lf, lt_of_lt_of_le hC₁ (le_max_left _ _), lt_min hc₁ hc₂,
    fun Nc _ r aSeq {β₀} hβ1 ha_r ↦ ⟨fun z ↦ ?_, fun Λ {r_sf r_plaq r_align} hd hs hp hal ↦ ?_⟩⟩
  · have hm : MeasurableSet
        (cellBadStepEvent L (Nf := scaleBox4D (r + 1) Nc) (ladderDouble r Nc) δ_f δ_w z) :=
      measurableSet_cellBadStepEvent L (ladderDouble r Nc) δ_f δ_w z
    have htop := iterTowerExpect4D_topStep_indicator_eq G L.carrier.continuous_wilsonPlaq aSeq β₀
      Nc r (E := cellBadStepEvent L (Nf := scaleBox4D (r + 1) Nc) (ladderDouble r Nc) δ_f δ_w z)
      hm (F := fun _ ↦ (1 : ℝ)) continuous_const
    rw [ha_r] at htop
    refine htop.trans_le ?_
    have h1 := hcell (scaleBox4D r Nc) hβ1 z
    have hexp : Real.exp (-c₁ * β₀) ≤ Real.exp (-c_lf * β₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left c₁ c₂)) (by linarith))
    exact h1.trans (mul_le_mul (le_max_left C₁ C₂) hexp (Real.exp_pos _).le
      (lt_of_lt_of_le hC₁ (le_max_left _ _)).le)
  · have hm : MeasurableSet
        (regPatchedCollarEvent L (Nf := scaleBox4D (r + 1) Nc) (ladderDouble r Nc) Λ
          r_sf r_plaq r_align)ᶜ :=
      (measurableSet_regPatchedCollarEvent L (ladderDouble r Nc) Λ r_sf r_plaq r_align).compl
    have htop := iterTowerExpect4D_topStep_indicator_eq G L.carrier.continuous_wilsonPlaq aSeq β₀
      Nc r (E := (regPatchedCollarEvent L (Nf := scaleBox4D (r + 1) Nc) (ladderDouble r Nc) Λ
        r_sf r_plaq r_align)ᶜ) hm (F := fun _ ↦ (1 : ℝ)) continuous_const
    rw [ha_r] at htop
    refine htop.trans_le ?_
    have h2 := hcol (scaleBox4D r Nc) Λ hd hs hp hal hβ1
    have hexp : Real.exp (-c₂ * β₀) ≤ Real.exp (-c_lf * β₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right c₁ c₂)) (by linarith))
    have hc_le : ((regCollarBlocks (scaleBox4D r Nc) 3 Λ).card : ℝ) * C₂ ≤
        ((regCollarBlocks (scaleBox4D r Nc) 3 Λ).card : ℝ) * C_lf :=
      mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (Nat.cast_nonneg _)
    exact h2.trans (mul_le_mul hc_le hexp (Real.exp_pos _).le (by positivity))

open Classical in
/-- **`CSWO1` (`iterTowerExpect4D_topStep_badCellSet_and_spanningPocket_le`).**
    Lifts Root 869's all-classes multi-cell joint bad-event bound and Root 878's spanning
    bad-pocket bound unconditionally to the top step of every `(r₀ + 2)`-rung ladder over **any**
    base torus `Nc` (with zero evenness hypothesis on `Nc`, because `scaleBox4D (r₀ + 1) Nc` has
    even sides `2 * scaleBox4D r₀ Nc` automatically). -/
theorem iterTowerExpect4D_topStep_badCellSet_and_spanningPocket_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r₀ : ℕ)
        (aSeq : ℕ → ℝ) {β₀ : ℝ},
        1 ≤ β₀ → aSeq (r₀ + 1) = a_ker * β₀ →
        (∀ B : Finset (Site4D (scaleBox4D (r₀ + 1) Nc)),
          iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc (r₀ + 2)
            (fun tr ↦
              (⋂ z ∈ B, cellBadStepEvent L (Nf := scaleBox4D (r₀ + 2) Nc)
                (ladderDouble (r₀ + 1) Nc) δ_f δ_w z).indicator (fun _ ↦ (1 : ℝ))
                (topStepPairOfTower (r₀ + 1) tr)) ≤
            (C_bad * Real.exp (-c_bad * β₀)) ^ B.card) ∧
        (((15 ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀)) ≤ 1 / 2 →
          ∀ (z₀ : Site4D (scaleBox4D (r₀ + 1) Nc)) {R : ℕ}, 7 ≤ R →
            let E_span : Set (ScaleTower4D G (scaleBox4D (r₀ + 1) Nc) 1) :=
              { p | HasSpanningBadPocket4D z₀ R
                (Finset.univ.filter fun w ↦
                  p ∈ cellBadStepEvent L (Nf := scaleBox4D (r₀ + 2) Nc)
                    (ladderDouble (r₀ + 1) Nc) δ_f δ_w w) }
            iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc (r₀ + 2)
              (fun tr ↦ E_span.indicator (fun _ ↦ (1 : ℝ))
                (topStepPairOfTower (r₀ + 1) tr)) ≤
              2 * (((2 * (R + 4) + 1) ^ 4 : ℕ) : ℝ) *
                (((15 ^ 8 : ℕ) : ℝ) *
                  (C_bad * Real.exp (-c_bad * β₀))) ^ ((R - 7) / 7 + 1)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h869⟩ :=
    iterTowerExpect4D_badCellSet_joint_weight_allClasses_le L ha hδf hδw h512
  obtain ⟨C₂, c₂, hC₂, hc₂, h878⟩ :=
    iterTowerExpect4D_hasSpanningBadPocket_le L ha hδf hδw h512
  let C_bad := max C₁ C₂
  let c_bad := min c₁ c₂
  have hCb_pos : 0 < C_bad := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hcb_pos : 0 < c_bad := lt_min hc₁ hc₂
  refine ⟨C_bad, c_bad, hCb_pos, hcb_pos,
    fun Nc _ r₀ aSeq {β₀} hβ1 ha_r ↦ ⟨fun B ↦ ?_, fun h15 z₀ {R} hR ↦ ?_⟩⟩
  · have hm : MeasurableSet (⋂ z ∈ B, cellBadStepEvent L (Nf := scaleBox4D (r₀ + 2) Nc)
        (ladderDouble (r₀ + 1) Nc) δ_f δ_w z) :=
      Finset.measurableSet_biInter B fun z _ ↦
        measurableSet_cellBadStepEvent L (ladderDouble (r₀ + 1) Nc) δ_f δ_w z
    have htop := iterTowerExpect4D_topStep_indicator_eq G L.carrier.continuous_wilsonPlaq aSeq β₀
      Nc (r₀ + 1)
      (E := ⋂ z ∈ B, cellBadStepEvent L (Nf := scaleBox4D (r₀ + 2) Nc)
        (ladderDouble (r₀ + 1) Nc) δ_f δ_w z) hm (F := fun _ ↦ (1 : ℝ)) continuous_const
    rw [ha_r] at htop
    refine htop.trans_le ?_
    have h1 := h869 (scaleBox4D (r₀ + 1) Nc) (scaleBox4D r₀ Nc) (fun _ ↦ rfl) hβ1 B
    have hexp : Real.exp (-c₁ * β₀) ≤ Real.exp (-c_bad * β₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left c₁ c₂)) (by linarith))
    have hbase : C₁ * Real.exp (-c₁ * β₀) ≤ C_bad * Real.exp (-c_bad * β₀) :=
      mul_le_mul (le_max_left C₁ C₂) hexp (Real.exp_pos _).le hCb_pos.le
    exact h1.trans (pow_le_pow_left₀ (by positivity) hbase B.card)
  · intro E_span
    have hexp2 : Real.exp (-c₂ * β₀) ≤ Real.exp (-c_bad * β₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right c₁ c₂)) (by linarith))
    have hbase2 : C₂ * Real.exp (-c₂ * β₀) ≤ C_bad * Real.exp (-c_bad * β₀) :=
      mul_le_mul (le_max_right C₁ C₂) hexp2 (Real.exp_pos _).le hCb_pos.le
    have h15_2 : ((15 ^ 8 : ℕ) : ℝ) * (C₂ * Real.exp (-c₂ * β₀)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hbase2 (by positivity)).trans h15
    obtain ⟨hm_span, h2⟩ := h878 (scaleBox4D (r₀ + 1) Nc) (scaleBox4D r₀ Nc) (fun _ ↦ rfl)
      hβ1 h15_2 z₀ hR
    have hE_eq :
        ({ tr : ScaleTower4D G (scaleBox4D (r₀ + 1) Nc) 1 |
          HasSpanningBadPocket4D z₀ R
            (Finset.univ.filter fun z ↦
              tr ∈ cellBadStepEvent L (Nf := scaleBox4D 1 (scaleBox4D (r₀ + 1) Nc))
                (fun _ ↦ rfl) δ_f δ_w z) }) = E_span := by
      ext p
      change HasSpanningBadPocket4D z₀ R _ ↔ HasSpanningBadPocket4D z₀ R _
      unfold HasSpanningBadPocket4D
      refine exists_congr fun P ↦ and_congr_left fun _ ↦
        ⟨fun h z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, (Finset.mem_filter.mp (h hz)).2⟩,
         fun h z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, (Finset.mem_filter.mp (h hz)).2⟩⟩
    rw [hE_eq] at hm_span h2
    have htop := iterTowerExpect4D_topStep_indicator_eq G L.carrier.continuous_wilsonPlaq aSeq β₀
      Nc (r₀ + 1) (E := E_span) hm_span (F := fun _ ↦ (1 : ℝ)) continuous_const
    rw [ha_r] at htop
    refine htop.trans_le (h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hbase2 (by positivity)) _

/-! ## Section 2. Exact measurable off-chart tower identity and volume-free clean-collar tail -/

/-- Conditional weight of `(regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ` under Root 898's
    `regTreeGaugeCondExpect` at fixed exterior `(Vc, W_out)`. -/
def regOffChartRatio
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
    ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) Vc W_out

private lemma regTreeGaugePartition_pos_cswo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    0 < regTreeGaugePartition G hNf Λ s a β Vc W_out := by
  unfold regTreeGaugePartition
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hpatch_c : Continuous
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        extendTreeOne (patchNonTree hNf Λ W_in W_out)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_pos_cswo hw]
        exact continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)
      · simp_rw [dite_neg_cswo hw]; exact continuous_const
    · simp_rw [dite_neg_cswo he]; exact continuous_const
  have hw_c : Continuous (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out))) :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
      (hpatch_c.prodMk continuous_const)).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp hpatch_c)
  have hne : (Set.univ : Set (NonTreeIn4D Nc Nf hNf Λ → G)).Nonempty :=
    ⟨fun _ ↦ 1, Set.mem_univ _⟩
  obtain ⟨W_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hw_c.continuousOn
  have hpos_min : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
      (extendTreeOne (patchNonTree hNf Λ W_min W_out)) Vc *
      wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_min W_out)) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (Real.exp_pos _)
  have hconst_int : (∫ _ : NonTreeIn4D Nc Nf hNf Λ → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_min W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_min W_out))
      ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_min W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_min W_out)) := by
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  refine hpos_min.trans_le ?_
  rw [← hconst_int]
  exact MeasureTheory.integral_mono (integrable_const _)
    (hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun W_in ↦ hmin (Set.mem_univ W_in)

/-- **`CSWO2` (`regChartBoxWeight_add_regOffChartRatio_eq_one`).**
    Root 901's `regChartBoxWeight` and `regOffChartRatio` are both in `[0, 1]` and sum identically
    to `1` at every exterior `(Vc, W_out)`. -/
theorem regChartBoxWeight_add_regOffChartRatio_eq_one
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
    0 ≤ regChartBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    0 ≤ regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out ∧
    regChartBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out +
      regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out = 1 := by
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hZ_pos := regTreeGaugePartition_pos_cswo hNf Λ hs a β Vc W_out
  have hG_m : MeasurableSet (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt).1
  have hpatch_c : Continuous
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        extendTreeOne (patchNonTree hNf Λ W_in W_out)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_pos_cswo hw]
        exact continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)
      · simp_rw [dite_neg_cswo hw]; exact continuous_const
    · simp_rw [dite_neg_cswo he]; exact continuous_const
  let wt : (NonTreeIn4D Nc Nf hNf Λ → G) → ℝ := fun W_in ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β (extendTreeOne (patchNonTree hNf Λ W_in W_out))
  have hwt_c : Continuous wt :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
      (hpatch_c.prodMk continuous_const)).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp hpatch_c)
  have hwt_nn : ∀ W_in, 0 ≤ wt W_in := fun W_in ↦
    (mul_pos (stapledBlockKer_pos G hs a _ Vc) (Real.exp_pos _)).le
  let S_in := (fun W_in ↦ extendTreeOne (patchNonTree hNf Λ W_in W_out)) ⁻¹'
    regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
  have hSin_m : MeasurableSet S_in := hG_m.preimage hpatch_c.measurable
  have hi_on : Integrable (fun W_in ↦ wt W_in *
      (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    have heq : (fun W_in ↦ wt W_in *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))) = S_in.indicator wt := by
      funext W_in
      by_cases h : W_in ∈ S_in
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
            regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h, mul_one]
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
            regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := h
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hwt_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hSin_m
  have hi_off : Integrable (fun W_in ↦ wt W_in *
      (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ))
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    have heq : (fun W_in ↦ wt W_in *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ))
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))) = S_inᶜ.indicator wt := by
      funext W_in
      by_cases h : W_in ∈ S_inᶜ
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
            (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h, mul_one]
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
            (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := h
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hwt_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hSin_m.compl
  unfold regChartBoxWeight regOffChartRatio regTreeGaugeCondExpect
  refine ⟨div_nonneg (integral_nonneg fun W_in ↦ mul_nonneg (hwt_nn W_in) ?_) hZ_pos.le,
    div_nonneg (integral_nonneg fun W_in ↦ mul_nonneg (hwt_nn W_in) ?_) hZ_pos.le, ?_⟩
  · by_cases h : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
        regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  · by_cases h : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
        (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  · rw [← add_div, ← integral_add hi_on hi_off]
    have hsum : (∫ W_in,
          (wt W_in * (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)) +
            wt W_in * (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) =
        regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β Vc W_out := by
      unfold regTreeGaugePartition
      refine integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_)
      dsimp only [wt]
      by_cases h : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
          regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
      · have hn : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
            (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := fun hc ↦ hc h
        rw [Set.indicator_of_mem h, Set.indicator_of_notMem hn, mul_one, mul_zero, add_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, mul_zero, mul_one, zero_add]
    rw [hsum]
    exact div_self hZ_pos.ne'

/-- **`CSWO2` (`regTreeGaugeCondExpect_sub_boxProbExpect_le_offChartRatio`).**
    Welds Root 901 (`RCE2`) with `regChartBoxWeight_add_regOffChartRatio_eq_one`: at any exterior
    `(Vc, W_out)`, the difference between Root 898's `regTreeGaugeCondExpect` and the Euclidean
    Lie-chart `boxProbExpect` of a `BG`-bounded carrier pickup `Ψ` is at most
    `2 * BG * regOffChartRatio`. -/
theorem regTreeGaugeCondExpect_sub_boxProbExpect_le_offChartRatio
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
    {Ψ : (Link4D Nf → carrierRange L) → ℝ} (hΨ : Continuous Ψ)
    (hΨ_b : ∀ U_H, |Ψ U_H| ≤ BG)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    |regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
        (fun U ↦ Ψ (fun e ↦ carrierOnto L (U e))) Vc W_out -
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc)
        (fun x_Λ ↦ Ψ (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))| ≤
      2 * BG * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out := by
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hZ_pos := regTreeGaugePartition_pos_cswo hNf Λ hs a β Vc W_out
  obtain ⟨hw_nn, hoff_nn, hw_sum⟩ :=
    regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ a β W_bg_Λ hr_pos hr_lt Vc W_out
  have hrce := regTreeGaugeCondExpect_chartEvent_eq_boxWeight_mul_boxProbExpect L hNf Λ a β
    W_bg_Λ hr_pos hr_lt W_out Vc hΨ
  have hG_m : MeasurableSet (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt).1
  have hpatch_c : Continuous
      (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
        extendTreeOne (patchNonTree hNf Λ W_in W_out)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_pos_cswo hw]
        exact continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)
      · simp_rw [dite_neg_cswo hw]; exact continuous_const
    · simp_rw [dite_neg_cswo he]; exact continuous_const
  let F_G : (Link4D Nf → G) → ℝ := fun U ↦ Ψ (fun e ↦ carrierOnto L (U e))
  have hFG_c : Continuous F_G :=
    hΨ.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  let wt : (NonTreeIn4D Nc Nf hNf Λ → G) → ℝ := fun W_in ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β (extendTreeOne (patchNonTree hNf Λ W_in W_out))
  have hwt_c : Continuous wt :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
      (hpatch_c.prodMk continuous_const)).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp hpatch_c)
  let S_in := (fun W_in ↦ extendTreeOne (patchNonTree hNf Λ W_in W_out)) ⁻¹'
    regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
  have hSin_m : MeasurableSet S_in := hG_m.preimage hpatch_c.measurable
  have hi_on : Integrable (fun W_in ↦ wt W_in *
      (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator F_G
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    have heq : (fun W_in ↦ wt W_in *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator F_G
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))) =
        S_in.indicator
          (fun W_in ↦ wt W_in * F_G (extendTreeOne (patchNonTree hNf Λ W_in W_out))) := by
      funext W_in
      by_cases h : W_in ∈ S_in
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
            regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
            regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf := h
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hwt_c.mul (hFG_c.comp hpatch_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hSin_m
  have hi_off : Integrable (fun W_in ↦ wt W_in *
      (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator F_G
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    have heq : (fun W_in ↦ wt W_in *
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator F_G
            (extendTreeOne (patchNonTree hNf Λ W_in W_out))) =
        S_inᶜ.indicator
          (fun W_in ↦ wt W_in * F_G (extendTreeOne (patchNonTree hNf Λ W_in W_out))) := by
      funext W_in
      by_cases h : W_in ∈ S_inᶜ
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
            (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
      · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
            (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := h
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hwt_c.mul (hFG_c.comp hpatch_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hSin_m.compl
  have hsplit : regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β F_G Vc W_out =
      regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
          ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator F_G) Vc W_out +
        regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
          ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator F_G) Vc W_out := by
    unfold regTreeGaugeCondExpect
    rw [← add_div, ← integral_add hi_on hi_off]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_)
    dsimp only [wt]
    by_cases h : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
        regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
    · have hn : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := fun hc ↦ hc h
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem hn, mul_zero, add_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, mul_zero, zero_add]
  set E_box := boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc)
    (fun x_Λ ↦ Ψ (blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
      (embedRegChartVec L hNf Λ x_Λ)))
  have hlt_r : -r_sf < r_sf := by linarith
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ hr_pos hr_lt
  have hW_c : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vc) :=
    (hZbox_props W_out Vc).2
  have hΨ_x_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      Ψ (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ))) := by
    refine hΨ.comp (continuous_pi fun ef ↦ ?_)
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      exact continuous_const.mul
        ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
          ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ (continuous_apply _).comp
              (embedRegChartVec_laws L hNf Λ).1)))
    · simp_rw [dite_neg_cswo he]; exact continuous_const
  have hEbox_abs : |E_box| ≤ BG := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hm := boxProbExpect_mono hlt_r hW_c continuous_const hΨ_x_c
        (fun x _ ↦ (abs_le.mp (hΨ_b _)).1)
      rwa [boxProbExpect_const hlt_r hW_c (-BG)] at hm
    · have hm := boxProbExpect_mono hlt_r hW_c hΨ_x_c continuous_const
        (fun x _ ↦ (abs_le.mp (hΨ_b _)).2)
      rwa [boxProbExpect_const hlt_r hW_c BG] at hm
  have hoff_abs : |regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
        ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator F_G) Vc W_out| ≤
      BG * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out := by
    unfold regTreeGaugeCondExpect regOffChartRatio
    dsimp only [regTreeGaugeCondExpect]
    rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    have hi_one : Integrable (fun W_in ↦ wt W_in *
        (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ))
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
        (nonTreeInHaar4D G Nc Nf hNf Λ) := by
      have heq : (fun W_in ↦ wt W_in *
            (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne (patchNonTree hNf Λ W_in W_out))) = S_inᶜ.indicator wt := by
        funext W_in
        by_cases h : W_in ∈ S_inᶜ
        · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
              (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := h
          rw [Set.indicator_of_mem h', Set.indicator_of_mem h, mul_one]
        · have h' : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∉
              (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ := h
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h, mul_zero]
      rw [heq]
      exact (hwt_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hSin_m.compl
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono hi_off.norm (hi_one.const_mul BG) fun W_in ↦ ?_
    dsimp only [wt]
    have hwt_pos : 0 < wt W_in := mul_pos (stapledBlockKer_pos G hs a _ Vc) (Real.exp_pos _)
    by_cases h : extendTreeOne (patchNonTree hNf Λ W_in W_out) ∈
        (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hwt_pos, mul_comm BG]
      exact mul_le_mul_of_nonneg_left (hΨ_b _) hwt_pos.le
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, mul_zero, norm_zero]
  change |regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β F_G Vc W_out - E_box| ≤ _
  rw [hsplit, hrce]
  have halg : (regChartBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out * E_box +
        regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
          ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator F_G) Vc W_out) - E_box =
      (-(regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out)) * E_box +
        regTreeGaugeCondExpect G hNf Λ L.carrier.wilsonPlaq a β
          ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf)ᶜ.indicator F_G) Vc W_out := by
    have hw_eq : regChartBoxWeight L hNf Λ a β W_bg_Λ r_sf Vc W_out =
        1 - regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out := by linarith
    rw [hw_eq]; ring
  rw [halg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg hoff_nn]
  have hm1 : regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out * |E_box| ≤
      BG * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf Vc W_out :=
    (mul_le_mul_of_nonneg_left hEbox_abs hoff_nn).trans_eq (mul_comm _ _)
  linarith

private lemma cont_boxIterIntegral_param_cswo {Q : Type*} [TopologicalSpace Q] :
    ∀ (n : ℕ) (a_b b_b : ℝ) {h_j : Q → (Fin n → ℝ) → ℝ},
      Continuous (Function.uncurry h_j) →
      Continuous (fun q : Q ↦ boxIterIntegral n a_b b_b (h_j q))
  | 0, _, _, _, hhj => by
      dsimp only [boxIterIntegral]
      exact hhj.comp (continuous_id.prodMk continuous_const)
  | d + 1, a_b, b_b, h_j, hhj => by
      dsimp only [boxIterIntegral]
      let h_next : (Q × ℝ) → (Fin d → ℝ) → ℝ := fun r xs ↦ h_j r.1 (Fin.cons r.2 xs)
      have hh_next : Continuous (Function.uncurry h_next) := by
        refine hhj.comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ ?_))
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_snd.comp continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : Q) (t : ℝ) ↦ boxIterIntegral d a_b b_b (fun xs ↦ h_j q (Fin.cons t xs)))
        (cont_boxIterIntegral_param_cswo d a_b b_b hh_next) a_b b_b

private lemma continuous_regOffChartRatio_canonicalBg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    Continuous (fun q : (Link4D Nc → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
      regOffChartRatio L hNf Λ a β (fun u ↦ canonicalCoarseBg hNf q.1 u.1) r_sf q.1 q.2) := by
  have heq : (fun q : (Link4D Nc → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
        regOffChartRatio L hNf Λ a β (fun u ↦ canonicalCoarseBg hNf q.1 u.1) r_sf q.1 q.2) =
      fun q ↦ 1 - regChartBoxWeight L hNf Λ a β
        (fun u ↦ canonicalCoarseBg hNf q.1 u.1) r_sf q.1 q.2 := by
    funext q
    have hs := (regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ a β
      (fun u ↦ canonicalCoarseBg hNf q.1 u.1) hr_pos hr_lt q.1 q.2).2.2
    linarith
  rw [heq]
  refine continuous_const.sub ?_
  have hrw : (fun q : (Link4D Nc → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
        regChartBoxWeight L hNf Λ a β (fun u ↦ canonicalCoarseBg hNf q.1 u.1) r_sf q.1 q.2) =
      fun q ↦
        ((haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
          boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β
              (fun u ↦ canonicalCoarseBg hNf q.1 u.1) q.2 q.1 x_Λ))) /
        regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β q.1 q.2 := by
    funext q
    exact regChartBoxWeight_eq L hNf Λ a β (fun u ↦ canonicalCoarseBg hNf q.1 u.1)
      hr_pos hr_lt q.2 q.1
  rw [hrw]
  let P := (Link4D Nc → G) × (NonTreeOut4D Nc Nf hNf Λ → G)
  have hcan_c : Continuous (canonicalCoarseBg (G := G) hNf) := continuous_canonicalCoarseBg hNf
  have hbg_c : Continuous (fun q : P ↦
      nonTreeBgToGroupField L
        (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf q.1 u.1) q.2)) := by
    refine continuous_pi fun ef ↦ ?_
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      by_cases hw : fineBlock4D hNf ef.1 ∈ Λ
      · simp_rw [dite_pos_cswo hw]
        exact (continuous_carrierOnto L).comp
          ((continuous_apply (⟨ef, he⟩ : NonTreeLink4D Nc Nf)).comp (hcan_c.comp continuous_fst))
      · simp_rw [dite_neg_cswo hw]
        exact (continuous_carrierOnto L).comp
          ((continuous_apply (⟨⟨ef, he⟩, hw⟩ : NonTreeOut4D Nc Nf hNf Λ)).comp continuous_snd)
    · simp_rw [dite_neg_cswo he]; exact continuous_const
  have hU_jc : Continuous (fun p : P × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L
          (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1.1 u.1) p.1.2))
        (embedRegChartVec L hNf Λ p.2)) := by
    refine continuous_pi fun ef ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      exact (((continuous_apply ef).comp hbg_c).comp continuous_fst).mul
        ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
          ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ (continuous_apply _).comp
              ((embedRegChartVec_laws L hNf Λ).1.comp continuous_snd))))
    · simp_rw [dite_neg_cswo he, expEucl_zero, mul_one]
      exact ((continuous_apply ef).comp hbg_c).comp continuous_fst
  have hs_H : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hVH_c : Continuous (fun p : P × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      fun ℓ : Link4D Nc ↦ carrierOnto L (p.1.1 ℓ)) :=
    continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp
      ((continuous_apply ℓ).comp (continuous_fst.comp continuous_fst))
  have hW_jc : Continuous (fun p : P × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
      regStapledChartNegLogDensity L hNf Λ a β
        (fun u ↦ canonicalCoarseBg hNf p.1.1 u.1) p.1.2 p.1.1 p.2) := by
    unfold regStapledChartNegLogDensity stapledChartNegLogDensity wilsonAction4D
    have hker_jc : Continuous (fun p : P × (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
        stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1.1 u.1) p.1.2))
            (embedRegChartVec L hNf Λ p.2))
          (fun ℓ ↦ carrierOnto L (p.1.1 ℓ))) :=
      (CovariantStapledBlockGauge4D.continuous_stapledBlockKer (carrierRange L) hs_H a).comp
        (hU_jc.prodMk hVH_c)
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_H.comp ((continuous_plaquetteHolonomy4D (carrierRange L) q).comp hU_jc))).neg.sub
      (hker_jc.log (fun _ ↦ (stapledBlockKer_pos (carrierRange L) hs_H a _ _).ne'))).sub
      (continuous_finsetSum _ fun k _ ↦
        (continuous_const.max
          ((continuous_jacEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ (continuous_apply _).comp
                ((embedRegChartVec_laws L hNf Λ).1.comp continuous_snd))))).log
          (fun _ ↦ (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2) ^ (blockFibreLieDim L))
            (le_max_left _ _)).ne'))
  have hbox_c : Continuous (fun q : P ↦
      boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β
          (fun u ↦ canonicalCoarseBg hNf q.1 u.1) q.2 q.1 x_Λ))) :=
    cont_boxIterIntegral_param_cswo _ _ _ (Real.continuous_exp.comp hW_jc.neg)
  have hden_c : Continuous (fun q : P ↦
      regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β q.1 q.2) := by
    have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
      unfold nonTreeInHaar4D; infer_instance
    have hs_G : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
    have hpatch_jc : Continuous (fun p : P × (NonTreeIn4D Nc Nf hNf Λ → G) ↦
        extendTreeOne (patchNonTree hNf Λ p.2 p.1.2)) := by
      refine continuous_pi fun e ↦ ?_
      unfold extendTreeOne patchNonTree
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_cswo he]
        by_cases hw : fineBlock4D hNf e.1 ∈ Λ
        · simp_rw [dite_pos_cswo hw]
          exact (continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)).comp continuous_snd
        · simp_rw [dite_neg_cswo hw]
          exact (continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeOut4D Nc Nf hNf Λ)).comp
            (continuous_snd.comp continuous_fst)
      · simp_rw [dite_neg_cswo he]; exact continuous_const
    have hker_g : Continuous (fun p : P × (NonTreeIn4D Nc Nf hNf Λ → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ p.2 p.1.2)) p.1.1 *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ p.2 p.1.2))) :=
      ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs_G a).comp
        (hpatch_jc.prodMk (continuous_fst.comp continuous_fst))).mul
        ((continuous_wilsonBoltzmann4D G hs_G β).comp hpatch_jc)
    have hp := continuous_parametric_integral_of_continuous
      (μ := nonTreeInHaar4D G Nc Nf hNf Λ)
      (f := fun (q : P) (W_in : NonTreeIn4D Nc Nf hNf Λ → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (extendTreeOne (patchNonTree hNf Λ W_in q.2)) q.1 *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β
            (extendTreeOne (patchNonTree hNf Λ W_in q.2)))
      hker_g isCompact_univ
    simp only [Measure.restrict_univ] at hp
    exact hp
  exact (continuous_const.mul hbox_c).div hden_c fun q ↦
    (regTreeGaugePartition_pos_cswo hNf Λ L.carrier.continuous_wilsonPlaq a β q.1 q.2).ne'

private lemma measurableSet_regChartPair_cswo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc' Nf' : Fin 4 → ℕ} [∀ μ, NeZero (Nc' μ)] [∀ μ, NeZero (Nf' μ)]
    (hNf : ∀ μ : Fin 4, Nf' μ = 2 * Nc' μ)
    (Λ : Finset (Site4D Nc')) (r_sf : ℝ) :
    MeasurableSet
      { p : (Link4D Nc' → G) × (Link4D Nf' → G) |
        p.2 ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf } := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  have hbox_comp : IsCompact
      { x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf } := by
    let e := EuclideanSpace.equiv (Fin m) ℝ
    have himg : { x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf } =
        e.symm '' (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-r_sf) r_sf) := by
      ext x
      exact ⟨fun hx ↦ ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyeq⟩ i ↦ hyeq ▸ hy i (Set.mem_univ i)⟩
    rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous
  have hcube_cl : IsClosed (expCubeSet H hCl r_sf) :=
    (hbox_comp.image (continuous_expEucl H hCl)).isClosed
  have hcan_c : Continuous (canonicalCoarseBg (G := G) hNf) := continuous_canonicalCoarseBg hNf
  have hproj_c : Continuous (treeGaugeFixedNonTree (H_grp := G) hNf) :=
    (treeGaugeFixedNonTree_props G hNf).1
  have heq :
      { p : (Link4D Nc' → G) × (Link4D Nf' → G) |
        p.2 ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf } =
      ⋂ u : NonTreeIn4D Nc' Nf' hNf Λ,
        (fun p : (Link4D Nc' → G) × (Link4D Nf' → G) ↦
          (carrierOnto L (canonicalCoarseBg hNf p.1 u.1))⁻¹ *
            carrierOnto L (treeGaugeFixedNonTree hNf p.2 u.1)) ⁻¹' expCubeSet H hCl r_sf := by
    ext p
    change p.2 ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf ↔ _
    unfold regNonTreeChartEvent4D
    change (∀ u : NonTreeIn4D Nc' Nf' hNf Λ, _) ↔ _
    simp only [Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun u ↦ ⟨?_, ?_⟩
    · rintro ⟨g, hg, hmul⟩
      have hinv : (carrierOnto L (canonicalCoarseBg hNf p.1 u.1))⁻¹ *
          carrierOnto L (treeGaugeFixedNonTree hNf p.2 u.1) = g := by
        rw [← hmul, inv_mul_cancel_left]
      rwa [hinv]
    · intro hm; exact ⟨_, hm, mul_inv_cancel_left _ _⟩
  rw [heq]
  refine (isClosed_iInter fun u ↦ hcube_cl.preimage ?_).measurableSet
  exact (((continuous_carrierOnto L).comp
    ((continuous_apply u.1).comp (hcan_c.comp continuous_fst))).inv).mul
    ((continuous_carrierOnto L).comp
      ((continuous_apply u.1).comp (hproj_c.comp continuous_snd)))

private lemma opensMeasurableSpace_extPair_cswo
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc' Nf' : Fin 4 → ℕ} [∀ μ, NeZero (Nc' μ)] [∀ μ, NeZero (Nf' μ)]
    (hNf : ∀ μ : Fin 4, Nf' μ = 2 * Nc' μ)
    (Λ : Finset (Site4D Nc')) :
    OpensMeasurableSpace
      ((Link4D Nc' → G) × (NonTreeOut4D Nc' Nf' hNf Λ → G)) :=
  inferInstance

private lemma opensMeasurableSpace_stepPair_cswo
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc' Nf' : Fin 4 → ℕ) [∀ μ, NeZero (Nc' μ)] [∀ μ, NeZero (Nf' μ)] :
    OpensMeasurableSpace ((Link4D Nc' → G) × (Link4D Nf' → G)) :=
  inferInstance

private lemma fineHaar_slice_mul_regOffChartRatio_eq_cswo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc' Nf' : Fin 4 → ℕ} [∀ μ, NeZero (Nc' μ)] [∀ μ, NeZero (Nf' μ)]
    (hNf : ∀ μ : Fin 4, Nf' μ = 2 * Nc' μ)
    (a β₀ : ℝ) (Λ : Finset (Site4D Nc'))
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    {E_ext : Set ((Link4D Nc' → G) × (NonTreeOut4D Nc' Nf' hNf Λ → G))}
    (hE_ext : MeasurableSet E_ext)
    {χ_ext : (Link4D Nc' → G) × (NonTreeOut4D Nc' Nf' hNf Λ → G) → ℝ}
    (hχ_c : Continuous χ_ext)
    {M_χ : ℝ} (hMχ_nn : 0 ≤ M_χ) (hMχ : ∀ q, |χ_ext q| ≤ M_χ)
    (Vc : Link4D Nc' → G) :
    (∫ U : Link4D Nf' → G,
        (stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a U Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ U) *
          (E_ext.indicator χ_ext (Vc, regOutProj hNf Λ U) *
            regOffChartRatio L hNf Λ a β₀
              (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf Vc (regOutProj hNf Λ U))
        ∂linkHaar4D G Nf') =
      ∫ U : Link4D Nf' → G,
        (stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a U Vc *
          wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ U) *
          (E_ext.indicator χ_ext (Vc, regOutProj hNf Λ U) *
            (regNonTreeChartEvent4D L hNf Λ
              (fun u ↦ canonicalCoarseBg hNf Vc u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
        ∂linkHaar4D G Nf' := by
  have : OpensMeasurableSpace ((Link4D Nc' → G) × (NonTreeOut4D Nc' Nf' hNf Λ → G)) :=
    opensMeasurableSpace_extPair_cswo G hNf Λ
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hout_c : Continuous (regOutProj (G := G) hNf Λ) :=
    continuous_pi fun v ↦ (continuous_apply v.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hoff_c := continuous_regOffChartRatio_canonicalBg L hNf Λ a β₀ hr_pos hr_lt
  let S_reg := regNonTreeLinkSet hNf Λ
  let W_bg_Vc : NonTreeIn4D Nc' Nf' hNf Λ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
  let G_Vc := regNonTreeChartEvent4D L hNf Λ W_bg_Vc r_sf
  have hGVc_m : MeasurableSet G_Vc :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β₀ W_bg_Vc hr_pos hr_lt).1
  let B_Vc : (Link4D Nf' → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a U Vc *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ U
  have hBVc_c : Continuous B_Vc :=
    (continuous_stapledBlockKer_left G (Nf := Nf') (Nc := Nc') hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β₀)
  obtain ⟨M_B1, hMB1⟩ := isCompact_univ.exists_bound_of_continuousOn hBVc_c.continuousOn
  have hMB1_nn : 0 ≤ M_B1 := (norm_nonneg _).trans (hMB1 (fun _ ↦ 1) (Set.mem_univ _))
  let φ_l : (Link4D Nf' → G) → ℝ := fun U ↦
    E_ext.indicator χ_ext (Vc, regOutProj hNf Λ U) *
      regOffChartRatio L hNf Λ a β₀ W_bg_Vc r_sf Vc (regOutProj hNf Λ U)
  let φ_r : (Link4D Nf' → G) → ℝ := fun U ↦
    E_ext.indicator χ_ext (Vc, regOutProj hNf Λ U) *
      G_Vcᶜ.indicator (fun _ ↦ (1 : ℝ)) U
  have hvc_out_c : Continuous (fun U : Link4D Nf' → G ↦ (Vc, regOutProj hNf Λ U)) :=
    continuous_const.prodMk hout_c
  have hφl_m : Measurable φ_l :=
    ((hχ_c.measurable.indicator hE_ext).comp hvc_out_c.measurable).mul
      (hoff_c.comp hvc_out_c).measurable
  have hφr_m : Measurable φ_r :=
    ((hχ_c.measurable.indicator hE_ext).comp hvc_out_c.measurable).mul
      (measurable_const.indicator hGVc_m.compl)
  have hφl_b : ∀ U, |φ_l U| ≤ M_χ := fun U ↦ by
    dsimp only [φ_l]
    obtain ⟨hw_nn, hoff_nn, hw_sum⟩ := regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ
      a β₀ W_bg_Vc hr_pos hr_lt Vc (regOutProj hNf Λ U)
    have hoff_le1 : regOffChartRatio L hNf Λ a β₀ W_bg_Vc r_sf Vc (regOutProj hNf Λ U) ≤ 1 := by
      linarith only [hw_nn, hw_sum]
    rw [abs_mul, abs_of_nonneg hoff_nn]
    by_cases hp : (Vc, regOutProj hNf Λ U) ∈ E_ext
    · rw [Set.indicator_of_mem hp]
      exact (mul_le_of_le_one_right (abs_nonneg _) hoff_le1).trans (hMχ _)
    · rw [Set.indicator_of_notMem hp, abs_zero, zero_mul]; exact hMχ_nn
  have hφr_b : ∀ U, |φ_r U| ≤ M_χ := fun U ↦ by
    dsimp only [φ_r]; rw [abs_mul]
    have h1 : |E_ext.indicator χ_ext (Vc, regOutProj hNf Λ U)| ≤ M_χ := by
      by_cases h : (Vc, regOutProj hNf Λ U) ∈ E_ext
      · rw [Set.indicator_of_mem h]; exact hMχ _
      · rw [Set.indicator_of_notMem h, abs_zero]; exact hMχ_nn
    by_cases h2 : U ∈ G_Vcᶜ
    · rw [Set.indicator_of_mem h2, abs_one, mul_one]; exact h1
    · rw [Set.indicator_of_notMem h2, abs_zero, mul_zero]; exact hMχ_nn
  let e_split : (Link4D Nf' → G) ≃ᵐ
      (Subtype S_reg → G) × (Subtype (fun e ↦ ¬ S_reg e) → G) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D Nf' ↦ G) S_reg
  let μ_in := Measure.pi fun _ : Subtype S_reg ↦ probHaar G
  let μ_out := Measure.pi fun _ : Subtype (fun e ↦ ¬ S_reg e) ↦ probHaar G
  have hmp_in : MeasurePreserving e_split.symm (μ_in.prod μ_out) (linkHaar4D G Nf') := by
    unfold linkHaar4D
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D Nf' ↦ probHaar G) S_reg).symm
  have : IsProbabilityMeasure μ_in := inferInstance
  have : IsProbabilityMeasure μ_out := inferInstance
  have hpatch_eq : ∀ (u_in : Subtype S_reg → G) (u_out : Subtype (fun e ↦ ¬ S_reg e) → G),
      e_split.symm (u_in, u_out) =
        patchLinks S_reg u_in (e_split.symm (fun _ ↦ 1, u_out)) := by
    intro u_in u_out; funext e
    change (if h : S_reg e then u_in ⟨e, h⟩ else u_out ⟨e, h⟩) =
      patchLinks S_reg u_in (fun e' ↦ if h : S_reg e' then (1 : G) else u_out ⟨e', h⟩) e
    by_cases he : S_reg e
    · rw [dite_pos_cswo he, patchLinks_of_pos S_reg _ _ he]
    · rw [dite_neg_cswo he, patchLinks_of_neg S_reg _ _ he, dite_neg_cswo he]
  have hout_inv : ∀ (u_in : Subtype S_reg → G) (U : Link4D Nf' → G),
      regOutProj hNf Λ (patchLinks S_reg u_in U) = regOutProj hNf Λ U := by
    intro u_in U; funext v; unfold regOutProj
    rw [(treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ u_in U).2]
    unfold patchNonTree; rw [dite_neg_cswo v.2]; rfl
  have hint_pl : Integrable
      (fun q : (Subtype S_reg → G) × (Subtype (fun e ↦ ¬ S_reg e) → G) ↦
        B_Vc (e_split.symm q) * φ_l (e_split.symm q)) (μ_in.prod μ_out) := by
    refine Integrable.of_bound
      ((hBVc_c.measurable.mul hφl_m).comp e_split.symm.measurable).aestronglyMeasurable
      (M_B1 * M_χ) (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |B_Vc (e_split.symm q)| ≤ M_B1 := by
      simpa only [Real.norm_eq_abs] using hMB1 (e_split.symm q) (Set.mem_univ _)
    exact mul_le_mul hb1 (hφl_b _) (abs_nonneg _) hMB1_nn
  have hint_pr : Integrable
      (fun q : (Subtype S_reg → G) × (Subtype (fun e ↦ ¬ S_reg e) → G) ↦
        B_Vc (e_split.symm q) * φ_r (e_split.symm q)) (μ_in.prod μ_out) := by
    refine Integrable.of_bound
      ((hBVc_c.measurable.mul hφr_m).comp e_split.symm.measurable).aestronglyMeasurable
      (M_B1 * M_χ) (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |B_Vc (e_split.symm q)| ≤ M_B1 := by
      simpa only [Real.norm_eq_abs] using hMB1 (e_split.symm q) (Set.mem_univ _)
    exact mul_le_mul hb1 (hφr_b _) (abs_nonneg _) hMB1_nn
  change (∫ U, B_Vc U * φ_l U ∂linkHaar4D G Nf') = ∫ U, B_Vc U * φ_r U ∂linkHaar4D G Nf'
  rw [← hmp_in.map_eq, e_split.symm.measurableEmbedding.integral_map,
    e_split.symm.measurableEmbedding.integral_map,
    MeasureTheory.integral_prod_symm _ hint_pl, MeasureTheory.integral_prod_symm _ hint_pr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u_out ↦ ?_)
  dsimp only
  set U₀ := e_split.symm (fun _ ↦ 1, u_out)
  set W_out := regOutProj hNf Λ U₀
  have hlhs_slice : (∫ u_in : Subtype S_reg → G,
        B_Vc (e_split.symm (u_in, u_out)) * φ_l (e_split.symm (u_in, u_out)) ∂μ_in) =
      (E_ext.indicator χ_ext (Vc, W_out) *
        regOffChartRatio L hNf Λ a β₀ W_bg_Vc r_sf Vc W_out) *
        stepSetPartition G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a β₀ S_reg Vc U₀ := by
    have hfn : (fun u_in : Subtype S_reg → G ↦
          B_Vc (e_split.symm (u_in, u_out)) * φ_l (e_split.symm (u_in, u_out))) =
        fun u_in ↦
          (stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a
              (patchLinks S_reg u_in U₀) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ (patchLinks S_reg u_in U₀)) *
          (E_ext.indicator χ_ext (Vc, W_out) *
            regOffChartRatio L hNf Λ a β₀ W_bg_Vc r_sf Vc W_out) := by
      funext u_in; dsimp only [B_Vc, φ_l, W_out]
      rw [hpatch_eq u_in u_out, hout_inv u_in U₀]
    rw [hfn, integral_mul_const, mul_comm]; rfl
  have hrhs_slice : (∫ u_in : Subtype S_reg → G,
        B_Vc (e_split.symm (u_in, u_out)) * φ_r (e_split.symm (u_in, u_out)) ∂μ_in) =
      E_ext.indicator χ_ext (Vc, W_out) *
        (∫ u_in : Subtype S_reg → G,
          stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a
              (patchLinks S_reg u_in U₀) Vc *
            wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ (patchLinks S_reg u_in U₀) *
            G_Vcᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S_reg u_in U₀) ∂μ_in) := by
    have hfn : (fun u_in : Subtype S_reg → G ↦
          B_Vc (e_split.symm (u_in, u_out)) * φ_r (e_split.symm (u_in, u_out))) =
        fun u_in ↦
          E_ext.indicator χ_ext (Vc, W_out) *
            (stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a
                (patchLinks S_reg u_in U₀) Vc *
              wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ (patchLinks S_reg u_in U₀) *
              G_Vcᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S_reg u_in U₀)) := by
      funext u_in; dsimp only [B_Vc, φ_r, W_out, G_Vc, W_bg_Vc]
      rw [hpatch_eq u_in u_out, hout_inv u_in U₀]; ring
    rw [hfn, integral_const_mul]
  rw [hlhs_slice, hrhs_slice,
    stepSetPartition_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β₀ Vc U₀]
  have hred_off := stepSetCondExpect_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β₀
    (F := G_Vcᶜ.indicator fun _ ↦ (1 : ℝ))
    (fun g hg U' ↦ by
      have htg : treeGaugeFixedNonTree hNf (gaugeTransform4D g U') =
          treeGaugeFixedNonTree hNf U' :=
        (treeGaugeFixedNonTree_props G hNf).2.1 g hg U'
      have hmem : gaugeTransform4D g U' ∈ G_Vc ↔ U' ∈ G_Vc := by
        dsimp only [G_Vc, regNonTreeChartEvent4D]
        change (∀ u : NonTreeIn4D Nc' Nf' hNf Λ, _) ↔ ∀ u : NonTreeIn4D Nc' Nf' hNf Λ, _
        simp only [htg]
      by_cases h : U' ∈ G_Vc
      · have h1 : gaugeTransform4D g U' ∉ G_Vcᶜ := fun hc ↦ hc (hmem.mpr h)
        have h2 : U' ∉ G_Vcᶜ := fun hc ↦ hc h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have h1 : gaugeTransform4D g U' ∈ G_Vcᶜ := fun hc ↦ h (hmem.mp hc)
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h])
    Vc U₀
  unfold stepSetCondExpect at hred_off
  have hpart_eq := stepSetPartition_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β₀ Vc U₀
  unfold stepSetPartition at hpart_eq
  change (E_ext.indicator χ_ext (Vc, W_out) *
      regOffChartRatio L hNf Λ a β₀ W_bg_Vc r_sf Vc W_out) *
      regTreeGaugePartition G hNf Λ L.carrier.wilsonPlaq a β₀ Vc W_out = _
  have hZ_pos := regTreeGaugePartition_pos_cswo hNf Λ hs a β₀ Vc W_out
  unfold regOffChartRatio
  rw [← hred_off, hpart_eq, mul_assoc, div_mul_cancel₀ _ hZ_pos.ne']

private lemma oneStep_towerExpect_mul_regOffChartRatio_eq_cswo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc' : Fin 4 → ℕ) [∀ μ, NeZero (Nc' μ)]
    (hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc' μ = 2 * Nc' μ)
    (a β₀ : ℝ) (Λ : Finset (Site4D Nc'))
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    {E_ext : Set ((Link4D Nc' → G) × (NonTreeOut4D Nc' (scaleBox4D 1 Nc') hNf Λ → G))}
    (hE_ext : MeasurableSet E_ext)
    {χ_ext : (Link4D Nc' → G) × (NonTreeOut4D Nc' (scaleBox4D 1 Nc') hNf Λ → G) → ℝ}
    (hχ_c : Continuous χ_ext) :
    iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a) β₀ Nc' 1
        (fun p ↦
          E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
            regOffChartRatio L hNf Λ a β₀
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2)) =
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a) β₀ Nc' 1
        (fun p ↦
          E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
            (regNonTreeChartEvent4D L hNf Λ
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.2) := by
  let Nf' := scaleBox4D 1 Nc'
  have : OpensMeasurableSpace ((Link4D Nc' → G) × (NonTreeOut4D Nc' Nf' hNf Λ → G)) :=
    opensMeasurableSpace_extPair_cswo G hNf Λ
  have : OpensMeasurableSpace ((Link4D Nc' → G) × (Link4D Nf' → G)) :=
    opensMeasurableSpace_stepPair_cswo G Nc' Nf'
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hout_c : Continuous (regOutProj (G := G) hNf Λ) :=
    continuous_pi fun v ↦ (continuous_apply v.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hoff_c := continuous_regOffChartRatio_canonicalBg L hNf Λ a β₀ hr_pos hr_lt
  obtain ⟨M_χ, hMχ_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hχ_c.continuousOn
  have hMχ : ∀ q, |χ_ext q| ≤ M_χ := fun q ↦ by
    simpa only [Real.norm_eq_abs] using hMχ_raw q (Set.mem_univ q)
  have hMχ_nn : 0 ≤ M_χ := (abs_nonneg _).trans (hMχ (fun _ ↦ 1, fun _ ↦ 1))
  let P1 := (Link4D Nc' → G) × (Link4D Nf' → G)
  let Φ_lhs : P1 → ℝ := fun p ↦
    E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
      regOffChartRatio L hNf Λ a β₀
        (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2)
  have hpair_out_c : Continuous (fun p : P1 ↦ (p.1, regOutProj hNf Λ p.2)) :=
    continuous_fst.prodMk (hout_c.comp continuous_snd)
  have hΦ_lhs_m : Measurable Φ_lhs :=
    ((hχ_c.measurable.indicator hE_ext).comp hpair_out_c.measurable).mul
      (hoff_c.comp hpair_out_c).measurable
  have hΦ_lhs_b : ∀ p : P1, |Φ_lhs p| ≤ M_χ := fun p ↦ by
    dsimp only [Φ_lhs]
    obtain ⟨hw_nn, hoff_nn, hw_sum⟩ := regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ
      a β₀ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) hr_pos hr_lt p.1 (regOutProj hNf Λ p.2)
    have hoff_le1 : regOffChartRatio L hNf Λ a β₀
        (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2) ≤ 1 := by
      linarith only [hw_nn, hw_sum]
    rw [abs_mul, abs_of_nonneg hoff_nn]
    by_cases hp : (p.1, regOutProj hNf Λ p.2) ∈ E_ext
    · rw [Set.indicator_of_mem hp]
      exact (mul_le_of_le_one_right (abs_nonneg _) hoff_le1).trans (hMχ _)
    · rw [Set.indicator_of_notMem hp, abs_zero, zero_mul]; exact hMχ_nn
  let C_chart : Set P1 :=
    { p | p.2 ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf }
  have hC_chart_m : MeasurableSet C_chart := measurableSet_regChartPair_cswo L hNf Λ r_sf
  let Φ_rhs : P1 → ℝ := fun p ↦
    E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
      C_chartᶜ.indicator (fun _ ↦ (1 : ℝ)) p
  have hΦ_rhs_m : Measurable Φ_rhs :=
    ((hχ_c.measurable.indicator hE_ext).comp hpair_out_c.measurable).mul
      (measurable_const.indicator hC_chart_m.compl)
  have hΦ_rhs_b : ∀ p : P1, |Φ_rhs p| ≤ M_χ := fun p ↦ by
    dsimp only [Φ_rhs]; rw [abs_mul]
    have h1 : |E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2)| ≤ M_χ := by
      by_cases h : (p.1, regOutProj hNf Λ p.2) ∈ E_ext
      · rw [Set.indicator_of_mem h]; exact hMχ _
      · rw [Set.indicator_of_notMem h, abs_zero]; exact hMχ_nn
    by_cases h2 : p ∈ C_chartᶜ
    · rw [Set.indicator_of_mem h2, abs_one, mul_one]; exact h1
    · rw [Set.indicator_of_notMem h2, abs_zero, mul_zero]; exact hMχ_nn
  let μ_c := linkHaar4D G Nc'
  let μ_f := linkHaar4D G Nf'
  have : IsProbabilityMeasure μ_c := linkHaar4D_isProbabilityMeasure G Nc'
  have : IsProbabilityMeasure μ_f := linkHaar4D_isProbabilityMeasure G Nf'
  let B1 : P1 → ℝ := fun p ↦
    ((1 : ℝ) * stapledBlockKer G (Nf := Nf') (Nc := Nc') L.carrier.wilsonPlaq a p.2 p.1) *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ p.2
  have hB1_c : Continuous B1 :=
    (continuous_const.mul
      ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs a).comp
        (continuous_snd.prodMk continuous_fst))).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp continuous_snd)
  obtain ⟨M_B1, hMB1⟩ := isCompact_univ.exists_bound_of_continuousOn hB1_c.continuousOn
  have hMB1_nn : 0 ≤ M_B1 :=
    (norm_nonneg _).trans (hMB1 (fun _ ↦ 1, fun _ ↦ 1) (Set.mem_univ _))
  have hint_l : Integrable (fun p : P1 ↦ B1 p * Φ_lhs p) (μ_c.prod μ_f) := by
    refine Integrable.of_bound (hB1_c.measurable.mul hΦ_lhs_m).aestronglyMeasurable
      (M_B1 * M_χ) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |B1 p| ≤ M_B1 := by simpa only [Real.norm_eq_abs] using hMB1 p (Set.mem_univ p)
    exact mul_le_mul hb1 (hΦ_lhs_b p) (abs_nonneg _) hMB1_nn
  have hint_r : Integrable (fun p : P1 ↦ B1 p * Φ_rhs p) (μ_c.prod μ_f) := by
    refine Integrable.of_bound (hB1_c.measurable.mul hΦ_rhs_m).aestronglyMeasurable
      (M_B1 * M_χ) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |B1 p| ≤ M_B1 := by simpa only [Real.norm_eq_abs] using hMB1 p (Set.mem_univ p)
    exact mul_le_mul hb1 (hΦ_rhs_b p) (abs_nonneg _) hMB1_nn
  unfold iterTowerExpect4D
  congr 1
  change (∫ p : P1, B1 p * Φ_lhs p ∂(μ_c.prod μ_f)) =
    ∫ p : P1, B1 p * Φ_rhs p ∂(μ_c.prod μ_f)
  rw [MeasureTheory.integral_prod _ hint_l, MeasureTheory.integral_prod _ hint_r]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Vc ↦ ?_)
  dsimp only [B1, Φ_lhs, Φ_rhs]
  simp_rw [one_mul]
  exact fineHaar_slice_mul_regOffChartRatio_eq_cswo L hNf a β₀ Λ hr_pos hr_lt
    hE_ext hχ_c hMχ_nn hMχ Vc

/-- **`CSWO2` (`iterTowerExpect4D_mul_regOffChartRatio_eq_indicator`).**
    Exact measurable Fubini tower identity across any `(r + 1)`-rung ladder: for every measurable
    exterior event `E_ext` and continuous `χ_ext` on `(V_r, regOutProj U_top)`, integrating
    `(E_ext.indicator χ_ext) * regOffChartRatio` under `iterTowerExpect4D` equals the one-rung
    tower expectation of `(E_ext.indicator χ_ext) * (regNonTreeChartEvent4D ...)ᶜ.indicator 1`. -/
theorem iterTowerExpect4D_mul_regOffChartRatio_eq_indicator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Λ : Finset (Site4D (scaleBox4D r Nc)))
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    {E_ext : Set ((Link4D (scaleBox4D r Nc) → G) ×
      (NonTreeOut4D (scaleBox4D r Nc) (scaleBox4D (r + 1) Nc) (ladderDouble r Nc) Λ → G))}
    (hE_ext : MeasurableSet E_ext)
    {χ_ext : (Link4D (scaleBox4D r Nc) → G) ×
      (NonTreeOut4D (scaleBox4D r Nc) (scaleBox4D (r + 1) Nc) (ladderDouble r Nc) Λ → G) → ℝ}
    (hχ_c : Continuous χ_ext) :
    let hNf := ladderDouble r Nc
    iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc (r + 1)
        (fun tr ↦
          let p := topStepPairOfTower r tr
          E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
            regOffChartRatio L hNf Λ (aSeq r) β₀
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2)) =
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ aSeq r) β₀ (scaleBox4D r Nc) 1
        (fun p ↦
          E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
            (regNonTreeChartEvent4D L hNf Λ
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.2) := by
  intro hNf
  have : OpensMeasurableSpace
      ((Link4D (scaleBox4D r Nc) → G) ×
        (NonTreeOut4D (scaleBox4D r Nc) (scaleBox4D (r + 1) Nc) hNf Λ → G)) :=
    opensMeasurableSpace_extPair_cswo G hNf Λ
  have : OpensMeasurableSpace (ScaleTower4D G (scaleBox4D r Nc) 1) :=
    opensMeasurableSpace_stepPair_cswo G (scaleBox4D r Nc) (scaleBox4D 1 (scaleBox4D r Nc))
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hout_c : Continuous (regOutProj (G := G) hNf Λ) :=
    continuous_pi fun v ↦ (continuous_apply v.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hoff_c := continuous_regOffChartRatio_canonicalBg L hNf Λ (aSeq r) β₀ hr_pos hr_lt
  obtain ⟨M_χ, hMχ⟩ := isCompact_univ.exists_bound_of_continuousOn hχ_c.continuousOn
  have hMχ_nn : 0 ≤ M_χ :=
    (norm_nonneg _).trans (hMχ (fun _ ↦ 1, fun _ ↦ 1) (Set.mem_univ _))
  let Φ_lhs : ScaleTower4D G (scaleBox4D r Nc) 1 → ℝ := fun p ↦
    E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
      regOffChartRatio L hNf Λ (aSeq r) β₀
        (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2)
  have hpair_out_c : Continuous
      (fun p : ScaleTower4D G (scaleBox4D r Nc) 1 ↦ (p.1, regOutProj hNf Λ p.2)) :=
    continuous_fst.prodMk (hout_c.comp continuous_snd)
  have hΦ_lhs_m : Measurable Φ_lhs :=
    ((hχ_c.measurable.indicator hE_ext).comp hpair_out_c.measurable).mul
      (hoff_c.comp hpair_out_c).measurable
  have hΦ_lhs_b : ∀ p : ScaleTower4D G (scaleBox4D r Nc) 1, |Φ_lhs p| ≤ M_χ := fun p ↦ by
    dsimp only [Φ_lhs]
    obtain ⟨hw_nn, hoff_nn, hw_sum⟩ := regChartBoxWeight_add_regOffChartRatio_eq_one L hNf Λ
      (aSeq r) β₀ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) hr_pos hr_lt p.1 (regOutProj hNf Λ p.2)
    have hoff_le1 : regOffChartRatio L hNf Λ (aSeq r) β₀
        (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2) ≤ 1 := by
      linarith only [hw_nn, hw_sum]
    rw [abs_mul, abs_of_nonneg hoff_nn]
    by_cases hp : (p.1, regOutProj hNf Λ p.2) ∈ E_ext
    · rw [Set.indicator_of_mem hp]
      have hb : |χ_ext (p.1, regOutProj hNf Λ p.2)| ≤ M_χ := by
        simpa only [Real.norm_eq_abs] using hMχ _ (Set.mem_univ _)
      exact (mul_le_of_le_one_right (abs_nonneg _) hoff_le1).trans hb
    · rw [Set.indicator_of_notMem hp, abs_zero, zero_mul]
      exact hMχ_nn
  rw [iterTowerExpect4D_topStep_bddMeasurable_eq G hs aSeq β₀ Nc r hΦ_lhs_m hΦ_lhs_b]
  exact oneStep_towerExpect_mul_regOffChartRatio_eq_cswo L (scaleBox4D r Nc) hNf (aSeq r) β₀ Λ
    hr_pos hr_lt hE_ext hχ_c

/-- **`CSWO2` (`iterTowerExpect4D_cleanCollar_offChartRatio_le`).**
    Volume-free (`|Nc|`-free) bound on the `(r + 1)`-rung ladder expectation of
    `(E_ext.indicator χ_ext) * regOffChartRatio` (`0 ≤ χ_ext ≤ M_χ`): bounded strictly by
    `M_χ * ((regCollarBlocks (scaleBox4D r Nc) 3 Λ).card : ℝ) * C_lf * exp(-c_lf * β₀)`. -/
theorem iterTowerExpect4D_cleanCollar_offChartRatio_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
        (aSeq : ℕ → ℝ) (Λ : Finset (Site4D (scaleBox4D r Nc)))
        {β₀ r_sf M_χ : ℝ},
        1 ≤ β₀ → aSeq r = a_ker * β₀ →
        0 < r_sf → 0 ≤ M_χ →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
          haarChartRadius (carrierRange L) (isClosed_carrierRange L) →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        ∀ {E_ext : Set ((Link4D (scaleBox4D r Nc) → G) ×
            (NonTreeOut4D (scaleBox4D r Nc) (scaleBox4D (r + 1) Nc) (ladderDouble r Nc) Λ → G))}
          (_hE_ext : MeasurableSet E_ext)
          {χ_ext : (Link4D (scaleBox4D r Nc) → G) ×
            (NonTreeOut4D (scaleBox4D r Nc) (scaleBox4D (r + 1) Nc)
              (ladderDouble r Nc) Λ → G) → ℝ}
          (_hχ_c : Continuous χ_ext)
          (_hχ_nn : ∀ q, 0 ≤ χ_ext q)
          (_hχ_b : ∀ q, χ_ext q ≤ M_χ),
          let hNf := ladderDouble r Nc
          iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc (r + 1)
            (fun tr ↦
              let p := topStepPairOfTower r tr
              E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
                regOffChartRatio L hNf Λ (aSeq r) β₀
                  (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf p.1 (regOutProj hNf Λ p.2)) ≤
            M_χ * (((regCollarBlocks (scaleBox4D r Nc) 3 Λ).card : ℝ) * C_lf *
              Real.exp (-c_lf * β₀)) := by
  obtain ⟨C_lf, c_lf, hClf_pos, hclf_pos, hcol⟩ :=
    iterTowerExpect4D_localCollarGoodEvent_compl_le L ha hδf hδw h512
  refine ⟨C_lf, c_lf, hClf_pos, hclf_pos,
    fun Nc _ r aSeq Λ {β₀ r_sf M_χ} hβ1 ha_r hr_pos hMχ hr_lt hdel hrsf
      {E_ext} hE_ext {χ_ext} hχ_c hχ_nn hχ_b ↦ ?_⟩
  intro hNf
  rw [iterTowerExpect4D_mul_regOffChartRatio_eq_indicator L aSeq β₀ Nc r Λ hr_pos hr_lt hE_ext hχ_c,
    ha_r]
  let Nc' := scaleBox4D r Nc
  let Nf' := scaleBox4D (r + 1) Nc
  set ε_link := Real.sqrt (6112 * δ_f + 8 * δ_w)
  let r_plaq : ℝ := (7 / 2 : ℝ) * ε_link
  let r_align : ℝ := 5 * ε_link
  let E_pat : Set (ScaleTower4D G Nc' 1) :=
    regPatchedCollarEvent L (Nf := Nf') hNf Λ r_sf r_plaq r_align
  have hEp_m : MeasurableSet E_pat :=
    measurableSet_regPatchedCollarEvent L (Nf := Nf') hNf Λ r_sf r_plaq r_align
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have : IsProbabilityMeasure (towerHaar4D G Nc' 1) := instIsProbTowerHaar4D G Nc' 1
  have hZ_pos : 0 < wilsonPartition4D G L.carrier.wilsonPlaq β₀ (scaleBox4D 1 Nc') :=
    wilsonPartition4D_pos G hs β₀ (scaleBox4D 1 Nc')
  have hB_c : Continuous
      (iterTowerBoltzmann4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1) :=
    (continuous_iterTowerKerProd G hs (fun _ ↦ a_ker * β₀) Nc' 1).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig 1))
  obtain ⟨M_B, hMB⟩ := isCompact_univ.exists_bound_of_continuousOn hB_c.continuousOn
  have hMB_nn : 0 ≤ M_B :=
    (norm_nonneg _).trans (hMB (towerOne G Nc' 1) (Set.mem_univ _))
  have hout_c : Continuous (regOutProj (G := G) hNf Λ) :=
    continuous_pi fun v ↦ (continuous_apply v.1).comp (treeGaugeFixedNonTree_props G hNf).1
  have hpair_m : Measurable (fun p : ScaleTower4D G Nc' 1 ↦ (p.1, regOutProj hNf Λ p.2)) :=
    measurable_fst.prodMk (hout_c.measurable.comp measurable_snd)
  let C_chart : Set (ScaleTower4D G Nc' 1) :=
    { p | p.2 ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf }
  have hC_chart_m : MeasurableSet C_chart :=
    measurableSet_regChartPair_cswo L (Nc' := Nc') (Nf' := Nf') hNf Λ r_sf
  have hsub_compl : C_chartᶜ ⊆ E_patᶜ := fun p hp hpat ↦ hp hpat.1
  let f_lhs : ScaleTower4D G Nc' 1 → ℝ := fun p ↦
    iterTowerBoltzmann4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1 p *
      (E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
        C_chartᶜ.indicator (fun _ ↦ (1 : ℝ)) p)
  have hf_lhs_m : Measurable f_lhs :=
    hB_c.measurable.mul (((hχ_c.measurable.indicator hE_ext).comp hpair_m).mul
      (measurable_const.indicator hC_chart_m.compl))
  have hint_lhs : Integrable f_lhs (towerHaar4D G Nc' 1) := by
    refine Integrable.of_bound hf_lhs_m.aestronglyMeasurable (M_B * M_χ)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [f_lhs]
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |iterTowerBoltzmann4D G L.carrier.wilsonPlaq
        (fun _ ↦ a_ker * β₀) β₀ Nc' 1 p| ≤ M_B := by
      simpa only [Real.norm_eq_abs] using hMB p (Set.mem_univ p)
    have hb2 : |E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
        C_chartᶜ.indicator (fun _ ↦ (1 : ℝ)) p| ≤ M_χ := by
      rw [abs_mul]
      have h1 : |E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2)| ≤ M_χ := by
        by_cases h : (p.1, regOutProj hNf Λ p.2) ∈ E_ext
        · rw [Set.indicator_of_mem h, abs_of_nonneg (hχ_nn _)]; exact hχ_b _
        · rw [Set.indicator_of_notMem h, abs_zero]; exact hMχ
      by_cases h2 : p ∈ C_chartᶜ
      · rw [Set.indicator_of_mem h2, abs_one, mul_one]; exact h1
      · rw [Set.indicator_of_notMem h2, abs_zero, mul_zero]; exact hMχ
    exact mul_le_mul hb1 hb2 (abs_nonneg _) hMB_nn
  have hint_pat : Integrable (fun p : ScaleTower4D G Nc' 1 ↦
      iterTowerBoltzmann4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1 p *
        E_patᶜ.indicator (fun _ ↦ (1 : ℝ)) p) (towerHaar4D G Nc' 1) := by
    have heq : (fun p : ScaleTower4D G Nc' 1 ↦
          iterTowerBoltzmann4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1 p *
            E_patᶜ.indicator (fun _ ↦ (1 : ℝ)) p) =
        E_patᶜ.indicator
          (iterTowerBoltzmann4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1) := by
      funext p
      by_cases h : p ∈ E_patᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEp_m.compl
  have hmono : iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1
        (fun p ↦ E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) *
          (regNonTreeChartEvent4D L hNf Λ
            (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.2) ≤
      M_χ * iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc' 1
        (E_patᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold iterTowerExpect4D
    rw [iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ a_ker * β₀) β₀ Nc' 1, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    change (∫ p : ScaleTower4D G Nc' 1, f_lhs p ∂towerHaar4D G Nc' 1) ≤ _
    refine MeasureTheory.integral_mono hint_lhs (hint_pat.const_mul M_χ) fun p ↦ ?_
    dsimp only [f_lhs]
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G L.carrier.wilsonPlaq
        (fun _ ↦ a_ker * β₀) β₀ Nc' 1 p :=
      (mul_pos (iterTowerKerProd_pos G hs (fun _ ↦ a_ker * β₀) Nc' 1 p) (Real.exp_pos _)).le
    have hχ_ind_le : E_ext.indicator χ_ext (p.1, regOutProj hNf Λ p.2) ≤ M_χ := by
      by_cases h : (p.1, regOutProj hNf Λ p.2) ∈ E_ext
      · rw [Set.indicator_of_mem h]; exact hχ_b _
      · rw [Set.indicator_of_notMem h]; exact hMχ
    by_cases hp : p ∈ C_chartᶜ
    · have hp_pat : p ∈ E_patᶜ := hsub_compl hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp_pat, mul_one, mul_one,
        mul_comm M_χ]
      exact mul_le_mul_of_nonneg_left hχ_ind_le hB_nn
    · rw [Set.indicator_of_notMem hp, mul_zero, mul_zero]
      by_cases hp_pat : p ∈ E_patᶜ
      · rw [Set.indicator_of_mem hp_pat, mul_one]; exact mul_nonneg hMχ hB_nn
      · rw [Set.indicator_of_notMem hp_pat, mul_zero, mul_zero]
  have hcol_bd := hcol Nc' Λ (r_sf := r_sf) (r_plaq := r_plaq) (r_align := r_align) hdel hrsf
    (by dsimp only [r_plaq, ε_link]; linarith)
    (by dsimp only [r_align, ε_link]; linarith) hβ1
  exact hmono.trans (mul_le_mul_of_nonneg_left hcol_bd hMχ)

/-! ## Section 3. Curved plaquette-dial regional midpoint strong convexity and tilt sandwich -/

/-- Positive plaquette-dial tilt radius `sharpNonTreeCoercivityConst a_ker / (65536 * L.repDim)`
    within which `regTiltedStapledChartNegLogDensity` retains half of its full curved midpoint
    strong-convexity modulus (`0 < tiltRadius4D L a_ker`, free of `β`, `Λ`, and `|Nc|`). -/
def tiltRadius4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_ker : ℝ) : ℝ :=
  sharpNonTreeCoercivityConst a_ker / (65536 * (L.repDim : ℝ))

/-- **`CSWO3` (`tiltRadius4D_pos`).**
    Positivity of `tiltRadius4D L a_ker` for every `0 < a_ker`. -/
theorem tiltRadius4D_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {a_ker : ℝ} (ha : 0 < a_ker) :
    0 < tiltRadius4D L a_ker := by
  unfold tiltRadius4D sharpNonTreeCoercivityConst
  have hd_ge2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  exact div_pos (lt_min (by norm_num) (div_pos ha (by norm_num))) (by positivity)

/-- Local plaquette pickup on the regional chart cube `[-r_sf, r_sf] ^ {regBlockFibreDim L hNf Λ}`
    weighted by `β * η p`. -/
def regPlaqTiltPickup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (β : ℝ) (η : Plaquette4D Nf → ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  β * ∑ p : Plaquette4D Nf, η p *
    ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D
      (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ)) p))

/-- Curved regional chart negative log-density perturbed by a square-varying plaquette dial `δw`. -/
def regTiltedStapledChartNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (δw : Plaquette4D Nf → ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ +
    regPlaqTiltPickup L hNf Λ β δw W_bg_Λ W_out x_Λ

private lemma frobNorm_conjTranspose_cswo {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (Aᴴ) = frobNorm A := by
  have hsq : frobNorm (Aᴴ) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

private lemma unitary_prod_midpoint_diff_le_cswo {d : ℕ}
    {Ap Am Bp Bm : Matrix (Fin d) (Fin d) ℂ}
    (A0 B0 : unitaryGroup (Fin d) ℂ)
    {d1A d2A d1B d2B : ℝ}
    (h2A1 : d2A ≤ 1) (h2B1 : d2B ≤ 1)
    (h1A : frobNorm ((1 / 2 : ℝ) • (Ap - Am)) ≤ d1A)
    (h2A : frobNorm ((1 / 2 : ℝ) • (Ap + Am) - A0.1) ≤ d2A)
    (h1B : frobNorm ((1 / 2 : ℝ) • (Bp - Bm)) ≤ d1B)
    (h2B : frobNorm ((1 / 2 : ℝ) • (Bp + Bm) - B0.1) ≤ d2B) :
    frobNorm ((1 / 2 : ℝ) • (Ap * Bp - Am * Bm)) ≤ 2 * (d1A + d1B) ∧
    frobNorm ((1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - (A0 * B0).1) ≤
      d2A + d2B + d2A * d2B + d1A * d1B := by
  have hd1A_nn : 0 ≤ d1A := (frobNorm_nonneg _).trans h1A
  have hd2A_nn : 0 ≤ d2A := (frobNorm_nonneg _).trans h2A
  set uA1 := (1 / 2 : ℝ) • (Ap - Am)
  set uA2 := (1 / 2 : ℝ) • (Ap + Am) - A0.1
  set uB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set uB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0.1
  have hAp : Ap = (A0.1 + uA2) + uA1 := by
    ext i j; dsimp only [uA1, uA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hAm : Am = (A0.1 + uA2) - uA1 := by
    ext i j; dsimp only [uA1, uA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBp : Bp = (B0.1 + uB2) + uB1 := by
    ext i j; dsimp only [uB1, uB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBm : Bm = (B0.1 + uB2) - uB1 := by
    ext i j; dsimp only [uB1, uB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hid1 : (1 / 2 : ℝ) • (Ap * Bp - Am * Bm) =
      A0.1 * uB1 + uA2 * uB1 + uA1 * B0.1 + uA1 * uB2 := by
    conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hid2 : (1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - (A0 * B0).1 =
      uA2 * B0.1 + A0.1 * uB2 + uA2 * uB2 + uA1 * uB1 := by
    change (1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0.1 * B0.1 = _
    conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [hid1]
    have t1 : frobNorm (A0.1 * uB1) ≤ d1B := by rw [frobNorm_unitary_mul_left A0 uB1]; exact h1B
    have t2 : frobNorm (uA2 * uB1) ≤ d1B :=
      (frobNorm_mul_le uA2 uB1).trans
        ((mul_le_mul (h2A.trans h2A1) h1B (frobNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have t3 : frobNorm (uA1 * B0.1) ≤ d1A := by rw [frobNorm_unitary_mul_right uA1 B0]; exact h1A
    have t4 : frobNorm (uA1 * uB2) ≤ d1A :=
      (frobNorm_mul_le uA1 uB2).trans
        ((mul_le_mul h1A (h2B.trans h2B1) (frobNorm_nonneg _) hd1A_nn).trans_eq (mul_one _))
    have u1 := frobNorm_add_le (A0.1 * uB1 + uA2 * uB1 + uA1 * B0.1) (uA1 * uB2)
    have u2 := frobNorm_add_le (A0.1 * uB1 + uA2 * uB1) (uA1 * B0.1)
    have u3 := frobNorm_add_le (A0.1 * uB1) (uA2 * uB1)
    linarith
  · rw [hid2]
    have q1 : frobNorm (uA2 * B0.1) ≤ d2A := by rw [frobNorm_unitary_mul_right uA2 B0]; exact h2A
    have q2 : frobNorm (A0.1 * uB2) ≤ d2B := by rw [frobNorm_unitary_mul_left A0 uB2]; exact h2B
    have q3 : frobNorm (uA2 * uB2) ≤ d2A * d2B :=
      (frobNorm_mul_le uA2 uB2).trans (mul_le_mul h2A h2B (frobNorm_nonneg _) hd2A_nn)
    have q4 : frobNorm (uA1 * uB1) ≤ d1A * d1B :=
      (frobNorm_mul_le uA1 uB1).trans (mul_le_mul h1A h1B (frobNorm_nonneg _) hd1A_nn)
    have v1 := frobNorm_add_le (uA2 * B0.1 + A0.1 * uB2 + uA2 * uB2) (uA1 * uB1)
    have v2 := frobNorm_add_le (uA2 * B0.1 + A0.1 * uB2) (uA2 * uB2)
    have v3 := frobNorm_add_le (uA2 * B0.1) (A0.1 * uB2)
    linarith

private lemma single_link_unitary_midpoint_le_cswo {d : ℕ}
    (V_u E0_u : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ}
    (hE0 : E0_u.1 = NormedSpace.exp M)
    (hM : frobNorm M ≤ 1 / 10) (hH : frobNorm H ≤ 1 / 10) :
    (frobNorm ((1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) -
        V_u.1 * NormedSpace.exp (M - H))) ≤ 2 * frobNorm H ∧
      frobNorm ((1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) +
        V_u.1 * NormedSpace.exp (M - H)) - (V_u * E0_u).1) ≤ 4 * frobNorm H ^ 2) ∧
    (frobNorm ((1 / 2 : ℝ) •
        (((V_u.1 * NormedSpace.exp (M + H))ᴴ) - ((V_u.1 * NormedSpace.exp (M - H))ᴴ))) ≤
        2 * frobNorm H ∧
      frobNorm ((1 / 2 : ℝ) •
        (((V_u.1 * NormedSpace.exp (M + H))ᴴ) + ((V_u.1 * NormedSpace.exp (M - H))ᴴ)) -
        ((V_u * E0_u)⁻¹ : unitaryGroup (Fin d) ℂ).1) ≤ 4 * frobNorm H ^ 2) := by
  have h1 : frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H))) ≤
      2 * frobNorm H := by
    have hsum : frobNorm (M + H) + frobNorm (M - H) ≤ 1 / 2 := by
      have a1 := frobNorm_add_le M H
      have a2 := frobNorm_sub_le M H
      linarith
    have hlip := frobNorm_exp_sub_exp_le hsum
    have hdiff : (M + H) - (M - H) = (2 : ℝ) • H := by rw [two_smul]; abel
    rw [hdiff, frobNorm_smul, abs_of_pos zero_lt_two] at hlip
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have h2 : frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
      E0_u.1) ≤ 4 * frobNorm H ^ 2 := by
    have hp := exp_add_sub_first_order_le hM hH
    have hm := exp_add_sub_first_order_le hM (by rwa [frobNorm_neg] : frobNorm (-H) ≤ 1 / 10)
    rw [frobNorm_neg] at hm
    set Rp := NormedSpace.exp (-M) * NormedSpace.exp (M + H) - 1 - adIntegral M H
    set Rm := NormedSpace.exp (-M) * NormedSpace.exp (M + (-H)) - 1 - adIntegral M (-H)
    have hid : (1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) - E0_u.1 =
        E0_u.1 * ((1 / 2 : ℝ) • (Rp + Rm)) := by
      have had_neg : adIntegral M (-H) = -adIntegral M H := by
        have hn : (-H) = (-1 : ℝ) • H := by simp
        rw [hn, adIntegral_smul, neg_one_smul]
      have hRpRm : Rp + Rm =
          NormedSpace.exp (-M) * NormedSpace.exp (M + H) +
            NormedSpace.exp (-M) * NormedSpace.exp (M - H) - 1 - 1 := by
        dsimp only [Rp, Rm]
        rw [had_neg, ← sub_eq_add_neg M H]
        abel
      rw [hE0, hRpRm, Matrix.mul_smul]
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        exp_mul_exp_neg M, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid, frobNorm_unitary_mul_left E0_u, frobNorm_smul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri := frobNorm_add_le Rp Rm
    linarith
  have hfwd1 : frobNorm ((1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) -
      V_u.1 * NormedSpace.exp (M - H))) ≤ 2 * frobNorm H := by
    rw [← Matrix.mul_sub, ← Matrix.mul_smul, frobNorm_unitary_mul_left V_u]
    exact h1
  have hfwd2 : frobNorm ((1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) +
      V_u.1 * NormedSpace.exp (M - H)) - (V_u * E0_u).1) ≤ 4 * frobNorm H ^ 2 := by
    have heq : (1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) +
        V_u.1 * NormedSpace.exp (M - H)) - (V_u * E0_u).1 =
        V_u.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) - E0_u.1) := by
      change _ - V_u.1 * E0_u.1 = _
      rw [← Matrix.mul_add, ← Matrix.mul_smul, Matrix.mul_sub]
    rw [heq, frobNorm_unitary_mul_left V_u]
    exact h2
  refine ⟨⟨hfwd1, hfwd2⟩, ⟨?_, ?_⟩⟩
  · have hst : (1 / 2 : ℝ) • (((V_u.1 * NormedSpace.exp (M + H))ᴴ) -
        ((V_u.1 * NormedSpace.exp (M - H))ᴴ)) =
        ((1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) -
          V_u.1 * NormedSpace.exp (M - H)))ᴴ := by
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub]
    rw [hst, frobNorm_conjTranspose_cswo]
    exact hfwd1
  · have hst : (1 / 2 : ℝ) • (((V_u.1 * NormedSpace.exp (M + H))ᴴ) +
        ((V_u.1 * NormedSpace.exp (M - H))ᴴ)) -
        ((V_u * E0_u)⁻¹ : unitaryGroup (Fin d) ℂ).1 =
        ((1 / 2 : ℝ) • (V_u.1 * NormedSpace.exp (M + H) +
          V_u.1 * NormedSpace.exp (M - H)) - (V_u * E0_u).1)ᴴ := by
      change _ - ((V_u * E0_u).1)ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_add]
    rw [hst, frobNorm_conjTranspose_cswo]
    exact hfwd2

private lemma plaquette_four_corner_sum_le_twentyFour_cswo
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {f : Link4D Nf → ℝ} (hf : ∀ e, 0 ≤ f e) :
    (∑ p : Plaquette4D Nf,
      (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, f e := by
  let shiftEqv : Fin 4 → Site4D Nf ≃ Site4D Nf := fun μ ↦
    { toFun := fun y ↦ shiftSite4D y μ
      invFun := fun y ↦ Function.update y μ (y μ - 1)
      left_inv := fun y ↦ by
        unfold shiftSite4D
        simp only [Function.update_self, Function.update_idem, add_sub_cancel_right,
          Function.update_eq_self]
      right_inv := fun y ↦ by
        unfold shiftSite4D
        simp only [Function.update_self, Function.update_idem, sub_add_cancel,
          Function.update_eq_self] }
  have hdir_le : ∀ μ : Fin 4, (∑ y : Site4D Nf, f (y, μ)) ≤ ∑ e : Link4D Nf, f e := fun μ ↦ by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun y _ ↦
      Finset.single_le_sum (fun ν _ ↦ hf (y, ν)) (Finset.mem_univ μ)
  have hshift_le : ∀ μ ν : Fin 4,
      (∑ y : Site4D Nf, f (shiftSite4D y μ, ν)) ≤ ∑ e : Link4D Nf, f e := fun μ ν ↦ by
    have heq : (∑ y : Site4D Nf, f (shiftSite4D y μ, ν)) = ∑ y : Site4D Nf, f (y, ν) :=
      Equiv.sum_comp (shiftEqv μ) (fun y ↦ f (y, ν))
    rw [heq]; exact hdir_le ν
  have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2)))
      ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, 4 * (∑ e : Link4D Nf, f e) := by
        refine Finset.sum_le_sum fun pq _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hdir_le pq.1.1, hshift_le pq.1.1 pq.1.2, hshift_le pq.1.2 pq.1.1,
          hdir_le pq.1.2]
    _ = 24 * ∑ e : Link4D Nf, f e := by
        simp only [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma abs_re_trace_le_sqrt_dim_mul_frobNorm_cswo {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace A).re| ≤ Real.sqrt (d : ℝ) * frobNorm A := by
  have hfrob : (Matrix.trace A).re = frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A := by
    unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hfrob]
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : A = 0 := Subsingleton.elim _ _
    simp [h0, frobInner, frobNorm]
  · have h1_ne : (1 : Matrix (Fin d) (Fin d) ℂ) ≠ 0 := by
      intro h0
      have htr : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by rw [h0, Matrix.trace_zero]
      rw [Matrix.trace_one, Fintype.card_fin] at htr
      exact hd0 (Nat.cast_eq_zero.mp htr)
    have hp : 0 < frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := frobNorm_pos_iff.mpr h1_ne
    let t : ℝ := frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A /
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2
    have hnn : 0 ≤ frobInner (A - t • (1 : Matrix (Fin d) (Fin d) ℂ))
        (A - t • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm A 1, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm A ^ 2 - t * frobInner 1 A -
          (t * frobInner 1 A - t * (t * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2)) =
        frobNorm A ^ 2 - (frobInner 1 A) ^ 2 /
          frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 := by
      dsimp [t]; field_simp [hp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)))
    have hdiv : (frobNorm A ^ 2 - (frobInner 1 A) ^ 2 /
          frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2) *
          frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 =
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 * frobNorm A ^ 2 -
          (frobInner 1 A) ^ 2 := by
      field_simp [hp.ne']
    have h1_sq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
      rw [← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      exact Complex.natCast_re d
    have h0 : 0 ≤ (d : ℝ) * frobNorm A ^ 2 -
        (frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A) ^ 2 := by
      rw [← h1_sq, ← hdiv]; exact hmul
    have hsq : |frobInner (1 : Matrix (Fin d) (Fin d) ℂ) A| ^ 2 ≤
        (Real.sqrt (d : ℝ) * frobNorm A) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg A))).2

private lemma abs_re_trace_le_dim_mul_frobNorm_cswo {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace A).re| ≤ (d : ℝ) * frobNorm A := by
  refine (abs_re_trace_le_sqrt_dim_mul_frobNorm_cswo A).trans
    (mul_le_mul_of_nonneg_right ?_ (frobNorm_nonneg A))
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d, by nlinarith⟩

private lemma four_link_poly_twenty_cswo {b1 b2 b3 b4 : ℝ}
    (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4)
    (u1 : b1 ≤ 1 / 5) (u2 : b2 ≤ 1 / 5) (u3 : b3 ≤ 1 / 5) (u4 : b4 ≤ 1 / 5) :
    b1 ^ 2 ≤ 1 ∧ b2 ^ 2 ≤ 1 ∧ b3 ^ 2 ≤ 1 ∧ b4 ^ 2 ≤ 1 ∧
    b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2 ≤ 1 ∧
    b3 ^ 2 + b4 ^ 2 + b3 ^ 2 * b4 ^ 2 + b3 * b4 ≤ 1 ∧
    (b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2) +
      (b3 ^ 2 + b4 ^ 2 + b3 ^ 2 * b4 ^ 2 + b3 * b4) +
      (b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2) *
        (b3 ^ 2 + b4 ^ 2 + b3 ^ 2 * b4 ^ 2 + b3 * b4) +
      (2 * (b1 + b2)) * (2 * (b3 + b4)) ≤
    20 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
  have s1 : b1 ^ 2 ≤ 1 := by nlinarith
  have s2 : b2 ^ 2 ≤ 1 := by nlinarith
  have s3 : b3 ^ 2 ≤ 1 := by nlinarith
  have s4 : b4 ^ 2 ≤ 1 := by nlinarith
  have c1 : b1 ^ 2 * b2 ^ 2 ≤ b1 ^ 2 := mul_le_of_le_one_right (sq_nonneg b1) (by nlinarith)
  have c2 : b3 ^ 2 * b4 ^ 2 ≤ b3 ^ 2 := mul_le_of_le_one_right (sq_nonneg b3) (by nlinarith)
  have q1 : b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2 ≤ 1 := by nlinarith
  have q2 : b3 ^ 2 + b4 ^ 2 + b3 ^ 2 * b4 ^ 2 + b3 * b4 ≤ 1 := by nlinarith
  have q0 : 0 ≤ b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2 := by nlinarith
  have c4 : (b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2) *
        (b3 ^ 2 + b4 ^ 2 + b3 ^ 2 * b4 ^ 2 + b3 * b4) ≤
      b1 ^ 2 + b2 ^ 2 + b1 ^ 2 * b2 ^ 2 + b1 * b2 :=
    mul_le_of_le_one_right q0 q2
  refine ⟨s1, s2, s3, s4, q1, q2, ?_⟩
  nlinarith [sq_nonneg (b1 - b2), sq_nonneg (b1 - b3), sq_nonneg (b1 - b4),
    sq_nonneg (b2 - b3), sq_nonneg (b2 - b4), sq_nonneg (b3 - b4)]

/-- **`CSWO3` (`regTiltedStapledChartNegLogDensity_collar_midpoint_strong_convex`).**
    Under the exact collar hypotheses of Root 852 (`LBRC2b`), for **every** square-varying
    plaquette-dial perturbation `δw : Plaquette4D Nf → ℝ` satisfying
    `∀ p, |δw p| ≤ tiltRadius4D L a_ker`
    (both positive and negative tilts, arbitrary support), `regTiltedStapledChartNegLogDensity`
    retains strong midpoint convexity with modulus `kappaStapledChart L a_ker β / 2 > 0`. -/
theorem regTiltedStapledChartNegLogDensity_collar_midpoint_strong_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (δw : Plaquette4D Nf → ℝ)
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf, |δw p| ≤ tiltRadius4D L a_ker) →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        0 < kappaStapledChart L a_ker β / 2 ∧
        Continuous (regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β δw W_bg_Λ W_out V) ∧
        ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
          (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
          regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β δw W_bg_Λ W_out V
              (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
            (regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β δw W_bg_Λ W_out V x_Λ +
              regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β δw W_bg_Λ W_out V y_Λ) / 2 -
              ((kappaStapledChart L a_ker β / 2) / 8) *
                ∑ i : Fin (regBlockFibreDim L hNf Λ), (x_Λ i - y_Λ i) ^ 2 := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hbase⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align δw W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf hrplaq hralign hrm_le hδw hplaq_col halign_act hr_cap
  obtain ⟨hκ_pos, hW_cont, hW_sc⟩ :=
    hbase hNf Λ W_bg_Λ W_out V ha_pos ha_max hβ hrsf hrplaq hralign hrm_le
      hplaq_col halign_act hr_cap
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  let D := blockFibreDim L Nc Nf
  let D_Λ := regBlockFibreDim L hNf Λ
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, _⟩ := embedRegChartVec_laws L hNf Λ
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun ef ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_cswo he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_neg_cswo he]; exact continuous_const
  have htilt_c : Continuous (regPlaqTiltPickup L hNf Λ β δw W_bg_Λ W_out) := by
    unfold regPlaqTiltPickup
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (continuous_const.sub
        ((continuous_matrixPlaq L).comp
          ((continuous_plaquetteHolonomy4D H p).comp (hgrp_c.comp hemb_c)))))
  refine ⟨half_pos hκ_pos, hW_cont.add htilt_c, fun x_Λ y_Λ hx_Λ hy_Λ ↦ ?_⟩
  have hsc0 := hW_sc x_Λ y_Λ hx_Λ hy_Λ
  set x : Fin D → ℝ := embedRegChartVec L hNf Λ x_Λ
  set y : Fin D → ℝ := embedRegChartVec L hNf Λ y_Λ
  let mid_Λ : Fin D_Λ → ℝ := fun i ↦ (x_Λ i + y_Λ i) / 2
  let mid : Fin D → ℝ := fun i ↦ (x i + y i) / 2
  have hmid_eq : embedRegChartVec L hNf Λ mid_Λ = mid := by
    have h1 : mid_Λ = (1 / 2 : ℝ) • (x_Λ + y_Λ) := by funext i; dsimp [mid_Λ]; ring
    rw [h1, hemb_smul, hemb_add]
    funext i; dsimp [mid, x, y]; ring
  have hsub_emb : x - y = embedRegChartVec L hNf Λ (x_Λ - y_Λ) := by
    have h1 : x_Λ - y_Λ = x_Λ + (-1 : ℝ) • y_Λ := by funext i; simp [sub_eq_add_neg]
    rw [h1, hemb_add, hemb_smul]
    funext i; dsimp [x, y]; ring
  have hdiff_norm_eq : (∑ i : Fin D, (x i - y i) ^ 2) = ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
    change (∑ i : Fin D, ((x - y) i) ^ 2) = ∑ i : Fin D_Λ, ((x_Λ - y_Λ) i) ^ 2
    rw [hsub_emb, hemb_norm]
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf x_Λ hx_Λ
  have hy : ∀ i : Fin D, y i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf y_Λ hy_Λ
  have hmid_in : ∀ i : Fin D, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
        ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ 1 / 100 :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact ((abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2).trans
        (hrm_le.trans hr0_100)
  set Mf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ := blockFibreLieField L Nc Nf mid
  set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
    fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
  have hfield_lin : ∀ (a₁ a₂ : ℝ) (u₁ u₂ : Fin D → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (a₁ • u₁ + a₂ • u₂) e =
        a₁ • blockFibreLieField L Nc Nf u₁ e + a₂ • blockFibreLieField L Nc Nf u₂ e := by
    intro a₁ a₂ u₁ u₂ e
    unfold blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [dite_pos_cswo he]
      have hcs : WithLp.toLp 2 (coordBlockSlice (a₁ • u₁ + a₂ • u₂)
            (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)) =
          a₁ • WithLp.toLp 2 (coordBlockSlice u₁ (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)) +
            a₂ • WithLp.toLp 2 (coordBlockSlice u₂ (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)) := by
        ext j; rfl
      rw [hcs, map_add, map_smul, map_smul]; rfl
    · simp only [dite_neg_cswo he, map_zero]
      change (0 : Matrix (Fin d) (Fin d) ℂ) = a₁ • 0 + a₂ • 0
      simp
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : (1 : ℝ) • mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    have h2 := hfield_lin 1 (1 / 2) mid (x - y) e
    rw [h1, one_smul] at h2
    exact h2
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : (1 : ℝ) • mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 := hfield_lin 1 (-(1 / 2)) mid (x - y) e
    rw [h1, one_smul, neg_smul, ← sub_eq_add_neg] at h2
    exact h2
  have hMf_10 : ∀ e, frobNorm (Mf e) ≤ 1 / 10 := fun e ↦ by
    unfold Mf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_cswo he, frobNorm_chartToLie]
      exact (hslice_norm hmid_in _).trans (by norm_num)
    · rw [dite_neg_cswo he, map_zero]
      change frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 10
      rw [frobNorm_zero]; norm_num
  have hHf_10 : ∀ e, frobNorm (Hf e) ≤ 1 / 10 := fun e ↦ by
    unfold Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_cswo he, frobNorm_smul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), frobNorm_chartToLie]
      let k_e := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      have hsub : WithLp.toLp 2 (coordBlockSlice (x - y) k_e) =
          WithLp.toLp 2 (coordBlockSlice x k_e) -
            WithLp.toLp 2 (coordBlockSlice y k_e) := by
        ext j; rfl
      rw [hsub]
      have hd_le : ‖WithLp.toLp 2 (coordBlockSlice x k_e) -
          WithLp.toLp 2 (coordBlockSlice y k_e)‖ ≤ 1 / 100 + 1 / 100 :=
        (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k_e) (hslice_norm hy k_e))
      linarith
    · rw [dite_neg_cswo he, map_zero]
      change frobNorm ((1 / 2 : ℝ) • (0 : Matrix (Fin d) (Fin d) ℂ)) ≤ 1 / 10
      rw [smul_zero, frobNorm_zero]; norm_num
  have hHf_parseval : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      (1 / 4 : ℝ) * ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
    rw [← hdiff_norm_eq]
    have hpt : ∀ e : Link4D Nf, frobNorm (Hf e) ^ 2 =
        (1 / 4 : ℝ) * frobNorm (blockFibreLieField L Nc Nf (x - y) e) ^ 2 := fun e ↦ by
      dsimp only [Hf]
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    -- Sum of `frobNorm (blockFibreLieField (x - y) e) ^ 2` over `Link4D Nf`:
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    have hm_pos : 0 < m := by
      have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
      change 0 < Module.finrank ℝ (lieTangent H hCl); omega
    let pairEqv : Fin K × Fin m ≃ Fin D :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
          have hk : p.1.1 + 1 ≤ K := p.1.2
          have hj : p.2.1 < m := p.2.2
          have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          change p.1.1 * m + p.2.1 < K * m; nlinarith⟩
        invFun := fun idx ↦
          (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
           ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
        left_inv := fun ⟨k, j⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
              Nat.div_eq_of_lt j.2, Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx ↦ by
          apply Fin.ext; dsimp only
          rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
    let eSplit := Equiv.sumCompl (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    rw [← Equiv.sum_comp eSplit (fun e ↦ frobNorm (blockFibreLieField L Nc Nf (x - y) e) ^ 2),
      Fintype.sum_sum_type]
    have htr0 : (∑ e : { e : Link4D Nf // ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) },
          frobNorm (blockFibreLieField L Nc Nf (x - y) (eSplit (Sum.inr e))) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      change frobNorm (blockFibreLieField L Nc Nf (x - y) e.1) ^ 2 = 0
      unfold blockFibreLieField blockFibreEuclField extendTreeZero
      rw [dite_neg_cswo e.2, map_zero]
      change frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = 0
      rw [frobNorm_zero, zero_pow two_ne_zero]
    rw [htr0, add_zero]
    have hnt_eq : (∑ w : NonTreeLink4D Nc Nf,
          frobNorm (blockFibreLieField L Nc Nf (x - y) (eSplit (Sum.inl w))) ^ 2) =
        ∑ k : Fin K, ∑ j : Fin m, (coordBlockSlice (x - y) k j) ^ 2 := by
      rw [← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf).symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      set w := (nonTreeIndexEquiv Nc Nf).symm k
      change frobNorm (blockFibreLieField L Nc Nf (x - y) w.1) ^ 2 = _
      unfold blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_pos_cswo w.2]
      have hkw : nonTreeIndexEquiv Nc Nf ⟨w.1, w.2⟩ = k :=
        (nonTreeIndexEquiv Nc Nf).apply_symm_apply k
      rw [hkw, frobNorm_chartToLie, EuclideanSpace.real_norm_sq_eq]
    rw [hnt_eq, ← Fintype.sum_prod_type']
    exact (Finset.sum_congr rfl fun p _ ↦ rfl).trans
      (Equiv.sum_comp pairEqv fun i : Fin D ↦ (x i - y i) ^ 2)
  set Up := blockFibreGroupField L Nc Nf V_bg x
  set Um := blockFibreGroupField L Nc Nf V_bg y
  set U0 := blockFibreGroupField L Nc Nf V_bg mid
  -- Bound the midpoint second difference of each plaquette `p : Plaquette4D Nf`:
  have hplaq_pt : ∀ p : Plaquette4D Nf,
      |(((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p)) +
          ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p))) / 2 -
        ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p))| ≤
      80 * (d : ℝ) * (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
        frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
        frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := fun p ↦ by
    let e1 : Link4D Nf := (p.1, p.2.1.1)
    let e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    let e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    let e4 : Link4D Nf := (p.1, p.2.1.2)
    have hlink_u : ∀ e : Link4D Nf,
        (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
        (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
        (U0 e).1 = (V_bg e).1 * (expEucl H hCl (blockFibreEuclField L Nc Nf mid e)).1 ∧
        ((expEucl H hCl (blockFibreEuclField L Nc Nf mid e)).1).1 = NormedSpace.exp (Mf e) ∧
        ((Up e)⁻¹ : H).1.1 = ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e))ᴴ ∧
        ((Um e)⁻¹ : H).1.1 = ((V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e))ᴴ ∧
        ((U0 e)⁻¹ : H).1 =
          (((V_bg e).1 * (expEucl H hCl (blockFibreEuclField L Nc Nf mid e)).1)⁻¹) := fun e ↦ by
      refine ⟨?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
      · change (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf x e) = _
        rw [hXp e]
      · change (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf y e) = _
        rw [hXm e]
      · change ((Up e).1.1)ᴴ = _
        have h : (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) := by
          change (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf x e) = _
          rw [hXp e]
        rw [h]
      · change ((Um e).1.1)ᴴ = _
        have h : (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) := by
          change (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf y e) = _
          rw [hXm e]
        rw [h]
    obtain ⟨hp1, hm1, h01, he1, _, _, _⟩ := hlink_u e1
    obtain ⟨hp2, hm2, h02, he2, _, _, _⟩ := hlink_u e2
    obtain ⟨_, _, _, he3, hp3i, hm3i, h03i⟩ := hlink_u e3
    obtain ⟨_, _, _, he4, hp4i, hm4i, h04i⟩ := hlink_u e4
    obtain ⟨⟨hl1_1, hl1_2⟩, _⟩ := single_link_unitary_midpoint_le_cswo (V_bg e1).1
      (expEucl H hCl (blockFibreEuclField L Nc Nf mid e1)).1 he1 (hMf_10 e1) (hHf_10 e1)
    obtain ⟨⟨hl2_1, hl2_2⟩, _⟩ := single_link_unitary_midpoint_le_cswo (V_bg e2).1
      (expEucl H hCl (blockFibreEuclField L Nc Nf mid e2)).1 he2 (hMf_10 e2) (hHf_10 e2)
    obtain ⟨_, ⟨hl3_1, hl3_2⟩⟩ := single_link_unitary_midpoint_le_cswo (V_bg e3).1
      (expEucl H hCl (blockFibreEuclField L Nc Nf mid e3)).1 he3 (hMf_10 e3) (hHf_10 e3)
    obtain ⟨_, ⟨hl4_1, hl4_2⟩⟩ := single_link_unitary_midpoint_le_cswo (V_bg e4).1
      (expEucl H hCl (blockFibreEuclField L Nc Nf mid e4)).1 he4 (hMf_10 e4) (hHf_10 e4)
    rw [← hp1, ← hm1] at hl1_1 hl1_2
    rw [← hp2, ← hm2] at hl2_1 hl2_2
    rw [← hp3i, ← hm3i] at hl3_1 hl3_2
    rw [← hp4i, ← hm4i] at hl4_1 hl4_2
    change frobNorm ((1 / 2 : ℝ) • ((Up e1).1.1 + (Um e1).1.1) - (U0 e1).1.1) ≤ _ at hl1_2
    change frobNorm ((1 / 2 : ℝ) • ((Up e2).1.1 + (Um e2).1.1) - (U0 e2).1.1) ≤ _ at hl2_2
    change frobNorm ((1 / 2 : ℝ) • (((Up e3)⁻¹ : H).1.1 + ((Um e3)⁻¹ : H).1.1) -
      ((U0 e3)⁻¹ : H).1.1) ≤ _ at hl3_2
    change frobNorm ((1 / 2 : ℝ) • (((Up e4)⁻¹ : H).1.1 + ((Um e4)⁻¹ : H).1.1) -
      ((U0 e4)⁻¹ : H).1.1) ≤ _ at hl4_2
    set b1 := 2 * frobNorm (Hf e1)
    set b2 := 2 * frobNorm (Hf e2)
    set b3 := 2 * frobNorm (Hf e3)
    set b4 := 2 * frobNorm (Hf e4)
    have hb1_5 : b1 ≤ 1 / 5 := by dsimp [b1]; linarith only [hHf_10 e1]
    have hb2_5 : b2 ≤ 1 / 5 := by dsimp [b2]; linarith only [hHf_10 e2]
    have hb3_5 : b3 ≤ 1 / 5 := by dsimp [b3]; linarith only [hHf_10 e3]
    have hb4_5 : b4 ≤ 1 / 5 := by dsimp [b4]; linarith only [hHf_10 e4]
    have hb1_nn : 0 ≤ b1 := mul_nonneg zero_le_two (frobNorm_nonneg _)
    have hb2_nn : 0 ≤ b2 := mul_nonneg zero_le_two (frobNorm_nonneg _)
    have hb3_nn : 0 ≤ b3 := mul_nonneg zero_le_two (frobNorm_nonneg _)
    have hb4_nn : 0 ≤ b4 := mul_nonneg zero_le_two (frobNorm_nonneg _)
    have h4sq1 : 4 * frobNorm (Hf e1) ^ 2 = b1 ^ 2 := by dsimp [b1]; ring
    have h4sq2 : 4 * frobNorm (Hf e2) ^ 2 = b2 ^ 2 := by dsimp [b2]; ring
    have h4sq3 : 4 * frobNorm (Hf e3) ^ 2 = b3 ^ 2 := by dsimp [b3]; ring
    have h4sq4 : 4 * frobNorm (Hf e4) ^ 2 = b4 ^ 2 := by dsimp [b4]; ring
    rw [h4sq1] at hl1_2; rw [h4sq2] at hl2_2; rw [h4sq3] at hl3_2; rw [h4sq4] at hl4_2
    obtain ⟨hs1, hs2, hs3, hs4, hq12, hq34, hpoly⟩ := four_link_poly_twenty_cswo
      hb1_nn hb2_nn hb3_nn hb4_nn hb1_5 hb2_5 hb3_5 hb4_5
    obtain ⟨h12_1, h12_2⟩ := unitary_prod_midpoint_diff_le_cswo (U0 e1).1 (U0 e2).1
      hs1 hs2 hl1_1 hl1_2 hl2_1 hl2_2
    obtain ⟨h34_1, h34_2⟩ := unitary_prod_midpoint_diff_le_cswo ((U0 e3)⁻¹).1 ((U0 e4)⁻¹).1
      hs3 hs4 hl3_1 hl3_2 hl4_1 hl4_2
    obtain ⟨_, h1234_2⟩ := unitary_prod_midpoint_diff_le_cswo
      ((U0 e1).1 * (U0 e2).1) (((U0 e3)⁻¹).1 * ((U0 e4)⁻¹).1)
      hq12 hq34 h12_1 h12_2 h34_1 h34_2
    have hpl_val : ∀ Uv : Link4D Nf → H,
        (plaquetteHolonomy4D Uv p).1.1 =
          ((Uv e1).1.1 * (Uv e2).1.1) * (((Uv e3)⁻¹ : H).1.1 * ((Uv e4)⁻¹ : H).1.1) :=
      fun Uv ↦ by unfold plaquetteHolonomy4D; dsimp only [e1, e2, e3, e4]; simp [Matrix.mul_assoc]
    have hU0_val : (((U0 e1).1 * (U0 e2).1) * (((U0 e3)⁻¹).1 * ((U0 e4)⁻¹).1)).1 =
        (plaquetteHolonomy4D U0 p).1.1 := by
      rw [hpl_val U0]; rfl
    rw [← hpl_val Up, ← hpl_val Um, hU0_val] at h1234_2
    have hfrob_80 : frobNorm ((1 / 2 : ℝ) •
          ((plaquetteHolonomy4D Up p).1.1 + (plaquetteHolonomy4D Um p).1.1) -
        (plaquetteHolonomy4D U0 p).1.1) ≤
        80 * (frobNorm (Hf e1) ^ 2 + frobNorm (Hf e2) ^ 2 +
          frobNorm (Hf e3) ^ 2 + frobNorm (Hf e4) ^ 2) := by
      refine h1234_2.trans (hpoly.trans_eq ?_)
      rw [← h4sq1, ← h4sq2, ← h4sq3, ← h4sq4]; ring
    have htr_eq : (((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p)) +
          ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p))) / 2 -
        ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p)) =
        -(Matrix.trace ((1 / 2 : ℝ) •
          ((plaquetteHolonomy4D Up p).1.1 + (plaquetteHolonomy4D Um p).1.1) -
          (plaquetteHolonomy4D U0 p).1.1)).re := by
      have hm_pl : ∀ u : H, matrixPlaq L u = (Matrix.trace u.1.1).re := fun _ ↦ rfl
      simp only [hm_pl]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
      ring
    rw [htr_eq, abs_neg]
    exact (abs_re_trace_le_dim_mul_frobNorm_cswo _).trans
      ((mul_le_mul_of_nonneg_left hfrob_80 (Nat.cast_nonneg d)).trans_eq (by ring))
  -- Sum over all `p : Plaquette4D Nf`:
  have htilt_diff : |regPlaqTiltPickup L hNf Λ β δw W_bg_Λ W_out mid_Λ -
      (regPlaqTiltPickup L hNf Λ β δw W_bg_Λ W_out x_Λ +
        regPlaqTiltPickup L hNf Λ β δw W_bg_Λ W_out y_Λ) / 2| ≤
      (kappaStapledChart L a_ker β / 16) * ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
    unfold regPlaqTiltPickup
    rw [hmid_eq]
    change |β * (∑ p : Plaquette4D Nf, δw p * ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p))) -
        (β * (∑ p : Plaquette4D Nf, δw p * ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p))) +
          β * (∑ p : Plaquette4D Nf, δw p *
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p)))) / 2| ≤ _
    have hrew : β * (∑ p : Plaquette4D Nf, δw p *
          ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p))) -
        (β * (∑ p : Plaquette4D Nf, δw p *
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p))) +
          β * (∑ p : Plaquette4D Nf, δw p *
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p)))) / 2 =
        -(β * ∑ p : Plaquette4D Nf, δw p *
          ((((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p)) +
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p))) / 2 -
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p)))) := by
      rw [← mul_add, mul_div_assoc, ← mul_sub, ← neg_mul, ← Finset.sum_add_distrib,
        Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrew, abs_neg, abs_mul, abs_of_nonneg hβ]
    have hsum_abs : |∑ p : Plaquette4D Nf, δw p *
          ((((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p)) +
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p))) / 2 -
            ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p)))| ≤
        tiltRadius4D L a_ker * (80 * (d : ℝ)) * (24 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : (∑ p : Plaquette4D Nf, |δw p *
            ((((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Up p)) +
              ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D Um p))) / 2 -
              ((d : ℝ) - matrixPlaq L (plaquetteHolonomy4D U0 p)))|) ≤
          ∑ p : Plaquette4D Nf, tiltRadius4D L a_ker * (80 * (d : ℝ) *
            (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
              frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
              frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
              frobNorm (Hf (p.1, p.2.1.2)) ^ 2)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hδw p) (hplaq_pt p) (abs_nonneg _)
          (tiltRadius4D_pos L ha_pos).le
      refine h1.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc (tiltRadius4D L a_ker) (80 * (d : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (plaquette_four_corner_sum_le_twentyFour_cswo fun e ↦ sq_nonneg (frobNorm (Hf e)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80) (Nat.cast_nonneg d)))
        (tiltRadius4D_pos L ha_pos).le
    have hmul_β := mul_le_mul_of_nonneg_left hsum_abs hβ
    rw [hHf_parseval] at hmul_β
    refine hmul_β.trans ?_
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    have hc_coeff : β * (tiltRadius4D L a_ker * (80 * (d : ℝ)) * (24 * (1 / 4 : ℝ))) ≤
        kappaStapledChart L a_ker β / 16 := by
      unfold tiltRadius4D kappaStapledChart
      have hkill_pos : 0 < killingRatio L := killingRatio_pos L
      have halg : β * ((sharpNonTreeCoercivityConst a_ker / (65536 * (d : ℝ))) *
          (80 * (d : ℝ)) * (24 * (1 / 4 : ℝ))) =
          (480 / 65536 : ℝ) * (β * sharpNonTreeCoercivityConst a_ker) := by
        field_simp [hd_ne]; ring
      rw [halg]
      have hc_nn : 0 ≤ β * sharpNonTreeCoercivityConst a_ker :=
        mul_nonneg hβ (lt_min (by norm_num) (div_pos ha_pos (by norm_num))).le
      linarith
    have hsq_nn : 0 ≤ ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc β * (tiltRadius4D L a_ker * (80 * (d : ℝ)) *
            (24 * ((1 / 4 : ℝ) * ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2)))
        = (β * (tiltRadius4D L a_ker * (80 * (d : ℝ)) * (24 * (1 / 4 : ℝ)))) *
            ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by ring
      _ ≤ (kappaStapledChart L a_ker β / 16) * ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_coeff hsq_nn
  unfold regTiltedStapledChartNegLogDensity
  have h1 := (abs_le.mp htilt_diff).2
  linarith

/-- **`CSWO3` (`regTiltedFreeEnergy_localPlaq_diffQuot_sandwich`).**
    Welds Root 900 (`boxFreeEnergy_tilt_diffQuot_sandwich`), Root 865
    (`boxProbExpect_mean_response_le_of_family`), and
    `regTiltedStapledChartNegLogDensity_collar_midpoint_strong_convex`: for any local plaquette
    pickup `ψ_η = regPlaqTiltPickup L hNf Λ β η W_bg_Λ W_out` and any tilt step `0 < t` with
    `∀ p, t * |η p| ≤ tiltRadius4D L a_ker`, the regional chart mean of `ψ_η` is sandwiched
    between the forward and backward tilted free-energy difference quotients with explicit
    `O(t / κ)` width `768 * β ^ 2 * d * (∑_p (η p) ^ 2) * t / kappaStapledChart L a_ker β`. -/
theorem regTiltedFreeEnergy_localPlaq_diffQuot_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align t : ℝ}
        (η : Plaquette4D Nf → ℝ)
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 < t →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf, t * |η p| ≤ tiltRadius4D L a_ker) →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η' : Fin 4 → Bool), η' ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η' σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        let D_Λ := regBlockFibreDim L hNf Λ
        let W₀ := regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V
        let W_p := regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β
          (fun p ↦ t * η p) W_bg_Λ W_out V
        let W_m := regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β
          (fun p ↦ -(t * η p)) W_bg_Λ W_out V
        let ψ_η := regPlaqTiltPickup L hNf Λ β η W_bg_Λ W_out
        let gap := 768 * β ^ 2 * (L.repDim : ℝ) * (∑ p : Plaquette4D Nf, (η p) ^ 2) * t /
          kappaStapledChart L a_ker β
        (boxFreeEnergy D_Λ (-r_sf) r_sf W_p - boxFreeEnergy D_Λ (-r_sf) r_sf W₀) / t ≤
          boxProbExpect D_Λ (-r_sf) r_sf W₀ ψ_η ∧
        boxProbExpect D_Λ (-r_sf) r_sf W₀ ψ_η ≤
          (boxFreeEnergy D_Λ (-r_sf) r_sf W₀ - boxFreeEnergy D_Λ (-r_sf) r_sf W_m) / t ∧
        boxProbExpect D_Λ (-r_sf) r_sf W₀ ψ_η -
          (boxFreeEnergy D_Λ (-r_sf) r_sf W_p - boxFreeEnergy D_Λ (-r_sf) r_sf W₀) / t ≤ gap ∧
        (boxFreeEnergy D_Λ (-r_sf) r_sf W₀ - boxFreeEnergy D_Λ (-r_sf) r_sf W_m) / t -
          boxProbExpect D_Λ (-r_sf) r_sf W₀ ψ_η ≤ gap := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, htilt_sc⟩ :=
    regTiltedStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align t η W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign ht_pos hrm_le htη hplaq_col halign_act hr_cap
    D_Λ W₀ W_p W_m ψ_η gap
  have hlt : -r_sf < r_sf := by linarith
  have h0_sc := htilt_sc hNf Λ (fun _ ↦ 0) W_bg_Λ W_out V ha_pos ha_max hβ hrsf_pos.le
    hrplaq hralign hrm_le (fun _ ↦ by rw [abs_zero]; exact (tiltRadius4D_pos L ha_pos).le)
    hplaq_col halign_act hr_cap
  have hκ_half_pos : 0 < kappaStapledChart L a_ker β / 2 := h0_sc.1
  have hW₀_eq : regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β
      (fun _ ↦ 0) W_bg_Λ W_out V = W₀ := by
    funext x_Λ; unfold regTiltedStapledChartNegLogDensity regPlaqTiltPickup; simp [W₀]
  have hW₀_c : Continuous W₀ := by rw [← hW₀_eq]; exact h0_sc.2.1
  -- Express `ψ_η` via `curvedBlockFibrePlaqDipole`:
  set d := L.repDim
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
  let W_dip : Plaquette4D Nf → ℝ := fun p ↦ β * η p * Real.sqrt (d : ℝ)
  let φ_dip : Plaquette4D Nf → carrierRange L → ℝ :=
    fun _ u ↦ ((d : ℝ) - matrixPlaq L u) / Real.sqrt (d : ℝ)
  have hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ_dip p u - φ_dip p v| ≤ frobNorm (u.1.1 - v.1.1) := fun _ u v ↦ by
    dsimp only [φ_dip]
    have h1 : ((d : ℝ) - matrixPlaq L u) / Real.sqrt (d : ℝ) -
        ((d : ℝ) - matrixPlaq L v) / Real.sqrt (d : ℝ) =
        -(matrixPlaq L u - matrixPlaq L v) / Real.sqrt (d : ℝ) := by ring
    rw [h1, abs_div, abs_neg, abs_of_pos hsqd_pos, div_le_iff₀ hsqd_pos, mul_comm]
    have htr : matrixPlaq L u - matrixPlaq L v = (Matrix.trace (u.1.1 - v.1.1)).re := by
      change (Matrix.trace u.1.1).re - (Matrix.trace v.1.1).re = (Matrix.trace (u.1.1 - v.1.1)).re
      rw [Matrix.trace_sub, Complex.sub_re]
    rw [htr]
    exact abs_re_trace_le_sqrt_dim_mul_frobNorm_cswo (u.1.1 - v.1.1)
  have hr44 : Real.sqrt (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) * r_sf ≤
      1 / 44 :=
    hrm_le.trans (hr0_100.trans (by norm_num))
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, _⟩ := embedRegChartVec_laws L hNf Λ
  obtain ⟨hX_full_c, hX_full_lip⟩ :=
    curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_dip φ_dip hφ_lip hrsf_pos.le hr44
  have hψ_eq : ψ_η = fun x_Λ ↦
      curvedBlockFibrePlaqDipole L Nc Nf V_bg W_dip φ_dip (embedRegChartVec L hNf Λ x_Λ) := by
    funext x_Λ
    dsimp only [ψ_η, W_dip, φ_dip]
    unfold regPlaqTiltPickup curvedBlockFibrePlaqDipole
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [d, V_bg]
    have hS : Real.sqrt (L.repDim : ℝ) ≠ 0 := hsqd_pos.ne'
    set X := (L.repDim : ℝ) - matrixPlaq L
      (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)) p)
    calc β * (η p * X)
        = (β * η p * X) * (Real.sqrt (L.repDim : ℝ) / Real.sqrt (L.repDim : ℝ)) := by
            rw [div_self hS]; ring
      _ = (β * η p * Real.sqrt (L.repDim : ℝ)) * (X / Real.sqrt (L.repDim : ℝ)) := by ring
  have hψ_c : Continuous ψ_η := by rw [hψ_eq]; exact hX_full_c.comp hemb_c
  set L_g : ℝ := Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_dip p) ^ 2)
  have hLg_nn : 0 ≤ L_g := Real.sqrt_nonneg _
  have hψ_lip : ∀ x_Λ y_Λ : Fin D_Λ → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      |ψ_η x_Λ - ψ_η y_Λ| ≤ L_g * Real.sqrt (∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2) :=
    fun x_Λ y_Λ hx_Λ hy_Λ ↦ by
      rw [hψ_eq]
      have hl := hX_full_lip (embedRegChartVec L hNf Λ x_Λ) (embedRegChartVec L hNf Λ y_Λ)
        (hemb_box hrsf_pos.le x_Λ hx_Λ) (hemb_box hrsf_pos.le y_Λ hy_Λ)
      have hsub_e : embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ =
          embedRegChartVec L hNf Λ (x_Λ - y_Λ) := by
        have h1 : x_Λ - y_Λ = x_Λ + (-1 : ℝ) • y_Λ := by funext i; simp [sub_eq_add_neg]
        rw [h1, hemb_add, hemb_smul]
        funext i; simp [sub_eq_add_neg]
      have hsq_e : (∑ i : Fin (blockFibreDim L Nc Nf),
            (embedRegChartVec L hNf Λ x_Λ i - embedRegChartVec L hNf Λ y_Λ i) ^ 2) =
          ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
        change (∑ i, ((embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) i) ^ 2) =
          ∑ i, ((x_Λ - y_Λ) i) ^ 2
        rw [hsub_e, hemb_norm]
      rwa [hsq_e] at hl
  have hWp_def : W_p = fun x_Λ ↦ W₀ x_Λ + t * ψ_η x_Λ := by
    funext x_Λ
    dsimp only [W_p, W₀, ψ_η]
    unfold regTiltedStapledChartNegLogDensity regPlaqTiltPickup
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hWm_def : W_m = fun x_Λ ↦ W₀ x_Λ - t * ψ_η x_Λ := by
    funext x_Λ
    dsimp only [W_m, W₀, ψ_η]
    unfold regTiltedStapledChartNegLogDensity regPlaqTiltPickup
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsum : (∑ p : Plaquette4D Nf, β * (-(t * η p) *
          ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x_Λ)) p)))) =
        -(t * ∑ p : Plaquette4D Nf, β * (η p *
          ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x_Λ)) p)))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  have hsand := boxFreeEnergy_tilt_diffQuot_sandwich hlt ht_pos hW₀_c hψ_c
  rw [← hWp_def, ← hWm_def] at hsand
  -- Response along `W_fam(±) s := W₀ ± (s * t) • ψ_η` (`s ∈ [0, 1]`):
  have hresp_sign : ∀ σ : ℝ, |σ| = 1 →
      |boxProbExpect D_Λ (-r_sf) r_sf
          (regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β
            (fun p ↦ σ * t * η p) W_bg_Λ W_out V) ψ_η -
        boxProbExpect D_Λ (-r_sf) r_sf W₀ ψ_η| ≤ gap := fun σ hσ ↦ by
    let W_fam : ℝ → (Fin D_Λ → ℝ) → ℝ := fun s ↦
      regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β
        (fun p ↦ s * σ * t * η p) W_bg_Λ W_out V
    have hfam_all : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Continuous (W_fam s) ∧
        ∀ x_Λ y_Λ : Fin D_Λ → ℝ,
          (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
          W_fam s (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
            (W_fam s x_Λ + W_fam s y_Λ) / 2 -
              ((kappaStapledChart L a_ker β / 2) / 8) *
                ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := fun s hs_in ↦ by
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs_in.1]; exact hs_in.2
      have hsc_s := htilt_sc hNf Λ (fun p ↦ s * σ * t * η p) W_bg_Λ W_out V
        ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
        (fun p ↦ by
          rw [abs_mul, abs_mul, abs_mul, hσ, mul_one, abs_of_pos ht_pos, mul_assoc]
          exact (mul_le_of_le_one_left (by positivity) hs_abs).trans (htη p))
        hplaq_col halign_act hr_cap
      exact ⟨hsc_s.2.1, hsc_s.2.2⟩
    have hfam_diff : ∀ (s s' : ℝ) (x_Λ : Fin D_Λ → ℝ),
        W_fam s' x_Λ - W_fam s x_Λ = ((s' - s) * σ * t) * ψ_η x_Λ := fun s s' x_Λ ↦ by
      dsimp only [W_fam, ψ_η]
      unfold regTiltedStapledChartNegLogDensity regPlaqTiltPickup
      rw [add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hr := boxProbExpect_mean_response_le_of_family hlt hκ_half_pos hLg_nn
      (mul_nonneg ht_pos.le hLg_nn)
      (fun s hs ↦ (hfam_all s hs).1) hψ_c
      (fun s hs ↦ (hfam_all s hs).2) hψ_lip
      (fun s _ s' _ x_Λ y_Λ hx hy ↦ by
        rw [hfam_diff s s' x_Λ, hfam_diff s s' y_Λ, ← mul_sub, abs_mul, abs_mul, abs_mul, hσ,
          mul_one, abs_of_pos ht_pos]
        have hl := hψ_lip x_Λ y_Λ hx hy
        calc (|s' - s| * t) * |ψ_η x_Λ - ψ_η y_Λ|
            ≤ (|s' - s| * t) * (L_g * Real.sqrt (∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2)) :=
              mul_le_mul_of_nonneg_left hl (by positivity)
          _ = (t * L_g) * |s' - s| * Real.sqrt (∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2) := by ring)
    have hW1 : W_fam 1 = regTiltedStapledChartNegLogDensity L hNf Λ (a_ker * β) β
        (fun p ↦ σ * t * η p) W_bg_Λ W_out V := by
      funext x_Λ; dsimp only [W_fam]; congr 2; funext p; ring
    have hW0_f : W_fam 0 = W₀ := by
      rw [← hW₀_eq]; funext x_Λ; dsimp only [W_fam]; congr 2; funext p; ring
    rw [hW1, hW0_f] at hr
    refine hr.trans_eq ?_
    have hLg_sq : L_g ^ 2 = 384 * β ^ 2 * (d : ℝ) * ∑ p : Plaquette4D Nf, (η p) ^ 2 := by
      dsimp only [L_g, W_dip]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      have hsum_w : (∑ p : Plaquette4D Nf, (β * η p * Real.sqrt (d : ℝ)) ^ 2) =
          β ^ 2 * (d : ℝ) * ∑ p : Plaquette4D Nf, (η p) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        ring
      rw [hsum_w]; ring
    dsimp only [gap]
    have hκ_ne : kappaStapledChart L a_ker β ≠ 0 :=
      (by linarith : 0 < kappaStapledChart L a_ker β).ne'
    calc L_g * (t * L_g) / (kappaStapledChart L a_ker β / 2)
        = 2 * L_g ^ 2 * t / kappaStapledChart L a_ker β := by field_simp [hκ_ne]
      _ = 768 * β ^ 2 * (d : ℝ) * (∑ p : Plaquette4D Nf, (η p) ^ 2) * t /
            kappaStapledChart L a_ker β := by rw [hLg_sq]; ring
  have hp_resp := hresp_sign 1 (by norm_num)
  have hm_resp := hresp_sign (-1) (by norm_num)
  have hp_eq : (fun p ↦ (1 : ℝ) * t * η p) = fun p ↦ t * η p := by funext p; ring
  have hm_eq : (fun p ↦ (-1 : ℝ) * t * η p) = fun p ↦ -(t * η p) := by funext p; ring
  rw [hp_eq] at hp_resp
  rw [hm_eq] at hm_resp
  -- Backward sandwich at `-t * ψ_η`:
  have hbwd_up : (boxFreeEnergy D_Λ (-r_sf) r_sf W₀ - boxFreeEnergy D_Λ (-r_sf) r_sf W_m) / t ≤
      boxProbExpect D_Λ (-r_sf) r_sf W_m ψ_η := by
    have hWm_c : Continuous W_m := by rw [hWm_def]; exact hW₀_c.sub (continuous_const.mul hψ_c)
    have h1 := boxFreeEnergy_sub_le hlt hWm_c hW₀_c
    have hdiff_m : (fun x : Fin D_Λ → ℝ ↦ W₀ x - W_m x) = fun x ↦ t * ψ_η x := by
      rw [hWm_def]; funext x; ring
    rw [hdiff_m, boxProbExpect_const_mul hWm_c hψ_c t] at h1
    exact (div_le_iff₀ ht_pos).mpr (by linarith)
  refine ⟨hsand.2.1, hsand.2.2, ?_, ?_⟩
  · linarith [hsand.1.1, (abs_le.mp hp_resp).1]
  · linarith [hbwd_up, (abs_le.mp hm_resp).2]

end

end Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
