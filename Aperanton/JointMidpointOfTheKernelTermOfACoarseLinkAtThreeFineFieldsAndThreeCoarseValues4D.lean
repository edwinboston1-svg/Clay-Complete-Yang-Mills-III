/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
/-!
# The kernel term of a coarse link at three fine fields and three coarse values

Namespace
`Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stapledLinkAct`, `stapledLinkNorm`, `stapledPathHolonomy`, `longTwoStep` of the stapled block
step; `pathMeanMat`, `kernel_matrix_midpoint`, `kernel_term_eq`, `PeakNormaliserLaw` and the
product rules of first and second differences of root 2132; the ribbons and the midpoint
tuples of the links of root 852 (private there, opened here by name).

## What it proves

1. `matrixPlaq_midpoint_excess_le`: for two elements of the matrix range within `ε` of the
   unit and a third within `δ` of their half sum, the mean of the real traces of the two
   less the real trace of the third is at most `ε δ + δ² / 2`.
   `trace_re_pathMean_midpoint_le`: the same bound passes to the means over the 192 paths.
2. `kernel_joint_arith`: the arithmetic that turns the square of the distance of the two
   means of the paths into the square of the half difference of the reference wire.
3. `kernel_joint_link_midpoint`: THE KERNEL TERM OF A COARSE LINK AT THREE PAIRS. For a group
   of the dimension two with the law of the peak and a sharpness `a ≥ 4`: three fine fields
   `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` of the chart of root 852 and three coarse values
   `vp`, `vm`, `v0` of one coarse link, every path of the link at each pair within
   `ε ≤ 10⁻⁸` of the unit. With `T (U, v)` minus the link action plus the logarithm of the
   normaliser, `A`, `B` the means of the 192 path matrices at the two outer pairs, `w1`,
   `w2` bounds of the half difference and of the second difference of the matrices
   `(wire)⁻¹ v` of the reference wire at the three pairs, `B1 = 216 K + 4536 ρ H` and
   `δ = 1810 K² + 116100 K H + 300000 ρ H² + w2 + B1 w1`:

       T (U0, v0) ≤ (T (Up, vp) + T (Um, vm)) / 2 - (a / 32) |A - B|²
                    + a ε² (B1 + w1)² + 3 a ε δ + 10 ε δ + (15 / 2) δ²,

   and the same with `(a / 17)` times the square of the half difference of the reference
   wire in the place of `(a / 32) |A - B|²` and `a (B1² / 8 + 2 ε² B1² + 3 ε δ)` in the place
   of the two terms with the factor `a`. `K` and `H` are the two-cell norms of the plaquette
   curls and of the links of root 852, `ρ = 120000 r_sf_m + 10 r_plaq`.
4. `wireAgainstLin`, `wire_against_bounds`: THE TWO LINKS OF A WIRE AGAINST A COARSE VALUE IN
   THE TWO CHARTS. With the coarse field in a chart `Vc_bg exp (Mc ± Hc)`, `Vc_bg exp Mc` of
   the same radius: the linear part of `(longTwoStep U z μ)⁻¹ v` is the coarse displacement
   carried by the background to the end of the two links, less the displacement of the
   second link, less the displacement of the first carried over the second; it is within
   `48 (120 r_sf_m) B` of the half difference of the matrices at the two outer pairs, the
   half difference is at most `B + 48 (120 r_sf_m) B`, and the second difference at most
   `(1/2 + 2) B² + 285 (120 r_sf_m) B²`, `B` the sum of the norms of the three
   displacements. These are `w1` and `w2` of item 3 in the two charts.

## The row

Root 2132 holds the kernel term of an active coarse link midpoint convex in the fine field
at ONE coarse value, with `a / 10⁹` times the squares of the eight wire curls. Roots 848, 851
and 2284 carry the midpoint convexity of a weight through a step from the JOINT midpoint
convexity of the two-level density in the pair (fine point, coarse point); root 2284 takes
the kernel defect in the form `a Nc (Y - B Z)` less an error, `Y` the coarse displacement and
`B Z` the block average of the fine one. Here the three coarse values differ. The matrix of
a path against the coarse value is the ribbon of the path times the matrix of the reference
wire against the coarse value; the ribbons do not see the coarse value, so the bounds of
root 852 on them stand, and the coarse value enters through the reference wire alone. The
midpoint excess of the real traces is taken from the unitarity of every path matrix (item
1) and asks no alignment of the background. The square that the kernel pays is that of the
distance of the two means of ALL the 192 paths at the two pairs, with the constant `a / 32`:
to the first order `A - B` is twice the coarse displacement less the mean over the paths of
the fine displacements carried along them.

## The constants at the values the hypotheses force

At `ε = 10⁻⁸`: `a ε² (B1 + w1)²` is `10⁻¹⁶ a (B1 + w1)²`, and `3 a ε δ` is `3·10⁻⁸ a δ` with
`δ` of the second order in the displacements; `(15 / 2) δ²` is of the fourth order. The
kernel's own second derivative along a tangential displacement gives `(a / 8) |A - B|²` at
the unit; the statement holds a quarter of it. In the form with the reference wire the
ribbons enter with `a B1² / 8`, `B1² ≤ 2 (216 K)² + 2 (4536 ρ H)²`: the curls of two cells
with the factor `11664 a`.

## The controls

With `vp = vm = v0` and `w1`, `w2` the bounds of the wire of root 2132 the first statement
is the statement of root 2132 before its last step, with the unitarity of the paths in the
place of the alignment of the background. With `Up = Um = U0` and `Hf = 0` the ribbons are
constant, `K = H = 0`, `B1 = 0`, and the statement reads the midpoint convexity of the
kernel in the coarse value at a fixed fine field with the modulus `(a / 32) |A - B|²` and
the error `a ε² w1² + (3 a ε + 10 ε) w2 + (15 / 2) w2²`.

## The field it works towards

The kernel defect of the step of roots 851 and 2284 below the top (`hcoer` of
`midpointCoercive_boxMarginal_of_ladder_step`, the hypothesis of
`step_coercivity_of_splitThrough`): the lower half of part (d1) of the rung theorem (the
plan of the seven statements, section 3), which the fields `hrung`, `hpos`, `hneg` of root
2215 ask at the rungs below the top (the moment clause of `CoverSpanningCutSetLayer2AHyp`,
root 626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`matrixPlaq_midpoint_excess_le`; `trace_re_pathMean_midpoint_le`; `kernel_joint_arith`;
`kernel_joint_link_midpoint`; `wireAgainstLin`; `wire_against_bounds`.

## The domain of the statements

1, 2: every compact connected simple Lie group in its carrier, reals. 3: groups of the
dimension two with `PeakNormaliserLaw` (SU(2): root 2132), `a ≥ 4`, the chart of root 852
with `120000 r_sf_m + 10 r_plaq ≤ 10⁻⁸`, the tree links of the background and of the first
fine field at the unit, every coarse link and every three coarse values. 4: every compact
connected simple Lie group, charts of the radius `r_sf_m` with `120 r_sf_m ≤ 10⁻⁶`, every
fine site, direction and coarse link.
-/

set_option autoImplicit false

namespace Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

noncomputable section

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
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open private NormMidTuple_lbrc normMidTuple_mul_lbrc normMidTuple_weaken_lbrc
  MidpointBounded_lbrc link_normMidTuple_fwd_inv_lbrc lassoPlaq_midpointBounded_lbrc
  stapledRibbon_midpointBounded_lbrc twoCellPlaqRms_lbrc twoCellLinkRms_lbrc
  twoCellRms_sum_sq_eq_lbrc wire1Curl_lbrc covPlaqCurl_lbrc
  fwdTransPath_one_of_tree_one_lbrc stapledPathHolonomy_congr_twoCells_lbrc
  wilsonAction4D_collar_midpoint_lbrc stapledLinkAct_active_midpoint_lbrc
  nonTree_covPlaq_wire1_coercive_lbrc blockFibreFields_basic_lbrc
  extendTreeOne_mem_tree_lbrc frobNorm_smul_real_lbrc shiftSite4D_blockSite4D_false_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The real traces at a midpoint -/

/-- **THE REAL TRACE AT A MIDPOINT.** For two elements of the matrix range within `ε` of the
    unit and a third whose distance from the half sum of the two is at most `δ`: the mean of
    the plaquette function at the two, less its value at the third, is at most
    `ε δ + δ² / 2`. -/
theorem matrixPlaq_midpoint_excess_le (L : IsCompactConnectedSimpleLieGroup G)
    (gp gm g0 : carrierRange L) {ε δ : ℝ}
    (hp : frobNorm (gp.1.1 - 1) ≤ ε) (hm : frobNorm (gm.1.1 - 1) ≤ ε)
    (hD : frobNorm ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - g0.1.1) ≤ δ) :
    (matrixPlaq L gp + matrixPlaq L gm) / 2 - matrixPlaq L g0 ≤ ε * δ + δ ^ 2 / 2 := by
  have hgp := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L gp
  have hgm := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L gm
  have hg0 := two_matrixPlaq_deficit_eq_frobNorm_sq_orp2b L g0
  have e : (g0.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1 =
      (1 / 2 : ℝ) • (gp.1.1 - 1) + (1 / 2 : ℝ) • (gm.1.1 - 1) -
        ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - g0.1.1) := by
    module
  have h1 := frobNorm_sub_le ((1 / 2 : ℝ) • (gp.1.1 - 1) + (1 / 2 : ℝ) • (gm.1.1 - 1))
    ((1 / 2 : ℝ) • (gp.1.1 + gm.1.1) - g0.1.1)
  have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (gp.1.1 - 1)) ((1 / 2 : ℝ) • (gm.1.1 - 1))
  have h3 : frobNorm ((1 / 2 : ℝ) • (gp.1.1 - 1)) = frobNorm (gp.1.1 - 1) / 2 := by
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have h4 : frobNorm ((1 / 2 : ℝ) • (gm.1.1 - 1)) = frobNorm (gm.1.1 - 1) / 2 := by
    rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have h5 := congrArg frobNorm e
  have hu00 := frobNorm_nonneg (g0.1.1 - 1)
  have hδ0 : 0 ≤ δ := (frobNorm_nonneg _).trans hD
  have hu0le : frobNorm (g0.1.1 - 1) ≤
      (frobNorm (gp.1.1 - 1) + frobNorm (gm.1.1 - 1)) / 2 + δ := by
    linarith only [h1, h2, h3, h4, h5, hD]
  have hs : (frobNorm (gp.1.1 - 1) + frobNorm (gm.1.1 - 1)) / 2 ≤ ε := by
    linarith only [hp, hm]
  have k1 : frobNorm (g0.1.1 - 1) ^ 2 ≤
      ((frobNorm (gp.1.1 - 1) + frobNorm (gm.1.1 - 1)) / 2 + δ) ^ 2 :=
    pow_le_pow_left₀ hu00 hu0le 2
  have k2 : ((frobNorm (gp.1.1 - 1) + frobNorm (gm.1.1 - 1)) / 2) ^ 2 ≤
      (frobNorm (gp.1.1 - 1) ^ 2 + frobNorm (gm.1.1 - 1) ^ 2) / 2 := by
    nlinarith only [sq_nonneg (frobNorm (gp.1.1 - 1) - frobNorm (gm.1.1 - 1))]
  have k3 : (frobNorm (gp.1.1 - 1) + frobNorm (gm.1.1 - 1)) / 2 * δ ≤ ε * δ :=
    mul_le_mul_of_nonneg_right hs hδ0
  nlinarith only [k1, k2, k3, hgp, hgm, hg0]

/-- The mean over the paths of the real traces of three families: a bound of the midpoint
    excess at every path is a bound of the midpoint excess of the means. -/
theorem trace_re_pathMean_midpoint_le {d : ℕ} (μ : Fin 4)
    (g h k : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Matrix (Fin d) (Fin d) ℂ) {c : ℝ}
    (hc : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      ((Matrix.trace (g η σ)).re + (Matrix.trace (h η σ)).re) / 2 -
        (Matrix.trace (k η σ)).re ≤ c) :
    ((Matrix.trace (pathMean μ g)).re + (Matrix.trace (pathMean μ h)).re) / 2 -
      (Matrix.trace (pathMean μ k)).re ≤ c := by
  rw [trace_re_pathMean, trace_re_pathMean, trace_re_pathMean]
  have h1 : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      (((Matrix.trace (g η σ)).re + (Matrix.trace (h η σ)).re) / 2 -
        (Matrix.trace (k η σ)).re)) ≤
      ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c :=
    Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hc η hη σ
  rw [sum_paths_const_real] at h1
  have h2 : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      (((Matrix.trace (g η σ)).re + (Matrix.trace (h η σ)).re) / 2 -
        (Matrix.trace (k η σ)).re)) =
      ((∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (Matrix.trace (g η σ)).re) +
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (Matrix.trace (h η σ)).re)) / 2 -
      ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), (Matrix.trace (k η σ)).re := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h2] at h1
  linarith only [h1]

/-! ## Section 2. The arithmetic of the joint kernel term -/

/-- From the midpoint inequality of the kernel term with the square of the distance `nΔ` of
    the two means of the paths, and the bound of the half difference `nW` of the reference
    wire by `nΔ / 2`, the half difference `B1` of the ribbons and `2 ε nW`: the inequality with
    `a / 17` times the square of `nW`. -/
theorem kernel_joint_arith {a ε B1 nW nΔ δ T0 Tp Tm : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (hnW : 0 ≤ nW)
    (hω : nW ≤ nΔ / 2 + B1 + 2 * ε * nW)
    (hC : T0 ≤ (Tp + Tm) / 2 - a / 32 * nΔ ^ 2 + a * ε ^ 2 * (B1 + nW) ^ 2 +
      3 * a * ε * δ + 5 * ((ε * δ + δ ^ 2 / 2) + ε * δ + δ ^ 2)) :
    T0 ≤ (Tp + Tm) / 2 - a / 17 * nW ^ 2 +
      a * (B1 ^ 2 / 8 + 2 * ε ^ 2 * B1 ^ 2 + 3 * ε * δ) + 10 * ε * δ + 15 / 2 * δ ^ 2 := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hε2 : ε ^ 2 ≤ ε * (1 / 10 ^ 8) := by nlinarith only [hε0, hε8]
  have hx : (1 - 2 * ε) * nW ≤ nΔ / 2 + B1 := by linarith only [hω]
  have hx0 : 0 ≤ (1 - 2 * ε) * nW := mul_nonneg (by linarith only [hε8]) hnW
  have h1 : ((1 - 2 * ε) * nW) ^ 2 ≤ (nΔ / 2 + B1) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have h2 : (nΔ / 2 + B1) ^ 2 ≤ 2 * (nΔ / 2) ^ 2 + 2 * B1 ^ 2 := by
    nlinarith only [sq_nonneg (nΔ / 2 - B1)]
  have h4 : 1 / 17 + 2 * ε ^ 2 ≤ (1 - 2 * ε) ^ 2 / 16 := by
    nlinarith only [hε2, hε8, hε0]
  have h5 : (B1 + nW) ^ 2 ≤ 2 * B1 ^ 2 + 2 * nW ^ 2 := by
    nlinarith only [sq_nonneg (B1 - nW)]
  have k1 : ε ^ 2 * (B1 + nW) ^ 2 ≤ ε ^ 2 * (2 * B1 ^ 2 + 2 * nW ^ 2) :=
    mul_le_mul_of_nonneg_left h5 (sq_nonneg ε)
  have k2 : (1 / 17 + 2 * ε ^ 2) * nW ^ 2 ≤ (1 - 2 * ε) ^ 2 / 16 * nW ^ 2 :=
    mul_le_mul_of_nonneg_right h4 (sq_nonneg nW)
  have key : ε ^ 2 * (B1 + nW) ^ 2 - nΔ ^ 2 / 32 ≤
      -(nW ^ 2 / 17) + B1 ^ 2 / 8 + 2 * ε ^ 2 * B1 ^ 2 := by
    nlinarith only [k1, k2, h1, h2]
  have k5 := mul_le_mul_of_nonneg_left key ha0
  nlinarith only [hC, k5]

/-! ## Section 3. The kernel term of a coarse link at three pairs -/

set_option maxHeartbeats 1600000 in
-- The statement welds the 192 ribbons of root 852, the law of the peak and the midpoint of
-- the kernel term for matrices at one coarse link; the elaboration of the weld exceeds the
-- default limit.
/-- **THE KERNEL TERM OF A COARSE LINK AT THREE PAIRS.** For a group of the dimension two with
    the law of the peak, at a sharpness `a ≥ 4`: three fine fields `V_bg exp (Mf ± Hf)`,
    `V_bg exp Mf` of the chart of root 852 around a background that is small on the
    plaquettes of the block of the coarse link, and three coarse values `vp`, `vm`, `v0`,
    with every path of the link at each of the three pairs within `ε ≤ 10⁻⁸` of the unit.
    With `w1` a bound of the half difference and `w2` a bound of the second difference of
    the matrices of the reference wire against the coarse value at the three pairs: minus the
    link action plus the logarithm of the normaliser at the middle pair is at most the mean
    of the same at the two outer pairs, less `a / 32` times the square of the distance of
    the two means of the paths, plus the terms of the statement; and the same with `a / 17`
    times the square of the half difference of the reference wire. -/
theorem kernel_joint_link_midpoint (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a r_sf_m r_plaq ε w1 w2 : ℝ} (ha : 4 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc)
    (hplaq_cell : ∀ p ∈ blockPlaqFinset hNf ℓ.1,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (vp vm v0 : carrierRange L)
    (hnp : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1) - 1) ≤ ε)
    (hnm : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1) - 1) ≤ ε)
    (hn0 : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1) - 1) ≤ ε)
    (hw1 : frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp).1.1 -
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm).1.1)) ≤ w1)
    (hw2 : frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp).1.1 +
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm).1.1) -
      ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * v0).1.1) ≤ w2) :
    (-stapledLinkAct (matrixPlaq L) a U0 ℓ v0 +
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U0 ℓ) ≤
      ((-stapledLinkAct (matrixPlaq L) a Up ℓ vp +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Up ℓ)) +
        (-stapledLinkAct (matrixPlaq L) a Um ℓ vm +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Um ℓ))) / 2 -
      a / 32 * frobNorm (pathMeanMat L Up ℓ vp - pathMeanMat L Um ℓ vm) ^ 2 +
      a * ε ^ 2 * (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
        4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ + w1) ^ 2 +
      3 * a * ε * (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
        116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
          twoCellLinkRms_lbrc hNf Hf ℓ +
        300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2 + w2 +
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1) +
      10 * ε * (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
        116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
          twoCellLinkRms_lbrc hNf Hf ℓ +
        300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2 + w2 +
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1) +
      15 / 2 * (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
        116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
          twoCellLinkRms_lbrc hNf Hf ℓ +
        300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2 + w2 +
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1) ^ 2) ∧
    (-stapledLinkAct (matrixPlaq L) a U0 ℓ v0 +
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U0 ℓ) ≤
      ((-stapledLinkAct (matrixPlaq L) a Up ℓ vp +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Up ℓ)) +
        (-stapledLinkAct (matrixPlaq L) a Um ℓ vm +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Um ℓ))) / 2 -
      a / 17 * frobNorm ((1 / 2 : ℝ) •
        (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vp).1.1 -
          ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * vm).1.1)) ^ 2 +
      a * ((216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 / 8 +
        2 * ε ^ 2 * (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 +
        3 * ε * (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
          116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
            twoCellLinkRms_lbrc hNf Hf ℓ +
          300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2 + w2 +
          (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
            4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1)) +
      10 * ε * (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
        116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
          twoCellLinkRms_lbrc hNf Hf ℓ +
        300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2 + w2 +
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1) +
      15 / 2 * (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
        116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
          twoCellLinkRms_lbrc hNf Hf ℓ +
        300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2 + w2 +
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1) ^ 2) := by
  have hρ_le : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 1000 := by linarith only [hρ8]
  have hρ0 : 0 ≤ 120000 * r_sf_m + 10 * r_plaq := by linarith only [hr_sf_m_nn, hrplaq]
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1 := fun e he ↦ by
    rw [hV_tr1 e he]
    rfl
  have hrib : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      MidpointBounded_lbrc (64 * (120000 * r_sf_m + 10 * r_plaq))
        (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ)
        (1810 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ ^ 2 +
          116100 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ *
            twoCellLinkRms_lbrc hNf Hf ℓ +
          300000 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ ^ 2)
        (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
          longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
          longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) := fun η hη σ ↦
    stapledRibbon_midpointBounded_lbrc (carrierRange L) hNf V_bg Up Um U0 Mf Hf hr_sf_m_nn
      hrplaq hρ_le ℓ hplaq_cell hV_tree hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val
      hη σ
  -- the names of the two-cell norms, of the wires and of the bounds of the ribbons
  set K : ℝ := twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ with hKdef
  set Hn : ℝ := twoCellLinkRms_lbrc hNf Hf ℓ with hHdef
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hH0 : 0 ≤ Hn := Real.sqrt_nonneg _
  set Lp : carrierRange L := longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 with hLp
  set Lm : carrierRange L := longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 with hLm
  set L0 : carrierRange L := longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 with hL0
  set B1 : ℝ := 216 * K + 4536 * (120000 * r_sf_m + 10 * r_plaq) * Hn with hB1def
  set B2 : ℝ := 1810 * K ^ 2 + 116100 * K * Hn +
    300000 * (120000 * r_sf_m + 10 * r_plaq) * Hn ^ 2 with hB2def
  have hB1nn : 0 ≤ B1 :=
    add_nonneg (mul_nonneg (by norm_num) hK0)
      (mul_nonneg (mul_nonneg (by norm_num) hρ0) hH0)
  have hB2nn : 0 ≤ B2 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg K))
      (mul_nonneg (mul_nonneg (by norm_num) hK0) hH0))
      (mul_nonneg (mul_nonneg (by norm_num) hρ0) (sq_nonneg Hn))
  have hw10 : 0 ≤ w1 := (frobNorm_nonneg _).trans hw1
  have hw20 : 0 ≤ w2 := (frobNorm_nonneg _).trans hw2
  have hδ0 : 0 ≤ B2 + w2 + B1 * w1 :=
    add_nonneg (add_nonneg hB2nn hw20) (mul_nonneg hB1nn hw10)
  have hWu : ∀ (g : carrierRange L) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (M * g.1.1) = frobNorm M := fun g M ↦ frobNorm_unitary_mul_right M g.1
  -- every path matrix is a ribbon times the reference wire against the coarse value
  have hsplit : ∀ P Lw v : carrierRange L,
      ((P⁻¹ * v).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        (P⁻¹ * Lw).1.1 * (Lw⁻¹ * v).1.1 := fun P Lw v ↦ by
    have e : P⁻¹ * v = (P⁻¹ * Lw) * (Lw⁻¹ * v) := by group
    exact congrArg (fun g : carrierRange L ↦ g.1.1) e
  have hmean : ∀ (Uv : Link4D Nf → carrierRange L) (Lw v : carrierRange L),
      pathMeanMat L Uv ℓ v =
        pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Uv ℓ η σ)⁻¹ * Lw).1.1) *
          (Lw⁻¹ * v).1.1 := fun Uv Lw v ↦ by
    rw [← pathMean_mul_right]
    exact congrArg (pathMean ℓ.2) (funext fun η ↦ funext fun σ ↦ hsplit _ Lw v)
  -- the ribbons: first and second differences of the means
  have hR1 : frobNorm ((1 / 2 : ℝ) •
      (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) -
        pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1))) ≤ B1 := by
    rw [← pathMean_sub, ← pathMean_smul]
    exact frobNorm_pathMean_le ℓ.2 _ fun η hη σ ↦ (hrib η hη σ).2.1
  have hR2 : frobNorm ((1 / 2 : ℝ) •
      (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) +
        pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1)) -
      pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * L0).1.1)) ≤ B2 := by
    rw [← pathMean_add, ← pathMean_smul, ← pathMean_sub]
    exact frobNorm_pathMean_le ℓ.2 _ fun η hη σ ↦ (hrib η hη σ).2.2
  -- the three means of the paths at the three pairs
  have hA := frobNorm_pathMeanMat_sub_one_le L Up ℓ vp hnp
  have hB := frobNorm_pathMeanMat_sub_one_le L Um ℓ vm hnm
  have h0 := frobNorm_pathMeanMat_sub_one_le L U0 ℓ v0 hn0
  have hA2 := frobNorm_pathMeanMat_sq_le L hd2 Up ℓ vp
  have hB2 := frobNorm_pathMeanMat_sq_le L hd2 Um ℓ vm
  have hD : frobNorm ((1 / 2 : ℝ) • (pathMeanMat L Up ℓ vp + pathMeanMat L Um ℓ vm) -
      pathMeanMat L U0 ℓ v0) ≤ B2 + w2 + B1 * w1 := by
    rw [hmean Up Lp vp, hmean Um Lm vm, hmean U0 L0 v0]
    exact frobNorm_prod_second_diff_le _ _ _ _ _ _ hR1 hR2 hw1 hw2 (hWu (Lp⁻¹ * vp))
      (hWu (Lm⁻¹ * vm))
      (fun M ↦ frobNorm_pathMean_range_mul_le L ℓ.2
        (fun η σ ↦ (stapledPathHolonomy U0 ℓ η σ)⁻¹ * L0) M)
  -- every path: the half difference and the second difference at the pairs
  have hpair1 : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((1 / 2 : ℝ) • (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 -
        ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1)) ≤
      B1 + frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * vp).1.1 - (Lm⁻¹ * vm).1.1)) := fun η hη σ ↦ by
    rw [hsplit (stapledPathHolonomy Up ℓ η σ) Lp vp,
      hsplit (stapledPathHolonomy Um ℓ η σ) Lm vm]
    have h := frobNorm_prod_first_diff_le
      (((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1)
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1) ((Lp⁻¹ * vp).1.1) ((Lm⁻¹ * vm).1.1)
      (hWu (Lp⁻¹ * vp))
      (fun M ↦ (frobNorm_unitary_mul_left ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1 M).le)
    linarith only [h, (hrib η hη σ).2.1]
  have hpair2 : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((1 / 2 : ℝ) • (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 +
        ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1) -
        ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1) ≤ B2 + w2 + B1 * w1 := fun η hη σ ↦ by
    rw [hsplit (stapledPathHolonomy Up ℓ η σ) Lp vp,
      hsplit (stapledPathHolonomy Um ℓ η σ) Lm vm,
      hsplit (stapledPathHolonomy U0 ℓ η σ) L0 v0]
    exact frobNorm_prod_second_diff_le _ _ _ _ _ _ (hrib η hη σ).2.1 (hrib η hη σ).2.2
      hw1 hw2 (hWu (Lp⁻¹ * vp)) (hWu (Lm⁻¹ * vm))
      (fun M ↦ (frobNorm_unitary_mul_left ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * L0).1 M).le)
  -- the difference of the real traces of the two outer means
  have htΔ : |(Matrix.trace (pathMeanMat L Up ℓ vp)).re -
      (Matrix.trace (pathMeanMat L Um ℓ vm)).re| ≤
      2 * ε * (B1 + frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * vp).1.1 - (Lm⁻¹ * vm).1.1))) := by
    refine abs_trace_re_pathMean_sub_le ℓ.2 _ _ fun η hη σ ↦ ?_
    have h1 := abs_matrixPlaq_sub_le_near L ((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp)
      ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm) (hnp η hη σ) (hnm η hη σ)
    have h2 := frobNorm_eq_two_mul_half (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 -
      ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1)
    have h3 := hpair1 η hη σ
    have h4 : ε * frobNorm (((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1 -
        ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1) ≤
        ε * (2 * (B1 + frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * vp).1.1 - (Lm⁻¹ * vm).1.1)))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) hε0
    have h5 : |matrixPlaq L ((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp) -
        matrixPlaq L ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm)| ≤
        2 * ε * (B1 + frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * vp).1.1 - (Lm⁻¹ * vm).1.1))) := by
      linarith only [h1, h4]
    exact h5
  -- the midpoint of the real traces, from the unitarity of every path matrix
  have htD : ((Matrix.trace (pathMeanMat L Up ℓ vp)).re +
      (Matrix.trace (pathMeanMat L Um ℓ vm)).re) / 2 -
      (Matrix.trace (pathMeanMat L U0 ℓ v0)).re ≤
      ε * (B2 + w2 + B1 * w1) + (B2 + w2 + B1 * w1) ^ 2 / 2 :=
    trace_re_pathMean_midpoint_le ℓ.2
      (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * vp).1.1)
      (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * vm).1.1)
      (fun η σ ↦ ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * v0).1.1)
      fun η hη σ ↦ matrixPlaq_midpoint_excess_le L _ _ _ (hnp η hη σ) (hnm η hη σ)
        (hpair2 η hη σ)
  have he30 : 0 ≤ ε * (B2 + w2 + B1 * w1) + (B2 + w2 + B1 * w1) ^ 2 / 2 :=
    add_nonneg (mul_nonneg hε0 hδ0) (div_nonneg (sq_nonneg _) (by norm_num))
  have hC := kernel_matrix_midpoint hd2 (pathMeanMat L Up ℓ vp) (pathMeanMat L Um ℓ vm)
    (pathMeanMat L U0 ℓ v0) ha hε0 (by linarith only [hε8]) hδ0 he30 hA hB h0 hA2 hB2 hD htΔ
    htD
  -- the half difference of the reference wire against the difference of the means
  have hη₀ : (fun _ : Fin 4 ↦ false) ∈ faceOffsets4D ℓ.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hz0 : blockSite4D (Nf := Nf) ℓ.1 (fun _ ↦ false) = dblSite4D (Nf := Nf) ℓ.1 :=
    blockSite4D_zeroParity ℓ.1
  have hRp1 : frobNorm
      (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) - 1) ≤
      2 * ε := by
    have e : pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1) - 1 =
        pathMean ℓ.2 fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1 - 1 := by
      rw [pathMean_sub, pathMean_const]
    rw [e]
    refine frobNorm_pathMean_le ℓ.2 _ fun η hη σ ↦ ?_
    have h1 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy Up ℓ η σ) Lp
    have h2 := frobNorm_inv_mul_sub_one L (stapledPathHolonomy Up ℓ η σ) vp
    have h3 := frobNorm_inv_mul_sub_one L Lp vp
    have h4 : frobNorm ((Lp⁻¹ * vp).1.1 - 1) ≤ ε := by
      have h5 := hnp _ hη₀ 1
      rw [stapledPathHolonomy_one_of_tree hUp_tr1 ℓ, hz0] at h5
      exact h5
    have h6 := frobNorm_add_le (Lp.1.1 - vp.1.1)
      (vp.1.1 - (stapledPathHolonomy Up ℓ η σ).1.1)
    rw [sub_add_sub_cancel] at h6
    have h7 := frobNorm_sub_rev Lp.1.1 vp.1.1
    have h8 := hnp η hη σ
    linarith only [h1, h2, h3, h4, h6, h7, h8]
  have hω := frobNorm_right_factor_le
    (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Up ℓ η σ)⁻¹ * Lp).1.1))
    (pathMean ℓ.2 (fun η σ ↦ ((stapledPathHolonomy Um ℓ η σ)⁻¹ * Lm).1.1))
    ((Lp⁻¹ * vp).1.1) ((Lm⁻¹ * vm).1.1) hR1 hRp1 (hWu (Lm⁻¹ * vm))
  rw [← hmean Up Lp vp, ← hmean Um Lm vm] at hω
  have hnΔ := frobNorm_eq_two_mul_half (pathMeanMat L Up ℓ vp - pathMeanMat L Um ℓ vm)
  -- the kernel terms in the closed form
  have hposA : 0 < halfRad (pathMeanMat L Up ℓ vp) := by
    have h := (abs_le.mp ((abs_halfRad_sub_one_le hd2 (pathMeanMat L Up ℓ vp)).trans hA)).1
    linarith only [h, hε8]
  have hposB : 0 < halfRad (pathMeanMat L Um ℓ vm) := by
    have h := (abs_le.mp ((abs_halfRad_sub_one_le hd2 (pathMeanMat L Um ℓ vm)).trans hB)).1
    linarith only [h, hε8]
  have hpos0 : 0 < halfRad (pathMeanMat L U0 ℓ v0) := by
    have h := (abs_le.mp ((abs_halfRad_sub_one_le hd2 (pathMeanMat L U0 ℓ v0)).trans h0)).1
    linarith only [h, hε8]
  rw [kernel_term_eq L hlaw a U0 ℓ v0 hpos0, kernel_term_eq L hlaw a Up ℓ vp hposA,
    kernel_term_eq L hlaw a Um ℓ vm hposB]
  refine ⟨?_, ?_⟩
  · have hb : (B1 + frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * vp).1.1 - (Lm⁻¹ * vm).1.1))) ^ 2 ≤
        (B1 + w1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hB1nn (frobNorm_nonneg _)) (by linarith only [hw1]) 2
    have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg ha0 (sq_nonneg ε))
    linarith only [hC, hb']
  · exact kernel_joint_arith ha hε0 hε8 (frobNorm_nonneg _) (by linarith only [hω, hnΔ]) hC

/-! ## Section 4. The two links of a wire against a coarse value in the two charts -/

/-- The linear part of the matrix of the two fine links from a site `z` along `μ`, inverted,
    times a coarse value, in the chart of the fine field and the chart of the coarse field:
    the coarse displacement `hc` carried by the background to the end of the two links, less
    the displacement of the second link, less the displacement of the first link carried
    over the second. -/
def wireAgainstLin {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (w : unitaryGroup (Fin d) ℂ) (hc : Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D Nf) (μ : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  -Hf (shiftSite4D z μ, μ) +
    ((V_u (shiftSite4D z μ, μ))⁻¹).1 * (-Hf (z, μ)) *
      (((V_u (shiftSite4D z μ, μ))⁻¹)⁻¹).1 +
    (((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w).1 * hc *
      ((((V_u (shiftSite4D z μ, μ))⁻¹ * (V_u (z, μ))⁻¹) * w)⁻¹).1

/-- **THE TWO LINKS OF A WIRE AGAINST A COARSE VALUE IN THE TWO CHARTS.** For three fine
    fields `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` and three coarse fields `Vc_bg exp (Mc ± Hc)`,
    `Vc_bg exp Mc` of the charts of the radius `r_sf_m`, a fine site `z`, a direction `μ` and
    a coarse link `ℓ`, with `B` the sum of the norms of `Hf` at the two links and of `Hc` at
    the coarse link: the linear part `wireAgainstLin` is within `48 (120 r_sf_m) B` of half
    the difference of the matrices `(longTwoStep U z μ)⁻¹ v` at the two outer pairs; that half
    difference is at most `B + 48 (120 r_sf_m) B`; the second difference of the matrices at
    the three pairs is at most `(1/2 + 2) B² + 285 (120 r_sf_m) B²`. -/
theorem wire_against_bounds (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Vc_bg Vcp Vcm Vc0 : Link4D Nc → carrierRange L)
    (Mc Hc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {r_sf_m : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (hMHc_norm : ∀ e, frobNorm (Mc e) + frobNorm (Hc e) ≤ r_sf_m)
    (hHc_skew : ∀ e, (Hc e)ᴴ = -Hc e)
    (hVcp_val : ∀ e,
      (Vcp e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e + Hc e) ∧
      ((Vcp e)⁻¹).1.1 = NormedSpace.exp (-(Mc e + Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVcm_val : ∀ e,
      (Vcm e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e - Hc e) ∧
      ((Vcm e)⁻¹).1.1 = NormedSpace.exp (-(Mc e - Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVc0_val : ∀ e,
      (Vc0 e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e) ∧
      ((Vc0 e)⁻¹).1.1 = NormedSpace.exp (-Mc e) * ((Vc_bg e)⁻¹).1.1)
    (z : Site4D Nf) (μ : Fin 4) (ℓ : Link4D Nc) :
    frobNorm (wireAgainstLin (fun e ↦ (V_bg e).1) Hf (Vc_bg ℓ).1 (Hc ℓ) z μ) ≤
        frobNorm ((1 / 2 : ℝ) • (((longTwoStep Up z μ)⁻¹ * Vcp ℓ).1.1 -
          ((longTwoStep Um z μ)⁻¹ * Vcm ℓ).1.1)) +
          48 * (120 * r_sf_m) *
            (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) ∧
      frobNorm ((1 / 2 : ℝ) • (((longTwoStep Up z μ)⁻¹ * Vcp ℓ).1.1 -
          ((longTwoStep Um z μ)⁻¹ * Vcm ℓ).1.1)) ≤
        (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) +
          48 * (120 * r_sf_m) *
            (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) ∧
      frobNorm ((1 / 2 : ℝ) • (((longTwoStep Up z μ)⁻¹ * Vcp ℓ).1.1 +
          ((longTwoStep Um z μ)⁻¹ * Vcm ℓ).1.1) - ((longTwoStep U0 z μ)⁻¹ * Vc0 ℓ).1.1) ≤
        (1 / 2 + 2) *
            (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) ^ 2 +
          285 * (120 * r_sf_m) *
            (frobNorm (Hf (shiftSite4D z μ, μ)) + frobNorm (Hf (z, μ)) + frobNorm (Hc ℓ)) ^ 2 := by
  have hr_nn : 0 ≤ 120 * r_sf_m := mul_nonneg (by norm_num) hr_sf_m_nn
  obtain ⟨-, hinv⟩ :=
    link_normMidTuple_fwd_inv_lbrc (carrierRange L) V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  obtain ⟨hfwdc, -⟩ :=
    link_normMidTuple_fwd_inv_lbrc (carrierRange L) Vc_bg Vcp Vcm Vc0 Mc Hc hr_sf_m_nn hr_le
      hMHc_norm hHc_skew hVcp_val hVcm_val hVc0_val
  obtain ⟨E2p, E2m, E20, g2p, g2m, g20, t2⟩ := hinv 1 (shiftSite4D z μ, μ)
  obtain ⟨E1p, E1m, E10, g1p, g1m, g10, t1⟩ :=
    hinv ((V_bg (shiftSite4D z μ, μ)).1)⁻¹ (z, μ)
  obtain ⟨Ecp, Ecm, Ec0, gcp, gcm, gc0, tc⟩ :=
    hfwdc (((V_bg (shiftSite4D z μ, μ)).1)⁻¹ * ((V_bg (z, μ)).1)⁻¹) ℓ
  have hK2 : (1 : unitaryGroup (Fin L.repDim) ℂ).1 * (-Hf (shiftSite4D z μ, μ)) *
      ((1 : unitaryGroup (Fin L.repDim) ℂ)⁻¹).1 = -Hf (shiftSite4D z μ, μ) := by
    rw [inv_one]
    change (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * (-Hf (shiftSite4D z μ, μ)) *
      (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = -Hf (shiftSite4D z μ, μ)
    rw [Matrix.one_mul, Matrix.mul_one]
  rw [hK2] at t2
  have hb2 : frobNorm (Hf (shiftSite4D z μ, μ)) ≤ r_sf_m := by
    linarith only [hMH_norm (shiftSite4D z μ, μ), frobNorm_nonneg (Mf (shiftSite4D z μ, μ))]
  have hb1 : frobNorm (Hf (z, μ)) ≤ r_sf_m := by
    linarith only [hMH_norm (z, μ), frobNorm_nonneg (Mf (z, μ))]
  have hbc : frobNorm (Hc ℓ) ≤ r_sf_m := by
    linarith only [hMHc_norm ℓ, frobNorm_nonneg (Mc ℓ)]
  have h21 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le])
    (frobNorm_nonneg (Hf (shiftSite4D z μ, μ))) (frobNorm_nonneg (Hf (z, μ)))
    (by linarith only [hb2, hb1, hr_sf_m_nn]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hr_le, hr_nn]) t2 t1
  have h21w := normMidTuple_weaken_lbrc hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl h21
  have tcw := normMidTuple_weaken_lbrc hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl tc
  have h3 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le])
    (add_nonneg (frobNorm_nonneg (Hf (shiftSite4D z μ, μ))) (frobNorm_nonneg (Hf (z, μ))))
    (frobNorm_nonneg (Hc ℓ)) (by linarith only [hb2, hb1, hbc, hr_sf_m_nn]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_le, hr_nn]) h21w tcw
  have h3w := normMidTuple_weaken_lbrc hr_nn (c0' := 18) (c1' := 48) (c2' := 285) (cz' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl h3
  -- the matrix of the two links against the coarse value is the product of the three tuples
  have key : ∀ (Uv : Link4D Nf → carrierRange L) (vv : carrierRange L)
      (E2 E1 Ec : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      (1 : unitaryGroup (Fin L.repDim) ℂ).1 * ((Uv (shiftSite4D z μ, μ))⁻¹).1.1 =
        E2 * ((1 : unitaryGroup (Fin L.repDim) ℂ) * ((V_bg (shiftSite4D z μ, μ)).1)⁻¹).1 →
      (((V_bg (shiftSite4D z μ, μ)).1)⁻¹).1 * ((Uv (z, μ))⁻¹).1.1 =
        E1 * (((V_bg (shiftSite4D z μ, μ)).1)⁻¹ * ((V_bg (z, μ)).1)⁻¹).1 →
      (((V_bg (shiftSite4D z μ, μ)).1)⁻¹ * ((V_bg (z, μ)).1)⁻¹).1 * vv.1.1 =
        Ec * ((((V_bg (shiftSite4D z μ, μ)).1)⁻¹ * ((V_bg (z, μ)).1)⁻¹) * (Vc_bg ℓ).1).1 →
      ((longTwoStep Uv z μ)⁻¹ * vv).1.1 =
        (E2 * E1 * Ec) *
          ((((V_bg (shiftSite4D z μ, μ)).1)⁻¹ * ((V_bg (z, μ)).1)⁻¹) * (Vc_bg ℓ).1).1 :=
    fun Uv vv E2 E1 Ec g2 g1 gc ↦ by
      have e : (longTwoStep Uv z μ)⁻¹ * vv =
          (Uv (shiftSite4D z μ, μ))⁻¹ * (Uv (z, μ))⁻¹ * vv := by
        unfold longTwoStep
        rw [_root_.mul_inv_rev]
      rw [e]
      change ((Uv (shiftSite4D z μ, μ))⁻¹).1.1 * ((Uv (z, μ))⁻¹).1.1 * vv.1.1 = _
      change (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * _ = _ at g2
      rw [Matrix.one_mul, one_mul] at g2
      rw [g2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((((V_bg (shiftSite4D z μ, μ)).1)⁻¹).1) (((Uv (z, μ))⁻¹).1.1)
        (vv.1.1), g1, Matrix.mul_assoc, gc]
  have ep := key Up (Vcp ℓ) _ _ _ g2p g1p gcp
  have em := key Um (Vcm ℓ) _ _ _ g2m g1m gcm
  have e0 := key U0 (Vc0 ℓ) _ _ _ g20 g10 gc0
  have hb := normMidTuple_bounds h3w
    ((((V_bg (shiftSite4D z μ, μ)).1)⁻¹ * ((V_bg (z, μ)).1)⁻¹) * (Vc_bg ℓ).1)
  rw [← ep, ← em, ← e0] at hb
  exact hb

end

end Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
