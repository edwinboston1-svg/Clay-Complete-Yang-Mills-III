/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D

/-!
# The sharp midpoint inequality of the kernel term of a coarse link, by the slope of the peak

Namespace
`Aperanton.SharpMidpointOfTheKernelTermOfACoarseLinkByTheSlopeOfThePeak4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The function `peak` of the normaliser of SU(2) with its slope `peakSlope`, `peak_le_tangent`,
`peak_add_le`, `mul_peakSlope_le`, the three statements on the radii `radius_ge_of_inner`,
`radius_le_of_sq`, `radius_midpoint_defect`, `sq_radial_bound_le`, `halfRad`, `pathMeanMat`,
`kernel_term_eq` and `PeakNormaliserLaw` of root 2132; `matrixPlaq_midpoint_excess_le`,
`trace_re_pathMean_midpoint_le` and the proof of `kernel_joint_link_midpoint` of root 2320; the
ribbons of root 852 (private there, opened here by name).

## What it proves

1. `peak_mean_le_of_slope`: for `a ≥ 4` and `ρ0 ≥ 9 / 10`, if the mean of two radii exceeds a
   third by at most `g / 2 + E`, `g, E ≥ 0`, the mean of `peak` at the two radii exceeds
   `peak` at the third by at most `(5 / 2) g + 5 E`.
2. `kernel_scalar_midpoint_sharp`: THE MIDPOINT OF THE KERNEL TERM, IN NUMBERS, WITH THE
   CONSTANT OF THE KERNEL. Under the hypotheses of `kernel_scalar_midpoint` of root 2132 the
   term `a (2 ρ - t) - peak (a ρ)` at the third point is at most the mean of the terms at the
   two, less `(a - 5 / 2) / 8 · (1 - 4 ε²)` times the square of the distance of the two, plus
   `2 a ε² b² + 3 a ε δ + 5 (e3 + ε δ + δ²)`.
3. `kernel_matrix_midpoint_sharp`: the same for matrices of the dimension two, with the
   Frobenius distance of the two.
4. `kernel_joint_link_midpoint_sharp`: THE KERNEL TERM OF A COARSE LINK AT THREE PAIRS, WITH
   THE CONSTANT OF THE KERNEL. Under the hypotheses of `kernel_joint_link_midpoint` of root
   2320 (the hypothesis on the tree links of the first outer field is not asked): minus the
   link action plus the logarithm of the normaliser at the middle pair is at most the mean of
   the same at the two outer pairs, less `(a - 5 / 2) / 8 · (1 - 4 ε²) |A - B|²`, plus
   `2 a ε² (B1 + w1)² + 3 a ε δ + 10 ε δ + (15 / 2) δ²`, with `A`, `B` the means of the 192
   path matrices at the two outer pairs and `B1`, `δ`, `w1`, `w2` as in root 2320.

## The row

Root 2132 holds the scalar statement with `a / 32`, and root 2320 carries that constant to
the kernel term of a coarse link; root 2320 says of it that the kernel's own second
derivative along a tangential displacement gives `(a / 8) |A - B|²` at the unit and that the
statement holds a quarter of it. The quarter is lost at one step: the mean of `peak` at two
radii is compared with `peak` at a third through the tangent of `peak`, and the slope of the
tangent is bounded there by `1`, which costs `(a / 2) g` of the gain `a g` of the radii,
`g = ρA + ρB - 2 ρC`. The slope times the sharpness is at most `4 / ρ` (`mul_peakSlope_le` of
root 2132), so the cost is at most `(5 / 2) g`: the gain kept is `(a - 5 / 2) g` and not
`(a / 2) g`. The rest of the two proofs is unchanged.

## The constants at the values the hypotheses force

At `a = 4` the constant is `(3 / 16) (1 - 4 ε²)` against `1 / 8`. At a sharpness of the order
of a coupling `β` it is `(β / 8) (1 - 5 / (2 β)) (1 - 4 ε²)`, four times `β / 32` up to
`5 / (2 β) + 4 ε²`; at `ε = 10⁻⁸` the factor `1 - 4 ε²` is `1 - 4 · 10⁻¹⁶`. In the variance
bound under a modulus along one block variable (root 999, `SVM4` to `SVM6`): with a kernel
modulus `c a / 8` and a curvature `lam` of the mode the stiffness of the integrated slice is
at least `a (lam - (1 - c) a) / (lam + c a)` times the square of the mode, which is positive
only for `lam > (1 - c) a`. At `c = 1 / 4` that asks `lam > (3 / 4) a`; at the constant of
this module it asks `lam > 5 / 2 + 4 ε² a`.

## The controls

With `A = B` the statements read the midpoint excess of the real traces and of `peak` alone,
as in roots 2132 and 2320. The constant is at most `a / 8`, the second derivative of the
kernel term along a tangential displacement at the unit.

## The field it works towards

The kernel part of the joint midpoint inequality of the regional chart potential (roots 2337,
2358) with its full constant, for the ceiling of the box variance of the force of a move of
the coarse field (the hypothesis `hv` of the midpoint inequality of the chart free energy
along a right move) and the stiffness from below of the integrated slices at the rungs below
the top: the lower half of part (d1) of the rung theorem (the plan of the seven statements,
section 3), the fields `hrung`, `hpos`, `hneg` of root 2215, the moment clause of
`CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`peak_mean_le_of_slope`; `kernel_scalar_midpoint_sharp`; `kernel_matrix_midpoint_sharp`;
`kernel_joint_link_midpoint_sharp`.

## The domain of the statements

1, 2: reals with `a ≥ 4`. 3: matrices of the dimension two. 4: groups of the dimension two
with `PeakNormaliserLaw` (SU(2): root 2132), `a ≥ 4`, the chart of root 852 with
`120000 r_sf_m + 10 r_plaq ≤ 10⁻⁸`, every path at each of the three pairs within `ε ≤ 10⁻⁸`
of the unit.
-/

set_option autoImplicit false

namespace Aperanton.SharpMidpointOfTheKernelTermOfACoarseLinkByTheSlopeOfThePeak4D

noncomputable section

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
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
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
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
open private MidpointBounded_lbrc stapledRibbon_midpointBounded_lbrc twoCellPlaqRms_lbrc
  twoCellLinkRms_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The mean of `peak` at two radii, by the slope of its tangent -/

/-- **The mean of `peak` at two radii against `peak` at a third, by the slope.** For `a ≥ 4`
    and `ρ0 ≥ 9 / 10`: if the mean of the two radii exceeds the third by at most `g / 2 + E`,
    the mean of `peak` exceeds `peak` at the third by at most `(5 / 2) g + 5 E`. -/
theorem peak_mean_le_of_slope {a ρA ρB ρ0 g E : ℝ} (ha : 4 ≤ a) (hρ0 : 9 / 10 ≤ ρ0)
    (hg : 0 ≤ g) (hE : 0 ≤ E) (hs : (ρA + ρB) / 2 - ρ0 ≤ g / 2 + E) :
    (SU2StapledNormalizer4D.peak (a * ρA) + SU2StapledNormalizer4D.peak (a * ρB)) / 2 ≤
      SU2StapledNormalizer4D.peak (a * ρ0) + 5 / 2 * g + 5 * E := by
  have ha0 : 0 < a := by linarith only [ha]
  have hρ0_pos : 0 < ρ0 := by linarith only [hρ0]
  have hπ0 := peakSlope_nonneg (a * ρ0)
  have hπa : a * peakSlope (a * ρ0) ≤ 5 := by
    have h1 := mul_peakSlope_le ha0 hρ0_pos
    have h2 : 4 / ρ0 ≤ 5 := by
      rw [div_le_iff₀ hρ0_pos]
      linarith only [hρ0]
    linarith only [h1, h2]
  have hmid := peak_add_le (a * ρA) (a * ρB)
  have htan := peak_le_tangent (a * ρ0) ((a * ρA + a * ρB) / 2)
  have hs' : (a * ρA + a * ρB) / 2 - a * ρ0 ≤ a * (g / 2 + E) := by
    have h := mul_le_mul_of_nonneg_left hs ha0.le
    linarith only [h]
  have h1 := mul_le_mul_of_nonneg_left hs' hπ0
  have h2 : a * peakSlope (a * ρ0) * (g / 2) ≤ 5 * (g / 2) :=
    mul_le_mul_of_nonneg_right hπa (by linarith only [hg])
  have h3 : a * peakSlope (a * ρ0) * E ≤ 5 * E := mul_le_mul_of_nonneg_right hπa hE
  have e : peakSlope (a * ρ0) * (a * (g / 2 + E)) =
      a * peakSlope (a * ρ0) * (g / 2) + a * peakSlope (a * ρ0) * E := by ring
  linarith only [hmid, htan, h1, h2, h3, e]

/-! ## Section 2. The midpoint of the kernel term, in numbers -/

/-- **THE MIDPOINT OF THE KERNEL TERM, IN NUMBERS, WITH THE CONSTANT OF THE KERNEL.** Under the
    hypotheses of `kernel_scalar_midpoint` of root 2132: the term `a (2 ρ - t) - peak (a ρ)`
    at the third point is at most the mean of the terms at the two, less
    `(a - 5 / 2) / 8 · (1 - 4 ε²)` times the square of the distance of the two, plus
    `2 a ε² b² + 3 a ε δ + 5 (e3 + ε δ + δ²)`. -/
theorem kernel_scalar_midpoint_sharp {a ρA ρB ρC ρ0 nΔ δ tA tB t0 ε b e3 : ℝ}
    (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hδ : 0 ≤ δ) (he3 : 0 ≤ e3)
    (hnΔ : 0 ≤ nΔ)
    (hA1 : |ρA - 1| ≤ ε) (hB1 : |ρB - 1| ≤ ε) (h01 : |ρ0 - 1| ≤ ε)
    (hAle : ρA ≤ 1) (hBle : ρB ≤ 1) (hCle : ρC ≤ 1)
    (hpar : ρA ^ 2 + ρB ^ 2 = 2 * ρC ^ 2 + nΔ ^ 2 / 4)
    (htri : 2 * ρC ≤ ρA + ρB)
    (hcs : 2 * ρ0 ^ 2 + (((tA + tB) / 2 - t0) - ε * δ) ≤ 2 * ρC * ρ0)
    (hup : 2 * ρC ^ 2 ≤ 2 * ρ0 ^ 2 + 2 * (((tA + tB) / 2 - t0) + ε * δ) + δ ^ 2)
    (hrad : |ρA ^ 2 - ρB ^ 2| ≤ |tA - tB| + nΔ * ε)
    (htΔ : |tA - tB| ≤ 2 * ε * b)
    (htD : |(tA + tB) / 2 - t0| ≤ 3 / 2 * δ)
    (htDup : (tA + tB) / 2 - t0 ≤ e3) :
    a * (2 * ρ0 - t0) - SU2StapledNormalizer4D.peak (a * ρ0) ≤
      ((a * (2 * ρA - tA) - SU2StapledNormalizer4D.peak (a * ρA)) +
        (a * (2 * ρB - tB) - SU2StapledNormalizer4D.peak (a * ρB))) / 2 -
        (a - 5 / 2) / 8 * (1 - 4 * ε ^ 2) * nΔ ^ 2 + 2 * a * ε ^ 2 * b ^ 2 +
        3 * a * ε * δ + 5 * (e3 + ε * δ + δ ^ 2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hρ0_lo : 9 / 10 ≤ ρ0 := by linarith only [(abs_le.mp h01).1, hε]
  have hρA_lo : 9 / 10 ≤ ρA := by linarith only [(abs_le.mp hA1).1, hε]
  have hρB_lo : 9 / 10 ≤ ρB := by linarith only [(abs_le.mp hB1).1, hε]
  have hεδ : 0 ≤ ε * δ := mul_nonneg hε0 hδ
  have hE0 : 0 ≤ e3 + ε * δ + δ ^ 2 := add_nonneg (add_nonneg he3 hεδ) (sq_nonneg δ)
  have hτ0 : 0 ≤ |tA - tB| + nΔ * ε := add_nonneg (abs_nonneg _) (mul_nonneg hnΔ hε0)
  have hR1 := radius_ge_of_inner hε0 hε hδ h01 hcs htD
  have hR2 := radius_le_of_sq hε0 hδ he3 (by linarith only [hρ0_lo]) hup htDup
  have hR3 := radius_midpoint_defect (by linarith only [hρA_lo]) (by linarith only [hρB_lo])
    hAle hBle hCle hpar htri hrad
  have hg0 : 0 ≤ ρA + ρB - 2 * ρC := by linarith only [htri]
  have hpk := peak_mean_le_of_slope (ρA := ρA) (ρB := ρB) ha hρ0_lo hg0 hE0
    (by linarith only [hR2])
  have hτ2 := sq_radial_bound_le hτ0 le_rfl htΔ
  have h7 := mul_le_mul_of_nonneg_left hR1 ha0.le
  have h8 := mul_le_mul_of_nonneg_left hR3 (by linarith only [ha] : (0 : ℝ) ≤ a - 5 / 2)
  have h9 := mul_le_mul_of_nonneg_left hτ2
    (by linarith only [ha] : (0 : ℝ) ≤ (a - 5 / 2) / 4)
  have h11 : 0 ≤ ε ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg ε) (sq_nonneg b)
  linarith only [hpk, h7, h8, h9, h11]

/-! ## Section 3. The midpoint of the kernel term, for matrices -/

/-- **THE MIDPOINT OF THE KERNEL TERM, FOR MATRICES, WITH THE CONSTANT OF THE KERNEL.** In the
    dimension two, for matrices `A`, `B`, `Q0` within `ε ≤ 1 / 10` of the unit, `A` and `B` of
    the square of the norm at most two, with the half sum of `A` and `B` within `δ` of `Q0`:
    the term `a (2 halfRad - Re tr) - peak (a halfRad)` at `Q0` is at most the mean of the
    terms at `A` and `B`, less `(a - 5 / 2) / 8 · (1 - 4 ε²)` times the square of the
    Frobenius distance of `A` and `B`, plus `2 a ε² b² + 3 a ε δ + 5 (e3 + ε δ + δ²)`. -/
theorem kernel_matrix_midpoint_sharp {d : ℕ} (hd : (d : ℝ) = 2)
    (A B Q0 : Matrix (Fin d) (Fin d) ℂ) {a ε δ b e3 : ℝ}
    (ha : 4 ≤ a) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hδ : 0 ≤ δ) (he3 : 0 ≤ e3)
    (hA : frobNorm (A - 1) ≤ ε) (hB : frobNorm (B - 1) ≤ ε) (h0 : frobNorm (Q0 - 1) ≤ ε)
    (hA2 : frobNorm A ^ 2 ≤ 2) (hB2 : frobNorm B ^ 2 ≤ 2)
    (hD : frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ≤ δ)
    (htΔ : |(Matrix.trace A).re - (Matrix.trace B).re| ≤ 2 * ε * b)
    (htD : ((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re ≤ e3) :
    a * (2 * halfRad Q0 - (Matrix.trace Q0).re) -
        SU2StapledNormalizer4D.peak (a * halfRad Q0) ≤
      ((a * (2 * halfRad A - (Matrix.trace A).re) -
            SU2StapledNormalizer4D.peak (a * halfRad A)) +
          (a * (2 * halfRad B - (Matrix.trace B).re) -
            SU2StapledNormalizer4D.peak (a * halfRad B))) / 2 -
        (a - 5 / 2) / 8 * (1 - 4 * ε ^ 2) * frobNorm (A - B) ^ 2 + 2 * a * ε ^ 2 * b ^ 2 +
        3 * a * ε * δ + 5 * (e3 + ε * δ + δ ^ 2) := by
  obtain ⟨-, hs32, hs2, hsp⟩ := sqrt_two_facts
  obtain ⟨hpar, hexp, hip, hdif⟩ := frobNorm_mean_relations A B Q0
  have htDD := trace_re_halfSum_sub A B Q0
  have hCone := frobNorm_halfSum_sub_one_le A B hA hB
  have hnA := frobNorm_eq_sqrt_two_mul_halfRad A
  have hnB := frobNorm_eq_sqrt_two_mul_halfRad B
  have hnC := frobNorm_eq_sqrt_two_mul_halfRad ((1 / 2 : ℝ) • (A + B))
  have hn0 := frobNorm_eq_sqrt_two_mul_halfRad Q0
  have hqA := halfRad_sq A
  have hqB := halfRad_sq B
  have hqC := halfRad_sq ((1 / 2 : ℝ) • (A + B))
  have hq0 := halfRad_sq Q0
  -- the inner product of the third matrix with the second difference
  have hin := abs_le.mp (abs_frobInner_sub_trace_le Q0 ((1 / 2 : ℝ) • (A + B) - Q0) hε0 h0 hD)
  rw [htDD] at hin
  -- the hypotheses of the statement in numbers
  have hA1 : |halfRad A - 1| ≤ ε := (abs_halfRad_sub_one_le hd A).trans hA
  have hB1 : |halfRad B - 1| ≤ ε := (abs_halfRad_sub_one_le hd B).trans hB
  have h01 : |halfRad Q0 - 1| ≤ ε := (abs_halfRad_sub_one_le hd Q0).trans h0
  have hAle : halfRad A ≤ 1 := halfRad_le_one hA2
  have hBle : halfRad B ≤ 1 := halfRad_le_one hB2
  have hCle : halfRad ((1 / 2 : ℝ) • (A + B)) ≤ 1 := by
    refine halfRad_le_one ?_
    linarith only [hpar, hA2, hB2, sq_nonneg (frobNorm (A - B))]
  have hpar' : halfRad A ^ 2 + halfRad B ^ 2 =
      2 * halfRad ((1 / 2 : ℝ) • (A + B)) ^ 2 + frobNorm (A - B) ^ 2 / 4 := by
    linarith only [hpar, hqA, hqB, hqC]
  have htri : 2 * halfRad ((1 / 2 : ℝ) • (A + B)) ≤ halfRad A + halfRad B := by
    have h1 : frobNorm ((1 / 2 : ℝ) • (A + B)) ≤ (frobNorm A + frobNorm B) / 2 := by
      rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [frobNorm_add_le A B]
    rw [hnA, hnB, hnC] at h1
    have h2 : Real.sqrt 2 * (2 * halfRad ((1 / 2 : ℝ) • (A + B))) ≤
        Real.sqrt 2 * (halfRad A + halfRad B) := by linarith only [h1]
    exact le_of_mul_le_mul_left h2 hsp
  have hcs : 2 * halfRad Q0 ^ 2 +
      ((((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re) - ε * δ) ≤
      2 * halfRad ((1 / 2 : ℝ) • (A + B)) * halfRad Q0 := by
    have h1 := (abs_le.mp (PlaquetteBCHSymanzikExpansion4D.abs_frobInner_le_frobNorm_mul Q0
      ((1 / 2 : ℝ) • (A + B)))).2
    have h2 : frobNorm Q0 * frobNorm ((1 / 2 : ℝ) • (A + B)) =
        2 * halfRad ((1 / 2 : ℝ) • (A + B)) * halfRad Q0 := by
      rw [hn0, hnC]
      linear_combination (halfRad Q0 * halfRad ((1 / 2 : ℝ) • (A + B))) * hs2
    linarith only [h1, h2, hip, hq0, hin.1]
  have hup : 2 * halfRad ((1 / 2 : ℝ) • (A + B)) ^ 2 ≤ 2 * halfRad Q0 ^ 2 +
      2 * ((((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re) +
        ε * δ) + δ ^ 2 := by
    have h1 : frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hD 2
    linarith only [h1, hexp, hqC, hq0, hin.2]
  have hrad : |halfRad A ^ 2 - halfRad B ^ 2| ≤
      |(Matrix.trace A).re - (Matrix.trace B).re| + frobNorm (A - B) * ε := by
    have h1 : halfRad A ^ 2 - halfRad B ^ 2 = frobInner (A - B) ((1 / 2 : ℝ) • (A + B)) := by
      linarith only [hqA, hqB, hdif]
    have h2 := abs_frobInner_sub_trace_le ((1 / 2 : ℝ) • (A + B)) (A - B) hε0 hCone le_rfl
    have h3 : (Matrix.trace (A - B)).re = (Matrix.trace A).re - (Matrix.trace B).re := by
      rw [← frobInner_one_left, frobInner_sub_right, frobInner_one_left, frobInner_one_left]
    rw [h3, frobInner_symm] at h2
    rw [h1]
    have h4 := abs_sub_abs_le_abs_sub (frobInner (A - B) ((1 / 2 : ℝ) • (A + B)))
      ((Matrix.trace A).re - (Matrix.trace B).re)
    linarith only [h2, h4]
  have htDabs : |((Matrix.trace A).re + (Matrix.trace B).re) / 2 - (Matrix.trace Q0).re| ≤
      3 / 2 * δ := by
    rw [← htDD, ← frobInner_one_left]
    have h1 := PlaquetteBCHSymanzikExpansion4D.abs_frobInner_le_frobNorm_mul 1
      ((1 / 2 : ℝ) • (A + B) - Q0)
    rw [frobNorm_one, hd] at h1
    have h2 : Real.sqrt 2 * frobNorm ((1 / 2 : ℝ) • (A + B) - Q0) ≤ 3 / 2 * δ :=
      mul_le_mul hs32 hD (frobNorm_nonneg _) (by norm_num)
    linarith only [h1, h2]
  exact kernel_scalar_midpoint_sharp ha hε0 hε hδ he3 (frobNorm_nonneg (A - B)) hA1 hB1 h01 hAle
    hBle hCle hpar' htri hcs hup hrad htΔ htDabs htD

/-! ## Section 4. The kernel term of a coarse link at three pairs -/

set_option maxHeartbeats 1600000 in
-- The statement welds the 192 ribbons of root 852, the law of the peak and the midpoint of
-- the kernel term for matrices at one coarse link, as root 2320 does; the elaboration of the
-- weld exceeds the default limit.
/-- **THE KERNEL TERM OF A COARSE LINK AT THREE PAIRS, WITH THE CONSTANT OF THE KERNEL.** Under
    the hypotheses of `kernel_joint_link_midpoint` of root 2320, the one on the tree links of
    the first outer field not asked: minus the link action plus the logarithm of the
    normaliser at the middle pair is at most the mean of the same at the two outer pairs,
    less `(a - 5 / 2) / 8 · (1 - 4 ε²)` times the square of the distance of the two means of
    the paths, plus `2 a ε² (B1 + w1)² + 3 a ε δ + 10 ε δ + (15 / 2) δ²`. -/
theorem kernel_joint_link_midpoint_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    {a r_sf_m r_plaq ε w1 w2 : ℝ} (ha : 4 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hrplaq : 0 ≤ r_plaq) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hρ8 : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 10 ^ 8)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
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
    -stapledLinkAct (matrixPlaq L) a U0 ℓ v0 +
        Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a U0 ℓ) ≤
      ((-stapledLinkAct (matrixPlaq L) a Up ℓ vp +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Up ℓ)) +
        (-stapledLinkAct (matrixPlaq L) a Um ℓ vm +
          Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) a Um ℓ))) / 2 -
      (a - 5 / 2) / 8 * (1 - 4 * ε ^ 2) *
        frobNorm (pathMeanMat L Up ℓ vp - pathMeanMat L Um ℓ vm) ^ 2 +
      2 * a * ε ^ 2 * (216 * twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ +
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
          4536 * (120000 * r_sf_m + 10 * r_plaq) * twoCellLinkRms_lbrc hNf Hf ℓ) * w1) ^ 2 := by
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
  have hC := kernel_matrix_midpoint_sharp hd2 (pathMeanMat L Up ℓ vp) (pathMeanMat L Um ℓ vm)
    (pathMeanMat L U0 ℓ v0) ha hε0 (by linarith only [hε8]) hδ0 he30 hA hB h0 hA2 hB2 hD htΔ
    htD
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
  have hb : (B1 + frobNorm ((1 / 2 : ℝ) • ((Lp⁻¹ * vp).1.1 - (Lm⁻¹ * vm).1.1))) ^ 2 ≤
      (B1 + w1) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hB1nn (frobNorm_nonneg _)) (by linarith only [hw1]) 2
  have hb' := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha0) (sq_nonneg ε))
  linarith only [hC, hb']

end

end Aperanton.SharpMidpointOfTheKernelTermOfACoarseLinkByTheSlopeOfThePeak4D
