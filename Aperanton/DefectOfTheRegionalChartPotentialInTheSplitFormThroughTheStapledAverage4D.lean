/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
import Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
/-!
# The defect of the regional chart potential in the split form through the stapled average

Namespace
`Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regStapledChartNegLogDensity`, `regActiveCoarseLinks`, `regCollarBlocks` (root 852), the
chart potential of a region at a coarse field; `RegChartJointMidpoint` (root 2358), its joint
midpoint inequality at three coarse fields, with the kernel part `a / 32` times the squared
distances of the means of the paths `pathMeanMat` (root 2132) and the errors `jointLinkErr`
of the links (root 2337, from `kernel_joint_link_midpoint` of root 2320);
`regChart_three_fields_chart`, `lieMat`, `regChartHalfDiffEucl` (root 2377), the three fields
of a regional chart as a chart of matrices; the plaquette sum of a region with two weights and
`weighted_sq_sub_le_sq` (root 2386); `frobNorm_half_pathMean_sub_le` (root 2419), half the
difference of the means of the paths against `Hc - linStapledAvg Hf ℓ`; `linStapledAvg`,
`linStapledPath`, `linPlaqCurl`, `extendTreeZero` (root 485).

## What it proves

1. `linStapledAvg_eq_zero_of_two_blocks`: the stapled average at a coarse link of a field of
   matrices that vanishes on the links of the two blocks of the link is zero.
   `linStapledAvg_map_lin`, `lieMatLM`, `linStapledAvg_lieMat`: the stapled average commutes
   with a linear map; the stapled average of the matrices of a field of vectors is the matrix
   of the stapled average of the vectors.
2. `jointLinkErr_le`: THE ERROR OF A LINK. With `w1 = 2 B`, `w2 = 3 B²`, an alignment
   `ε ≤ ϑ / 10⁷`, `ρ ≤ 10⁻⁸`, `K², H², B² ≤ ϑ / 10¹³`, `ϑ ≤ 1`, `a ≥ 4`:
   `jointLinkErr a ε ρ K H (2 B) (3 B²) ≤ a ϑ (K² + H² + B²)`.
3. `stap_defect_core`: THE CORE, FOR A KERNEL COEFFICIENT `κ ≥ 0`. Three fine fields
   `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` and three coarse fields `Vc_bg exp (Mc ± Hc)`,
   `Vc_bg exp Mc` of the charts of the radius `r`, `Hf` the matrices of a field of vectors `Wd`
   that vanishes outside a region, `Hc` the matrices of a field of vectors `Yc` that vanishes
   off the active coarse links, the backgrounds within `ρ` and `ρc` of the unit,
   `132 (ρ + ρc + 2 r) ≤ 1`, weights `0 ≤ σ < 1`, `0 ≤ ω`, `σ (1 + ω) ≤ ω`, `θ ≤ 1`. FROM a
   joint midpoint inequality of three numbers `Fm`, `F1`, `F2` in the form of the means of the
   paths, `Fm ≤ (F1 + F2) / 2 - (β / 2) Σ_p |cov curl Hf p|² - κ Σ_ℓ |A_ℓ - B_ℓ|² + cH Δ2 +
   Σ_ℓ Eℓ ℓ (w1 ℓ) (w2 ℓ)` (`A_ℓ`, `B_ℓ` the means of the paths at the two outer pairs), with
   errors of the links that at `w1 = 2 B`, `w2 = 3 B²`, `0 ≤ B ≤ 3 r`, are at most `τ` times
   the sum of the squares of the two two-cell norms and of `B`, and `8 τ ≤ θ β / 2`:
   `Fm + (β / 2) (1 - θ) σ Σ_p |curl Wd p|² + 4 κ σ Σ_ℓ |Yc ℓ - linStapledAvg Wd ℓ|²
     - fineMassErrS Σ |Wd|² - coarseMassErrS Σ |Yc|² ≤ (F1 + F2) / 2`
   (`Wd` taken as zero at the tree links, `extendTreeZero`),
   `fineMassErrS = 432 β (1 - θ) ω ρ² + 1600 κ ω η² + 4 cβ + 14 τ`,
   `coarseMassErrS = 2 κ ω η² + 3 τ`, `η = 73 (ρ + ρc + 2 r)`.
4. `RegChartStapDefectAt`: THE STATEMENT OF A REGION AT A KERNEL COEFFICIENT. For a function
   `kap` of the sharpness and of the alignment `ε = 2 r_align + (15 / 2) · 2 √m r_sf`: for the
   chart potential of a region at three coarse fields of a chart, under `8 a ϑ ≤ θ β / 2`,
   the inequality of 3 at `κ = kap a ε` and `τ = a ϑ`, `Wd` the half difference of the
   embedded vectors of the two points. `regChart_stap_defect_of_joint`,
   `regChart_stap_defect_of_peakNormaliserLaw`, `su2_regChart_stap_defect`: from
   `RegChartJointMidpoint` (root 2358) the statement holds at `kap a ε = a / 32`, with the
   kernel part `(a / 8) σ Σ_ℓ |Yc ℓ - linStapledAvg Wd ℓ|²`: for every group of the dimension
   two whose normalisers obey the law of the peak, and for SU(2).

## The row

Root 2386 holds the same statement through the reference wire: the kernel part
`(a / 17) σ Σ_ℓ |Yc ℓ - wire of Wd at ℓ|²` under the condition `93320 a ≤ θ β / 2`, which
keeps the sharpness below the coupling over `186640`; the factor is the share of the curl
form that the reading of the means of the paths through one wire pays (root 2368). Root 2419
reads the means of the paths themselves: half their difference is `Hc - linStapledAvg Hf ℓ`
within a multiple `ρ + ρc + 2 r` of the displacement. Here that reading is put into the joint
midpoint inequality of root 2358. The kernel part stands on the stapled average, the block
variable of the step, with the coefficient `4 κ`, and no part of the curl form is paid for
it: the condition between the sharpness and the coupling is `8 a ϑ ≤ θ β / 2`, with `ϑ` the
weight that the hypotheses tie to the radii alone (`ε ≤ ϑ / 10⁷`, `(56 r)² ≤ ϑ / 10¹³`).

## The constants at the values the hypotheses force

`jointLinkErr_le`: the proof holds the quotient of the two sides below
`186624 / 10¹⁴ + (3 + 10 / 4 + 15 / 8) · 153172 / 10⁷ = 0.112964`. At `κ = a / 32`, `τ = a ϑ`:
`fineMassErrS = 432 β (1 - θ) ω ρ² + 50 a ω η² + 4 cβ + 14 a ϑ`,
`coarseMassErrS = (a / 16) ω η² + 3 a ϑ`. At `θ = 1 / 2` and `ϑ = 1 / 32` the condition
`8 a ϑ ≤ θ β / 2` reads `a ≤ β`, and the hypotheses on the radii at `r_align = 0` read
`2 √m r_sf ≤ (2 / 15) ϑ / 10⁷ = 4.1667 · 10⁻¹⁰` (the bound `√(ϑ / 10¹³) / 56 = 9.98 · 10⁻¹⁰`
of the second is weaker). At `ρ = ρc = 10⁻⁴` with that radius: `η = 0.0146`,
`η² = 2.1316 · 10⁻⁴`, `132 (ρ + ρc + 2 r) = 0.0264`. The term `14 a ϑ` of `fineMassErrS` is at
most `(7 / 4) θ (β / 2)` under the condition: a share `7 θ / 4` of the coefficient of the curl
form, as an error of the kind of a mass.

## The controls

A floating-point control, no part of the proof (`proofplan_1219/vf/na_control.cjs`, output
`na_control.out`): `jointLinkErr_le` at 400000 points of its hypotheses has no violation, the
largest quotient of its two sides is `0.0333`; `stap_defect_arith` at 200000 points of its
hypotheses has no violation. At `Wd = 0`, `Yc = 0` and equal points the three pairs agree and
the statement of a region reads `F ≤ F`. The kernel part vanishes where the coarse
displacement is the stapled average of the fine one. A quadratic `(a / 2) |V - Q U|²` has the
midpoint defect `(a / 2) |Yc - Q Wd|²`; the coefficient `4 κ = a / 8` at `κ = a / 32` is a
quarter of `a / 2`.

## The field it works towards

The fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top, through the lower
side of part (d1) of the rung theorem (the plan of the seven statements, section 3): the
second difference of the free energy of a region from below by the value of the split form at
a lift (root 2417) takes its split form from root 2386; with this statement the form is the
one of the block step, `(β / 2) (1 - θ) σ |curl Wd|² + 4 κ σ |Yc - linStapledAvg Wd|²`, and the
sharpness of a level is not tied to its coupling. The core is typed for every kernel
coefficient `κ`, so a joint midpoint inequality with a larger coefficient of the means of the
paths enters it as it stands, and the statement of a region is one proposition at every
function `kap`.

## The names it supplies

`linCondStep_eq_zero_of_link`; `linStapledPath_eq_zero_of_two_blocks`;
`linStapledAvg_eq_zero_of_two_blocks`; `linStapledAvg_map_lin`; `lieMatLM`;
`linStapledAvg_lieMat`; `regActive_shift_mem_collar_one`; `joint_err_arith`;
`jointLinkErr_le`; `fineMassErrS`; `coarseMassErrS`; `stap_defect_arith`; `stap_defect_core`;
`RegChartStapDefectAt`; `regChart_stap_defect_of_joint`;
`regChart_stap_defect_of_peakNormaliserLaw`; `su2_regChart_stap_defect`.

## The proofs

(1) The linear form of a path is a sum over ten links of the two blocks
(`linStapledPath_eq_steps` of root 2419); the linear map through the sums. (2) The square of
the ribbon part with the wire is at most `186624 (K² + H² + B²)` and the second-order part at
most `153172 (K² + H² + B²)` and at most `ϑ / 10⁷`; four products. (3) The bounds `2 b`,
`3 b²` of the wire as in root 2386; at an active link, root 2419 with the two backgrounds
within `ρ + ρc` gives `|Hc - linStapledAvg Hf| ≤ |A - B| / 2 + (η / 2) (|Hc| + 10 R)`, `R` the
two-cell norm of the links, so `σ |Hc - linStapledAvg Hf|² - ω η² (|Hc|² / 2 + 50 R²) ≤
|A - B|² / 4` by `weighted_sq_sub_le_sq`; the sums over the active links (the squares of the
two-cell norms sum to eight times the sums over the lattice), the plaquette sum of root 2386,
and the arithmetic. (4) (3) at the three fields of a regional chart (root 2377) with the
errors of root 2337 and (2).
-/

set_option autoImplicit false

namespace Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D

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
open Aperanton.JointMidpointOfTheKernelTermOfACoarseLinkAtThreeFineFieldsAndThreeCoarseValues4D
open Aperanton.JointMidpointOfTheKernelTermsAndOfTheThreePartPotentialOfARegion4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
open Aperanton.JointMidpointOfTheRegionalChartPotentialInTheFormOfTheReferenceWire4D
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D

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

/-! ## Section 1. The stapled average of a field of matrices of vectors -/

/-- A conditional step of a field that vanishes at the link of the step is zero. -/
theorem linCondStep_eq_zero_of_link {E : Type*} [Zero E] {Nf : Fin 4 → ℕ} (A : Link4D Nf → E)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) (h : A (y, ν) = 0) : linCondStep A y ν b = 0 := by
  cases b
  · rfl
  · exact h

/-- The linear form of a stapled path of a field of matrices that vanishes on the links of
    the two blocks of the coarse link is zero. -/
theorem linStapledPath_eq_zero_of_two_blocks {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc)
    (hA : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) → A e = 0)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    linStapledPath A ℓ η σ = 0 := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  obtain ⟨n0, n1, n2, n3⟩ := fineBlock4D_stepSites hNf ℓ.1 η σ
  obtain ⟨f0, f1, f2, f3⟩ := fineBlock4D_stepSites hNf (shiftSite4D ℓ.1 ℓ.2) η σ
  have hz1 : fineBlock4D hNf (blockSite4D (Nf := Nf) ℓ.1 η) = ℓ.1 :=
    fineBlock4D_blockSite4D hNf ℓ.1 η
  have hz2 : fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) = ℓ.1 := by
    rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
    exact fineBlock4D_blockSite4D hNf ℓ.1 _
  have a0 := linCondStep_eq_zero_of_link A (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0))
    (hA (dblSite4D (Nf := Nf) ℓ.1, σ 0) (Or.inl n0))
  have a1 := linCondStep_eq_zero_of_link A (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1))
    (hA (stepSite1 (Nf := Nf) ℓ.1 η σ, σ 1) (Or.inl n1))
  have a2 := linCondStep_eq_zero_of_link A (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2))
    (hA (stepSite2 (Nf := Nf) ℓ.1 η σ, σ 2) (Or.inl n2))
  have a3 := linCondStep_eq_zero_of_link A (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3))
    (hA (stepSite3 (Nf := Nf) ℓ.1 η σ, σ 3) (Or.inl n3))
  have b0 := linCondStep_eq_zero_of_link A (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
    (σ 0) (η (σ 0)) (hA (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2), σ 0) (Or.inr f0))
  have b1 := linCondStep_eq_zero_of_link A
    (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 1) (η (σ 1))
    (hA (stepSite1 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ, σ 1) (Or.inr f1))
  have b2 := linCondStep_eq_zero_of_link A
    (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 2) (η (σ 2))
    (hA (stepSite2 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ, σ 2) (Or.inr f2))
  have b3 := linCondStep_eq_zero_of_link A
    (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ) (σ 3) (η (σ 3))
    (hA (stepSite3 (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η σ, σ 3) (Or.inr f3))
  have w1 := hA (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) (Or.inl hz1)
  have w2 := hA (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) (Or.inl hz2)
  rw [linStapledPath_eq_steps]
  simp only [a0, a1, a2, a3, b0, b1, b2, b3, w1, w2, add_zero, sub_zero]

/-- The stapled average of a field of matrices that vanishes on the links of the two blocks
    of the coarse link is zero. -/
theorem linStapledAvg_eq_zero_of_two_blocks {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc)
    (hA : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) → A e = 0) :
    linStapledAvg A ℓ = 0 := by
  unfold linStapledAvg
  refine smul_eq_zero_of_right _ ?_
  exact Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun σ _ ↦
    linStapledPath_eq_zero_of_two_blocks hNf A ℓ hA hη σ

/-- The stapled average commutes with a linear map. -/
theorem linStapledAvg_map_lin {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (T : E →ₗ[ℝ] E') {Nf Nc : Fin 4 → ℕ}
    (A : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg (fun e ↦ T (A e)) ℓ = T (linStapledAvg A ℓ) := by
  unfold linStapledAvg linStapledPath linFwdTrans linLongTwoStep linCondStep
  simp only [map_smul, map_sum, map_add, map_sub]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  cases η (σ 0) <;> cases η (σ 1) <;> cases η (σ 2) <;> cases η (σ 3) <;> simp

/-- The matrix of a vector of the chart, as a linear map. -/
def lieMatLM (L : IsCompactConnectedSimpleLieGroup G) :
    EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))) →ₗ[ℝ]
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ where
  toFun := lieMat L
  map_add' v w := lieMat_add L v w
  map_smul' c v := by
    rw [RingHom.id_apply]
    exact lieMat_smul L c v

/-- The stapled average of the field of the matrices of a field of vectors is the matrix of
    the stapled average of the field of vectors. -/
theorem linStapledAvg_lieMat (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (W : Link4D Nf → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) (ℓ : Link4D Nc) :
    linStapledAvg (fun e ↦ lieMat L (W e)) ℓ = lieMat L (linStapledAvg W ℓ) :=
  linStapledAvg_map_lin (lieMatLM L) W ℓ

/-- The second block of an active coarse link of a region is in the 1-collar. -/
theorem regActive_shift_mem_collar_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc Λ) :
    shiftSite4D ℓ.1 ℓ.2 ∈ regCollarBlocks Nc 1 Λ := by
  rcases (Finset.mem_filter.mp hℓ).2 with h | h
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.1, h, ?_⟩
    rw [siteInfDist_symm]
    exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
  · exact subset_regCollarBlocks 1 Λ h

/-! ## Section 2. The error of the kernel term of root 2320 at the bounds of the wire -/

/-- The arithmetic of the error of root 2320, with the square of the ribbon part with the wire
    and the second-order part as two numbers at most multiples of one number `T`. -/
theorem joint_err_arith {a ε ϑ T Q δ : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε)
    (hε : ε ≤ ϑ / 10 ^ 7) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hT0 : 0 ≤ T) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 186624 * T) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 153172 * T) (hδs : δ ≤ ϑ / 10 ^ 7) :
    a * ε ^ 2 * Q + 3 * a * ε * δ + 10 * ε * δ + 15 / 2 * δ ^ 2 ≤ a * ϑ * T := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hε1 : ε ≤ 1 / 10 ^ 7 := by linarith only [hε, hϑ1]
  have h7 : (0 : ℝ) ≤ ϑ / 10 ^ 7 := div_nonneg hϑ0 (by norm_num)
  have hεsq : ε * ε ≤ 1 / 10 ^ 7 * (ϑ / 10 ^ 7) :=
    mul_le_mul hε1 hε hε0 (by norm_num)
  have h1a : ε * ε * Q ≤ 1 / 10 ^ 7 * (ϑ / 10 ^ 7) * (186624 * T) :=
    mul_le_mul hεsq hQ hQ0 (mul_nonneg (by norm_num) h7)
  have h1 : a * (ε * ε * Q) ≤ a * (1 / 10 ^ 7 * (ϑ / 10 ^ 7) * (186624 * T)) :=
    mul_le_mul_of_nonneg_left h1a ha0
  have h2a : ε * δ ≤ ϑ / 10 ^ 7 * (153172 * T) := mul_le_mul hε hδ hδ0 h7
  have h2a0 : 0 ≤ ε * δ := mul_nonneg hε0 hδ0
  have hY0 : 0 ≤ ϑ / 10 ^ 7 * (153172 * T) := h2a0.trans h2a
  have h2 : a * (ε * δ) ≤ a * (ϑ / 10 ^ 7 * (153172 * T)) :=
    mul_le_mul_of_nonneg_left h2a ha0
  have h3 : 4 * (ϑ / 10 ^ 7 * (153172 * T)) ≤ a * (ϑ / 10 ^ 7 * (153172 * T)) :=
    mul_le_mul_of_nonneg_right ha hY0
  have h4 : δ * δ ≤ ϑ / 10 ^ 7 * (153172 * T) := mul_le_mul hδs hδ hδ0 h7
  have hX0 : 0 ≤ a * (ϑ * T) := mul_nonneg ha0 (mul_nonneg hϑ0 hT0)
  nlinarith only [h1, h2, h3, h4, h2a, hX0]

/-- **THE ERROR OF THE KERNEL TERM OF ONE COARSE LINK AT THE BOUNDS OF THE WIRE, IN THE FORM OF
    THE MEANS OF THE PATHS.** With `w1 = 2 B`, `w2 = 3 B²`, an alignment `ε ≤ ϑ / 10⁷`,
    `ρ ≤ 10⁻⁸` and the squares of `K`, `H`, `B` at most `ϑ / 10¹³`, `ϑ ≤ 1`: the error
    `jointLinkErr` of root 2337 is at most `a ϑ (K² + H² + B²)`. -/
theorem jointLinkErr_le {a ε ρ ϑ K H B : ℝ} (ha : 4 ≤ a) (hε0 : 0 ≤ ε)
    (hε : ε ≤ ϑ / 10 ^ 7) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ8 : ρ ≤ 1 / 10 ^ 8)
    (hK0 : 0 ≤ K) (hK : K ^ 2 ≤ ϑ / 10 ^ 13)
    (hH0 : 0 ≤ H) (hH : H ^ 2 ≤ ϑ / 10 ^ 13) (hB0 : 0 ≤ B) (hB : B ^ 2 ≤ ϑ / 10 ^ 13) :
    jointLinkErr a ε ρ K H (2 * B) (3 * B ^ 2) ≤ a * ϑ * (K ^ 2 + H ^ 2 + B ^ 2) := by
  have hρH0 : 0 ≤ ρ * H := mul_nonneg hρ0 hH0
  have hρH : ρ * H ≤ 1 / 10 ^ 8 * H := mul_le_mul_of_nonneg_right hρ8 hH0
  have hP0 : 0 ≤ 216 * K + 4536 * ρ * H := by linarith only [hK0, hρH0]
  have hP1 : 216 * K + 4536 * ρ * H ≤ 216 * K + H := by linarith only [hρH, hH0]
  have hP2 : (216 * K + 4536 * ρ * H) ^ 2 ≤ 93312 * K ^ 2 + 2 * H ^ 2 := by
    have h1 := pow_le_pow_left₀ hP0 hP1 2
    nlinarith only [h1, sq_nonneg (216 * K - H)]
  have hT0 : 0 ≤ K ^ 2 + H ^ 2 + B ^ 2 := by
    linarith only [sq_nonneg K, sq_nonneg H, sq_nonneg B]
  have hQ0 : 0 ≤ (216 * K + 4536 * ρ * H + 2 * B) ^ 2 := sq_nonneg _
  have hQ : (216 * K + 4536 * ρ * H + 2 * B) ^ 2 ≤ 186624 * (K ^ 2 + H ^ 2 + B ^ 2) := by
    nlinarith only [hP2, sq_nonneg (216 * K + 4536 * ρ * H - 2 * B), sq_nonneg H,
      sq_nonneg B]
  have hKH : K * H ≤ (K ^ 2 + H ^ 2) / 2 := by nlinarith only [sq_nonneg (K - H)]
  have hKH0 : 0 ≤ K * H := mul_nonneg hK0 hH0
  have hρH2 : ρ * H ^ 2 ≤ 1 / 10 ^ 8 * H ^ 2 :=
    mul_le_mul_of_nonneg_right hρ8 (sq_nonneg H)
  have hρH20 : 0 ≤ ρ * H ^ 2 := mul_nonneg hρ0 (sq_nonneg H)
  have hPB : (216 * K + 4536 * ρ * H) * (2 * B) ≤ (216 * K + 4536 * ρ * H) ^ 2 + B ^ 2 := by
    nlinarith only [sq_nonneg (216 * K + 4536 * ρ * H - B)]
  have hPB0 : 0 ≤ (216 * K + 4536 * ρ * H) * (2 * B) :=
    mul_nonneg hP0 (mul_nonneg zero_le_two hB0)
  have hδ0 : 0 ≤ 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) := by
    linarith only [sq_nonneg K, hKH0, hρH20, sq_nonneg B, hPB0]
  have hδ : 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) ≤ 153172 * (K ^ 2 + H ^ 2 + B ^ 2) := by
    linarith only [hKH, hρH2, hPB, hP2, sq_nonneg H, sq_nonneg B]
  have hδs : 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B) ≤ ϑ / 10 ^ 7 := by
    linarith only [hδ, hK, hH, hB, hϑ0]
  unfold jointLinkErr
  exact joint_err_arith (T := K ^ 2 + H ^ 2 + B ^ 2)
    (Q := (216 * K + 4536 * ρ * H + 2 * B) ^ 2)
    (δ := 1810 * K ^ 2 + 116100 * K * H + 300000 * ρ * H ^ 2 + 3 * B ^ 2 +
      (216 * K + 4536 * ρ * H) * (2 * B)) ha hε0 hε hϑ0 hϑ1 hT0 hQ0 hQ hδ0 hδ hδs

/-! ## Section 3. The arithmetic of the split form through the stapled average -/

/-- The error of the mass kind of the fine displacement, for a kernel coefficient `κ` and a
    weight `τ` of the errors of the links. -/
def fineMassErrS (κ τ β ρ η cβ ω θ : ℝ) : ℝ :=
  432 * β * (1 - θ) * ω * ρ ^ 2 + 1600 * κ * ω * η ^ 2 + 4 * cβ + 14 * τ

/-- The error of the mass kind of the coarse displacement, for a kernel coefficient `κ` and a
    weight `τ` of the errors of the links. -/
def coarseMassErrS (κ τ η ω : ℝ) : ℝ := 2 * κ * ω * η ^ 2 + 3 * τ

/-- The arithmetic of the split form through the stapled average: from the bounds of the four
    sums, the form with the kernel coefficient `κ` on the squares of the differences of the
    means of the paths is at least `(β / 2) (1 - θ) σ` times the fine curl form plus `4 κ σ`
    times the squared distance of the coarse displacement from the stapled average of the fine
    one, less the errors of the mass kind. -/
theorem stap_defect_arith {κ τ β ρ η cβ σ ω θ SP q SH SK Sd Spm Serr Δ2 : ℝ}
    (hκ : 0 ≤ κ) (hβ0 : 0 ≤ β) (hθ1 : θ ≤ 1) (hθ : 8 * τ ≤ θ * (β / 2))
    (hSP0 : 0 ≤ SP)
    (hΔ : Δ2 = 4 * SH)
    (hS2 : σ * q - ω * (864 * ρ ^ 2) * SH ≤ SP)
    (hS3 : σ * Sd - ω * (η ^ 2 * (SK / 2 + 400 * SH)) ≤ Spm / 4)
    (hS4 : Serr ≤ 8 * τ * SP + 14 * τ * SH + 3 * τ * SK) :
    β / 2 * (1 - θ) * σ * q + 4 * κ * σ * Sd - fineMassErrS κ τ β ρ η cβ ω θ * SH -
        coarseMassErrS κ τ η ω * SK ≤
      β / 2 * SP + κ * Spm - cβ * Δ2 - Serr := by
  subst hΔ
  unfold fineMassErrS coarseMassErrS
  have p1 := mul_le_mul_of_nonneg_left hS2
    (mul_nonneg (by linarith only [hβ0] : (0 : ℝ) ≤ β / 2) (sub_nonneg.mpr hθ1))
  have p2 := mul_le_mul_of_nonneg_left hS3 (by linarith only [hκ] : (0 : ℝ) ≤ 4 * κ)
  have p3 := mul_nonneg (sub_nonneg.mpr hθ) hSP0
  linarith only [p1, p2, p3, hS4]

/-! ## Section 4. The defect through the stapled average, for fields in two charts -/

set_option maxHeartbeats 800000 in
-- The statement welds the bounds of the wire, the half difference of the means of the paths
-- and four sums over the links of a region; the elaboration exceeds the default limit.
/-- **THE DEFECT IN THE SPLIT FORM THROUGH THE STAPLED AVERAGE, FOR FIELDS IN TWO CHARTS.**
    Three fine fields `V_bg exp (Mf ± Hf)`, `V_bg exp Mf` and three coarse fields
    `Vc_bg exp (Mc ± Hc)`, `Vc_bg exp Mc` of the charts of the radius `r`, with `Hf` the field
    of the matrices of a field of vectors `Wd` with no tree part that vanishes outside a
    region, `Hc` the field of the matrices of a field of vectors `Yc` that vanishes off the
    active coarse links, the fine background within `ρ` of the unit at the links of the blocks
    of the 2-collar and the coarse background within `ρc` of the unit at the active links,
    `132 (ρ + ρc + 2 r) ≤ 1`, and weights `0 ≤ σ < 1`, `0 ≤ ω`, `σ (1 + ω) ≤ ω`, `θ ≤ 1`.
    If three numbers `Fm`, `F1`, `F2` obey the joint midpoint inequality in the form of the
    means of the paths with a kernel coefficient `κ ≥ 0`, at every pair of bounds `w1`, `w2`
    of the wire, with errors `Eℓ ℓ (w1 ℓ) (w2 ℓ)` of the links that at `w1 = 2 B`,
    `w2 = 3 B²`, `0 ≤ B ≤ 3 r`, are at most `τ` times the sum of the squares of the two
    two-cell norms and of `B`, with `8 τ ≤ θ β / 2`, and a coefficient `cH ≤ cβ` of the
    squared distance of the two points, then
    `Fm + (β / 2) (1 - θ) σ Σ_p |curl Wd p|² + 4 κ σ Σ_ℓ |Yc ℓ - stapled average of Wd at ℓ|²
      - fineMassErrS Σ |Wd|² - coarseMassErrS Σ |Yc|² ≤ (F1 + F2) / 2`,
    with `η = 73 (ρ + ρc + 2 r)` in the two errors of the mass kind. -/
theorem stap_defect_core (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → carrierRange L)
    (Mf Hf : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Vc_bg Vcp Vcm Vc0 : Link4D Nc → carrierRange L)
    (Mc Hc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (Wd : NonTreeLink4D Nc Nf → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    (Yc : Link4D Nc → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    (Eℓ : Link4D Nc → ℝ → ℝ → ℝ)
    {κ τ β r ρ ρc cH cβ σ ω θ : ℝ}
    (hκ0 : 0 ≤ κ) (hτ0 : 0 ≤ τ) (hβ0 : 0 ≤ β) (hθ1 : θ ≤ 1) (hθ : 8 * τ ≤ θ * (β / 2))
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hω0 : 0 ≤ ω) (hσω : σ * (1 + ω) ≤ ω)
    (hr_nn : 0 ≤ r) (hr6 : 120 * r ≤ 1 / 1000000)
    (hρr : 132 * (ρ + ρc + 2 * r) ≤ 1)
    (hHfW : ∀ e, Hf e = lieMat L (extendTreeZero Wd e))
    (hHcY : ∀ ℓ, Hc ℓ = lieMat L (Yc ℓ))
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r)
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
    (hMHc_norm : ∀ e, frobNorm (Mc e) + frobNorm (Hc e) ≤ r)
    (hVcp_val : ∀ e,
      (Vcp e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e + Hc e) ∧
      ((Vcp e)⁻¹).1.1 = NormedSpace.exp (-(Mc e + Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVcm_val : ∀ e,
      (Vcm e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e - Hc e) ∧
      ((Vcm e)⁻¹).1.1 = NormedSpace.exp (-(Mc e - Hc e)) * ((Vc_bg e)⁻¹).1.1)
    (hVc0_val : ∀ e,
      (Vc0 e).1.1 = (Vc_bg e).1.1 * NormedSpace.exp (Mc e) ∧
      ((Vc0 e)⁻¹).1.1 = NormedSpace.exp (-Mc e) * ((Vc_bg e)⁻¹).1.1)
    (hHf_out : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → Hf e = 0)
    (hYc_off : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Yc ℓ = 0)
    (hbg : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      frobNorm ((V_bg e).1.1 - 1) ≤ ρ)
    (hcbg : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((Vc_bg ℓ).1.1 - 1) ≤ ρc)
    (hcH : cH ≤ cβ)
    {Fm F1 F2 Δ2 : ℝ}
    (hΔ : Δ2 = 4 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2)
    (hE : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ B : ℝ, 0 ≤ B → B ≤ 3 * r →
      Eℓ ℓ (2 * B) (3 * B ^ 2) ≤
        τ * ((twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2 +
          (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 + B ^ 2))
    (key : ∀ w1 w2 : Link4D Nc → ℝ,
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
        (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 -
          ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1)) ≤ w1 ℓ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
        (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 +
          ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1) -
        ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vc0 ℓ).1.1) ≤ w2 ℓ) →
      Fm ≤ (F1 + F2) / 2 -
        β / 2 * (∑ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) -
        κ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          frobNorm (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) ^ 2) +
        cH * Δ2 +
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, Eℓ ℓ (w1 ℓ) (w2 ℓ)) :
    Fm + (β / 2 * (1 - θ) * σ *
          (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2) +
        4 * κ * σ * (∑ ℓ : Link4D Nc,
          ‖Yc ℓ - linStapledAvg (extendTreeZero Wd) ℓ‖ ^ 2) -
        fineMassErrS κ τ β ρ (73 * (ρ + ρc + 2 * r)) cβ ω θ *
          (∑ w : NonTreeLink4D Nc Nf, ‖Wd w‖ ^ 2) -
        coarseMassErrS κ τ (73 * (ρ + ρc + 2 * r)) ω *
          (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤ (F1 + F2) / 2 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 73 * (ρ + ρc + 2 * r) := ⟨_, rfl⟩
  rw [← hη]
  have h48 : 48 * (120 * r) ≤ 1 := by linarith only [hr6]
  have h285 : 285 * (120 * r) ≤ 1 / 2 := by linarith only [hr6]
  have hHc_skew : ∀ ℓ, (Hc ℓ)ᴴ = -Hc ℓ := fun ℓ ↦ by
    rw [hHcY]
    exact lieMat_skew L (Yc ℓ)
  have hHf_le : ∀ e, frobNorm (Hf e) ≤ r := fun e ↦ by
    linarith only [hMH_norm e, frobNorm_nonneg (Mf e)]
  have hHc_le : ∀ ℓ, frobNorm (Hc ℓ) ≤ r := fun ℓ ↦ by
    linarith only [hMHc_norm ℓ, frobNorm_nonneg (Mc ℓ)]
  -- the sum of the three norms at a coarse link
  obtain ⟨b, hb⟩ : ∃ b : Link4D Nc → ℝ, ∀ ℓ : Link4D Nc, b ℓ =
      frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) +
        frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) + frobNorm (Hc ℓ) :=
    ⟨fun ℓ ↦ frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) +
      frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) + frobNorm (Hc ℓ), fun _ ↦ rfl⟩
  have hb0 : ∀ ℓ, 0 ≤ b ℓ := fun ℓ ↦ by
    rw [hb ℓ]
    have h1 := frobNorm_nonneg (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2))
    have h2 := frobNorm_nonneg (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2))
    have h3 := frobNorm_nonneg (Hc ℓ)
    linarith only [h1, h2, h3]
  have hb3 : ∀ ℓ, b ℓ ≤ 3 * r := fun ℓ ↦ by
    rw [hb ℓ]
    linarith only [hHf_le (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2),
      hHf_le (dblSite4D (Nf := Nf) ℓ.1, ℓ.2), hHc_le ℓ]
  have hbsq : ∀ ℓ, b ℓ ^ 2 ≤
      3 * (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ^ 2 +
        frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ^ 2) +
      3 * frobNorm (Hc ℓ) ^ 2 := fun ℓ ↦ by
    rw [hb ℓ]
    nlinarith only [sq_nonneg (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) -
        frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2))),
      sq_nonneg (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) -
        frobNorm (Hc ℓ)),
      sq_nonneg (frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) - frobNorm (Hc ℓ))]
  -- the bounds of the wire
  have hw1 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 -
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1)) ≤ 2 * b ℓ :=
    fun ℓ _ ↦ by
      have h := (wire_against_bounds L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc hr_nn hr6
        hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
        hVc0_val (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 ℓ).2.1
      rw [← hb ℓ] at h
      have h2 : 48 * (120 * r) * b ℓ ≤ b ℓ := mul_le_of_le_one_left (hb0 ℓ) h48
      linarith only [h, h2]
  have hw2 : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((1 / 2 : ℝ) •
      (((longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcp ℓ).1.1 +
        ((longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vcm ℓ).1.1) -
      ((longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)⁻¹ * Vc0 ℓ).1.1) ≤ 3 * b ℓ ^ 2 :=
    fun ℓ _ ↦ by
      have h := (wire_against_bounds L V_bg Up Um U0 Mf Hf Vc_bg Vcp Vcm Vc0 Mc Hc hr_nn hr6
        hMH_norm hHf_skew hUp_val hUm_val hU0_val hMHc_norm hHc_skew hVcp_val hVcm_val
        hVc0_val (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 ℓ).2.2
      rw [← hb ℓ] at h
      have h2 : 285 * (120 * r) * b ℓ ^ 2 ≤ 1 / 2 * b ℓ ^ 2 :=
        mul_le_mul_of_nonneg_right h285 (sq_nonneg _)
      linarith only [h, h2]
  have hkey : Fm ≤ (F1 + F2) / 2 -
      β / 2 * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) -
      κ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) ^ 2) +
      cH * Δ2 +
      ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, Eℓ ℓ (2 * b ℓ) (3 * b ℓ ^ 2) :=
    key (fun ℓ ↦ 2 * b ℓ) (fun ℓ ↦ 3 * b ℓ ^ 2) hw1 hw2
  -- the half difference of the means of the paths from below
  obtain ⟨m, hm⟩ : ∃ m : Link4D Nc → ℝ, ∀ ℓ : Link4D Nc, m ℓ =
      frobNorm (Hc ℓ) ^ 2 / 2 + 50 * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 :=
    ⟨fun ℓ ↦ frobNorm (Hc ℓ) ^ 2 / 2 + 50 * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2,
      fun _ ↦ rfl⟩
  have hv : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      σ * frobNorm (Hc ℓ - linStapledAvg Hf ℓ) ^ 2 - ω * (η ^ 2 * m ℓ) ≤
      frobNorm (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) ^ 2 / 4 :=
    fun ℓ hℓ ↦ by
    have hcol1 := mem_collar_two_of_mem_collar_one Λ (regActive_fst_mem_collar_one Λ hℓ)
    have hcol2 := mem_collar_two_of_mem_collar_one Λ (regActive_shift_mem_collar_one Λ hℓ)
    have hc2 : fineBlock4D hNf (dblSite4D (Nf := Nf) ℓ.1) ∈ regCollarBlocks Nc 2 Λ := by
      rw [fineBlock4D_dblSite4D]
      exact hcol1
    have hρ0 : 0 ≤ ρ :=
      (frobNorm_nonneg _).trans (hbg (dblSite4D (Nf := Nf) ℓ.1, ℓ.2) hc2)
    have hρc0 : 0 ≤ ρc := (frobNorm_nonneg _).trans (hcbg ℓ hℓ)
    have hbg2 : ∀ e : Link4D Nf,
        (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
          frobNorm ((V_bg e).1.1 - 1) ≤ ρ + ρc := fun e he ↦ by
      have hmem : fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ := by
        rcases he with he | he
        · rw [he]
          exact hcol1
        · rw [he]
          exact hcol2
      linarith only [hbg e hmem, hρc0]
    have hR0 := twoCellLinkRms_nonneg hNf Hf ℓ
    have h := frobNorm_half_pathMean_sub_le L hNf V_bg Up Um U0 Mf Hf hR0 hρr hMH_norm
      hUp_val hUm_val hU0_val ℓ hbg2
      (fun e he ↦ frobNorm_le_twoCellLinkRms hNf Hf ℓ e he)
      (Vc_bg ℓ) (Vcp ℓ) (Vcm ℓ) (Vc0 ℓ) (Mc ℓ) (Hc ℓ)
      (by linarith only [hcbg ℓ hℓ, hρ0]) (hMHc_norm ℓ) (hVcp_val ℓ).1 (hVc0_val ℓ).1
      (hVcm_val ℓ).1
    have e1 : Hc ℓ - linStapledAvg Hf ℓ =
        (1 / 2 : ℝ) • (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) -
          ((1 / 2 : ℝ) • (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) -
            (Hc ℓ - linStapledAvg Hf ℓ)) := by abel
    have h1 := frobNorm_sub_le
      ((1 / 2 : ℝ) • (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)))
      ((1 / 2 : ℝ) • (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) -
        (Hc ℓ - linStapledAvg Hf ℓ))
    rw [← e1, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have hy : frobNorm (Hc ℓ - linStapledAvg Hf ℓ) ≤
        1 / 2 * frobNorm (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) +
          η / 2 * (frobNorm (Hc ℓ) + 10 * twoCellLinkRms_lbrc hNf Hf ℓ) := by
      rw [hη]
      linarith only [h1, h]
    have h2 := weighted_sq_sub_le_sq (frobNorm_nonneg _) hy hσ0 hσ1 hσω
    have h3 : (η / 2 * (frobNorm (Hc ℓ) + 10 * twoCellLinkRms_lbrc hNf Hf ℓ)) ^ 2 ≤
        η ^ 2 * m ℓ := by
      rw [hm ℓ]
      nlinarith only [mul_nonneg (sq_nonneg η)
        (sq_nonneg (frobNorm (Hc ℓ) - 10 * twoCellLinkRms_lbrc hNf Hf ℓ))]
    have h4 := mul_le_mul_of_nonneg_left h3 hω0
    linarith only [h2, h4]
  -- the fields of vectors
  have hHf_fun : Hf = fun e ↦ lieMat L (extendTreeZero Wd e) := funext hHfW
  have havg : ∀ ℓ : Link4D Nc, linStapledAvg Hf ℓ =
      lieMat L (linStapledAvg (extendTreeZero Wd) ℓ) := fun ℓ ↦ by
    rw [hHf_fun]
    exact linStapledAvg_lieMat L (extendTreeZero Wd) ℓ
  have hu : ∀ ℓ : Link4D Nc, frobNorm (Hc ℓ - linStapledAvg Hf ℓ) =
      ‖Yc ℓ - linStapledAvg (extendTreeZero Wd) ℓ‖ := fun ℓ ↦ by
    rw [hHcY, havg, ← lieMat_sub, frobNorm_lieMat]
  have hcurlX : ∀ p : Plaquette4D Nf,
      frobNorm (linPlaqCurl Hf p) = ‖linPlaqCurl (extendTreeZero Wd) p‖ := fun p ↦ by
    have e : linPlaqCurl Hf p = lieMat L (linPlaqCurl (extendTreeZero Wd) p) := by
      unfold linPlaqCurl
      dsimp only
      rw [lieMat_sub, lieMat_sub, lieMat_add, hHfW, hHfW, hHfW, hHfW]
    rw [e, frobNorm_lieMat]
  have hSK : (∑ ℓ : Link4D Nc, frobNorm (Hc ℓ) ^ 2) = ∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [hHcY ℓ, frobNorm_lieMat]
  have hzero : ∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ →
      frobNorm (Hc ℓ - linStapledAvg Hf ℓ) = 0 := fun ℓ hℓ ↦ by
    have h1 : ℓ.1 ∉ Λ := fun h ↦
      hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have h2 : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦
      hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    have hA : ∀ e : Link4D Nf,
        (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
          Hf e = 0 := fun e he ↦ by
      refine hHf_out e ?_
      rcases he with he | he
      · rw [he]
        exact h1
      · rw [he]
        exact h2
    have e3 : Hc ℓ = 0 := by rw [hHcY, hYc_off ℓ hℓ, lieMat_zero]
    rw [e3, linStapledAvg_eq_zero_of_two_blocks hNf Hf ℓ hA, sub_zero, frobNorm_zero]
  have hSd : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      frobNorm (Hc ℓ - linStapledAvg Hf ℓ) ^ 2) =
      ∑ ℓ : Link4D Nc, ‖Yc ℓ - linStapledAvg (extendTreeZero Wd) ℓ‖ ^ 2 := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (Hc ℓ - linStapledAvg Hf ℓ) ^ 2) =
        ∑ ℓ : Link4D Nc, frobNorm (Hc ℓ - linStapledAvg Hf ℓ) ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ by
        rw [hzero ℓ hℓ, zero_pow two_ne_zero]
    rw [h1]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hu ℓ]
  -- the sum of the squares of the three norms
  have hS_b : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, b ℓ ^ 2) ≤
      6 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
        3 * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ^ 2 +
          frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ^ 2)) ≤
        2 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
      sum_wire_links_le hNf (fun e ↦ frobNorm (Hf e) ^ 2) (fun e ↦ sq_nonneg _) _
    have h2 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm (Hc ℓ) ^ 2) ≤
        ∑ ℓ : Link4D Nc, frobNorm (Hc ℓ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ ↦ sq_nonneg _
    have h3 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, b ℓ ^ 2) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (3 * (frobNorm (Hf (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)) ^ 2 +
            frobNorm (Hf (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)) ^ 2) +
          3 * frobNorm (Hc ℓ) ^ 2) :=
      Finset.sum_le_sum fun ℓ _ ↦ hbsq ℓ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    rw [hSK] at h2
    linarith only [h1, h2, h3]
  -- the sums of the two-cell norms
  obtain ⟨hKsum, hHsum⟩ := twoCellRms_sum_sq_eq_lbrc hNf (fun e ↦ (V_bg e).1) Hf
  have hK8 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2) ≤
      8 * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun ℓ _ _ ↦ sq_nonneg _).trans (le_of_eq hKsum)
  have hH8 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) ≤
      8 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun ℓ _ _ ↦ sq_nonneg _).trans (le_of_eq hHsum)
  have hS_c : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm (Hc ℓ) ^ 2) ≤
      ∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2 := by
    rw [← hSK]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun ℓ _ _ ↦ sq_nonneg _
  have hS_m : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, m ℓ) ≤
      (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) / 2 +
        400 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
    have h3 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, m ℓ) =
        (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm (Hc ℓ) ^ 2) / 2 +
          50 * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 := by
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hm ℓ
    linarith only [h3, hS_c, hH8]
  have hS3 : σ * (∑ ℓ : Link4D Nc, ‖Yc ℓ - linStapledAvg (extendTreeZero Wd) ℓ‖ ^ 2) -
      ω * (η ^ 2 * ((∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) / 2 +
        400 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2))) ≤
      (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        frobNorm (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) ^ 2) / 4 := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (σ * frobNorm (Hc ℓ - linStapledAvg Hf ℓ) ^ 2 - ω * (η ^ 2 * m ℓ))) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          frobNorm (pathMeanMat L Up ℓ (Vcp ℓ) - pathMeanMat L Um ℓ (Vcm ℓ)) ^ 2 / 4 :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hv ℓ hℓ
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hSd] at h1
    have p := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_m (sq_nonneg η)) hω0
    linarith only [h1, p]
  -- the errors of the links
  have hS4 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, Eℓ ℓ (2 * b ℓ) (3 * b ℓ ^ 2)) ≤
      8 * τ * (∑ p : Plaquette4D Nf,
        frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2) +
      14 * τ * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) +
      3 * τ * (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by
    have h1 : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, Eℓ ℓ (2 * b ℓ) (3 * b ℓ ^ 2)) ≤
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          τ * ((twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2 +
            (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 + b ℓ ^ 2) :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hE ℓ hℓ (b ℓ) (hb0 ℓ) (hb3 ℓ)
    have h1' : (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          τ * ((twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2 +
            (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 + b ℓ ^ 2)) =
        τ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (twoCellPlaqRms_lbrc hNf (fun e ↦ (V_bg e).1) Hf ℓ) ^ 2) +
        τ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) +
        τ * (∑ ℓ ∈ regActiveCoarseLinks Nc Λ, b ℓ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have p1 := mul_le_mul_of_nonneg_left hK8 hτ0
    have p2 := mul_le_mul_of_nonneg_left hH8 hτ0
    have p3 := mul_le_mul_of_nonneg_left hS_b hτ0
    linarith only [h1, h1', p1, p2, p3]
  -- the covariant curls and the Gaussian step
  have hS2 : σ * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2) -
      ω * (864 * ρ ^ 2) * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2 := by
    have h := weighted_sum_linPlaqCurl_sq_sub_le_sum_covPlaqCurl_sq_of_region hNf Λ
      (fun e ↦ (V_bg e).1) Hf hσ0 hσ1 hω0 hσω hbg hHf_out
    have e : (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Hf p) ^ 2) =
        ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero Wd) p‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hcurlX p]
    rw [e] at h
    exact h
  have hSHW : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      ∑ w : NonTreeLink4D Nc Nf, ‖Wd w‖ ^ 2 := by
    rw [← sum_norm_sq_extendTreeZero Wd]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hHfW e, frobNorm_lieMat]
  have hSP0 : 0 ≤ ∑ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl_lbrc (fun e ↦ (V_bg e).1) Hf p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH0 : 0 ≤ ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have harith := stap_defect_arith (κ := κ) (τ := τ) (ρ := ρ) (η := η) (cβ := cβ) (σ := σ)
    (ω := ω) hκ0 hβ0 hθ1 hθ hSP0 hΔ hS2 hS3 hS4
  have hΔ0 : 0 ≤ Δ2 := by
    rw [hΔ]
    linarith only [hSH0]
  have hcΔ := mul_le_mul_of_nonneg_right hcH hΔ0
  rw [← hSHW]
  linarith only [hkey, harith, hcΔ]

/-! ## Section 5. The statement of a region through the stapled average -/

/-- **THE STATEMENT: THE REGIONAL CHART POTENTIAL AT THREE COARSE FIELDS OF A CHART, WITH THE
    DEFECT IN THE SPLIT FORM THROUGH THE STAPLED AVERAGE, AT A KERNEL COEFFICIENT.** For a
    function `kap` of the sharpness and of the alignment `ε = 2 r_align + (15 / 2) · 2 √m r_sf`
    (the kernel coefficient `kap a ε`), two lattices `Nf = 2 Nc`, a
    sharpness `a ≥ 4`, a coupling `β ≥ 0`, a weight `0 ≤ ϑ ≤ 1` of the errors with
    `8 a ϑ ≤ θ β / 2`, weights `0 ≤ σ < 1`, `0 ≤ ω`, `σ (1 + ω) ≤ ω`, `θ ≤ 1`, a region `Λ`, a
    fine background within `ρ` of the unit at the links of the blocks of the 2-collar of the
    region and small on the plaquettes of the collar, three coarse fields
    `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc` of the chart of the radius `2 √m r_sf` with `Vc_bg`
    within `ρc` of the unit at the active coarse links, aligned with the background on the
    active coarse links, `Yc = 0` off the active links, and
    `132 (ρ + ρc + 2 · 2 √m r_sf) ≤ 1`: at two points `x`, `y` of the box of the half side
    `r_sf`, with `Wd` the half difference of the embedded vectors of the two points, the chart
    potential at the middle field at the midpoint, plus `(β / 2) (1 - θ) σ` times the sum of
    the squares of the plain plaquette curls of `Wd`, plus `4 kap a ε · σ` times the sum of
    the squared distances of `Yc` from the stapled average of `Wd`, less `fineMassErrS` times
    the squared norm of `Wd` and `coarseMassErrS` times the squared norm of `Yc` (both at the
    kernel coefficient `kap a ε` and the weight `a ϑ`), is at most the mean of the chart
    potentials at the two outer fields at `x` and `y`. -/
def RegChartStapDefectAt (L : IsCompactConnectedSimpleLieGroup G) (kap : ℝ → ℝ → ℝ) :
    Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 0 ≤ β → θ ≤ 1 → 8 * (a * ϑ) ≤ θ * (β / 2) →
      0 ≤ σ → σ < 1 → 0 ≤ ω → σ * (1 + ω) ≤ ω →
      0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      0 ≤ ϑ → ϑ ≤ 1 →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 ≤ ϑ / 10 ^ 13 →
      132 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ≤ 1 →
      (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
          2 * r_plaq) →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align Vp →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align Vm →
      AlignedOnActive L hNf Λ W_bg_Λ W_out r_align V0 →
      (∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Vp ℓ = V0 ℓ ∧ Vm ℓ = V0 ℓ) →
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1.1 - 1) ≤ ρ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((Vc_bg ℓ).1.1 - 1) ≤ ρc) →
      (∀ ℓ : Link4D Nc, frobNorm (Mc ℓ) + ‖Yc ℓ‖ ≤
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) →
      (∀ ℓ : Link4D Nc,
        (carrierOnto L (Vp ℓ)).1.1 =
          (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ + lieMat L (Yc ℓ)) ∧
        ((carrierOnto L (Vp ℓ))⁻¹).1.1 =
          NormedSpace.exp (-(Mc ℓ + lieMat L (Yc ℓ))) * ((Vc_bg ℓ)⁻¹).1.1) →
      (∀ ℓ : Link4D Nc,
        (carrierOnto L (Vm ℓ)).1.1 =
          (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ - lieMat L (Yc ℓ)) ∧
        ((carrierOnto L (Vm ℓ))⁻¹).1.1 =
          NormedSpace.exp (-(Mc ℓ - lieMat L (Yc ℓ))) * ((Vc_bg ℓ)⁻¹).1.1) →
      (∀ ℓ : Link4D Nc,
        (carrierOnto L (V0 ℓ)).1.1 = (Vc_bg ℓ).1.1 * NormedSpace.exp (Mc ℓ) ∧
        ((carrierOnto L (V0 ℓ))⁻¹).1.1 =
          NormedSpace.exp (-Mc ℓ) * ((Vc_bg ℓ)⁻¹).1.1) →
      (∀ ℓ : Link4D Nc, ℓ ∉ regActiveCoarseLinks Nc Λ → Yc ℓ = 0) →
      ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
            (fun i ↦ (x_Λ i + y_Λ i) / 2) +
          (β / 2 * (1 - θ) * σ * (∑ p : Plaquette4D Nf,
              ‖linPlaqCurl (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p‖ ^ 2) +
            4 * kap a (2 * r_align +
                15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) * σ *
              (∑ ℓ : Link4D Nc,
                ‖Yc ℓ - linStapledAvg
                  (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) ℓ‖ ^ 2) -
            fineMassErrS
                (kap a (2 * r_align +
                  15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
                (a * ϑ) β ρ
                (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
                (24 * β * (285 * 2 *
                  (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq))
                ω θ *
              (∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x_Λ y_Λ w‖ ^ 2) -
            coarseMassErrS
                (kap a (2 * r_align +
                  15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)))
                (a * ϑ)
                (73 * (ρ + ρc + 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))) ω *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) ≤
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
            regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2

set_option maxHeartbeats 800000 in
-- The statement applies the core to the three fields of a regional chart with the errors of
-- root 2337 at every active link; the elaboration exceeds the default limit.
/-- **THE DEFECT THROUGH THE STAPLED AVERAGE FROM THE JOINT MIDPOINT INEQUALITY OF ROOT
    2358.** The statement of a region holds at the kernel coefficient `a / 32`. -/
theorem regChart_stap_defect_of_joint (L : IsCompactConnectedSimpleLieGroup G)
    (hJ : RegChartJointMidpoint L) : RegChartStapDefectAt L (fun a _ ↦ a / 32) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hJ
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ W_bg_Λ W_out Vp Vm V0 Vc_bg
    Mc Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ
    hsϑ hρr hplaq_col halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val
    hYc_off x_Λ y_Λ hx_Λ hy_Λ
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have ha0 : 0 ≤ a := by linarith only [ha4]
  obtain ⟨Mf, hMH_norm, hHf_skew, hUp_val, hUm_val, hU0_val, hHf_out, hHf_pars⟩ :=
    regChart_three_fields_chart L hNf Λ hrsf W_bg_Λ W_out x_Λ y_Λ hx_Λ hy_Λ
  have hHf_le : ∀ e, frobNorm (regChartHalfDiff L hNf Λ x_Λ y_Λ e) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := fun e ↦ by
    linarith only [hMH_norm e, frobNorm_nonneg (Mf e)]
  beta_reduce
  exact stap_defect_core L hNf Λ
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
    (regChartField L hNf Λ W_bg_Λ W_out x_Λ) (regChartField L hNf Λ W_bg_Λ W_out y_Λ)
    (regChartField L hNf Λ W_bg_Λ W_out (fun i ↦ (x_Λ i + y_Λ i) / 2))
    Mf (regChartHalfDiff L hNf Λ x_Λ y_Λ)
    Vc_bg (fun ℓ ↦ carrierOnto L (Vp ℓ)) (fun ℓ ↦ carrierOnto L (Vm ℓ))
    (fun ℓ ↦ carrierOnto L (V0 ℓ)) Mc (fun ℓ ↦ lieMat L (Yc ℓ))
    (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc
    (fun ℓ w1 w2 ↦ jointLinkErr a
      (2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq)
      (twoCellPlaqRms_lbrc hNf
        (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
        (regChartHalfDiff L hNf Λ x_Λ y_Λ) ℓ)
      (twoCellLinkRms_lbrc hNf (regChartHalfDiff L hNf Λ x_Λ y_Λ) ℓ) w1 w2)
    (κ := a / 32) (τ := a * ϑ)
    (cH := 24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) -
      killingRatio L / 384)
    (cβ := 24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq))
    (Δ2 := ∑ i, (x_Λ i - y_Λ i) ^ 2)
    (by linarith only [ha0]) (mul_nonneg ha0 hϑ0) hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hr_nn
    (by linarith only [hρ8, hrplaq]) hρr
    (regChartHalfDiff_eq_lieMat L hNf Λ x_Λ y_Λ) (fun _ ↦ rfl)
    hMH_norm hHf_skew hUp_val hUm_val hU0_val
    (fun ℓ ↦ by
      have h := hMYc ℓ
      rw [← frobNorm_lieMat L (Yc ℓ)] at h
      exact h)
    hVp_val hVm_val hV0_val hHf_out hYc_off hbg hcbg
    (by linarith only [killingRatio_pos L])
    (by rw [hHf_pars]; ring)
    (fun ℓ _ B hB0 hB3 ↦ by
      have hK2 := twoCellPlaqRms_sq_le hNf
        (fun e ↦ (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out) e).1)
        (regChartHalfDiff L hNf Λ x_Λ y_Λ) hHf_le ℓ
      have hH2 := twoCellLinkRms_sq_le hNf (regChartHalfDiff L hNf Λ x_Λ y_Λ) hHf_le ℓ
      have hb2 := pow_le_pow_left₀ hB0 hB3 2
      exact jointLinkErr_le ha4 (by linarith only [hralign, hr_nn]) hεϑ hϑ0 hϑ1
        (by linarith only [hrplaq, hr_nn]) hρ8 (Real.sqrt_nonneg _)
        (by nlinarith only [hK2, hsϑ,
          sq_nonneg (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)])
        (Real.sqrt_nonneg _)
        (by nlinarith only [hH2, hsϑ,
          sq_nonneg (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)])
        hB0
        (by nlinarith only [hb2, hsϑ,
          sq_nonneg (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)]))
    (fun w1 w2 hw1 hw2 ↦ hmain hNf Λ W_bg_Λ W_out Vp Vm V0 ha4 hβ0 hrsf hrplaq hralign
      hrm_le hρ8 hεn8 hplaq_col halign_p halign_m halign_0 hin x_Λ y_Λ hx_Λ hy_Λ w1 w2
      hw1 hw2)

/-- The statement holds at the kernel coefficient `a / 32` for every group of the dimension
    two whose normalisers obey the law of the peak. -/
theorem regChart_stap_defect_of_peakNormaliserLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hd2 : (L.repDim : ℝ) = 2) (hlaw : PeakNormaliserLaw L) :
    RegChartStapDefectAt L (fun a _ ↦ a / 32) :=
  regChart_stap_defect_of_joint L (regChart_joint_midpoint_of_peakNormaliserLaw L hd2 hlaw)

/-- The statement holds at the kernel coefficient `a / 32` for SU(2). -/
theorem su2_regChart_stap_defect :
    RegChartStapDefectAt su2IsCompactConnectedSimpleLieGroup (fun a _ ↦ a / 32) :=
  regChart_stap_defect_of_joint _ su2_regChart_joint_midpoint

end

end Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormThroughTheStapledAverage4D
