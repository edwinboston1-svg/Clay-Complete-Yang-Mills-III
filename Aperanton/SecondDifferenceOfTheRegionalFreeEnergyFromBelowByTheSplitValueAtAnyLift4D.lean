/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
import Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D
import Aperanton.ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D
import Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
import Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D
import Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
import Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
/-!
# The second difference of the regional free energy from below by the split value at any lift

Namespace
`Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`regFreeSecondDiff` (root 2253), the second difference over three coarse fields of minus the
logarithm of the partition integral of a region at ONE exterior; `regOffChartRatio` (root
911); the statements `RegChartCoarseDefect` and `RegChartSplitDefect` of the regional chart
potential at three coarse fields of a chart; the split form `splitThrough` of root 2284.

## What it proves

1. `stapledBlockKer_triple_bounds`: for three coarse fields and bounds `K₁`, `K2`, `K₃` of
   the sums over the coarse links of `|a| ‖1‖ ‖ρ (V0⁻¹ Vp) - 1‖`, of its square form and of
   `|a| ‖1‖ ‖ρ (V0⁻¹ Vp V0⁻¹ Vm) - 1‖`: at every fine field
   `exp (-K₁) ker(V0) ≤ ker(Vp) ≤ exp K₁ ker(V0)` and
   `ker(Vp) ker(Vm) ≤ exp (K2 + K₃) ker(V0)²`.
2. `fineMassErrW_nonneg`; `splitValue_zero_coercive`: the split value against the zero coarse
   field is at least `min (c₁ / 65900) (κ / 256)` times the squared norm.
3. `regFreeSecondDiff_ge_of_splitDefect_at_lift`: under the hypotheses of
   `RegChartSplitDefect L`, for a fine field `X₀` off the tree with the squared gradient term
   at most `G2 |·|²` and every
   `c ≤ splitValue c₁ κ X₀ Yc - G2 / (m - 2 Ef) - 2 Ef |X₀|² - Ec |Yc|²`, `-c ≤ (K2 + K₃)/2`:
   `2 c - 2 p (exp ((K2 + K₃)/2 + c) cosh ((K2 + K₃)/2 + c + 2 K₁) - 1) ≤ regFreeSecondDiff`.
4. `regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple`: under the hypotheses of
   `RegChartCoarseDefect L`, for the triples `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc` of a chart
   and every `c ≤ (a / 9792) Σ_P |curl Yc P|² - (128 fineMassErr + coarseMassErr) Σ |Yc|²`
   with `-c ≤ K`: `2 c - 2 p (exp (K + c) cosh (K + c + 2 K₁) - 1) ≤ regFreeSecondDiff`, with
   `K = 6 |a| ‖1‖ Σ |Yc ℓ|²` and `K₁ = 2 |a| ‖1‖ Σ |Yc ℓ|`.
5. `wireReading`, `fineCurlForm`, `linkNormSq`; `splitThrough_wire_sub_le`: with `0 ≤ Ef`,
   `65900 Ef ≤ c₁`, `256 Ef ≤ κ`:
   `splitThrough wireReading fineCurlForm linkNormSq (c₁ - 65900 Ef) (κ - 256 Ef) Y
     - 128 Ef |Y|² ≤ c₁ Σ |curl X|² + κ Σ |Y - wire X|² - Ef |X|²` at every fine field `X`.
6. `regFreeSecondDiff_ge_of_splitThrough_at_chart_triple`: under the hypotheses of
   `RegChartSplitDefect L`, for the triples of a chart and every
   `c ≤ splitThrough wireReading fineCurlForm linkNormSq (c₁ - 65900 Ef) (κ - 256 Ef) Yc
     - (128 Ef + Ec) Σ |Yc|²` with `-c ≤ K`: the bound of statement 4.

## The row

The sets 1222ml and 1222mp hold the defect of the regional chart potential at every pair of
points of the chart box; the set 1222mn carries a defect of the box law to the regional
partition integral at one exterior. Here the two are welded at the triples of a chart of the
coarse field, with the kernel sums of the set 1222mr. Statement 6 is the first step of the
ladder in the object of roots 2284, 2306, 2331: the second difference of minus the logarithm
of the first integrated slice of a region, at one exterior, is at least twice the split form
through the wire, with the coefficient `(β / 2) (1 - θ) σ - 65900 Ef` at the fine curl form
and `(a / 17) σ - 256 Ef` at the remainder, less an error of the mass kind in the coarse
displacement and the loss of the chart complement.

## The constants at the values the hypotheses force

At the values in the head of the set 1222mp (`σ = 99/100`, `ω = 99`, `θ = 1/100`,
`a = β / 18664000`, `Ef = 2.8e-10 a`): `65900 Ef = 1.8e-5 a`, a share `2e-12` of the
coefficient `0.49005 β` of the fine curl form; `256 Ef = 7.2e-8 a` against `0.0582 a`;
`128 Ef + Ec` is below `4e-8 a`. The loss of the chart complement: with `K₁` of the first
order and `K`, `c` of the second order in the displacement it is `2 p ((K + c) + 2 K₁²)` to the
leading order, and `K₁² ≤ 8 a² n Σ |Yc ℓ|²` for SU(2) and a displacement on `n` coarse links.

## The controls

`Yc = 0`: the three coarse fields are one field, `K = K₁ = 0`, the split form and the curl
form are zero, `c = 0` is admitted and the statements read `0 ≤ 0`. `p = 0`: the bounds are
`2 c`.

## The field it works towards

The lower half of part (d1) of the rung theorem at the first rung (the plan of the seven
statements, section 3) in the form that the step of roots 2284, 2306, 2331 takes, on the way
to the fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top (the moment
clause of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem,
root 1594).

## The names it supplies

`stapledBlockKer_triple_bounds`; `fineMassErrW_nonneg`; `splitValue_zero_coercive`;
`regFreeSecondDiff_ge_of_splitDefect_at_lift`;
`regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple`; `wireReading`; `fineCurlForm`;
`linkNormSq`; `splitThrough_wire_sub_le`;
`regFreeSecondDiff_ge_of_splitThrough_at_chart_triple`.

## The domain of the statements

Statements 1, 2, 5: every compact group with a continuous unitary representation, every
real inner product space of values, lattices `Nf = 2 Nc`. Statements 3, 4, 6: every compact
connected simple Lie group of the library's structure for which the statement of the
regional chart potential holds (SU(2) by the sets 1222ml and 1222mp).
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D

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
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheBoxLawAtOneExterior4D
open Aperanton.ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D
open Aperanton.DefectOfTheRegionalChartPotentialInTheSplitFormWithTheWeightOfTheFineCurl4D
open Aperanton.KernelSumsOfAChartTripleOfCoarseFieldsInTheNormsOfTheDisplacement4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D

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
open scoped RealInnerProductSpace

/-! ## Section 1. The block kernel at three coarse fields -/

/-- **THE BLOCK KERNEL AT THREE COARSE FIELDS.** For coarse fields `V0`, `Vp`, `Vm`, a bound
    `K₁` of the sum of `|a| ‖1‖ ‖ρ (V0⁻¹ Vp) - 1‖`, a bound `K2` of the sum of
    `|a| ‖1‖ ‖ρ (V0⁻¹ Vp) - 1‖²` and a bound `K₃` of the sum of
    `|a| ‖1‖ ‖ρ (V0⁻¹ Vp V0⁻¹ Vm) - 1‖` over the coarse links: at every fine field the
    kernel at `Vp` lies between `exp (-K₁)` and `exp K₁` times the kernel at `V0`, and the
    product of the kernels at `Vp` and `Vm` is at most `exp (K2 + K₃)` times the square of
    the kernel at `V0`. -/
theorem stapledBlockKer_triple_bounds {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) (U : Link4D Nf → G)
    (V0 Vp Vm : Link4D Nc → G) {K₁ K2 K₃ : ℝ}
    (hK₁ : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1)) ≤ K₁)
    (hK2 : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1) ^ 2) ≤ K2)
    (hK₃ : ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ ((V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ)) - 1)) ≤ K₃) :
    Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U Vp ∧
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U Vp ≤
        Real.exp K₁ * stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ∧
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U Vp *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U Vm ≤
        Real.exp (K2 + K₃) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ^ 2 := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hp : (fun ℓ : Link4D Nc ↦ V0 ℓ * ((V0 ℓ)⁻¹ * Vp ℓ)) = Vp :=
    funext fun ℓ ↦ mul_inv_cancel_left _ _
  have h1 := stapledBlockKer_rightMove_bounds R a U V0 (fun ℓ ↦ (V0 ℓ)⁻¹ * Vp ℓ) hK₁ hK2
  rw [hp] at h1
  obtain ⟨hlo, hhi, hprod⟩ := h1
  have hm : (fun ℓ : Link4D Nc ↦ V0 ℓ * ((V0 ℓ)⁻¹ * Vp ℓ)⁻¹ *
      ((V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ))) = Vm :=
    funext fun ℓ ↦ by rw [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  have h2 := (stapledBlockKer_rightMove_bounds R a U (fun ℓ ↦ V0 ℓ * ((V0 ℓ)⁻¹ * Vp ℓ)⁻¹)
    (fun ℓ ↦ (V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ)) hK₃ (le_refl _)).2.1
  rw [hm] at h2
  refine ⟨hlo, hhi, ?_⟩
  have hk0 := stapledBlockKer_pos G (Nf := Nf) (Nc := Nc) hs a U Vp
  have h3 := mul_le_mul_of_nonneg_left h2 hk0.le
  have h4 := mul_le_mul_of_nonneg_left hprod (Real.exp_pos K₃).le
  have e : Real.exp (K2 + K₃) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ^ 2 =
      Real.exp K₃ * (Real.exp K2 *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V0 ^ 2) := by
    rw [Real.exp_add]
    ring
  rw [e]
  linarith only [h3, h4]

/-! ## Section 2. The errors and the coercivity of the split value -/

/-- The error of the mass kind of the fine displacement is not negative. -/
theorem fineMassErrW_nonneg {a β ρ η cβ ϑ ω θ : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hθ : θ ≤ 1)
    (hω : 0 ≤ ω) (hc : 0 ≤ cβ) (hϑ : 0 ≤ ϑ) : 0 ≤ fineMassErrW a β ρ η cβ ϑ ω θ := by
  unfold fineMassErrW
  have h1 : 0 ≤ β * (1 - θ) * ω * ρ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ (sub_nonneg.mpr hθ)) hω) (sq_nonneg ρ)
  have h2 : 0 ≤ a * ω * η ^ 2 := mul_nonneg (mul_nonneg ha hω) (sq_nonneg η)
  have h3 : 0 ≤ a * ϑ := mul_nonneg ha hϑ
  linarith only [h1, h2, h3, hc]

/-- **THE COERCIVITY OF THE SPLIT VALUE.** At every fine field off the tree the split value
    against the zero coarse field is at least `min (c₁ / 65900) (κ / 256)` times the sum of
    the squared norms. -/
theorem splitValue_zero_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {c₁ κ : ℝ} (hc₁ : 0 ≤ c₁) (hκ : 0 ≤ κ)
    (w : NonTreeLink4D Nc Nf → E) :
    min (c₁ / 65900) (κ / 256) * (∑ v : NonTreeLink4D Nc Nf, ‖w v‖ ^ 2) ≤
      splitValue c₁ κ w 0 := by
  have h := fine_norm_le_curl_add_wire_add_coarse hNf w (0 : Link4D Nc → E)
  rw [sum_norm_sq_extendTreeZero w] at h
  have hz : (∑ ℓ : Link4D Nc, ‖(0 : Link4D Nc → E) ℓ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
  rw [hz, mul_zero, add_zero] at h
  have hq0 : 0 ≤ ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero w) p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw0 : 0 ≤ ∑ ℓ : Link4D Nc, ‖(0 : Link4D Nc → E) ℓ -
      linLongTwoStep (extendTreeZero w) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm0 : 0 ≤ min (c₁ / 65900) (κ / 256) :=
    le_min (div_nonneg hc₁ (by norm_num)) (div_nonneg hκ (by norm_num))
  have h1 := mul_le_mul_of_nonneg_left h hm0
  have h2 : min (c₁ / 65900) (κ / 256) * 65900 ≤ c₁ := by
    have h' := min_le_left (c₁ / 65900) (κ / 256)
    linarith only [h']
  have h3 : min (c₁ / 65900) (κ / 256) * 256 ≤ κ := by
    have h' := min_le_right (c₁ / 65900) (κ / 256)
    linarith only [h']
  have p2 := mul_le_mul_of_nonneg_right h2 hq0
  have p3 := mul_le_mul_of_nonneg_right h3 hw0
  unfold splitValue
  linarith only [h1, p2, p3]

/-! ## Section 3. The weld at one exterior -/

set_option maxHeartbeats 1600000 in
-- The statement holds the hypotheses of the split defect of a region at three coarse fields.
/-- **THE SECOND DIFFERENCE OF THE REGIONAL FREE ENERGY FROM BELOW BY THE SPLIT VALUE AT ANY
    LIFT.** Under the hypotheses of `RegChartSplitDefect L` for three coarse fields of a
    chart and one exterior, for a fine field `X₀` off the tree whose gradient term has the
    square at most `G2` times the squared norm, with the coefficients
    `c₁ = (β / 2) (1 - θ) σ`, `κ = (a / 17) σ`, the errors `Ef = fineMassErrW`,
    `Ec = coarseMassErrW`, `2 Ef < min (c₁ / 65900) (κ / 256)`, bounds `K₁`, `K2`, `K₃` of
    the three kernel sums of the triple, and every number

        c ≤ splitValue c₁ κ X₀ Yc - G2 / (min (c₁ / 65900) (κ / 256) - 2 Ef)
              - 2 Ef |X₀|² - Ec |Yc|²,     -c ≤ (K2 + K₃) / 2:

        2 c - 2 p (exp ((K2 + K₃) / 2 + c) cosh ((K2 + K₃) / 2 + c + 2 K₁) - 1)
          ≤ regFreeSecondDiff Vm V0 Vp,

    `p` the share of the chart complement at `V0` and the exterior. -/
theorem regFreeSecondDiff_ge_of_splitDefect_at_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : RegChartSplitDefect L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ G2 K₁ K2 K₃ c : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
      (X₀ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 0 ≤ β → θ ≤ 1 → 93320 * a ≤ θ * (β / 2) →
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
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq) ^ 2 ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 ≤ ϑ / 10 ^ 13 →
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
      0 < r_sf →
      (∀ w : NonTreeLink4D Nc Nf → EuclideanSpace ℝ
          (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
        splitGradient (β / 2 * (1 - θ) * σ) (a / 17 * σ) X₀ Yc w ^ 2 ≤
          G2 * ∑ v : NonTreeLink4D Nc Nf, ‖w v‖ ^ 2) →
      0 ≤ G2 →
      2 * fineMassErrW a β ρ
          (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
          (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ <
        min (β / 2 * (1 - θ) * σ / 65900) (a / 17 * σ / 256) →
      (∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1)) ≤ K₁) →
      (∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ) - 1) ^ 2) ≤ K2) →
      (∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((V0 ℓ)⁻¹ * Vp ℓ * ((V0 ℓ)⁻¹ * Vm ℓ)) - 1)) ≤ K₃) →
      c ≤ splitValue (β / 2 * (1 - θ) * σ) (a / 17 * σ) X₀ Yc -
          G2 / (min (β / 2 * (1 - θ) * σ / 65900) (a / 17 * σ / 256) -
            2 * fineMassErrW a β ρ
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
              (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ) -
          2 * fineMassErrW a β ρ
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
              (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ *
            (∑ v : NonTreeLink4D Nc Nf, ‖X₀ v‖ ^ 2) -
          coarseMassErrW a
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc) ϑ ω *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      -c ≤ (K2 + K₃) / 2 →
      2 * c - 2 * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V0 W_out *
          (Real.exp ((K2 + K₃) / 2 + c) * Real.cosh ((K2 + K₃) / 2 + c + 2 * K₁) - 1) ≤
        regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq a β Vm V0 Vp W_out := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ G2 K₁ K2 K₃ c W_bg_Λ W_out Vp Vm
    V0 Vc_bg Mc Yc X₀ ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8
    hεn8 hεϑ hρϑ hsϑ hplaq_col halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val
    hV0_val hYc_off hr_pos hgrad hG2 hEm hK₁ hK2 hK₃ hc hcK
  have ha0 : 0 ≤ a := by linarith only [ha4]
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hcβ0 : 0 ≤ 24 * β * (285 * 2 *
      (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) := by
    have h1 := mul_nonneg hβ0 hr_nn
    have h2 := mul_nonneg hβ0 hrplaq
    linarith only [h1, h2]
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = β / 2 * (1 - θ) * σ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = a / 17 * σ := ⟨_, rfl⟩
  obtain ⟨Ef, hEf⟩ : ∃ x : ℝ, x = fineMassErrW a β ρ
      (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
        2 * ρc)
      (24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = coarseMassErrW a
      (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
        2 * ρc) ϑ ω := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    exact mul_nonneg (mul_nonneg (by linarith only [hβ0]) (sub_nonneg.mpr hθ1)) hσ0
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact mul_nonneg (by linarith only [ha0]) hσ0
  have hEf0 : 0 ≤ Ef := by
    rw [hEf]
    exact fineMassErrW_nonneg ha0 hβ0 hθ1 hω0 hcβ0 hϑ0
  rw [← hc₁, ← hκ] at hgrad hEm hc
  rw [← hEf] at hEm hc
  rw [← hEc] at hc
  have hco : ∀ w : NonTreeLink4D Nc Nf → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      min (c₁ / 65900) (κ / 256) * (∑ v : NonTreeLink4D Nc Nf, ‖w v‖ ^ 2) ≤
        splitValue c₁ κ w 0 := fun w ↦ splitValue_zero_coercive hNf hc₁0 hκ0 w
  have hpt : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
          (fun i ↦ (x_Λ i + y_Λ i) / 2) + c ≤
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
          regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2 := by
    intro x_Λ y_Λ hx hy
    have h1 := hmain hNf Λ W_bg_Λ W_out Vp Vm V0 Vc_bg Mc Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω
      hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ hsϑ hplaq_col halign_p halign_m
      halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val hYc_off x_Λ y_Λ hx hy
    rw [← hc₁, ← hκ, ← hEf, ← hEc] at h1
    have h2 := splitValue_ge_lift_value X₀ (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc hco
      hgrad hG2 hEf0 hEm
    have e : splitValue c₁ κ (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc =
        c₁ * (∑ p : Plaquette4D Nf,
          ‖linPlaqCurl (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ)) p‖ ^ 2) +
        κ * (∑ ℓ : Link4D Nc,
          ‖Yc ℓ - linLongTwoStep (extendTreeZero (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ))
            (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) := rfl
    rw [e] at h2
    linarith only [h1, h2, hc]
  have hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hbox := neg_log_regBox_midpoint_of_pointwise L hNf Λ W_bg_Λ W_out Vp Vm V0 hr_pos
    hr_lt c hpt
  have hker : ∀ U : Link4D Nf → G,
      Real.exp (-K₁) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vm ≤
          Real.exp (2 * ((K2 + K₃) / 2)) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ^ 2 :=
    fun U ↦ by
      have h := stapledBlockKer_triple_bounds L.carrier.rep a U V0 Vp Vm hK₁ hK2 hK₃
      have e : 2 * ((K2 + K₃) / 2) = K2 + K₃ := by ring
      rw [e]
      exact h
  exact regFreeSecondDiff_ge_of_box_law_of_kernel_bounds L hNf Λ a β W_bg_Λ hr_pos hr_lt
    W_out Vp Vm V0 hcK hker hbox

/-! ## Section 4. The weld with the defect in the coarse displacement alone -/

set_option maxHeartbeats 1600000 in
-- The statement holds the hypotheses of the defect of a region at three coarse fields.
/-- **THE SECOND DIFFERENCE OF THE REGIONAL FREE ENERGY AT THE TRIPLES OF A CHART, FROM BELOW
    BY THE COARSE CURL FORM.** Under the hypotheses of `RegChartCoarseDefect L` for three
    coarse fields `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc` of a chart and one exterior, for every
    number `c ≤ (a / 9792) Σ_P |curl Yc P|² - (128 fineMassErr + coarseMassErr) Σ |Yc|²` with
    `-c ≤ K`, `K = 6 |a| ‖1‖ Σ |Yc ℓ|²`, and `K₁ = 2 |a| ‖1‖ Σ |Yc ℓ|`:

        2 c - 2 p (exp (K + c) cosh (K + c + 2 K₁) - 1) ≤ regFreeSecondDiff Vm V0 Vp,

    `p` the share of the chart complement at `V0` and the exterior. -/
theorem regFreeSecondDiff_ge_of_coarseDefect_at_chart_triple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : RegChartCoarseDefect L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {N0 Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (_ : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ c : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 373280 * a ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      0 ≤ ϑ → ϑ ≤ 1 →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤
        ϑ / 10 ^ 7 →
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq) ^ 2 ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 ≤ ϑ / 10 ^ 13 →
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
      fineMassErr a β ρ
          (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ + 2 * ρc)
          (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) r_plaq ϑ ≤ a / 17408 →
      0 < r_sf →
      c ≤ a / 9792 * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Yc P‖ ^ 2) -
          (128 * fineMassErr a β ρ
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                2 * ρc)
              (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) r_plaq ϑ +
            coarseMassErr a
              (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
                2 * ρc) ϑ) *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      -c ≤ 6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      2 * c - 2 * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V0 W_out *
          (Real.exp (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) + c) *
            Real.cosh (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) + c +
              2 * (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
                ∑ ℓ : Link4D Nc, ‖Yc ℓ‖)) - 1) ≤
        regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq a β Vm V0 Vp W_out := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro N0 Nc Nf _ _ _ hNc hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ c W_bg_Λ W_out Vp Vm V0 Vc_bg
    Mc Yc ha4 hβa hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ hsϑ hplaq_col
    halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val hYc_off hEh
    hr_pos hc hcK
  have hpt : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
          (fun i ↦ (x_Λ i + y_Λ i) / 2) + c ≤
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
          regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2 := by
    intro x_Λ y_Λ hx hy
    have h1 := hmain hNc hNf Λ W_bg_Λ W_out Vp Vm V0 Vc_bg Mc Yc ha4 hβa hrsf hrplaq hralign
      hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ hsϑ hplaq_col halign_p halign_m halign_0 hin hbg hcbg
      hMYc hVp_val hVm_val hV0_val hYc_off hEh x_Λ y_Λ hx hy
    linarith only [h1, hc]
  have hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hbox := neg_log_regBox_midpoint_of_pointwise L hNf Λ W_bg_Λ W_out Vp Vm V0 hr_pos
    hr_lt c hpt
  have hMH : ∀ ℓ : Link4D Nc, frobNorm (Mc ℓ) + frobNorm (lieMat L (Yc ℓ)) ≤ 1 / 4 :=
    fun ℓ ↦ by
      rw [frobNorm_lieMat]
      have h := hMYc ℓ
      linarith only [h, hrm_le, hr_0_100]
  obtain ⟨hs1, hs2, hs3⟩ := kernel_sums_of_chart_triple L a Vp Vm V0 Vc_bg Mc
    (fun ℓ ↦ lieMat L (Yc ℓ)) hMH (fun ℓ ↦ (hVp_val ℓ).1) (fun ℓ ↦ (hVm_val ℓ).1)
    (fun ℓ ↦ (hV0_val ℓ).1)
  simp only [frobNorm_lieMat] at hs1 hs2 hs3
  have hker : ∀ U : Link4D Nf → G,
      Real.exp (-(2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            ∑ ℓ : Link4D Nc, ‖Yc ℓ‖)) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ≤
          Real.exp (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              ∑ ℓ : Link4D Nc, ‖Yc ℓ‖) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vm ≤
          Real.exp (2 * (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2))) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ^ 2 :=
    fun U ↦ by
      have h := stapledBlockKer_triple_bounds L.carrier.rep a U V0 Vp Vm hs1 hs2 hs3
      have e : 2 * (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) =
          4 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) +
            8 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by ring
      rw [e]
      exact h
  exact regFreeSecondDiff_ge_of_box_law_of_kernel_bounds L hNf Λ a β W_bg_Λ hr_pos hr_lt
    W_out Vp Vm V0 hcK hker hbox

/-! ## Section 5. The defect in the split form through the wire, and the weld -/

/-- The wire reading of a fine field off the tree: at a coarse link the sum of the two fine
    links of its wire. -/
def wireReading {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X : NonTreeLink4D Nc Nf → E) : Link4D Nc → E :=
  fun ℓ ↦ linLongTwoStep (extendTreeZero X) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2

/-- The plain curl form of a fine field off the tree. -/
def fineCurlForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X : NonTreeLink4D Nc Nf → E) : ℝ :=
  ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2

/-- The sum of the squared norms of a coarse link field. -/
def linkNormSq {E : Type*} [NormedAddCommGroup E] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (Y : Link4D Nc → E) : ℝ :=
  ∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2

/-- **THE SPLIT FORM THROUGH THE WIRE BELOW THE SPLIT VALUE LESS AN ERROR OF THE MASS KIND.**
    With `0 ≤ Ef`, `65900 Ef ≤ c₁`, `256 Ef ≤ κ`, at every fine field `X` off the tree and
    every coarse field `Y`:

        splitThrough wireReading fineCurlForm linkNormSq (c₁ - 65900 Ef) (κ - 256 Ef) Y
            - 128 Ef |Y|²
          ≤ c₁ Σ_p |curl X p|² + κ Σ_ℓ |Y ℓ - wire X ℓ|² - Ef |X|². -/
theorem splitThrough_wire_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {c₁ κ Ef : ℝ} (hEf : 0 ≤ Ef)
    (h1 : 65900 * Ef ≤ c₁) (h2 : 256 * Ef ≤ κ)
    (X : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) :
    splitThrough (wireReading (E := E) (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
          (c₁ - 65900 * Ef) (κ - 256 * Ef) Y -
        128 * Ef * (∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2) ≤
      c₁ * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2) +
        κ * (∑ ℓ : Link4D Nc,
          ‖Y ℓ - linLongTwoStep (extendTreeZero X) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
        Ef * ∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2 := by
  have hsplit : wireReading X + (Y - wireReading X) = Y := add_sub_cancel _ _
  have h0 := splitThrough_le (wireReading (E := E) (Nc := Nc) (Nf := Nf))
    (C := fineCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) hsplit
  have eC : fineCurlForm X =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2 := rfl
  have eN : linkNormSq (Y - wireReading X) = ∑ ℓ : Link4D Nc,
      ‖Y ℓ - linLongTwoStep (extendTreeZero X) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 := rfl
  rw [eC, eN] at h0
  have hG := fine_norm_le_curl_add_wire_add_coarse hNf X Y
  rw [sum_norm_sq_extendTreeZero X] at hG
  have hp := mul_le_mul_of_nonneg_left hG hEf
  linarith only [h0, hp]

set_option maxHeartbeats 1600000 in
-- The statement holds the hypotheses of the split defect of a region at three coarse fields.
/-- **THE SECOND DIFFERENCE OF THE REGIONAL FREE ENERGY AT THE TRIPLES OF A CHART, FROM BELOW
    BY THE SPLIT FORM THROUGH THE WIRE.** Under the hypotheses of `RegChartSplitDefect L` for
    three coarse fields `Vc_bg exp (Mc ± Yc)`, `Vc_bg exp Mc` of a chart and one exterior,
    with `c₁ = (β / 2) (1 - θ) σ`, `κ = (a / 17) σ`, `Ef = fineMassErrW`,
    `Ec = coarseMassErrW`, `65900 Ef ≤ c₁`, `256 Ef ≤ κ`, for every number

        c ≤ splitThrough wireReading fineCurlForm linkNormSq (c₁ - 65900 Ef) (κ - 256 Ef) Yc
              - (128 Ef + Ec) Σ |Yc ℓ|²

    with `-c ≤ K`, `K = 6 |a| ‖1‖ Σ |Yc ℓ|²`, and `K₁ = 2 |a| ‖1‖ Σ |Yc ℓ|`:

        2 c - 2 p (exp (K + c) cosh (K + c + 2 K₁) - 1) ≤ regFreeSecondDiff Vm V0 Vp,

    `p` the share of the chart complement at `V0` and the exterior. -/
theorem regFreeSecondDiff_ge_of_splitThrough_at_chart_triple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : RegChartSplitDefect L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (Λ : Finset (Site4D Nc))
      {a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ c : ℝ}
      (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
      (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (Vp Vm V0 : Link4D Nc → G)
      (Vc_bg : Link4D Nc → carrierRange L)
      (Mc : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (Yc : Link4D Nc → EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))),
      4 ≤ a → 0 ≤ β → θ ≤ 1 → 93320 * a ≤ θ * (β / 2) →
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
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) + 10 * r_plaq) ^ 2 ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) ^ 2 ≤ ϑ / 10 ^ 13 →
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
      0 < r_sf →
      65900 * fineMassErrW a β ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ ≤
        β / 2 * (1 - θ) * σ →
      256 * fineMassErrW a β ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ ≤
        a / 17 * σ →
      c ≤ splitThrough
            (wireReading (E := EuclideanSpace ℝ
          (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
              (Nc := Nc) (Nf := Nf)) fineCurlForm linkNormSq
            (β / 2 * (1 - θ) * σ - 65900 * fineMassErrW a β ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ)
            (a / 17 * σ - 256 * fineMassErrW a β ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ) Yc -
          (128 * fineMassErrW a β ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc)
            (24 * β * (285 * 2 *
              (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ +
            coarseMassErrW a
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
              2 * ρc) ϑ ω) *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      -c ≤ 6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) →
      2 * c - 2 * regOffChartRatio L hNf Λ a β W_bg_Λ r_sf V0 W_out *
          (Real.exp (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) + c) *
            Real.cosh (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) + c +
              2 * (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
                ∑ ℓ : Link4D Nc, ‖Yc ℓ‖)) - 1) ≤
        regFreeSecondDiff G hNf Λ L.carrier.wilsonPlaq a β Vm V0 Vp W_out := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hmain⟩ := hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a β r_sf r_plaq r_align ρ ρc ϑ σ ω θ c W_bg_Λ W_out Vp Vm V0 Vc_bg Mc
    Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ
    hsϑ hplaq_col halign_p halign_m halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val
    hYc_off hr_pos hE1 hE2 hc hcK
  have ha0 : 0 ≤ a := by linarith only [ha4]
  have hr_nn : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hcβ0 : 0 ≤ 24 * β * (285 * 2 *
      (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq) := by
    have h1 := mul_nonneg hβ0 hr_nn
    have h2 := mul_nonneg hβ0 hrplaq
    linarith only [h1, h2]
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = β / 2 * (1 - θ) * σ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = a / 17 * σ := ⟨_, rfl⟩
  obtain ⟨Ef, hEf⟩ : ∃ x : ℝ, x = fineMassErrW a β ρ
      (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
        2 * ρc)
      (24 * β * (285 * 2 *
        (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 8 * r_plaq)) ϑ ω θ :=
    ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ x : ℝ, x = coarseMassErrW a
      (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf)) + 6 * ρ +
        2 * ρc) ϑ ω := ⟨_, rfl⟩
  have hEf0 : 0 ≤ Ef := by
    rw [hEf]
    exact fineMassErrW_nonneg ha0 hβ0 hθ1 hω0 hcβ0 hϑ0
  rw [← hc₁, ← hEf] at hE1
  rw [← hκ, ← hEf] at hE2
  rw [← hc₁, ← hκ, ← hEf, ← hEc] at hc
  have hpt : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V0
          (fun i ↦ (x_Λ i + y_Λ i) / 2) + c ≤
        (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vp x_Λ +
          regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out Vm y_Λ) / 2 := by
    intro x_Λ y_Λ hx hy
    have h1 := hmain hNf Λ W_bg_Λ W_out Vp Vm V0 Vc_bg Mc Yc ha4 hβ0 hθ1 hθ hσ0 hσ1 hω0 hσω
      hrsf hrplaq hralign hϑ0 hϑ1 hrm_le hρ8 hεn8 hεϑ hρϑ hsϑ hplaq_col halign_p halign_m
      halign_0 hin hbg hcbg hMYc hVp_val hVm_val hV0_val hYc_off x_Λ y_Λ hx hy
    rw [← hc₁, ← hκ, ← hEf, ← hEc] at h1
    have h2 := splitThrough_wire_sub_le hNf hEf0 hE1 hE2
      (regChartHalfDiffEucl L hNf Λ x_Λ y_Λ) Yc
    linarith only [h1, h2, hc]
  have hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hbox := neg_log_regBox_midpoint_of_pointwise L hNf Λ W_bg_Λ W_out Vp Vm V0 hr_pos
    hr_lt c hpt
  have hMH : ∀ ℓ : Link4D Nc, frobNorm (Mc ℓ) + frobNorm (lieMat L (Yc ℓ)) ≤ 1 / 4 :=
    fun ℓ ↦ by
      rw [frobNorm_lieMat]
      have h := hMYc ℓ
      linarith only [h, hrm_le, hr_0_100]
  obtain ⟨hs1, hs2, hs3⟩ := kernel_sums_of_chart_triple L a Vp Vm V0 Vc_bg Mc
    (fun ℓ ↦ lieMat L (Yc ℓ)) hMH (fun ℓ ↦ (hVp_val ℓ).1) (fun ℓ ↦ (hVm_val ℓ).1)
    (fun ℓ ↦ (hV0_val ℓ).1)
  simp only [frobNorm_lieMat] at hs1 hs2 hs3
  have hker : ∀ U : Link4D Nf → G,
      Real.exp (-(2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            ∑ ℓ : Link4D Nc, ‖Yc ℓ‖)) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp ≤
          Real.exp (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              ∑ ℓ : Link4D Nc, ‖Yc ℓ‖) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vp *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U Vm ≤
          Real.exp (2 * (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2))) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V0 ^ 2 :=
    fun U ↦ by
      have h := stapledBlockKer_triple_bounds L.carrier.rep a U V0 Vp Vm hs1 hs2 hs3
      have e : 2 * (6 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2)) =
          4 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) +
            8 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
              (∑ ℓ : Link4D Nc, ‖Yc ℓ‖ ^ 2) := by ring
      rw [e]
      exact h
  exact regFreeSecondDiff_ge_of_box_law_of_kernel_bounds L hNf Λ a β W_bg_Λ hr_pos hr_lt
    W_out Vp Vm V0 hcK hker hbox

end

end Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
