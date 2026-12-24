/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D

/-!
# The split of the excess variance of a box at a reference outside field, with its Casimir term

Namespace
`Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

`condLogMoment` (root 2295), `condTiltMean`, `condTiltVar`, `torusTiltMean`, `torusTiltVar`,
`excessCondVar`, `centredCondMean` (root 2298), `boxLogMoment`, `boxExcessVar`, `coreSum`,
`coreBox` and the moment clause `momentClause_of_boxExcessVar` (root 2302): the conditional law
of a box of Wilson's weight given the links outside it, tilted by a function `H` of the field,
against Wilson's law of the torus tilted by the same function.

## What it holds

A reference outside field `W₀` is fixed (the plan of 2026-12-24 takes the unit field).

1. THE SPLIT OF THE EXCESS VARIANCE (`boxExcessVar_split`, `excessCondVar_split`). At every
   outside field `W` the excess conditional variance of the box is the tilted conditional
   variance at `W` less the one at `W₀`, plus the excess conditional variance at `W₀`.
2. THE EXACT FORMULA OF ONE BOX (`condLogMoment_sub_boxLogMoment_eq`). The conditional
   logarithmic moment less the logarithmic moment of the torus is `a` times the conditional
   mean less the mean, plus the integral of `(a - r)` times the excess conditional variance at
   the tilt `r`.
3. THE CASIMIR FUNCTION (`casimir`, `condTiltMean_eq_deriv_cgf`, `torusTiltMean_eq_deriv_cgf`,
   `hasDerivAt_casimir`, `casimir_zero`, `integral_casimir_sub`). `casimir r` is the mean of `H`
   under Wilson's law of the torus tilted by `r H` less its mean under the conditional law at
   `W₀` tilted by `r H`. Its slope is minus the excess conditional variance at `W₀`, its value
   at zero is the mean less the conditional mean at `W₀`, and the integral of
   `casimir r - casimir 0` over `[0, a]` is minus the integral of `(a - r)` times the excess
   conditional variance at `W₀`.
4. THE SPLIT OF THE LOGARITHMIC MOMENT (`condLogMoment_sub_boxLogMoment_split`):

       condLogMoment a W - boxLogMoment a = a (condMean W - mean)
         - ∫ r in 0..a, (casimir r - casimir 0)
         + ∫ r in 0..a, (a - r) (condTiltVar r W - condTiltVar r W₀).

5. THE TRANSFER (`ymExpect4D_indicator_exp_abs_condMean_sub_mean_le_of_split`,
   `ymExpect4D_indicator_exp_abs_centredCondMean_le_of_split`). If the excess conditional
   variance at the one field `W₀` is at least `-γ` for the tilts `|r| ≤ σ`, and on an event `E`
   the tilted conditional variance at `W` is at least the one at `W₀` less `δ`, then the
   exponential moment on `E` of `σ` times the size of the conditional mean less the mean is at
   most `2 exp ((γ + δ) σ² / 2)`: for every set of links and every torus (root 2302), and for
   the copy of `H` at a tile (root 2298).
6. THE MOMENT CLAUSE (`momentClause_of_split`). Along the two-loop schedule the two statements
   of 5 for the sum of the cell field over the core box, at a reference field `W₀ m` of each
   rung, with the bound of the interior oscillation, give the moment clause of the Layer-2A
   bundle with the constant `exp ((C_c + C_d) σ² / 2) + D / 2`, `σ = 32 (c_R C_ann₀)⁻¹`.

## From which hypotheses

1 to 4: `s` continuous and `H` continuous; no hypothesis on the coupling. 5 and 6: the two
statements named there. The statement at `W₀` is on one conditional law (one outside field);
the comparison of the tilted conditional variances is on the event.

## The domain of the theorems

Every compact group with a second countable Hausdorff topology, every continuous `s`, every
real coupling, every set `P` of links, every torus.

## The field it works towards

The first conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626), the exponential moment of the
centred annulus mean on the spanning event, through the bundle of root 2302: its statement on
the excess conditional variance at every outside field of the event is here from one statement
at one outside field and a comparison of two conditional variances.
-/

open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D

set_option autoImplicit false

namespace Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D

noncomputable section

/-! ## Section 1. The split of the excess variance, and the Casimir function -/

section Definitions

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **The split of the excess conditional variance of a box at a reference outside field.** -/
theorem boxExcessVar_split (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W W₀ : Link4D N → G) :
    boxExcessVar G s β P H a W =
      (condTiltVar G s β P H a W - condTiltVar G s β P H a W₀) +
        boxExcessVar G s β P H a W₀ := by
  unfold boxExcessVar
  ring

/-- The split of the excess conditional variance of the copy of `H` at a tile. -/
theorem excessCondVar_split (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ) (t : ∀ κ, ZMod (m κ))
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W W₀ : Link4D N → G) :
    excessCondVar G s β P m L t H a W =
      (condTiltVar G s β P (fun V ↦ H (tilePull L t V)) a W -
        condTiltVar G s β P (fun V ↦ H (tilePull L t V)) a W₀) +
        excessCondVar G s β P m L t H a W₀ := by
  unfold excessCondVar
  ring

/-- **The Casimir function** of a box at the reference outside field `W₀`: the mean of `H` under
Wilson's law of the torus tilted by `a H`, less its mean under the conditional law given the
links outside `P` at `W₀`, tilted by `a H`. -/
def casimir (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (W₀ : Link4D N → G) (a : ℝ) : ℝ :=
  torusTiltMean G s β H a H - condTiltMean G s β P H a H W₀

end Definitions

/-! ## Section 2. One box: the exact formula, the Casimir function and the split -/

section OneBox

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The tilted conditional variance is continuous in the tilt. -/
theorem continuous_condTiltVar {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W : Link4D N → G) :
    Continuous fun r ↦ condTiltVar G s β P H r W := by
  have := isProbabilityMeasure_condLaw hs β P W
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W) :=
    hH.comp (continuous_patchLinks_left P W)
  have e : (fun r ↦ condTiltVar G s β P H r W) =
      iteratedDeriv 2 (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) :=
    funext fun r ↦ condTiltVar_eq_iteratedDeriv hs β P hH r W
  rw [e]
  exact continuous_iteratedDeriv_two_cgf hX

/-- The excess conditional variance of a box is continuous in the tilt. -/
theorem continuous_boxExcessVar {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W : Link4D N → G) :
    Continuous fun r ↦ boxExcessVar G s β P H r W := by
  have := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have e : (fun r ↦ boxExcessVar G s β P H r W) = fun r ↦
      condTiltVar G s β P H r W - iteratedDeriv 2 (cgf H (wilsonLaw G s β N)) r :=
    funext fun r ↦ by rw [boxExcessVar, torusTiltVar_eq_iteratedDeriv hs β hH]
  rw [e]
  exact (continuous_condTiltVar hs β P hH W).sub (continuous_iteratedDeriv_two_cgf hH)

/-- **The exact formula of one box.** The conditional logarithmic moment less the logarithmic
moment of the torus is `a` times the conditional mean less the mean, plus the integral of
`(a - r)` times the excess conditional variance at the tilt `r`. -/
theorem condLogMoment_sub_boxLogMoment_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) (W : Link4D N → G) :
    condLogMoment G s β P H a W - boxLogMoment G s β H a =
      a * (regionCondExpect G s β P H W - ymExpect4D G s β N H) +
        ∫ r in (0 : ℝ)..a, (a - r) * boxExcessVar G s β P H r W := by
  have h1 := isProbabilityMeasure_condLaw hs β P W
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W) :=
    hH.comp (continuous_patchLinks_left P W)
  have hd1 : ∀ r, HasDerivAt
      (fun a ↦ cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W) a -
        cgf H (wilsonLaw G s β N) a)
      (deriv (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) r -
        deriv (cgf H (wilsonLaw G s β N)) r) r := fun r ↦
    (hasDerivAt_cgf hX r).sub (hasDerivAt_cgf hH r)
  have hd2 : ∀ r, HasDerivAt
      (fun a ↦ deriv (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) a -
        deriv (cgf H (wilsonLaw G s β N)) a)
      (boxExcessVar G s β P H r W) r := by
    intro r
    refine ((hasDerivAt_deriv_cgf hX r).sub (hasDerivAt_deriv_cgf hH r)).congr_deriv ?_
    rw [boxExcessVar, condTiltVar_eq_iteratedDeriv hs β P hH,
      torusTiltVar_eq_iteratedDeriv hs β hH]
  have h := eq_add_integral_second hd1 hd2 (continuous_boxExcessVar hs β P hH W) a
  have d1 : deriv (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) 0 =
      regionCondExpect G s β P H W := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hX 0), probReal_univ, div_one,
      integral_condLaw]
  have d2 : deriv (cgf H (wilsonLaw G s β N)) 0 = ymExpect4D G s β N H := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hH 0), probReal_univ, div_one,
      integral_wilsonLaw]
  simp only [cgf_zero, d1, d2, sub_zero, zero_add] at h
  rw [condLogMoment_eq_cgf, boxLogMoment_eq_cgf]
  exact h

/-- The tilted conditional mean of `H` is the slope of the conditional logarithmic moment. -/
theorem condTiltMean_eq_deriv_cgf {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) (W : Link4D N → G) :
    condTiltMean G s β P H a H W =
      deriv (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) a := by
  have := isProbabilityMeasure_condLaw hs β P W
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W) :=
    hH.comp (continuous_patchLinks_left P W)
  rw [deriv_cgf (mem_interior_integrableExpSet (μ := condLaw G s β P W) hX a)]
  unfold condTiltMean mgf
  rw [← integral_condLaw, ← integral_condLaw]

/-- The tilted mean of `H` on the torus is the slope of its logarithmic moment. -/
theorem torusTiltMean_eq_deriv_cgf {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ) :
    torusTiltMean G s β H a H = deriv (cgf H (wilsonLaw G s β N)) a := by
  have := isProbabilityMeasure_wilsonLaw (N := N) hs β
  rw [deriv_cgf (mem_interior_integrableExpSet (μ := wilsonLaw G s β N) hH a)]
  unfold torusTiltMean mgf
  rw [← integral_wilsonLaw, ← integral_wilsonLaw]

/-- The Casimir function as a difference of two slopes. -/
theorem casimir_eq_deriv {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W₀ : Link4D N → G) :
    casimir G s β P H W₀ = fun r ↦ deriv (cgf H (wilsonLaw G s β N)) r -
      deriv (cgf (fun u ↦ H (patchLinks P u W₀)) (condLaw G s β P W₀)) r :=
  funext fun r ↦ by
    rw [casimir, torusTiltMean_eq_deriv_cgf hs β hH, condTiltMean_eq_deriv_cgf hs β P hH]

/-- **The slope of the Casimir function** is minus the excess conditional variance of the box
at the reference outside field. -/
theorem hasDerivAt_casimir {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W₀ : Link4D N → G)
    (a : ℝ) :
    HasDerivAt (casimir G s β P H W₀) (-boxExcessVar G s β P H a W₀) a := by
  have h1 := isProbabilityMeasure_condLaw hs β P W₀
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W₀) :=
    hH.comp (continuous_patchLinks_left P W₀)
  rw [casimir_eq_deriv hs β P hH W₀]
  refine ((hasDerivAt_deriv_cgf hH a).sub (hasDerivAt_deriv_cgf hX a)).congr_deriv ?_
  rw [boxExcessVar, condTiltVar_eq_iteratedDeriv hs β P hH,
    torusTiltVar_eq_iteratedDeriv hs β hH, neg_sub]

/-- The Casimir function at the tilt zero is the mean less the conditional mean at the
reference outside field. -/
theorem casimir_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W₀ : Link4D N → G) :
    casimir G s β P H W₀ 0 = ymExpect4D G s β N H - regionCondExpect G s β P H W₀ := by
  have h1 := isProbabilityMeasure_condLaw hs β P W₀
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W₀) :=
    hH.comp (continuous_patchLinks_left P W₀)
  have d1 : deriv (cgf (fun u ↦ H (patchLinks P u W₀)) (condLaw G s β P W₀)) 0 =
      regionCondExpect G s β P H W₀ := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hX 0), probReal_univ, div_one,
      integral_condLaw]
  have d2 : deriv (cgf H (wilsonLaw G s β N)) 0 = ymExpect4D G s β N H := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hH 0), probReal_univ, div_one,
      integral_wilsonLaw]
  rw [casimir_eq_deriv hs β P hH W₀]
  change deriv (cgf H (wilsonLaw G s β N)) 0 -
    deriv (cgf (fun u ↦ H (patchLinks P u W₀)) (condLaw G s β P W₀)) 0 = _
  rw [d1, d2]

/-- **The integral of the Casimir function** less its value at zero is minus the integral of
`(a - r)` times the excess conditional variance of the box at the reference outside field. -/
theorem integral_casimir_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W₀ : Link4D N → G)
    (a : ℝ) :
    ∫ r in (0 : ℝ)..a, (casimir G s β P H W₀ r - casimir G s β P H W₀ 0) =
      -∫ r in (0 : ℝ)..a, (a - r) * boxExcessVar G s β P H r W₀ := by
  have h1 := isProbabilityMeasure_condLaw hs β P W₀
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W₀) :=
    hH.comp (continuous_patchLinks_left P W₀)
  have hf : ∀ r, HasDerivAt
      (fun a ↦ cgf H (wilsonLaw G s β N) a -
        cgf (fun u ↦ H (patchLinks P u W₀)) (condLaw G s β P W₀) a)
      (casimir G s β P H W₀ r) r := by
    intro r
    rw [casimir_eq_deriv hs β P hH W₀]
    exact (hasDerivAt_cgf hH r).sub (hasDerivAt_cgf hX r)
  have hcc : Continuous (casimir G s β P H W₀) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_casimir hs β P hH W₀ r).continuousAt
  have hT := eq_add_integral_second hf (fun r ↦ hasDerivAt_casimir hs β P hH W₀ r)
    (continuous_boxExcessVar hs β P hH W₀).neg a
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun r _ ↦ hf r) (hcc.intervalIntegrable 0 a)
  have hneg : ∫ r in (0 : ℝ)..a, (a - r) * -boxExcessVar G s β P H r W₀ =
      -∫ r in (0 : ℝ)..a, (a - r) * boxExcessVar G s β P H r W₀ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    change (a - r) * -boxExcessVar G s β P H r W₀ = -((a - r) * boxExcessVar G s β P H r W₀)
    ring
  rw [hneg] at hT
  simp only [cgf_zero, sub_self, zero_add, sub_zero] at hT hFTC
  rw [intervalIntegral.integral_sub (hcc.intervalIntegrable 0 a) intervalIntegrable_const,
    hFTC, intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- **The split of the logarithmic moment at a reference outside field.** The conditional
logarithmic moment at the outside field `W` less the logarithmic moment of the torus is `a`
times the conditional mean less the mean, less the integral of the Casimir function at `W₀`
less its value at zero, plus the integral of `(a - r)` times the tilted conditional variance
at `W` less the one at `W₀`. -/
theorem condLogMoment_sub_boxLogMoment_split {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) (W W₀ : Link4D N → G) :
    condLogMoment G s β P H a W - boxLogMoment G s β H a =
      a * (regionCondExpect G s β P H W - ymExpect4D G s β N H) -
        (∫ r in (0 : ℝ)..a, (casimir G s β P H W₀ r - casimir G s β P H W₀ 0)) +
        ∫ r in (0 : ℝ)..a,
          (a - r) * (condTiltVar G s β P H r W - condTiltVar G s β P H r W₀) := by
  have hint : ∫ r in (0 : ℝ)..a, (a - r) * boxExcessVar G s β P H r W =
      (∫ r in (0 : ℝ)..a, (a - r) * boxExcessVar G s β P H r W₀) +
        ∫ r in (0 : ℝ)..a,
          (a - r) * (condTiltVar G s β P H r W - condTiltVar G s β P H r W₀) := by
    have c1 : Continuous fun r : ℝ ↦ (a - r) * boxExcessVar G s β P H r W₀ :=
      (continuous_const.sub continuous_id).mul (continuous_boxExcessVar hs β P hH W₀)
    have c2 : Continuous fun r : ℝ ↦
        (a - r) * (condTiltVar G s β P H r W - condTiltVar G s β P H r W₀) :=
      (continuous_const.sub continuous_id).mul
        ((continuous_condTiltVar hs β P hH W).sub (continuous_condTiltVar hs β P hH W₀))
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable 0 a)
      (c2.intervalIntegrable 0 a)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    change (a - r) * boxExcessVar G s β P H r W =
      (a - r) * boxExcessVar G s β P H r W₀ +
        (a - r) * (condTiltVar G s β P H r W - condTiltVar G s β P H r W₀)
    rw [boxExcessVar_split G s β P H r W W₀]
    ring
  rw [condLogMoment_sub_boxLogMoment_eq hs β P hH a W, integral_casimir_sub hs β P hH W₀ a,
    hint]
  ring

/-- **The transfer for one box.** If the excess conditional variance of the box at the one
outside field `W₀` is at least `-γ` for the tilts `|r| ≤ σ`, and on the event `E` the tilted
conditional variance at `W` is at least the one at `W₀` less `δ`, the exponential moment on `E`
of `σ` times the size of the conditional mean less the mean is at most
`2 * exp ((γ + δ) * σ ^ 2 / 2)`. -/
theorem ymExpect4D_indicator_exp_abs_condMean_sub_mean_le_of_split {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    {H : (Link4D N → G) → ℝ} (hH : Continuous H) (E : Set (Link4D N → G))
    (W₀ : Link4D N → G) {σ γ δ : ℝ} (hσ : 0 ≤ σ)
    (h0 : ∀ r, |r| ≤ σ → -γ ≤ boxExcessVar G s β P H r W₀)
    (hV : ∀ W ∈ E, ∀ r, |r| ≤ σ →
      condTiltVar G s β P H r W₀ - δ ≤ condTiltVar G s β P H r W) :
    ymExpect4D G s β N (E.indicator fun W ↦
      Real.exp (σ * |regionCondExpect G s β P H W - ymExpect4D G s β N H|)) ≤
        2 * Real.exp ((γ + δ) * σ ^ 2 / 2) :=
  ymExpect4D_indicator_exp_abs_condMean_sub_mean_le hs β P hH E hσ fun W hW r hr ↦ by
    rw [boxExcessVar_split G s β P H r W W₀]
    linarith [h0 r hr, hV W hW r hr]

end OneBox

/-! ## Section 3. The copy of a function at a tile -/

section Tile

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- **The transfer for the copy of `H` at a tile.** The statement of root 2298 for one box,
from the excess conditional variance at the one outside field `W₀` and the comparison of the
tilted conditional variances on the event. -/
theorem ymExpect4D_indicator_exp_abs_centredCondMean_le_of_split (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (t : ∀ κ, ZMod (m κ))
    {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (E : Set (Link4D N → G)) (W₀ : Link4D N → G) {σ γ δ : ℝ} (hσ : 0 ≤ σ)
    (h0 : ∀ r, |r| ≤ σ → -γ ≤ excessCondVar G s β P m L t H r W₀)
    (hV : ∀ W ∈ E, ∀ r, |r| ≤ σ →
      condTiltVar G s β P (fun V ↦ H (tilePull L t V)) r W₀ - δ ≤
        condTiltVar G s β P (fun V ↦ H (tilePull L t V)) r W) :
    ymExpect4D G s β N
      (E.indicator fun W ↦ Real.exp (σ * |centredCondMean G s β P L t H W|)) ≤
        2 * Real.exp ((γ + δ) * σ ^ 2 / 2) :=
  ymExpect4D_indicator_exp_abs_centredCondMean_le hN hm hs hs_conj hs_inv β P t hH hH_loc E hσ
    fun W hW r hr ↦ by
      rw [excessCondVar_split G s β P m L t H r W W₀]
      linarith [h0 r hr, hV W hW r hr]

end Tile

/-! ## Section 4. The moment clause along the two-loop schedule -/

section Schedule

/-- **The moment clause from the split.** Along the two-loop schedule, with
`σ = 32 * (c_R * C_ann₀)⁻¹` and a reference outside field `W₀ m` at each rung: if for all large
`m`, at every radius `R` of the window and every ball of the radii `R, …, 2 R - 1` about `0`,
the excess conditional variance of the sum of the cell field over the core box at the field
`W₀ m` is at least `-C_c` for every tilt `|r| ≤ σ`, and on the spanning event the tilted
conditional variance at `W` is at least the one at `W₀ m` less `C_d`, and the exponential moment
on the event of `σ` times the size of the interior oscillation is at most `D`, then for all
large `m` the moment clause of the Layer-2A bundle holds with the constant
`exp ((C_c + C_d) * σ ^ 2 / 2) + D / 2`. -/
theorem momentClause_of_split
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann₀ δ_uv ε₀ C_c C_d D : ℝ} (hℓ : 0 < ℓ_conf) (hC₀ : 0 < C_ann₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ)
    (W₀ : ∀ m : ℕ, Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)
    (h0 : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ j < R, ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        -C_c ≤ boxExcessVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r (W₀ m))
    (hV : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R, ∀ j < R,
      ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        condTiltVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r (W₀ m) - C_d ≤
        condTiltVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r W)
    (hosc : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (32 * (F_sc.c_R * C_ann₀)⁻¹ *
            |coreOsc F_sc.wilsonPlaq (β_sc m) R (plaqCubeCellField F_sc.wilsonPlaq)
              (coreBox (twoLoopTorusSide M₁ K m) R) 0 U|))) ≤ D) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤
        Real.exp ((C_c + C_d) * (32 * (F_sc.c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2 := by
  refine momentClause_of_boxExcessVar F_sc hℓ hC₀ hK β_sc (C_v := C_c + C_d) ?_ hosc
  filter_upwards [h0, hV] with m h1 h2 R hR hw W hW j hj r hr
  rw [boxExcessVar_split G_sc F_sc.wilsonPlaq (β_sc m)
    (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
    (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
    r W (W₀ m)]
  linarith [h1 R hR hw j hj r hr, h2 R hR hw W hW j hj r hr]

end Schedule

end
end Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
