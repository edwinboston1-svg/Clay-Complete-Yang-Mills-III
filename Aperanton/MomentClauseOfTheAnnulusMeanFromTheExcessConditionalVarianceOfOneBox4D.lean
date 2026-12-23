/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# The moment clause of the annulus mean from the excess conditional variance of one box

Namespace
`Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's expectation `ymExpect4D`, the conditional expectation `regionCondExpect` given the links
outside a set `P` (root 661), the centred annulus mean `annulusCondCentred` (root 552), the
tilted variances `condTiltVar` and `torusTiltVar` (root 2298), the cell field
`plaqCubeCellField`, the event `spanningCutSetGoodEvent4D`, and the Layer-2A bundle
`CoverSpanningCutSetLayer2AHyp` (root 626).

## What it proves

1. `boxLogMoment`: the logarithm of the mean of `exp (a H)`. `boxExcessVar`: THE EXCESS
   CONDITIONAL VARIANCE OF ONE BOX, the variance of `H` under the conditional law given the links
   outside `P`, tilted by `a H`, less its variance under Wilson's law on the torus tilted by
   `a H`. `ymExpect4D_exp_condLogMoment_sub_boxLogMoment`: the mean of the exponential of the
   conditional logarithmic moment less `boxLogMoment` is `1`.
2. `ymExpect4D_indicator_exp_abs_condMean_sub_mean_le`: ONE BOX, EVERY SET OF LINKS, EVERY TORUS.
   For every compact group, every continuous `s`, every real coupling, every set `P` of links and
   every continuous `H`: if `-C ≤ boxExcessVar r W` for `|r| ≤ σ` on an event `E`, then

       ymExpect4D (1_E * exp (σ |regionCondExpect P H - ymExpect4D H|)) ≤ 2 exp (C σ ^ 2 / 2).

3. `card_mul_annulusCondCentred`: THE DECOMPOSITION. For a finite set `Y` of sites the number of
   the sites times the annulus mean at `z` is the mean over the radii `R, …, 2 R - 1` of the
   conditional mean of `coreSum`, the sum of the field over `Y`, less its mean, plus `coreOsc`, THE
   INTERIOR OSCILLATION: the mean over the radii of the sum over `y ∈ Y` of the conditional mean
   of the field at `z` less that of the field at `y`.
4. `ymExpect4D_indicator_exp_annulusCondCentred_le`: if `2 lam ≤ σ card Y`, `-C ≤ boxExcessVar` on
   a measurable event `E` for the balls of the radii `R, …, 2 R - 1` and `|r| ≤ σ`, and the mean of
   `1_E * exp (σ |coreOsc|)` is at most `D`, then the mean of
   `1_E * exp (lam |annulusCondCentred|)` is at most `exp (C σ ^ 2 / 2) + D / 2`.
5. `momentClause_of_boxExcessVar`: THE MOMENT CLAUSE. Along the two-loop schedule with a divergent
   number of doublings, with `Y` the box `coreBox` of the sites with the coordinates
   `0, …, R / 2` and `σ = 32 (c_R C_ann₀)⁻¹`: if on the spanning event, for all large `m` and all
   radii of the window, the excess conditional variance of the cell field summed over the box is
   at least `-C_v` for `|r| ≤ σ`, and the exponential moment of `σ |coreOsc|` is at most `D`, then
   the first conjunct of `CoverSpanningCutSetLayer2AHyp` holds with the constant
   `exp (C_v σ ^ 2 / 2) + D / 2`.
6. `CoverExcessVarianceLayer2AHyp`: the Layer-2A bundle with these two statements in the place of
   its first conjunct; `coverSpanningCutSetLayer2AHyp_of_excessVariance`: it gives
   `CoverSpanningCutSetLayer2AHyp`.

## The row

The exponent of the moment clause is `(c_R C_ann₀)⁻¹ R ^ 4` times the annulus mean of one cell;
through the box of about `R ^ 4 / 16` cells it is a tilt of the fixed strength
`32 (c_R C_ann₀)⁻¹` of the sum over the box. Roots 965, 966, 2275, 2276, 2286, 2289 and 2290 work on
the same clause through the block ladder. For one box the calibration by `boxLogMoment` asks for
no tiles, no parity of the sides and no reflection; the calibration by all tiles (root 2298) is
the form for several boxes.

## The constants

For a constant field the excess conditional variance and the oscillation are `0`, so `C_v = 0` and
`D` is the weight of the event, at most `1`: the bound reads at most `3 / 2` and the mean is at
most `1`. The conditional variance is not negative (`condTiltVar_nonneg`, root 2298), so the first
hypothesis holds at every radius at which the tilted variance on the torus is at most `C_v`.

## The controls

With `boxExcessVar r W ≤ C` in the place of `-C ≤ boxExcessVar r W` statement 2 fails: for a
function with the values `μ` and `-μ`, each with the weight one half, that the links outside `P`
determine, the hypothesis holds with `C = 0` and the mean is `exp (σ μ)`, above `2` for
`σ μ = 1`. Without the oscillation statement 4 fails for `Y` far from `z`: the annulus mean at `z`
does not enter the first hypothesis.

## The field it works towards

The premise `h2A` of root 1594, the end theorem: its first conjunct is asked here from one lower
bound of a variance and one exponential moment of an oscillation.

## The proofs

Statement 2: the tower law, the bound of the second order `le_taylor_two_of_deriv2_le` (root 1474)
at `σ` and at `-σ`. Statement 3: linearity, and one mean at every site by the shifts. Statement 4:
the exponential of half a sum is at most half the sum of the exponentials, the exponential of the
mean over the radii is at most the mean of the exponentials, and statement 2 at each radius.
Statement 5: `R ^ 4 ≤ 16 card (coreBox)`.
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
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D

namespace Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D

noncomputable section

/-! ## Section 1. One box calibrated by its own logarithmic moment -/

section Definitions

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The logarithm of the exponential moment of `a * H`. -/
def boxLogMoment (s : G → ℝ) (β : ℝ) (H : (Link4D N → G) → ℝ) (a : ℝ) : ℝ :=
  Real.log (ymExpect4D G s β N (fun U ↦ Real.exp (a * H U)))

/-- **THE EXCESS CONDITIONAL VARIANCE OF ONE BOX**: the variance of `H` under the conditional law
    given the links outside `P`, tilted by `a * H`, less its variance under Wilson's law on the
    torus tilted by `a * H`. -/
def boxExcessVar (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) : ℝ :=
  condTiltVar G s β P H a W - torusTiltVar G s β H a

end Definitions

section OneBox

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLogMoment_eq_cgf (s : G → ℝ) (β : ℝ) (H : (Link4D N → G) → ℝ) (a : ℝ) :
    boxLogMoment G s β H a = cgf H (wilsonLaw G s β N) a := by
  unfold boxLogMoment cgf mgf
  rw [← integral_wilsonLaw]

/-- The mean of the exponential of the conditional logarithmic moment less the logarithmic moment
    is `1`, for every set `P` of links. -/
theorem ymExpect4D_exp_condLogMoment_sub_boxLogMoment {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) :
    ymExpect4D G s β N (fun U ↦
      Real.exp (condLogMoment G s β P H a U - boxLogMoment G s β H a)) = 1 := by
  have hpull := ymExpect4D_mul_regionCondExpect_eq G hs β P (H := fun _ ↦ (1 : ℝ))
    (Φ := fun V ↦ Real.exp (a * H V)) continuous_const (continuous_exp_mul hH a)
    fun _ _ _ ↦ rfl
  simp only [one_mul] at hpull
  have hpos : 0 < ymExpect4D G s β N (fun U ↦ Real.exp (a * H U)) :=
    ymExpect4D_pos_of_pos hs β (continuous_exp_mul hH a) fun _ ↦ Real.exp_pos _
  have e : (fun U : Link4D N → G ↦
      Real.exp (condLogMoment G s β P H a U - boxLogMoment G s β H a)) =
      fun U ↦ (ymExpect4D G s β N (fun U ↦ Real.exp (a * H U)))⁻¹ *
        regionCondExpect G s β P (fun V ↦ Real.exp (a * H V)) U :=
    funext fun U ↦ by
      rw [Real.exp_sub, exp_condLogMoment hs β P hH, boxLogMoment, Real.exp_log hpos,
        div_eq_inv_mul]
  rw [e, ymExpect4D_const_mul G s β N, ← hpull, inv_mul_cancel₀ hpos.ne']

/-- With the excess conditional variance of the box at least `-C` on `|r| ≤ σ`: `a` times the
    conditional mean less the mean is at most the conditional logarithmic moment less the
    logarithmic moment plus `C * a ^ 2 / 2`, for `|a| ≤ σ`. -/
theorem mul_condMean_sub_mean_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    {W : Link4D N → G} {σ C a : ℝ} (ha : |a| ≤ σ)
    (hV : ∀ r, |r| ≤ σ → -C ≤ boxExcessVar G s β P H r W) :
    a * (regionCondExpect G s β P H W - ymExpect4D G s β N H) ≤
      condLogMoment G s β P H a W - boxLogMoment G s β H a + C * a ^ 2 / 2 := by
  have h1 := isProbabilityMeasure_condLaw hs β P W
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W) :=
    hH.comp (continuous_patchLinks_left P W)
  have hd2 : ∀ r, HasDerivAt (fun a ↦ deriv (cgf H (wilsonLaw G s β N)) a -
      deriv (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) a)
      (-boxExcessVar G s β P H r W) r := by
    intro r
    refine ((hasDerivAt_deriv_cgf hH r).sub (hasDerivAt_deriv_cgf hX r)).congr_deriv ?_
    rw [boxExcessVar, condTiltVar_eq_iteratedDeriv hs β P hH,
      torusTiltVar_eq_iteratedDeriv hs β hH, neg_sub]
  have h := le_taylor_two_of_deriv2_le (g := fun a ↦ cgf H (wilsonLaw G s β N) a -
      cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W) a) (v := C)
    (fun r ↦ (hasDerivAt_cgf hH r).sub (hasDerivAt_cgf hX r)) hd2 a fun r hr ↦ by
      have hr' : |r| ≤ σ := by
        rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]
          exact h2.trans ((le_abs_self a).trans ha)
        · rw [abs_of_nonpos h2]
          exact (neg_le_neg h1).trans ((neg_le_abs a).trans ha)
      linarith [hV r hr']
  have d1 : deriv (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) 0 =
      regionCondExpect G s β P H W := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hX 0), probReal_univ, div_one,
      integral_condLaw]
  have d2 : deriv (cgf H (wilsonLaw G s β N)) 0 = ymExpect4D G s β N H := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hH 0), probReal_univ, div_one,
      integral_wilsonLaw]
  simp only [cgf_zero, d1, d2, sub_zero, zero_add] at h
  rw [condLogMoment_eq_cgf, boxLogMoment_eq_cgf]
  linarith

/-- **THE CONTINUOUS MAJORANT OF ONE BOX.** If the excess conditional variance of the box is at
    least `-C` for every tilt `|r| ≤ σ` on the event `E`, the exponential of `σ` times the size
    of the conditional mean less the mean is, on `E`, at most a continuous function whose mean is
    `2 * exp (C * σ ^ 2 / 2)`. -/
theorem exists_continuous_majorant_box {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (E : Set (Link4D N → G)) {σ C : ℝ} (hσ : 0 ≤ σ)
    (hV : ∀ W ∈ E, ∀ r, |r| ≤ σ → -C ≤ boxExcessVar G s β P H r W) :
    ∃ g : (Link4D N → G) → ℝ, Continuous g ∧ (∀ W, 0 ≤ g W) ∧
      (∀ W ∈ E, Real.exp (σ * |regionCondExpect G s β P H W - ymExpect4D G s β N H|) ≤ g W) ∧
      ymExpect4D G s β N g = 2 * Real.exp (C * σ ^ 2 / 2) := by
  have hc : ∀ a, Continuous fun W ↦
      Real.exp (condLogMoment G s β P H a W - boxLogMoment G s β H a) := fun a ↦ by
    have h := (continuous_regionCondExpect G hs β P (continuous_exp_mul hH a)).2
    exact Real.continuous_exp.comp ((h.log fun W ↦ (regionCondExpect_pos hs β P
      (continuous_exp_mul hH a) (fun _ ↦ Real.exp_pos _) W).ne').sub continuous_const)
  refine ⟨fun W ↦ Real.exp (C * σ ^ 2 / 2) *
      (Real.exp (condLogMoment G s β P H σ W - boxLogMoment G s β H σ) +
        Real.exp (condLogMoment G s β P H (-σ) W - boxLogMoment G s β H (-σ))),
    continuous_const.mul ((hc σ).add (hc (-σ))), fun W ↦ by positivity, fun W hW ↦ ?_, ?_⟩
  · have h1 := mul_condMean_sub_mean_le hs β P hH (a := σ) (abs_of_nonneg hσ).le (hV W hW)
    have h2 := mul_condMean_sub_mean_le hs β P hH (a := -σ)
      (by rw [abs_neg, abs_of_nonneg hσ]) (hV W hW)
    rw [neg_sq] at h2
    change _ ≤ Real.exp (C * σ ^ 2 / 2) * (_ + _)
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases abs_choice (regionCondExpect G s β P H W - ymExpect4D G s β N H) with h | h
    · rw [h]
      refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      linarith
    · rw [h]
      refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
      linarith
  · rw [ymExpect4D_const_mul G s β N, ymExpect4D_add G hs β N (hc σ) (hc (-σ)),
      ymExpect4D_exp_condLogMoment_sub_boxLogMoment hs β P hH,
      ymExpect4D_exp_condLogMoment_sub_boxLogMoment hs β P hH]
    ring

/-- **ONE BOX, EVERY SET OF LINKS, EVERY TORUS.** If the excess conditional variance of the box is
    at least `-C` for every tilt `|r| ≤ σ` on the event `E`, the exponential moment on `E` of `σ`
    times the size of the conditional mean less the mean is at most `2 * exp (C * σ ^ 2 / 2)`. -/
theorem ymExpect4D_indicator_exp_abs_condMean_sub_mean_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (E : Set (Link4D N → G)) {σ C : ℝ} (hσ : 0 ≤ σ)
    (hV : ∀ W ∈ E, ∀ r, |r| ≤ σ → -C ≤ boxExcessVar G s β P H r W) :
    ymExpect4D G s β N (E.indicator fun W ↦
      Real.exp (σ * |regionCondExpect G s β P H W - ymExpect4D G s β N H|)) ≤
        2 * Real.exp (C * σ ^ 2 / 2) := by
  obtain ⟨g, hg, hg0, hle, hmean⟩ := exists_continuous_majorant_box hs β P hH E hσ hV
  refine (ymExpect4D_le_of_le_continuous hs β
    (Set.indicator_nonneg fun _ _ ↦ (Real.exp_pos _).le) hg fun W ↦ ?_).trans hmean.le
  by_cases hW : W ∈ E
  · rw [Set.indicator_of_mem hW]
    exact hle W hW
  · rw [Set.indicator_of_notMem hW]
    exact hg0 W

/-- The conditional expectation of a sum of continuous functions. -/
theorem regionCondExpect_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {ι : Type*} (Y : Finset ι) {ψ : ι → (Link4D N → G) → ℝ}
    (hψ : ∀ y, Continuous (ψ y)) (W : Link4D N → G) :
    regionCondExpect G s β P (fun U ↦ ∑ y ∈ Y, ψ y U) W =
      ∑ y ∈ Y, regionCondExpect G s β P (ψ y) W := by
  have := isProbabilityMeasure_condLaw hs β P W
  rw [← integral_condLaw,
    Finset.sum_congr rfl fun y _ ↦ (integral_condLaw G s β P (ψ y) W).symm]
  exact integral_finsetSum _ fun y _ ↦
    ((hψ y).comp (continuous_patchLinks_left P W)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end OneBox

/-! ## Section 2. The annulus mean through a box of sites -/

section Annulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : ℕ} [NeZero M]

/-- The sum of a site field over a finite set of sites. -/
def coreSum {G : Type*} {M : ℕ} (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (Y : Finset (Site4D (cube4 M))) (U : Link4D (cube4 M) → G) : ℝ :=
  ∑ y ∈ Y, ψ y U

/-- **THE INTERIOR OSCILLATION**: the mean over the radii `R, …, 2 R - 1` of the sum over the sites
    `y` of `Y` of the conditional mean of `ψ z` less that of `ψ y`, given the links outside the
    ball about `z`. -/
def coreOsc (s : G → ℝ) (β : ℝ) (R : ℕ) (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (Y : Finset (Site4D (cube4 M))) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) : ℝ :=
  (1 / (R : ℝ)) * ∑ j : Fin R, ∑ y ∈ Y, (ballCondExpect G s β M (R + j.1) z (ψ z) W -
    ballCondExpect G s β M (R + j.1) z (ψ y) W)

theorem continuous_coreOsc_exp {s : G → ℝ} (hs : Continuous s) (β : ℝ) (R : ℕ)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    (Y : Finset (Site4D (cube4 M))) (z : Site4D (cube4 M)) (σ : ℝ) :
    Continuous fun W ↦ Real.exp (σ * |coreOsc s β R ψ Y z W|) := by
  have hc : ∀ (r : ℕ) (y : Site4D (cube4 M)), Continuous (ballCondExpect G s β M r z (ψ y)) :=
    fun r y ↦ (continuous_regionCondExpect G hs β (ballLinkPred M r z) (hψ y)).2
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun y _ ↦
      (hc (R + j.1) z).sub (hc (R + j.1) y))).abs)

/-- **THE DECOMPOSITION.** The number of the sites of `Y` times the annulus mean at `z` is the mean
    over the radii of the conditional mean of the sum over `Y` less its mean, plus the interior
    oscillation. -/
theorem card_mul_annulusCondCentred {s : G → ℝ} (hs : Continuous s) (β : ℝ) (R : ℕ)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : ∀ x, Continuous (ψ x))
    (hcov : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (Y : Finset (Site4D (cube4 M))) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    (Y.card : ℝ) * annulusCondCentred G s β M R ψ z W =
      (1 / (R : ℝ)) * ∑ j : Fin R,
        (regionCondExpect G s β (ballLinkPred M (R + j.1) z) (coreSum ψ Y) W -
          ymExpect4D G s β (cube4 M) (coreSum ψ Y)) + coreOsc s β R ψ Y z W := by
  have hmean : ymExpect4D G s β (cube4 M) (coreSum ψ Y) =
      Y.card * fieldMean s β (cube4 M) ψ := by
    have h := ymExpect4D_sum (N := cube4 M) hs β Y ψ fun y _ ↦ hψ y
    rw [Finset.sum_congr rfl fun y _ ↦ mean_site β hcov y, Finset.sum_const,
      nsmul_eq_mul] at h
    exact h
  have hterm : ∀ j : Fin R,
      regionCondExpect G s β (ballLinkPred M (R + j.1) z) (coreSum ψ Y) W =
        ∑ y ∈ Y, ballCondExpect G s β M (R + j.1) z (ψ y) W := fun j ↦
    regionCondExpect_sum hs β (ballLinkPred M (R + j.1) z) Y hψ W
  unfold annulusCondCentred coreOsc
  rw [mul_left_comm, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j, hmean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **THE EXPONENTIAL MOMENT OF THE ANNULUS MEAN FROM ONE VARIANCE AND ONE OSCILLATION.** Let
    `2 * lam ≤ σ * card Y`. If on the event `E`, at each of the radii `R, …, 2 R - 1`, the excess
    conditional variance of the sum over `Y` is at least `-C` for every tilt `|r| ≤ σ`, and the
    exponential moment on `E` of `σ` times the size of the interior oscillation is at most `D`,
    then the exponential moment on `E` of `lam` times the size of the annulus mean is at most
    `exp (C * σ ^ 2 / 2) + D / 2`. -/
theorem ymExpect4D_indicator_exp_annulusCondCentred_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {R : ℕ} (hR : 1 ≤ R) {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ∀ x, Continuous (ψ x))
    (hcov : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (Y : Finset (Site4D (cube4 M))) (z : Site4D (cube4 M)) {E : Set (Link4D (cube4 M) → G)}
    (hE : MeasurableSet E) {lam σ C D : ℝ} (hσ0 : 0 ≤ σ) (hσ : 2 * lam ≤ σ * Y.card)
    (hV : ∀ W ∈ E, ∀ j < R, ∀ r, |r| ≤ σ →
      -C ≤ boxExcessVar G s β (ballLinkPred M (R + j) z) (coreSum ψ Y) r W)
    (hosc : ymExpect4D G s β (cube4 M)
      (E.indicator fun W ↦ Real.exp (σ * |coreOsc s β R ψ Y z W|)) ≤ D) :
    ymExpect4D G s β (cube4 M)
      (E.indicator fun W ↦ Real.exp (lam * |annulusCondCentred G s β M R ψ z W|)) ≤
        Real.exp (C * σ ^ 2 / 2) + D / 2 := by
  have hcore : Continuous (coreSum ψ Y) := continuous_finsetSum _ fun y _ ↦ hψ y
  have hbox := fun j : Fin R ↦ exists_continuous_majorant_box hs β
    (ballLinkPred M (R + j.1) z) hcore E hσ0 fun W hW ↦ hV W hW j.1 j.2
  choose g hg hg0 hgle hgmean using hbox
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hR1 : (0 : ℝ) ≤ 1 / R := (one_div_pos.mpr hR').le
  have hpt : ∀ W ∈ E, Real.exp (lam * |annulusCondCentred G s β M R ψ z W|) ≤
      1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, g j W) +
        1 / 2 * Real.exp (σ * |coreOsc s β R ψ Y z W|) := by
    intro W hW
    have hid := card_mul_annulusCondCentred hs β R hψ hcov Y z W
    set A := annulusCondCentred G s β M R ψ z W
    set o := coreOsc s β R ψ Y z W
    set x : Fin R → ℝ := fun j ↦
      regionCondExpect G s β (ballLinkPred M (R + j.1) z) (coreSum ψ Y) W -
        ymExpect4D G s β (cube4 M) (coreSum ψ Y)
    have h2 : (Y.card : ℝ) * |A| ≤ 1 / (R : ℝ) * ∑ j : Fin R, |x j| + |o| := by
      have h : |(Y.card : ℝ) * A| = (Y.card : ℝ) * |A| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [← h, hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg hR1]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hR1
    have h3 := mul_le_mul_of_nonneg_right hσ (abs_nonneg A)
    have h4 := mul_le_mul_of_nonneg_left h2 hσ0
    have h1 : lam * |A| ≤ 1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, σ * |x j|) +
        1 / 2 * (σ * |o|) := by
      rw [← Finset.mul_sum]
      linarith
    have h5 : Real.exp (1 / (R : ℝ) * ∑ j : Fin R, σ * |x j|) ≤
        1 / (R : ℝ) * ∑ j : Fin R, Real.exp (σ * |x j|) := by
      have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin R ↦ 1 / (R : ℝ))
        (p := fun j ↦ σ * |x j|) (fun _ _ ↦ hR1)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hR'.ne']) fun _ _ ↦ Set.mem_univ _
      simp only [smul_eq_mul] at h
      rw [Finset.mul_sum, Finset.mul_sum]
      exact h
    have h6 := convexOn_exp.2 (Set.mem_univ (1 / (R : ℝ) * ∑ j : Fin R, σ * |x j|))
      (Set.mem_univ (σ * |o|)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h6
    have h7 : 1 / (R : ℝ) * ∑ j : Fin R, Real.exp (σ * |x j|) ≤
        1 / (R : ℝ) * ∑ j : Fin R, g j W :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hgle j W hW) hR1
    linarith [Real.exp_le_exp.mpr h1]
  have hν := isProbabilityMeasure_wilsonLaw (N := cube4 M) hs β
  have hint : ∀ j, Integrable (g j) (wilsonLaw G s β (cube4 M)) := fun j ↦
    (hg j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintS : Integrable (fun W ↦ ∑ j : Fin R, g j W) (wilsonLaw G s β (cube4 M)) :=
    integrable_finsetSum _ fun j _ ↦ hint j
  have hintO : Integrable (E.indicator fun W ↦ Real.exp (σ * |coreOsc s β R ψ Y z W|))
      (wilsonLaw G s β (cube4 M)) :=
    ((continuous_coreOsc_exp hs β R hψ Y z σ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hE
  rw [← integral_wilsonLaw] at hosc ⊢
  calc ∫ W, E.indicator (fun W ↦ Real.exp (lam * |annulusCondCentred G s β M R ψ z W|)) W
          ∂(wilsonLaw G s β (cube4 M))
      ≤ ∫ W, (1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, g j W) + 1 / 2 *
          E.indicator (fun W ↦ Real.exp (σ * |coreOsc s β R ψ Y z W|)) W)
          ∂(wilsonLaw G s β (cube4 M)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun W ↦
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) W)
          (((hintS.const_mul _).const_mul _).add (hintO.const_mul _))
          (Eventually.of_forall fun W ↦ ?_)
        by_cases hW : W ∈ E
        · simp only [Set.indicator_of_mem hW]
          exact hpt W hW
        · simp only [Set.indicator_of_notMem hW, mul_zero, add_zero]
          exact mul_nonneg (by norm_num)
            (mul_nonneg hR1 (Finset.sum_nonneg fun j _ ↦ hg0 j W))
    _ = 1 / 2 * (1 / (R : ℝ) * ∑ j : Fin R, ∫ W, g j W ∂(wilsonLaw G s β (cube4 M))) +
          1 / 2 * ∫ W, E.indicator (fun W ↦ Real.exp (σ * |coreOsc s β R ψ Y z W|)) W
            ∂(wilsonLaw G s β (cube4 M)) := by
        rw [integral_add ((hintS.const_mul _).const_mul _) (hintO.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hint j]
    _ ≤ Real.exp (C * σ ^ 2 / 2) + D / 2 := by
        have h : ∀ j, ∫ W, g j W ∂(wilsonLaw G s β (cube4 M)) =
            2 * Real.exp (C * σ ^ 2 / 2) := fun j ↦ by rw [integral_wilsonLaw, hgmean]
        have h' : 1 / (R : ℝ) * (R * (2 * Real.exp (C * σ ^ 2 / 2))) =
            2 * Real.exp (C * σ ^ 2 / 2) := by
          rw [← mul_assoc, one_div_mul_cancel hR'.ne', one_mul]
        rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, h']
        linarith

end Annulus

/-! ## Section 3. The moment clause along the two-loop schedule -/

section Schedule

/-- The box of the sites with the coordinates `0, …, R / 2`. -/
def coreBox (M R : ℕ) : Finset (Site4D (cube4 M)) :=
  Finset.univ.image fun (k : Fin 4 → Fin (R / 2 + 1)) (μ : Fin 4) ↦
    ((k μ : ℕ) : ZMod (cube4 M μ))

theorem card_coreBox {M R : ℕ} (hRM : R / 2 < M) : (coreBox M R).card = (R / 2 + 1) ^ 4 := by
  unfold coreBox
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  intro k l h
  funext μ
  have h1 : ((k μ : ℕ) : ZMod M) = ((l μ : ℕ) : ZMod M) := congrFun h μ
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  have hk := (k μ).2
  have hl := (l μ).2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext h2

/-- The box holds at least `R ^ 4 / 16` sites. -/
theorem pow_four_le_card_coreBox {M R : ℕ} (hRM : R / 2 < M) :
    (R : ℝ) ^ 4 ≤ 16 * ((coreBox M R).card : ℝ) := by
  have h : R ≤ 2 * (R / 2 + 1) := by omega
  have h' : (R : ℝ) ≤ 2 * ((R / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [card_coreBox hRM, Nat.cast_pow]
  calc (R : ℝ) ^ 4 ≤ (2 * ((R / 2 + 1 : ℕ) : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h' 4
    _ = 16 * ((R / 2 + 1 : ℕ) : ℝ) ^ 4 := by ring

/-- Along the schedule the half of every radius of the window is below the side of the torus. -/
theorem eventually_window_lt_side {ℓ_conf δ_uv : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      R / 2 < twoLoopTorusSide M₁ K m := by
  have hpow : Tendsto (fun m ↦ (2 : ℝ) ^ K m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hK
  filter_upwards [hpow.eventually_ge_atTop (δ_uv / 16 / ℓ_conf)] with m hm R hR
  have hb : 0 < dyadicConfBase M₁ m := dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) m
  have hb' : (0 : ℝ) < dyadicConfBase M₁ m := Nat.cast_pos.mpr hb
  have h1 : (R : ℝ) ≤ 2 ^ K m * dyadicConfBase M₁ m := by
    unfold twoLoopSpacing at hR
    rw [← mul_div_assoc, div_le_iff₀ hb'] at hR
    rw [div_le_iff₀ hℓ] at hm
    have h2 := mul_le_mul_of_nonneg_right hm hb'.le
    refine le_of_mul_le_mul_right ?_ hℓ
    linarith
  have h2 : R ≤ 2 ^ K m * dyadicConfBase M₁ m := by exact_mod_cast h1
  have h3 : 0 < 2 ^ K m * dyadicConfBase M₁ m := Nat.mul_pos (Nat.two_pow_pos _) hb
  unfold twoLoopTorusSide
  omega

/-- **THE MOMENT CLAUSE FROM THE EXCESS CONDITIONAL VARIANCE OF ONE BOX.** Along the two-loop
    schedule, with `σ = 32 * (c_R * C_ann₀)⁻¹`: if for all large `m`, at every radius `R` of the
    window and on the spanning event, the excess conditional variance of the sum of the cell field
    over the sites with the coordinates `0, …, R / 2` is at least `-C_v` for every tilt `|r| ≤ σ`,
    given the links outside each of the balls of the radii `R, …, 2 R - 1` about `0`, and the
    exponential moment on the event of `σ` times the size of the interior oscillation is at most
    `D`, then for all large `m` the moment clause of the Layer-2A bundle holds with the constant
    `exp (C_v * σ ^ 2 / 2) + D / 2`. -/
theorem momentClause_of_boxExcessVar
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_ann₀ δ_uv ε₀ C_v D : ℝ} (hℓ : 0 < ℓ_conf) (hC₀ : 0 < C_ann₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ)
    (hV : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R, ∀ j < R,
      ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        -C_v ≤ boxExcessVar G_sc F_sc.wilsonPlaq (β_sc m)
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
        Real.exp (C_v * (32 * (F_sc.c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2 := by
  have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hc : 0 < (F_sc.c_R * C_ann₀)⁻¹ := inv_pos.mpr (mul_pos F_sc.hc_R_pos hC₀)
  filter_upwards [hV, hosc, eventually_window_lt_side (δ_uv := δ_uv) hℓ (M₁ := M₁) hK] with
    m h1 h2 h3 R hR hw
  refine ymExpect4D_indicator_exp_annulusCondCentred_le hs (β_sc m) hR
    (fun x ↦ continuous_plaqCubeCellField hs x)
    (fun x v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x v U)
    (coreBox (twoLoopTorusSide M₁ K m) R) 0
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
    (mul_nonneg (by norm_num) hc.le) ?_
    (h1 R hR hw) (h2 R hR hw)
  have h := mul_le_mul_of_nonneg_left (pow_four_le_card_coreBox (h3 R hw)) hc.le
  linarith

end Schedule

/-! ## Section 4. The Layer-2A bundle with the two statements in the place of the moment clause -/

section Bundle

/-- The Layer-2A bundle `CoverSpanningCutSetLayer2AHyp` with two statements in the place of its
    moment clause: the lower bound `-C_v` of the excess conditional variance of the box of the
    sites with the coordinates `0, …, R / 2` on the spanning event, for the tilts
    `|r| ≤ 32 * (c_R * C_ann₀)⁻¹`, and the bound `D` of the exponential moment of the interior
    oscillation. The three other conjuncts are those of `CoverSpanningCutSetLayer2AHyp`. -/
def CoverExcessVarianceLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ C_v D δ_uv ε₀ : ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R, ∀ j < R,
      ∀ r, |r| ≤ 32 * (F_sc.c_R * C_ann₀)⁻¹ →
        -C_v ≤ boxExcessVar G_sc F_sc.wilsonPlaq (β_sc m)
          (ballLinkPred (twoLoopTorusSide M₁ K m) (R + j) 0)
          (coreSum (plaqCubeCellField F_sc.wilsonPlaq) (coreBox (twoLoopTorusSide M₁ K m) R))
          r W) ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (32 * (F_sc.c_R * C_ann₀)⁻¹ *
            |coreOsc F_sc.wilsonPlaq (β_sc m) R (plaqCubeCellField F_sc.wilsonPlaq)
              (coreBox (twoLoopTorusSide M₁ K m) R) 0 U|))) ≤ D) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- **THE LAYER-2A BUNDLE FROM THE EXCESS CONDITIONAL VARIANCE.** Along every schedule of couplings
    and every divergent number of doublings, the bundle with the two statements gives
    `CoverSpanningCutSetLayer2AHyp`, with the moment constant
    `max 1 (exp (C_v * (32 * (c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2)`. -/
theorem coverSpanningCutSetLayer2AHyp_of_excessVariance
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (β_sc : ℕ → ℝ)
    (h : CoverExcessVarianceLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, C_v, D, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, huv_pos, huv_le1, hε₀, hδ4, hV, hosc,
    hmid, hcoarse, hUrs⟩ := h
  have hmgf := momentClause_of_boxExcessVar F_sc hℓ (lt_of_lt_of_le one_pos hC₀) hK β_sc hV hosc
  refine ⟨C_ann₀, max 1 (Real.exp (C_v * (32 * (F_sc.c_R * C_ann₀)⁻¹) ^ 2 / 2) + D / 2), δ_uv,
    ε₀, aSeq, s₁, T₀, δ4, hC₀, le_max_left _ _, huv_pos, huv_le1, hε₀, hδ4, ?_, hmid, hcoarse,
    hUrs⟩
  filter_upwards [hmgf] with m hm R hR hw
  exact (hm R hR hw).trans (le_max_right _ _)

end Bundle

end

end Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
