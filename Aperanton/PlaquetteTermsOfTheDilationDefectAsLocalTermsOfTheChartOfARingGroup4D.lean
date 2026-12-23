/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
import Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
import Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

/-!
# The plaquette terms of the dilation defect as local terms of the chart of a ring group

Namespace
`Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The dilation defect of a plaquette term of the chart field, `plaqDefectTerm`, and the centred
dilation defect of the regional chart potential at a frame as a sum of local terms (root
2141); the plaquette term as the real part of the trace of a word (root 2090); the change of
the dilation defect of a term along a line (root 2078); the letters of links and their gauge
`linkGauge` (root 2109); `LipOnBox` and `ShellTerms` (root 2164); `ReadsShells` (root 2160);
`regionalTerm_congr_of_slices` (root 2158); the counts of the plaquettes by the distance of
their blocks (root 2019).

## What it proves

1. `lipOnBox_of_line_bound`, `lipOnBox_embed_of_line_bound`: A BOUND OF THE CHANGE ALONG A LINE
   GIVES A LIPSCHITZ CONSTANT ON THE BOX. If `|T (x + u) - T x| ≤ 2 Bd / ρ` whenever `x` and
   `x + u` lie in the box of the radius `r`, `|u j| ≤ s`, `ρ ≥ 2` and `ρ s ≤ 4 r`, then `T` is
   `Bd / (2 r)`-Lipschitz on the box in the Euclidean distance; the same for a function of the
   chart of the whole lattice read on the regional chart. `LipOnBox.const_mul`.
2. `re_fderiv_zero_congr`: THE LINEAR PART OF A TERM READS WHAT THE TERM READS. For `W`
   differentiable at the centre of a complex chart and two real chart vectors `y`, `y'` with
   `Re W (t y) = Re W (t y')` for the real `t` near zero, the real parts of the derivative of
   `W` at the centre along `y` and along `y'` are equal.
3. `coordBlockSlice_smul`, `blockFibreEuclField_congr_of_slice`,
   `blockFibreGroupField_congr_of_slice`: the chart field at a link reads the slice of the
   link alone.
4. `norm_linkWordTrace_le`, `abs_re_chartDefect_linkWord_sub_le`,
   `continuous_re_chartDefect_ofReal`: for a word of letters of links, with the gauge of the
   links at most `1 / 2`, the trace is at most `traceNorm d (2 ^ length ‖1‖)`, a number that
   holds no background; the real part of its dilation defect changes from `x` to `x + u` by at
   most `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ` for `R (sqrt m r + ρ sqrt m s) ≤ 1 / 2`, and is
   continuous at the real chart vectors.
5. `OnPlaquette`, `plaqDefectTerm_eq_re_chartDefect`, `plaqDefectTerm_congr_of_slices`,
   `plaqDefectTerm_zero`: the dilation defect of a plaquette term is the real part of the
   dilation defect of the trace of its word, reads the slices of the four links of the
   plaquette alone, and is zero at the centre of the chart.
6. `plaqShell`, `ringPlaquettes`, `readsShells_plaqDefectTerm`,
   `plaqDefectTerm_embed_eq_zero`, `sum_plaqDefectTerm_embed_eq`,
   `card_ringPlaquettes_shell_le`: on a punctured ring group the term of a plaquette reads
   the three shells from `plaqShell` on; the plaquettes with no link in the ring group have
   the term zero, so the sum over all the plaquettes of the lattice is the sum over
   `ringPlaquettes`; at most `96 (2 r_in + 3) ^ 4 (k + 1) ^ 4` of them have the shell `k`.
7. `continuous_plaqDefectTerm_embed`, `lipOnBox_plaqDefectTerm_embed`, `shellTerms_plaqDefect`:
   THE PLAQUETTE TERMS OF THE DEFECT ARE A FAMILY OF LOCAL TERMS. For every coefficient `c`
   the functions `x ↦ c plaqDefectTerm p μ (embed x)` over `ringPlaquettes` are `ShellTerms`
   with the window `2`, and for `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `R (5 sqrt m r) ≤ 1 / 2` each
   `plaqDefectTerm p μ (embed x)` is Lipschitz on the box of the radius `r` with the constant
   `(μ - 1) (2 (traceNorm d (2 ^ 4 ‖1‖)) μ₀ ^ 2 / R ^ 3) / (2 r)`.

## The constant at the values its hypotheses force

With `R = 1 / (10 sqrt m r)` (the largest that `R (5 sqrt m r) ≤ 1 / 2` admits) the Lipschitz
constant of one plaquette term is `(μ - 1) 16 traceNorm d ‖1‖ μ₀ ^ 2 (10 sqrt m) ^ 3 r ^ 2`;
with the coefficient `κ` of the plaquette terms in the defect of root 2141 and the box
`r = R_b / sqrt (μ ^ 2 κ)` it is at most `(μ - 1)` times a number of the group times
`μ₀ ^ 2 R_b ^ 2`, with no `κ` in it. The hypothesis `4 μ₀ ≤ R` is `r ≤ 1 / (40 μ₀ sqrt m)`.

## The fields it works towards

The local terms `g p` of `LocalStepData` (root 2164) for the dilation defect of the regional
chart potential at a frame, whose plaquette part is minus `κ` times the sum of the terms of
this module; through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1, 2: every dimension. 3 to 7: compact connected simple Lie groups in their carrier, every
background with values in the matrix range, all pairs of lattices of a block step; 6 and 7
punctured ring groups of every number of shells.
-/

set_option autoImplicit false

namespace Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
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
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D

/-! ## Section 1. A bound of the change along a line gives a Lipschitz constant -/

/-- **A bound of the change along a line gives a Lipschitz constant on the box.** If the
    change of `T` from `x` to `x + u` is at most `2 Bd / ρ` whenever `x` and `x + u` lie in
    the box of the radius `r`, the step has coordinates at most `s`, `ρ ≥ 2` and `ρ s ≤ 4 r`,
    then `T` is `Bd / (2 r)`-Lipschitz on the box in the Euclidean distance. -/
theorem lipOnBox_of_line_bound {D : ℕ} {r Bd : ℝ} (hr : 0 < r) (hBd : 0 ≤ Bd)
    {T : (Fin D → ℝ) → ℝ}
    (hline : ∀ ρ s : ℝ, 2 ≤ ρ → 0 ≤ s → ρ * s ≤ 4 * r → ∀ x u : Fin D → ℝ,
      (∀ j, |x j| ≤ r) → (∀ j, |u j| ≤ s) → (∀ j, |(x + u) j| ≤ r) →
      |T (x + u) - T x| ≤ 2 * Bd / ρ) :
    LipOnBox D r T (Bd / (2 * r)) := by
  intro x x' hx hx'
  have hxa : ∀ j, |x j| ≤ r := fun j ↦ abs_le.mpr (hx j)
  have hxa' : ∀ j, |x' j| ≤ r := fun j ↦ abs_le.mpr (hx' j)
  have hS0 : 0 ≤ Real.sqrt (∑ i, (x i - x' i) ^ 2) := Real.sqrt_nonneg _
  have hu : ∀ j, |x j - x' j| ≤ Real.sqrt (∑ i, (x i - x' i) ^ 2) := fun j ↦
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun i ↦ (x i - x' i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hr0 : r ≠ 0 := hr.ne'
  have hc0 : 0 ≤ Bd / (2 * r) := div_nonneg hBd (by linarith)
  rcases hS0.eq_or_lt with h0 | hpos
  · have hxx : x = x' := by
      funext j
      have h1 := hu j
      rw [← h0] at h1
      have h2 : |x j - x' j| = 0 := le_antisymm h1 (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h2)
    rw [hxx, sub_self, abs_zero]
    exact mul_nonneg hc0 (Real.sqrt_nonneg _)
  · have hs₁pos : 0 < min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) :=
      lt_min hpos (by linarith)
    have hs₁0 : min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) ≠ 0 := hs₁pos.ne'
    have hu₁ : ∀ j, |(x - x') j| ≤ min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) :=
      fun j ↦ le_min (hu j) (by
        have h1 : |x j - x' j| ≤ |x j| + |x' j| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        change |x j - x' j| ≤ 2 * r
        linarith [hxa j, hxa' j])
    have hρ : 2 ≤ 4 * r / min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) := by
      rw [le_div_iff₀ hs₁pos]
      have h1 : min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) ≤ 2 * r := min_le_right _ _
      linarith
    have hρs : 4 * r / min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) *
        min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) ≤ 4 * r :=
      (div_mul_cancel₀ _ hs₁0).le
    have e : x' + (x - x') = x := by
      funext j
      simp
    have key := hline _ _ hρ hs₁pos.le hρs x' (x - x') hxa' hu₁
      (fun j ↦ by rw [e]; exact hxa j)
    rw [e] at key
    refine key.trans ?_
    have e2 : 2 * Bd / (4 * r / min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r)) =
        Bd / (2 * r) * min (Real.sqrt (∑ i, (x i - x' i) ^ 2)) (2 * r) := by
      field_simp
      ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc0

/-- A multiple of a function that is Lipschitz on a box. -/
theorem LipOnBox.const_mul {D : ℕ} {r Lc : ℝ} {f : (Fin D → ℝ) → ℝ} (h : LipOnBox D r f Lc)
    (c : ℝ) : LipOnBox D r (fun x ↦ c * f x) (|c| * Lc) := by
  intro x x' hx hx'
  have e : c * f x - c * f x' = c * (f x - f x') := by ring
  change |c * f x - c * f x'| ≤ _
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x x' hx hx') (abs_nonneg c)

/-! ## Section 2. The linear part of a term reads what the term reads -/

/-- **The linear part of a term reads what the term reads.** For `W` differentiable at the
    centre of a complex chart and two real chart vectors `y`, `y'` such that the real parts of
    `W` at `t y` and at `t y'` are equal for the real `t` near zero: the real parts of the
    derivative of `W` at the centre along `y` and along `y'` are equal. -/
theorem re_fderiv_zero_congr {D : ℕ} {W : (Fin D → ℂ) → ℂ} (hW : DifferentiableAt ℂ W 0)
    (y y' : Fin D → ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (W (fun i ↦ (((t • y) i : ℝ) : ℂ))).re =
      (W (fun i ↦ (((t • y') i : ℝ) : ℂ))).re) :
    (fderiv ℂ W 0 (fun i ↦ (y i : ℂ))).re = (fderiv ℂ W 0 (fun i ↦ (y' i : ℂ))).re := by
  have key : ∀ v : Fin D → ℝ,
      HasDerivAt (fun t : ℝ ↦ (W (fun i ↦ (((t • v) i : ℝ) : ℂ))).re)
        (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))).re 0 := by
    intro v
    have h1 : HasDerivAt (fun z : ℂ ↦ z • (fun i ↦ (v i : ℂ) : Fin D → ℂ))
        (fun i ↦ (v i : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun i ↦ (v i : ℂ) : Fin D → ℂ)
    have h2 : HasFDerivAt W (fderiv ℂ W 0) ((0 : ℂ) • (fun i ↦ (v i : ℂ) : Fin D → ℂ)) := by
      rw [zero_smul]
      exact hW.hasFDerivAt
    have h3 : HasDerivAt (fun z : ℂ ↦ W (z • (fun i ↦ (v i : ℂ) : Fin D → ℂ)))
        (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ z • (fun i ↦ (v i : ℂ) : Fin D → ℂ))
        (x := (0 : ℂ)) h2 h1
    have h3' : HasDerivAt (fun z : ℂ ↦ W (z • (fun i ↦ (v i : ℂ) : Fin D → ℂ)))
        (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact h3
    have h4 : HasDerivAt (fun t : ℝ ↦ W ((t : ℂ) • (fun i ↦ (v i : ℂ) : Fin D → ℂ)))
        (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))) 0 := h3'.comp_ofReal
    have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    have e : (fun t : ℝ ↦ (W (fun i ↦ (((t • v) i : ℝ) : ℂ))).re) =
        (Complex.reCLM ∘ fun t : ℝ ↦ W ((t : ℂ) • (fun i ↦ (v i : ℂ) : Fin D → ℂ))) := by
      funext t
      rw [Function.comp_apply, ofReal_smul_chart]
      rfl
    rw [e]
    exact h5
  exact (key y).unique ((key y').congr_of_eventuallyEq h)

/-! ## Section 3. The chart field at a link reads the slice of the link -/

/-- The slice of a multiple of a chart vector is the multiple of the slice. -/
theorem coordBlockSlice_smul {K m : ℕ} (c : ℝ) (y : Fin (K * m) → ℝ) (k : Fin K) :
    coordBlockSlice (c • y) k = c • coordBlockSlice y k := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The chart vector of a link reads the slice of the link.** Two chart vectors of the whole
    lattice with the same slice at a link (when the link is not a tree link) have the same
    chart vector at the link. -/
theorem blockFibreEuclField_congr_of_slice (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf)
    (h : ∀ w : NonTreeLink4D Nc Nf, w.1 = e →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    blockFibreEuclField L Nc Nf y e = blockFibreEuclField L Nc Nf y' e := by
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · unfold blockFibreEuclField
    rw [extendTreeZero_mem_tree _ he, extendTreeZero_mem_tree _ he]
  · have e1 : blockFibreEuclField L Nc Nf y e = nonTreeVecToEucl L Nc Nf y ⟨e, he⟩ :=
      extendTreeZero_nonTree (nonTreeVecToEucl L Nc Nf y) ⟨e, he⟩
    have e2 : blockFibreEuclField L Nc Nf y' e = nonTreeVecToEucl L Nc Nf y' ⟨e, he⟩ :=
      extendTreeZero_nonTree (nonTreeVecToEucl L Nc Nf y') ⟨e, he⟩
    rw [e1, e2]
    unfold nonTreeVecToEucl
    rw [h ⟨e, he⟩ rfl]

/-- **The chart field at a link reads the slice of the link.** -/
theorem blockFibreGroupField_congr_of_slice (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf)
    (h : ∀ w : NonTreeLink4D Nc Nf, w.1 = e →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    blockFibreGroupField L Nc Nf V_bg y e = blockFibreGroupField L Nc Nf V_bg y' e := by
  change V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf y e) =
    V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf y' e)
  rw [blockFibreEuclField_congr_of_slice L Nc Nf y y' e h]

/-- A function of the chart of the whole lattice with a bound of its change along a line,
    read on the regional chart, is Lipschitz on the regional box. -/
theorem lipOnBox_embed_of_line_bound (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {r Bd : ℝ} (hr : 0 < r)
    (hBd : 0 ≤ Bd) {τ : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ}
    (hline : ∀ ρ s : ℝ, 2 ≤ ρ → 0 ≤ s → ρ * s ≤ 4 * r →
      ∀ y v : Fin (blockFibreDim L Nc Nf) → ℝ,
      (∀ j, |y j| ≤ r) → (∀ j, |v j| ≤ s) → (∀ j, |(y + v) j| ≤ r) →
      |τ (y + v) - τ y| ≤ 2 * Bd / ρ) :
    LipOnBox (regBlockFibreDim L hNf Λ) r (fun x ↦ τ (embedRegChartVec L hNf Λ x))
      (Bd / (2 * r)) := by
  obtain ⟨-, hadd, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  refine lipOnBox_of_line_bound hr hBd fun ρ s hρ hs hρs x u hx hu hxu ↦ ?_
  rw [hadd x u]
  refine hline ρ s hρ hs hρs _ _
    (fun j ↦ abs_le.mpr (hbox hr.le x (fun i ↦ abs_le.mp (hx i)) j))
    (fun j ↦ abs_le.mpr (hbox hs u (fun i ↦ abs_le.mp (hu i)) j)) fun j ↦ ?_
  rw [← hadd x u]
  exact abs_le.mpr (hbox hr.le (x + u) (fun i ↦ abs_le.mp (hxu i)) j)

/-! ## Section 4. Words of letters of links -/

/-- **The trace of a word of letters of links, with a bound that holds no background.** Where
    the gauge of the links is at most `1 / 2` the trace is at most
    `traceNorm d (2 ^ length ‖1‖)`. -/
theorem norm_linkWordTrace_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (w : List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)))
    (hw : ∀ y, ∀ l ∈ w, LinkLetter L Nc Nf y l) (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (hy : linkGauge L Nc Nf y ≤ 1 / 2) :
    ‖chartWordTrace w y‖ ≤ traceNorm L.repDim *
      (2 ^ w.length * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖) := by
  have hg0 := linkGauge_nonneg L Nc Nf y
  have h := norm_chartWordTrace_le_of_unitary w (fun l hl ↦ (hw y l hl).1) y hg0 hy
    (fun l hl ↦ (hw y l hl).2)
  refine h.trans ?_
  have hpow : (1 + 2 * linkGauge L Nc Nf y) ^ w.length ≤ 2 ^ w.length :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (traceNorm_nonneg _)

/-- **THE CHANGE ALONG A LINE OF THE DILATION DEFECT OF THE TRACE OF A WORD OF LETTERS OF
    LINKS.** For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `ρ ≥ 2`, a real chart point `x` of the box of the
    radius `r` and a step `u` of the box of the radius `s` with
    `R (sqrt m r + ρ sqrt m s) ≤ 1 / 2`: the real part of the dilation defect changes by at
    most `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`, `M = traceNorm d (2 ^ length ‖1‖)`. -/
theorem abs_re_chartDefect_linkWord_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (w : List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)))
    (hw : ∀ y, ∀ l ∈ w, LinkLetter L Nc Nf y l) {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r +
      ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) ≤ 1 / 2)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(chartDefect (chartWordTrace w) μ (fun i ↦ (((x + u) i : ℝ) : ℂ))).re -
        (chartDefect (chartWordTrace w) μ (fun i ↦ (x i : ℂ))).re| ≤
      2 * ((μ - 1) * (2 * (traceNorm L.repDim *
        (2 ^ w.length * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)) *
          μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hR0 : 0 ≤ R := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  have hxu : R * (linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) +
      ρ * linkGauge L Nc Nf (fun i ↦ (u i : ℂ))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (add_le_add hgx (mul_le_mul_of_nonneg_left hgu hρ0)) hR0).trans hRr
  have key := norm_chartDefect_sub_le (differentiable_chartWordTrace w)
    (linkGauge_smul L Nc Nf) (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ norm_linkWordTrace_le L Nc Nf w hw y hy) hμ hμ₀ hR hρ
    (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ)) hxu
  rw [ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- The real part of the dilation defect of a differentiable term is continuous at the real
    chart vectors. -/
theorem continuous_re_chartDefect_ofReal {D : ℕ} {W : (Fin D → ℂ) → ℂ}
    (hW : Differentiable ℂ W) (μ : ℝ) :
    Continuous fun y : Fin D → ℝ ↦ (chartDefect W μ (fun i ↦ (y i : ℂ))).re := by
  have hc : Continuous fun y : Fin D → ℝ ↦ (fun i ↦ (y i : ℂ) : Fin D → ℂ) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hWc := hW.continuous
  have h1 : Continuous fun y : Fin D → ℂ ↦ W ((μ : ℂ) • y) :=
    hWc.comp (continuous_const_smul _)
  have h2 : Continuous fun y : Fin D → ℂ ↦ (μ : ℂ) ^ 2 * W y := continuous_const.mul hWc
  have h3 : Continuous fun y : Fin D → ℂ ↦ (μ : ℂ) * ((μ : ℂ) - 1) * fderiv ℂ W 0 y :=
    continuous_const.mul (fderiv ℂ W 0).continuous
  have hd : Continuous (chartDefect W μ) := by
    unfold chartDefect
    exact ((h1.sub h2).add continuous_const).add h3
  exact Complex.continuous_re.comp (hd.comp hc)

/-! ## Section 5. The dilation defect of a plaquette term on the chart of the whole lattice -/

/-- A link is one of the four links of a plaquette. -/
def OnPlaquette {N : Fin 4 → ℕ} (p : Plaquette4D N) (e : Link4D N) : Prop :=
  e = (p.1, p.2.1.1) ∨ e = (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
    e = (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2)

/-- The letters of a plaquette are letters of links. -/
theorem linkLetter_plaqLetters (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    ∀ l ∈ plaqLetters L Nc Nf V_bg p, LinkLetter L Nc Nf y l := by
  unfold plaqLetters
  exact List.forall_mem_cons.mpr ⟨linkLetter_fwdLetter L Nc Nf V_bg y _,
    List.forall_mem_cons.mpr ⟨linkLetter_fwdLetter L Nc Nf V_bg y _,
      List.forall_mem_cons.mpr ⟨linkLetter_adjLetter L Nc Nf V_bg y _,
        List.forall_mem_cons.mpr ⟨linkLetter_adjLetter L Nc Nf V_bg y _,
          fun _ h ↦ by simp at h⟩⟩⟩⟩

/-- **The dilation defect of a plaquette term is the real part of the dilation defect of the
    trace of its word**, at the complexified point. -/
theorem plaqDefectTerm_eq_re_chartDefect (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) (μ : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqDefectTerm L Nc Nf V_bg p μ x =
      (chartDefect (chartWordTrace (plaqLetters L Nc Nf V_bg p)) μ (fun i ↦ (x i : ℂ))).re := by
  have e0 : (fun i ↦ (((0 : Fin (blockFibreDim L Nc Nf) → ℝ) i : ℝ) : ℂ)) =
      (0 : Fin (blockFibreDim L Nc Nf) → ℂ) := ofReal_zero_chart
  have w1 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg (μ • x) p
  have w2 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg x p
  have w3 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg 0 p
  rw [ofReal_smul_chart] at w1
  rw [e0] at w3
  have e1 : ((μ : ℂ) ^ 2 * chartWordTrace (plaqLetters L Nc Nf V_bg p)
      (fun i ↦ (x i : ℂ))).re =
      μ ^ 2 * (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ))).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have e2 : (((μ : ℂ) ^ 2 - 1) * chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).re =
      (μ ^ 2 - 1) * (chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).re := by
    have e : (μ : ℂ) ^ 2 - 1 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  have e3 : ((μ : ℂ) * ((μ : ℂ) - 1) *
      fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0 (fun i ↦ (x i : ℂ))).re =
      μ * (μ - 1) * plaqLinear L Nc Nf V_bg p x := by
    have e : (μ : ℂ) * ((μ : ℂ) - 1) = ((μ * (μ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
    rfl
  unfold plaqDefectTerm chartDefect
  rw [Complex.add_re, Complex.add_re, Complex.sub_re, e1, e2, e3, w1, w2, w3]

/-- The plaquette holonomy of the chart field reads the slices of the four links of the
    plaquette. -/
theorem plaquetteHolonomy4D_chartField_congr (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : ∀ w : NonTreeLink4D Nc Nf, OnPlaquette p w.1 →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg y) p =
      plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg y') p := by
  have h1 := blockFibreGroupField_congr_of_slice L Nc Nf V_bg y y' (p.1, p.2.1.1)
    fun w hw ↦ h w (Or.inl hw)
  have h2 := blockFibreGroupField_congr_of_slice L Nc Nf V_bg y y'
    (shiftSite4D p.1 p.2.1.1, p.2.1.2) fun w hw ↦ h w (Or.inr (Or.inl hw))
  have h3 := blockFibreGroupField_congr_of_slice L Nc Nf V_bg y y'
    (shiftSite4D p.1 p.2.1.2, p.2.1.1) fun w hw ↦ h w (Or.inr (Or.inr (Or.inl hw)))
  have h4 := blockFibreGroupField_congr_of_slice L Nc Nf V_bg y y' (p.1, p.2.1.2)
    fun w hw ↦ h w (Or.inr (Or.inr (Or.inr hw)))
  unfold plaquetteHolonomy4D
  dsimp only
  rw [h1, h2, h3, h4]

/-- **THE DILATION DEFECT OF A PLAQUETTE TERM READS THE SLICES OF THE FOUR LINKS OF THE
    PLAQUETTE.** -/
theorem plaqDefectTerm_congr_of_slices (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) (μ : ℝ)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : ∀ w : NonTreeLink4D Nc Nf, OnPlaquette p w.1 →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    plaqDefectTerm L Nc Nf V_bg p μ y = plaqDefectTerm L Nc Nf V_bg p μ y' := by
  have hh : ∀ c : ℝ, plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (c • y)) p =
      plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (c • y')) p := fun c ↦
    plaquetteHolonomy4D_chartField_congr L Nc Nf V_bg p (c • y) (c • y') fun w hw ↦ by
      rw [coordBlockSlice_smul, coordBlockSlice_smul, h w hw]
  have h1 := hh 1
  rw [one_smul, one_smul] at h1
  have hlin : plaqLinear L Nc Nf V_bg p y = plaqLinear L Nc Nf V_bg p y' := by
    unfold plaqLinear
    refine re_fderiv_zero_congr ((differentiable_chartWordTrace _) 0) y y'
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [← matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg (t • y) p,
      ← matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg (t • y') p, hh t]
  unfold plaqDefectTerm
  rw [hh μ, h1, hlin]

/-- The dilation defect of a plaquette term is zero at the centre of the chart. -/
theorem plaqDefectTerm_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) (μ : ℝ) : plaqDefectTerm L Nc Nf V_bg p μ 0 = 0 := by
  unfold plaqDefectTerm plaqLinear
  rw [smul_zero, ofReal_zero_chart, map_zero, Complex.zero_re]
  ring

/-! ## Section 6. The shells of the plaquettes of a ring group -/

/-- The shell of a plaquette in a ring group, counted from the inside: the distance of the
    block of its base site from the centre, less one, less the inner radius. -/
def plaqShell {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ) (p : Plaquette4D Nf) : ℕ :=
  siteInfDist z₀ (fineBlock4D hNf p.1) - 1 - r_in

/-- The plaquettes that can have a link in the ring group of the shells `0, …, M`. -/
def ringPlaquettes {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ) :
    Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p ↦ r_in ≤ siteInfDist z₀ (fineBlock4D hNf p.1) + 1 ∧
    siteInfDist z₀ (fineBlock4D hNf p.1) ≤ r_in + M + 1

/-- The block of a link of a plaquette is within one step, in the distance from a coarse
    site, of the block of the base site of the plaquette. -/
theorem onPlaquette_blockDist_near {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    (p : Plaquette4D Nf) (e : Link4D Nf) (he : OnPlaquette p e) :
    siteInfDist z₀ (fineBlock4D hNf p.1) ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + 1 ∧
      siteInfDist z₀ (fineBlock4D hNf e.1) ≤ siteInfDist z₀ (fineBlock4D hNf p.1) + 1 := by
  refine corner_blockDist_near hNf z₀ p e.1 ?_
  rcases he with h | h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (by rw [h]))
  · exact Or.inl (by rw [h])

/-- **THE TERM OF A PLAQUETTE READS THREE SHELLS OF THE RING GROUP.** On the regional chart of
    a punctured ring group the dilation defect of a plaquette term reads the coordinates of
    the links of the shells `plaqShell, …, plaqShell + 2` alone. -/
theorem readsShells_plaqDefectTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (μ : ℝ) :
    ReadsShells L hNf z₀ r_in M H (plaqShell hNf z₀ r_in p) (plaqShell hNf z₀ r_in p + 2)
      (fun x ↦ plaqDefectTerm L Nc Nf V_bg p μ
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  intro x x' h
  refine regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H)
    (plaqDefectTerm L Nc Nf V_bg p μ) (fun w ↦ OnPlaquette p w.1)
    (fun y y' hy ↦ plaqDefectTerm_congr_of_slices L Nc Nf V_bg p μ y y' hy) x x'
    fun u hu r ↦ ?_
  obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
  have hnear := onPlaquette_blockDist_near hNf z₀ p u.1.1 hu
  refine h u ?_ ?_ r
  · unfold plaqShell
    omega
  · unfold plaqShell
    omega

/-- **The term of a plaquette with no link in the ring group is zero.** -/
theorem plaqDefectTerm_embed_eq_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (μ : ℝ) (hp : p ∉ ringPlaquettes hNf z₀ r_in M)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    plaqDefectTerm L Nc Nf V_bg p μ
      (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) = 0 := by
  have h0 : embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H)
      (0 : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) = 0 := by
    obtain ⟨-, -, hsmul, -, -, -⟩ := embedRegChartVec_laws L hNf (puncturedAnnulus4D z₀ r_in M H)
    have h1 := hsmul 0 0
    rw [zero_smul, zero_smul] at h1
    exact h1
  have hloc : ∀ u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H),
      OnPlaquette p u.1.1 → False := by
    intro u hu
    obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
    have hnear := onPlaquette_blockDist_near hNf z₀ p u.1.1 hu
    apply hp
    unfold ringPlaquettes
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, by omega, by omega⟩
  have key := regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H)
    (plaqDefectTerm L Nc Nf V_bg p μ) (fun w ↦ OnPlaquette p w.1)
    (fun y y' hy ↦ plaqDefectTerm_congr_of_slices L Nc Nf V_bg p μ y y' hy) x 0
    (fun u hu _ ↦ (hloc u hu).elim)
  rw [key, h0, plaqDefectTerm_zero]

/-- **The sum over all the plaquettes of the lattice is the sum over the plaquettes of the
    ring group.** -/
theorem sum_plaqDefectTerm_embed_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (μ : ℝ)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    ∑ p : Plaquette4D Nf, plaqDefectTerm L Nc Nf V_bg p μ
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
      ∑ p ∈ ringPlaquettes hNf z₀ r_in M, plaqDefectTerm L Nc Nf V_bg p μ
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  exact plaqDefectTerm_embed_eq_zero L hNf z₀ r_in M H V_bg p μ hp x

/-- At most `96 (2 r_in + 3) ^ 4 (k + 1) ^ 4` plaquettes of the ring group have the shell
    `k`. -/
theorem card_ringPlaquettes_shell_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    (r_in M k : ℕ) :
    (((ringPlaquettes hNf z₀ r_in M).filter fun p ↦ plaqShell hNf z₀ r_in p = k).card : ℝ) ≤
      96 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
  have hsub : ((ringPlaquettes hNf z₀ r_in M).filter fun p ↦ plaqShell hNf z₀ r_in p = k) ⊆
      Finset.univ.filter fun p : Plaquette4D Nf ↦
        siteInfDist z₀ (fineBlock4D hNf p.1) ≤ r_in + k + 1 := fun p hp ↦ by
    obtain ⟨-, hk⟩ := Finset.mem_filter.mp hp
    unfold plaqShell at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩
  have h1 := (Finset.card_le_card hsub).trans
    (card_plaquettes_blockDist_le hNf z₀ (r_in + k + 1))
  have h0 : 2 * (r_in + k + 1) + 1 ≤ (2 * r_in + 3) * (k + 1) := by
    nlinarith [Nat.zero_le (r_in * k)]
  have h2 : 96 * (2 * (r_in + k + 1) + 1) ^ 4 ≤ 96 * ((2 * r_in + 3) * (k + 1)) ^ 4 :=
    Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left h0 4)
  have h4 := h1.trans h2
  have h5 : ((96 * ((2 * r_in + 3) * (k + 1)) ^ 4 : ℕ) : ℝ) =
      96 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
    push_cast
    ring
  rw [← h5]
  exact_mod_cast h4

/-! ## Section 7. The plaquette terms as a family of local terms -/

/-- The dilation defect of a plaquette term is continuous on the regional chart. -/
theorem continuous_plaqDefectTerm_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) (μ : ℝ) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      plaqDefectTerm L Nc Nf V_bg p μ (embedRegChartVec L hNf Λ x) := by
  obtain ⟨hemb, -, -, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have e : (fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦ plaqDefectTerm L Nc Nf V_bg p μ y) =
      fun y ↦ (chartDefect (chartWordTrace (plaqLetters L Nc Nf V_bg p)) μ
        (fun i ↦ (y i : ℂ))).re := by
    funext y
    exact plaqDefectTerm_eq_re_chartDefect L Nc Nf V_bg p μ y
  have hc : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      plaqDefectTerm L Nc Nf V_bg p μ y := by
    rw [e]
    exact continuous_re_chartDefect_ofReal (differentiable_chartWordTrace _) μ
  exact hc.comp hemb

/-- **THE LIPSCHITZ CONSTANT OF THE TERM OF A PLAQUETTE ON THE REGIONAL BOX.** For
    `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R (5 sqrt m r) ≤ 1 / 2`: on the box of the radius `r` of the
    regional chart the dilation defect of a plaquette term is Lipschitz with the constant
    `(μ - 1) (2 (traceNorm d (2 ^ 4 ‖1‖)) μ₀ ^ 2 / R ^ 3) / (2 r)`, which holds no
    background. -/
theorem lipOnBox_plaqDefectTerm_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ plaqDefectTerm L Nc Nf V_bg p μ (embedRegChartVec L hNf Λ x))
      ((μ - 1) * (2 * (traceNorm L.repDim *
        (2 ^ 4 * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)) * μ₀ ^ 2 / R ^ 3) /
          (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hBd : 0 ≤ (μ - 1) * (2 * (traceNorm L.repDim *
      (2 ^ 4 * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)) * μ₀ ^ 2 / R ^ 3) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (traceNorm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))))
      (sq_nonneg _)) (pow_nonneg hR0 3))
  refine lipOnBox_embed_of_line_bound L hNf Λ hr hBd fun ρ s hρ hs hρs y v hy hv _ ↦ ?_
  have h4 := mul_le_mul_of_nonneg_left hρs (Real.sqrt_nonneg (blockFibreLieDim L : ℝ))
  have e : Real.sqrt (blockFibreLieDim L : ℝ) * r +
      ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s) =
      Real.sqrt (blockFibreLieDim L : ℝ) * r +
        Real.sqrt (blockFibreLieDim L : ℝ) * (ρ * s) := by ring
  have hRr' : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r +
      ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ hR0).trans hRr
    rw [e]
    linarith
  have key := abs_re_chartDefect_linkWord_sub_le L Nc Nf (plaqLetters L Nc Nf V_bg p)
    (fun y' ↦ linkLetter_plaqLetters L Nc Nf V_bg p y') hμ hμ₀ hR hρ hr.le hs hRr' y v hy hv
  have hlen : (plaqLetters L Nc Nf V_bg p).length = 4 := rfl
  rw [hlen] at key
  rw [plaqDefectTerm_eq_re_chartDefect, plaqDefectTerm_eq_re_chartDefect]
  exact key

/-- **THE PLAQUETTE TERMS OF THE DILATION DEFECT ARE A FAMILY OF LOCAL TERMS OF THE CHART OF A
    RING GROUP.** For every coefficient `c`: the functions
    `x ↦ c plaqDefectTerm p μ (embed x)` over the plaquettes of the ring group are continuous,
    read the three shells from the shell of the plaquette on, and at most
    `96 (2 r_in + 3) ^ 4 (k + 1) ^ 4` of them have the shell `k`. -/
theorem shellTerms_plaqDefect (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (c μ : ℝ) :
    ShellTerms L hNf z₀ r_in M H 2 (ringPlaquettes hNf z₀ r_in M) (plaqShell hNf z₀ r_in)
      (fun p x ↦ c * plaqDefectTerm L Nc Nf V_bg p μ
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
      (96 * (2 * (r_in : ℝ) + 3) ^ 4) 4 := by
  refine ⟨fun p hp ↦ ⟨?_, ?_, ?_⟩, fun k ↦ card_ringPlaquettes_shell_le hNf z₀ r_in M k⟩
  · unfold ringPlaquettes at hp
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.mp hp
    unfold plaqShell
    omega
  · exact continuous_const.mul
      (continuous_plaqDefectTerm_embed L hNf (puncturedAnnulus4D z₀ r_in M H) V_bg p μ)
  · intro x x' h
    have h' : plaqDefectTerm L Nc Nf V_bg p μ
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
        plaqDefectTerm L Nc Nf V_bg p μ
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x') :=
      readsShells_plaqDefectTerm L hNf z₀ r_in M H V_bg p μ x x' h
    change c * _ = c * _
    rw [h']

end

end Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
