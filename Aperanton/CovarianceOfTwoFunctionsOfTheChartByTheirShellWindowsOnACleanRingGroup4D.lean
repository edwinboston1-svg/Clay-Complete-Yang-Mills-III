/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
import Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
import Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D

/-!
# The covariance of two functions of the chart of a clean ring group by the shells they read

Namespace
`Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The covariance of a function of the regional chart that reads the inner shells and one that
reads the outer shells (`puncturedChartLaw_boxCov_innerLinks_outerLinks_le_sharp`, root 2158);
`SharpChartConvexity` and `kappaSharpChart` (root 2132); the covariance of two Lipschitz
functions under a midpoint convex law (`abs_boxCov_le_of_lipschitz`, root 2156); the distance
`shellGap` of a shell from a block of shells (root 2157); the slope constant as a power
(`chainSlopeConst_one_eq`, root 2006).

## What it proves

1. `CleanSharpExterior L hNf Λ a_ker β r_sf r_plaq r_align r_0 W_bg W_out V`: the hypotheses of
   a clean exterior of a region at a sharpness of the order one, in one statement:
   `0 < a_ker ≤ 1`, `a_ker β ≥ 4`, `0 < r_sf`, `sqrt m r_sf ≤ r_0`,
   `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18`,
   `2 r_align + 15 sqrt m r_sf ≤ cleanCollarPathRadius L`, the plaquettes of the collar within
   `2 r_plaq` of one and the paths of the active coarse links within `2 r_align` of the coarse
   field.
2. `ReadsShells L hNf z₀ r_in M H lo hi φ`: a function of the regional chart vector of the ring
   group of the shells `0, …, M` reads the coordinates of the links of the blocks at the
   distances `r_in + lo, …, r_in + hi` from `z₀` alone (the shells counted from the inside).
   `readsShells_mono`, `readsShells_mul`: a larger window; a product reads the hull.
3. `sharpChartLaw_boxCov_le_of_lipschitz`: THE NEAR BOUND. On every region, at a clean
   exterior, two continuous functions of the chart that are `L_F`- and `L_G`-Lipschitz on the
   chart box (`L_F, L_G > 0`) have `|boxCov| ≤ L_F L_G / κ`, `κ = kappaSharpChart L a_ker β`,
   and `κ > 0`.
4. `puncturedChartLaw_boxCov_shellWindows_le_sharp`: THE FAR BOUND BY WINDOWS. On the ring
   group of the shells `0, …, M` (every `M`): if `φ` reads the shells `lo₁, …, hi₁`, `ψ` reads
   the shells `lo₂, …, hi₂`, and `hi₁ + 3 ≤ lo₂ ≤ M`, then
   `|boxCov φ ψ| ≤ (L_F ℓ_c chainSlopeConst κ ℓ_c 1 (lo₂ - hi₁ - 3) / κ) L_G / κ`.
5. `pair_bound_merge_shift`: the bound of every pair and the bound of the pairs at a distance
   of at least `s`, in the one form `(C / θ ^ s) (θ ^ d y)`.
6. `puncturedChartLaw_boxCov_shellGap_le_sharp`: THE ONE BOUND. For `0 < θ ≤ 1` at least
   `sqrt (ℓ_c² / (ℓ_c² + κ²))`, windows of a width at most `w`: if `φ` reads the shells
   `lo₁, …, hi₁` (`hi₁ ≤ lo₁ + w`, `lo₁ ≤ M`) and `ψ` reads the shells `a, …, hi₂`
   (`hi₂ ≤ b + w`, `a ≤ b`, `a ≤ M`), then
   `|boxCov φ ψ| ≤ ((1 + (ℓ_c / κ) ^ 2) / κ / θ ^ (w + 3)) (θ ^ shellGap a b lo₁ (L_F L_G))`.
   With `a = b` it is the bound of a pair of terms in the distance of their shells, the form
   of `abs_boxCov_sum_sum_shells_le` (root 2156); with `a`, `b` the smaller and the greater
   shell of two terms it is the bound of a term against their product, the form of
   `abs_boxCov_sum_sq_sum_shells_le` (root 2157).

## The constant at the values its hypotheses force

`κ = a_ker β / (16·10⁸) + killingRatio L / 48` and
`ℓ_c = 54 sqrt d β + 18 cleanStapledKerCrossConst L a_ker β` are both of the first degree in
`β` with positive coefficients, so `ℓ_c / κ` is at most a number of the group and of `a_ker`
alone and `sqrt (ℓ_c² / (ℓ_c² + κ²))` stays below a `θ < 1` that holds no `β`. The bound of
statement 6 is then a number free of `β` times `L_F L_G / β`, times `θ ^ gap`.

## The fields it works towards

The hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066):
statement 6 is the hypothesis `hpair` of root 2156 and `htriple` of root 2157 for the local
terms of a chart potential of a punctured ring group, each a function of the chart that reads
a window of shells.

## Domain of the theorems

Groups with `SharpChartConvexity` (SU(2): `su2_sharpChartConvexity`, root 2132); 3: every
region; 4, 6: punctured ring groups of every number of shells; `0 < a_ker ≤ 1`, `a_ker β ≥ 4`.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D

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
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.CovarianceOfInnerAndOuterPickupsOfAFlatChainAndOfTheChartOfACleanRingGroup4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. A clean exterior at a sharpness of the order one, and the shells a function
reads -/

/-- **The hypotheses of a clean exterior of a region at a sharpness of the order one.** -/
def CleanSharpExterior (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a_ker β r_sf r_plaq r_align r_0 : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) : Prop :=
  0 < a_ker ∧ a_ker ≤ 1 ∧ 4 ≤ a_ker * β ∧ 0 < r_sf ∧ 0 ≤ r_plaq ∧ 0 ≤ r_align ∧
    Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 ∧
    2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18 ∧
    2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ cleanCollarPathRadius L ∧
    (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤ 2 * r_plaq) ∧
    (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) ℓ η σ)⁻¹ *
        carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)

/-- **A function of the regional chart of a punctured ring group reads the shells
    `lo, …, hi` alone**, the shells counted from the inside: it takes one value at two chart
    vectors that agree at the coordinates of every non-tree link of the region whose block lies
    at a distance between `r_in + lo` and `r_in + hi` from `z₀`. -/
def ReadsShells (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (lo hi : ℕ)
    (φ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ) : Prop :=
  ∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
    (∀ u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H),
      r_in + lo ≤ siteInfDist z₀ (fineBlock4D hNf u.1.1.1) →
      siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ≤ r_in + hi →
      ∀ r : Fin (blockFibreLieDim L),
        x (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in M H) (u, r)) =
          x' (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in M H) (u, r))) →
    φ x = φ x'

/-- A function that reads a window of shells reads every larger window. -/
theorem readsShells_mono (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {lo hi lo' hi' : ℕ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    {φ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    (hφ : ReadsShells L hNf z₀ r_in M H lo hi φ) :
    ReadsShells L hNf z₀ r_in M H lo' hi' φ :=
  fun x x' h ↦ hφ x x' fun u h1 h2 r ↦ h u (by omega) (by omega) r

/-- The product of two functions that read windows of shells reads their hull. -/
theorem readsShells_mul (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {lo₁ hi₁ lo₂ hi₂ : ℕ}
    {φ ψ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    (hφ : ReadsShells L hNf z₀ r_in M H lo₁ hi₁ φ)
    (hψ : ReadsShells L hNf z₀ r_in M H lo₂ hi₂ ψ) :
    ReadsShells L hNf z₀ r_in M H (min lo₁ lo₂) (max hi₁ hi₂) (fun x ↦ φ x * ψ x) := by
  intro x x' h
  have e1 : φ x = φ x' := hφ x x' fun u h1 h2 r ↦ h u (by omega) (by omega) r
  have e2 : ψ x = ψ x' := hψ x x' fun u h1 h2 r ↦ h u (by omega) (by omega) r
  change φ x * ψ x = φ x' * ψ x'
  rw [e1, e2]

/-! ## Section 2. The near bound -/

/-- **THE COVARIANCE OF TWO LIPSCHITZ FUNCTIONS OF THE CHART OF A REGION AT A CLEAN EXTERIOR.**
    For a group with `SharpChartConvexity`, on every region at a clean exterior, two continuous
    functions of the regional chart vector that are `L_F`- and `L_G`-Lipschitz on the chart box
    have under the chart law a covariance of at most `L_F L_G / kappaSharpChart L a_ker β`. -/
theorem sharpChartLaw_boxCov_le_of_lipschitz
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align L_F L_G : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        CleanSharpExterior L hNf Λ a_ker β r_sf r_plaq r_align r_0 W_bg W_out V →
        ∀ {φ ψ : (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ}, Continuous φ → Continuous ψ →
        0 < L_F → 0 < L_G →
        (∀ x x' : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |φ x - φ x'| ≤ L_F * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        (∀ x x' : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |ψ x - ψ x'| ≤ L_G * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        0 < kappaSharpChart L a_ker β ∧
          |boxCov (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg W_out V) φ ψ| ≤
            L_F * L_G / kappaSharpChart L a_ker β := by
  obtain ⟨r₂, hr₂_pos, hr₂_lt, hr₂_100, hconv⟩ := hS
  refine ⟨r₂, hr₂_pos, hr₂_lt, hr₂_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align L_F L_G W_bg W_out V hclean φ ψ hφc hψc
    hLF hLG hφ_lip hψ_lip
  obtain ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le, hr_cap, -, hplaq_col,
    halign_act⟩ := hclean
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv hNf Λ W_bg W_out V ha_pos ha_one ha4 hrsf_pos.le
    hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  have hlt : -r_sf < r_sf := by linarith
  exact ⟨hκ_pos, abs_boxCov_le_of_lipschitz hlt hκ_pos hLF hLG hW_c hφc hψc hW_sc hφ_lip
    hψ_lip⟩

/-! ## Section 3. The far bound by the windows of shells -/

/-- **THE COVARIANCE OF TWO FUNCTIONS OF THE CHART THAT READ WINDOWS OF SHELLS WHICH ARE
    APART.** For a group with `SharpChartConvexity`, on the punctured ring group of the shells
    `0, …, M` at a clean exterior: if `φ` reads the shells `lo₁, …, hi₁`, `ψ` reads the shells
    `lo₂, …, hi₂` (counted from the inside) and `hi₁ + 3 ≤ lo₂ ≤ M`, then
    `|boxCov φ ψ| ≤ (L_F ℓ_c chainSlopeConst κ ℓ_c 1 (lo₂ - hi₁ - 3) / κ) L_G / κ`. -/
theorem puncturedChartLaw_boxCov_shellWindows_le_sharp
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align L_F L_G : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (V : Link4D Nc → G),
        CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf r_plaq r_align
          r_0 W_bg W_out V →
        ∀ (lo₁ hi₁ lo₂ hi₂ : ℕ), hi₁ + 3 ≤ lo₂ → lo₂ ≤ M →
        ∀ {φ ψ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ},
        Continuous φ → Continuous ψ → 0 ≤ L_F → 0 ≤ L_G →
        ReadsShells L hNf z₀ r_in M H lo₁ hi₁ φ → ReadsShells L hNf z₀ r_in M H lo₂ hi₂ ψ →
        (∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |φ x - φ x'| ≤ L_F * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        (∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |ψ x - ψ x'| ≤ L_G * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              (a_ker * β) β W_bg W_out V) φ ψ| ≤
          (L_F * annulusCleanCrossConst L (a_ker * β) β *
            chainSlopeConst (kappaSharpChart L a_ker β)
              (annulusCleanCrossConst L (a_ker * β) β) 1 (lo₂ - hi₁ - 3) /
            kappaSharpChart L a_ker β) * L_G / kappaSharpChart L a_ker β := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hzu⟩ :=
    puncturedChartLaw_boxCov_innerLinks_outerLinks_le_sharp L hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker β r_sf r_plaq r_align L_F L_G W_bg W_out V hclean
    lo₁ hi₁ lo₂ hi₂ h12 hlo₂M φ ψ hφc hψc hLF hLG hφ_reads hψ_reads hφ_lip hψ_lip
  obtain ⟨j, hj⟩ : ∃ j : ℕ, M = lo₂ + j := ⟨M - lo₂, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, lo₂ = hi₁ + 3 + n := ⟨lo₂ - hi₁ - 3, by omega⟩
  have hM : M = j + (n + 1) + 1 + (hi₁ + 1) := by omega
  subst hM
  obtain ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le, hr_cap, hcollar_cap,
    hplaq_col, halign_act⟩ := hclean
  have key := hzu hNf z₀ r_in j n hi₁ H W_bg W_out V ha_pos ha_one ha4 hrsf_pos hrplaq
    hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act hφc hψc hLF hLG
    (fun x x' h ↦ hφ_reads x x' fun u _ h2 r ↦ h u (by omega) r)
    (fun x x' h ↦ hψ_reads x x' fun u h1 _ r ↦ h u (by omega) r) hφ_lip hψ_lip
  have hexp : lo₂ - hi₁ - 3 = n := by omega
  rw [hexp]
  exact key

/-! ## Section 4. The one bound in the distance of the shells -/

/-- **The bound of every pair and the bound of the pairs at a distance, in one form.** A bound
    `C y` for every pair and a bound `C θ ^ (d - s) y` for the pairs at the distance `d ≥ s`,
    with `0 < θ ≤ 1`, give `(C / θ ^ s) (θ ^ d y)` at every distance. -/
theorem pair_bound_merge_shift {θ C x y : ℝ} {d s : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hC : 0 ≤ C) (hy : 0 ≤ y) (hnear : x ≤ C * y) (hfar : s ≤ d → x ≤ C * θ ^ (d - s) * y) :
    x ≤ C / θ ^ s * (θ ^ d * y) := by
  have hθs : 0 < θ ^ s := pow_pos hθ s
  by_cases hd : s ≤ d
  · have h := hfar hd
    have e : θ ^ d = θ ^ (d - s) * θ ^ s := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : C / θ ^ s * (θ ^ d * y) = C * θ ^ (d - s) * y := by
      rw [e]
      field_simp
    rw [e2]
    exact h
  · have hd' : d ≤ s := by omega
    have hpow : θ ^ s ≤ θ ^ d := pow_le_pow_of_le_one hθ.le hθ1 hd'
    have h1 : C * y ≤ C / θ ^ s * (θ ^ d * y) := by
      have h2 : C * y = C / θ ^ s * (θ ^ s * y) := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hy)
        (div_nonneg hC hθs.le)
    exact hnear.trans h1

/-- **THE COVARIANCE OF TWO FUNCTIONS OF THE CHART IN THE DISTANCE OF THE SHELLS THEY READ.**
    For a group with `SharpChartConvexity`, on the punctured ring group of the shells
    `0, …, M` at a clean exterior, with `0 < θ ≤ 1` at least `sqrt (ℓ_c² / (ℓ_c² + κ²))`: if
    `φ` reads the shells `lo₁, …, hi₁` with `hi₁ ≤ lo₁ + w` and `lo₁ ≤ M`, and `ψ` reads the
    shells `a, …, hi₂` with `hi₂ ≤ b + w`, `a ≤ b` and `a ≤ M`, both continuous and `L_F`-,
    `L_G`-Lipschitz on the chart box, then
    `|boxCov φ ψ| ≤ ((1 + (ℓ_c / κ) ^ 2) / κ / θ ^ (w + 3)) (θ ^ shellGap a b lo₁ (L_F L_G))`. -/
theorem puncturedChartLaw_boxCov_shellGap_le_sharp
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align L_F L_G θ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (V : Link4D Nc → G),
        CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf r_plaq r_align
          r_0 W_bg W_out V →
        0 < θ → θ ≤ 1 →
        Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
          (annulusCleanCrossConst L (a_ker * β) β ^ 2 + kappaSharpChart L a_ker β ^ 2)) ≤ θ →
        ∀ (w lo₁ hi₁ a b hi₂ : ℕ), hi₁ ≤ lo₁ + w → hi₂ ≤ b + w → a ≤ b → lo₁ ≤ M → a ≤ M →
        ∀ {φ ψ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ},
        Continuous φ → Continuous ψ → 0 < L_F → 0 < L_G →
        ReadsShells L hNf z₀ r_in M H lo₁ hi₁ φ → ReadsShells L hNf z₀ r_in M H a hi₂ ψ →
        (∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |φ x - φ x'| ≤ L_F * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        (∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |ψ x - ψ x'| ≤ L_G * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              (a_ker * β) β W_bg W_out V) φ ψ| ≤
          (1 + (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2) /
              kappaSharpChart L a_ker β / θ ^ (w + 3) *
            (θ ^ shellGap a b lo₁ * (L_F * L_G)) := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hfar⟩ :=
    puncturedChartLaw_boxCov_shellWindows_le_sharp L hS
  obtain ⟨r₂, hr₂_pos, -, -, hnear⟩ := sharpChartLaw_boxCov_le_of_lipschitz L hS
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker β r_sf r_plaq r_align L_F L_G θ W_bg W_out V hclean
    hθ hθ1 hθθ w lo₁ hi₁ a b hi₂ hw₁ hw₂ hab hlo₁M haM φ ψ hφc hψc hLF hLG hφ_reads hψ_reads
    hφ_lip hψ_lip
  obtain ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le, hr_cap, hcollar_cap,
    hplaq_col, halign_act⟩ := hclean
  have hclean₁ : CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf
      r_plaq r_align r₁ W_bg W_out V :=
    ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le.trans (min_le_left _ _), hr_cap,
      hcollar_cap, hplaq_col, halign_act⟩
  have hclean₂ : CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf
      r_plaq r_align r₂ W_bg W_out V :=
    ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le.trans (min_le_right _ _), hr_cap,
      hcollar_cap, hplaq_col, halign_act⟩
  obtain ⟨hκ, hNear⟩ := hnear hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out V hclean₂ hφc
    hψc hLF hLG hφ_lip hψ_lip
  have hy : 0 ≤ L_F * L_G := (mul_pos hLF hLG).le
  have hC : 0 ≤ (1 + (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2) /
      kappaSharpChart L a_ker β := div_nonneg (by positivity) hκ.le
  refine pair_bound_merge_shift hθ hθ1 hC hy ?_ ?_
  · -- every pair
    refine hNear.trans ?_
    have h1 : L_F * L_G / kappaSharpChart L a_ker β =
        1 / kappaSharpChart L a_ker β * (L_F * L_G) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hy
    have hsq := sq_nonneg
      (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β)
    exact div_le_div_of_nonneg_right (by linarith) hκ.le
  · -- the pairs at a distance
    intro hgap
    have hθ₀ : 0 ≤ Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
        (annulusCleanCrossConst L (a_ker * β) β ^ 2 + kappaSharpChart L a_ker β ^ 2)) :=
      Real.sqrt_nonneg _
    have hratio : 0 ≤ (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2 /
        kappaSharpChart L a_ker β := div_nonneg (sq_nonneg _) hκ.le
    have hCle : (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2 /
        kappaSharpChart L a_ker β ≤
        (1 + (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2) /
          kappaSharpChart L a_ker β :=
      div_le_div_of_nonneg_right (by linarith) hκ.le
    -- one of the two functions reads shells that lie before those of the other
    have hcases : lo₁ + (w + 3) ≤ a ∨ b + (w + 3) ≤ lo₁ := by
      unfold shellGap at hgap
      omega
    -- the bound of a far pair from the exponent of the windows
    have hfinish : ∀ X Y : ℝ, 0 ≤ X * Y → ∀ n₀ : ℕ, shellGap a b lo₁ - (w + 3) ≤ n₀ →
        (X * annulusCleanCrossConst L (a_ker * β) β *
            chainSlopeConst (kappaSharpChart L a_ker β)
              (annulusCleanCrossConst L (a_ker * β) β) 1 n₀ /
            kappaSharpChart L a_ker β) * Y / kappaSharpChart L a_ker β ≤
          (1 + (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2) /
              kappaSharpChart L a_ker β * θ ^ (shellGap a b lo₁ - (w + 3)) * (X * Y) := by
      intro X Y hXY n₀ hn₀
      have hpow1 := pow_le_pow_left₀ hθ₀ hθθ n₀
      have hpow2 : θ ^ n₀ ≤ θ ^ (shellGap a b lo₁ - (w + 3)) :=
        pow_le_pow_of_le_one hθ.le hθ1 hn₀
      have hpow := hpow1.trans hpow2
      have e : (X * annulusCleanCrossConst L (a_ker * β) β *
            chainSlopeConst (kappaSharpChart L a_ker β)
              (annulusCleanCrossConst L (a_ker * β) β) 1 n₀ /
            kappaSharpChart L a_ker β) * Y / kappaSharpChart L a_ker β =
          (annulusCleanCrossConst L (a_ker * β) β / kappaSharpChart L a_ker β) ^ 2 /
              kappaSharpChart L a_ker β *
            Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
              (annulusCleanCrossConst L (a_ker * β) β ^ 2 +
                kappaSharpChart L a_ker β ^ 2)) ^ n₀ * (X * Y) := by
        rw [chainSlopeConst_one_eq]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hXY
      exact mul_le_mul hCle hpow (pow_nonneg hθ₀ n₀) hC
    rcases hcases with hA | hB
    · -- `φ` reads the shells before those of `ψ`
      have h := hfar hNf z₀ r_in M H W_bg W_out V hclean₁ lo₁ hi₁ a hi₂ (by omega) haM hφc
        hψc hLF.le hLG.le hφ_reads hψ_reads hφ_lip hψ_lip
      refine h.trans (hfinish L_F L_G hy (a - hi₁ - 3) ?_)
      unfold shellGap
      omega
    · -- `ψ` reads the shells before those of `φ`
      have h := hfar hNf z₀ r_in M H W_bg W_out V hclean₁ a hi₂ lo₁ hi₁ (by omega) hlo₁M hψc
        hφc hLG.le hLF.le hψ_reads hφ_reads hψ_lip hφ_lip
      have hyx : 0 ≤ L_G * L_F := (mul_pos hLG hLF).le
      have hgapB : shellGap a b lo₁ - (w + 3) ≤ lo₁ - hi₂ - 3 := by
        unfold shellGap
        omega
      have h' := h.trans (hfinish L_G L_F hyx (lo₁ - hi₂ - 3) hgapB)
      rw [boxCov_comm]
      refine h'.trans (le_of_eq ?_)
      ring

end

end Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
