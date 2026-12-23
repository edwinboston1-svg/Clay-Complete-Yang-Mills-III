/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D

/-!
# Covariances of sums of local terms of the chart of a clean ring group over its shells

Namespace
`Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`CleanSharpExterior`, `ReadsShells`, `readsShells_mul` and the one bound of the covariance of
two functions of the chart in the distance of the shells they read
(`puncturedChartLaw_boxCov_shellGap_le_sharp`), all of root 2160; the covariance of two sums of
local terms over the shells (`abs_boxCov_sum_sum_shells_le`, root 2156) and of a sum with the
square of a sum (`abs_boxCov_sum_sq_sum_shells_le`, root 2157); `SharpChartConvexity` (root
2132).

## What it proves

1. `abs_mul_sub_mul_le_on_box`: THE PRODUCT OF TWO LIPSCHITZ FUNCTIONS ON A BOX. Two functions
   at most `b₁`, `b₂` on the box and `L₁`-, `L₂`-Lipschitz there have a product that is
   `(b₁ L₂ + b₂ L₁)`-Lipschitz on the box.
2. `puncturedChartLaw_boxCov_sums_le_sharp`: THE COVARIANCE OF TWO SUMS OF LOCAL TERMS OF THE
   CHART. On the punctured ring group of the shells `0, …, M` at a clean exterior, for terms
   `g p` (`p` in `S`) that read the shells `dS p, …, dS p + w` and are `Lg`-Lipschitz on the
   chart box, and terms `u q` (`q` in `T`) that read the shells `dT q, …, dT q + w` and are
   `Lu ϑ ^ (dT q)`-Lipschitz, with at most `N (k + 1) ^ P` and `N' (k + 1) ^ P'` terms at the
   shell `k`:
   `|boxCov (∑ g) (∑ u)| ≤ 2 (C_m Lg Lu) N N' shellConst P θ shellConst (P + P') ϑ`,
   `C_m = (1 + (ℓ_c / κ) ^ 2) / κ / θ ^ (w + 3)`.
3. `puncturedChartLaw_boxCov_sum_sq_sum_le_sharp`: THE COVARIANCE OF A SUM WITH THE SQUARE OF A
   SUM. With the terms `u q` moreover at most `bu ϑ ^ (dT q)` on the chart box:
   `|boxCov (∑ g) ((∑ u) ^ 2)| ≤
   2 (C_m (Lg (2 bu Lu))) N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`.

Neither bound holds a number of the terms, a number of the shells or a dimension of the chart.

## The constant at the values its hypotheses force

`C_m` is `(1 + (ℓ_c / κ) ^ 2) / θ ^ (w + 3)` over `κ`; `ℓ_c / κ` and `θ` hold no `β`
(root 2160), and `κ ≥ a_ker β / (16·10⁸)`. For the terms of a dilation defect on the box of the
radius `R / sqrt β` (`Lg` of the order `(μ - 1) R²`) against the changes of the potential
between two frames (`Lu` of the order `sqrt β R h`, `bu` of the order `R² h`, `h` the step of
the coarse link): statement 2 is of the order `(μ - 1) R³ h / sqrt β` and statement 3 of the
order `(μ - 1) R⁵ h² / sqrt β`, the order the hypothesis `hchart` of root 2066 asks.

## The fields it works towards

The numbers `c₁`, `c₂`, `c₃`, `c₄` of the data of a step `MovingStep` (root 2153) for the
chart potentials of a stencil of coarse fields: statement 2 with `g` the terms of the defect
and `u` the terms of a change of the potential (`c₁`, `c₂`), or `g` the terms of a change of
the defect (`c₄`); statement 3 for `c₃`. Through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1: every dimension and box. 2, 3: groups with `SharpChartConvexity` (SU(2):
`su2_sharpChartConvexity`, root 2132); punctured ring groups of every number of shells at a
clean exterior; `0 < θ < 1` at least `sqrt (ℓ_c² / (ℓ_c² + κ²))`, `0 < ϑ < 1`.
-/

set_option autoImplicit false

namespace Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D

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
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D

noncomputable section

/-! ## Section 1. The product of two Lipschitz functions on a box -/

/-- **The product of two bounded Lipschitz functions on a box is Lipschitz on the box.** -/
theorem abs_mul_sub_mul_le_on_box {D : ℕ} {lo hi b₁ b₂ L₁ L₂ : ℝ} {φ ψ : (Fin D → ℝ) → ℝ}
    (hb₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → |φ x| ≤ b₁)
    (hb₂ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → |ψ x| ≤ b₂)
    (hL₁ : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, x' i ∈ Set.Icc lo hi) →
      |φ x - φ x'| ≤ L₁ * Real.sqrt (∑ i, (x i - x' i) ^ 2))
    (hL₂ : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → (∀ i, x' i ∈ Set.Icc lo hi) →
      |ψ x - ψ x'| ≤ L₂ * Real.sqrt (∑ i, (x i - x' i) ^ 2))
    (x x' : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc lo hi) (hx' : ∀ i, x' i ∈ Set.Icc lo hi) :
    |φ x * ψ x - φ x' * ψ x'| ≤
      (b₁ * L₂ + b₂ * L₁) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
  have e : φ x * ψ x - φ x' * ψ x' = φ x * (ψ x - ψ x') + ψ x' * (φ x - φ x') := by ring
  have h1 := abs_add_le (φ x * (ψ x - ψ x')) (ψ x' * (φ x - φ x'))
  rw [abs_mul, abs_mul] at h1
  have hb1 : 0 ≤ b₁ := (abs_nonneg _).trans (hb₁ x hx)
  have h2 : |φ x| * |ψ x - ψ x'| ≤ b₁ * (L₂ * Real.sqrt (∑ i, (x i - x' i) ^ 2)) :=
    mul_le_mul (hb₁ x hx) (hL₂ x x' hx hx') (abs_nonneg _) hb1
  have hb2 : 0 ≤ b₂ := (abs_nonneg _).trans (hb₂ x' hx')
  have h3 : |ψ x'| * |φ x - φ x'| ≤ b₂ * (L₁ * Real.sqrt (∑ i, (x i - x' i) ^ 2)) :=
    mul_le_mul (hb₂ x' hx') (hL₁ x x' hx hx') (abs_nonneg _) hb2
  rw [e]
  linarith

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The covariance of two sums of local terms of the chart -/

/-- **THE COVARIANCE OF TWO SUMS OF LOCAL TERMS OF THE CHART OF A CLEAN PUNCTURED RING GROUP.**
    For a group with `SharpChartConvexity`, on the ring group of the shells `0, …, M` at a
    clean exterior: terms `g p` that read the shells `dS p, …, dS p + w` and are `Lg`-Lipschitz
    on the chart box, terms `u q` that read the shells `dT q, …, dT q + w` and are
    `Lu ϑ ^ (dT q)`-Lipschitz, with at most `N (k + 1) ^ P` and `N' (k + 1) ^ P'` terms at the
    shell `k`, have sums with a covariance of at most
    `2 (C_m Lg Lu) N N' shellConst P θ shellConst (P + P') ϑ`. -/
theorem puncturedChartLaw_boxCov_sums_le_sharp {ι ι' : Type*}
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align θ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (V : Link4D Nc → G),
        CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf r_plaq r_align
          r_0 W_bg W_out V →
        0 < θ → θ < 1 →
        Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
          (annulusCleanCrossConst L (a_ker * β) β ^ 2 + kappaSharpChart L a_ker β ^ 2)) ≤ θ →
        ∀ (w : ℕ) (S : Finset ι) (T : Finset ι') (dS : ι → ℕ) (dT : ι' → ℕ)
          (g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
          (u : ι' → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
          {Lg Lu ϑ N N' : ℝ} {P P' : ℕ},
          0 < Lg → 0 < Lu → 0 < ϑ → ϑ < 1 → 0 ≤ N → 0 ≤ N' →
          (∀ p ∈ S, dS p ≤ M ∧ Continuous (g p) ∧
            ReadsShells L hNf z₀ r_in M H (dS p) (dS p + w) (g p) ∧
            ∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
              |g p x - g p x'| ≤ Lg * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
          (∀ q ∈ T, dT q ≤ M ∧ Continuous (u q) ∧
            ReadsShells L hNf z₀ r_in M H (dT q) (dT q + w) (u q) ∧
            ∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
              |u q x - u q x'| ≤ (Lu * ϑ ^ dT q) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
          (∀ k : ℕ, ((S.filter fun p ↦ dS p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P) →
          (∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') →
          |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
                (a_ker * β) β W_bg W_out V)
              (fun x ↦ ∑ p ∈ S, g p x) (fun x ↦ ∑ q ∈ T, u q x)| ≤
            2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
                  kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
                θ ^ (w + 3) * (Lg * Lu)) * N * N' * shellConst P θ * shellConst (P + P') ϑ := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hgap⟩ :=
    puncturedChartLaw_boxCov_shellGap_le_sharp L hS
  obtain ⟨r₂, hr₂_pos, -, -, hconv⟩ := hS
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker β r_sf r_plaq r_align θ W_bg W_out V hclean hθ hθ1
    hθθ w S T dS dT g u Lg Lu ϑ N N' P P' hLg hLu hϑ hϑ1 hN hN' hg hu hcardS hcardT
  obtain ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le, hr_cap, hcollar_cap,
    hplaq_col, halign_act⟩ := hclean
  have hclean₁ : CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf
      r_plaq r_align r₁ W_bg W_out V :=
    ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le.trans (min_le_left _ _), hr_cap,
      hcollar_cap, hplaq_col, halign_act⟩
  obtain ⟨hκ_pos, hW_c, -⟩ := hconv hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out V ha_pos
    ha_one ha4 hrsf_pos.le hrplaq hralign (hrm_le.trans (min_le_right _ _)) hplaq_col
    halign_act hr_cap
  have hCm : 0 ≤ (1 + (annulusCleanCrossConst L (a_ker * β) β /
      kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β / θ ^ (w + 3) :=
    div_nonneg (div_nonneg (by positivity) hκ_pos.le) (pow_pos hθ _).le
  refine abs_boxCov_sum_sum_shells_le S T dS dT hW_c g u (fun p hp ↦ (hg p hp).2.1)
    (fun q hq ↦ (hu q hq).2.1)
    (B := (1 + (annulusCleanCrossConst L (a_ker * β) β /
      kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β / θ ^ (w + 3) * (Lg * Lu))
    (mul_nonneg hCm (mul_pos hLg hLu).le) hN hN' hθ.le hθ1 hϑ.le hϑ1 ?_ hcardS hcardT
  intro p hp q hq
  obtain ⟨hpM, hgc, hgr, hgl⟩ := hg p hp
  obtain ⟨hqM, huc, hur, hul⟩ := hu q hq
  have h := hgap hNf z₀ r_in M H W_bg W_out V hclean₁ hθ hθ1.le hθθ w (dS p) (dS p + w)
    (dT q) (dT q) (dT q + w) le_rfl le_rfl le_rfl hpM hqM hgc huc hLg
    (mul_pos hLu (pow_pos hϑ _)) hgr hur hgl hul
  have hsg : shellGap (dT q) (dT q) (dS p) = Nat.dist (dS p) (dT q) := by
    unfold shellGap Nat.dist
    omega
  rw [hsg] at h
  refine h.trans (le_of_eq ?_)
  ring

/-! ## Section 3. The covariance of a sum with the square of a sum -/

/-- **THE COVARIANCE OF A SUM OF LOCAL TERMS OF THE CHART WITH THE SQUARE OF A SUM.** With the
    terms `u q` moreover at most `bu ϑ ^ (dT q)` on the chart box, the covariance of the sum of
    the `g p` with the square of the sum of the `u q` is at most
    `2 (C_m (Lg (2 bu Lu))) N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`. -/
theorem puncturedChartLaw_boxCov_sum_sq_sum_le_sharp {ι ι' : Type*}
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align θ : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (V : Link4D Nc → G),
        CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf r_plaq r_align
          r_0 W_bg W_out V →
        0 < θ → θ < 1 →
        Real.sqrt (annulusCleanCrossConst L (a_ker * β) β ^ 2 /
          (annulusCleanCrossConst L (a_ker * β) β ^ 2 + kappaSharpChart L a_ker β ^ 2)) ≤ θ →
        ∀ (w : ℕ) (S : Finset ι) (T : Finset ι') (dS : ι → ℕ) (dT : ι' → ℕ)
          (g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
          (u : ι' → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ)
          {Lg Lu bu ϑ N N' : ℝ} {P P' : ℕ},
          0 < Lg → 0 < Lu → 0 < bu → 0 < ϑ → ϑ < 1 → 0 ≤ N → 0 ≤ N' →
          (∀ p ∈ S, dS p ≤ M ∧ Continuous (g p) ∧
            ReadsShells L hNf z₀ r_in M H (dS p) (dS p + w) (g p) ∧
            ∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
              |g p x - g p x'| ≤ Lg * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
          (∀ q ∈ T, dT q ≤ M ∧ Continuous (u q) ∧
            ReadsShells L hNf z₀ r_in M H (dT q) (dT q + w) (u q) ∧
            (∀ x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → |u q x| ≤ bu * ϑ ^ dT q) ∧
            ∀ x x' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
              (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
              |u q x - u q x'| ≤ (Lu * ϑ ^ dT q) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
          (∀ k : ℕ, ((S.filter fun p ↦ dS p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P) →
          (∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') →
          |boxCov (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
                (a_ker * β) β W_bg W_out V)
              (fun x ↦ ∑ p ∈ S, g p x)
              (fun x ↦ (∑ q ∈ T, u q x) * (∑ q ∈ T, u q x))| ≤
            2 * ((1 + (annulusCleanCrossConst L (a_ker * β) β /
                  kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β /
                θ ^ (w + 3) * (Lg * (2 * bu * Lu))) * N * shellConst P θ *
              (N' * shellConst (P + 1 + P') ϑ) ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hgap⟩ :=
    puncturedChartLaw_boxCov_shellGap_le_sharp L hS
  obtain ⟨r₂, hr₂_pos, -, -, hconv⟩ := hS
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker β r_sf r_plaq r_align θ W_bg W_out V hclean hθ hθ1
    hθθ w S T dS dT g u Lg Lu bu ϑ N N' P P' hLg hLu hbu hϑ hϑ1 hN hN' hg hu hcardS hcardT
  obtain ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le, hr_cap, hcollar_cap,
    hplaq_col, halign_act⟩ := hclean
  have hclean₁ : CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β r_sf
      r_plaq r_align r₁ W_bg W_out V :=
    ⟨ha_pos, ha_one, ha4, hrsf_pos, hrplaq, hralign, hrm_le.trans (min_le_left _ _), hr_cap,
      hcollar_cap, hplaq_col, halign_act⟩
  obtain ⟨hκ_pos, hW_c, -⟩ := hconv hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out V ha_pos
    ha_one ha4 hrsf_pos.le hrplaq hralign (hrm_le.trans (min_le_right _ _)) hplaq_col
    halign_act hr_cap
  have hCm : 0 ≤ (1 + (annulusCleanCrossConst L (a_ker * β) β /
      kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β / θ ^ (w + 3) :=
    div_nonneg (div_nonneg (by positivity) hκ_pos.le) (pow_pos hθ _).le
  refine abs_boxCov_sum_sq_sum_shells_le S T dS dT hW_c g u (fun p hp ↦ (hg p hp).2.1)
    (fun q hq ↦ (hu q hq).2.1)
    (B := (1 + (annulusCleanCrossConst L (a_ker * β) β /
      kappaSharpChart L a_ker β) ^ 2) / kappaSharpChart L a_ker β / θ ^ (w + 3) *
      (Lg * (2 * bu * Lu)))
    (mul_nonneg hCm (mul_pos hLg (mul_pos (mul_pos two_pos hbu) hLu)).le) hN hN' hθ.le hθ1
    hϑ.le hϑ1 ?_ hcardS hcardT
  intro p hp q hq q' hq'
  obtain ⟨hpM, hgc, hgr, hgl⟩ := hg p hp
  obtain ⟨hqM, huc, hur, hub, hul⟩ := hu q hq
  obtain ⟨hqM', huc', hur', hub', hul'⟩ := hu q' hq'
  have hprod_reads := readsShells_mul L hNf z₀ r_in M H hur hur'
  have hprod_lip := abs_mul_sub_mul_le_on_box hub hub' hul hul'
  have hLprod : 0 < bu * ϑ ^ dT q * (Lu * ϑ ^ dT q') + bu * ϑ ^ dT q' * (Lu * ϑ ^ dT q) := by
    have h1 : 0 < ϑ ^ dT q := pow_pos hϑ _
    have h2 : 0 < ϑ ^ dT q' := pow_pos hϑ _
    positivity
  have h := hgap hNf z₀ r_in M H W_bg W_out V hclean₁ hθ hθ1.le hθθ w (dS p) (dS p + w)
    (min (dT q) (dT q')) (max (dT q) (dT q')) (max (dT q + w) (dT q' + w)) le_rfl
    (by omega) (by omega) hpM (by omega) hgc (huc.mul huc') hLg hLprod hgr hprod_reads hgl
    hprod_lip
  refine h.trans (le_of_eq ?_)
  ring

end

end Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
