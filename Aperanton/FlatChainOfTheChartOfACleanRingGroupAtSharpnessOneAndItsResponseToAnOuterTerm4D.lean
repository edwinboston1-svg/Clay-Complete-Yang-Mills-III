/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
import Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
/-!
# The flat chain of the chart of a clean ring group at a sharpness of the order one

Namespace
`Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`SharpChartConvexity` and `kappaSharpChart` of root 2132; the flat chain of shells of the chart
of a punctured ring group of root 940 (`puncturedInnerPot`, `puncturedLayerCoupling`,
`puncturedOuterPot`, `puncturedShellDim4D`), the cross constant `annulusCleanCrossConst` of its
couplings and the response on a flat chain `flatChain_response_of_second_differences`, as root
1988 binds them.

## What it proves

* `puncturedChart_flatChainConvex_sharp`: for a group with `SharpChartConvexity` (SU(2):
  `su2_sharpChartConvexity`, root 2132), under the hypotheses of the clean collar of root 940,
  with `0 < a_ker ≤ 1`, `a_ker β ≥ 4` and
  `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10¹⁸`: the chain of the chart at one exterior is
  midpoint convex with the modulus `kappaSharpChart L a_ker β`, its couplings have the cross
  constant `annulusCleanCrossConst L (a_ker β) β`, and its three components are continuous.
* `puncturedChart_response_to_outer_term_sharp`: the covariance of a pickup of the innermost
  shell with a term of the outermost shell, and the coefficient of the order two of its mean,
  with the bounds of root 1988 at `κ = kappaSharpChart L a_ker β`.

They are the two statements of root 1988 with the window `a_ker ≤ 1 / (10 ^ 17 * d ^ 2)` and
the cap `sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * d)` replaced; the proofs are those of
root 1988 with the convexity taken from the hypothesis.

## The fields it works towards

The calls of `puncturedChart_flatChainConvex` in roots 2098, 2102, 2103, 2107, 2108, 2110,
2121 and 2123 (the points of minimum and the frames of a clean ring group), which carry the
window of root 852 into `hchart` of root 2066 and the step from a rung on of root 2096: this
statement takes the place of that call at a sharpness of the order one.

## Domain of the theorems

Compact connected simple Lie groups with `SharpChartConvexity`; punctured ring groups of
`n + 2` shells with a clean collar; `0 < a_ker ≤ 1`, `a_ker β ≥ 4`.
-/

set_option autoImplicit false

namespace Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D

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
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

noncomputable section

open private puncturedComponents_continuous_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

/-- **The chain of the chart of a clean punctured ring group.** Under the hypotheses of the
    clean collar the chain of the chart at one exterior is midpoint convex with the modulus
    `kappaSharpChart`, its couplings have the cross constant `annulusCleanCrossConst`, and
    its components are continuous. -/
theorem puncturedChart_flatChainConvex_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 → 4 ≤ a_ker * β →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let J := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        let A := puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        let B₀ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        0 < κ ∧ 0 ≤ ℓ_c ∧ Continuous B₀ ∧ Continuous J ∧
          (∀ k < n + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
            A k p.1 p.2) ∧
          FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₀) 0 (n + 1) J ∧
          (∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
            (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            ∀ x x' : Fin (D k) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
            |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
              ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ := hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    D κ ℓ_c J A B₀
  have hβ : 0 ≤ β := by
    rcases le_or_gt 0 β with h | h
    · exact h
    · exfalso
      have h1 : a_ker * β ≤ a_ker * 0 := mul_le_mul_of_nonneg_left h.le ha_pos.le
      rw [mul_zero] at h1
      linarith only [h1, ha4]
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv_thm hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
    W_out V ha_pos ha_one ha4 hrsf_pos.le hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  obtain ⟨hB_c, hJ_c, hA_c⟩ := puncturedComponents_continuous_pasr L hNf z₀ r_in (n + 1) H
    (a_ker * β) β W_bg W_out V hW_c
  let e := puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H
  have hflat0 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₀) 0 (n + 1) J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out V z₁,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)),
          (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1
    dsimp only [J, A, B₀] at h1 ⊢
    linarith
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine puncturedLayerCoupling_cleanActive_crossLip_le L hNf z₀ r_in (n + 1) H
      ha_nn hβ hralign W_bg W_out V hk (fun ℓ _ h1p _ η hη σ ↦ ?_) hcollar_cap
      y y' hy hy' x x' hx hx'
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h1p⟩
    exact halign_act ℓ hact_mem η hη σ
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  exact ⟨hκ_pos, hℓ_nn, hB_c, hJ_c, hA_c, hflat0, hX⟩

/-- **The response of a pickup at the centre to a term of the outermost shell, on the chart
    of a clean punctured ring group.** -/
theorem puncturedChart_response_to_outer_term_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 → 4 ≤ a_ker * β →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let J := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        let A := puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        let B₀ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        ∀ {V₀ : (Fin (D 0) → ℝ) → ℝ} {G_in : (Fin (D (n + 1)) → ℝ) → ℝ}
          {Λ₀ BG bV cV R s : ℝ},
          Continuous V₀ →
          (∀ x y : Fin (D 0) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            |V₀ x - V₀ y| ≤ Λ₀ * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) →
          (∀ y, |V₀ y| ≤ bV) →
          MidConvexOn (D 0) (-r_sf) r_sf V₀ (-cV) →
          MidConvexOn (D 0) (-r_sf) r_sf (fun y ↦ -V₀ y) (-cV) →
          0 ≤ Λ₀ → 0 ≤ cV →
          Continuous G_in → (∀ y, |G_in y| ≤ BG) →
          0 < R → R * bV ≤ 1 / 4 → 0 < s → 2 * s ≤ R → s * cV < κ →
          |boxCoeff (flatDim D (n + 1)) (-r_sf) r_sf
                (fun z ↦ J (flatHead D (n + 1) z) +
                  flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z)
                (fun z ↦ G_in (flatHead D (n + 1) z))
                (fun z ↦ V₀ (flatOuter D (n + 1) z)) 1| ≤
              (2 * BG * (Real.exp (2 * (chainSlopeConst (κ - s * cV) ℓ_c (s * Λ₀) n *
                  (Real.sqrt (D (n + 1)) * (2 * r_sf)))) - 1) + 6 * BG * (s / R) ^ 3) / s ∧
            |boxCoeff (flatDim D (n + 1)) (-r_sf) r_sf
                (fun z ↦ J (flatHead D (n + 1) z) +
                  flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z)
                (fun z ↦ G_in (flatHead D (n + 1) z))
                (fun z ↦ V₀ (flatOuter D (n + 1) z)) 2| ≤
              (2 * BG * (Real.exp (2 * (chainSlopeConst (κ - s * cV) ℓ_c (s * Λ₀) n *
                  (Real.sqrt (D (n + 1)) * (2 * r_sf)))) - 1) + 6 * BG * (s / R) ^ 3) /
                s ^ 2 := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hchain⟩ :=
    puncturedChart_flatChainConvex_sharp L hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    D κ ℓ_c J A B₀ V₀ G_in Λ₀ BG bV cV R s hV₀c hV₀lip hV₀b hV₀mid hV₀mid' hΛ hcV hGc hGb
    hR hRb hs hsR hκs
  obtain ⟨-, hℓ_nn, hB_c, hJ_c, hA_c, hflat0, hX⟩ := hchain hNf z₀ r_in n H W_bg W_out V
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
  have hlt : -r_sf < r_sf := by linarith
  have h2rsf : r_sf - -r_sf = 2 * r_sf := by ring
  have hres := flatChain_response_of_second_differences hlt hℓ_nn hΛ hcV n hA_c hX hB_c hV₀c
    hV₀lip hV₀b hV₀mid hV₀mid' hflat0 hJ_c hGc hGb hR hRb hs hsR hκs
  rw [h2rsf] at hres
  exact hres

end

end Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
