/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D

/-!
# The covariance and the second-order bracket under the chart law of a clean ring group

Namespace `Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D`.

## What it binds

The box mean `boxProbExpect`, the coefficients `boxCoeff` of root 1977 with `boxCoeff_one`
and `tiltCoeff_two` of root 1980; the chart potential `regStapledChartNegLogDensity` of the
fibre on a punctured ring group, its relabelling `puncturedChartEquivFlatDim` onto the flat
chain and the equality of the box means under it (`boxProbExpect_punctured_eq_flatLayered`,
root 940); the response on the chart of root 1988 (`puncturedChart_response_to_outer_term`).

## What it proves

* `boxCov`, `boxBracket`: for a box potential `Q` and two functions `φ`, `V`, the covariance
  `E[φ V] − E[φ] E[V]` and the bracket
  `E[φ V²] − 2 E[φ V] E[V] − E[φ] E[V²] + 2 E[φ] E[V]²` of the box means under `Q`.
* `boxCoeff_one_eq_boxCov`, `boxCoeff_two_eq`: the coefficient of the order `1` of the box
  mean of `φ` in `V` is the covariance, and the one of the order `2` is half of the bracket.
* `puncturedChartLaw_cov_and_bracket_le`: UNDER THE CHART LAW ITSELF. For every compact
  connected simple Lie group, on the chart of a clean punctured ring group at one exterior,
  with `φ` a continuous pickup of the innermost shell bounded by `BG` and `W` a term of the
  outermost shell that is `Λ₀`-Lipschitz, bounded by `bV` and with second differences bounded
  by `cV`, both read in the chart coordinates of the ring group:
  `|boxCov chart φ W| ≤ (ε + 6 BG (s/R)³) / s` and
  `|boxBracket chart φ W| ≤ 2 (ε + 6 BG (s/R)³) / s²`, with `ε` of root 1988.

## How it is used

The second variation of the pinned block of a rung in a coarse link is
`a Cov(φ, p₂) + a² bracket(φ; p₁)` (root 1010); the chart event carries the fibre mean of the
block step to the box mean of the chart potential (roots 842, 852, 1008). This module states
the two quantities for the box mean of the chart potential, in the chart coordinates of the
ring group, with the bounds that fall geometrically in the number of the shells.

## Its strength

Every compact connected simple Lie group; the hypotheses of root 1988.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D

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

open private puncturedComponents_continuous_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

noncomputable section

/-- The covariance of two functions under the box law of `Q`. -/
def boxCov (D : ℕ) (lo hi : ℝ) (Q φ V : (Fin D → ℝ) → ℝ) : ℝ :=
  boxProbExpect D lo hi Q (fun x ↦ φ x * V x) -
    boxProbExpect D lo hi Q φ * boxProbExpect D lo hi Q V

/-- The bracket of the second order of `φ` in `V` under the box law of `Q`. -/
def boxBracket (D : ℕ) (lo hi : ℝ) (Q φ V : (Fin D → ℝ) → ℝ) : ℝ :=
  boxProbExpect D lo hi Q (fun x ↦ φ x * V x * V x) -
    2 * boxProbExpect D lo hi Q (fun x ↦ φ x * V x) * boxProbExpect D lo hi Q V -
    boxProbExpect D lo hi Q φ * boxProbExpect D lo hi Q (fun x ↦ V x * V x) +
    2 * boxProbExpect D lo hi Q φ * boxProbExpect D lo hi Q V ^ 2

/-- The coefficient of the order `1` is the covariance. -/
theorem boxCoeff_one_eq_boxCov {D : ℕ} {lo hi : ℝ} (h : lo < hi) {Q V φ : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) (hφ : Continuous φ) {a b : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b) :
    boxCoeff D lo hi Q φ V 1 = boxCov D lo hi Q φ V :=
  boxCoeff_one h hQ hV hφ ha hb

/-- The coefficient of the order `2` is half of the bracket. -/
theorem boxCoeff_two_eq {D : ℕ} {lo hi : ℝ} (h : lo < hi) {Q V φ : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) (hφ : Continuous φ) {a b : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b) :
    boxCoeff D lo hi Q φ V 2 = boxBracket D lo hi Q φ V / 2 := by
  have := isProbabilityMeasure_boxLaw (D := D) h hQ
  unfold boxCoeff
  rw [tiltCoeff_two (boxLaw D lo hi Q)
    (hφ.measurable.indicator (measurableSet_boxSet D lo hi))
    (hV.measurable.indicator (measurableSet_boxSet D lo hi))
    (abs_indicator_le h.le ha) (abs_indicator_le h.le hb)]
  rw [integral_boxLaw h.le hQ (g := fun x ↦ φ x * V x * V x) ((hφ.mul hV).mul hV)
      (G := fun x ↦ (boxSet D lo hi).indicator φ x * (boxSet D lo hi).indicator V x *
        (boxSet D lo hi).indicator V x)
      (fun x hx ↦ by simp only [indicator_of_mem hx]),
    integral_boxLaw h.le hQ (g := fun x ↦ φ x * V x) (hφ.mul hV)
      (G := fun x ↦ (boxSet D lo hi).indicator φ x * (boxSet D lo hi).indicator V x)
      (fun x hx ↦ by simp only [indicator_of_mem hx]),
    integral_boxLaw h.le hQ hV (G := (boxSet D lo hi).indicator V)
      (fun x hx ↦ indicator_of_mem hx V),
    integral_boxLaw h.le hQ hφ (G := (boxSet D lo hi).indicator φ)
      (fun x hx ↦ indicator_of_mem hx φ),
    integral_boxLaw h.le hQ (g := fun x ↦ V x * V x) (hV.mul hV)
      (G := fun x ↦ (boxSet D lo hi).indicator V x * (boxSet D lo hi).indicator V x)
      (fun x hx ↦ by simp only [indicator_of_mem hx])]
  rfl

/-- **The covariance and the bracket under the chart law of a clean punctured ring group.** -/
theorem puncturedChartLaw_cov_and_bracket_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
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
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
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
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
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
          let e := puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H
          let N_ch := regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          let chart := regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
            (a_ker * β) β W_bg W_out V
          let φ : (Fin N_ch → ℝ) → ℝ :=
            fun x ↦ G_in (flatHead D (n + 1) (fun j ↦ x (e.symm j)))
          let Wt : (Fin N_ch → ℝ) → ℝ :=
            fun x ↦ V₀ (flatOuter D (n + 1) (fun j ↦ x (e.symm j)))
          let ε := 2 * BG * (Real.exp (2 * (chainSlopeConst (κ - s * cV) ℓ_c (s * Λ₀) n *
            (Real.sqrt (D (n + 1)) * (2 * r_sf)))) - 1)
          |boxCov N_ch (-r_sf) r_sf chart φ Wt| ≤ (ε + 6 * BG * (s / R) ^ 3) / s ∧
            |boxBracket N_ch (-r_sf) r_sf chart φ Wt| ≤
              2 * ((ε + 6 * BG * (s / R) ^ 3) / s ^ 2) := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hresp⟩ := puncturedChart_response_to_outer_term L
  obtain ⟨r₂, hr₂_pos, -, -, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    D κ ℓ_c V₀ G_in Λ₀ BG bV cV R s hV₀c hV₀lip hV₀b hV₀mid hV₀mid' hΛ hcV hGc hGb
    hR hRb hs hsR hκs e N_ch chart φ Wt ε
  have hrm₁ := hrm_le.trans (min_le_left r₁ r₂)
  have hrm₂ := hrm_le.trans (min_le_right r₁ r₂)
  obtain ⟨h1, h2⟩ := hresp hNf z₀ r_in n H W_bg W_out V ha_pos ha_max hβ hrsf_pos hrplaq
    hralign hrm₁ hr_cap hcollar_cap hplaq_col halign_act hV₀c hV₀lip hV₀b hV₀mid hV₀mid' hΛ
    hcV hGc hGb hR hRb hs hsR hκs
  obtain ⟨-, hW_c, -⟩ := hconv_thm hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm₂ hplaq_col halign_act hr_cap
  obtain ⟨hB_c, hJ_c, hA_c⟩ := puncturedComponents_continuous_pasr L hNf z₀ r_in (n + 1) H
    (a_ker * β) β W_bg W_out V hW_c
  let J := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
  let A := puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
  let B₀ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
  let Qf : (Fin (flatDim D (n + 1)) → ℝ) → ℝ :=
    fun z ↦ J (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z
  let φ' : (Fin (flatDim D (n + 1)) → ℝ) → ℝ := fun z ↦ G_in (flatHead D (n + 1) z)
  let W' : (Fin (flatDim D (n + 1)) → ℝ) → ℝ := fun z ↦ V₀ (flatOuter D (n + 1) z)
  have hlt : -r_sf < r_sf := by linarith
  have hQf : Continuous Qf :=
    (hJ_c.comp (continuous_flatHead D (n + 1))).add
      (continuous_flatLayeredDensity (B := fun _ ↦ B₀) (t := 0) hB_c (n + 1) hA_c)
  have hφ' : Continuous φ' := hGc.comp (continuous_flatHead D (n + 1))
  have hW' : Continuous W' := hV₀c.comp (continuous_flatOuter D (n + 1))
  have key : ∀ g : (Fin (flatDim D (n + 1)) → ℝ) → ℝ, Continuous g →
      boxProbExpect N_ch (-r_sf) r_sf chart (fun x ↦ g (fun j ↦ x (e.symm j))) =
        boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf g := by
    intro g hg
    have hφ_c : Continuous fun x : Fin N_ch → ℝ ↦ g (fun j ↦ x (e.symm j)) :=
      hg.comp (continuous_pi fun j ↦ continuous_apply (e.symm j))
    have hrw := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
      (a_ker * β) β W_bg W_out V hW_c hφ_c
    have hcomp : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦ g (fun j ↦ z (e (e.symm j)))) = g := by
      funext z
      congr 1
      funext j
      exact congrArg z (e.apply_symm_apply j)
    exact hrw.trans (congrArg (fun q ↦ boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf q)
      hcomp)
  have E1 : boxProbExpect N_ch (-r_sf) r_sf chart (fun x ↦ φ x * Wt x) =
      boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf (fun z ↦ φ' z * W' z) :=
    key _ (hφ'.mul hW')
  have E2 : boxProbExpect N_ch (-r_sf) r_sf chart φ =
      boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' := key φ' hφ'
  have E3 : boxProbExpect N_ch (-r_sf) r_sf chart Wt =
      boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf W' := key W' hW'
  have E4 : boxProbExpect N_ch (-r_sf) r_sf chart (fun x ↦ φ x * Wt x * Wt x) =
      boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf (fun z ↦ φ' z * W' z * W' z) :=
    key _ ((hφ'.mul hW').mul hW')
  have E5 : boxProbExpect N_ch (-r_sf) r_sf chart (fun x ↦ Wt x * Wt x) =
      boxProbExpect (flatDim D (n + 1)) (-r_sf) r_sf Qf (fun z ↦ W' z * W' z) :=
    key _ (hW'.mul hW')
  have c1 : boxCoeff (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' W' 1 =
      boxCov (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' W' :=
    boxCoeff_one_eq_boxCov hlt hQf hW' hφ' (a := BG) (b := bV) (fun x _ ↦ hGb _)
      (fun x _ ↦ hV₀b _)
  have c2 : boxCoeff (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' W' 2 =
      boxBracket (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' W' / 2 :=
    boxCoeff_two_eq hlt hQf hW' hφ' (a := BG) (b := bV) (fun x _ ↦ hGb _) (fun x _ ↦ hV₀b _)
  have hcov : boxCov N_ch (-r_sf) r_sf chart φ Wt =
      boxCoeff (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' W' 1 := by
    rw [c1]
    unfold boxCov
    rw [E1, E2, E3]
  have hbr : boxBracket N_ch (-r_sf) r_sf chart φ Wt =
      2 * boxCoeff (flatDim D (n + 1)) (-r_sf) r_sf Qf φ' W' 2 := by
    rw [c2]
    unfold boxBracket
    rw [E1, E2, E3, E4, E5]
    ring
  constructor
  · rw [hcov]
    exact h1
  · rw [hbr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)

end

end Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
