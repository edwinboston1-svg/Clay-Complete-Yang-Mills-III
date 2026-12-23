/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
import Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
import Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D

/-!
# The one-rung shield at every outside with the screens chosen by the coarse field

Namespace `Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The one-rung conditional mean `stepSetCondExpect` of Wilson's plaquette weight with the stapled
block kernel at the sharpness `a_ker β`, over a decidable set `S` of fine links, at a coarse
field `Vc` and at every fine configuration outside; the stride groups `strideShellGroup4D` and
their cutoffs `strideAnnulusGroupCutoff4D` around a coarse site `z₀`; the regional pocket bound
of root 1008 at every outside; the two-sided ratio of a stride group (root 929); the certificate
of roots 2315 and 2321.

## What it proves

1. `strideGroups_jointRough_allOutsides_noCentre`: THE JOINT WEIGHTS OF ROUGH STRIDE GROUPS AT
   EVERY OUTSIDE, WITH NO HYPOTHESIS AT THE CENTRE BALL. For stride groups with
   `idx j + (D₀ + 2) ≤ idx (j + 1)`, a set `S` that holds the `D₀`-collars of the 3-collars of
   the groups `idx i`, `i < K`, a coarse field with plaquette deficits at most `T_c ≤ T_c_max`
   on the `(D₀ + 4)`-collars of those 3-collars, and `β ≥ β_c`: at every fine configuration and
   for `a ≤ b ≤ K`, the one-rung mean over `S` of the product of the rough functions of the
   groups `a, …, b - 1` is at most `(g exp (-(c_gain β / 4))) ^ (b - a)`. Nothing is asked of
   the coarse field, of `S` or of `g` at the ball of the radius `n + 1` around `z₀`.
2. `oneRung_strideGroups_screened_all_outsides_noCentre`: THE SHIELD, with the screens the
   groups `idx (2 i + 2)`, `i < K`: for a measurable `F` with `a₀ ≤ F ≤ b₀` that reads the
   tree-gauge values of the blocks within `n + 3` of `z₀` there is `c` with
   `|stepSetCondExpect S F Vc U - c| ≤ (b₀ - a₀)/2 · rate ^ K` at every `U`,
   `rate = p + 2 exp δ_max (screenB δ_max + screenA δ_max p)`, `p = g exp (-(c_gain β / 4))`.
   Nothing is asked of the coarse field at the centre.
3. `screenIdx`, `screenIdx_even`, `screenIdx_odd`, `screenIdx_step`, `exists_screenFamily`: a
   finite set `Q` of stride indices, each at least `3 (D₀ + 2)` and any two at least
   `2 (D₀ + 2)` apart, is the set of the even places from two on of a family of stride indices
   with the spacing `D₀ + 2`.
4. `oneRung_shield_of_screens_chosen_by_the_coarse_field`: THE COUNT FORM. For EVERY finite set
   `Q` of such stride indices at whose groups the coarse field has plaquette deficits at most
   `T_c` (on the `(D₀ + 4)`-collars of the 3-collars), a set `S` that holds the non-tree links of
   the blocks within `ρS` of `z₀`, with `q (n + 9) + n + 4 + D₀ ≤ ρS` for `q ∈ Q`: there is `c`
   with `|stepSetCondExpect S F Vc U - c| ≤ (b₀ - a₀)/2 · rate ^ Q.card` at every `U`. The set
   `Q` may depend on the coarse field: at a coarse field with irregular plaquettes the bound
   holds with the number of the screens it leaves smooth.

## The row

Root 1202 (`oneRung_strideGroups_productShield_all_outsides`) holds the product over every
third stride group at every two outsides, for a coarse field that is ALSO smooth on the collar
of the centre ball, and for the groups `idx 0, …, idx (3 J - 1)` of one family: its weights are
those of root 1008, whose statement asks the centre ball for its second conclusion. The proof
of the first conclusion of root 1008 does not read the centre ball; statement 1 is that proof
with the three hypotheses at the centre taken out (the private statements of root 1008 are
used as they stand). Statement 2 is the shield from it through the certificate of roots 2315
and 2321, and statement 4 puts it in the form a mean over coarse fields takes: a bound at
every coarse field, in the number of the screens at which that field is smooth.

## The constant at the values its hypotheses force

The rate of one screen is `p + 2 exp δ (screenB δ + screenA δ p)`: `5 p` at `δ = 0`, about
`6 δ + 5 p` for small `δ` and `p`, `0.6285` at `δ = 0.05`, `p = 0.05`. The number `g` bounds the
numbers of blocks of the 3-collars of the screens, of the order of the cube of their radius
times their thickness: `p ≤ 1/2` asks radii below `exp (c_gain β / 12)` up to constants. The
chart constant `δ` of a screen of the radius `ρ` and the thickness `n` holds the dimension of
its shell, of the order `ρ ^ 3`, times a power `q ^ (n / 2)`: `δ ≤ δ_max` asks a thickness of
the order of `log ρ`. So a ball of the radius `ρS` holds at most of the order of
`ρS / log ρS` screens.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), in the form of the bundle `CoverSubExpMGFLayer2AHyp`: the part `Φ - P Φ` of the cell
field, `(P Φ)(U)` the mean under the block kernel at `U` of the one-rung mean of `Φ`. Its ball
conditional mean at a fine exterior is a mean over the coarse field of the difference of two
one-rung means, which statement 4 bounds at every coarse field by the number of its smooth
screens.

## The controls

With `Q` empty the bound of statement 4 is `(b₀ - a₀)/2`. With the hypotheses at the centre
put back, statement 2 is the scratch text of the set 1223wp, which was not entered (root 1202
holds that case). The spacing `2 (D₀ + 2)` of statement 4 is the one the spacers of statement
2 ask: a set `Q` with two indices `D₀ + 2` apart is not admitted.

## Domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_c`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D
open Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D

open private choose_shield_radii_oswp3 from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private badRegionSet_oswp3 from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private badRegionInd_oswp3 from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private badRegionInd_props_oswp3 from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private badRegionInd_readsTreeGaugeOn_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private disjointRegNonTreeSlices_stepSetCondExpect_prod_le_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

/-! ## Section 1. The joint weights of rough stride groups, with no hypothesis at the centre -/

/-- **THE JOINT WEIGHTS OF ROUGH STRIDE GROUPS AT EVERY OUTSIDE, WITH NO HYPOTHESIS AT THE
    CENTRE BALL.** The first conclusion of
    `strideGroups_jointRough_allOutsides_freeOfSlice_le_pow` of root 1008, whose proof does not
    read the ball around the centre. -/
theorem strideGroups_jointRough_allOutsides_noCentre
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {r_sf r_plaq r_align : ℝ}
    (hrsf_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hrplaq_pos : 0 < r_plaq) (hralign_pos : 0 < r_align) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ} (_hg_nn : 0 ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ n (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (U : Link4D Nf → G) (a b : ℕ), a ≤ b → b ≤ K →
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              (roughRangeProd
                (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align)
                a b) Vc U ≤
            (g * Real.exp (-(c_gain * β / 4))) ^ (b - a) := by
  have hlog_pos : 0 < frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    frobLogRadius_pos (carrierRange L) (isClosed_carrierRange L)
  let b_rad : ℝ := min (frobLogRadius (carrierRange L) (isClosed_carrierRange L) / 2)
    (min (r_sf / 2) (min (2 * r_plaq / 7) (r_align / 5)))
  have hb_pos : 0 < b_rad := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  let δ_f : ℝ := b_rad ^ 2 / 9000
  let δ_w : ℝ := 300 * δ_f
  have hδf_pos : 0 < δ_f := by dsimp [δ_f]; positivity
  have hδw_pos : 0 < δ_w := by dsimp [δ_w]; positivity
  have hgap_lt : 256 * δ_f < δ_w := by dsimp [δ_w]; linarith only [hδf_pos]
  have hsq_le : Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ b_rad := by
    rw [Real.sqrt_le_left hb_pos.le]
    have heq : 6112 * δ_f + 8 * δ_w = (8512 / 9000 : ℝ) * b_rad ^ 2 := by
      dsimp only [δ_w, δ_f]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg b_rad)).trans_eq (one_mul _)
  have hdel_lt : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    hsq_le.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hlog_pos]))
  have hrsf_b : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf := by
    have h1 : b_rad ≤ r_sf / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hsq_le, h1]
  have hrplaq_b : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq := by
    have h1 : b_rad ≤ 2 * r_plaq / 7 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [hsq_le, h1]
  have hralign_b : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align := by
    have h1 : b_rad ≤ r_align / 5 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [hsq_le, h1]
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hpkt⟩ :=
    badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 L ha_pos ha_max hδf_pos hgap_lt
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx hstep K g hg_nn hg S _ hS Vc T_c hTc_nn hTc_le hVc β hβ U a b _ hbK
  let Γ_s : ℕ → Finset (Site4D Nc) :=
    fun i ↦ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))
  let q_eff : ℝ := Real.exp (-(c_gain * β / 4)) / 2
  have hp_nn : 0 ≤ g * (2 * q_eff) := by positivity
  have hidx_mono : ∀ {i j : ℕ}, i < j → idx i + (D₀ + 2) ≤ idx j := by
    intro i j hij
    induction hij with
    | refl => exact hstep i
    | @step m _ ih => exact ih.trans ((Nat.le_add_right (idx m) (D₀ + 2)).trans (hstep m))
  have hpt_i : ∀ i < K, ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (regNonTreeLinkSet hNf (regCollarBlocks Nc D₀ (Γ_s i)))
        (badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s i)) Vc U' ≤ g * (2 * q_eff) :=
    fun i hi U' ↦ by
      obtain ⟨q', _, h2q', hbd'⟩ := hpkt hNf (Γ_s i)
        (regNonTreeLinkSet hNf (regCollarBlocks Nc D₀ (Γ_s i)))
        (fun _ hnt he ↦ ⟨hnt, he⟩) Vc hTc_nn hTc_le (hVc i hi) hβ U'
      have h2 : 2 * q' ≤ 2 * q_eff := by dsimp [q_eff]; linarith only [h2q']
      exact hbd'.trans (mul_le_mul (hg i hi) h2 (by positivity) hg_nn)
  let χ : ℕ → (Link4D Nf → G) → ℝ :=
    fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ n (idx i) Vc r_sf r_plaq r_align
  have hχ_mr := fun i : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n (idx i) Vc
    hrsf_pos hr_lt r_plaq r_align
  have h1_sub_χ_le : ∀ (i : ℕ) (U' : Link4D Nf → G),
      1 - χ i U' ≤ badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s i) U' := fun i U' ↦ by
    by_cases hU' : U' ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc (Γ_s i)
    · dsimp only [badRegionInd_oswp3]
      rw [Set.indicator_of_mem hU']
      linarith [((hχ_mr i).2 U').1]
    · have h1 := strideAnnulusGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n (idx i)
        hδf_pos hδw_pos hdel_lt hrsf_b hrplaq_b hralign_b Vc U'
        (fun w hw hbw ↦ hU' ⟨w, hw, hbw⟩)
      dsimp only [χ]; rw [h1, sub_self]
      exact (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s i)).2.2.1 U' |>.1
  have he : g * (2 * q_eff) = g * Real.exp (-(c_gain * β / 4)) := by
    dsimp only [q_eff]
    ring
  rw [← he]
  let m := b - a
  let Λ_f : Fin m → Finset (Site4D Nc) :=
    fun j ↦ regCollarBlocks Nc D₀ (Γ_s (a + j.1))
  let ρ_f : Fin m → (Link4D Nf → G) → ℝ :=
    fun j ↦ badRegionInd_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))
  have hprod_le : ∀ U' : Link4D Nf → G,
      roughRangeProd χ a b U' ≤ ∏ j : Fin m, ρ_f j U' := fun U' ↦ by
    have hrw : roughRangeProd χ a b U' = ∏ j : Fin m, (1 - χ (a + j.1) U') := by
      unfold roughRangeProd
      let emb : Fin m ↪ ℕ := ⟨fun j : Fin m ↦ a + j.1,
        fun j₁ j₂ (h : a + j₁.1 = a + j₂.1) ↦ Fin.ext (Nat.add_left_cancel h)⟩
      have hbij : Finset.Ico a b = Finset.univ.map emb := by
        ext t
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨fun ht ↦ ⟨⟨t - a, by have := ht.1; have := ht.2; dsimp only [m]; omega⟩, ?_⟩,
          fun ⟨j, hj⟩ ↦ ?_⟩
        · change a + (t - a) = t
          have := ht.1; omega
        · change a + j.1 = t at hj
          subst hj
          exact ⟨Nat.le_add_right a j.1, by have h := j.2; dsimp only [m] at h; omega⟩
      rw [hbij, Finset.prod_map]; rfl
    rw [hrw]
    exact Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr ((hχ_mr (a + j.1)).2 U').2)
      (fun j _ ↦ h1_sub_χ_le (a + j.1) U')
  have hrr := roughRangeProd_measurable_and_range χ a b (fun i _ _ ↦ (hχ_mr i).1)
    (fun i _ _ ↦ (hχ_mr i).2)
  have hρprod_m : Measurable (fun U' ↦ ∏ j : Fin m, ρ_f j U') :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.1
  have hρprod_b : ∀ U', |∏ j : Fin m, ρ_f j U'| ≤ 1 := fun U' ↦ by
    have h0 : 0 ≤ ∏ j : Fin m, ρ_f j U' := Finset.prod_nonneg fun j _ ↦
      (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U' |>.1
    have h1 : (∏ j : Fin m, ρ_f j U') ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦
        (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U' |>.1)
        (fun j _ ↦ (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U' |>.2)
    rw [abs_of_nonneg h0]; exact h1
  have hmono := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
    hrr.1 hρprod_m (B₁ := 1) (fun U' ↦ by rw [abs_of_nonneg (hrr.2 U').1]; exact (hrr.2 U').2)
    hρprod_b hprod_le Vc U
  refine hmono.trans (disjointRegNonTreeSlices_stepSetCondExpect_prod_le_oswp3 G hNf
    L.carrier.continuous_wilsonPlaq (a_ker * β) β S Vc hp_nn m Λ_f ρ_f
    (fun j e he ↦ hS (a + j.1) (by have := j.2; omega) e he.1 he.2)
    (fun j₁ j₂ hne ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀
          (hidx_mono (Nat.add_lt_add_left hlt a))
      · exact (pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z₀ n D₀
          (hidx_mono (Nat.add_lt_add_left hgt a))).symm)
    (fun j ↦ (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.1)
    (fun j U' ↦ (badRegionInd_props_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).2.2.1 U')
    (fun j ↦ (badRegionInd_readsTreeGaugeOn_oswp3 L hNf δ_f δ_w Vc (Γ_s (a + j.1))).mono
      fun w hw ↦ regCollarBlocks_mono (Γ_s (a + j.1)) hD₀_pos hw)
    (fun j U' ↦ hpt_i (a + j.1) (by have := j.2; omega) U') U)

/-! ## Section 2. Runs and range products -/

/-- The run of `d` screens from `l` is the range product from `l` to `l + d`. -/
theorem runFrom_eq_roughRangeProd {Ω : Type*} (χ : ℕ → Ω → ℝ) :
    ∀ (d l : ℕ), runFrom χ l d = roughRangeProd χ l (l + d) := by
  intro d
  induction d with
  | zero =>
    intro l
    funext x
    rw [runFrom_zero_apply]
    unfold roughRangeProd
    rw [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
  | succ d ih =>
    intro l
    funext x
    rw [runFrom_succ_apply, ih (l + 1)]
    unfold roughRangeProd
    have e : l + 1 + d = l + (d + 1) := by omega
    rw [e, Finset.prod_eq_prod_Ico_succ_bot (by omega : l < l + (d + 1))]

/-- The weights of a constant sequence. -/
theorem wFrom_const (p : ℝ) : ∀ (d l : ℕ), wFrom (fun _ ↦ p) l d = p ^ d := by
  intro d
  induction d with
  | zero =>
    intro l
    rw [pow_zero]
    rfl
  | succ d ih =>
    intro l
    have e : wFrom (fun _ ↦ p) l (d + 1) = p * wFrom (fun _ ↦ p) (l + 1) d := rfl
    rw [e, ih (l + 1), pow_succ']

/-- The bounded measurable functions that read the tree-gauge values of the region
    `2 i + 2`. -/
abbrev innerAt {G : Type*} [Group G] [MeasurableSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (n : ℕ) (idx : ℕ → ℕ) (i : ℕ) (Y : (Link4D Nf → G) → ℝ) : Prop :=
  Measurable Y ∧ (∃ B : ℝ, ∀ U, |Y U| ≤ B) ∧
    ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2)) Y

/-! ## Section 3. The shield at every outside, with no hypothesis at the centre -/

/-- **THE SHIELD AT EVERY OUTSIDE WITH THE PRODUCT OF THE SCREEN RATES, WITH NO HYPOTHESIS AT
    THE CENTRE BALL.** -/
theorem oneRung_strideGroups_screened_all_outsides_noCentre
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ} (_hg_nn : 0 ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx (2 * i + 2)))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx (2 * K + 2) e → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ n (idx (2 * i + 2)))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx (2 * i + 2)))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (F : (Link4D Nf → G) → ℝ) {a₀ b₀ δ_max : ℝ}
        (_hF_m : Measurable F) (_hab : a₀ ≤ b₀) (_hFb : ∀ U, a₀ ≤ F U ∧ F U ≤ b₀)
        (_hF_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) F)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ i < K,
          let r_in := idx (2 * i + 2) * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hhalf : g * Real.exp (-(c_gain * β / 4)) ≤ 1 / 2),
        ∃ c : ℝ, ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S F Vc U
              - c| ≤
            (b₀ - a₀) / 2 *
              (g * Real.exp (-(c_gain * β / 4)) + 2 * Real.exp δ_max *
                (screenB δ_max + screenA δ_max * (g * Real.exp (-(c_gain * β / 4))))) ^ K := by
  obtain ⟨_, _, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
      _, _, _, _, _, hann_w⟩ := choose_shield_radii_oswp3 L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_noCentre L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c,
    hrsf_pos, hrm100, hrplaq_pos, hralign_pos, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep K g hg_nn hg S _ hS_nest hS
    Vc T_c hTc_nn hTc_le hVc β hβ F a₀ b₀ δ_max hF_m hab hFb hF_reads hδ_max hδ_le hhalf
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = g * Real.exp (-(c_gain * β / 4)) := ⟨_, rfl⟩
  rw [← hp] at hhalf ⊢
  have hp_nn : 0 ≤ p := by
    rw [hp]
    exact mul_nonneg hg_nn (Real.exp_pos _).le
  have hr0 : 0 ≤ (b₀ - a₀) / 2 := by linarith
  have hA0 : 0 ≤ screenA δ_max := by
    unfold screenA
    positivity
  have hB0 : 0 ≤ screenB δ_max := by
    unfold screenB
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ_max)) (by positivity)
  have h0_1 : 1 ≤ idx 0 := by omega
  have hinc : ∀ j : ℕ, idx j < idx (j + 1) := fun j ↦ by
    have := hstep j
    omega
  have hinc' : ∀ j : ℕ, idx j + 1 ≤ idx (j + 1) := fun j ↦ hinc j
  have hs2 : ∀ j : ℕ, idx j + 2 ≤ idx (j + 2) := fun j ↦ by
    have s1 := hstep j
    have s2 : idx (j + 1) + (D₀ + 2) ≤ idx (j + 2) := hstep (j + 1)
    omega
  let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
  have hmono_seq := nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0_1 hinc
  have hreg : ∀ {m m' : ℕ}, m ≤ m' → ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m →
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m' :=
    fun {m m'} hm w hw ↦ (nested_of_step S_seq hmono_seq hm w.1 ⟨w.2, hw⟩).2
  -- the regions `m + 2` are balls
  have hmemR : ∀ (m : ℕ) (z : Site4D Nc),
      z ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (m + 2) ↔
        siteInfDist z₀ z ≤ idx m * (n + 9) + n + 3 := fun m z ↦
    ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩⟩
  have hΛ_inner : ∀ i : ℕ, ∀ z ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2),
      siteInfDist z₀ z + 2 < idx (2 * i + 2) * (n + 9) := by
    intro i z hz
    have h1 := (hmemR (2 * i) z).mp hz
    have h3 := Nat.mul_le_mul_right (n + 9) (hs2 (2 * i))
    rw [Nat.add_mul] at h3
    omega
  have hregsub : ∀ i : ℕ, nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2 + 1) := by
    intro i z hz
    have h1 := (hmemR (2 * i) z).mp hz
    have h4 := Nat.mul_le_mul_right (n + 9) (hinc' (2 * i))
    rw [Nat.add_mul] at h4
    have e : 2 * i + 2 + 1 = 2 * i + 1 + 2 := by omega
    rw [e]
    exact (hmemR (2 * i + 1) z).mpr (by omega)
  have hcollarR : ∀ i : ℕ,
      regCollarBlocks Nc 2 (nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2)) ⊆
        nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2 + 1) := by
    intro i z hz
    obtain ⟨_, x, hx, hzx⟩ := Finset.mem_filter.mp hz
    have h1 := (hmemR (2 * i) x).mp hx
    have h2 := siteInfDist_triangle z₀ x z
    rw [siteInfDist_symm z x] at hzx
    have h4 := Nat.mul_le_mul_right (n + 9) (hinc' (2 * i))
    rw [Nat.add_mul] at h4
    have e : 2 * i + 2 + 1 = 2 * i + 1 + 2 := by omega
    rw [e]
    exact (hmemR (2 * i + 1) z).mpr (by omega)
  -- the tower: the slices up to `2 K + 2`, then the wide slice
  let S' : ℕ → Link4D Nf → Prop := fun m e ↦ if m ≤ 2 * K + 2 then S_seq m e else S e
  let hdecS' : ∀ m, DecidablePred (S' m) :=
    fun m e ↦ by dsimp only [S']; exact inferInstance
  have hS'_mono : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S' (m + 1) e := fun m e hm ↦ by
    dsimp only [S'] at hm ⊢
    by_cases h1 : m + 1 ≤ 2 * K + 2
    · have h0m : m ≤ 2 * K + 2 := Nat.le_of_succ_le h1
      simp only [h0m, h1, ↓reduceIte] at hm ⊢
      exact hmono_seq m e hm
    · simp only [h1, ↓reduceIte]
      by_cases h0m : m ≤ 2 * K + 2
      · simp only [h0m, ↓reduceIte] at hm
        have heq : m = 2 * K + 2 := by omega
        rw [heq] at hm
        exact hS_nest e hm
      · simp only [h0m, ↓reduceIte] at hm
        exact hm
  have hS'_top : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S e := fun m e hm ↦ by
    dsimp only [S'] at hm
    by_cases h0m : m ≤ 2 * K + 2
    · simp only [h0m, ↓reduceIte] at hm
      exact hS_nest e (nested_of_step S_seq hmono_seq h0m e hm)
    · simp only [h0m, ↓reduceIte] at hm
      exact hm
  let T := stepSetClassTower G L.carrier.continuous_wilsonPlaq (a_ker * β) β Vc
    S' hS'_mono S hS'_top (canonicalFineField hNf Vc)
  have hTEseq : ∀ m, m ≤ 2 * K + 2 → ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E m f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m)) f Vc U' :=
    fun m hm f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S' m)
      (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m))
      (fun e ↦ by
        dsimp only [S']
        simp only [hm, ↓reduceIte]
        exact Iff.rfl) f Vc U'
  have hTEtop : ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E (2 * K + 3) f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f Vc U' :=
    fun f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β
      (S' (2 * K + 3)) S
      (fun e ↦ by
        have hnot : ¬ (2 * K + 3 ≤ 2 * K + 2) := by omega
        dsimp only [S']; simp only [hnot, ↓reduceIte]) f Vc U'
  -- the screens
  let χ : ℕ → (Link4D Nf → G) → ℝ := fun i ↦
    strideAnnulusGroupCutoff4D L hNf z₀ n (idx (2 * i + 2)) Vc r_sf r_plaq r_align
  have hχ_mr := fun i : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n
    (idx (2 * i + 2)) Vc hrsf_pos hrm_lt r_plaq r_align
  have hχ_adm : ∀ i : ℕ, T.Adm (χ i) := fun i ↦
    ⟨(hχ_mr i).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr i).2 U').1]; exact ((hχ_mr i).2 U').2⟩
  have hχ_reads : ∀ i : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (2 * i + 2 + 2)) (χ i) :=
    fun i _ _ h ↦ (hann_w hNf z₀ n h0_1 hinc (2 * i + 2) Vc (fun _ ↦ (0 : ℝ))
      (S_seq (2 * i + 2 + 2)) ha_max hβ_nn measurable_const (BF := 0)
      (fun _ ↦ le_of_eq abs_zero) (fun _ ↦ le_rfl) (fun _ ↦ rfl) (fun _ he ↦ he)).2.2.1 h
  -- the class of the inner functions
  have hI_add : ∀ (i : ℕ) (Y Z : (Link4D Nf → G) → ℝ), innerAt hNf z₀ n idx i Y →
      innerAt hNf z₀ n idx i Z → innerAt hNf z₀ n idx i (fun x ↦ Y x + Z x) := by
    intro i Y Z hY hZ
    obtain ⟨B₁, h₁⟩ := hY.2.1
    obtain ⟨B₂, h₂⟩ := hZ.2.1
    refine ⟨hY.1.add hZ.1,
      ⟨B₁ + B₂, fun U ↦ (abs_add_le _ _).trans (add_le_add (h₁ U) (h₂ U))⟩,
      fun U₁ U₂ h ↦ ?_⟩
    have e1 : Y U₁ = Y U₂ := hY.2.2 U₁ U₂ h
    have e2 : Z U₁ = Z U₂ := hZ.2.2 U₁ U₂ h
    change Y U₁ + Z U₁ = Y U₂ + Z U₂
    rw [e1, e2]
  have hI_mul : ∀ (i : ℕ) (Y Z : (Link4D Nf → G) → ℝ), innerAt hNf z₀ n idx i Y →
      innerAt hNf z₀ n idx i Z → innerAt hNf z₀ n idx i (fun x ↦ Y x * Z x) := by
    intro i Y Z hY hZ
    obtain ⟨B₁, h₁⟩ := hY.2.1
    obtain ⟨B₂, h₂⟩ := hZ.2.1
    refine ⟨hY.1.mul hZ.1, ⟨|B₁| * |B₂|, fun U ↦ ?_⟩, hY.2.2.mul hZ.2.2⟩
    rw [abs_mul]
    exact mul_le_mul ((h₁ U).trans (le_abs_self B₁)) ((h₂ U).trans (le_abs_self B₂))
      (abs_nonneg _) (abs_nonneg _)
  have hI_mono : ∀ (i : ℕ) (Y : (Link4D Nf → G) → ℝ), innerAt hNf z₀ n idx i Y →
      innerAt hNf z₀ n idx (i + 1) Y := fun i Y hY ↦
    ⟨hY.1, hY.2.1, hY.2.2.mono fun w hw ↦ hreg (by omega) w hw⟩
  have hfI : innerAt hNf z₀ n idx 0 F :=
    ⟨hF_m, ⟨max |a₀| |b₀|, fun U ↦ abs_le_max_abs_abs (hFb U).1 (hFb U).2⟩,
      hF_reads.mono fun w hw ↦ hreg (by omega) w hw⟩
  have hχI : ∀ i : ℕ, innerAt hNf z₀ n idx (i + 1) (χ i) := fun i ↦
    ⟨(hχ_mr i).1, ⟨1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr i).2 U').1]; exact ((hχ_mr i).2 U').2⟩,
      (hχ_reads i).mono fun w hw ↦ hreg (by omega) w hw⟩
  -- the rule that takes a screen out of an inner mean
  have hpull : ∀ k < K, True → ∀ Y : (Link4D Nf → G) → ℝ, innerAt hNf z₀ n idx k Y → ∀ ω,
      T.E (2 * (k + 1) + 2) (fun x ↦ T.E (2 * k + 2) Y x * χ k x) ω =
        T.E (2 * (k + 1) + 2) (fun x ↦ Y x * χ k x) ω := by
    intro k hk _ Y hY ω
    have hYa : T.Adm Y := ⟨hY.1, hY.2.1⟩
    have hpt : (fun x ↦ T.E (2 * k + 2) Y x * χ k x) =
        T.E (2 * k + 2) (fun x ↦ Y x * χ k x) := by
      funext x
      rw [hTEseq (2 * k + 2) (by omega) (fun x ↦ Y x * χ k x) x,
        hTEseq (2 * k + 2) (by omega) Y x]
      exact ((stepSetCondExpect_mul_strideCutoff_of_inner L hNf z₀ n (idx (2 * k + 2)) Vc
        r_sf r_plaq r_align L.carrier.wilsonPlaq (a_ker * β) β
        (nestedBallAnnulusBlockRegion4D z₀ n idx (2 * k + 2)) (hΛ_inner k) Y x).trans
        (mul_comm _ _)).symm
    rw [hpt]
    exact T.E_tower (by omega) (T.adm_mul hYa (hχ_adm k)) ω
  -- the two-sided ratio of a screen for the mean of an inner function
  have hratio : ∀ k < K, True → ∀ Y : (Link4D Nf → G) → ℝ, innerAt hNf z₀ n idx k Y →
      (∀ x, 0 ≤ T.E (2 * k + 2) Y x) →
      ∃ u : ℝ, 0 ≤ u ∧
        (∀ ω, Real.exp (-δ_max) * u * T.E (2 * (k + 1) + 2) (χ k) ω ≤
          T.E (2 * (k + 1) + 2) (fun x ↦ Y x * χ k x) ω) ∧
        (∀ ω, T.E (2 * (k + 1) + 2) (fun x ↦ Y x * χ k x) ω ≤
          Real.exp δ_max * u * T.E (2 * (k + 1) + 2) (χ k) ω) := by
    intro k hk _ Y hY hnn
    have hYa : T.Adm Y := ⟨hY.1, hY.2.1⟩
    obtain ⟨hFm, BF, hBF⟩ := T.adm_E (2 * k + 2) hYa
    have hF_reads' : ReadsTreeGaugeOn hNf
        (nestedBallAnnulusBlockRegion4D z₀ n idx (2 * k + 2 + 1)) (T.E (2 * k + 2) Y) := by
      have h := readsTreeGaugeOn_stepSetCondExpect_regNonTree G hNf
        L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj (a_ker * β) β
        (hcollarR k) (hregsub k) hY.2.2 Vc
      have e : T.E (2 * k + 2) Y = fun U ↦
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (2 * k + 2)))
            Y Vc U := funext fun U ↦ hTEseq (2 * k + 2) (by omega) Y U
      rw [e]
      exact h
    have hsub : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ n idx (2 * k + 2 + 2) e →
          S' (2 * (k + 1) + 2) e := fun e he ↦ by
      have hle : 2 * (k + 1) + 2 ≤ 2 * K + 2 := by omega
      have e3 : 2 * (k + 1) + 2 = 2 * k + 2 + 2 := by omega
      dsimp only [S']
      simp only [hle, ↓reduceIte]
      rw [e3]
      exact he
    obtain ⟨_, _, _, _, μ, hμ_nn, hμ_bd⟩ := hann_w hNf z₀ n h0_1 hinc (2 * k + 2) Vc
      (T.E (2 * k + 2) Y) (S' (2 * (k + 1) + 2)) ha_max hβ_nn hFm hBF hnn
      (fun h ↦ hF_reads' _ _ h) hsub
    have hE_nn : ∀ ω, 0 ≤ T.E (2 * (k + 1) + 2) (χ k) ω := fun ω ↦
      T.E_nonneg (2 * (k + 1) + 2) (hχ_adm k) (fun x ↦ ((hχ_mr k).2 x).1) ω
    refine ⟨μ, hμ_nn, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · have h : Real.exp (-δ_max) * μ * T.E (2 * (k + 1) + 2) (χ k) ω ≤
          T.E (2 * (k + 1) + 2) (fun x ↦ T.E (2 * k + 2) Y x * χ k x) ω :=
        (twoSided_weaken (hδ_le k hk) hμ_nn (hE_nn ω) (hμ_bd ω)).1
      rw [hpull k hk trivial Y hY ω] at h
      exact h
    · have h : T.E (2 * (k + 1) + 2) (fun x ↦ T.E (2 * k + 2) Y x * χ k x) ω ≤
          Real.exp δ_max * μ * T.E (2 * (k + 1) + 2) (χ k) ω :=
        (twoSided_weaken (hδ_le k hk) hμ_nn (hE_nn ω) (hμ_bd ω)).2
      rw [hpull k hk trivial Y hY ω] at h
      exact h
  -- the weights of the runs at every outside
  have hstep' : ∀ j : ℕ, idx (2 * j + 2) + (D₀ + 2) ≤ idx (2 * (j + 1) + 2) := fun j ↦ by
    have s1 : idx (2 * j + 2) + (D₀ + 2) ≤ idx (2 * j + 3) := hstep (2 * j + 2)
    have s2 : idx (2 * j + 3) + (D₀ + 2) ≤ idx (2 * j + 4) := hstep (2 * j + 3)
    have e : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
    rw [e]
    omega
  have hrunU : ∀ (U : Link4D Nf → G) (l d : ℕ), l + d ≤ K →
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
        (runFrom χ l d) Vc U ≤ p ^ d := by
    intro U l d hld
    have h1 := hjrw hNf z₀ n (idx := fun i ↦ idx (2 * i + 2)) hstep' K hg_nn hg S hS Vc
      hTc_nn hTc_le hVc hβ U l (l + d) (Nat.le_add_right l d) hld
    rw [Nat.add_sub_cancel_left] at h1
    rw [runFrom_eq_roughRangeProd χ d l, hp]
    exact h1
  have hrunG : ∀ l d, l + d ≤ K → T.globalE (runFrom χ l d) ≤ wFrom (fun _ ↦ p) l d :=
    fun l d hld ↦ by
      rw [wFrom_const p d l]
      exact hrunU (canonicalFineField hNf Vc) l d hld
  have hhalfG : ∀ k < K, True → (1 / 2 : ℝ) ≤ T.globalE (χ k) := by
    intro k hk _
    have h1 : T.globalE (runFrom χ k 1) ≤ p ^ 1 :=
      hrunU (canonicalFineField hNf Vc) k 1 (by omega)
    have e : runFrom χ k 1 = fun x ↦ 1 - χ k x := by
      funext x
      change (1 - χ k x) * runFrom χ (k + 1) 0 x = 1 - χ k x
      rw [runFrom_zero_apply, mul_one]
    rw [e, pow_one, T.globalE_sub (T.adm_const 1) (hχ_adm k), T.globalE_const] at h1
    linarith
  have hlev : ∀ k : ℕ, 2 * k + 2 ≤ 2 * (k + 1) + 2 := fun k ↦ by omega
  obtain ⟨c, _, hcert⟩ := classTower_screened_certificate T (fun i ↦ 2 * i + 2) hlev
    (innerAt hNf z₀ n idx) (fun _ _ h ↦ ⟨h.1, h.2.1⟩)
    (fun _ c ↦ ⟨measurable_const, ⟨|c|, fun _ ↦ le_rfl⟩, fun _ _ _ ↦ rfl⟩)
    hI_add hI_mul hI_mono hfI hab hFb χ hχI (fun i x ↦ (hχ_mr i).2 x) hδ_max
    (fun _ ↦ True) (fun _ ↦ p) (fun _ ↦ hp_nn) K
    (fun _ _ h ↦ absurd trivial h) hpull hratio hhalfG hrunG
  refine ⟨c, fun U ↦ ?_⟩
  have hfa : T.Adm F := ⟨hfI.1, hfI.2.1⟩
  have hbound : |T.E (2 * K + 3) F U - c| ≤
      screenQ ((b₀ - a₀) / 2) (screenA δ_max) (screenB δ_max) (fun _ ↦ p)
        (screenU δ_max (fun _ ↦ True) (fun _ ↦ p) ((b₀ - a₀) / 2)) K :=
    functional_abs_sub_le_of_cert T (fun f ↦ T.E (2 * K + 3) f U)
      (fun hf hg ↦ T.E_add (2 * K + 3) hf hg U) (fun c _ hf ↦ T.E_smul (2 * K + 3) c hf U)
      (fun hf hg h ↦ T.E_mono (2 * K + 3) hf hg h U) (fun c ↦ T.E_const (2 * K + 3) c U)
      (2 * K + 2) (fun hg ↦ T.E_tower (by omega) hg U) hχ_adm (fun i x ↦ (hχ_mr i).2 x)
      hr0 hA0 hB0 K
      (fun j _ ↦ screenU_nonneg hδ_max (fun _ ↦ True) (fun _ ↦ hp_nn) hr0 j)
      (fun l d hld ↦ by
        rw [wFrom_const p d l]
        exact (hTEtop (runFrom χ l d) U).le.trans (hrunU U l d (by omega)))
      hfa hcert
  have hQ := screenQ_screenU_le δ_max (fun _ ↦ True) (w := fun _ ↦ p) (fun _ ↦ hp_nn)
    ((b₀ - a₀) / 2) K
  have hprod : ∏ i ∈ Finset.range K, screenRate δ_max (fun _ ↦ True) (fun _ ↦ p) i =
      (p + 2 * Real.exp δ_max * (screenB δ_max + screenA δ_max * p)) ^ K := by
    simp [screenRate]
  rw [hprod] at hQ
  rw [← hTEtop F U]
  exact hbound.trans hQ

/-! ## Section 4. The screens chosen by the coarse field -/

/-- The stride indices that carry the screens `qf 0 < qf 1 < …` at the even places from two
    on, with one spacer before each. -/
def screenIdx (D₀ : ℕ) (qf : ℕ → ℕ) : ℕ → ℕ
  | 0 => D₀ + 2
  | 1 => 2 * (D₀ + 2)
  | m + 2 => if m % 2 = 0 then qf (m / 2) else qf (m / 2) + (D₀ + 2)

theorem screenIdx_zero (D₀ : ℕ) (qf : ℕ → ℕ) : screenIdx D₀ qf 0 = D₀ + 2 := rfl

theorem screenIdx_add_two (D₀ : ℕ) (qf : ℕ → ℕ) (m : ℕ) :
    screenIdx D₀ qf (m + 2) = if m % 2 = 0 then qf (m / 2) else qf (m / 2) + (D₀ + 2) := rfl

/-- The even places from two on carry the screens. -/
theorem screenIdx_even (D₀ : ℕ) (qf : ℕ → ℕ) (i : ℕ) :
    screenIdx D₀ qf (2 * i + 2) = qf i := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  rw [screenIdx_add_two]
  simp only [h1, ↓reduceIte, h2]

/-- The odd places from three on are the spacers. -/
theorem screenIdx_odd (D₀ : ℕ) (qf : ℕ → ℕ) (i : ℕ) :
    screenIdx D₀ qf (2 * i + 3) = qf i + (D₀ + 2) := by
  have e : 2 * i + 3 = 2 * i + 1 + 2 := by omega
  have h1 : ¬ ((2 * i + 1) % 2 = 0) := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [e, screenIdx_add_two]
  simp only [h1, ↓reduceIte, h2]

/-- The family has the spacing `D₀ + 2` when the screens start at `3 (D₀ + 2)` and are
    `2 (D₀ + 2)` apart. -/
theorem screenIdx_step (D₀ : ℕ) {qf : ℕ → ℕ} (h0 : 3 * (D₀ + 2) ≤ qf 0)
    (hq : ∀ i : ℕ, qf i + 2 * (D₀ + 2) ≤ qf (i + 1)) :
    ∀ j : ℕ, screenIdx D₀ qf j + (D₀ + 2) ≤ screenIdx D₀ qf (j + 1) := by
  intro j
  rcases j with _ | j
  · change D₀ + 2 + (D₀ + 2) ≤ 2 * (D₀ + 2)
    omega
  rcases j with _ | m
  · change 2 * (D₀ + 2) + (D₀ + 2) ≤ screenIdx D₀ qf 2
    have e : screenIdx D₀ qf 2 = qf 0 := screenIdx_even D₀ qf 0
    rw [e]
    omega
  · change screenIdx D₀ qf (m + 2) + (D₀ + 2) ≤ screenIdx D₀ qf (m + 2 + 1)
    rcases Nat.even_or_odd' m with ⟨i, hi | hi⟩
    · subst hi
      have e2 : 2 * i + 2 + 1 = 2 * i + 3 := by omega
      rw [screenIdx_even, e2, screenIdx_odd]
    · subst hi
      have e1 : 2 * i + 1 + 2 = 2 * i + 3 := by omega
      have e2 : 2 * i + 1 + 2 + 1 = 2 * (i + 1) + 2 := by omega
      rw [e2, screenIdx_even, e1, screenIdx_odd]
      have h3 := hq i
      omega

/-- A finite set of stride indices, each at least `3 (D₀ + 2)` and any two at least
    `2 (D₀ + 2)` apart, is listed by the first places of a sequence with those two
    properties. -/
theorem exists_screenFamily (D₀ : ℕ) (Q : Finset ℕ)
    (hQ0 : ∀ q ∈ Q, 3 * (D₀ + 2) ≤ q)
    (hQsep : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + 2 * (D₀ + 2) ≤ q') :
    ∃ qf : ℕ → ℕ, 3 * (D₀ + 2) ≤ qf 0 ∧ (∀ i : ℕ, qf i + 2 * (D₀ + 2) ≤ qf (i + 1)) ∧
      ∀ i < Q.card, qf i ∈ Q := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 * (D₀ + 2) := ⟨_, rfl⟩
  have hmem : ∀ i : Fin Q.card, Q.orderEmbOfFin rfl i ∈ Q :=
    fun i ↦ Finset.orderEmbOfFin_mem Q rfl i
  have hM : ∀ i : Fin Q.card, Q.orderEmbOfFin rfl i ≤ Q.sup id :=
    fun i ↦ Finset.le_sup (f := id) (hmem i)
  refine ⟨fun i ↦ if h : i < Q.card then Q.orderEmbOfFin rfl ⟨i, h⟩
    else Q.sup id + c * (i + 2), ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases h : 0 < Q.card
    · simp only [h, ↓reduceDIte]
      exact hQ0 _ (hmem ⟨0, h⟩)
    · simp only [h, ↓reduceDIte]
      omega
  · by_cases h1 : i + 1 < Q.card
    · have h0 : i < Q.card := by omega
      have hlt : Q.orderEmbOfFin rfl ⟨i, h0⟩ < Q.orderEmbOfFin rfl ⟨i + 1, h1⟩ :=
        (Q.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      simp only [h0, h1, ↓reduceDIte]
      exact hQsep _ (hmem ⟨i, h0⟩) _ (hmem ⟨i + 1, h1⟩) hlt
    · by_cases h0 : i < Q.card
      · have hle := hM ⟨i, h0⟩
        have hcc : c ≤ c * (i + 1 + 2) := Nat.le_mul_of_pos_right c (by omega)
        simp only [h0, h1, ↓reduceDIte]
        omega
      · have hm : c * (i + 1 + 2) = c * (i + 2) + c := by ring
        simp only [h0, h1, ↓reduceDIte]
        omega
  · simp only [hi, ↓reduceDIte]
    exact hmem ⟨i, hi⟩

/-- **THE SHIELD AT EVERY OUTSIDE WITH THE SCREENS CHOSEN BY THE COARSE FIELD.** For every
    finite set `Q` of stride indices, each at least `3 (D₀ + 2)` and any two at least
    `2 (D₀ + 2)` apart, at whose groups the coarse field is smooth: the one-rung mean of a
    bounded measurable function of the centre is within `(b₀ - a₀)/2` times the rate to the
    power `Q.card` of a number, at every fine configuration. -/
theorem oneRung_shield_of_screens_chosen_by_the_coarse_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) (Q : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + 2 * (D₀ + 2) ≤ q')
        {g : ℝ} (_hg_nn : 0 ≤ g)
        (_hg : ∀ q ∈ Q,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S] (ρS : ℕ)
        (_hS : ∀ e : Link4D Nf, e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          siteInfDist z₀ (fineBlock4D hNf e.1) ≤ ρS → S e)
        (_hρ0 : (D₀ + 2) * (n + 9) + n + 3 ≤ ρS)
        (_hρ : ∀ q ∈ Q, q * (n + 9) + n + 4 + D₀ ≤ ρS)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ q ∈ Q, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n q)) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (F : (Link4D Nf → G) → ℝ) {a₀ b₀ δ_max : ℝ}
        (_hF_m : Measurable F) (_hab : a₀ ≤ b₀) (_hFb : ∀ U, a₀ ≤ F U ∧ F U ≤ b₀)
        (_hF_reads : ReadsTreeGaugeOn hNf
          (Finset.univ.filter fun z : Site4D Nc ↦ siteInfDist z₀ z ≤ n + 3) F)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ q ∈ Q,
          let r_in := q * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hhalf : g * Real.exp (-(c_gain * β / 4)) ≤ 1 / 2),
        ∃ c : ℝ, ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S F Vc U
              - c| ≤
            (b₀ - a₀) / 2 *
              (g * Real.exp (-(c_gain * β / 4)) + 2 * Real.exp δ_max *
                (screenB δ_max + screenA δ_max * (g * Real.exp (-(c_gain * β / 4))))) ^
                  Q.card := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hmain⟩ := oneRung_strideGroups_screened_all_outsides_noCentre L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ n Q hQ0 hQsep g hg_nn hg S _ ρS hS hρ0 hρ Vc T_c hTc_nn hTc_le hVc
    β hβ F a₀ b₀ δ_max hF_m hab hFb hF_reads hδ_max hδ_le hhalf
  obtain ⟨qf, hqf0, hqfstep, hqfmem⟩ := exists_screenFamily D₀ Q hQ0 hQsep
  have hidx : ∀ i : ℕ, screenIdx D₀ qf (2 * i + 2) = qf i := screenIdx_even D₀ qf
  have hmemQ : ∀ i < Q.card, screenIdx D₀ qf (2 * i + 2) ∈ Q := fun i hi ↦ by
    rw [hidx i]
    exact hqfmem i hi
  refine hmain hNf z₀ n (idx := screenIdx D₀ qf) (screenIdx_zero D₀ qf).ge
    (screenIdx_step D₀ hqf0 hqfstep) Q.card hg_nn (fun i hi ↦ hg _ (hmemQ i hi)) S ?_ ?_ Vc
    hTc_nn hTc_le (fun i hi ↦ hVc _ (hmemQ i hi)) hβ F hF_m hab hFb hF_reads hδ_max
    (fun i hi ↦ hδ_le _ (hmemQ i hi)) hhalf
  · -- the slice of the index `2 Q.card + 2` lies within `ρS`
    intro e he
    have hreg : siteInfDist z₀ (fineBlock4D hNf e.1) ≤
        screenIdx D₀ qf (2 * Q.card) * (n + 9) + n + 3 := (Finset.mem_filter.mp he.2).2
    refine hS e he.1 (hreg.trans ?_)
    rcases Nat.eq_zero_or_pos Q.card with hz | hpos
    · rw [hz]
      exact hρ0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.card = k + 1 := ⟨Q.card - 1, by omega⟩
      have e2 : 2 * Q.card = 2 * k + 2 := by omega
      have h9 := hρ _ (hqfmem k (by omega))
      rw [e2, hidx k]
      omega
  · -- the collars of the screens lie within `ρS`
    intro i hi e hnt he
    refine hS e hnt ?_
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp he
    obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
    have hx_hi : siteInfDist z₀ x ≤ screenIdx D₀ qf (2 * i + 2) * (n + 9) + (n + 1) :=
      (Finset.mem_filter.mp hx).2.2
    have t1 := siteInfDist_triangle z₀ x y
    have t2 := siteInfDist_triangle z₀ y (fineBlock4D hNf e.1)
    rw [siteInfDist_symm y x] at hyx
    rw [siteInfDist_symm (fineBlock4D hNf e.1) y] at hwy
    have h9 := hρ _ (hmemQ i hi)
    omega

end

end Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D
