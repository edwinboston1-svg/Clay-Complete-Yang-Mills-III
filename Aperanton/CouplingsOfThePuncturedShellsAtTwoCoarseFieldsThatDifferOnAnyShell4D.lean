/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The couplings of the punctured shells at two coarse fields that differ on any shell

Namespace
`Aperanton.CouplingsOfThePuncturedShellsAtTwoCoarseFieldsThatDifferOnAnyShell4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The coupling `puncturedLayerCoupling` of two neighbouring shells of a punctured annulus
(root 1988's module of the shell rule), which reads the coarse field on the coarse links of
the greatest shell distance `r_in + (n - k)`; the statements of root 2099 for the innermost
shell (`puncturedInnerPot_sub_eq`, `innerCoarseCrossConst`, `puncturedInnerPot_cross_coarse`);
`chartField_link_frobNorm_sub_le` and `abs_stapledLinkAct_trPair_sub_le` (the module of the
kernel force of a coarse link); `log_stapledLinkKer_sub_eq`, `stapledLinkAct_matrixPlaq_sub_eq`.

## What it proves

1. `layerCoarseCrossConst L z₀ d a V V'`: `15 |a|` times the sum over the coarse links of the
   greatest shell distance `d` of the Frobenius distance of the two values in the carrier;
   `layerCoarseCrossConst_nonneg`; `innerCoarseCrossConst_eq_layer` (at `d = r_in` it is the
   constant of root 2099); `layerCoarseCrossConst_eq_zero` (zero when the two coarse fields
   agree on those links).
2. `twoShell_link_frobNorm_sub_le`: every link of the chart field of two neighbouring shells
   moves by at most `3 / 2` times the Euclidean distance of two pairs of chart vectors of the
   boxes of the radius `r_sf`, `sqrt m r_sf ≤ 1 / 16`. `twoShellField`: the field at which
   the coupling of the shells `k + 1`, `k` is read.
3. `puncturedLayerCoupling_congr_coarse_at`: the coupling of the shells `k + 1`, `k` is the
   same at two coarse fields that agree on the links of the greatest shell distance
   `r_in + (n - k)`. `puncturedLayerCoupling_sub_eq`: at one pair of chart vectors the
   coupling at `V'` less that at `V` is minus the sum over those links of the link action of
   the pairing with `V' ℓ - V ℓ` at the unit, read at the field of the two shells.
4. `puncturedLayerCoupling_cross_coarse`: THE STATEMENT. For two pairs `(y, x)`, `(y', x')`
   of chart vectors of the boxes, with `A`, `A'` the couplings at `V`, `V'`:
   `|(A' y x - A y x) - (A' y' x' - A y' x')| ≤ layerCoarseCrossConst (r_in + (n - k)) ·
   sqrt (Σ (y - y')² + Σ (x - x')²)`; `puncturedLayerCoupling_cross_coarse_left`,
   `puncturedLayerCoupling_cross_coarse_right`: the same with one of the two vectors fixed.

## The field it works towards

The hypothesis `LayerForceOn lay a b g Λ` of `layer_displacement_weighted` (root 2091) for
`g` the difference of the chart potentials of a punctured ring group at two coarse fields
that differ on the links of any shell: the change of the coupling of the shells `k + 1`, `k`
is a force on these two layers, of the size of the constant of the shell distance
`r_in + (n - k)` (statement 4 with one vector fixed). Root 2099 holds this for the innermost
shell, where the change is in the head potential alone; with a force on every layer the
frames of roots 2176, 2183 and the curves of roots 2190, 2234 are taken for coarse fields
that move on every shell of the ring group, a region of any radius.

## The constant at the values its hypotheses force

The constant is `15 |a|` times the sum of the distances of the coarse values on one shell
distance: for a curve of speed `E_d` on that shell distance and a step `τ` it is at most
`15 |a| (2 E_d τ)`, as on the innermost shell (root 2234). No coupling, no side of the
lattice and no number of shells enters.

## Domain of the theorems

Every compact connected simple group; every punctured annulus; every two coarse fields;
chart vectors of the boxes of a radius `r_sf` with `sqrt m r_sf ≤ 1 / 16`.
-/

set_option autoImplicit false

namespace Aperanton.CouplingsOfThePuncturedShellsAtTwoCoarseFieldsThatDifferOnAnyShell4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

noncomputable section

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KillingBasisForceIdentity4D (trPair)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
  (chartField_link_frobNorm_sub_le abs_stapledLinkAct_trPair_sub_le)
open Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
  (log_stapledLinkKer_sub_eq stapledLinkAct_matrixPlaq_sub_eq)
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D

open private puncturedTwoShell_off_eq_pasr puncturedShell_disjoint from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The constant of a change of the coarse field on one shell distance -/

/-- **The constant of the change of the coarse field on the links of one greatest shell
    distance**: `15 |a|` times the sum over the coarse links of the greatest shell distance `d`
    of the Frobenius distance of the two values in the carrier. -/
def layerCoarseCrossConst (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (d : ℕ) (a : ℝ) (V V' : Link4D Nc → G) : ℝ :=
  15 * |a| * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = d),
    frobNorm ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)

/-- The constant is not negative. -/
theorem layerCoarseCrossConst_nonneg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (d : ℕ) (a : ℝ) (V V' : Link4D Nc → G) :
    0 ≤ layerCoarseCrossConst L z₀ d a V V' := by
  unfold layerCoarseCrossConst
  exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a))
    (Finset.sum_nonneg fun ℓ _ ↦ frobNorm_nonneg _)

/-- At the shell distance `r_in` the constant is the constant of the innermost shell. -/
theorem innerCoarseCrossConst_eq_layer (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (V V' : Link4D Nc → G) :
    innerCoarseCrossConst L z₀ r_in a V V' = layerCoarseCrossConst L z₀ r_in a V V' := rfl

/-- If the two coarse fields agree on the links of the greatest shell distance `d` the
    constant of that distance is zero. -/
theorem layerCoarseCrossConst_eq_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (d : ℕ) (a : ℝ) {V V' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ = d → V' ℓ = V ℓ) :
    layerCoarseCrossConst L z₀ d a V V' = 0 := by
  unfold layerCoarseCrossConst
  rw [Finset.sum_eq_zero, mul_zero]
  intro ℓ hℓ
  rw [hV ℓ (Finset.mem_filter.mp hℓ).2, sub_self, frobNorm_zero]

/-! ## Section 2. The chart field of two neighbouring shells -/

/-- The chart field of two neighbouring punctured shells `k + 1`, `k` at the chart vectors
    `y`, `x`, at any background field: each of its links moves by at most `3 / 2` times the
    Euclidean distance of the two pairs of vectors. -/
theorem twoShell_link_frobNorm_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16) (k : ℕ)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x x' : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (hx : ∀ j, x j ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ j, x' j ∈ Set.Icc (-r_sf) r_sf)
    (e : Link4D Nf) :
    frobNorm ((blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y' +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x') e).1.1 -
        (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e).1.1) ≤
      (3 / 2 : ℝ) * Real.sqrt (∑ j, (y j - y' j) ^ 2 + ∑ j, (x j - x' j) ^ 2) := by
  have hsy : Real.sqrt (∑ j, (y j - y' j) ^ 2) ≤
      Real.sqrt (∑ j, (y j - y' j) ^ 2 + ∑ j, (x j - x' j) ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  have hsx : Real.sqrt (∑ j, (x j - x' j) ^ 2) ≤
      Real.sqrt (∑ j, (y j - y' j) ^ 2 + ∑ j, (x j - x' j) ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  by_cases h1 : fineBlock4D hNf e.1 ∈ puncturedShell4D z₀ r_in n H (k + 1)
  · -- the block of the link lies in the shell `k + 1`, so not in the shell `k`
    have h0 : fineBlock4D hNf e.1 ∉ puncturedShell4D z₀ r_in n H k := fun h0 ↦
      Finset.disjoint_left.mp (puncturedShell_disjoint z₀ r_in n H (Nat.succ_ne_self k)) h1 h0
    rw [(puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg y' x' e).2 h0,
      (puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg y x e).2 h0]
    have hsq : ∑ j, (y' j - y j) ^ 2 = ∑ j, (y j - y' j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have h := chartField_link_frobNorm_sub_le L hNf (puncturedShell4D z₀ r_in n H (k + 1))
      V_bg hrsf_pos hr_sf y' y hy' hy e
    rw [hsq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsy (by norm_num))
  · rw [(puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg y' x' e).1 h1,
      (puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg y x e).1 h1]
    have hsq : ∑ j, (x' j - x j) ^ 2 = ∑ j, (x j - x' j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have h := chartField_link_frobNorm_sub_le L hNf (puncturedShell4D z₀ r_in n H k)
      V_bg hrsf_pos hr_sf x' x hx' hx e
    rw [hsq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsx (by norm_num))

/-- The chart field of the punctured shells `k + 1`, `k` at the chart vectors `y`, `x`: the
    field at which the coupling of the two shells is read. -/
def twoShellField (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G) (k : ℕ)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) : Link4D Nf → carrierRange L :=
  blockFibreGroupField L Nc Nf
    (nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n)
        (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out) (fun _ ↦ 1)))
    (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
      embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x)

/-! ## Section 3. The coupling of two shells at two coarse fields -/

/-- **The coupling of the shells `k + 1`, `k` does not read the coarse field off the links of
    the greatest shell distance `r_in + (n - k)`.** -/
theorem puncturedLayerCoupling_congr_coarse_at (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {V V' : Link4D Nc → G} {k : ℕ}
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k) → V' ℓ = V ℓ)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) :
    puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x =
      puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x := by
  unfold puncturedLayerCoupling
  dsimp only
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) rfl
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [hV ℓ (Finset.mem_filter.mp hℓ).2]

/-- **The coupling of two shells at two coarse fields, at one pair of chart vectors.** The
    difference is minus the sum over the coarse links of the greatest shell distance
    `r_in + (n - k)` of the link action of the pairing with the difference of the two values,
    at the unit, read at the chart field of the two shells. -/
theorem puncturedLayerCoupling_sub_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G) (k : ℕ)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) :
    puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x -
        puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x =
      -∑ ℓ ∈ Finset.univ.filter
          (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
        stapledLinkAct (trPair L ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)) a
          (twoShellField L hNf z₀ r_in n H W_bg W_out k y x) ℓ 1 := by
  have alg : ∀ X S' S Jc : ℝ, X - S' - Jc - (X - S - Jc) = -(S' - S) := fun _ _ _ _ ↦ by
    ring
  unfold puncturedLayerCoupling twoShellField
  dsimp only
  rw [alg, ← Finset.sum_sub_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [log_stapledLinkKer_sub_eq (carrierRange L) (continuous_matrixPlaq L),
    stapledLinkAct_matrixPlaq_sub_eq]

/-- **THE COUPLING OF TWO SHELLS AT TWO COARSE FIELDS AND TWO PAIRS OF CHART VECTORS.** For two
    pairs of chart vectors of the boxes of the radius `r_sf`: the difference of the couplings
    at `V'` and at `V` changes between the two pairs by at most the constant of the shell
    distance `r_in + (n - k)` times the Euclidean distance of the two pairs. -/
theorem puncturedLayerCoupling_cross_coarse (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (V V' : Link4D Nc → G) (k : ℕ)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x x' : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (hx : ∀ j, x j ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ j, x' j ∈ Set.Icc (-r_sf) r_sf) :
    |(puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x -
          puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x) -
        (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y' x' -
          puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y' x')| ≤
      layerCoarseCrossConst L z₀ (r_in + (n - k)) a V V' *
        Real.sqrt (∑ j, (y j - y' j) ^ 2 + ∑ j, (x j - x' j) ^ 2) := by
  have hδ0 : 0 ≤ (3 / 2 : ℝ) *
      Real.sqrt (∑ j, (y j - y' j) ^ 2 + ∑ j, (x j - x' j) ^ 2) := by positivity
  have hlink : ∀ e : Link4D Nf,
      frobNorm ((twoShellField L hNf z₀ r_in n H W_bg W_out k y' x' e).1.1 -
          (twoShellField L hNf z₀ r_in n H W_bg W_out k y x e).1.1) ≤
        (3 / 2 : ℝ) * Real.sqrt (∑ j, (y j - y' j) ^ 2 + ∑ j, (x j - x' j) ^ 2) := fun e ↦
    twoShell_link_frobNorm_sub_le L hNf z₀ r_in n H _ hrsf_pos hr_sf k y y' x x' hy hy' hx
      hx' e
  rw [puncturedLayerCoupling_sub_eq, puncturedLayerCoupling_sub_eq, neg_sub_neg,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold layerCoarseCrossConst
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have h := abs_stapledLinkAct_trPair_sub_le L
    ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) a
    (twoShellField L hNf z₀ r_in n H W_bg W_out k y' x')
    (twoShellField L hNf z₀ r_in n H W_bg W_out k y x) hδ0 hlink ℓ
  refine h.trans (le_of_eq ?_)
  ring

/-- **The change in the inner one of the two shells.** At a fixed vector of the shell `k`, the
    difference of the couplings at `V'` and at `V` changes between two vectors of the shell
    `k + 1` by at most the constant times their Euclidean distance. -/
theorem puncturedLayerCoupling_cross_coarse_left (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (V V' : Link4D Nc → G) (k : ℕ)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (hx : ∀ j, x j ∈ Set.Icc (-r_sf) r_sf) :
    |(puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x -
          puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x) -
        (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y' x -
          puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y' x)| ≤
      layerCoarseCrossConst L z₀ (r_in + (n - k)) a V V' *
        Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
  have h := puncturedLayerCoupling_cross_coarse L hNf z₀ r_in n H a β W_bg W_out hrsf_pos
    hr_sf V V' k y y' x x hy hy' hx hx
  have h0 : ∑ j, (x j - x j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [sub_self, zero_pow two_ne_zero]
  rw [h0, add_zero] at h
  exact h

/-- **The change in the outer one of the two shells.** At a fixed vector of the shell `k + 1`,
    the difference of the couplings at `V'` and at `V` changes between two vectors of the
    shell `k` by at most the constant times their Euclidean distance. -/
theorem puncturedLayerCoupling_cross_coarse_right (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (V V' : Link4D Nc → G) (k : ℕ)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x x' : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf)
    (hx : ∀ j, x j ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ j, x' j ∈ Set.Icc (-r_sf) r_sf) :
    |(puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x -
          puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x) -
        (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x' -
          puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x')| ≤
      layerCoarseCrossConst L z₀ (r_in + (n - k)) a V V' *
        Real.sqrt (∑ j, (x j - x' j) ^ 2) := by
  have h := puncturedLayerCoupling_cross_coarse L hNf z₀ r_in n H a β W_bg W_out hrsf_pos
    hr_sf V V' k y y x x' hy hy hx hx'
  have h0 : ∑ j, (y j - y j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [sub_self, zero_pow two_ne_zero]
  rw [h0, zero_add] at h
  exact h

end

end Aperanton.CouplingsOfThePuncturedShellsAtTwoCoarseFieldsThatDifferOnAnyShell4D
