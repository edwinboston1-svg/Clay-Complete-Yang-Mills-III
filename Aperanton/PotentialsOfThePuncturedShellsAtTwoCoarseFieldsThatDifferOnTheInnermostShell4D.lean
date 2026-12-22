/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
import Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D

/-!
# The potentials of the punctured shells at two coarse fields that differ on the innermost shell

Namespace `Aperanton.PuncturedPotentialsAtTwoCoarseFields4D`.

The line works toward the hypothesis `hlip` of `flatChain_minimiser_displacement` and its one
chain of couplings for both head potentials: the displacement of the point of minimum of the
chart potential of a punctured annulus when the coarse field changes on the links of the
innermost shell.

## What it proves
For a compact connected simple group, a punctured annulus `puncturedAnnulus4D z₀ r_in n H`, and
two coarse fields `V`, `V'`:

* `puncturedLayerCoupling_congr_coarse`, `puncturedOuterPot_congr_coarse`: if `V'` and `V` agree
  on every coarse link whose greatest shell distance is not `r_in`, the couplings of the shells
  `k + 1`, `k` for `k < n` and the potential of the outermost shell are the same at `V'` and at
  `V`.
* `innerShellField`: the chart field of the innermost shell at a chart vector;
  `puncturedInnerPot_sub_eq`: the potential of the innermost shell at `V'` less that at `V`, at
  one chart vector, is minus the sum over the coarse links `ℓ` of the greatest shell distance
  `r_in` of the link action of the pairing with `V' ℓ - V ℓ` at the unit.
* `innerCoarseCrossConst`, `innerCoarseCrossConst_nonneg`: the constant
  `15 |a| Σ_ℓ ‖V' ℓ - V ℓ‖` over those links, in the Frobenius norm of the carrier.
* `puncturedInnerPot_cross_coarse`: THE STATEMENT. For two chart vectors `y`, `y'` of the box
  of the radius `r_sf`, `√(blockFibreLieDim) r_sf ≤ 1 / 16`, with `J`, `J'` the potentials of
  the innermost shell at `V`, `V'`:
  `|(J' y - J y) - (J' y' - J y')| ≤ innerCoarseCrossConst · √(Σ (y i - y' i)²)`.

## From which hypotheses
The agreement of the two coarse fields off the innermost shell for the first two statements;
none for the third beyond the box of the chart.

## The domain of the theorems
Every compact connected simple group with its carrier; every punctured annulus.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.PuncturedPotentialsAtTwoCoarseFields4D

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

noncomputable section

/-! ## Section 1. The shells that do not read the innermost links -/

/-- **The couplings of the shells above the innermost do not read the coarse field on the
innermost shell.** If `V'` and `V` agree on every coarse link whose greatest shell distance is
not `r_in`, the coupling of the shells `k + 1`, `k` is the same at `V'` and at `V`, for
`k < n`. -/
theorem puncturedLayerCoupling_congr_coarse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {V V' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ)
    {k : ℕ} (hk : k < n)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) :
    puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V' k y x =
      puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k y x := by
  unfold puncturedLayerCoupling
  dsimp only
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) rfl
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hd := (Finset.mem_filter.mp hℓ).2
  rw [hV ℓ (by omega)]

/-- **The potential of the outermost shell does not read the coarse field on the innermost
shell.** -/
theorem puncturedOuterPot_congr_coarse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {V V' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ)
    (x₀ : Fin (puncturedShellDim4D L hNf z₀ r_in n H 0) → ℝ) :
    puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V' x₀ =
      puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V x₀ := by
  unfold puncturedOuterPot annulusOuterPot
  dsimp only
  refine congrArg₂ (· - ·) rfl ?_
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hd := (Finset.mem_filter.mp hℓ).2
  rw [hV ℓ (by omega)]

/-! ## Section 2. The potential of the innermost shell at two coarse fields -/

/-- The chart field of the innermost punctured shell at the chart vector `y`. -/
def innerShellField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H n) → ℝ) : Link4D Nf → carrierRange L :=
  blockFibreGroupField L Nc Nf
    (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
    (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H n) y)

/-- **The potential of the innermost shell at two coarse fields, at one chart vector.** The
difference is minus the sum over the coarse links of the greatest shell distance `r_in` of the
link action of the pairing with the difference of the two values, at the unit. -/
theorem puncturedInnerPot_sub_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H n) → ℝ) :
    puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V' y -
        puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V y =
      -∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in),
        stapledLinkAct (trPair L ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)) a
          (innerShellField L hNf z₀ r_in n H W_bg W_out y) ℓ 1 := by
  have alg : ∀ X S' S Jc : ℝ, X - S' - Jc - (X - S - Jc) = -(S' - S) := fun _ _ _ _ ↦ by
    ring
  unfold puncturedInnerPot innerShellField
  dsimp only
  rw [alg, ← Finset.sum_sub_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [log_stapledLinkKer_sub_eq (carrierRange L) (continuous_matrixPlaq L),
    stapledLinkAct_matrixPlaq_sub_eq]

/-- The constant of the change of the coarse field on the innermost shell: `15 |a|` times the
sum over the coarse links of the greatest shell distance `r_in` of the Frobenius distance of
the two values in the carrier. -/
def innerCoarseCrossConst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (V V' : Link4D Nc → G) : ℝ :=
  15 * |a| * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in),
    frobNorm ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)

theorem innerCoarseCrossConst_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (V V' : Link4D Nc → G) :
    0 ≤ innerCoarseCrossConst L z₀ r_in a V V' := by
  unfold innerCoarseCrossConst
  exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a))
    (Finset.sum_nonneg fun ℓ _ ↦ frobNorm_nonneg _)

/-- **The potential of the innermost shell at two coarse fields and two chart vectors.** For
two chart vectors of the box of the radius `r_sf`: the difference of the potentials at `V'`
and at `V` changes between the two vectors by at most `innerCoarseCrossConst` times their
Euclidean distance. -/
theorem puncturedInnerPot_cross_coarse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (V V' : Link4D Nc → G)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H n) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) :
    |(puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V' y -
          puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V y) -
        (puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V' y' -
          puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V y')| ≤
      innerCoarseCrossConst L z₀ r_in a V V' * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by
  have hsq : ∑ j, (y' j - y j) ^ 2 = ∑ j, (y j - y' j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have hδ0 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (∑ j, (y j - y' j) ^ 2) := by positivity
  have hlink : ∀ e : Link4D Nf,
      frobNorm ((innerShellField L hNf z₀ r_in n H W_bg W_out y' e).1.1 -
          (innerShellField L hNf z₀ r_in n H W_bg W_out y e).1.1) ≤
        (3 / 2 : ℝ) * Real.sqrt (∑ j, (y j - y' j) ^ 2) := fun e ↦ by
    have h := chartField_link_frobNorm_sub_le L hNf (puncturedShell4D z₀ r_in n H n)
      (nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
      hrsf_pos hr_sf y' y hy' hy e
    rw [hsq] at h
    exact h
  rw [puncturedInnerPot_sub_eq, puncturedInnerPot_sub_eq, neg_sub_neg,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold innerCoarseCrossConst
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have h := abs_stapledLinkAct_trPair_sub_le L
    ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) a
    (innerShellField L hNf z₀ r_in n H W_bg W_out y')
    (innerShellField L hNf z₀ r_in n H W_bg W_out y) hδ0 hlink ℓ
  refine h.trans (le_of_eq ?_)
  ring

end

end Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
