/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
import Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
/-!
# The crossing lift: an exact right inverse of the stapled average, with four times the curl form

Namespace
`Aperanton.CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`linPlaqCurl`, `linStapledAvg`, `extendTreeZero` of root 485; `blockSite4D`, `blockSiteEquiv`
of root 469; `fineBlock4D`, `fineBlock4D_blockSite4D` of root 852; `canonicalEuclLift` of
root 862; `stapAvg` of root 2477;
`latticeGrad4D` of root 864; `coarseCurlForm` of root 2466; `blockSchurStepForm4D`,
`iterBlockSchurForm4D`, `iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le` of root 872;
`blockSchurStepForm4D_stapAvg_add_le`, `iterBlockSchurForm4D_succ_eq` of root 2499;
`linkNormSq_zero` of root 2484.

## What it proves

1. `crossLift hNf Y`: THE CROSSING LIFT of a coarse link field `Y` to the lattice of the
   doubled sides: at a fine link `(y, μ)`, with `y` the site of the block `z` with the flags
   `ξ`, it is `Y (z, μ)` when `ξ μ` is true (the link crosses from the block `z` to the block
   of the next coarse site in the direction `μ`) and zero when `ξ μ` is false (the link lies
   inside the block). `crossLift_blockSite4D`: its value at the site of a block with flags.
   `crossLift_eq_extendTreeZero`: it is the field `canonicalEuclLift` of the library, read on
   all links.
2. `stapAvg_crossLift`: THE EXACT RIGHT INVERSE, `stapAvg (crossLift hNf Y) = Y`.
3. `crossLift_latticeGrad4D`: THE LIFT OF A GRADIENT IS A GRADIENT: the crossing lift of the
   gradient of `g` is the gradient of the function that is `g` of the block on every fine
   site.
4. `linPlaqCurl_crossLift`: THE CURL OF THE LIFT: at the fine plaquette of the plane
   `(μ, ν)` at the site of the block `z` with the flags `ξ` it is the curl of `Y` at the
   coarse plaquette of `z` in that plane when `ξ μ` and `ξ ν` are both true, and zero
   otherwise. `card_flags_both_true`: four of the sixteen flags have two given flags true.
   `coarseCurlForm_crossLift`: THE CURL FORM OF THE LIFT IS FOUR TIMES THE COARSE CURL FORM.
5. `iterBlockSchurForm4D_succ_le_crossLift`: for positive sharpnesses, at every depth `J`,

       Q_(J+1) (Y) ≤ Q_J (crossLift Y),

   `Q_J` the form of `J` block steps `iterBlockSchurForm4D`: the crossing lift is a field of
   the infimum of a step at which the kernel term vanishes.
   `iterBlockSchurForm4D_le_four_pow`: at every depth `J`,

       Q_J (Y) ≤ 4 ^ J * coarseCurlForm Y,

   A BOUND OF THE FORM OF `J` BLOCK STEPS THAT IS FREE OF THE SHARPNESSES.
   `scaleBox4D_one_apply`: the sides of the box of one doubling are twice the sides; the two
   statements are typed with it, so that a rewrite reads the lift of the doubled box.

## The row

Root 872 holds `Q_J (Y) ≤ (1 + 256 Σ_(k<J) a_k) coarseCurlForm Y`
(`iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le`), a bound that grows with the
sharpnesses `a_k` of the kernels. The library held the lift with the right inverse inside
proofs (the private statements on `canonicalEuclLift` of the modules of roots 862 and 872, and
a step of a proof of the module of root 1686), and the plaquettes of its counterpart with
values in the group inside one proof (the module of root 847). A search by name over the
library finds no statement that a module can read on the lift of a gradient, on the curl of
the lift, or on a bound of the form free of the sharpnesses. Every path of the stapled
average of a coarse link crosses from its block to the next block once, on the second link of
its two-step wire, and its transports lie inside blocks: that is the right inverse.

## The constants at the values the hypotheses force

The 4 of the curl form: of the sixteen fine plaquettes of a plane at the sites of a block,
four have both flags of the plane true, and each carries the whole coarse curl; a fine field
that spreads a coarse link evenly over its two fine links has a quarter of the coarse curl on
each of the sixteen, the curl form of the coarse field with the coefficient 1. So `4 ^ J` is
not the size of the form on slowly varying fields; it is a bound at every field that holds
for every positive sharpness. Against the constant of root 872 at equal sharpnesses `a`:
`4 ^ J ≤ 1 + 256 a J` at `J = 1` from `a = 3/256` on, at `J = 5` from `a = 1023/1280` on, at
`J = 10` from `a = 409.6` on.

## The controls

At the desk. `Y` a gradient: the lift is a gradient by statement 3, both curl forms vanish
and statement 4 reads `0 = 4 * 0`. `J = 0`: statement 5 reads `coarseCurlForm Y ≤
coarseCurlForm Y`. The coefficient `1` in the place of `4` in `coarseCurlForm_crossLift` is
false at every field with a curl: it is the forged claim owed.

## The field it works towards

The classical clause of the class of a level: the decay of the minimiser of a step with a
rate free of the depth and the cutoffs tied to the readings (`wall2_1221/PLAN.md`
section 24.63 (c) and item (4) of its order of the next texts), which the chart modulus of
the weight of every level reads (parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371),
the second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374). The module
concludes no clause of the class.
-/

set_option autoImplicit false

namespace Aperanton.CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D
open Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le)
open Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D (canonicalEuclLift)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)

open private linStapledAvg_canonicalEuclLift_eq_msfc
  extendTreeZero_canonicalEuclLift_blockSite4D_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open private shiftSite4D_blockSite4D_false_ccpw shiftSite4D_blockSite4D_true_ccpw
  from Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D

/-! ## Section 1. The crossing lift -/

/-- THE CROSSING LIFT of a coarse link field to the lattice of the doubled sides: at a fine
    link whose flag of its own direction is true (the link crosses from its block to the next
    block) it is the coarse field at the link of the block in that direction; at a fine link
    inside a block it is zero. -/
def crossLift {E : Type*} [Zero E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) : Link4D Nf → E :=
  fun e ↦ if ((blockSiteEquiv hNf).symm e.1).2 e.2 = true
    then Y (((blockSiteEquiv hNf).symm e.1).1, e.2) else 0

/-- The crossing lift at the site of the block `z` with the flags `ξ`. -/
theorem crossLift_blockSite4D {E : Type*} [Zero E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    crossLift hNf Y (blockSite4D (Nf := Nf) z ξ, μ) = if ξ μ = true then Y (z, μ) else 0 := by
  have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).left_inv (z, ξ)
  change (if ((blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ)).2 μ = true
    then Y (((blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ)).1, μ) else 0) = _
  rw [hs]

/-- The crossing lift is the canonical lift of the library, read on all links. -/
theorem crossLift_eq_extendTreeZero {E : Type*} [Zero E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) :
    crossLift hNf Y = extendTreeZero (canonicalEuclLift hNf Y) := by
  funext e
  obtain ⟨y, μ⟩ := e
  obtain ⟨⟨z, ξ⟩, rfl⟩ := (blockSiteEquiv hNf).surjective y
  change crossLift hNf Y (blockSite4D (Nf := Nf) z ξ, μ) =
    extendTreeZero (canonicalEuclLift hNf Y) (blockSite4D (Nf := Nf) z ξ, μ)
  rw [crossLift_blockSite4D, extendTreeZero_canonicalEuclLift_blockSite4D_msfc]
  cases ξ μ <;> simp

/-! ## Section 2. The exact right inverse -/

/-- **THE CROSSING LIFT IS AN EXACT RIGHT INVERSE OF THE STAPLED AVERAGE.** -/
theorem stapAvg_crossLift {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) : stapAvg (Nc := Nc) (crossLift hNf Y) = Y := by
  funext ℓ
  rw [crossLift_eq_extendTreeZero]
  exact linStapledAvg_canonicalEuclLift_eq_msfc hNf Y ℓ

/-! ## Section 3. The lift of a gradient -/

/-- **THE CROSSING LIFT OF A GRADIENT IS A GRADIENT**: that of the function that is `g` of the
    block on every fine site. -/
theorem crossLift_latticeGrad4D {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nc → E) :
    crossLift hNf (latticeGrad4D g) =
      latticeGrad4D (fun y : Site4D Nf ↦ g (fineBlock4D hNf y)) := by
  funext e
  obtain ⟨y, μ⟩ := e
  obtain ⟨⟨z, ξ⟩, rfl⟩ := (blockSiteEquiv hNf).surjective y
  change crossLift hNf (latticeGrad4D g) (blockSite4D (Nf := Nf) z ξ, μ) =
    g (fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) z ξ) μ)) -
      g (fineBlock4D hNf (blockSite4D (Nf := Nf) z ξ))
  rw [crossLift_blockSite4D]
  cases hξ : ξ μ
  · rw [shiftSite4D_blockSite4D_false_ccpw z hξ, fineBlock4D_blockSite4D,
      fineBlock4D_blockSite4D]
    simp
  · rw [shiftSite4D_blockSite4D_true_ccpw hNf z hξ, fineBlock4D_blockSite4D,
      fineBlock4D_blockSite4D]
    simp [latticeGrad4D]

/-! ## Section 4. The curl of the lift -/

/-- **THE CURL OF THE CROSSING LIFT.** At the fine plaquette of a plane at the site of the
    block `z` with the flags `ξ`: the curl of the coarse field at the plaquette of `z` in that
    plane when both flags of the plane are true, and zero otherwise. -/
theorem linPlaqCurl_crossLift {E : Type*} [AddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (crossLift hNf Y) (blockSite4D (Nf := Nf) z ξ, pq) =
      if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then linPlaqCurl Y (z, pq) else 0 := by
  have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  unfold linPlaqCurl
  dsimp only
  cases hμ : ξ pq.1.1 <;> cases hν : ξ pq.1.2
  · rw [shiftSite4D_blockSite4D_false_ccpw z hμ, shiftSite4D_blockSite4D_false_ccpw z hν]
    simp [crossLift_blockSite4D, hμ, hν, hne, hne.symm]
  · rw [shiftSite4D_blockSite4D_false_ccpw z hμ, shiftSite4D_blockSite4D_true_ccpw hNf z hν]
    simp [crossLift_blockSite4D, hμ, hν, hne, hne.symm]
  · rw [shiftSite4D_blockSite4D_true_ccpw hNf z hμ, shiftSite4D_blockSite4D_false_ccpw z hν]
    simp [crossLift_blockSite4D, hμ, hν, hne, hne.symm]
  · rw [shiftSite4D_blockSite4D_true_ccpw hNf z hμ, shiftSite4D_blockSite4D_true_ccpw hNf z hν]
    simp [crossLift_blockSite4D, hμ, hν, hne, hne.symm]

/-- Four of the sixteen flags of a block have two given flags true. -/
theorem card_flags_both_true {μ ν : Fin 4} (h : μ ≠ ν) :
    (Finset.univ.filter fun ξ : Fin 4 → Bool ↦ ξ μ = true ∧ ξ ν = true).card = 4 := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | decide

/-- **THE CURL FORM OF THE CROSSING LIFT IS FOUR TIMES THE COARSE CURL FORM.** -/
theorem coarseCurlForm_crossLift {E : Type*} [NormedAddCommGroup E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) :
    coarseCurlForm (crossLift hNf Y) = 4 * coarseCurlForm Y := by
  unfold coarseCurlForm
  rw [Fintype.sum_prod_type (fun p : Plaquette4D Nf ↦ ‖linPlaqCurl (crossLift hNf Y) p‖ ^ 2),
    Fintype.sum_prod_type (fun p : Plaquette4D Nc ↦ ‖linPlaqCurl Y p‖ ^ 2),
    ← (blockSiteEquiv hNf).sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have h : ∀ ξ : Fin 4 → Bool,
      ‖linPlaqCurl (crossLift hNf Y) ((blockSiteEquiv hNf) (z, ξ), pq)‖ ^ 2 =
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then ‖linPlaqCurl Y (z, pq)‖ ^ 2 else 0 :=
    fun ξ ↦ by
      have h0 := linPlaqCurl_crossLift hNf Y z ξ pq
      change ‖linPlaqCurl (crossLift hNf Y) (blockSite4D (Nf := Nf) z ξ, pq)‖ ^ 2 = _
      rw [h0]
      split_ifs <;> simp
  refine (Finset.sum_congr rfl fun ξ _ ↦ h ξ).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_flags_both_true (ne_of_lt pq.2), nsmul_eq_mul]
  norm_num

/-! ## Section 5. The form of the block steps from above, free of the sharpnesses -/

/-- The sides of the box of one doubling. -/
theorem scaleBox4D_one_apply (Nc : Fin 4 → ℕ) (μ : Fin 4) : scaleBox4D 1 Nc μ = 2 * Nc μ :=
  rfl

/-- **THE FORM OF `J + 1` BLOCK STEPS IS AT MOST THE FORM OF `J` BLOCK STEPS AT THE CROSSING
    LIFT.** For positive sharpnesses: the crossing lift is a field of the infimum of a step at
    which the kernel term vanishes. -/
theorem iterBlockSchurForm4D_succ_le_crossLift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → E) :
    iterBlockSchurForm4D E aSeq (J + 1) Nc Y ≤
      iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)
        (crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc) Y) := by
  have ha' : ∀ k, 0 ≤ aSeq k := fun k ↦ (ha k).le
  have hfine := iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le (E := E) ha' J
    (scaleBox4D 1 Nc)
  have h1 := blockSchurStepForm4D_stapAvg_add_le (Nc := Nc) (Nf := scaleBox4D 1 Nc)
    (scaleBox4D_one_apply Nc) (ha J) hfine.2.1 hfine.2.2.2.1 (0 : Link4D Nc → E)
    (crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc) Y)
  have e1 : stapAvg (Nc := Nc)
        (crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc) Y) +
      (aSeq J)⁻¹ • (0 : Link4D Nc → E) = Y := by
    rw [smul_zero, add_zero, stapAvg_crossLift]
  have e2 : linkNormSq (0 : Link4D Nc → E) / aSeq J = 0 := by
    rw [linkNormSq_zero, zero_div]
  rw [e1, e2, add_zero] at h1
  change blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc)
    (aSeq J) (iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)) Y ≤ _
  exact h1

/-- **A BOUND OF THE FORM OF `J` BLOCK STEPS THAT IS FREE OF THE SHARPNESSES.** For positive
    sharpnesses, at every depth `J` and every field `Y`:
    `iterBlockSchurForm4D E aSeq J Nc Y ≤ 4 ^ J * coarseCurlForm Y`. -/
theorem iterBlockSchurForm4D_le_four_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → E),
      iterBlockSchurForm4D E aSeq J Nc Y ≤ 4 ^ J * coarseCurlForm Y := by
  intro J
  induction J with
  | zero =>
    intro Nc _ Y
    rw [pow_zero, one_mul]
    exact le_of_eq rfl
  | succ J ih =>
    intro Nc _ Y
    have h1 := iterBlockSchurForm4D_succ_le_crossLift ha J Nc Y
    have h2 := ih (scaleBox4D 1 Nc)
      (crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc) Y)
    have e := coarseCurlForm_crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc)
      (scaleBox4D_one_apply Nc) Y
    calc iterBlockSchurForm4D E aSeq (J + 1) Nc Y
        ≤ iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)
            (crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc) Y) := h1
      _ ≤ 4 ^ J * coarseCurlForm
            (crossLift (Nc := Nc) (Nf := scaleBox4D 1 Nc) (scaleBox4D_one_apply Nc) Y) := h2
      _ = 4 ^ J * (4 * coarseCurlForm Y) := by rw [e]
      _ = 4 ^ (J + 1) * coarseCurlForm Y := by ring

end

end Aperanton.CrossingLiftIsAnExactRightInverseOfTheStapledAverageWithFourTimesTheCurlForm4D
