/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithACutoffAtEveryLevel4D

/-!
# The moments of the annulus mean from the constancy of the blocks of the outside near the centre

Namespace `Aperanton.MomentsOfTheAnnulusMeanFromTheConstancyOfTheBlocksNearTheCentre4D`.

## What it binds

A ladder of `r` block steps with any link kernels and costs whose finest box is the cube with
Wilson's weight, and its letters `ladMean`, `ladStep`, `ladBlock` (root 2840), `ladCut` and
`cleanWeight` (root 2894); cutoffs `χ i` of the levels with continuous majorants `σ i ≥ 1 - χ i`;
functions `P i` with `|P i| ≤ CP i` and `P 0 = 0`, to stand for the parts of the blocks of the cell
field near the centre. `wideCut χ J`: the cutoffs `χ i` at the levels `i ≤ J` and none after `J`, so
that the cut block of a function `H` made with them is the block of `H` itself from the level `J`
on.
`CentreCov … H j V`: at the step `j` and the field `V` the covariance of `P (j + 1)` and the cut
block of `H` is at most
`CP_(j+1) (K_j + ladStep_j (1 - χ_(j+1))) H_j + 2 CP_(j+1) ladStep_j ((1 - χ_(j+1)) H_(j+1))`.

## What it proves

1. A CHAIN OF MEANS (`step_term_of_cov`, `pairing_le_of_cov`): the bound of the pairing of two
   functions of the last level by weights of the levels (root 2845) holds with cut blocks made from
   any wider cutoffs `χ' ≥ χ`; with `χ' = 1` the covariance of a step is asked against the block
   itself.
2. THE COVARIANCE OF A STEP FROM THE MEANS OVER A SET OF LINKS AT ANY TWO OUTSIDES
   (`abs_kerStepMean_cov_le_of_outsides`): if the mean of `P` over the links of a set `T`, the
   others held, moves by at most `ω` when the links off `T` are changed in any way, then for every
   `B ≥ 0` that does not read the links of `T` the covariance under the step is at most `ω` times
   the mean of `B`.
3. THREE WAYS TO `CentreCov`: from one ring of blocks with a four-point number `c` and the constancy
   of the cut block of `H` up to `exp b` along the ring and its inside, with
   `K_j = (exp (c + b) - 1 + q) / (1 - q)` (`centreCov_of_ring`); from 2, with nothing asked of the
   fields outside (`centreCov_of_outsides`); and, for the steps below a level `J`, from nested rings
   of these steps and the constancy of the block of the level `J` alone (`RingsBelow`,
   `RingsBelow.outsideUpTo`, `RingsBelow.centreCov`).
4. THE MOMENTS (`ymExpect4D_abs_pow_annulusCondCentred_le_of_centreCov`): if `CentreCov` holds for
   every continuous gauge invariant `H ≥ 0` of the links outside the ball, every step and every
   field at which the cutoff of the level is not zero, then for `θ_i > 0` with the sum one

       ⟨|annulusCondCentred| ^ (n + 2)⟩ ≤
         Σ_(i ≤ r) (θ_i ^ (n + 1))⁻¹ ladMean_i (cleanWeight_i ^ (n + 2)) .

## The proof

The mean of a product at a level less that of the level below is the mean of the covariance of the
step; `A` is split into `P` and the rest, `B` into the cut block and the rest, and what wider
cutoffs take away is less. In 2 the mean of `P B` is the mean of `B` times the inner mean of `P`
over `T`, which is within `ω` of its own mean. In 3 the constancy goes down from the level `J` by
one factor `exp (c_j + η_j)` a step, as in root 2894.

## The row

Root 2894 has the same moments from rings at every step, whose insides grow with the level; the cut
block of the outside is then constant because it is so at the finest level. Here the rings are
needed below a level `J` alone, of any size, and from `J` on the constancy of the block itself near
the centre is what is asked, which is what a bound of the derivatives of the logarithms of two
weights of a level gives when their finest functions agree near the centre.

## The constants at the values the hypotheses force

With `θ_i = 2 ^ (-(i + 1))` for `i < r`, `θ_r = 2 ^ (-r)` and the mean of `cleanWeight_i ^ (n +
2)` at most `(w 4 ^ (-i)) ^ (n + 2)` the right side of 4 is at most `(2 w) ^ (n + 2)`. AGAINST THE
QUANTITY IT STANDS BESIDE: `K_i CP_(i+1)` and `(Σ_(l ≤ i) CP_(l+1)) σ_i` are asked below `w 4 ^
(-i)` in the norm of the order `n + 2`, so a place where a cutoff fails counts with the root of
that order of its probability: cutoffs held fixed serve the orders up to a multiple of the logarithm
of one over that probability, and the orders above ask for cutoffs chosen for the order. A level
without a cutoff, `χ_i = 1`, has no such term; the finest level, whose weight is Wilson's, is one.

## The controls

For a constant cell field and `P = 0` both sides are zero. In 2, for `P` that reads no link of the
outside and a weight that splits, `ω = 0` and the covariance is zero. With `J = r` and `b = 0` the
rings below `J` are the rings of root 2894. The forged claim leaves the places where the cutoffs
fail out of the bound of one step of a chain of means, where nothing is asked of the covariance.

## The field it works towards

The first clause of the statement on annulus orders (root 2371), the second premise of the end
theorem of SU(2) (root 2769).

## The names it supplies

`step_term_of_cov`; `pairing_le_of_cov`; `isMean_setMean`; `abs_kerStepMean_cov_le_of_outsides`;
`wideCut`; `wideCut_of_le`; `wideCut_of_lt`; `isCutoff_wideCut`; `le_wideCut`; `wideCut_gauge`;
`ladCut_wideCut`; `CentreCov`; `centreCov_of_ring`; `centreCov_of_outsides`; `RingsBelow`;
`RingsBelow.outsideUpTo`; `RingsBelow.centreCov`; `abs_ladMean_mul_le_of_centreCov`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_centreCov`.

## The domain of the statements

Section 1: every sequence of measurable spaces. Sections 2 to 4: every compact group with a
countable base, every continuous real class function as action density, every ladder with the
laws of root 2840.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanFromTheConstancyOfTheBlocksNearTheCentre4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.UVCompositeOperatorLocalization4D (ballLinkPred annulusCondCentred)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D (castCfg continuous_castCfg)
open Aperanton.ClaySpecLatticeVariance4D (fieldMean)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_mul bddMeas_add bddMeas_const_mul)
open Aperanton.RelativeMixingAcrossARingOfBlocksWithAnyCouplings4D (IsCutoff)
open Aperanton.MixedDifferencePassesToTheNextLevelAcrossARing4D
open Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D
open Aperanton.MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithCutoffs4D

noncomputable section

/-! ## Section 1. A chain of means whose cut blocks are made with wider cutoffs -/

section Chain

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {r : ℕ} {mean : (i : ℕ) → (Ω i → ℝ) → ℝ}
  {step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ} {A B T χ χ' P : (i : ℕ) → Ω i → ℝ}

/-- **ONE STEP.** The cut blocks `T` are made with cutoffs `χ' ≥ χ`. At the points where the cutoff
    `χ` of the level is not zero the covariance of `P (i + 1)` and `T (i + 1)` is asked at most
    `CP (K + step (1 - χ)) B + 2 CP step ((1 - χ) B)`; at the others nothing is asked. -/
theorem step_term_of_cov (hM : MeanChain r mean step) (h : CutChain r step A B T χ')
    (hχm : ∀ i ≤ r, BddMeas (χ i)) (hχ : ∀ i ≤ r, ∀ x, χ i x ≤ χ' i x)
    (hP : ∀ i ≤ r, BddMeas (P i)) {CP K : ℕ → ℝ} (hCP : ∀ i ≤ r, ∀ x, |P i x| ≤ CP i) {j : ℕ}
    (hj : j < r) (hCP0 : 0 ≤ CP (j + 1)) (hK : 0 ≤ K j)
    (hcov : ∀ x : Ω j, χ j x ≠ 0 →
      |step j (fun y ↦ P (j + 1) y * T (j + 1) y) x - step j (P (j + 1)) x * step j (T (j + 1)) x| ≤
        CP (j + 1) * (K j + step j (fun y ↦ 1 - χ (j + 1) y) x) * B j x +
          2 * CP (j + 1) * step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x) :
    |mean (j + 1) (fun y ↦ A (j + 1) y * B (j + 1) y) - mean j fun x ↦ A j x * B j x| ≤
      mean (j + 1) (fun y ↦ |A (j + 1) y - P (j + 1) y| * B (j + 1) y) +
        mean j (fun x ↦ downWeight step A P χ CP K j x * B j x) +
        2 * CP (j + 1) *
          ∑ l ∈ Finset.Ico j (r + 1), mean l fun x ↦ (1 - χ l x) * B l x := by
  have b' := h.bounds hM (r - (j + 1)) (j + 1) (by omega)
  have mA := h.A_meas (j + 1) hj
  have mB := h.B_meas (j + 1) hj
  have mT := h.T_meas (j + 1) hj
  have mP := hP (j + 1) hj
  have mω : BddMeas fun y ↦ 1 - χ (j + 1) y := bddMeas_sub (bddMeas_const 1) (hχm (j + 1) hj)
  have mAj := h.A_meas j hj.le
  have mBj := h.B_meas j hj.le
  have mωj : BddMeas fun x ↦ 1 - χ j x := bddMeas_sub (bddMeas_const 1) (hχm j hj.le)
  have mD := bddMeas_abs (bddMeas_sub mA mP)
  have hB0 := fun x ↦ h.nonneg hM hj.le x
  have hE := hM.mean_isMean j hj.le
  have hω : ∀ i ≤ r, ∀ x, 0 ≤ 1 - χ i x := fun i hi x ↦
    sub_nonneg.mpr ((hχ i hi x).trans (h.χ_le i hi x))
  -- the bound at a point
  have point : ∀ x : Ω j,
      |step j (fun y ↦ A (j + 1) y * B (j + 1) y) x - A j x * B j x| ≤
        step j (fun y ↦ |A (j + 1) y - P (j + 1) y| * B (j + 1) y) x +
          downWeight step A P χ CP K j x * B j x +
          2 * CP (j + 1) * ((1 - χ j x) * B j x +
            (step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x +
              step j (fun y ↦ B (j + 1) y - T (j + 1) y) x)) := fun x ↦ by
    have hs := hM.step_isMean j hj x
    have w0 : 0 ≤ step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x :=
      hs.nonneg (bddMeas_mul mω mB) fun y ↦
        mul_nonneg (hω (j + 1) hj y) ((b' y).1.trans (b' y).2)
    have w1 : 0 ≤ step j (fun y ↦ 1 - χ (j + 1) y) x := hs.nonneg mω (hω (j + 1) hj)
    have eB := h.B_step j hj x
    have cut : |step j (fun y ↦ P (j + 1) y * T (j + 1) y) x -
        step j (P (j + 1)) x * step j (T (j + 1)) x| ≤
          CP (j + 1) * (K j + step j (fun y ↦ 1 - χ (j + 1) y) x) * B j x +
            2 * CP (j + 1) * ((1 - χ j x) * B j x +
              step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x) := by
      by_cases hx : χ j x = 0
      · have k := hs.cov_le_const mP mT (fun y ↦ (b' y).1) (hCP (j + 1) hj)
        have k2 : step j (T (j + 1)) x ≤ B j x := by
          rw [eB]
          exact hs.mono _ _ mT mB fun y ↦ (b' y).2
        have k3 : 0 ≤ CP (j + 1) * (K j + step j (fun y ↦ 1 - χ (j + 1) y) x) * B j x :=
          mul_nonneg (mul_nonneg hCP0 (add_nonneg hK w1)) (hB0 x)
        have k4 : 2 * CP (j + 1) * step j (T (j + 1)) x ≤
            2 * CP (j + 1) * ((1 - χ j x) * B j x +
              step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hCP0)
          rw [hx, sub_zero, one_mul]
          linarith
        exact (k.trans k4).trans (le_add_of_nonneg_left k3)
      · have k := hcov x hx
        have k3 : 0 ≤ 2 * CP (j + 1) * ((1 - χ j x) * B j x) :=
          mul_nonneg (mul_nonneg zero_le_two hCP0) (mul_nonneg (hω j hj.le x) (hB0 x))
        refine k.trans ?_
        rw [mul_add (2 * CP (j + 1))]
        linarith
    have main := hs.cov_split_le mA mP mT mB (fun y ↦ (b' y).1) (fun y ↦ (b' y).2)
      (hCP (j + 1) hj) cut
    rw [h.A_step j hj x]
    have eB' : step j (B (j + 1)) x = B j x := eB.symm
    rw [eB'] at main
    refine main.trans (le_of_eq ?_)
    unfold downWeight
    ring
  -- the mean of the bound
  have mdw : BddMeas (downWeight step A P χ CP K j) :=
    bddMeas_add (hM.step_meas j hj _ mD) (bddMeas_const_mul _ (bddMeas_add (bddMeas_const _)
      (hM.step_meas j hj _ mω)))
  have m1 := hM.step_meas j hj _ (bddMeas_mul mD mB)
  have m2 := bddMeas_mul mdw mBj
  have m3 := bddMeas_mul mωj mBj
  have m4 := hM.step_meas j hj _ (bddMeas_mul mω mB)
  have m5 := hM.step_meas j hj _ (bddMeas_sub mB mT)
  have m45 := bddMeas_add m4 m5
  have m345 := bddMeas_const_mul (2 * CP (j + 1)) (bddMeas_add m3 m45)
  have mAB := hM.step_meas j hj _ (bddMeas_mul mA mB)
  have e0 : mean (j + 1) (fun y ↦ A (j + 1) y * B (j + 1) y) - mean j (fun x ↦ A j x * B j x) =
      mean j fun x ↦ step j (fun y ↦ A (j + 1) y * B (j + 1) y) x - A j x * B j x := by
    rw [hM.tower j hj _ (bddMeas_mul mA mB), hE.sub mAB (bddMeas_mul mAj mBj)]
  rw [e0]
  refine (hE.abs_le (bddMeas_sub mAB (bddMeas_mul mAj mBj))).trans ((hE.mono _ _
    (bddMeas_abs (bddMeas_sub mAB (bddMeas_mul mAj mBj)))
    (bddMeas_add (bddMeas_add m1 m2) m345) point).trans ?_)
  have s1 := hE.add _ _ (bddMeas_add m1 m2) m345
  have s2 := hE.add _ _ m1 m2
  have s3 := hE.smul (2 * CP (j + 1)) fun x ↦ (1 - χ j x) * B j x +
    (step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x +
      step j (fun y ↦ B (j + 1) y - T (j + 1) y) x)
  have s4 := hE.add _ _ m3 m45
  have s5 := hE.add _ _ m4 m5
  have t1 := hM.tower j hj _ (bddMeas_mul mD mB)
  have t4 := hM.tower j hj _ (bddMeas_mul mω mB)
  have t5 := hM.tower j hj _ (bddMeas_sub mB mT)
  have q := (h.mean_sub_le hM (r - (j + 1)) (j + 1) (by omega)).trans
    (Finset.sum_le_sum fun l hl ↦ by
      have hl' : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hl).2
      exact (hM.mean_isMean l hl').mono _ _
        (bddMeas_mul (bddMeas_sub (bddMeas_const 1) (h.χ_meas l hl')) (h.B_meas l hl'))
        (bddMeas_mul (bddMeas_sub (bddMeas_const 1) (hχm l hl')) (h.B_meas l hl')) fun x ↦
          mul_le_mul_of_nonneg_right (by linarith [hχ l hl' x]) (h.nonneg hM hl' x))
  have sum : ∑ l ∈ Finset.Ico j (r + 1), mean l (fun x ↦ (1 - χ l x) * B l x) =
      mean j (fun x ↦ (1 - χ j x) * B j x) +
        (mean (j + 1) (fun x ↦ (1 - χ (j + 1) x) * B (j + 1) x) +
          ∑ l ∈ Finset.Ico (j + 1 + 1) (r + 1), mean l fun x ↦ (1 - χ l x) * B l x) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < r + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : j + 1 < r + 1)]
  rw [s1, s2, s3, s4, s5, sum, ← t1, ← t4, ← t5]
  have q' := mul_le_mul_of_nonneg_left q (mul_nonneg zero_le_two hCP0)
  linarith

/-- **THE PAIRING OF TWO FUNCTIONS OF THE LAST LEVEL, WITH CUT BLOCKS MADE FROM WIDER CUTOFFS.** As
    `CutChain.pairing_le`: every place where a cutoff `χ l` fails is a weight of its own level
    against the block `B l`, and the covariance of a step is asked against the blocks `T` cut with
    `χ' ≥ χ`, in the case `χ' = 1` against the blocks `B` themselves. -/
theorem pairing_le_of_cov (hM : MeanChain r mean step) (h : CutChain r step A B T χ')
    (hχm : ∀ i ≤ r, BddMeas (χ i)) (hχ : ∀ i ≤ r, ∀ x, χ i x ≤ χ' i x)
    (hP : ∀ i ≤ r, BddMeas (P i)) (hP0 : ∀ x, P 0 x = 0) {CP K : ℕ → ℝ} (hCP0 : ∀ i, 0 ≤ CP i)
    (hCP : ∀ i ≤ r, ∀ x, |P i x| ≤ CP i) (hK : ∀ j < r, 0 ≤ K j)
    (hcov : ∀ j < r, ∀ x : Ω j, χ j x ≠ 0 →
      |step j (fun y ↦ P (j + 1) y * T (j + 1) y) x - step j (P (j + 1)) x * step j (T (j + 1)) x| ≤
        CP (j + 1) * (K j + step j (fun y ↦ 1 - χ (j + 1) y) x) * B j x +
          2 * CP (j + 1) * step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x) :
    |mean r fun x ↦ A r x * B r x| ≤
      ∑ l ∈ Finset.range (r + 1), mean l (fun x ↦
          upWeight A P χ (fun l ↦ ∑ i ∈ Finset.range (l + 1), CP (i + 1)) l x * B l x) +
        ∑ l ∈ Finset.range r, mean l fun x ↦ downWeight step A P χ CP K l x * B l x := by
  have mD : ∀ l ≤ r, BddMeas fun x ↦ |A l x - P l x| * B l x := fun l hl ↦
    bddMeas_mul (bddMeas_abs (bddMeas_sub (h.A_meas l hl) (hP l hl))) (h.B_meas l hl)
  have mW : ∀ l ≤ r, BddMeas fun x ↦ (1 - χ l x) * B l x := fun l hl ↦
    bddMeas_mul (bddMeas_sub (bddMeas_const 1) (hχm l hl)) (h.B_meas l hl)
  -- the level zero
  have h0 : |mean 0 fun x ↦ A 0 x * B 0 x| ≤ mean 0 fun x ↦ |A 0 x - P 0 x| * B 0 x := by
    refine ((hM.mean_isMean 0 (Nat.zero_le r)).abs_le (bddMeas_mul (h.A_meas 0 (Nat.zero_le r))
      (h.B_meas 0 (Nat.zero_le r)))).trans (le_of_eq (congrArg _ (funext fun x ↦ ?_)))
    rw [hP0, sub_zero, abs_mul, abs_of_nonneg (h.nonneg hM (Nat.zero_le r) x)]
  -- the steps
  have tele : (mean r fun x ↦ A r x * B r x) = (mean 0 fun x ↦ A 0 x * B 0 x) +
      ∑ j ∈ Finset.range r, ((mean (j + 1) fun x ↦ A (j + 1) x * B (j + 1) x) -
        mean j fun x ↦ A j x * B j x) := by
    rw [Finset.sum_range_sub fun j ↦ mean j fun x ↦ A j x * B j x]
    ring
  have steps := Finset.sum_le_sum fun j (hj : j ∈ Finset.range r) ↦
    step_term_of_cov hM h hχm hχ hP hCP (Finset.mem_range.mp hj) (hCP0 (j + 1))
      (hK j (Finset.mem_range.mp hj)) (hcov j (Finset.mem_range.mp hj))
  have dbl := sum_steps_le_sum_levels (r := r) (c := fun j ↦ 2 * CP (j + 1))
    (x := fun l ↦ mean l fun x ↦ (1 - χ l x) * B l x)
    (fun i ↦ mul_nonneg zero_le_two (hCP0 (i + 1))) fun l hl ↦
      (hM.mean_isMean l hl).nonneg (mW l hl) fun x ↦
        mul_nonneg (sub_nonneg.mpr ((hχ l hl x).trans (h.χ_le l hl x))) (h.nonneg hM hl x)
  have up : ∑ l ∈ Finset.range (r + 1), mean l (fun x ↦
      upWeight A P χ (fun l ↦ ∑ i ∈ Finset.range (l + 1), CP (i + 1)) l x * B l x) =
      (∑ j ∈ Finset.range r, mean (j + 1) fun x ↦ |A (j + 1) x - P (j + 1) x| * B (j + 1) x) +
        (mean 0 fun x ↦ |A 0 x - P 0 x| * B 0 x) +
        ∑ l ∈ Finset.range (r + 1), (∑ j ∈ Finset.range (l + 1), 2 * CP (j + 1)) *
          mean l fun x ↦ (1 - χ l x) * B l x := by
    rw [← Finset.sum_range_succ' fun l ↦ mean l fun x ↦ |A l x - P l x| * B l x,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hE := hM.mean_isMean l hl'
    rw [← Finset.mul_sum, ← hE.smul, ← hE.add _ _ (mD l hl') (bddMeas_const_mul _ (mW l hl'))]
    refine congrArg _ (funext fun x ↦ ?_)
    unfold upWeight
    ring
  rw [tele, up]
  refine (abs_add_le _ _).trans ?_
  have hs := (Finset.abs_sum_le_sum_abs (fun j ↦ (mean (j + 1) fun x ↦ A (j + 1) x * B (j + 1) x) -
    mean j fun x ↦ A j x * B j x) (Finset.range r)).trans steps
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  linarith

end Chain

/-! ## Section 2. The covariance of a step from the means over a set of links at any two outsides -/

section Outsides

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- The mean over a set of links, the others held, at the sharpness zero and a continuous positive
    weight, is a mean. -/
theorem isMean_setMean {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S] (V : Link4D Nc → G) (U : Link4D Nf → G) :
    IsMean fun f ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 W S f V U where
  add f g hf hg := by
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    exact stepSetCondExpectW_add G continuous_const 0 hW hWpos S hf.1 hg.1 hCf hCg V U
  smul c f := stepSetCondExpectW_const_mul G _ 0 W S c f V U
  mono f g hf hg hfg := by
    obtain ⟨Cf, hCf⟩ := hf.2
    obtain ⟨Cg, hCg⟩ := hg.2
    exact stepSetCondExpectW_mono G continuous_const 0 hW hWpos S hf.1 hg.1 hCf hCg hfg V U
  one := stepSetCondExpectW_const G continuous_const 0 hW hWpos S 1 V U

variable {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {k : Link4D Nc → (Link4D Nf → G) → G → ℝ}
  {R : Link4D Nc → Finset (Site4D Nc)}

/-- **THE COVARIANCE OF A STEP FROM THE MEANS OVER A SET OF LINKS AT ANY TWO OUTSIDES**: if the mean
    of `P` over the links of `T` at the held weight moves by at most `ω` when the links off `T` are
    changed in any way, the covariance under the step of `P` and a function `B ≥ 0` that does not
    read the links of `T` is at most `ω` times the mean of `B`. -/
theorem abs_kerStepMean_cov_le_of_outsides (h : LinkKernel hNf k R) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (hWpos : ∀ U, 0 < W U) {V : Link4D Nc → G} (T : Link4D Nf → Prop)
    [DecidablePred T] {P B : (Link4D Nf → G) → ℝ} (hP : BddMeas P) (hB : BddMeas B)
    (hB0 : ∀ U, 0 ≤ B U) (hBT : ∀ (U : Link4D Nf → G) (u : Subtype T → G),
      B (patchLinks T u U) = B U) {ω : ℝ}
    (hω : ∀ U U' : Link4D Nf → G,
      |stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V) T P V U -
        stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V) T P V
          U'| ≤ ω) :
    |kerStepMean G k W (fun U ↦ P U * B U) V - kerStepMean G k W P V * kerStepMean G k W B V| ≤
      ω * kerStepMean G k W B V := by
  have hWc := h.continuous_held hW V
  have hWp := h.held_pos hWpos V
  have h0 : Continuous fun _ : G ↦ (0 : ℝ) := continuous_const
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D Nf → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  have hE := isMean_setMean (Nc := Nc) hWc hWp (fun _ : Link4D Nf ↦ True) V U₀
  have e : ∀ f : (Link4D Nf → G) → ℝ, kerStepMean G k W f V =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V)
        (fun _ ↦ True) f V U₀ := fun f ↦ by
    rw [stepSetCondExpectW_true_eq G h0, weightCondFluctExpect_held]
  obtain ⟨g, hg⟩ : ∃ g : (Link4D Nf → G) → ℝ, ∀ U, g U =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V) T P V U :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨CP, hCP⟩ := hP.2
  have hge : g = fun U ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
      (heldWeight k W V) T P V U := funext hg
  have mg : BddMeas g := by
    refine ⟨?_, CP, fun U ↦ ?_⟩
    · rw [hge]
      exact measurable_stepSetCondExpectW G h0 0 hWc T hP.1 V
    · rw [hg]
      exact abs_stepSetCondExpectW_le G h0 0 hWc hWp T hP.1 hCP V U
  have mPB := bddMeas_mul hP hB
  obtain ⟨CPB, hCPB⟩ := mPB.2
  have t1 : kerStepMean G k W P V = kerStepMean G k W g V := by
    rw [e, e, hge]
    exact (stepSetCondExpectW_tower G h0 0 hWc hWp T (fun _ ↦ True) (fun _ _ ↦ trivial) hP.1 hCP
      V U₀).symm
  have t2 : kerStepMean G k W (fun U ↦ P U * B U) V = kerStepMean G k W (fun U ↦ B U * g U) V := by
    rw [e, e, ← stepSetCondExpectW_tower G h0 0 hWc hWp T (fun _ ↦ True) (fun _ _ ↦ trivial)
      mPB.1 hCPB V U₀]
    refine congrArg (fun F ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
      (heldWeight k W V) (fun _ ↦ True) F V U₀) (funext fun U ↦ ?_)
    rw [stepSetCondExpectW_pull_out_off_set G _ 0 _ T P B V U (hBT U), hg]
  -- the inner mean is near its own mean
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = kerStepMean G k W g V := ⟨_, rfl⟩
  have near : ∀ U, |g U - c| ≤ ω := fun U ↦ by
    have mc : BddMeas fun U' : Link4D Nf → G ↦ g U' - g U := bddMeas_sub mg (bddMeas_const (g U))
    have k1 := hE.sub mg (bddMeas_const (g U))
    rw [hE.const, ← e g, ← hc] at k1
    rw [abs_sub_comm, ← k1]
    refine (hE.abs_le mc).trans (hE.le_const (bddMeas_abs mc) fun U' ↦ ?_)
    rw [hg, hg]
    exact hω U' U
  have mBg := bddMeas_mul hB mg
  have mcB := bddMeas_const_mul c hB
  have k2 : kerStepMean G k W (fun U ↦ B U * g U) V - c * kerStepMean G k W B V =
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0 (heldWeight k W V)
        (fun _ ↦ True) (fun U ↦ B U * g U - c * B U) V U₀ := by
    rw [hE.sub mBg mcB, hE.smul c B, ← e, ← e]
  rw [t1, t2, ← hc, k2]
  refine (hE.abs_le (bddMeas_sub mBg mcB)).trans ?_
  refine (hE.mono _ _ (bddMeas_abs (bddMeas_sub mBg mcB)) (bddMeas_const_mul ω hB)
    fun U ↦ ?_).trans (le_of_eq ?_)
  · have e3 : B U * g U - c * B U = (g U - c) * B U := by ring
    rw [e3, abs_mul, abs_of_nonneg (hB0 U)]
    exact mul_le_mul_of_nonneg_right (near U) (hB0 U)
  · rw [hE.smul ω B, ← e]

end Outsides

/-! ## Section 3. The covariance of a step of a ladder against the blocks near the centre -/

section Ladder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **THE CUTOFFS OF THE LEVELS UP TO `J`, AND NONE AFTER**: `χ i` for `i ≤ J`, and `1` at the
    levels after `J`. -/
def wideCut {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (J i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  if i ≤ J then χ i V else 1

section Wide

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  {χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {J i : ℕ}

theorem wideCut_of_le (h : i ≤ J) : wideCut χ J i = χ i := funext fun _ ↦ ite_eq_left h

theorem wideCut_of_lt (h : J < i) : wideCut χ J i = fun _ ↦ 1 :=
  funext fun _ ↦ ite_eq_right (not_le.mpr h)

theorem isCutoff_wideCut [MeasurableSpace G] (h : IsCutoff (χ i)) : IsCutoff (wideCut χ J i) := by
  rcases le_or_gt i J with hi | hi
  · rw [wideCut_of_le hi]
    exact h
  · rw [wideCut_of_lt hi]
    exact ⟨measurable_const, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩

theorem le_wideCut [MeasurableSpace G] (h : IsCutoff (χ i)) (V : Link4D (scaleBox4D i Nc) → G) :
    χ i V ≤ wideCut χ J i V := by
  rcases le_or_gt i J with hi | hi
  · rw [wideCut_of_le hi]
  · rw [wideCut_of_lt hi]
    exact h.le_one V

theorem wideCut_gauge [Group G]
    (h : ∀ (γ : Site4D (scaleBox4D i Nc) → G) (V : Link4D (scaleBox4D i Nc) → G),
      χ i (gaugeTransform4D γ V) = χ i V) (γ : Site4D (scaleBox4D i Nc) → G)
    (V : Link4D (scaleBox4D i Nc) → G) :
    wideCut χ J i (gaugeTransform4D γ V) = wideCut χ J i V := by
  rcases le_or_gt i J with hi | hi
  · rw [wideCut_of_le hi]
    exact h γ V
  · rw [wideCut_of_lt hi]

end Wide

omit [T2Space G] [SecondCountableTopology G] in
/-- At the levels from `J` on the cut blocks made with the cutoffs up to `J` are the blocks. -/
theorem ladCut_wideCut (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) {r J : ℕ}
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    ∀ d k : ℕ, k + d = r → J ≤ k →
      ladCut s β₀ Nc Kr (wideCut χ J) r H k = ladBlock s β₀ Nc Kr r H k := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    obtain rfl : k = r := by omega
    rw [ladCut_top, ladBlock_top]
  | succ d ih =>
    intro k hk hJ
    have hkr : k < r := by omega
    rw [ladCut_step s β₀ Nc Kr _ hkr H, ladBlock_step s β₀ Nc Kr hkr H,
      ih (k + 1) (by omega) (by omega), wideCut_of_lt (by omega : J < k + 1)]
    simp only [one_mul]

/-- **THE COVARIANCE OF THE STEP `j` AT THE FIELD `V`** of the function `P (j + 1)` near the centre
    and the block of `H` of the level `j + 1`, cut with the cutoffs `χ'`, bounded with the number
    `K j`, the bound `CP (j + 1)` of `P (j + 1)` and the place where the cutoff `χ` of the level
    `j + 1` fails. -/
def CentreCov (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Kr : LadderSteps G Nc)
    (r : ℕ) (χ χ' P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (CP K : ℕ → ℝ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) (j : ℕ) (V : Link4D (scaleBox4D j Nc) → G) : Prop :=
  |ladStep s β₀ Nc Kr r j (fun U ↦ P (j + 1) U * ladCut s β₀ Nc Kr χ' r H (j + 1) U) V -
      ladStep s β₀ Nc Kr r j (P (j + 1)) V *
        ladStep s β₀ Nc Kr r j (ladCut s β₀ Nc Kr χ' r H (j + 1)) V| ≤
    CP (j + 1) * (K j + ladStep s β₀ Nc Kr r j (fun U ↦ 1 - χ (j + 1) U) V) *
        ladBlock s β₀ Nc Kr r H j V +
      2 * CP (j + 1) * ladStep s β₀ Nc Kr r j
        (fun U ↦ (1 - χ (j + 1) U) * ladBlock s β₀ Nc Kr r H (j + 1) U) V

variable {s : G → ℝ} {β₀ : ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc}
  {Rd : LadderReads Nc} {r : ℕ} {P σ χ χ' : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
  {CP K : ℕ → ℝ} {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}

/-- **FROM ONE RING AND THE CONSTANCY OF THE CUT BLOCK ALONG IT AND ITS INSIDE**: the held weight
    times the next cutoff has the four-point number `c` across a ring `Γ` with the inside `Λ`, the
    cut block of `H` at the level `j + 1` is constant up to `exp b` along `Γ ∪ Λ` where that density
    is not zero, `P (j + 1)` reads `Λ`, and the mean of the next cutoff at `V` is at least `1 - q`;
    the number is `(exp (c + b) - 1 + q) / (1 - q)`. -/
theorem centreCov_of_ring (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {j : ℕ} (hj : j < r)
    {Γ Λ : Finset (Site4D (scaleBox4D j Nc))} {V : Link4D (scaleBox4D j Nc) → G}
    (hχ : IsCutoff (χ (j + 1))) (hχ' : ∀ i ≤ r, IsCutoff (χ' i)) (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U) {c b q : ℝ}
    (hring : RingDensity (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) Γ Λ
      (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U) c)
    (hB : OutsideUpTo (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ ∪ Λ)
      (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U) b
      (ladCut s β₀ Nc Kr χ' r H (j + 1)))
    (hcb : 0 ≤ c + b) (hq0 : 0 ≤ q) (hq : q < 1)
    (hprice : 1 - q ≤ ladStep s β₀ Nc Kr r j (χ (j + 1)) V) (hPm : BddMeas (P (j + 1)))
    (hPr : ReadsTreeGaugeOn (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) Λ
      (P (j + 1))) (hCP : ∀ U, |P (j + 1) U| ≤ CP (j + 1))
    (hK : (Real.exp (c + b) - 1 + q) / (1 - q) ≤ K j) :
    CentreCov s β₀ Nc Kr r χ χ' P CP K H j V := by
  obtain ⟨hWc, hWpos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have hE := isMean_ladStep hs β₀ hKr r j V
  have mχ : BddMeas (χ (j + 1)) := ⟨hχ.meas, 1, fun U ↦ by
    rw [abs_of_nonneg (hχ.nonneg U)]
    exact hχ.le_one U⟩
  have mB : BddMeas (ladBlock s β₀ Nc Kr r H (j + 1)) :=
    bddMeas_of_continuous (continuous_ladBlock hs β₀ Nc hKr r hH (j + 1) hj)
  have hbd := (cutChain_ladder hs β₀ hKr hχ' (F := fun _ ↦ 0) continuous_const hH hH0).bounds
    (meanChain_ladder hs β₀ hKr r) (r - (j + 1)) (j + 1) (by omega)
  have hK0 : 0 ≤ (Real.exp (c + b) - 1 + q) / (1 - q) :=
    div_nonneg (by linarith [Real.one_le_exp hcb]) (by linarith)
  have hcov := abs_kerStepMean_cov_le_of_ring (hKr.step j).link hWc hWpos hχ hring ⟨hPm, hPr⟩ hcb hB
    hq hprice
  have main := hE.cov_cut_le hPm hB.meas mB mχ hB.nonneg (fun U ↦ (hbd U).2) hχ.le_one hK0 hCP hcov
  have eB : ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r H (j + 1)) V =
      ladBlock s β₀ Nc Kr r H j V := (congrFun (ladBlock_step s β₀ Nc Kr hj H) V).symm
  have hB0 : 0 ≤ ladBlock s β₀ Nc Kr r H j V := by
    rw [← eB]
    exact hE.nonneg mB fun U ↦ (hbd U).1.trans (hbd U).2
  have hC0 : 0 ≤ CP (j + 1) := (abs_nonneg _).trans (hCP fun _ ↦ 1)
  unfold CentreCov
  rw [← eB] at hB0 ⊢
  refine main.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add hK le_rfl) hC0) hB0) le_rfl)

/-- **FROM THE MEANS OVER A SET OF LINKS AT ANY TWO OUTSIDES**: when the mean of `P (j + 1)` over
    the links of `T` moves by at most `CP (j + 1) K j` with the links off `T`, whatever they are,
    and the cut block of `H` at the level `j + 1` does not read the links of `T`. -/
theorem centreCov_of_outsides (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd) {j : ℕ} (hj : j < r)
    {V : Link4D (scaleBox4D j Nc) → G} (hχ : IsCutoff (χ (j + 1)))
    (hχ' : ∀ i ≤ r, IsCutoff (χ' i)) (hH : Continuous H) (hH0 : ∀ U, 0 ≤ H U)
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T] (hPm : BddMeas (P (j + 1)))
    (hC0 : 0 ≤ CP (j + 1)) (hK : 0 ≤ K j)
    (hBT : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      ladCut s β₀ Nc Kr χ' r H (j + 1) (patchLinks T u U) = ladCut s β₀ Nc Kr χ' r H (j + 1) U)
    (hω : ∀ U U' : Link4D (scaleBox4D (j + 1) Nc) → G,
      |stepSetCondExpectW G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) (fun _ ↦ (0 : ℝ))
          0 (heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V) T (P (j + 1)) V U -
        stepSetCondExpectW G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) (fun _ ↦ (0 : ℝ))
          0 (heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V) T (P (j + 1)) V U'| ≤
      CP (j + 1) * K j) : CentreCov s β₀ Nc Kr r χ χ' P CP K H j V := by
  obtain ⟨hWc, hWpos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have hE := isMean_ladStep hs β₀ hKr r j V
  have mω : BddMeas fun U ↦ 1 - χ (j + 1) U := bddMeas_sub (bddMeas_const 1) ⟨hχ.meas, 1, fun U ↦ by
    rw [abs_of_nonneg (hχ.nonneg U)]
    exact hχ.le_one U⟩
  have ω0 : ∀ U, 0 ≤ 1 - χ (j + 1) U := fun U ↦ sub_nonneg.mpr (hχ.le_one U)
  have hC := cutChain_ladder hs β₀ hKr hχ' (F := fun _ ↦ 0) continuous_const hH hH0
  have hbd := hC.bounds (meanChain_ladder hs β₀ hKr r) (r - (j + 1)) (j + 1) (by omega)
  have mT := hC.T_meas (j + 1) hj
  have mB := hC.B_meas (j + 1) hj
  have main := abs_kerStepMean_cov_le_of_outsides (hKr.step j).link hWc hWpos T hPm mT
    (fun U ↦ (hbd U).1) hBT hω
  have eB : ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r H (j + 1)) V =
      ladBlock s β₀ Nc Kr r H j V := (congrFun (ladBlock_step s β₀ Nc Kr hj H) V).symm
  have w1 : 0 ≤ ladStep s β₀ Nc Kr r j (fun U ↦ 1 - χ (j + 1) U) V := hE.nonneg mω ω0
  have w2 : 0 ≤ ladStep s β₀ Nc Kr r j
      (fun U ↦ (1 - χ (j + 1) U) * ladBlock s β₀ Nc Kr r H (j + 1) U) V :=
    hE.nonneg (bddMeas_mul mω mB) fun U ↦ mul_nonneg (ω0 U) ((hbd U).1.trans (hbd U).2)
  have w3 : ladStep s β₀ Nc Kr r j (ladCut s β₀ Nc Kr χ' r H (j + 1)) V ≤
      ladBlock s β₀ Nc Kr r H j V := by
    rw [← eB]
    exact hE.mono _ _ mT mB fun U ↦ (hbd U).2
  have w4 : 0 ≤ ladBlock s β₀ Nc Kr r H j V := (hE.nonneg mT fun U ↦ (hbd U).1).trans w3
  unfold CentreCov
  refine main.trans ((mul_le_mul_of_nonneg_left w3 (mul_nonneg hC0 hK)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w1) hC0)
      w4).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hC0) w2))))

/-- **THE RINGS OF THE STEPS BELOW THE LEVEL `J`**, with a cutoff at every level: as `LadderRings`,
    for the steps `j < J` alone; a ring of the step `j` and its inside are read inside the next
    ring when that ring too is one of a step below `J`. -/
structure RingsBelow (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (Rd : LadderReads Nc) (r J : ℕ)
    (Γ Λ : (j : ℕ) → Finset (Site4D (scaleBox4D j Nc)))
    (χ : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (c q η : ℕ → ℝ) : Prop where
  le : J ≤ r
  cut : ∀ i ≤ r, IsCutoff (χ i)
  cut_gauge : ∀ i ≤ r, ∀ (γ : Site4D (scaleBox4D i Nc) → G) (V : Link4D (scaleBox4D i Nc) → G),
    χ i (gaugeTransform4D γ V) = χ i V
  ring : ∀ j < J, ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
    RingDensity (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ j) (Λ j)
      (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U) (c j)
  price : ∀ j < J, ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
    1 - q j ≤ ladStep s β₀ Nc Kr r j (χ (j + 1)) V
  price_exp : ∀ j < J, Real.exp (-η j) ≤ 1 - q j
  nest : ∀ j, j + 1 < J → ∀ ℓ : Link4D (scaleBox4D (j + 1) Nc),
    fineBlock4D (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) ℓ.1 ∈
      Γ j ∪ Λ j → Rd (j + 1) ℓ ⊆ Λ (j + 1)
  c_nonneg : ∀ j < J, 0 ≤ c j
  q_nonneg : ∀ j < J, 0 ≤ q j
  η_nonneg : ∀ j < J, 0 ≤ η j

variable {J : ℕ} {Γ Λ : (j : ℕ) → Finset (Site4D (scaleBox4D j Nc))} {c q η : ℕ → ℝ}

/-- **THE CONSTANCY OF THE BLOCK AT THE LEVEL `J` PASSES TO THE CUT BLOCKS OF THE LEVELS BELOW**:
    when the block of a continuous gauge invariant `H ≥ 0` is constant up to `exp b` along the last
    ring below `J` and its inside, where the density of that step is not zero, the cut blocks of the
    levels below are constant along their rings up to `exp` of `b` and the sum of the numbers and
    the prices of the steps between. -/
theorem RingsBelow.outsideUpTo (h : RingsBelow s β₀ Nc Kr Rd r J Γ Λ χ c q η) (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hKr : LadderLaws G Nc Kr Rd) (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U)
    (hHi : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      H (gaugeTransform4D γ U) = H U) {b : ℝ}
    (hfar : ∀ j, j + 1 = J → ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
      OutsideUpTo (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ j ∪ Λ j)
        (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U) b
        (ladBlock s β₀ Nc Kr r H (j + 1))) :
    ∀ d j : ℕ, j + 1 + d = J → ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
      OutsideUpTo (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ j ∪ Λ j)
        (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U)
        (holeNumber c η J (j + 1) + b) (ladCut s β₀ Nc Kr (wideCut χ J) r H (j + 1)) := by
  have hJr := h.le
  intro d
  induction d with
  | zero =>
    intro j hj V hV
    obtain rfl : J = j + 1 := by omega
    rw [holeNumber_top, zero_add,
      ladCut_wideCut s β₀ Nc Kr χ H (r - (j + 1)) (j + 1) (by omega) le_rfl]
    exact hfar j rfl V hV
  | succ d ih =>
    intro j hj V hV
    have hj1 : j + 1 < J := by omega
    have hD := h.ring j (by omega) V hV
    have hw : ∀ i ≤ r, IsCutoff (wideCut χ J i) := fun i hi ↦ isCutoff_wideCut (h.cut i hi)
    have hC := cutChain_ladder hs β₀ hKr hw (F := fun _ ↦ 0) continuous_const hH hH0
    have hbd := hC.bounds (meanChain_ladder hs β₀ hKr r) (r - (j + 1)) (j + 1) (by omega)
    refine outsideUpTo_of_links (hC.T_meas (j + 1) (by omega)) (fun U ↦ (hbd U).1)
      (fun g _ U ↦ ladCut_gauge hs_conj β₀ hKr (fun i hi ↦ wideCut_gauge (h.cut_gauge i hi)) hHi
        (r - (j + 1)) (j + 1) (by omega) g U) hD.gauge fun U U' _ hU' hag ↦ ?_
    have hχU' : χ (j + 1) U' ≠ 0 := fun h0 ↦ hU' (by
      rw [h0, mul_zero])
    have hv : ∀ ℓ : Link4D (scaleBox4D (j + 1) Nc), U ℓ ≠ U' ℓ → Rd (j + 1) ℓ ⊆ Λ (j + 1) :=
      fun ℓ hℓ ↦ by
        by_contra hcon
        exact hℓ (hag ℓ fun hm ↦ hcon (h.nest j hj1 ℓ hm))
    obtain ⟨hWc, hWpos⟩ := ladFine_props G hs β₀ Nc hKr r (j + 1)
    have key := kerStepMean_cut_le_of_ring (hKr.step (j + 1)).link hWc hWpos
      (h.cut (j + 1 + 1) (by omega)) (h.ring (j + 1) hj1 U' hχU') (ih (j + 1) (by omega) U' hχU')
      (h.price_exp (j + 1) hj1) (h.price (j + 1) hj1 U' hχU') hv
    have e : c (j + 1) + η (j + 1) + holeNumber c η J (j + 1 + 1) + b =
        c (j + 1) + (holeNumber c η J (j + 1 + 1) + b) + η (j + 1) := by ring
    rw [ladCut_step s β₀ Nc Kr (wideCut χ J) (by omega : j + 1 < r) H, holeNumber_step c η hj1, e,
      wideCut_of_le (by omega : j + 1 + 1 ≤ J)]
    exact key

/-- **THE COVARIANCES OF THE STEPS BELOW `J`** from the rings of these steps and the constancy of
    the block of the level `J`. -/
theorem RingsBelow.centreCov (h : RingsBelow s β₀ Nc Kr Rd r J Γ Λ χ c q η) (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hKr : LadderLaws G Nc Kr Rd) (hH : Continuous H)
    (hH0 : ∀ U, 0 ≤ H U)
    (hHi : ∀ (γ : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      H (gaugeTransform4D γ U) = H U) {b : ℝ} (hb : 0 ≤ b)
    (hfar : ∀ j, j + 1 = J → ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
      OutsideUpTo (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) (Γ j ∪ Λ j)
        (fun U ↦ heldWeight (Kr.ker j) (ladFine G s β₀ Nc Kr r j) V U * χ (j + 1) U) b
        (ladBlock s β₀ Nc Kr r H (j + 1)))
    {j : ℕ} (hj : j < J) (hPm : BddMeas (P (j + 1)))
    (hPr : ReadsTreeGaugeOn (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl)
      (Λ j) (P (j + 1))) (hCP : ∀ U, |P (j + 1) U| ≤ CP (j + 1))
    (hK : (Real.exp (c j + (holeNumber c η J (j + 1) + b)) - 1 + q j) / (1 - q j) ≤ K j)
    (V : Link4D (scaleBox4D j Nc) → G) (hV : χ j V ≠ 0) :
    CentreCov s β₀ Nc Kr r χ (wideCut χ J) P CP K H j V :=
  have hJr := h.le
  centreCov_of_ring hs hKr (by omega) (h.cut (j + 1) (by omega))
    (fun i hi ↦ isCutoff_wideCut (h.cut i hi)) hH hH0 (h.ring j hj V hV)
    (h.outsideUpTo hs hs_conj hKr hH hH0 hHi hfar (J - (j + 1)) j (by omega) V hV)
    (add_nonneg (h.c_nonneg j hj)
      (add_nonneg (holeNumber_nonneg h.c_nonneg h.η_nonneg (j + 1)) hb)) (h.q_nonneg j hj)
    (by linarith [Real.exp_pos (-η j), h.price_exp j hj]) (h.price j hj V hV) hPm hPr hCP hK

/-! ## Section 4. The pairing, and the moments of the annulus mean -/

/-- **THE PAIRING OF A FUNCTION OF THE FINEST FIELD WITH A FUNCTION `H ≥ 0`** against the weights of
    the levels, from the covariances of the steps near the centre at the fields where the cutoff of
    the level is not zero. -/
theorem abs_ladMean_mul_le_of_centreCov (hs : Continuous s) (hKr : LadderLaws G Nc Kr Rd)
    (hχ : ∀ i ≤ r, IsCutoff (χ i)) (hχ' : ∀ i ≤ r, IsCutoff (χ' i))
    (hχχ' : ∀ i ≤ r, ∀ V, χ i V ≤ χ' i V) {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hH0 : ∀ U, 0 ≤ H U) (hPc : ∀ i ≤ r, Continuous (P i))
    (hP0 : ∀ V, P 0 V = 0) (hCP0 : ∀ i, 0 ≤ CP i) (hCP : ∀ i ≤ r, ∀ V, |P i V| ≤ CP i)
    (hK0 : ∀ j < r, 0 ≤ K j) (hσc : ∀ i ≤ r, Continuous (σ i))
    (hσ : ∀ i ≤ r, ∀ V, 1 - χ i V ≤ σ i V)
    (hcov : ∀ j < r, ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
      CentreCov s β₀ Nc Kr r χ χ' P CP K H j V) :
    |ladMean s β₀ Nc Kr r r fun U ↦ F U * H U| ≤
      ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i fun V ↦
        cleanWeight s β₀ Nc Kr r F P σ CP (fun i ↦ ∑ l ∈ Finset.range (i + 1), CP (l + 1)) K i V *
          ladBlock s β₀ Nc Kr r H i V := by
  have main := pairing_le_of_cov (meanChain_ladder hs β₀ hKr r)
    (cutChain_ladder hs β₀ hKr hχ' hF hH hH0) (fun i hi ↦ ⟨(hχ i hi).meas, 1, fun U ↦ by
      rw [abs_of_nonneg ((hχ i hi).nonneg U)]
      exact (hχ i hi).le_one U⟩) hχχ' (fun i hi ↦ bddMeas_of_continuous (hPc i hi)) hP0 hCP0 hCP hK0
    hcov
  simp only [ladBlock_top] at main
  exact main.trans (sum_levels_le_cleanWeight hs hKr hF hH hH0 hχ hPc hCP0
    (fun i ↦ Finset.sum_nonneg fun l _ ↦ hCP0 (l + 1)) hσc hσ)

/-- **THE MOMENTS OF THE ANNULUS MEAN FROM THE COVARIANCES OF THE STEPS NEAR THE CENTRE**: on a cube
    that is the finest box of a ladder, for a continuous gauge invariant cell field `ψ z`, `F` the
    field less its mean, functions `P i` with `|P i| ≤ CP i`, `P 0 = 0`, cutoffs `χ i ≤ χ' i` with
    continuous majorants `σ i ≥ 1 - χ i`. If for every continuous gauge invariant `H ≥ 0` of the
    links outside the ball of the radius `R` about `z` and every step `j < r` the covariance
    `CentreCov` holds at the fields with `χ j V ≠ 0`, then for `θ i > 0` with the sum one and every
    `n` Wilson's mean of the `(n + 2)`-th power of the centred annulus mean is at most
    `Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ ladMean i (cleanWeight i ^ (n + 2))`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_centreCov (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hKr : LadderLaws G Nc Kr Rd)
    (hχ : ∀ i ≤ r, IsCutoff (χ i)) (hχ' : ∀ i ≤ r, IsCutoff (χ' i))
    (hχχ' : ∀ i ≤ r, ∀ V, χ i V ≤ χ' i V) {M' R : ℕ} [NeZero M'] (h : scaleBox4D r Nc = cube4 M')
    (hR : 1 ≤ R) {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    (hψi : ∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
      ψ z (gaugeTransform4D γ U) = ψ z U)
    (hPc : ∀ i ≤ r, Continuous (P i)) (hP0 : ∀ V, P 0 V = 0) (hCP0 : ∀ i, 0 ≤ CP i)
    (hCP : ∀ i ≤ r, ∀ V, |P i V| ≤ CP i) (hK0 : ∀ j < r, 0 ≤ K j)
    (hσc : ∀ i ≤ r, Continuous (σ i)) (hσ : ∀ i ≤ r, ∀ V, 1 - χ i V ≤ σ i V)
    (hcov : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H → (∀ U, 0 ≤ H U) →
      (∀ (γ : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
        H (gaugeTransform4D γ U) = H U) →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ j < r, ∀ V : Link4D (scaleBox4D j Nc) → G, χ j V ≠ 0 →
        CentreCov s β₀ Nc Kr r χ χ' P CP K (fun U ↦ H (castCfg h U)) j V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1) (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M') (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r i fun V ↦
        cleanWeight s β₀ Nc Kr r (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P σ CP
          (fun i ↦ ∑ l ∈ Finset.range (i + 1), CP (l + 1)) K i V ^ (n + 2) :=
  ymExpect4D_abs_pow_annulusCondCentred_le_of_pairing hs hs_conj hKr h hR z hψ hψi hPc hCP0
    (fun _ ↦ Finset.sum_nonneg fun l _ ↦ hCP0 (l + 1)) hK0 hσc
    (fun i hi V ↦ (sub_nonneg.mpr ((hχ i hi).le_one V)).trans (hσ i hi V))
    (fun H hHc hH0 hHi hHo ↦ abs_ladMean_mul_le_of_centreCov hs hKr hχ hχ' hχχ'
      ((hψ.comp (continuous_castCfg h)).sub continuous_const) (hHc.comp (continuous_castCfg h))
      (fun _ ↦ hH0 _) hPc hP0 hCP0 hCP hK0 hσc hσ (hcov H hHc hH0 hHi hHo)) hθ hθ1 n

end Ladder

end

end Aperanton.MomentsOfTheAnnulusMeanFromTheConstancyOfTheBlocksNearTheCentre4D
