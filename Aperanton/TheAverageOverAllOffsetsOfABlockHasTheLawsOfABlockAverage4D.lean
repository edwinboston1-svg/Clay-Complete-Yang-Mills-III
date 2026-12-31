/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D
import Aperanton.ChainOfBlockAveragesContractsAKernelNullOnGradientsAlongTheLiftsOfACoarseLink4D
import Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
import Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
/-!
# The average over all offsets of a block has the laws of a block average

Namespace `Aperanton.TheAverageOverAllOffsetsOfABlockHasTheLawsOfABlockAverage4D`.

## What it binds

`allOffsetsAvg` is the average of the paths of a coarse link over all sixteen offsets of its block
of side two, `avgDecimation` the average of the sixteen decimations and `avgConnector` the averaged
path from the corner of a block (root 2469). `StepLaws` are the laws of one block average and
`NearWeights` the weights of two consecutive lattices with the factor `Λ` (root 2827).
`blockWeight L ℓ z` is the weight of the starts `z` of the lines of `L` links of a coarse link `ℓ`
in a framed block step, and `coarseOf L z` the block of side `L` of a site (root 2964).

## What it proves

1. `offsetLin`: the average over the sixteen offsets as a linear map of the real link fields.
2. `pullOf_offsetLin`: THE PULL OF A CURRENT THAT VANISHES ON THE FIELDS WITHOUT CURL is, at a fine
   link, one sixteenth of the sum of its values at the block of the first end of the link and at the
   block of the site one step behind it. `pullSize_pullOf_offsetLin_le`: it divides the size of the
   current by four, up to one power of `Λ`.
3. `stepLaws_offsetLin`: THE AVERAGE OVER ALL SIXTEEN OFFSETS HAS THE LAWS OF A BLOCK AVERAGE with
   the first power of `Λ`: gradients, shifts, the reading of the corner up to the curls, the
   contraction modulo a gradient, the pull, and the sums of the coefficients.
4. `iterOffset_eq_blockWeight`: THE MEAN OF THE LINES OF A FRAMED BLOCK STEP OF SIDE `2 ^ J` is, up
   to a coarse gradient, `J` averages over the sixteen offsets, one after another.

## The proof

The average is the average of the decimations less the coarse gradient of the connectors. A current
that vanishes on the fields without curl does not see the gradient, and a fine link is read by two
of the decimations, which gives the pull and its norm by the inequality of the two squares. The
coefficients are those of the decimations, whose sum is one eighth, and of one function of the
coarse sites that lives on one block. For the last statement the lines of the average of the
decimations are the averages of the lines of twice the length, and gradients go to gradients.

## The row

The chains of block averages (root 2828) take any averages with the laws: the sizes and the tails of
the lifts through them are free of the depth. With statement 4 the linear theory of a framed block
step of side `2 ^ J` is that of `J` such averages, so these numbers serve it for every side.

## The constants at the values the hypotheses force

At `Λ = 1`: the contraction is `1 / 4` (the laws ask `17 / 36`), the pull `1 / 4`, the reading of
the corner `256`, the sum of a row at most `10`, of a column at most `33` (the laws ask `80`).

## The controls

A field constant in space: its average of decimations is twice the field and the contraction is an
equality. The forged claim asks the law of the pull for every current: for a current on one link the
connectors add terms, and the size of the pull is above a quarter of that of the current.

## The field it works towards

The second derivative at the unit field of the weight of every level of a tower of framed block
steps and the lifts of its fields, for the exchange of outsides at every level (roots 2982, 3002) in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`allOffsetsAvg_smul`; `offsetLin`; `offsetLin_apply`; `offsetLin_eq`; `avgDecimation_real`;
`card_offsets`; `abs_offsetLin_le`; `wNormSq_avgDecimation_le`; `near_offsetLin`; `back_of_add`;
`linkPair_avgDecimation`; `pullOf_offsetLin`; `sum_fineBlock`; `wNormSq_pullOf_offsetLin_le`;
`fineBlock_shift_shift`; `fineBlock_back_back`; `backDiff_pullOf_offsetLin`;
`wLongSq_pullOf_offsetLin_le`; `pullSize_pullOf_offsetLin_le`; `avgCoeff_offsetLin`;
`linFwdTrans_eq_zero`; `avgConnector_eq_zero`; `avgConnector_single_eq_zero`; `abs_single_le`;
`row_offsetLin`; `sum_avgDecimation`; `col_offsetLin`; `range_offsetLin`; `stepLaws_offsetLin`;
`stepLaws_offsetLin_three`; `lineSum`; `lineSum_double`; `lineSum_avgDecimation`; `iterOffset`;
`blockSeq`; `blockLines`; `blockLines_avgDecimation`; `iterOffset_grad`; `iterOffset_eq`;
`coarseOf_eq_blockSeq`; `iterOffset_eq_blockWeight`.

## The domain of the statements

Every torus with four sides; real link fields; every side `2 ^ J` of the blocks; all weights with
the factor `Λ`.
-/

set_option autoImplicit false

namespace Aperanton.TheAverageOverAllOffsetsOfABlockHasTheLawsOfABlockAverage4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_symm siteInfDist_triangle siteInfDist_shiftSite4D_le_one)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (allOffsetsAvg sum_blockSite_add)
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
  (avgConnector avgDecimation allOffsetsAvg_eq_avgDecimation_sub_grad allOffsetsAvg_latticeGrad
    allOffsetsAvg_add_fun)
open Aperanton.SixteenOffsetAverageInWeightedNorms4D (sum_weight_allOffsetsAvg_sub_corner_sq_le)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
  (backDiff backDiff_apply)
open Aperanton.ExactLawOfThePullInWeightedNorms4D (wNormSq wLongSq)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D (wCurlSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair ClosedNull linkPair_sub_right)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (linkPair_latticeGrad_of_closedNull)
open Aperanton.FormOfJBlockStepsIsUnchangedByTheShiftsOfTheLatticeAndSoIsItsPolar4D
  (shiftField linStapledPath_shiftField)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (linkPair_eq_sum eq_of_sum_mul_eq)
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
  (stepSite1 stepSite2 stepSite3 fineBlock4D_stepSites)
open Aperanton.ChainOfBlockAveragesContractsAKernelNullOnGradientsAlongTheLiftsOfACoarseLink4D
  (abs_avgConnector_le abs_linFwdTrans_le)
open Aperanton.LiftsThroughAChainOfBlockAveragesWithTheLawsAndTheirSizesFreeOfTheDepth4D
  (weightNear_of_near)
open Aperanton.OneStepLawsOfTheReflectedAndMixedBlockAveragesInWeightedNorms4D
  (shift_eq_add linFwdTrans_map_lin NearWeights siteInfDist_dbl_block_le cornerLin avgCoeff
    avg_eq_sum pullOf linkPair_pullOf pullSize StepLaws wNormSq_nn wCurlSq_nn)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_zero along_succ
  blockSite4D_along)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  blockWeight)
open private shift2_blockSite4D_cbh
  from Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D

open scoped BigOperators

/-! ## Section 1. The average over all sixteen offsets as a linear map -/

section Offset

variable {Nc Nf : Fin 4 → ℕ}

theorem allOffsetsAvg_smul (c : ℝ) (A : Link4D Nf → ℝ) :
    allOffsetsAvg (Nc := Nc) (c • A) = c • allOffsetsAvg (Nc := Nc) A := by
  funext ℓ
  have h1 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool),
      linFwdTrans (c • A) z η 1 = c * linFwdTrans A z η 1 :=
    fun z η ↦ linFwdTrans_map_lin (LinearMap.lsmul ℝ ℝ c) A z η 1
  have h3 : ∀ (z : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (c • A) z μ = c * linLongTwoStep A z μ := by
    intro z μ
    change c * A (z, μ) + c * A (shiftSite4D z μ, μ) =
      c * (A (z, μ) + A (shiftSite4D z μ, μ))
    ring
  have h2 : ∀ η : Fin 4 → Bool, linStapledPath (c • A) ℓ η 1 = c * linStapledPath A ℓ η 1 := by
    intro η
    unfold linStapledPath
    rw [h1, h1, h3]
    ring
  change (1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, linStapledPath (c • A) ℓ η 1 =
    c * ((1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, linStapledPath A ℓ η 1)
  simp only [h2]
  rw [← Finset.mul_sum]
  ring

variable (Nc Nf) in
/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS OF THE BLOCK** as a linear map of the real link
    fields. -/
def offsetLin : (Link4D Nf → ℝ) →ₗ[ℝ] (Link4D Nc → ℝ) where
  toFun A := allOffsetsAvg (Nc := Nc) A
  map_add' A B := allOffsetsAvg_add_fun A B
  map_smul' c A := allOffsetsAvg_smul c A

theorem offsetLin_apply (A : Link4D Nf → ℝ) :
    offsetLin Nc Nf A = allOffsetsAvg (Nc := Nc) A := rfl

/-- The average is the average of the sixteen decimations less a coarse gradient. -/
theorem offsetLin_eq (A : Link4D Nf → ℝ) :
    offsetLin Nc Nf A =
      avgDecimation (Nc := Nc) A - latticeGrad4D (avgConnector (Nc := Nc) A) :=
  funext fun ℓ ↦ allOffsetsAvg_eq_avgDecimation_sub_grad A ℓ

theorem avgDecimation_real (A : Link4D Nf → ℝ) (x : Site4D Nc) (μ : Fin 4) :
    avgDecimation (Nc := Nc) A (x, μ) = 1 / 16 * ∑ η : Fin 4 → Bool,
      (A (blockSite4D x η, μ) + A (blockSite4D x η + Pi.single μ 1, μ)) := by
  simp only [← shift_eq_add]
  rfl

theorem card_offsets : Fintype.card (Fin 4 → Bool) = 16 := by decide

/-- The average of a field that is at most `B` is at most `10 B`: ten links on a path. -/
theorem abs_offsetLin_le {A : Link4D Nf → ℝ} {B : ℝ} (hB : ∀ e, |A e| ≤ B) (ℓ : Link4D Nc) :
    |offsetLin Nc Nf A ℓ| ≤ 10 * B := by
  have h1 : ∀ η : Fin 4 → Bool, |linStapledPath A ℓ η 1| ≤ 10 * B := by
    intro η
    have a1 := abs_linFwdTrans_le hB (dblSite4D ℓ.1) η 1
    have a2 := abs_linFwdTrans_le hB (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η 1
    have a3 : |linLongTwoStep A (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2| ≤ 2 * B := by
      refine (abs_add_le _ _).trans ?_
      linarith [hB (blockSite4D ℓ.1 η, ℓ.2), hB (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)]
    unfold linStapledPath
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have h2 : |∑ η : Fin 4 → Bool, linStapledPath A ℓ η 1| ≤ ∑ _η : Fin 4 → Bool, 10 * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ h1 η)
  rw [Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul, Nat.cast_ofNat] at h2
  change |(1 / 16 : ℝ) * ∑ η : Fin 4 → Bool, linStapledPath A ℓ η 1| ≤ 10 * B
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  linarith

end Offset

/-! ## Section 2. The contraction and the pull with weights -/

section Weighted

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
variable {ω : Site4D Nc → ℝ} {ω' : Site4D Nf → ℝ} {Λ : ℝ}

/-- **THE AVERAGE OF THE DECIMATIONS CONTRACTS THE SQUARED NORM BY ONE QUARTER**, with weights:
    every fine link of a direction is read twice with the weight `1 / 16`. -/
theorem wNormSq_avgDecimation_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) (hw : NearWeights ω ω' Λ)
    (A : Link4D Nf → ℝ) :
    wNormSq ω (avgDecimation (Nc := Nc) A) ≤ Λ / 4 * wNormSq ω' A := by
  have hW := weightNear_of_near hNf hw
  have hx : ∀ (μ : Fin 4) (x : Site4D Nc), ω x * avgDecimation (Nc := Nc) A (x, μ) ^ 2 ≤
      Λ / 8 * ((∑ η : Fin 4 → Bool, ω' (blockSite4D x η) * A (blockSite4D x η, μ) ^ 2) +
        ∑ η : Fin 4 → Bool, ω' (blockSite4D x η + Pi.single μ 1) *
          A (blockSite4D x η + Pi.single μ 1, μ) ^ 2) := by
    intro μ x
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
      (f := fun η ↦ A (blockSite4D x η, μ) + A (blockSite4D x η + Pi.single μ 1, μ))
    rw [Finset.card_univ, card_offsets, Nat.cast_ofNat] at h1
    have h2 : ∀ η : Fin 4 → Bool,
        ω x * (A (blockSite4D x η, μ) + A (blockSite4D x η + Pi.single μ 1, μ)) ^ 2 ≤
          2 * Λ * (ω' (blockSite4D x η) * A (blockSite4D x η, μ) ^ 2 +
            ω' (blockSite4D x η + Pi.single μ 1) *
              A (blockSite4D x η + Pi.single μ 1, μ) ^ 2) := by
      intro η
      have a1 := (hW x η).1
      have a2 := ((hW x η).2 μ).1
      rw [shift_eq_add] at a2
      have b1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (A (blockSite4D x η, μ)))
      have b2 := mul_le_mul_of_nonneg_right a2
        (sq_nonneg (A (blockSite4D x η + Pi.single μ 1, μ)))
      have b3 := mul_le_mul_of_nonneg_left (add_sq_le (a := A (blockSite4D x η, μ))
        (b := A (blockSite4D x η + Pi.single μ 1, μ))) (hw.pos x).le
      linarith only [b1, b2, b3]
    have h3 := Finset.sum_le_sum fun η (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦ h2 η
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 (hw.pos x).le
    rw [avgDecimation_real, mul_pow]
    linarith only [h3, h4]
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc, ω x * avgDecimation (Nc := Nc) A (x, μ) ^ 2 ≤
      Λ / 4 * ∑ y : Site4D Nf, ω' y * A (y, μ) ^ 2 := by
    intro μ
    have k1 := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ω' y * A (y, μ) ^ 2) 0
    simp only [add_zero] at k1
    have k2 := sum_blockSite_add hNf (fun y : Site4D Nf ↦ ω' y * A (y, μ) ^ 2) (Pi.single μ 1)
    have k3 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hx μ x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, k1, k2] at k3
    linarith only [k3]
  have e1 : wNormSq ω (avgDecimation (Nc := Nc) A) =
      ∑ μ : Fin 4, ∑ x : Site4D Nc, ω x * avgDecimation (Nc := Nc) A (x, μ) ^ 2 := by
    unfold wNormSq
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  have e2 : wNormSq ω' A = ∑ μ : Fin 4, ∑ y : Site4D Nf, ω' y * A (y, μ) ^ 2 := by
    unfold wNormSq
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ hμ μ

/-- Up to the curls the average reads the two links at the corner of the block. -/
theorem near_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) (hw : NearWeights ω ω' Λ)
    (A : Link4D Nf → ℝ) :
    wNormSq ω (offsetLin Nc Nf A - cornerLin A) ≤ 256 * Λ * wCurlSq ω' A :=
  sum_weight_allOffsetsAvg_sub_corner_sq_le hNf ω ω' (fun x ↦ (hw.pos x).le)
    (fun y ↦ (hw.pos' y).le) hw.nonneg (weightNear_of_near hNf hw) A

theorem back_of_add (y : Site4D Nf) (μ : Fin 4) :
    (stepEquiv μ).symm (y + Pi.single μ 1) = y := by
  rw [← shift_eq_add]
  exact (stepEquiv μ).symm_apply_apply y

/-- The pairing of a coarse current with the average of the decimations. -/
theorem linkPair_avgDecimation (hNf : ∀ μ, Nf μ = 2 * Nc μ) (k : Link4D Nc → ℝ)
    (A : Link4D Nf → ℝ) :
    linkPair k (avgDecimation (Nc := Nc) A) = ∑ e : Link4D Nf,
      1 / 16 * (k (fineBlock4D hNf e.1, e.2) +
        k (fineBlock4D hNf ((stepEquiv e.2).symm e.1), e.2)) * A e := by
  have hμ : ∀ μ : Fin 4,
      ∑ x : Site4D Nc, k (x, μ) * avgDecimation (Nc := Nc) A (x, μ) =
        ∑ y : Site4D Nf, 1 / 16 * (k (fineBlock4D hNf y, μ) +
          k (fineBlock4D hNf ((stepEquiv μ).symm y), μ)) * A (y, μ) := by
    intro μ
    have h1 := sum_blockSite_add hNf
      (fun y : Site4D Nf ↦ k (fineBlock4D hNf y, μ) * A (y, μ)) 0
    have h2 := sum_blockSite_add hNf
      (fun y : Site4D Nf ↦ k (fineBlock4D hNf ((stepEquiv μ).symm y), μ) * A (y, μ))
      (Pi.single μ 1)
    simp only [add_zero, fineBlock4D_blockSite4D hNf] at h1
    simp only [back_of_add, fineBlock4D_blockSite4D hNf] at h2
    calc ∑ x : Site4D Nc, k (x, μ) * avgDecimation (Nc := Nc) A (x, μ)
        = ∑ x : Site4D Nc, (1 / 16 * (∑ η : Fin 4 → Bool, k (x, μ) * A (blockSite4D x η, μ)) +
            1 / 16 * ∑ η : Fin 4 → Bool,
              k (x, μ) * A (blockSite4D x η + Pi.single μ 1, μ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [avgDecimation_real, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ = 1 / 16 * (∑ y : Site4D Nf, k (fineBlock4D hNf y, μ) * A (y, μ)) +
            1 / 16 * ∑ y : Site4D Nf,
              k (fineBlock4D hNf ((stepEquiv μ).symm y), μ) * A (y, μ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
      _ = ∑ y : Site4D Nf, 1 / 16 * (k (fineBlock4D hNf y, μ) +
            k (fineBlock4D hNf ((stepEquiv μ).symm y), μ)) * A (y, μ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [linkPair_eq_sum, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun μ _ ↦ hμ μ

/-- **THE PULL OF A CURRENT THAT VANISHES ON THE FIELDS WITHOUT CURL**: at a fine link one sixteenth
    of the sum of its values at the block of the first end of the link and at the block of the site
    one step behind it. -/
theorem pullOf_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ} (hk : ClosedNull k)
    (y : Site4D Nf) (μ : Fin 4) :
    pullOf (offsetLin Nc Nf) k (y, μ) = 1 / 16 * (k (fineBlock4D hNf y, μ) +
      k (fineBlock4D hNf ((stepEquiv μ).symm y), μ)) := by
  have h : pullOf (offsetLin Nc Nf) k = fun e : Link4D Nf ↦
      1 / 16 * (k (fineBlock4D hNf e.1, e.2) +
        k (fineBlock4D hNf ((stepEquiv e.2).symm e.1), e.2)) := by
    refine eq_of_sum_mul_eq fun A ↦ ?_
    rw [← linkPair_eq_sum (pullOf (offsetLin Nc Nf) k) A, linkPair_pullOf, offsetLin_eq,
      linkPair_sub_right, linkPair_latticeGrad_of_closedNull hk, sub_zero]
    exact linkPair_avgDecimation hNf k A
  exact congrFun h (y, μ)

/-- A sum over the fine sites of a function of their blocks. -/
theorem sum_fineBlock (hNf : ∀ μ, Nf μ = 2 * Nc μ) (g : Site4D Nc → ℝ) :
    ∑ y : Site4D Nf, g (fineBlock4D hNf y) = 16 * ∑ x, g x := by
  have h := sum_blockSite_add hNf (fun y : Site4D Nf ↦ g (fineBlock4D hNf y)) 0
  simp only [add_zero, fineBlock4D_blockSite4D hNf] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, card_offsets, nsmul_eq_mul, Nat.cast_ofNat]

/-- The pull divides the squared norm by four. -/
theorem wNormSq_pullOf_offsetLin_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ}
    (hk : ClosedNull k) (hw : NearWeights ω ω' Λ) :
    wNormSq ω' (pullOf (offsetLin Nc Nf) k) ≤ Λ / 4 * wNormSq ω k := by
  have hμ : ∀ μ : Fin 4, ∑ y : Site4D Nf, ω' y * pullOf (offsetLin Nc Nf) k (y, μ) ^ 2 ≤
      Λ / 4 * ∑ x : Site4D Nc, ω x * k (x, μ) ^ 2 := by
    intro μ
    have h0 := sum_fineBlock hNf fun x ↦ Λ * ω x * k (x, μ) ^ 2
    have h1 : ∑ y : Site4D Nf, ω' y * k (fineBlock4D hNf y, μ) ^ 2 ≤
        ∑ y : Site4D Nf, Λ * ω (fineBlock4D hNf y) * k (fineBlock4D hNf y, μ) ^ 2 :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hw.block hNf y).2 (sq_nonneg _)
    have h2 : ∑ y : Site4D Nf, ω' y * k (fineBlock4D hNf ((stepEquiv μ).symm y), μ) ^ 2 ≤
        ∑ y : Site4D Nf, Λ * ω (fineBlock4D hNf y) * k (fineBlock4D hNf y, μ) ^ 2 := by
      rw [← Equiv.sum_comp (stepEquiv μ) fun y : Site4D Nf ↦
        ω' y * k (fineBlock4D hNf ((stepEquiv μ).symm y), μ) ^ 2]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [Equiv.symm_apply_apply]
      refine mul_le_mul_of_nonneg_right (hw.near _ _ ?_).2 (sq_nonneg _)
      have b1 := siteInfDist_dbl_block_le hNf y
      have b2 := siteInfDist_shiftSite4D_le_one y μ
      have b3 := siteInfDist_triangle (shiftSite4D y μ) y
        (dblSite4D (Nf := Nf) (fineBlock4D hNf y))
      rw [siteInfDist_symm] at b2
      change siteInfDist (shiftSite4D y μ) (dblSite4D (Nf := Nf) (fineBlock4D hNf y)) ≤ 3
      omega
    have h3 : ∀ y : Site4D Nf, ω' y * pullOf (offsetLin Nc Nf) k (y, μ) ^ 2 ≤
        1 / 128 * (ω' y * k (fineBlock4D hNf y, μ) ^ 2 +
          ω' y * k (fineBlock4D hNf ((stepEquiv μ).symm y), μ) ^ 2) := by
      intro y
      rw [pullOf_offsetLin hNf hk]
      have a := mul_le_mul_of_nonneg_left (add_sq_le (a := k (fineBlock4D hNf y, μ))
        (b := k (fineBlock4D hNf ((stepEquiv μ).symm y), μ))) (hw.pos' y).le
      rw [mul_pow]
      linarith only [a]
    have h4 := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Site4D Nf))) ↦ h3 y
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h4
    have h5 : ∑ x : Site4D Nc, Λ * ω x * k (x, μ) ^ 2 =
        Λ * ∑ x : Site4D Nc, ω x * k (x, μ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    rw [h5] at h0
    linarith only [h0, h1, h2, h4]
  have e1 : wNormSq ω' (pullOf (offsetLin Nc Nf) k) =
      ∑ μ : Fin 4, ∑ y : Site4D Nf, ω' y * pullOf (offsetLin Nc Nf) k (y, μ) ^ 2 := by
    unfold wNormSq
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  have e2 : wNormSq ω k = ∑ μ : Fin 4, ∑ x : Site4D Nc, ω x * k (x, μ) ^ 2 := by
    unfold wNormSq
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ hμ μ

/-- The block of the site two steps ahead is the next block. -/
theorem fineBlock_shift_shift (hNf : ∀ μ, Nf μ = 2 * Nc μ) (z : Site4D Nf) (μ : Fin 4) :
    fineBlock4D hNf (shiftSite4D (shiftSite4D z μ) μ) =
      shiftSite4D (fineBlock4D hNf z) μ := by
  obtain ⟨⟨x, η⟩, rfl⟩ := (blockSiteEquiv hNf).surjective z
  change fineBlock4D hNf (shiftSite4D (shiftSite4D (blockSite4D x η) μ) μ) =
    shiftSite4D (fineBlock4D hNf (blockSite4D x η)) μ
  rw [shift2_blockSite4D_cbh hNf x μ η, fineBlock4D_blockSite4D, fineBlock4D_blockSite4D]

/-- The block of the site two steps back is the block behind. -/
theorem fineBlock_back_back (hNf : ∀ μ, Nf μ = 2 * Nc μ) (y : Site4D Nf) (μ : Fin 4) :
    fineBlock4D hNf ((stepEquiv μ).symm ((stepEquiv μ).symm y)) =
      (stepEquiv μ).symm (fineBlock4D hNf y) := by
  have e1 : ∀ w : Site4D Nf, shiftSite4D ((stepEquiv μ).symm w) μ = w :=
    fun w ↦ (stepEquiv μ).apply_symm_apply w
  have h := fineBlock_shift_shift hNf ((stepEquiv μ).symm ((stepEquiv μ).symm y)) μ
  rw [e1, e1] at h
  rw [h]
  exact ((stepEquiv μ).symm_apply_apply _).symm

/-- The differences of the pull along the direction of a link are one sixteenth of those of the
    current. -/
theorem backDiff_pullOf_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ}
    (hk : ClosedNull k) (y : Site4D Nf) (μ : Fin 4) :
    backDiff (pullOf (offsetLin Nc Nf) k) y μ =
      1 / 16 * backDiff k (fineBlock4D hNf y) μ := by
  rw [backDiff_apply, backDiff_apply, pullOf_offsetLin hNf hk, pullOf_offsetLin hNf hk,
    fineBlock_back_back hNf]
  ring

theorem wLongSq_pullOf_offsetLin_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ}
    (hk : ClosedNull k) (hw : NearWeights ω ω' Λ) :
    wLongSq ω' (pullOf (offsetLin Nc Nf) k) ≤ Λ / 16 * wLongSq ω k := by
  have h0 := sum_fineBlock hNf fun x ↦ ω x * ∑ μ : Fin 4, backDiff k x μ ^ 2
  have h1 : ∀ y : Site4D Nf,
      ω' y * ∑ μ : Fin 4, backDiff (pullOf (offsetLin Nc Nf) k) y μ ^ 2 ≤
        Λ / 256 * (ω (fineBlock4D hNf y) *
          ∑ μ : Fin 4, backDiff k (fineBlock4D hNf y) μ ^ 2) := by
    intro y
    have e : ∑ μ : Fin 4, backDiff (pullOf (offsetLin Nc Nf) k) y μ ^ 2 =
        1 / 256 * ∑ μ : Fin 4, backDiff k (fineBlock4D hNf y) μ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [backDiff_pullOf_offsetLin hNf hk]
      ring
    have hs : 0 ≤ ∑ μ : Fin 4, backDiff k (fineBlock4D hNf y) μ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h := mul_le_mul_of_nonneg_right (hw.block hNf y).2 hs
    rw [e]
    linarith only [h]
  have h2 := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Site4D Nf))) ↦ h1 y
  rw [← Finset.mul_sum, h0] at h2
  unfold wLongSq
  linarith only [h2]

/-- **THE PULL DIVIDES THE SIZE OF A CURRENT BY FOUR.** -/
theorem pullSize_pullOf_offsetLin_le (hNf : ∀ μ, Nf μ = 2 * Nc μ) {k : Link4D Nc → ℝ}
    (hk : ClosedNull k) (hw : NearWeights ω ω' Λ) :
    pullSize ω' (pullOf (offsetLin Nc Nf) k) ≤ Λ / 4 * pullSize ω k := by
  have h1 := wNormSq_pullOf_offsetLin_le hNf hk hw
  have h2 := wLongSq_pullOf_offsetLin_le hNf hk hw
  have h3 : 0 ≤ wLongSq ω k := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hw.pos x).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h4 := mul_nonneg hw.nonneg h3
  unfold pullSize
  linarith only [h1, h2, h4]

end Weighted

/-! ## Section 3. The coefficients, and the laws -/

section Coefficients

variable {Nc Nf : Fin 4 → ℕ}

theorem avgCoeff_offsetLin (ℓ : Link4D Nc) (e : Link4D Nf) :
    avgCoeff (offsetLin Nc Nf) ℓ e =
      avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ -
        (avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) (shiftSite4D ℓ.1 ℓ.2) -
          avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ.1) :=
  congrFun (offsetLin_eq (Pi.single e (1 : ℝ))) ℓ

variable [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- A path sum from the corner of a block reads the links of the block alone. -/
theorem linFwdTrans_eq_zero (hNf : ∀ μ, Nf μ = 2 * Nc μ) {A : Link4D Nf → ℝ} {x : Site4D Nc}
    (h : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = x → A e = 0) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : linFwdTrans A (dblSite4D (Nf := Nf) x) η σ = 0 := by
  obtain ⟨s0, s1, s2, s3⟩ := fineBlock4D_stepSites hNf x η σ
  have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), fineBlock4D hNf y = x →
      linCondStep A y ν b = 0 := by
    intro y ν b hy
    cases b
    · rfl
    · exact h (y, ν) hy
  change linCondStep A (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) +
    linCondStep A (stepSite1 (Nf := Nf) x η σ) (σ 1) (η (σ 1)) +
    linCondStep A (stepSite2 (Nf := Nf) x η σ) (σ 2) (η (σ 2)) +
    linCondStep A (stepSite3 (Nf := Nf) x η σ) (σ 3) (η (σ 3)) = 0
  rw [hc _ _ _ s0, hc _ _ _ s1, hc _ _ _ s2, hc _ _ _ s3]
  norm_num

theorem avgConnector_eq_zero (hNf : ∀ μ, Nf μ = 2 * Nc μ) {A : Link4D Nf → ℝ} {x : Site4D Nc}
    (h : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = x → A e = 0) :
    avgConnector (Nc := Nc) A x = 0 := by
  unfold avgConnector
  simp only [linFwdTrans_eq_zero hNf h, Finset.sum_const_zero, smul_zero]

theorem avgConnector_single_eq_zero (hNf : ∀ μ, Nf μ = 2 * Nc μ) {e : Link4D Nf}
    {x : Site4D Nc} (h : fineBlock4D hNf e.1 ≠ x) :
    avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) x = 0 :=
  avgConnector_eq_zero hNf fun e' he' ↦ by
    have h2 : e' ≠ e := fun e1 ↦ h (by rw [← e1, he'])
    rw [Pi.single_apply]
    exact ite_eq_right h2

omit [∀ μ, NeZero (Nf μ)] in
theorem abs_single_le (e e' : Link4D Nf) :
    |(Pi.single e (1 : ℝ) : Link4D Nf → ℝ) e'| ≤ 1 := by
  by_cases h : e' = e
  · rw [h, Pi.single_eq_same, abs_one]
  · rw [Pi.single_eq_of_ne h, abs_zero]
    exact zero_le_one

omit [∀ μ, NeZero (Nc μ)] in
theorem row_offsetLin (ℓ : Link4D Nc) : ∑ e, |avgCoeff (offsetLin Nc Nf) ℓ e| ≤ 10 := by
  obtain ⟨A, hA⟩ : ∃ A : Link4D Nf → ℝ, ∀ e,
      |A e| ≤ 1 ∧ avgCoeff (offsetLin Nc Nf) ℓ e * A e = |avgCoeff (offsetLin Nc Nf) ℓ e| := by
    refine ⟨fun e ↦ if 0 ≤ avgCoeff (offsetLin Nc Nf) ℓ e then 1 else -1, fun e ↦ ?_⟩
    by_cases h : 0 ≤ avgCoeff (offsetLin Nc Nf) ℓ e
    · simp only [h, ↓reduceIte, mul_one, abs_one, le_refl, true_and]
      exact (abs_of_nonneg h).symm
    · simp only [h, ↓reduceIte, mul_neg, mul_one, abs_neg, abs_one, le_refl, true_and]
      exact (abs_of_neg (not_le.mp h)).symm
  have h1 : offsetLin Nc Nf A ℓ = ∑ e, |avgCoeff (offsetLin Nc Nf) ℓ e| := by
    rw [avg_eq_sum]
    exact Finset.sum_congr rfl fun e _ ↦ (hA e).2
  rw [← h1]
  have h2 := abs_offsetLin_le (Nc := Nc) (fun e ↦ (hA e).1) ℓ
  linarith [le_abs_self (offsetLin Nc Nf A ℓ)]

/-- The sum over the coarse links of the averages of the decimations. -/
theorem sum_avgDecimation (hNf : ∀ μ, Nf μ = 2 * Nc μ) (A : Link4D Nf → ℝ) :
    ∑ ℓ : Link4D Nc, avgDecimation (Nc := Nc) A ℓ = 1 / 8 * ∑ e, A e := by
  have hμ : ∀ μ : Fin 4, ∑ x : Site4D Nc, avgDecimation (Nc := Nc) A (x, μ) =
      1 / 8 * ∑ y : Site4D Nf, A (y, μ) := by
    intro μ
    have k1 := sum_blockSite_add hNf (fun y : Site4D Nf ↦ A (y, μ)) 0
    simp only [add_zero] at k1
    have k2 := sum_blockSite_add hNf (fun y : Site4D Nf ↦ A (y, μ)) (Pi.single μ 1)
    simp only [avgDecimation_real, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, k1, k2]
    ring
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ hμ μ

theorem col_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ∑ ℓ : Link4D Nc, |avgCoeff (offsetLin Nc Nf) ℓ e| ≤ 80 := by
  have h1 : ∑ ℓ : Link4D Nc, |avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ| = 1 / 8 := by
    have a1 : ∀ e', 0 ≤ (Pi.single e (1 : ℝ) : Link4D Nf → ℝ) e' := by
      intro e'
      by_cases h : e' = e
      · rw [h, Pi.single_eq_same]
        exact zero_le_one
      · rw [Pi.single_eq_of_ne h]
    have a2 : ∀ ℓ : Link4D Nc, |avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ| =
        avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ := by
      intro ℓ
      refine abs_of_nonneg ?_
      obtain ⟨x, μ⟩ := ℓ
      rw [avgDecimation_real]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun η _ ↦ add_nonneg (a1 _) (a1 _))
    simp only [a2]
    rw [sum_avgDecimation hNf, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte, mul_one]
  have h2 : ∑ x : Site4D Nc, |avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) x| ≤ 4 := by
    rw [Finset.sum_eq_single (fineBlock4D hNf e.1)
      (fun x _ hx ↦ by rw [avgConnector_single_eq_zero hNf hx.symm, abs_zero])
      fun h ↦ absurd (Finset.mem_univ _) h]
    refine (abs_avgConnector_le (B := 1) (abs_single_le e) _).trans (le_of_eq ?_)
    norm_num
  have h3 : ∀ μ : Fin 4, ∑ x : Site4D Nc,
      |avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) (shiftSite4D x μ)| ≤ 4 := by
    intro μ
    refine (le_of_eq ?_).trans h2
    exact Equiv.sum_comp (stepEquiv μ) fun x : Site4D Nc ↦
      |avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) x|
  have h4 : ∀ ℓ : Link4D Nc, |avgCoeff (offsetLin Nc Nf) ℓ e| ≤
      |avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ| +
        (|avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) (shiftSite4D ℓ.1 ℓ.2)| +
          |avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ.1|) := by
    intro ℓ
    rw [avgCoeff_offsetLin]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
  have h5 : ∑ ℓ : Link4D Nc,
      (|avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) (shiftSite4D ℓ.1 ℓ.2)| +
        |avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) ℓ.1|) ≤ ∑ _μ : Fin 4, (8 : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    change ∑ x : Site4D Nc,
      (|avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) (shiftSite4D x μ)| +
        |avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) x|) ≤ 8
    rw [Finset.sum_add_distrib]
    linarith [h2, h3 μ]
  have h6 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Link4D Nc))) ↦ h4 ℓ
  rw [Finset.sum_add_distrib, h1] at h6
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  linarith

theorem range_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc) (e : Link4D Nf)
    (h : avgCoeff (offsetLin Nc Nf) ℓ e ≠ 0) :
    siteInfDist e.1 (dblSite4D (Nf := Nf) ℓ.1) ≤ 3 := by
  obtain ⟨x, μ⟩ := ℓ
  have hcell : ∀ η : Fin 4 → Bool,
      siteInfDist (blockSite4D (Nf := Nf) x η) (dblSite4D (Nf := Nf) x) ≤ 1 := by
    intro η
    have h := siteInfDist_dbl_block_le hNf (blockSite4D (Nf := Nf) x η)
    rwa [fineBlock4D_blockSite4D hNf] at h
  have hstep : ∀ y : Site4D Nf, siteInfDist (shiftSite4D y μ) (dblSite4D (Nf := Nf) x) ≤
      siteInfDist y (dblSite4D (Nf := Nf) x) + 1 := by
    intro y
    have h1 := siteInfDist_triangle (shiftSite4D y μ) y (dblSite4D (Nf := Nf) x)
    have h2 := siteInfDist_shiftSite4D_le_one y μ
    rw [siteInfDist_symm] at h2
    omega
  by_contra hc
  change ¬siteInfDist e.1 (dblSite4D (Nf := Nf) x) ≤ 3 at hc
  apply h
  have hD : avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) (x, μ) = 0 := by
    rw [avgDecimation_real]
    have h0 : ∀ η : Fin 4 → Bool,
        (Pi.single e (1 : ℝ) : Link4D Nf → ℝ) (blockSite4D x η, μ) +
          (Pi.single e (1 : ℝ) : Link4D Nf → ℝ) (blockSite4D x η + Pi.single μ 1, μ) = 0 := by
      intro η
      have n1 : ((blockSite4D x η, μ) : Link4D Nf) ≠ e := by
        intro h1
        rw [← h1] at hc
        exact hc ((hcell η).trans (by norm_num))
      have n2 : ((blockSite4D x η + Pi.single μ 1, μ) : Link4D Nf) ≠ e := by
        intro h1
        rw [← shift_eq_add] at h1
        rw [← h1] at hc
        have h2 := hstep (blockSite4D (Nf := Nf) x η)
        have h3 := hcell η
        exact hc (h2.trans (by omega))
      rw [Pi.single_eq_of_ne n1, Pi.single_eq_of_ne n2, add_zero]
    simp only [h0, Finset.sum_const_zero, mul_zero]
  have n0 : fineBlock4D hNf e.1 ≠ x := by
    intro h1
    have h2 := siteInfDist_dbl_block_le hNf e.1
    rw [h1] at h2
    omega
  have n1 : fineBlock4D hNf e.1 ≠ shiftSite4D x μ := by
    intro h1
    obtain ⟨⟨x', η⟩, h2⟩ := (blockSiteEquiv hNf).surjective e.1
    change blockSite4D x' η = e.1 at h2
    rw [← h2, fineBlock4D_blockSite4D] at h1
    have h3 := hstep (shiftSite4D (blockSite4D (Nf := Nf) x η) μ)
    have h4 := hstep (blockSite4D (Nf := Nf) x η)
    have h5 := hcell η
    rw [shift2_blockSite4D_cbh hNf x μ η, ← h1, h2] at h3
    omega
  rw [avgCoeff_offsetLin]
  change avgDecimation (Nc := Nc) (Pi.single e (1 : ℝ)) (x, μ) -
    (avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) (shiftSite4D x μ) -
      avgConnector (Nc := Nc) (Pi.single e (1 : ℝ)) x) = 0
  rw [hD, avgConnector_single_eq_zero hNf n1, avgConnector_single_eq_zero hNf n0, sub_zero,
    sub_zero]

/-- **THE AVERAGE OVER ALL SIXTEEN OFFSETS HAS THE LAWS OF A BLOCK AVERAGE**, with the first power
    of the factor of the weights. -/
theorem stepLaws_offsetLin (hNf : ∀ μ, Nf μ = 2 * Nc μ) : StepLaws (offsetLin Nc Nf) 1 where
  grad g := funext fun ℓ ↦ allOffsetsAvg_latticeGrad hNf g ℓ
  shift v A := by
    funext ℓ
    obtain ⟨x, μ⟩ := ℓ
    exact congrArg (fun S : ℝ ↦ (1 / 16 : ℝ) • S)
      (Finset.sum_congr rfl fun η _ ↦ linStapledPath_shiftField hNf v A x μ η 1)
  near ω ω' Λ hw A := by
    rw [pow_one]
    exact near_offsetLin hNf hw A
  contract A := by
    refine ⟨avgConnector A, fun _ hB ↦ abs_avgConnector_le hB, fun ω ω' Λ hw ↦ ?_⟩
    rw [pow_one, offsetLin_eq, sub_add_cancel]
    refine (wNormSq_avgDecimation_le hNf hw A).trans (mul_le_mul_of_nonneg_right ?_
      (wNormSq_nn (fun y ↦ (hw.pos' y).le) A))
    linarith [hw.nonneg]
  pull k hk ω ω' Λ hw := by
    rw [pow_one]
    exact pullSize_pullOf_offsetLin_le hNf hk hw
  row := row_offsetLin
  col := col_offsetLin hNf
  range := range_offsetLin hNf

/-- The laws with the third power, which the chains of root 2828 ask. -/
theorem stepLaws_offsetLin_three (hNf : ∀ μ, Nf μ = 2 * Nc μ) :
    StepLaws (offsetLin Nc Nf) 3 := (stepLaws_offsetLin hNf).mono (by norm_num)

end Coefficients

/-! ## Section 4. The averages one after another, and the mean over the lines of a large block -/

section Composite

/-- The sum of a real link field along `n` links of the axis `μ` from `x`. -/
def lineSum {M : Fin 4 → ℕ} (A : Link4D M → ℝ) (x : Site4D M) (μ : Fin 4) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, A (along x μ i, μ)

theorem lineSum_double {M : Fin 4 → ℕ} (A : Link4D M → ℝ) (x : Site4D M) (μ : Fin 4) (n : ℕ) :
    ∑ i ∈ Finset.range n, (A (along x μ (i + i), μ) + A (along x μ (i + i + 1), μ)) =
      lineSum A x μ (n + n) := by
  unfold lineSum
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : n + 1 + (n + 1) = n + n + 1 + 1 := by omega
    rw [Finset.sum_range_succ, ih, e, Finset.sum_range_succ, Finset.sum_range_succ]
    exact (add_assoc _ _ _).symm

/-- The lines of the average of the decimations are the averages of the lines of twice the
    length. -/
theorem lineSum_avgDecimation {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ, Nf μ = 2 * Nc μ) (A : Link4D Nf → ℝ) (z : Site4D Nc) (μ : Fin 4) (n : ℕ) :
    lineSum (avgDecimation (Nc := Nc) A) z μ n =
      1 / 16 * ∑ η : Fin 4 → Bool, lineSum A (blockSite4D z η) μ (n + n) := by
  simp only [← lineSum_double]
  rw [Finset.sum_comm, Finset.mul_sum]
  change ∑ i ∈ Finset.range n, avgDecimation (Nc := Nc) A (along z μ i, μ) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [avgDecimation_real]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [blockSite4D_along hNf, ← shift_eq_add, ← along_succ]

/-- The averages over the sixteen offsets of `J` steps, one after another. -/
def iterOffset (N : ℕ → Fin 4 → ℕ) : ∀ J, (Link4D (N J) → ℝ) →ₗ[ℝ] (Link4D (N 0) → ℝ)
  | 0 => LinearMap.id
  | J + 1 => iterOffset N J ∘ₗ offsetLin (N J) (N (J + 1))

variable {N : ℕ → Fin 4 → ℕ} [∀ j μ, NeZero (N j μ)]

/-- The site of the coarsest lattice in whose block of side `2 ^ J` a site `J` lattices below
    lies. -/
def blockSeq (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) : ∀ J, Site4D (N J) → Site4D (N 0)
  | 0, y => y
  | J + 1, y => blockSeq hN J (fineBlock4D (hN J) y)

/-- **THE MEAN OVER THE LINES OF A BLOCK**: of a real link field over the lines of `2 ^ J` links
    that start in the block of side `2 ^ J` of the first end of a coarse link. -/
def blockLines (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (J : ℕ) (A : Link4D (N J) → ℝ)
    (ℓ : Link4D (N 0)) : ℝ :=
  ((16 : ℝ) ^ J)⁻¹ *
    ∑ z : Site4D (N J), if blockSeq hN J z = ℓ.1 then lineSum A z ℓ.2 (2 ^ J) else 0

theorem blockLines_avgDecimation (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (J : ℕ)
    (A : Link4D (N (J + 1)) → ℝ) :
    blockLines hN J (avgDecimation (Nc := N J) A) = blockLines hN (J + 1) A := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  have h := sum_blockSite_add (hN J) (fun w : Site4D (N (J + 1)) ↦
    if blockSeq hN (J + 1) w = x then lineSum A w μ (2 ^ (J + 1)) else 0) 0
  simp only [add_zero] at h
  have h1 : ∀ z : Site4D (N J), (if blockSeq hN J z = x then
      lineSum (avgDecimation (Nc := N J) A) z μ (2 ^ J) else 0) =
      1 / 16 * ∑ η : Fin 4 → Bool, (if blockSeq hN (J + 1) (blockSite4D z η) = x then
        lineSum A (blockSite4D z η) μ (2 ^ (J + 1)) else 0) := by
    intro z
    have e : ∀ η : Fin 4 → Bool, blockSeq hN (J + 1) (blockSite4D z η) = blockSeq hN J z :=
      fun η ↦ congrArg (blockSeq hN J) (fineBlock4D_blockSite4D (hN J) z η)
    have e2 : (2 : ℕ) ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ, mul_two]
    simp only [e, e2]
    by_cases hz : blockSeq hN J z = x
    · simp only [hz, ↓reduceIte]
      exact lineSum_avgDecimation (hN J) A z μ (2 ^ J)
    · simp only [hz, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  change ((16 : ℝ) ^ J)⁻¹ * ∑ z : Site4D (N J), (if blockSeq hN J z = x then
      lineSum (avgDecimation (Nc := N J) A) z μ (2 ^ J) else 0) =
    ((16 : ℝ) ^ (J + 1))⁻¹ * ∑ w : Site4D (N (J + 1)),
      if blockSeq hN (J + 1) w = x then lineSum A w μ (2 ^ (J + 1)) else 0
  have e16 : ((16 : ℝ) ^ (J + 1))⁻¹ = ((16 : ℝ) ^ J)⁻¹ * (1 / 16) := by
    rw [pow_succ, mul_inv, one_div]
  rw [Finset.sum_congr rfl fun z _ ↦ h1 z, ← Finset.mul_sum, h, e16, mul_assoc]

theorem iterOffset_grad (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) :
    ∀ (J : ℕ) (g : Site4D (N J) → ℝ), ∃ g₀ : Site4D (N 0) → ℝ,
      iterOffset N J (latticeGrad4D g) = latticeGrad4D g₀
  | 0, g => ⟨g, rfl⟩
  | J + 1, g => by
    obtain ⟨g₀, h⟩ := iterOffset_grad hN J fun x ↦ g (dblSite4D x)
    refine ⟨g₀, ?_⟩
    change iterOffset N J (offsetLin (N J) (N (J + 1)) (latticeGrad4D g)) = _
    rw [(stepLaws_offsetLin (hN J)).grad g]
    exact h

/-- **`J` AVERAGES OVER THE SIXTEEN OFFSETS ARE ONE MEAN OVER THE LINES OF THE BLOCK OF SIDE
    `2 ^ J`**, up to a gradient of the coarsest lattice. -/
theorem iterOffset_eq (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) :
    ∀ (J : ℕ) (A : Link4D (N J) → ℝ), ∃ χ : Site4D (N 0) → ℝ,
      iterOffset N J A = blockLines hN J A + latticeGrad4D χ
  | 0, A => by
    refine ⟨0, ?_⟩
    funext ℓ
    obtain ⟨x, μ⟩ := ℓ
    change A (x, μ) = ((16 : ℝ) ^ 0)⁻¹ * (∑ z : Site4D (N 0),
      if z = x then lineSum A z μ (2 ^ 0) else 0) + (0 - 0)
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x), pow_zero, pow_zero, inv_one, one_mul,
      sub_zero, add_zero]
    unfold lineSum
    rw [Finset.sum_range_one, along_zero]
  | J + 1, A => by
    obtain ⟨χ, h1⟩ := iterOffset_eq hN J (avgDecimation (Nc := N J) A)
    obtain ⟨g₀, h2⟩ := iterOffset_grad hN J (avgConnector (Nc := N J) A)
    refine ⟨χ - g₀, ?_⟩
    change iterOffset N J (offsetLin (N J) (N (J + 1)) A) = _
    rw [offsetLin_eq, map_sub, h1, h2, blockLines_avgDecimation hN]
    funext ℓ
    change blockLines hN (J + 1) A ℓ + (χ (shiftSite4D ℓ.1 ℓ.2) - χ ℓ.1) -
        (g₀ (shiftSite4D ℓ.1 ℓ.2) - g₀ ℓ.1) =
      blockLines hN (J + 1) A ℓ + (χ (shiftSite4D ℓ.1 ℓ.2) - g₀ (shiftSite4D ℓ.1 ℓ.2) -
        (χ ℓ.1 - g₀ ℓ.1))
    ring

/-- The block of side `2 ^ J` of the letters of a framed step is the one of the `J` halvings. -/
theorem coarseOf_eq_blockSeq (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) :
    ∀ (J : ℕ) (z : Site4D (N J)), (coarseOf (2 ^ J) z : Site4D (N 0)) = blockSeq hN J z
  | 0, z => by
    funext μ
    change (((z μ).val / 2 ^ 0 : ℕ) : ZMod (N 0 μ)) = z μ
    rw [pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
  | J + 1, z => by
    have e : blockSeq hN (J + 1) z = blockSeq hN J (fineBlock4D (hN J) z) := rfl
    rw [e, ← coarseOf_eq_blockSeq hN J]
    funext μ
    have h1 : (z μ).val / 2 < N J μ := by
      have a1 := ZMod.val_lt (z μ)
      have a2 := hN J μ
      omega
    change (((z μ).val / 2 ^ (J + 1) : ℕ) : ZMod (N 0 μ)) =
      ((((((z μ).val / 2 : ℕ) : ZMod (N J μ))).val / 2 ^ J : ℕ) : ZMod (N 0 μ))
    rw [ZMod.val_cast_of_lt h1, Nat.div_div_eq_div_mul, pow_succ']

/-- **THE MEAN OF THE LINES OF A FRAMED BLOCK STEP OF SIDE `2 ^ J`**, in the letters of the step:
    the mean, with the weights `blockWeight`, of the sums of a real link field over the lines of
    the block is, up to a coarse gradient, `J` averages over the sixteen offsets. -/
theorem iterOffset_eq_blockWeight (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (J : ℕ)
    (A : Link4D (N J) → ℝ) : ∃ χ : Site4D (N 0) → ℝ, ∀ ℓ : Link4D (N 0),
      iterOffset N J A ℓ = ∑ z : Site4D (N J), blockWeight (2 ^ J) ℓ z *
        lineSum A z ℓ.2 (2 ^ J) + latticeGrad4D χ ℓ := by
  obtain ⟨χ, h⟩ := iterOffset_eq hN J A
  refine ⟨χ, fun ℓ ↦ ?_⟩
  rw [h, Pi.add_apply]
  congr 1
  unfold blockLines blockWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have e : (((2 ^ J : ℕ) : ℝ) ^ 4)⁻¹ = ((16 : ℝ) ^ J)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm J 4, pow_mul]
    norm_num
  rw [coarseOf_eq_blockSeq hN J z, e]
  by_cases hz : blockSeq hN J z = ℓ.1
  · simp only [hz, ↓reduceIte]
  · simp only [hz, ↓reduceIte, mul_zero, zero_mul]

end Composite

end

end Aperanton.TheAverageOverAllOffsetsOfABlockHasTheLawsOfABlockAverage4D
