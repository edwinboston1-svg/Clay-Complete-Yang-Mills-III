import Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D

/-! Original source audit. The controls test two applications of the public statements. -/
section
open Aperanton.LatticeGaugeModel4D
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
open Aperanton.SecondOrderOfTheNextLevelIsItsTowerPlusTheErrorFormAlongTheLiftsUpToASquare4D
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
open Aperanton.FormOfTheNextLevelAtTheUnitFieldFromTheFormOfTheLevelBelowWithASquaredError4D
open Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D

#print axioms backDir_one
#print axioms backPoint_one
#print axioms chainBase_one
#print axioms nearMat_last_of_unit
#print axioms pairPow_topCorner_le
#print axioms one_le_pow_mul_pairPow
#print axioms stepNumbers_one
#print axioms IsLinkLift
#print axioms exists_unitPoint
#print axioms exists_unitLifts
#print axioms exists_form_at_unit
#print axioms liftNum
#print axioms liftNum_nonneg
#print axioms liftErr_le_num
#print axioms squareNum
#print axioms freshNum
#print axioms squareNum_nonneg
#print axioms freshNum_nonneg
#print axioms formErr_le_square
#print axioms secondRest_le
#print axioms eventually_fluctuation_second
#print axioms exists_unit_sizes
#print axioms secondRate_le_of_sharp_le
#print axioms exists_form_step
#print axioms kerForm_grad_right
#print axioms kerForm_comm_of_symNull
#print axioms kerForm_add_right
#print axioms kerForm_add_grad
#print axioms GaugedTail
#print axioms curlNum
#print axioms anisoNum
#print axioms anisoNum_nonneg
#print axioms irrConst_pos
#print axioms abs_kerForm_gaugedTails_le
#print axioms levelSharp
#print axioms levelErr
#print axioms kernel_eq_sharp_mul
#print axioms symNullKernel_levelErr
#print axioms margCurl_levelErr
#print axioms margAniso_levelErr
#print axioms margNumbers_near
#print axioms abs_levelSharp_sub_le
#print axioms half_le_levelSharp
#print axioms abs_levelErr_le
#print axioms exists_irrFactor_le
#print axioms exists_form_recursion
#print axioms corner_eq_cornerSeq
#print axioms gaugedTail_of_treeLift
#print axioms exists_ladder_form_recursion

-- Erasing the fresh term must fail. The unaltered application must pass.
example {amin amax κ ε w nf η B X : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 0 ≤ X) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hnf : nf ≤ κ * w) (m : ℕ) (hη0 : 0 ≤ η) (hη : η ≤ liftNum amin amax m * (ε + X + w))
    (hη1 : η ≤ 1) (hB : B = 1 + tailNum amin amax m + η) :
    formErr amin amax κ (κ * w) nf ε η B m ≤
      κ * (squareNum amin amax m * (ε + X) ^ 2 + freshNum amin amax m * w) := by
  have result := formErr_le_square h0 h01 hκ hε hε1 hX hw hw1 hnf m hη0 hη hη1 hB
  fail_if_success
    have : formErr amin amax κ (κ * w) nf ε η B m ≤
        κ * (squareNum amin amax m * (ε + X) ^ 2) := result
  exact result

-- An identity for the anisotropy does not pay a zero anisotropy claim.
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (K Q : Link4D N → Link4D N → ℝ) :
    margAniso (levelErr K Q) = (levelSharp K Q)⁻¹ * margAniso K - margAniso Q := by
  have result := margAniso_levelErr K Q
  fail_if_success
    have : margAniso (levelErr K Q) = 0 := result
  exact result

end
