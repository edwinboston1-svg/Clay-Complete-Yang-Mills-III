/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
import Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
import Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
/-!
# The weight of a block step is the exponential of minus a smooth free energy of matrix fields

Namespace
`Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stapledLinkAct`, `stapledLinkNorm`, `stapledBlockKer`, `treeLinkFinset`, `extendTreeOne`,
`nonTreeHaar4D` (root 469): the kernel of one block step; `stepStapledWeight` (root 491): the weight
of the coarse field after one step at any fine weight; `towerLevelWeight` (root 845): the weight of
every level of a ladder; `rightDers`, `gaugeExp` (root 2684); `GaugeFun`, `atLink` (root 2688);
`paramFree`, `rightDers_paramFree_three`, `unitOn`, `lawInvariant_zero` (root 2694): a free energy
with a parameter and its derivatives; `FieldLetter`, `wordsFun`, `abs_rightDers_wordsFun_le`,
`wilsonFieldPotential` (root 2702): sums of words of a matrix field; `carrierMatField`
(root 2724), `carrierSet` (root 2726), `reTraceCLM`, `exp_neg_wilsonFieldPotential` (root 2729).

## What it proves

1. `fieldWordVal_append`, `starWord`, `pathWord`: the stapled path of a coarse link at an offset and
   an order of the axes is ONE WORD of the fine field; `fieldWordVal_pathWord`: at the fields of a
   group its value is the holonomy; `wordCount_pathWord_le`: its first order is at most ten times
   the largest size of a direction.
2. `linkExponent`: the exponent of the kernel at a coarse link as a sum of 192 words, with
   `linkExponent_group` (at the fields of a group it is `stapledLinkAct`) and
   `abs_rightDers_linkExponent_le` (its derivatives at every order). `linkFree`: minus the logarithm
   of the normaliser as a free energy over one group variable, with `exp_linkFree`.
3. `jointPotential` and `stepFree`: THE WEIGHT OF ONE BLOCK STEP AT ANY FINE WEIGHT `exp (-F)`,
   `F` A SMOOTH FUNCTION OF THE MATRIX FIELD, IS `exp` OF MINUS A SMOOTH FUNCTION OF THE COARSE
   MATRIX FIELD (`stepStapledWeight_eq_exp_neg_stepFree`, `contDiff_stepFree`), with any set `S` of
   fine links held at the unit. `stepFree_treeLinks`: for a gauge invariant fine weight the links of
   the trees of the blocks may be held at the unit without a change of the value.
   `gaugeFun_stepFree`: it is a gauge function of the coarse field in the sense of root 2688.
4. `abs_rightDers_paramFree_le`: the derivatives of a free energy of the orders one, two and three
   from sup bounds of the derivatives of its potential in the parameter alone. `crude_stepFree`: at
   every coarse field that does not raise a norm the second derivative at one coarse link is at most
   `A + A²` and the third at most `A + 3 A² + 4 A³`, with `A = ‖φ‖ ‖1‖ |a|`: THE SHARPNESS OF THE
   KERNEL ALONE, whatever the fine weight and whatever fine links are held at the unit.
5. `exists_level_potential`: for every compact connected simple Lie group, EVERY LEVEL OF EVERY
   LADDER: the weight of the level is `exp` of minus one gauge function of the matrix field of its
   links, with the bounds of 4 at every level below the finest.

## The row

Root 2727 takes the local bounds of the weight of a level (`LevelBounds`) as statements on a
smooth gauge function `F` of matrix fields; root 2729 has that function at the finest level. This
module has it at every level, with three members of `LevelBounds`: `gauge`, `crude_two`,
`crude_three`.

## The constants at the values the hypotheses force

In the Frobenius norm of `d × d` matrices `‖1‖ = √d` and `‖Re tr‖ ≤ √d`, so `A ≤ d |a|`. At
the sharpness `a = α κ` of the kernel, `A ≤ d α κ`, and for `d α κ ≥ 1` the two bounds are at
most `2 (d α κ)²` and `8 (d α κ)³`: the orders `κ²` and `κ³` of `crude_two` and `crude_three`.
AGAINST THE QUANTITY THEY ARE USED WITH: root 2727 multiplies them by powers of the mixed
difference `δ = κ^(-28)`.

## The controls

`a = 0`: the exponent is zero, the normaliser is one, the free energy is constant in the coarse
field, and `A = 0` gives the bound zero. `S` = all the fine links: the fine field is the unit, the
second derivative at one coarse link at the unit is `|a| ‖x‖²` for `φ = Re tr` and a skew `x`, below
`A ‖x‖²`. One level (`r = k`): the weight is Wilson's and the function is the one of root 2729.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1),
(d2) of the rung theorem, the plan of the seven statements, section 3), through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`starLetter`; `starWord`; `stepWord`; `fwdWord`; `pathWord`; `fieldWordVal_pathWord`;
`wordCount_pathWord_le`; `rightDers_comp_hom`; `rightDers_sum_fun`; `rightDers_add_fun`; `joinCLM`;
`endCLM`; `abs_potMean_le_of_abs_le`; `potCov_self_le_of_abs_le`; `potFourthMoment_le_of_abs_le`;
`abs_potCov_le_of_abs_le`; `abs_rightDers_paramFree_le`; `UnitaryHom`; `phi_conj`; `pathTerms`;
`linkExponent`; `linkExponent_group`; `abs_rightDers_linkExponent_le`; `linkFree`; `exp_linkFree`;
`jointPotential`; `exp_neg_jointPotential`; `stepFree`; `exp_neg_stepFree`; `contDiff_stepFree`;
`stepStapledWeight_eq_exp_neg_stepFree`; `stepFree_treeLinks`; `gaugeFun_stepFree`;
`rightDers_jointPotential`; `crude_stepFree`; `matrixHom`; `unitaryHom_matrixHom`;
`carrier_letters`; `exists_level_potential`.

## The domain of the statements

Sections 1 to 9: every pair of four-dimensional tori (with `Nf = 2 Nc` where the gauge of the
trees enters), every finite-dimensional normed algebra with an isometric involution, every compact
group with a continuous homomorphism into it that takes inverses to stars and whose values do not
raise a norm, every real sharpness. Section 10: every compact connected simple Lie group with its
carrier, every sequence of sharpnesses, every depth.
-/

set_option autoImplicit false

namespace Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section


open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (hasFDerivAt_of_smooth rightField rightDer rightDers rightDers_cons rightDers_sub_fun
    contDiff_rightDers rightDer_zero_dir gaugeExp brk)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun atLink atLink_same atLink_ne rightDer_add_fun rightDer_sum_fun)
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_mul bddMeas_sub_const potMean potCov potFourthMoment potInt_pos
    abs_potCov_le)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (LawInvariant lawInvariant_zero paramFree paramMean paramCov paramCumThree bddMeas_param
    contDiff_paramFree rightDers_paramFree_three abs_potCum3_le_three unitOn continuous_unitOn)
open Aperanton.DerivativesOfAFreeEnergyFromBoundsOnAnEventOfLargeProbability4D
  (abs_potMean_le_of_abs_le_add)
open Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
  (FieldLetter fieldLetterVal fieldWordVal fixedSize wordCount wordCount_nonneg ContractiveField
    wordFun wordsFun contDiff_wordsFun abs_rightDers_wordsFun_le wilsonFieldPotential
    gaugeFun_wilsonFieldPotential)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM reTraceCLM_apply exp_neg_wilsonFieldPotential)

/-! ## Section 1. Words put together, and words read backwards -/

section Words

variable {J M : Type*} [NormedRing M] [StarRing M]

/-- The value of two words put together is the product of their values. -/
theorem fieldWordVal_append (U : J → M) (w w' : List (FieldLetter J M)) :
    fieldWordVal U (w ++ w') = fieldWordVal U w * fieldWordVal U w' := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons l w ih =>
    change fieldLetterVal U l * fieldWordVal U (w ++ w') =
      fieldLetterVal U l * fieldWordVal U w * fieldWordVal U w'
    rw [ih, mul_assoc]

omit [StarRing M] in
theorem fixedSize_append (w w' : List (FieldLetter J M)) :
    fixedSize (w ++ w') = fixedSize w * fixedSize w' := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons l w ih =>
    cases l with
    | link e => exact ih
    | starLink e => exact ih
    | fixed c =>
      change ‖c‖ * fixedSize (w ++ w') = ‖c‖ * fixedSize w * fixedSize w'
      rw [ih, mul_assoc]

omit [StarRing M] in
theorem wordCount_append (X : J → M) (w w' : List (FieldLetter J M)) :
    wordCount X (w ++ w') = wordCount X w + wordCount X w' := by
  induction w with
  | nil => exact (zero_add _).symm
  | cons l w ih =>
    cases l with
    | link e =>
      change ‖X e‖ + wordCount X (w ++ w') = ‖X e‖ + wordCount X w + wordCount X w'
      rw [ih, add_assoc]
    | starLink e =>
      change ‖X e‖ + wordCount X (w ++ w') = ‖X e‖ + wordCount X w + wordCount X w'
      rw [ih, add_assoc]
    | fixed c => exact ih

/-- The star of a letter. -/
def starLetter : FieldLetter J M → FieldLetter J M
  | .link e => .starLink e
  | .starLink e => .link e
  | .fixed c => .fixed (star c)

/-- **A word read backwards**, each letter in the place of its star. -/
def starWord : List (FieldLetter J M) → List (FieldLetter J M)
  | [] => []
  | l :: w => starWord w ++ [starLetter l]

/-- The value of the word read backwards is the star of the value. -/
theorem fieldWordVal_starWord (U : J → M) (w : List (FieldLetter J M)) :
    fieldWordVal U (starWord w) = star (fieldWordVal U w) := by
  induction w with
  | nil => exact (star_one M).symm
  | cons l w ih =>
    change fieldWordVal U (starWord w ++ [starLetter l]) =
      star (fieldLetterVal U l * fieldWordVal U w)
    rw [fieldWordVal_append, ih, star_mul]
    congr 1
    change fieldLetterVal U (starLetter l) * 1 = _
    rw [mul_one]
    cases l with
    | link e => rfl
    | starLink e => exact (star_star _).symm
    | fixed c => rfl

theorem fixedSize_starWord [NormedStarGroup M] (w : List (FieldLetter J M)) :
    fixedSize (starWord w) = fixedSize w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change fixedSize (starWord w ++ [starLetter l]) = _
    rw [fixedSize_append, ih]
    cases l with
    | link e => exact mul_one _
    | starLink e => exact mul_one _
    | fixed c =>
      change fixedSize w * (‖star c‖ * 1) = ‖c‖ * fixedSize w
      rw [norm_star, mul_one, mul_comm]

theorem wordCount_starWord (X : J → M) (w : List (FieldLetter J M)) :
    wordCount X (starWord w) = wordCount X w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change wordCount X (starWord w ++ [starLetter l]) = _
    rw [wordCount_append, ih]
    cases l with
    | link e =>
      change wordCount X w + (‖X e‖ + 0) = ‖X e‖ + wordCount X w
      rw [add_zero, add_comm]
    | starLink e =>
      change wordCount X w + (‖X e‖ + 0) = ‖X e‖ + wordCount X w
      rw [add_zero, add_comm]
    | fixed c => exact add_zero _

end Words

/-! ## Section 2. The word of a stapled path of a coarse link -/

section Paths

variable {Nc Nf : Fin 4 → ℕ} {J M : Type*} [NormedRing M] [StarRing M]

/-- The word of a conditional step: the link of the step, or no letter. -/
def stepWord (j : Link4D Nf → J) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    List (FieldLetter J M) :=
  bif b then [.link (j (y, ν))] else []

/-- The word of the transport inside a block to the offset `η`, the axes in the order `σ`. -/
def fwdWord (j : Link4D Nf → J) (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    List (FieldLetter J M) :=
  stepWord j z (σ 0) (η (σ 0)) ++
    stepWord j (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) ++
    stepWord j (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) ++
    stepWord j (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))) (σ 3) (η (σ 3))

/-- **The word of the stapled path** of the coarse link `ℓ` with the offset `t.1` and the order of
    the axes `t.2`; `j` places the fine links in the index set of the field. -/
def pathWord (j : Link4D Nf → J) (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    List (FieldLetter J M) :=
  fwdWord j (dblSite4D ℓ.1) t.1 t.2 ++
    [.link (j (blockSite4D ℓ.1 t.1, ℓ.2)),
      .link (j (shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2))] ++
    starWord (fwdWord j (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) t.1 t.2)

/-- **The value of the word is the holonomy of the stapled path**, at a field that has the values
    `ρ (U e)` at the places of the fine links. -/
theorem fieldWordVal_pathWord {G : Type*} [Group G] {ρ : G →* M}
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) {j : Link4D Nf → J} {f : J → M} {U : Link4D Nf → G}
    (hf : ∀ e, f (j e) = ρ (U e)) (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    fieldWordVal f (pathWord j ℓ t) = ρ (stapledPathHolonomy U ℓ t.1 t.2) := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      fieldWordVal f (stepWord (M := M) j y ν b) = ρ (condStepHol U y ν b) := fun y ν b ↦ by
    cases b with
    | false => exact (map_one ρ).symm
    | true =>
      change f (j (y, ν)) * 1 = ρ (U (y, ν))
      rw [mul_one, hf]
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fieldWordVal f (fwdWord (M := M) j z η σ) = ρ (fwdTransPath U z η σ) := fun z η σ ↦ by
    unfold fwdWord fwdTransPath
    simp only [fieldWordVal_append, h1, map_mul]
  have h3 : ∀ e e' : Link4D Nf, fieldWordVal f
      ([.link (j e), .link (j e')] : List (FieldLetter J M)) = ρ (U e * U e') := fun e e' ↦ by
    change f (j e) * (f (j e') * 1) = _
    rw [mul_one, hf, hf, map_mul]
  unfold pathWord stapledPathHolonomy longTwoStep
  rw [fieldWordVal_append, fieldWordVal_append, fieldWordVal_starWord, h2, h2, h3, ← hρ, ← map_mul,
    ← map_mul]

theorem fixedSize_pathWord [NormedStarGroup M] (j : Link4D Nf → J) (ℓ : Link4D Nc)
    (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) : fixedSize (pathWord (M := M) j ℓ t) = 1 := by
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      fixedSize (stepWord (M := M) j y ν b) = 1 := fun y ν b ↦ by cases b <;> rfl
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fixedSize (fwdWord (M := M) j z η σ) = 1 := fun z η σ ↦ by
    unfold fwdWord
    simp only [fixedSize_append, h1, mul_one]
  have h3 : ∀ e e' : J, fixedSize ([.link e, .link e'] : List (FieldLetter J M)) = 1 :=
    fun _ _ ↦ rfl
  unfold pathWord
  rw [fixedSize_append, fixedSize_append, fixedSize_starWord, h2, h2, h3, mul_one, mul_one]

/-- **A direction along the word of a path**: at most ten times its size at the fine links. -/
theorem wordCount_pathWord_le (X : J → M) (j : Link4D Nf → J) {c : ℝ}
    (hX : ∀ e, ‖X (j e)‖ ≤ c) (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)) :
    wordCount X (pathWord j ℓ t) ≤ 10 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hX (blockSite4D ℓ.1 t.1, ℓ.2))
  have h1 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool), wordCount X (stepWord j y ν b) ≤ c :=
    fun y ν b ↦ by
      cases b with
      | false => exact hc
      | true =>
        change ‖X (j (y, ν))‖ + 0 ≤ c
        rw [add_zero]
        exact hX _
  have h2 : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      wordCount X (fwdWord j z η σ) ≤ 4 * c := fun z η σ ↦ by
    unfold fwdWord
    rw [wordCount_append, wordCount_append, wordCount_append]
    have k0 := h1 z (σ 0) (η (σ 0))
    have k1 := h1 (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
    have k2 := h1 (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))
    have k3 := h1 (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))) (σ 3) (η (σ 3))
    linarith
  unfold pathWord
  rw [wordCount_append, wordCount_append, wordCount_starWord]
  have k1 := h2 (dblSite4D ℓ.1) t.1 t.2
  have k2 := h2 (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) t.1 t.2
  have k3 : wordCount X ([.link (j (blockSite4D ℓ.1 t.1, ℓ.2)),
      .link (j (shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2))] : List (FieldLetter J M)) ≤
      2 * c := by
    change ‖X (j (blockSite4D ℓ.1 t.1, ℓ.2))‖ +
      (‖X (j (shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2))‖ + 0) ≤ 2 * c
    have a1 := hX (blockSite4D ℓ.1 t.1, ℓ.2)
    have a2 := hX (shiftSite4D (blockSite4D ℓ.1 t.1) ℓ.2, ℓ.2)
    linarith
  linarith

end Paths

/-! ## Section 3. Right moves through a homomorphism of algebras, and sums at every order -/

section Moves

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B] [NormedAlgebra ℝ B]

/-- **A function read through a homomorphism of algebras**: its derivatives along right moves are
    those of the function along the images of the directions. -/
theorem rightDers_comp_hom {H : B → ℝ} (hH : ContDiff ℝ ∞ H) (e : A →L[ℝ] B)
    (he : ∀ x y, e (x * y) = e x * e y) (l : List A) :
    rightDers l (fun U ↦ H (e U)) = fun U ↦ rightDers (l.map e) H (e U) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    rw [rightDers_cons, ih]
    funext U
    have hK := contDiff_rightDers hH (l.map e)
    have h1 : HasFDerivAt (fun U ↦ rightDers (l.map e) H (e U))
        ((fderiv ℝ (rightDers (l.map e) H) (e U)).comp e) U :=
      (hasFDerivAt_of_smooth hK (e U)).comp U e.hasFDerivAt
    change fderiv ℝ (fun U ↦ rightDers (l.map e) H (e U)) U (U * X) =
      fderiv ℝ (rightDers (l.map e) H) (e U) (e U * e X)
    rw [h1.fderiv]
    change fderiv ℝ (rightDers (l.map e) H) (e U) (e (U * X)) = _
    rw [he]

theorem rightDers_sum_fun {ι : Type*} (s : Finset ι) {F : ι → A → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (l : List A) :
    rightDers l (fun U ↦ ∑ i ∈ s, F i U) = fun U ↦ ∑ i ∈ s, rightDers l (F i) U := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext U
    rw [rightDers_cons, ih]
    exact rightDer_sum_fun s (fun i ↦ contDiff_rightDers (hF i) l) X U

theorem rightDers_add_fun {F H : A → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (l : List A) :
    rightDers l (fun U ↦ F U + H U) = fun U ↦ rightDers l F U + rightDers l H U := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext U
    rw [rightDers_cons, ih]
    exact rightDer_add_fun (contDiff_rightDers hF l) (contDiff_rightDers hH l) X U

end Moves

section Join

variable {I J M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **Two fields as one field** on the union of their index sets. -/
def joinCLM : ((I → M) × (J → M)) →L[ℝ] (I ⊕ J → M) :=
  ContinuousLinearMap.pi (φ := fun _ : I ⊕ J ↦ M) fun k ↦ Sum.elim
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ M) i).comp
      (ContinuousLinearMap.fst ℝ (I → M) (J → M)))
    (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ M) j).comp
      (ContinuousLinearMap.snd ℝ (I → M) (J → M))) k

/-- **A field with one more variable at the end.** -/
def endCLM : ((J → M) × M) →L[ℝ] (J ⊕ Unit → M) :=
  ContinuousLinearMap.pi (φ := fun _ : J ⊕ Unit ↦ M) fun k ↦ Sum.elim
    (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ M) j).comp
      (ContinuousLinearMap.fst ℝ (J → M) M))
    (fun _ ↦ ContinuousLinearMap.snd ℝ (J → M) M) k

theorem joinCLM_inl (z : (I → M) × (J → M)) (i : I) : joinCLM z (Sum.inl i) = z.1 i := rfl

theorem joinCLM_inr (z : (I → M) × (J → M)) (j : J) : joinCLM z (Sum.inr j) = z.2 j := rfl

theorem joinCLM_mul (x y : (I → M) × (J → M)) : joinCLM (x * y) = joinCLM x * joinCLM y := by
  funext k
  cases k <;> rfl

theorem contDiff_join [Fintype I] [Fintype J] :
    ContDiff ℝ ∞ fun z : (I → M) × (J → M) ↦ joinCLM z :=
  (joinCLM : ((I → M) × (J → M)) →L[ℝ] (I ⊕ J → M)).contDiff

theorem contDiff_end [Fintype J] : ContDiff ℝ ∞ fun z : (J → M) × M ↦ endCLM z :=
  (endCLM : ((J → M) × M) →L[ℝ] (J ⊕ Unit → M)).contDiff

end Join

/-! ## Section 4. The derivatives of a free energy at the zero lift, from sup bounds -/

section SupBounds

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}

theorem abs_potMean_le_of_abs_le (hΦ : BddMeas Φ) (hA : BddMeas A) {c : ℝ}
    (h : ∀ ξ, |A ξ| ≤ c) : |potMean μ Φ A| ≤ c := by
  have h1 := abs_potMean_le_of_abs_le_add μ hΦ hA (bddMeas_const (0 : ℝ)) (p := c) (c := 0)
    fun ξ ↦ (h ξ).trans (le_of_eq (by ring))
  rwa [zero_mul, add_zero] at h1

theorem potCov_self_le_of_abs_le (hΦ : BddMeas Φ) (hA : BddMeas A) {c : ℝ}
    (h : ∀ ξ, |A ξ| ≤ c) : potCov μ Φ A A ≤ c ^ 2 := by
  have h1 := (le_abs_self _).trans (abs_potMean_le_of_abs_le μ hΦ (bddMeas_mul hA hA)
    (c := c ^ 2) fun ξ ↦ by
      rw [abs_mul, sq]
      exact mul_self_le_mul_self (abs_nonneg _) (h ξ))
  have h2 := mul_self_nonneg (potMean μ Φ A)
  change potMean μ Φ (fun ξ ↦ A ξ * A ξ) - potMean μ Φ A * potMean μ Φ A ≤ c ^ 2
  linarith

theorem potFourthMoment_le_of_abs_le (hΦ : BddMeas Φ) (hA : BddMeas A) {c : ℝ}
    (h : ∀ ξ, |A ξ| ≤ c) : potFourthMoment μ Φ A ≤ (2 * c) ^ 4 := by
  have hm := abs_le.mp (abs_potMean_le_of_abs_le μ hΦ hA h)
  have cA := bddMeas_sub_const hA (potMean μ Φ A)
  have h1 : ∀ ξ, |A ξ - potMean μ Φ A| ≤ 2 * c := fun ξ ↦ by
    have k := abs_le.mp (h ξ)
    rw [abs_le]
    constructor <;> linarith
  refine (le_abs_self _).trans (abs_potMean_le_of_abs_le μ hΦ
    (bddMeas_mul (bddMeas_mul cA cA) (bddMeas_mul cA cA)) fun ξ ↦ ?_)
  rw [abs_mul, abs_mul]
  have k := mul_self_le_mul_self (abs_nonneg _) (h1 ξ)
  exact (mul_self_le_mul_self (mul_self_nonneg _) k).trans (le_of_eq (by ring))

theorem abs_potCov_le_of_abs_le (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ξ, |A ξ| ≤ c) (h' : ∀ ξ, |B ξ| ≤ d) :
    |potCov μ Φ A B| ≤ c * d := by
  have k := Real.sqrt_le_sqrt (potCov_self_le_of_abs_le μ hΦ hA h)
  have k' := Real.sqrt_le_sqrt (potCov_self_le_of_abs_le μ hΦ hB h')
  rw [Real.sqrt_sq hc] at k
  rw [Real.sqrt_sq hd] at k'
  exact (abs_potCov_le μ hΦ hA hB).trans (mul_le_mul k k' (Real.sqrt_nonneg _) hc)

end SupBounds

section ZeroLift

variable {E F : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormedRing F] [NormedAlgebra ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Ω : Type*} [TopologicalSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {ι : Ω → F}

/-- **THE DERIVATIVES OF A FREE ENERGY AT THE ZERO LIFT**, orders one, two and three: sums of
    products of the sup bounds of the derivatives of the potential in the parameter alone. -/
theorem abs_rightDers_paramFree_le (hι : Continuous ι) {P : E × F → ℝ} (hP : ContDiff ℝ ∞ P)
    (V X₁ X₂ X₃ : E) {c₁ c₂ c₃ c₂₁ c₃₁ c₃₂ c₃₂₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hc₂₁ : 0 ≤ c₂₁) (hc₃₁ : 0 ≤ c₃₁) (hc₃₂ : 0 ≤ c₃₂)
    (h₁ : ∀ ξ, |rightDers [(X₁, (0 : F))] P (V, ι ξ)| ≤ c₁)
    (h₂ : ∀ ξ, |rightDers [(X₂, (0 : F))] P (V, ι ξ)| ≤ c₂)
    (h₃ : ∀ ξ, |rightDers [(X₃, (0 : F))] P (V, ι ξ)| ≤ c₃)
    (h₂₁ : ∀ ξ, |rightDers [(X₂, (0 : F)), (X₁, 0)] P (V, ι ξ)| ≤ c₂₁)
    (h₃₁ : ∀ ξ, |rightDers [(X₃, (0 : F)), (X₁, 0)] P (V, ι ξ)| ≤ c₃₁)
    (h₃₂ : ∀ ξ, |rightDers [(X₃, (0 : F)), (X₂, 0)] P (V, ι ξ)| ≤ c₃₂)
    (h₃₂₁ : ∀ ξ, |rightDers [(X₃, (0 : F)), (X₂, 0), (X₁, 0)] P (V, ι ξ)| ≤ c₃₂₁) :
    |rightDers [X₁] (paramFree μ ι P) V| ≤ c₁ ∧
      |rightDers [X₂, X₁] (paramFree μ ι P) V| ≤ c₂₁ + c₁ * c₂ ∧
      |rightDers [X₃, X₂, X₁] (paramFree μ ι P) V| ≤
        c₃₂₁ + c₂₁ * c₃ + (c₃₁ * c₂ + c₁ * c₃₂) + 4 * (c₁ * c₂ * c₃) := by
  have hz : LawInvariant μ ι (rightField (0 : F)) := by
    have e : rightField (0 : F) = 0 := map_zero _
    rw [e]
    exact lawInvariant_zero μ ι
  obtain ⟨e1, e2, e3⟩ := rightDers_paramFree_three (μ := μ) hι hz hz hz hP V
    (X₁ := X₁) (X₂ := X₂) (X₃ := X₃)
  have b0 := bddMeas_param hι hP.continuous V
  have b : ∀ l : List (E × F), BddMeas fun ξ ↦ rightDers l P (V, ι ξ) := fun l ↦
    bddMeas_param hι (contDiff_rightDers hP l).continuous V
  have m1 : |paramMean μ ι P (rightDer (X₁, 0) P) V| ≤ c₁ :=
    abs_potMean_le_of_abs_le μ b0 (b [(X₁, 0)]) h₁
  have m2 : |paramMean μ ι P (rightDers [(X₂, 0), (X₁, 0)] P) V| ≤ c₂₁ :=
    abs_potMean_le_of_abs_le μ b0 (b _) h₂₁
  have m3 : |paramMean μ ι P (rightDers [(X₃, 0), (X₂, 0), (X₁, 0)] P) V| ≤ c₃₂₁ :=
    abs_potMean_le_of_abs_le μ b0 (b _) h₃₂₁
  have v1 : |paramCov μ ι P (rightDer (X₁, 0) P) (rightDer (X₂, 0) P) V| ≤ c₁ * c₂ :=
    abs_potCov_le_of_abs_le μ b0 (b [(X₁, 0)]) (b [(X₂, 0)]) hc₁ hc₂ h₁ h₂
  have v2 : |paramCov μ ι P (rightDers [(X₂, 0), (X₁, 0)] P) (rightDer (X₃, 0) P) V| ≤ c₂₁ * c₃ :=
    abs_potCov_le_of_abs_le μ b0 (b _) (b [(X₃, 0)]) hc₂₁ hc₃ h₂₁ h₃
  have v3 : |paramCov μ ι P (rightDers [(X₃, 0), (X₁, 0)] P) (rightDer (X₂, 0) P) V| ≤ c₃₁ * c₂ :=
    abs_potCov_le_of_abs_le μ b0 (b _) (b [(X₂, 0)]) hc₃₁ hc₂ h₃₁ h₂
  have v4 : |paramCov μ ι P (rightDer (X₁, 0) P) (rightDers [(X₃, 0), (X₂, 0)] P) V| ≤ c₁ * c₃₂ :=
    abs_potCov_le_of_abs_le μ b0 (b [(X₁, 0)]) (b _) hc₁ hc₃₂ h₁ h₃₂
  have k3 : |paramCumThree μ ι P (rightDer (X₁, 0) P) (rightDer (X₂, 0) P)
      (rightDer (X₃, 0) P) V| ≤ c₁ * (2 * c₂ * (2 * c₃)) :=
    abs_potCum3_le_three μ b0 (b [(X₁, 0)]) (b [(X₂, 0)]) (b [(X₃, 0)]) hc₁
      (mul_nonneg zero_le_two hc₂) (mul_nonneg zero_le_two hc₃)
      (potCov_self_le_of_abs_le μ b0 (b [(X₁, 0)]) h₁)
      (potFourthMoment_le_of_abs_le μ b0 (b [(X₂, 0)]) h₂)
      (potFourthMoment_le_of_abs_le μ b0 (b [(X₃, 0)]) h₃)
  refine ⟨(le_of_eq (congrArg abs e1)).trans m1, ?_, ?_⟩
  · rw [e2, abs_le]
    obtain ⟨p, q⟩ := abs_le.mp m2
    obtain ⟨p', q'⟩ := abs_le.mp v1
    constructor <;> linarith
  · rw [e3, abs_le]
    obtain ⟨p, q⟩ := abs_le.mp m3
    obtain ⟨p₁, q₁⟩ := abs_le.mp v2
    obtain ⟨p₂, q₂⟩ := abs_le.mp v3
    obtain ⟨p₃, q₃⟩ := abs_le.mp v4
    obtain ⟨p₄, q₄⟩ := abs_le.mp k3
    constructor <;> linarith

end ZeroLift

/-! ## Section 5. The exponent of a coarse link and its normaliser on matrix fields -/

/-- **A continuous homomorphism of a group into a normed algebra with an involution** that takes
    the inverse to the star and whose values do not raise a norm from the left. -/
structure UnitaryHom {G M : Type*} [Group G] [TopologicalSpace G] [NormedRing M] [StarRing M]
    (ρ : G →* M) : Prop where
  cont : Continuous ρ
  inv : ∀ g, ρ g⁻¹ = star (ρ g)
  contr : ∀ (g : G) (x : M), ‖ρ g * x‖ ≤ ‖x‖

/-- A linear function with the property of a trace, read at a group: it does not change under
    conjugation. -/
theorem phi_conj {G M : Type*} [Group G] [NormedRing M] [NormedAlgebra ℝ M] {φ : M →L[ℝ] ℝ}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) (ρ : G →* M) (h u : G) :
    φ (ρ (h * u * h⁻¹)) = φ (ρ u) := by
  rw [map_mul, hφ, ← map_mul, inv_mul_cancel_left]

/-- The offsets and the orders of the axes of the stapled paths of a coarse link along `μ`. -/
def pathTerms (μ : Fin 4) : Finset ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) :=
  faceOffsets4D μ ×ˢ Finset.univ

theorem card_pathTerms (μ : Fin 4) : (pathTerms μ).card = 192 := by
  unfold pathTerms
  rw [Finset.card_product, card_faceOffsets4D, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rfl

section Exponent

variable {Nc Nf : Fin 4 → ℕ} {J M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]

/-- **The exponent of the kernel at a coarse link**: `a / 192` times the sum over the 192 stapled
    paths of `φ (path* v)`, the coarse variable `v` at the index `i`. -/
def linkExponent (a : ℝ) (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) :
    (J → M) → ℝ :=
  wordsFun (pathTerms ℓ.2) (fun _ ↦ a / 192) φ fun t ↦ starWord (pathWord j ℓ t) ++ [.link i]

theorem contDiff_linkExponent [Fintype J] [NormedStarGroup M] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ (linkExponent a φ j i ℓ) := contDiff_wordsFun _ _ _ _

/-- The exponent as a function of a coarse and a fine field is smooth. -/
theorem contDiff_linkExponent_join [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M]
    [StarModule ℝ M] (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) :=
  ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nc ⊕ Link4D Nf) a φ Sum.inr
    (Sum.inl ℓ) ℓ) (contDiff_linkExponent a φ _ _ ℓ) contDiff_join

/-- The exponent as a function of a fine field and of the variable of its link is smooth. -/
theorem contDiff_linkExponent_end [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M]
    (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc) :
    ContDiff ℝ ∞ fun p : (Link4D Nf → M) × M ↦
      linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM p) :=
  ContDiff.comp (g := linkExponent (Nf := Nf) (J := Link4D Nf ⊕ Unit) a φ Sum.inl
    (Sum.inr ()) ℓ) (contDiff_linkExponent a φ _ _ ℓ) contDiff_end

/-- **At a field of a group the exponent is the one of the stapled kernel.** -/
theorem linkExponent_group {G : Type*} [Group G] {ρ : G →* M} (hρ : ∀ g, ρ g⁻¹ = star (ρ g))
    (a : ℝ) (φ : M →L[ℝ] ℝ) {j : Link4D Nf → J} {i : J} (ℓ : Link4D Nc) {f : J → M}
    {U : Link4D Nf → G} {v : G} (hf : ∀ e, f (j e) = ρ (U e)) (hi : f i = ρ v) :
    linkExponent a φ j i ℓ f = stapledLinkAct (fun g ↦ φ (ρ g)) a U ℓ v := by
  rw [stapledLinkAct_def, ← Finset.sum_product']
  unfold linkExponent wordsFun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold wordFun
  have h1 : fieldWordVal f ([.link i] : List (FieldLetter J M)) = ρ v := by
    change f i * 1 = _
    rw [mul_one, hi]
  rw [fieldWordVal_append, fieldWordVal_starWord, fieldWordVal_pathWord hρ hf, h1, ← hρ, ← map_mul]

/-- **The derivatives of the exponent of a coarse link at every order**, along any directions, at
    every contractive field. -/
theorem abs_rightDers_linkExponent_le [Fintype J] [NormedStarGroup M] [StarModule ℝ M] (a : ℝ)
    (φ : M →L[ℝ] ℝ) (j : Link4D Nf → J) (i : J) (ℓ : Link4D Nc) (l : List (J → M)) {U : J → M}
    (hU : ContractiveField U) :
    |rightDers l (linkExponent a φ j i ℓ) U| ≤ ‖φ‖ * ‖(1 : M)‖ * ∑ t ∈ pathTerms ℓ.2,
      |a / 192| * (l.map fun X ↦ wordCount X (pathWord j ℓ t) + ‖X i‖).prod := by
  refine (abs_rightDers_wordsFun_le _ _ φ _ l hU).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : fixedSize (starWord (pathWord (M := M) j ℓ t) ++ [.link i]) = 1 := by
    rw [fixedSize_append, fixedSize_starWord, fixedSize_pathWord, one_mul]
    rfl
  have h2 : ∀ X : J → M, wordCount X (starWord (pathWord j ℓ t) ++ [.link i]) =
      wordCount X (pathWord j ℓ t) + ‖X i‖ := fun X ↦ by
    rw [wordCount_append, wordCount_starWord]
    congr 1
    exact add_zero _
  simp only [h1, h2, mul_one]

end Exponent

section Normaliser

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {M : Type} [NormedRing M] [NormedAlgebra ℝ M]
  [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Minus the logarithm of the normaliser of a coarse link** as a function of the matrix field of
    the fine links: a free energy over one variable of the group. -/
def linkFree (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (ℓ : Link4D Nc) : (Link4D Nf → M) → ℝ :=
  paramFree (probHaar G) ρ fun p : (Link4D Nf → M) × M ↦
    -linkExponent a φ Sum.inl (Sum.inr ()) ℓ (endCLM p)

theorem contDiff_linkFree {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    (ℓ : Link4D Nc) : ContDiff ℝ ∞ (linkFree (Nf := Nf) a φ ρ ℓ) :=
  contDiff_paramFree hρ (contDiff_linkExponent_end a φ ℓ).neg

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M] in
/-- **At a field of the group its exponential is the inverse of the normaliser.** -/
theorem exp_linkFree {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ) (φ : M →L[ℝ] ℝ) (ℓ : Link4D Nc)
    (U : Link4D Nf → G) :
    Real.exp (linkFree a φ ρ ℓ fun e ↦ ρ (U e)) =
      (stapledLinkNorm G (fun g ↦ φ (ρ g)) a U ℓ)⁻¹ := by
  have h1 : ∀ v : G, -(-linkExponent a φ Sum.inl (Sum.inr ()) ℓ
      (endCLM ((fun e ↦ ρ (U e)), ρ v))) = stapledLinkAct (fun g ↦ φ (ρ g)) a U ℓ v := fun v ↦ by
    rw [neg_neg]
    exact linkExponent_group hρ.inv a φ ℓ (fun e ↦ rfl) rfl
  have h2 : linkFree a φ ρ ℓ (fun e ↦ ρ (U e)) =
      -Real.log (stapledLinkNorm G (fun g ↦ φ (ρ g)) a U ℓ) := by
    change -Real.log (∫ v : G, Real.exp (-(-linkExponent a φ Sum.inl (Sum.inr ()) ℓ
      (endCLM ((fun e ↦ ρ (U e)), ρ v)))) ∂(probHaar G)) = _
    simp only [h1]
    rfl
  have h3 : 0 < stapledLinkNorm G (fun g ↦ φ (ρ g)) a U ℓ :=
    stapledLinkNorm_pos G (φ.continuous.comp hρ.cont) a U ℓ
  rw [h2, Real.exp_neg, Real.exp_log h3]

end Normaliser

/-! ## Section 6. The joint potential of a step and its free energy -/

section Step

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **THE JOINT POTENTIAL OF A BLOCK STEP** on pairs (coarse matrix field, fine matrix field): the
    fine potential, less the exponents of the kernel, plus the logarithms of its normalisers. -/
def jointPotential (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M) (F : (Link4D Nf → M) → ℝ)
    (z : (Link4D Nc → M) × (Link4D Nf → M)) : ℝ :=
  F z.2 - ∑ ℓ : Link4D Nc,
    (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) + linkFree a φ ρ ℓ z.2)

omit [T2Space G] [SecondCountableTopology G] in
theorem contDiff_jointPotential {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jointPotential (Nc := Nc) a φ ρ F) := by
  have c0 : ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ F z.2 :=
    hF.comp contDiff_snd
  have c1 : ∀ ℓ : Link4D Nc, ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkFree a φ ρ ℓ z.2 := fun ℓ ↦ (contDiff_linkFree hρ a φ ℓ).comp contDiff_snd
  exact c0.sub (ContDiff.sum fun ℓ _ ↦ (contDiff_linkExponent_join a φ ℓ).add (c1 ℓ))

omit [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M] [FiniteDimensional ℝ M]
  [T2Space G] [SecondCountableTopology G] in
/-- **At fields of the group the weight of the joint potential is the kernel times the fine
    weight.** -/
theorem exp_neg_jointPotential {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    (F : (Link4D Nf → M) → ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) :
    Real.exp (-jointPotential a φ ρ F ((fun ℓ ↦ ρ (V ℓ)), fun e ↦ ρ (U e))) =
      stapledBlockKer G (fun g ↦ φ (ρ g)) a U V * Real.exp (-F fun e ↦ ρ (U e)) := by
  have h1 : ∀ ℓ : Link4D Nc, Real.exp (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ
      (joinCLM ((fun ℓ ↦ ρ (V ℓ)), fun e ↦ ρ (U e))) + linkFree a φ ρ ℓ fun e ↦ ρ (U e)) =
      stapledLinkKer G (fun g ↦ φ (ρ g)) a U ℓ (V ℓ) := fun ℓ ↦ by
    have h2 : linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ
        (joinCLM ((fun ℓ ↦ ρ (V ℓ)), fun e ↦ ρ (U e))) =
          stapledLinkAct (fun g ↦ φ (ρ g)) a U ℓ (V ℓ) :=
      linkExponent_group hρ.inv a φ ℓ (fun e ↦ rfl) rfl
    rw [Real.exp_add, exp_linkFree hρ, h2]
    exact (div_eq_mul_inv _ _).symm
  unfold jointPotential stapledBlockKer
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun ℓ _ ↦ h1 ℓ

/-- **THE FREE ENERGY OF A BLOCK STEP ON MATRIX FIELDS**, the fine links of the set `S` held at the
    unit: `S` empty is the whole step, `S` the links of the trees of the blocks its form in the
    gauge of the trees, `S` with the links off a region the step of the region. -/
def stepFree (S : Finset (Link4D Nf)) (a : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (F : (Link4D Nf → M) → ℝ) : (Link4D Nc → M) → ℝ :=
  paramFree (Measure.pi fun _ : Link4D Nf ↦ probHaar G) (unitOn S ρ) (jointPotential a φ ρ F)

omit [T2Space G] in
/-- **It is a smooth function of the coarse matrix field.** -/
theorem contDiff_stepFree (S : Finset (Link4D Nf)) {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (stepFree (Nc := Nc) S a φ ρ F) :=
  contDiff_paramFree (continuous_unitOn S hρ) (contDiff_jointPotential hρ a φ hF)

omit [T2Space G] in
theorem exp_neg_stepFree (S : Finset (Link4D Nf)) {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) (V : Link4D Nc → M) :
    Real.exp (-stepFree S a φ ρ F V) = ∫ U : Link4D Nf → G,
      Real.exp (-jointPotential a φ ρ F (V, unitOn S ρ U)) ∂(linkHaar4D G Nf) := by
  change Real.exp (-(-Real.log (∫ U : Link4D Nf → G,
    Real.exp (-jointPotential a φ ρ F (V, unitOn S ρ U)) ∂(linkHaar4D G Nf)))) = _
  rw [neg_neg, Real.exp_log]
  exact potInt_pos (linkHaar4D G Nf) (bddMeas_param (continuous_unitOn S hρ)
    (contDiff_jointPotential hρ a φ hF).continuous V)

omit [∀ μ, NeZero (Nf μ)] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem unitOn_empty (ρ : G →* M) (U : Link4D Nf → G) :
    unitOn (∅ : Finset (Link4D Nf)) ρ U = fun e ↦ ρ (U e) := by
  funext e
  unfold unitOn
  simp only [Finset.notMem_empty, ↓reduceIte]

omit [T2Space G] in
/-- **THE WEIGHT OF A BLOCK STEP IS THE EXPONENTIAL OF MINUS THE FREE ENERGY** at the fields of the
    group, for every fine weight that is the exponential of minus a smooth function of the matrix
    field. -/
theorem stepStapledWeight_eq_exp_neg_stepFree {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) {W : (Link4D Nf → G) → ℝ}
    (hW : ∀ U, W U = Real.exp (-F fun e ↦ ρ (U e))) (V : Link4D Nc → G) :
    stepStapledWeight G (fun g ↦ φ (ρ g)) a W V =
      Real.exp (-stepFree ∅ a φ ρ F fun ℓ ↦ ρ (V ℓ)) := by
  rw [exp_neg_stepFree ∅ hρ.cont a φ hF]
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change stapledBlockKer G (fun g ↦ φ (ρ g)) a U V * W U =
    Real.exp (-jointPotential a φ ρ F ((fun ℓ ↦ ρ (V ℓ)), unitOn ∅ ρ U))
  rw [unitOn_empty, exp_neg_jointPotential hρ, hW]

/-! ## Section 7. The same value in the gauge of the trees of the blocks -/

omit [T2Space G] in
/-- The fields off the trees of the blocks, under the Haar measure of all links. -/
theorem measurePreserving_nonTree : MeasurePreserving
    (fun (U : Link4D Nf → G) (e : NonTreeLink4D Nc Nf) ↦ U e.1) (linkHaar4D G Nf)
    (nonTreeHaar4D G Nc Nf) := by
  let P : Link4D Nf → Prop := fun e ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  let μ_tr : Measure (Subtype P → G) :=
    @Measure.pi (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _ (fun _ ↦ probHaar G)
  have i1 : IsProbabilityMeasure μ_tr :=
    @Measure.pi.instIsProbabilityMeasure (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _
      (fun _ ↦ probHaar G) _
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D Nf ↦ G) P)
      (linkHaar4D G Nf) (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    unfold linkHaar4D nonTreeHaar4D
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D Nf ↦ probHaar G) P
  exact (measurePreserving_snd (μ := μ_tr) (ν := nonTreeHaar4D G Nc Nf)).comp h1

omit [T2Space G] in
/-- **THE FREE ENERGY OF THE STEP IN THE GAUGE OF THE TREES**: for a gauge invariant fine weight
    the links of the trees of the blocks may be held at the unit, at every field of the group. -/
theorem stepFree_treeLinks (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ρ : G →* M} (hρ : UnitaryHom ρ)
    (a : ℝ) {φ : M →L[ℝ] ℝ} (hφ : ∀ x y, φ (x * y) = φ (y * x)) {F : (Link4D Nf → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) {W : (Link4D Nf → G) → ℝ}
    (hW : ∀ U, W U = Real.exp (-F fun e ↦ ρ (U e)))
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → G) :
    stepFree (treeLinkFinset (Nc := Nc)) a φ ρ F (fun ℓ ↦ ρ (V ℓ)) =
      stepFree ∅ a φ ρ F fun ℓ ↦ ρ (V ℓ) := by
  have hs : Continuous fun g : G ↦ φ (ρ g) := φ.continuous.comp hρ.cont
  have hconj : ∀ h u : G, φ (ρ (h * u * h⁻¹)) = φ (ρ u) := phi_conj hφ ρ
  have hWc : Continuous W := by
    have e : W = fun U ↦ Real.exp (-F fun e ↦ ρ (U e)) := funext hW
    rw [e]
    exact Real.continuous_exp.comp (hF.continuous.comp
      (continuous_pi fun e ↦ hρ.cont.comp (continuous_apply e))).neg
  have hΦc : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (fun g ↦ φ (ρ g)) a U V * W U :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul hWc
  have hA : stepStapledWeight G (fun g ↦ φ (ρ g)) a W V =
      ∫ w : NonTreeLink4D Nc Nf → G,
        stapledBlockKer G (fun g ↦ φ (ρ g)) a (extendTreeOne w) V * W (extendTreeOne w)
        ∂(nonTreeHaar4D G Nc Nf) :=
    integral_linkHaar4D_eq_nonTree_integral G hNf hΦc fun g hg U ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hconj a hg U V, hWi]
  have hext : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  have hm := measurePreserving_nonTree (G := G) (Nc := Nc) (Nf := Nf)
  have hB := integral_map (μ := linkHaar4D G Nf) hm.measurable.aemeasurable
    (hΦc.comp hext).aestronglyMeasurable
  rw [hm.map_eq] at hB
  have hu : ∀ U : Link4D Nf → G, unitOn (treeLinkFinset (Nc := Nc)) ρ U =
      fun e ↦ ρ (extendTreeOne (fun e : NonTreeLink4D Nc Nf ↦ U e.1) e) := fun U ↦ by
    funext e
    unfold unitOn extendTreeOne
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, ↓reduceIte, not_true_eq_false, ↓reduceDIte, map_one]
    · simp only [he, ↓reduceIte, not_false_eq_true, ↓reduceDIte]
  refine neg_injective (Real.exp_injective ?_)
  rw [← stepStapledWeight_eq_exp_neg_stepFree hρ a φ hF hW V, exp_neg_stepFree _ hρ.cont a φ hF, hA]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)) hB.symm
  change Real.exp (-jointPotential a φ ρ F ((fun ℓ ↦ ρ (V ℓ)),
    unitOn (treeLinkFinset (Nc := Nc)) ρ U)) = _
  rw [hu U, exp_neg_jointPotential hρ, ← hW]
  rfl

/-! ## Section 8. The free energy of a step is a gauge function of the coarse field -/

/-- **THE FREE ENERGY OF THE STEP IS A GAUGE FUNCTION** of the coarse matrix field in the sense of
    root 2688, for a gauge invariant fine weight. -/
theorem gaugeFun_stepFree (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ρ : G →* M} (hρ : UnitaryHom ρ)
    (a : ℝ) {φ : M →L[ℝ] ℝ} (hφ : ∀ x y, φ (x * y) = φ (y * x)) {F : (Link4D Nf → M) → ℝ}
    (hF : ContDiff ℝ ∞ F) {W : (Link4D Nf → G) → ℝ}
    (hW : ∀ U, W U = Real.exp (-F fun e ↦ ρ (U e)))
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    {S₀ : Set M} {T₀ : Submodule ℝ M} (hS : ∀ m, m ∈ S₀ ↔ ∃ g, ρ g = m)
    (hT : ∀ x ∈ T₀, ∃ g, ρ g = NormedSpace.exp x) (hbrk : ∀ x ∈ T₀, ∀ y ∈ T₀, brk x y ∈ T₀) :
    GaugeFun (stepFree (Nc := Nc) ∅ a φ ρ F) S₀ T₀ where
  smooth := contDiff_stepFree ∅ hρ.cont a φ hF
  move := fun u hu x hx t ↦ by
    obtain ⟨g, rfl⟩ := (hS u).mp hu
    obtain ⟨h, hh⟩ := hT (t • x) (T₀.smul_mem t hx)
    exact (hS _).mpr ⟨g * h, by rw [map_mul, hh]⟩
  inv := fun U hU ψ hψ r ↦ by
    have hs : Continuous fun g : G ↦ φ (ρ g) := φ.continuous.comp hρ.cont
    have hinv : ∀ (h : G) (x : M), ρ h = NormedSpace.exp x → ρ h⁻¹ = NormedSpace.exp (-x) :=
      fun h x hx ↦ by
        have _ : CompleteSpace M := FiniteDimensional.complete ℝ M
        let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
        have k1 : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
          rw [← NormedSpace.exp_add_of_commute ((Commute.refl x).neg_right), add_neg_cancel,
            NormedSpace.exp_zero]
        have k2 : ρ h⁻¹ * NormedSpace.exp x = 1 := by
          rw [← hx, ← map_mul, inv_mul_cancel, map_one]
        have k3 : ρ h⁻¹ * (NormedSpace.exp x * NormedSpace.exp (-x)) = NormedSpace.exp (-x) := by
          rw [← mul_assoc, k2, one_mul]
        rwa [k1, mul_one] at k3
    choose V hV using fun ℓ ↦ (hS (U ℓ)).mp (hU ℓ)
    choose g hg using fun x ↦ hT (r • ψ x) (T₀.smul_mem r (hψ x))
    have e1 : (fun ℓ ↦ ρ (V ℓ)) = U := funext hV
    have e2 : gaugeExp ψ r U = fun ℓ ↦ ρ (gaugeTransform4D g V ℓ) := funext fun ℓ ↦ by
      change NormedSpace.exp (r • ψ ℓ.1) * U ℓ *
        NormedSpace.exp (-(r • ψ (shiftSite4D ℓ.1 ℓ.2))) =
          ρ (g ℓ.1 * V ℓ * (g (shiftSite4D ℓ.1 ℓ.2))⁻¹)
      rw [map_mul, map_mul, hg, hV, hinv _ _ (hg (shiftSite4D ℓ.1 ℓ.2))]
    have h1 := stepStapledWeight_eq_exp_neg_stepFree hρ a φ hF hW (gaugeTransform4D g V)
    rw [stepStapledWeight_gauge_inv G hNf hs (phi_conj hφ ρ) a hWi g V,
      stepStapledWeight_eq_exp_neg_stepFree hρ a φ hF hW V, e1, ← e2] at h1
    exact (neg_injective (Real.exp_injective h1)).symm
  brk_mem := hbrk

/-! ## Section 9. The derivatives of the joint potential, and the crude bounds of the step -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE DERIVATIVES OF THE JOINT POTENTIAL ALONG RIGHT MOVES OF BOTH FIELDS**, at every order: the
    ones of the fine potential, less those of the exponents and of the free energies of the
    normalisers. -/
theorem rightDers_jointPotential {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    (l : List ((Link4D Nc → M) × (Link4D Nf → M))) :
    rightDers l (jointPotential a φ ρ F) = fun z ↦ rightDers (l.map Prod.snd) F z.2 -
      ∑ ℓ : Link4D Nc, (rightDers (l.map joinCLM) (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ)
        (joinCLM z) + rightDers (l.map Prod.snd) (linkFree a φ ρ ℓ) z.2) := by
  have s1 : ∀ {H : (Link4D Nf → M) → ℝ}, ContDiff ℝ ∞ H →
      rightDers l (fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ H z.2) =
        fun z ↦ rightDers (l.map Prod.snd) H z.2 := fun hH ↦
    rightDers_comp_hom hH (ContinuousLinearMap.snd ℝ (Link4D Nc → M) (Link4D Nf → M))
      (fun _ _ ↦ rfl) l
  have s2 : ∀ ℓ : Link4D Nc, rightDers l (fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z)) = fun z ↦
        rightDers (l.map joinCLM) (linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ) (joinCLM z) := fun ℓ ↦
    rightDers_comp_hom (contDiff_linkExponent a φ _ _ ℓ) joinCLM joinCLM_mul l
  have c1 : ∀ ℓ : Link4D Nc, ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkExponent a φ Sum.inr (Sum.inl ℓ) ℓ (joinCLM z) := contDiff_linkExponent_join a φ
  have c2 : ∀ ℓ : Link4D Nc, ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦
      linkFree a φ ρ ℓ z.2 := fun ℓ ↦ (contDiff_linkFree hρ a φ ℓ).comp contDiff_snd
  have c3 : ContDiff ℝ ∞ fun z : (Link4D Nc → M) × (Link4D Nf → M) ↦ F z.2 :=
    hF.comp contDiff_snd
  have h1 := rightDers_sub_fun c3 (ContDiff.sum (s := Finset.univ) fun ℓ _ ↦ (c1 ℓ).add (c2 ℓ)) l
  refine Eq.trans h1 (funext fun z ↦ ?_)
  rw [s1 hF, rightDers_sum_fun Finset.univ (fun ℓ ↦ (c1 ℓ).add (c2 ℓ)) l]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [rightDers_add_fun (c1 ℓ) (c2 ℓ) l, s1 (contDiff_linkFree hρ a φ ℓ), s2]

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE DERIVATIVES IN THE COARSE FIELD ALONE READ THE KERNEL ALONE**: at every order at most
    `‖φ‖ ‖1‖ |a|` times the sum over the coarse links of the products of the sizes. -/
theorem abs_rightDers_coarse_le {ρ : G →* M} (hρ : Continuous ρ) (a : ℝ) (φ : M →L[ℝ] ℝ)
    {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) (X : Link4D Nc → M)
    (l : List (Link4D Nc → M)) {z : (Link4D Nc → M) × (Link4D Nf → M)}
    (hz : ContractiveField (joinCLM z)) :
    |rightDers ((X :: l).map fun Y ↦ (Y, (0 : Link4D Nf → M))) (jointPotential a φ ρ F) z| ≤
      ‖φ‖ * ‖(1 : M)‖ * |a| * ∑ ℓ : Link4D Nc, ((X :: l).map fun Y ↦ ‖Y ℓ‖).prod := by
  have z1 : ∀ H : (Link4D Nf → M) → ℝ,
      rightDers (((X :: l).map fun Y ↦ (Y, (0 : Link4D Nf → M))).map Prod.snd) H z.2 = 0 :=
    fun H ↦ rightDer_zero_dir _ _
  have w0 : ∀ (Y : Link4D Nc → M) (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)),
      wordCount (joinCLM (Y, (0 : Link4D Nf → M))) (pathWord Sum.inr ℓ t) = 0 := fun Y ℓ t ↦
    le_antisymm ((wordCount_pathWord_le _ _ (c := 0) (fun _ ↦ le_of_eq norm_zero) ℓ t).trans
      (le_of_eq (mul_zero _))) (wordCount_nonneg _ _)
  have w1 : ∀ (ℓ : Link4D Nc) (t : (Fin 4 → Bool) × Equiv.Perm (Fin 4)),
      (((X :: l).map fun Y ↦ (Y, (0 : Link4D Nf → M))).map joinCLM).map (fun Z ↦
        wordCount Z (pathWord Sum.inr ℓ t) + ‖Z (Sum.inl ℓ)‖) = (X :: l).map fun Y ↦ ‖Y ℓ‖ :=
    fun ℓ t ↦ by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun Y _ ↦ ?_
      change wordCount (joinCLM (Y, (0 : Link4D Nf → M))) (pathWord Sum.inr ℓ t) + ‖Y ℓ‖ = ‖Y ℓ‖
      rw [w0, zero_add]
  have h192 : |a / 192| = |a| / 192 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 192)]
  rw [rightDers_jointPotential hρ a φ hF]
  simp only [z1, add_zero, zero_sub, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  refine (abs_rightDers_linkExponent_le a φ _ _ ℓ _ hz).trans (le_of_eq ?_)
  simp only [w1, Finset.sum_const, card_pathTerms, nsmul_eq_mul, h192]
  push_cast
  ring

omit [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The two fields of a step, some fine links at the unit, do not raise a norm. -/
theorem contractive_join {ρ : G →* M} (hρ : UnitaryHom ρ) (S : Finset (Link4D Nf))
    {V : Link4D Nc → M} (hV : ContractiveField V) (U : Link4D Nf → G) :
    ContractiveField (joinCLM (V, unitOn S ρ U)) := by
  rintro (ℓ | e) x
  · exact hV ℓ x
  · change ‖unitOn S ρ U e * x‖ ≤ ‖x‖ ∧ ‖star (unitOn S ρ U e) * x‖ ≤ ‖x‖
    unfold unitOn
    by_cases he : e ∈ S
    · simp only [he, ↓reduceIte, star_one, one_mul, le_refl, and_self]
    · simp only [he, ↓reduceIte]
      rw [← hρ.inv]
      exact ⟨hρ.contr _ _, hρ.contr _ _⟩

omit [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  [FiniteDimensional ℝ M] in
theorem sum_norm_atLink (e : Link4D Nc) (x : M) : ∑ ℓ, ‖atLink e x ℓ‖ = ‖x‖ := by
  rw [Finset.sum_eq_single e, atLink_same]
  · intro ℓ _ h
    rw [atLink_ne h x, norm_zero]
  · exact fun h ↦ absurd (Finset.mem_univ e) h

omit [T2Space G] in
/-- **THE CRUDE BOUNDS OF THE STEP ARE FRESH AT EVERY LEVEL**: at every coarse field that does not
    raise a norm the second and the third derivative of the free energy at one coarse link are at
    most `A + A²` and `A + 3 A² + 4 A³`, `A = ‖φ‖ ‖1‖ |a|`: they read the sharpness of the kernel
    and nothing of the fine weight, whatever fine links are held at the unit. -/
theorem crude_stepFree (S : Finset (Link4D Nf)) {ρ : G →* M} (hρ : UnitaryHom ρ) (a : ℝ)
    (φ : M →L[ℝ] ℝ) {F : (Link4D Nf → M) → ℝ} (hF : ContDiff ℝ ∞ F) {A : ℝ}
    (hA : ‖φ‖ * ‖(1 : M)‖ * |a| = A) {V : Link4D Nc → M} (hV : ContractiveField V)
    (ℓ ℓ' : Link4D Nc) (x y : M) :
    |rightDers [atLink ℓ x, atLink ℓ x] (stepFree S a φ ρ F) V| ≤ (A + A ^ 2) * ‖x‖ ^ 2 ∧
      |rightDers [atLink ℓ x, atLink ℓ x, atLink ℓ' y] (stepFree S a φ ρ F) V| ≤
        (A + 3 * A ^ 2 + 4 * A ^ 3) * ‖x‖ ^ 2 * ‖y‖ := by
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg a)
  have hP := contDiff_jointPotential (Nc := Nc) hρ.cont a φ hF
  have hle : ∀ (e : Link4D Nc) (u : M) (k : Link4D Nc), ‖atLink e u k‖ ≤ ‖u‖ := fun e u k ↦ by
    rw [← sum_norm_atLink e u]
    exact Finset.single_le_sum (f := fun k ↦ ‖atLink e u k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
  have d1 : ∀ (e : Link4D Nc) (u : M) (U : Link4D Nf → G),
      |rightDers [(atLink e u, (0 : Link4D Nf → M))] (jointPotential a φ ρ F)
        (V, unitOn S ρ U)| ≤ A * ‖u‖ := fun e u U ↦ by
    refine (abs_rightDers_coarse_le hρ.cont a φ hF (atLink e u) []
      (contractive_join hρ S hV U)).trans ?_
    rw [hA]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hA0
    rw [← sum_norm_atLink e u]
    exact Finset.sum_congr rfl fun k _ ↦ mul_one _
  have d2 : ∀ (e e' : Link4D Nc) (u u' : M) (U : Link4D Nf → G),
      |rightDers [(atLink e u, (0 : Link4D Nf → M)), (atLink e' u', 0)] (jointPotential a φ ρ F)
        (V, unitOn S ρ U)| ≤ A * (‖u‖ * ‖u'‖) := fun e e' u u' U ↦ by
    refine (abs_rightDers_coarse_le hρ.cont a φ hF (atLink e u) [atLink e' u']
      (contractive_join hρ S hV U)).trans ?_
    rw [hA]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    rw [← sum_norm_atLink e u, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change ‖atLink e u k‖ * (‖atLink e' u' k‖ * 1) ≤ _
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hle e' u' k) (norm_nonneg _)
  have d3 : ∀ (e e' e'' : Link4D Nc) (u u' u'' : M) (U : Link4D Nf → G),
      |rightDers [(atLink e u, (0 : Link4D Nf → M)), (atLink e' u', 0), (atLink e'' u'', 0)]
        (jointPotential a φ ρ F) (V, unitOn S ρ U)| ≤ A * (‖u‖ * (‖u'‖ * ‖u''‖)) :=
    fun e e' e'' u u' u'' U ↦ by
      refine (abs_rightDers_coarse_le hρ.cont a φ hF (atLink e u) [atLink e' u', atLink e'' u'']
        (contractive_join hρ S hV U)).trans ?_
      rw [hA]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      rw [← sum_norm_atLink e u, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change ‖atLink e u k‖ * (‖atLink e' u' k‖ * (‖atLink e'' u'' k‖ * 1)) ≤ _
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hle e' u' k) (hle e'' u'' k) (norm_nonneg _)
        (norm_nonneg _)) (norm_nonneg _)
  have n1 : ∀ u : M, 0 ≤ A * ‖u‖ := fun u ↦ mul_nonneg hA0 (norm_nonneg u)
  have n2 : ∀ u u' : M, 0 ≤ A * (‖u‖ * ‖u'‖) := fun u u' ↦
    mul_nonneg hA0 (mul_nonneg (norm_nonneg u) (norm_nonneg u'))
  have hι := continuous_unitOn S hρ.cont
  constructor
  · refine (abs_rightDers_paramFree_le _ hι hP V (atLink ℓ x) (atLink ℓ x) (atLink ℓ x)
      (n1 x) (n1 x) (n1 x) (n2 x x) (n2 x x) (n2 x x) (d1 ℓ x) (d1 ℓ x) (d1 ℓ x) (d2 ℓ ℓ x x)
      (d2 ℓ ℓ x x) (d2 ℓ ℓ x x) (d3 ℓ ℓ ℓ x x x)).2.1.trans (le_of_eq ?_)
    ring
  · refine (abs_rightDers_paramFree_le _ hι hP V (atLink ℓ' y) (atLink ℓ x) (atLink ℓ x)
      (n1 y) (n1 x) (n1 x) (n2 x y) (n2 x y) (n2 x x) (d1 ℓ' y) (d1 ℓ x) (d1 ℓ x) (d2 ℓ ℓ' x y)
      (d2 ℓ ℓ' x y) (d2 ℓ ℓ x x) (d3 ℓ ℓ ℓ' x x y)).2.2.trans (le_of_eq ?_)
    ring

end Step

/-! ## Section 10. The levels of the ladder of a compact simple group with its carrier -/

/-- A function into a finite-dimensional normed space is continuous when its real linear forms
    are. -/
theorem continuous_of_linear_forms {Y M : Type*} [TopologicalSpace Y] [NormedAddCommGroup M]
    [NormedSpace ℝ M] [FiniteDimensional ℝ M] {f : Y → M}
    (h : ∀ ψ : M →ₗ[ℝ] ℝ, Continuous fun y ↦ ψ (f y)) : Continuous f := by
  let b := Module.finBasis ℝ M
  have e : (fun y ↦ ∑ i, b.coord i (f y) • b i) = f := funext fun y ↦ b.sum_repr (f y)
  rw [← e]
  exact continuous_finsetSum _ fun i _ ↦ (h (b.coord i)).smul continuous_const

section Ladder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

/-- The inclusion of the carrier in the matrices. -/
def matrixHom : carrierRange L →* Matrix (Fin L.repDim) (Fin L.repDim) ℂ where
  toFun h := h.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem unitaryHom_matrixHom : UnitaryHom (matrixHom L) where
  cont := continuous_of_linear_forms fun ψ ↦
    (LinearMap.continuous_of_finiteDimensional ψ).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  inv _ := rfl
  contr h x := by
    simp only [ringNorm_eq_frobNorm]
    exact le_of_eq (frobNorm_unitary_mul_left h.1 x)

/-- The carrier is the set of the values, and the exponentials of its directions are values. -/
theorem carrier_letters : (∀ m, m ∈ carrierSet L ↔ ∃ g, matrixHom L g = m) ∧
    (∀ x ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∃ g, matrixHom L g = NormedSpace.exp x) ∧
    (∀ x ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
        brk x y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
  ⟨fun _ ↦ ⟨fun ⟨h, e⟩ ↦ ⟨h, e.symm⟩, fun ⟨h, e⟩ ↦ ⟨h, e.symm⟩⟩,
    fun x hx ↦ ⟨⟨expUnitary x hx.1, lieTangent_exp_one_mem hx⟩, rfl⟩,
    fun _ hx _ hy ↦ lieTangent_commutator_mem hx hy⟩

/-- **THE WEIGHT OF EVERY LEVEL OF THE LADDER IS THE EXPONENTIAL OF MINUS A SMOOTH GAUGE FUNCTION OF
    THE MATRIX FIELD**, and below the finest level its second and third derivatives at one link are
    bounded at EVERY field by the sharpness of the kernel of its own step alone: the members
    `gauge`, `crude_two` and `crude_three` of the local bounds of a level (`LevelBounds`), with
    `A = ‖Re tr‖ ‖1‖ |aSeq k|` at the level `k`. -/
theorem exists_level_potential (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) : ∀ n k : ℕ, k + n = r →
    ∃ F : (Link4D (scaleBox4D k Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ,
      (∀ V, towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r k V =
        Real.exp (-F (carrierMatField L V))) ∧
      GaugeFun F (carrierSet L) (lieTangent (carrierRange L) (isClosed_carrierRange L)) ∧
      (k < r → ∀ A : ℝ, ‖reTraceCLM L.repDim‖ *
          ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ * |aSeq k| = A →
        ∀ V, (∀ ℓ, V ℓ ∈ carrierSet L) → ∀ ℓ ℓ' x y,
          |rightDers [atLink ℓ x, atLink ℓ x] F V| ≤ (A + A ^ 2) * ‖x‖ ^ 2 ∧
          |rightDers [atLink ℓ x, atLink ℓ x, atLink ℓ' y] F V| ≤
            (A + 3 * A ^ 2 + 4 * A ^ 3) * ‖x‖ ^ 2 * ‖y‖) := by
  have hφ : ∀ x y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      reTraceCLM L.repDim (x * y) = reTraceCLM L.repDim (y * x) := fun x y ↦ by
    rw [reTraceCLM_apply, reTraceCLM_apply, Matrix.trace_mul_comm]
  have hplaq : (fun g ↦ reTraceCLM L.repDim (matrixHom L g)) = matrixPlaq L := rfl
  obtain ⟨hS, hT, hbrk⟩ := carrier_letters L
  have hconj := phi_conj hφ (matrixHom L)
  have hcont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = r := by omega
    refine ⟨wilsonFieldPotential β₀ (reTraceCLM L.repDim), fun V ↦ ?_, ?_,
      fun h ↦ absurd h (lt_irrefl k)⟩
    · rw [towerLevelWeight_top, exp_neg_wilsonFieldPotential]
    · refine gaugeFun_wilsonFieldPotential β₀ hφ (fun u hu a ha t ↦ ?_)
        (fun a ha ↦ lieTangent_skew ha) hbrk
      obtain ⟨g, rfl⟩ := (hS u).mp hu
      obtain ⟨h, hh⟩ := hT (t • a) (Submodule.smul_mem _ t ha)
      refine (hS _).mpr ⟨g * h, ?_⟩
      rw [map_mul, hh]
      rfl
  | succ n ih =>
    intro k hk
    have hlt : k < r := by omega
    obtain ⟨F, hF, hG, -⟩ := ih (k + 1) (by omega)
    have hWi := (towerLevelWeight_props (carrierRange L) hcont hconj aSeq β₀ Nc r (k + 1)).2.2
    refine ⟨stepFree ∅ (aSeq k) (reTraceCLM L.repDim) (matrixHom L) F, fun V ↦ ?_, ?_, ?_⟩
    · rw [towerLevelWeight_step _ _ _ _ _ hlt]
      exact stepStapledWeight_eq_exp_neg_stepFree (unitaryHom_matrixHom L) (aSeq k)
        (reTraceCLM L.repDim) hG.smooth hF V
    · exact gaugeFun_stepFree (fun _ ↦ rfl) (unitaryHom_matrixHom L) (aSeq k) hφ hG.smooth hF hWi
        hS hT hbrk
    · intro _ A hA V hV ℓ ℓ' x y
      refine crude_stepFree ∅ (unitaryHom_matrixHom L) (aSeq k) (reTraceCLM L.repDim) hG.smooth hA
        (fun e u ↦ ?_) ℓ ℓ' x y
      obtain ⟨h, hh⟩ := (hS (V e)).mp (hV e)
      rw [← hh, ← (unitaryHom_matrixHom L).inv]
      exact ⟨(unitaryHom_matrixHom L).contr _ _, (unitaryHom_matrixHom L).contr _ _⟩

end Ladder

end

end Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
