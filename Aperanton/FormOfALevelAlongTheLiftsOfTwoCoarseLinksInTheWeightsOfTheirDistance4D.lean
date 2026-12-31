/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
import Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D
/-!
# The second order along the lifts of two coarse links, in the weights of their distance

Namespace `Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`TailedLift` (root 2780): a lift of one coarse link through `m` block steps with its sizes and
its tail; `distPow`: the powers of the distance as weights on the torus; `curlPair` (the
pairing of the curls of two link fields), `anisoPair` (root 2777: the second curvature
invariant); `CubicGaugeNullKernel` (root 1186): a kernel on the links of a torus with equal
sides that annihilates the gradients and has the symmetries of the cube;
`abs_gaugeNullForm_sub_twoInvariants_le` (root 2777): the split of its form into two
invariants and a part with one more difference.

## What it proves

1. `kerForm q X Y`, `abs_kerForm_le_tails`: the form of a kernel with a power weight along two
   fields with exponential tails, in the weight of the distance of the two centres.
2. `abs_kerForm_lifts_le_of_near`: along the lifts of two coarse links a bound of the form with
   no weight becomes a bound in the weight `(1 + d) ^ (-20)` of their COARSE distance, at the
   price of `(1 + m) ^ 20`. `abs_kerForm_lifts_le`: THE CONTRACTION OF AN IRRELEVANT FORM: a
   kernel whose form reads the curl of one field and the Maxwell current of the other is
   multiplied by `irrFactor`, a number of the lifts times `(1 + m) ^ 20 / 2 ^ m`, in the same
   pointwise weight.
3. `curlKer`, `anisoKer`, `abs_curlKer_le`, `abs_anisoKer_le`: the two curvature invariants as
   kernels on the links, with the power weight; `anisoPair_self_le`: the second invariant of one
   field is at most eight times its curl form.
4. `SymNullKernel`, `margCurl`, `margAniso`, `irrKer`, `irrKer_bounds`: a gauge-null kernel with the
   symmetries of the cube, its two marginal numbers, and the kernel less its marginal part, which
   keeps the power weight and reads the curl of one field and the current of the other.
5. `abs_gaugeNull_lifts_sub_marginal_le`: A GAUGE-NULL FORM ALONG THE LIFTS OF TWO COARSE LINKS IS
   `margCurl` TIMES THE PAIRING OF THE CURLS LESS `margAniso` TIMES THE SECOND INVARIANT, up to
   `irrFactor · irrConst · η` times the weight `(1 + d) ^ (-20)` of their distance;
   `abs_curlPair_lifts_le`, `abs_anisoPair_lifts_le`: the two invariants of the lifts in the same
   weight.

## The row

Root 2777 bounds the part with one more difference in square norms on one torus. Here it is read
along the lifts of coarse links, in the pointwise weights that the class of a level carries, and the
part contracts with the number of the block steps; the two marginal numbers keep the factor one.

## The constants at the values the hypotheses force

`irrConst = 256000000 + 32256 · 3 ^ 20`, about `1.1 · 10 ^ 14`; `irrFactor` is
`(2 A² (1 + 128 / γ) ^ 20 + farPairConst) (1 + m) ^ 20 / 2 ^ m`. For the chain of stapled
block steps at `amin = 1 / 2`, `amax = 2` (`γ = 1 / (7.2 · 10 ^ 11)`, `A` about
`8.9 · 10 ^ 14`) the near part is about `10 ^ 309`, the far one about `10 ^ 396`, and
`irrFactor · irrConst` is at most `1 / 4` from `m = 1577` on (`pp_const.cjs` beside the
module's text in the working folder). AGAINST THE QUANTITY IT IS COMPARED WITH: the constant
`η` of the deviation of the form of a level from the form of the exact tower returns
multiplied by `irrFactor · irrConst`, so with that product at most `1 / 4` one `η` serves
every level.

## The controls

`q = curlKer`: the form is the pairing of the curls itself. Two lifts of one coarse link: the
weight is one and the bound is the near one. A gradient in either place: both sides vanish.
The power `20` against the sums: the two sums over the links cost `L ^ 8` and the two sizes `L ^ 2`,
`L = 2 ^ m`; the weight at a coarse distance gives `L ^ (-16)`.

## The field it works towards

The member `form` of the local bounds of a level (`LevelBounds`, root 2727) at the next level: the
deviation of the form of a level from the form of the exact tower, in the pointwise weights (the
plan page of the wall, sections 24.80 to 24.83), for the chart modulus of the weight of every
level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727),
for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`kerForm`; `abs_kerForm_le_tails`; `farPairConst`; `farPairConst_nonneg`; `nearPairFactor`;
`nearPairFactor_nonneg`; `abs_kerForm_lifts_le_of_near`; `irrFactor`; `abs_kerForm_lifts_le`;
`linear_eq_sum_single`; `sqKer`; `sum_mul_eq_kerForm`; `abs_sum_mul_le_of_sq`; `abs_sqKer_le`;
`single_far_eq_zero`; `curlFun`; `anisoFun`; `curlKer`; `anisoKer`; `kerForm_curlKer`;
`anisoPair_eq_sum_anisoFun`; `kerForm_anisoKer`; `coarseCurlForm_single_le`; `abs_curlKer_le`;
`anisoPair_self_le`; `abs_anisoKer_le`; `SymNullKernel`; `margCurl`; `margAniso`; `irrKer`;
`kerForm_irrKer`; `irrConst`; `sum_weighted_row_le`; `irrKer_bounds`;
`abs_gaugeNull_lifts_sub_marginal_le`; `abs_curlPair_lifts_le`; `abs_anisoPair_lifts_le`.

## The domain of the statements

Sections 1, 3 and 4: every four-dimensional torus, the split on a torus with equal sides `M ≥ 2`.
Sections 2 and 5: the boxes `scaleBox4D m Nc` above a coarse torus, for the split with equal
sides, every `m ≥ 1`, every pair of lifts with `0 ≤ A`, `0 ≤ S`, `0 < γ ≤ 1 / 64`; real link fields.
-/

set_option autoImplicit false

namespace Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D
open Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_eq_zero_sub)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord)
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D (stiffTensor)
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (crossKernel)
open Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D
  (CubicGaugeNullKernel)
open Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D (refKappa refThird)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
  (coarseCurlForm_le_linkNormSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D (curlPair)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D (cornerSeq)
open Aperanton.LiftsOfACoarseFieldThroughAChainOfBlockStepsAndTheirDecayFreeOfTheDepth4D
  (curlPair_eq_sum)
open Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D
  (anisoPair curlPair_eq_half_sum abs_refNumbers_le abs_gaugeNullForm_sub_twoInvariants_le)

open scoped BigOperators

/-! ## Section 1. A kernel with a power weight along two fields with exponential tails -/

section Tails

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The form of a kernel on the links at two real link fields. -/
def kerForm (q : Link4D N → Link4D N → ℝ) (X Y : Link4D N → ℝ) : ℝ :=
  ∑ e, ∑ e', q e e' * X e * Y e'

/-- **A KERNEL WITH A POWER WEIGHT ALONG TWO FIELDS WITH EXPONENTIAL TAILS**, with the weight of the
    distance of the two centres in units of `L`. -/
theorem abs_kerForm_le_tails {q : Link4D N → Link4D N → ℝ} {s : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ e e', |q e e'| ≤ η * distPow s (e'.1 - e.1)) {γ L : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hL : 1 ≤ L) {p₁ p₂ : Site4D N} {W₁ W₂ : Link4D N → ℝ} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂)
    (h₁ : ∀ e, |W₁ e| ≤ T₁ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₁ : ℝ) / L))))
    (h₂ : ∀ e, |W₂ e| ≤ T₂ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₂ : ℝ) / L))))
    {D Q : ℝ} (hD0 : 0 ≤ D)
    (hQ : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D ≤ a + b + c + 1 →
      (1 + D) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤ Q)
    (hd : D ≤ (siteInfDist p₁ p₂ : ℝ) / L + 1) :
    (1 + D) ^ s * |kerForm q W₁ W₂| ≤ η * (T₁ * T₂) * Q * (4 * (16 * L / γ) ^ 4) ^ 2 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hdist : ∀ x y : Site4D N, 0 ≤ (siteInfDist x y : ℝ) / L := fun x y ↦
    div_nonneg (Nat.cast_nonneg _) hL0.le
  have hw : ∀ e e' : Link4D N, distPow s (e'.1 - e.1) =
      ((1 + L * ((siteInfDist e.1 e'.1 : ℝ) / L)) ^ s)⁻¹ := by
    intro e e'
    unfold distPow
    rw [← siteInfDist_eq_zero_sub, mul_div_cancel₀ _ hL0.ne']
  have htri : ∀ e e' : Link4D N, (siteInfDist p₁ p₂ : ℝ) / L ≤
      (siteInfDist e.1 p₁ : ℝ) / L + (siteInfDist e'.1 p₂ : ℝ) / L +
        (siteInfDist e.1 e'.1 : ℝ) / L := by
    intro e e'
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have t1 := siteInfDist_triangle p₁ e.1 p₂
    have t2 := siteInfDist_triangle e.1 e'.1 p₂
    rw [siteInfDist_symm p₁ e.1] at t1
    exact_mod_cast (by omega : siteInfDist p₁ p₂ ≤
      siteInfDist e.1 p₁ + siteInfDist e'.1 p₂ + siteInfDist e.1 e'.1)
  set X : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₁ : ℝ) / L))) with hX
  set Y : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₂ : ℝ) / L))) with hY
  have hX0 : ∀ e, 0 ≤ X e := fun e ↦ (Real.exp_pos _).le
  have hY0 : ∀ e, 0 ≤ Y e := fun e ↦ (Real.exp_pos _).le
  have htwo : ∀ x : ℝ, 0 ≤ x → Real.exp (-(4 * γ * x)) ≤
      Real.exp (-(γ * x)) * Real.exp (-(γ * x)) := by
    intro x hx
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := mul_nonneg hγ.le hx
    linarith
  have k₁ : ∀ e, |W₁ e| ≤ T₁ * (X e * X e) := fun e ↦ (h₁ e).trans
    (mul_le_mul_of_nonneg_left (htwo _ (hdist _ _)) hT₁)
  have k₂ : ∀ e, |W₂ e| ≤ T₂ * (Y e * Y e) := fun e ↦ (h₂ e).trans
    (mul_le_mul_of_nonneg_left (htwo _ (hdist _ _)) hT₂)
  have g : ∀ e e' : Link4D N, (1 + D) ^ s * (X e * Y e' * distPow s (e'.1 - e.1)) ≤ Q := by
    intro e e'
    rw [hw e e']
    refine hQ _ _ _ (hdist _ _) (hdist _ _) (hdist _ _) (hd.trans ?_)
    have := htri e e'
    linarith
  have hQ0 : 0 ≤ Q := le_trans (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (hX0 (0, 0)) (hY0 (0, 0))) (distPow_nonneg s _))) (g (0, 0) (0, 0))
  have hterm : ∀ e e' : Link4D N, (1 + D) ^ s * |q e e' * W₁ e * W₂ e'| ≤
      η * (T₁ * T₂) * Q * (X e * Y e') := by
    intro e e'
    have a1 := distPow_nonneg s (e'.1 - e.1)
    have b1 : |q e e'| * |W₁ e| * |W₂ e'| ≤
        η * distPow s (e'.1 - e.1) * (T₁ * (X e * X e)) * (T₂ * (Y e' * Y e')) :=
      mul_le_mul (mul_le_mul (hq e e') (k₁ e) (abs_nonneg _) (mul_nonneg hη a1)) (k₂ e')
        (abs_nonneg _) (mul_nonneg (mul_nonneg hη a1)
          (mul_nonneg hT₁ (mul_nonneg (hX0 e) (hX0 e))))
    rw [abs_mul, abs_mul]
    calc (1 + D) ^ s * (|q e e'| * |W₁ e| * |W₂ e'|)
        ≤ (1 + D) ^ s * (η * distPow s (e'.1 - e.1) * (T₁ * (X e * X e)) *
            (T₂ * (Y e' * Y e'))) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = η * (T₁ * T₂) * (X e * Y e') *
            ((1 + D) ^ s * (X e * Y e' * distPow s (e'.1 - e.1))) := by ring
      _ ≤ η * (T₁ * T₂) * (X e * Y e') * Q :=
          mul_le_mul_of_nonneg_left (g e e') (mul_nonneg (mul_nonneg hη (mul_nonneg hT₁ hT₂))
            (mul_nonneg (hX0 e) (hY0 e')))
      _ = η * (T₁ * T₂) * Q * (X e * Y e') := by ring
  have hS0 : (0 : ℝ) ≤ 4 * (16 * L / γ) ^ 4 := by positivity
  have hXs := sum_links_exp_le hγ hγ1 hL p₁
  have hYs := sum_links_exp_le hγ hγ1 hL p₂
  have hY0s : 0 ≤ ∑ e, Y e := Finset.sum_nonneg fun e _ ↦ hY0 e
  have hCst : 0 ≤ η * (T₁ * T₂) * Q := mul_nonneg (mul_nonneg hη (mul_nonneg hT₁ hT₂)) hQ0
  have habs : |kerForm q W₁ W₂| ≤ ∑ e, ∑ e', |q e e' * W₁ e * W₂ e'| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ ↦ Finset.abs_sum_le_sum_abs _ _)
  calc (1 + D) ^ s * |kerForm q W₁ W₂|
      ≤ (1 + D) ^ s * ∑ e, ∑ e', |q e e' * W₁ e * W₂ e'| :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = ∑ e, ∑ e', (1 + D) ^ s * |q e e' * W₁ e * W₂ e'| := by simp only [Finset.mul_sum]
    _ ≤ ∑ e, ∑ e', η * (T₁ * T₂) * Q * (X e * Y e') :=
        Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' _ ↦ hterm e e'
    _ = η * (T₁ * T₂) * Q * ((∑ e, X e) * ∑ e, Y e) := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ η * (T₁ * T₂) * Q * (4 * (16 * L / γ) ^ 4) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hCst
        rw [sq]
        exact mul_le_mul hXs hYs hY0s hS0

end Tails

/-! ## Section 2. The form along the lifts of two coarse links -/

section Lifts

/-- The number of the pairs of coarse links far from one another. -/
def farPairConst (S γ : ℝ) : ℝ :=
  S ^ 2 * (3 ^ 20 + powExpConst 20 (γ / 8)) * (4 * (16 / γ) ^ 4) ^ 2

theorem farPairConst_nonneg {γ : ℝ} (hγ : 0 < γ) (S : ℝ) : 0 ≤ farPairConst S γ := by
  have h4 := powExpConst_pos 20 (by positivity : 0 < γ / 8)
  unfold farPairConst
  positivity

/-- **THE FACTOR OF A FORM BOUNDED WITH NO WEIGHT**, when it is read in the weight of the coarse
    distance after `m` block steps. -/
def nearPairFactor (γ : ℝ) (m : ℕ) : ℝ := (1 + 128 / γ) ^ 20 * (1 + m) ^ 20

theorem nearPairFactor_nonneg {γ : ℝ} (hγ : 0 < γ) (m : ℕ) : 0 ≤ nearPairFactor γ m := by
  unfold nearPairFactor
  positivity

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A S γ : ℝ} {m : ℕ} {e₁ e₂ : Link4D Nc}
  {y₁ y₂ : Link4D (scaleBox4D m Nc) → ℝ}

/-- **THE FORM ALONG THE LIFTS OF TWO COARSE LINKS IN THE WEIGHT OF THEIR DISTANCE**, from a bound
    `P` of the form at the two lifts with no weight, used near, and the power weight of the kernel,
    used far. -/
theorem abs_kerForm_lifts_le_of_near (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hm1 : 1 ≤ m)
    (hy₁ : TailedLift Nc m A S γ e₁ y₁) (hy₂ : TailedLift Nc m A S γ e₂ y₂)
    {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η P : ℝ} (hη : 0 ≤ η)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) (hP : |kerForm q y₁ y₂| ≤ P) :
    |kerForm q y₁ y₂| ≤ (nearPairFactor γ m * P + farPairConst S γ * (1 / 2) ^ m * η) *
      distPow 20 (e₂.1 - e₁.1) := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans hP
  have hfarc := farPairConst_nonneg hγ S
  set R := |kerForm q y₁ y₂| with hR
  have hR0 : 0 ≤ R := abs_nonneg _
  have hn : (0 : ℝ) ≤ siteInfDist e₁.1 e₂.1 := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hDp : 0 < (1 + (siteInfDist e₁.1 e₂.1 : ℝ)) ^ 20 := by positivity
  have e : distPow 20 (e₂.1 - e₁.1) = ((1 + (siteInfDist e₁.1 e₂.1 : ℝ)) ^ 20)⁻¹ := by
    unfold distPow
    rw [← siteInfDist_eq_zero_sub]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hDp, mul_comm R]
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have t1 : 0 ≤ nearPairFactor γ m * P := mul_nonneg (nearPairFactor_nonneg hγ m) hP0
  have t2 : 0 ≤ farPairConst S γ * (1 / 2) ^ m * η := by positivity
  rcases le_or_gt (128 / γ * m) (siteInfDist e₁.1 e₂.1 : ℝ) with hf | hf
  · -- far
    have hL1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hL0 : (0 : ℝ) < 2 ^ m := by positivity
    have hq1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hqL : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    have hK' := powExpConst_pos 20 (by positivity : 0 < γ / 8)
    set Qg := (3 / (2 : ℝ) ^ m) ^ 20 +
      powExpConst 20 (γ / 8) * Real.exp (-(γ / 8 * (128 / γ * m))) with hQg
    have hD0 : (4 : ℝ) ≤ 128 / γ * m := by
      have h1 : 128 ≤ 128 / γ := by
        rw [le_div_iff₀ hγ]
        linarith
      have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h3 := mul_le_mul h1 h2 zero_le_one (by positivity)
      linarith
    have hgain : Qg ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 := by
      have e1 : γ / 8 * (128 / γ * m) = 16 * m := by
        calc γ / 8 * (128 / γ * m) = 16 * m * (γ / γ) := by ring
          _ = 16 * m := by rw [div_self hγ.ne', mul_one]
      have e2 : 3 / (2 : ℝ) ^ m = 3 * (1 / 2) ^ m := by
        rw [div_eq_iff hL0.ne', mul_assoc, mul_comm ((1 / 2 : ℝ) ^ m), hqL, mul_one]
      have h1 : (3 / (2 : ℝ) ^ m) ^ 20 ≤ 3 ^ 20 * ((1 / 2) ^ m) ^ 16 := by
        rw [e2, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by norm_num))
          (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (exp_neg_sixteen_mul_le m) hK'.le
      rw [hQg, e1, add_mul]
      exact add_le_add h1 h2
    have hT : 0 ≤ 2 ^ m * S := by positivity
    have hmain := abs_kerForm_le_tails hη hq hγ (by linarith) hL1 hT hT hy₁.tail hy₂.tail hn
      (fun a b c h1 h2 h3 h4 ↦ tailPair_le_far hγ hL1 h1 h2 h3 hD0 hf h4)
      (siteInfDist_le_corner Nc e₁.1 e₂.1 m)
    refine (hmain.trans ?_).trans (le_add_of_nonneg_left t1)
    have h2 : 0 ≤ η * (2 ^ m * S * (2 ^ m * S)) := mul_nonneg hη (mul_nonneg hT hT)
    have hq6 : ((1 / 2 : ℝ) ^ m) ^ 6 ≤ (1 / 2) ^ m := by
      calc ((1 / 2 : ℝ) ^ m) ^ 6 ≤ ((1 / 2) ^ m) ^ 1 :=
            pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
        _ = (1 / 2) ^ m := pow_one _
    calc η * (2 ^ m * S * (2 ^ m * S)) * Qg * (4 * (16 * 2 ^ m / γ) ^ 4) ^ 2
        ≤ η * (2 ^ m * S * (2 ^ m * S)) *
            ((3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16) *
            (4 * (16 * 2 ^ m / γ) ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgain h2) (by positivity)
      _ = S ^ 2 * (3 ^ 20 + powExpConst 20 (γ / 8)) * (4 * (16 / γ) ^ 4) ^ 2 *
            ((2 ^ m * (1 / 2) ^ m) ^ 10 * ((1 / 2) ^ m) ^ 6) * η := by ring
      _ = farPairConst S γ * ((1 / 2) ^ m) ^ 6 * η := by
          rw [hqL, one_pow, one_mul]
          rfl
      _ ≤ farPairConst S γ * (1 / 2) ^ m * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq6 hfarc) hη
  · -- near
    have h2 : (1 + (siteInfDist e₁.1 e₂.1 : ℝ)) ^ 20 ≤ nearPairFactor γ m := by
      unfold nearPairFactor
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ 20
      have h4 : 0 ≤ 128 / γ := by positivity
      linarith
    have h3 := mul_le_mul h2 hP hR0 (nearPairFactor_nonneg hγ m)
    linarith

/-- **THE FACTOR OF AN IRRELEVANT FORM AFTER `m` BLOCK STEPS**: a number of the lifts times
    `(1 + m) ^ 20 / 2 ^ m`. -/
def irrFactor (A S γ : ℝ) (m : ℕ) : ℝ :=
  (2 * A ^ 2 * (1 + 128 / γ) ^ 20 + farPairConst S γ) * (1 + m) ^ 20 * (1 / 2) ^ m

/-- **THE CONTRACTION OF AN IRRELEVANT FORM IN THE WEIGHT OF THE COARSE DISTANCE.** A kernel with
    the power weight, whose form at two fields is at most the square norm of the curl of the first
    times that of the Maxwell current of the second, up to the square norms of the fields over
    `2 ^ (5 m)`: along the lifts of two coarse links through `m` block steps it carries the power
    weight of their distance, with its constant multiplied by `irrFactor`. -/
theorem abs_kerForm_lifts_le (hA : 0 ≤ A) (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    (hm1 : 1 ≤ m) (hy₁ : TailedLift Nc m A S γ e₁ y₁) (hy₂ : TailedLift Nc m A S γ e₂ y₂)
    {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1))
    (hform : ∀ X Y : Link4D (scaleBox4D m Nc) → ℝ, |kerForm q X Y| ≤
      η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)) +
        √(linkNormSq X) * √(linkNormSq Y) / (2 ^ m) ^ 5)) :
    |kerForm q y₁ y₂| ≤ irrFactor A S γ m * η * distPow 20 (e₂.1 - e₁.1) := by
  have hfarc := farPairConst_nonneg hγ S
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hL0 : (0 : ℝ) < 2 ^ m := by positivity
  have hqL : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have r1 : √(coarseCurlForm y₁) ≤ A :=
    Real.sqrt_le_iff.mpr ⟨hy₁.size.curl_nonneg, hy₁.size.curl⟩
  have r2 : √(linkNormSq (maxwellCur y₂)) ≤ A * (1 / 2) ^ m :=
    Real.sqrt_le_iff.mpr ⟨hy₂.size.cur_nonneg, hy₂.size.cur⟩
  have r3 : √(linkNormSq y₁) ≤ A / (1 / 2) ^ m :=
    Real.sqrt_le_iff.mpr ⟨hy₁.size.size_nonneg, hy₁.size.size⟩
  have r4 : √(linkNormSq y₂) ≤ A / (1 / 2) ^ m :=
    Real.sqrt_le_iff.mpr ⟨hy₂.size.size_nonneg, hy₂.size.size⟩
  have hP : |kerForm q y₁ y₂| ≤ 2 * A ^ 2 * (1 / 2) ^ m * η := by
    refine (hform _ _).trans ?_
    have s1 := mul_le_mul r1 r2 (Real.sqrt_nonneg _) hA
    have s2 := mul_le_mul r3 r4 (Real.sqrt_nonneg _) (by positivity)
    have s3 : √(linkNormSq y₁) * √(linkNormSq y₂) / (2 ^ m) ^ 5 ≤ A ^ 2 * (1 / 2) ^ m := by
      rw [div_le_iff₀ (by positivity)]
      refine s2.trans ?_
      have e1 : A / (1 / 2) ^ m = A * 2 ^ m := by
        rw [div_eq_iff hq0.ne', mul_assoc, hqL, mul_one]
      have e2 : A ^ 2 * (1 / 2) ^ m * (2 ^ m) ^ 5 =
          A ^ 2 * (2 ^ m) ^ 2 * ((2 ^ m * (1 / 2) ^ m) * (2 ^ m) ^ 2) := by ring
      rw [e1, e2, hqL, one_mul]
      have h1 : (1 : ℝ) ≤ (2 ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
      calc A * 2 ^ m * (A * 2 ^ m) = A ^ 2 * (2 ^ m) ^ 2 * 1 := by ring
        _ ≤ A ^ 2 * (2 ^ m) ^ 2 * (2 ^ m) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc η * (√(coarseCurlForm y₁) * √(linkNormSq (maxwellCur y₂)) +
          √(linkNormSq y₁) * √(linkNormSq y₂) / (2 ^ m) ^ 5)
        ≤ η * (A * (A * (1 / 2) ^ m) + A ^ 2 * (1 / 2) ^ m) :=
          mul_le_mul_of_nonneg_left (add_le_add s1 s3) hη
      _ = 2 * A ^ 2 * (1 / 2) ^ m * η := by ring
  refine (abs_kerForm_lifts_le_of_near hS hγ hγ1 hm1 hy₁ hy₂ hη hq hP).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (distPow_nonneg 20 _)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpm : (1 : ℝ) ≤ (1 + m) ^ 20 := one_le_pow₀ (by linarith)
  have h2 : farPairConst S γ * (1 / 2) ^ m * η ≤
      farPairConst S γ * (1 / 2) ^ m * η * (1 + m) ^ 20 :=
    le_mul_of_one_le_right (by positivity) hpm
  unfold irrFactor nearPairFactor
  calc (1 + 128 / γ) ^ 20 * (1 + m) ^ 20 * (2 * A ^ 2 * (1 / 2) ^ m * η) +
        farPairConst S γ * (1 / 2) ^ m * η
      ≤ (1 + 128 / γ) ^ 20 * (1 + m) ^ 20 * (2 * A ^ 2 * (1 / 2) ^ m * η) +
          farPairConst S γ * (1 / 2) ^ m * η * (1 + m) ^ 20 := by linarith
    _ = (2 * A ^ 2 * (1 + 128 / γ) ^ 20 + farPairConst S γ) * (1 + m) ^ 20 * (1 / 2) ^ m * η := by
        ring

end Lifts

/-! ## Section 3. The two curvature invariants as kernels on the links -/

section Invariants

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- A linear function of a link field read at the single links. -/
theorem linear_eq_sum_single (ψ : (Link4D N → ℝ) →ₗ[ℝ] ℝ) (X : Link4D N → ℝ) :
    ψ X = ∑ e, X e * ψ (Pi.single e 1) := by
  have h : X = ∑ e, X e • (Pi.single e (1 : ℝ) : Link4D N → ℝ) := by
    refine (Finset.univ_sum_single X).symm.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, smul_eq_mul]

/-- The kernel of a sum of products of linear functions. -/
def sqKer {ι : Type*} [Fintype ι] (ψ : ι → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (e e' : Link4D N) : ℝ :=
  ∑ i, ψ i (Pi.single e 1) * ψ i (Pi.single e' 1)

theorem sum_mul_eq_kerForm {ι : Type*} [Fintype ι] (ψ : ι → (Link4D N → ℝ) →ₗ[ℝ] ℝ)
    (X Y : Link4D N → ℝ) : ∑ i, ψ i X * ψ i Y = kerForm (sqKer ψ) X Y := by
  have h : ∀ i, ψ i X * ψ i Y = ∑ e, ∑ e',
      ψ i (Pi.single e 1) * ψ i (Pi.single e' 1) * X e * Y e' := by
    intro i
    rw [linear_eq_sum_single (ψ i) X, linear_eq_sum_single (ψ i) Y, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ by ring
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_comm]
  unfold kerForm sqKer
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]

omit [∀ μ, NeZero (N μ)] in
theorem abs_sum_mul_le_of_sq {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∑ i ∈ s, f i ^ 2 ≤ C) (hg : ∑ i ∈ s, g i ^ 2 ≤ C) : |∑ i ∈ s, f i * g i| ≤ C := by
  refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq s f g).trans ?_) hC
  rw [sq C]
  exact mul_le_mul hf hg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hC

/-- **A LOCAL KERNEL HAS THE POWER WEIGHT**: linear functions, each of them zero at the single
    links farther than one step from a site, with the sum of their squares at a single link at
    most `C`. -/
theorem abs_sqKer_le {ι : Type*} [Fintype ι] {ψ : ι → (Link4D N → ℝ) →ₗ[ℝ] ℝ}
    {x : ι → Site4D N} (hloc : ∀ i e, 1 < siteInfDist (x i) e.1 → ψ i (Pi.single e 1) = 0)
    {C : ℝ} (hC : ∀ e, ∑ i, ψ i (Pi.single e 1) ^ 2 ≤ C) (e e' : Link4D N) :
    |sqKer ψ e e'| ≤ C * 3 ^ 20 * distPow 20 (e'.1 - e.1) := by
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans (hC e)
  by_cases hd : siteInfDist e.1 e'.1 ≤ 2
  · have h1 : |sqKer ψ e e'| ≤ C := abs_sum_mul_le_of_sq hC0 (hC e) (hC e')
    have h3 : 1 ≤ 3 ^ 20 * distPow 20 (e'.1 - e.1) := by
      unfold distPow
      rw [← siteInfDist_eq_zero_sub, ← div_eq_mul_inv, one_le_div (by positivity)]
      refine pow_le_pow_left₀ (by positivity) ?_ 20
      have h4 : (siteInfDist e.1 e'.1 : ℝ) ≤ 2 := by exact_mod_cast hd
      linarith
    calc |sqKer ψ e e'| ≤ C * 1 := by
          rw [mul_one]
          exact h1
      _ ≤ C * (3 ^ 20 * distPow 20 (e'.1 - e.1)) := mul_le_mul_of_nonneg_left h3 hC0
      _ = C * 3 ^ 20 * distPow 20 (e'.1 - e.1) := by ring
  · have h1 : sqKer ψ e e' = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h2 : 1 < siteInfDist (x i) e.1
      · rw [hloc i e h2, zero_mul]
      · have h3 : 1 < siteInfDist (x i) e'.1 := by
          have t1 := siteInfDist_triangle e.1 (x i) e'.1
          rw [siteInfDist_symm e.1 (x i)] at t1
          omega
        rw [hloc i e' h3, mul_zero]
    rw [h1, abs_zero]
    exact mul_nonneg (by positivity) (distPow_nonneg 20 _)

omit [∀ μ, NeZero (N μ)] in
theorem single_far_eq_zero {x : Site4D N} {e : Link4D N} (h : 1 < siteInfDist x e.1)
    {y : Site4D N} (hy : siteInfDist x y ≤ 1) (ρ : Fin 4) :
    (Pi.single e (1 : ℝ) : Link4D N → ℝ) (y, ρ) = 0 := by
  refine Pi.single_eq_of_ne (fun h1 ↦ ?_) _
  have h2 : y = e.1 := congrArg Prod.fst h1
  rw [h2] at hy
  omega

/-- The curl of a real link field at a plaquette as a linear function. -/
def curlFun (P : Plaquette4D N) : (Link4D N → ℝ) →ₗ[ℝ] ℝ where
  toFun X := linPlaqCurl X P
  map_add' X Y := by
    unfold linPlaqCurl
    simp only [Pi.add_apply]
    ring
  map_smul' c X := by
    unfold linPlaqCurl
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The sum of the curls of the planes that hold a direction, as a linear function. -/
def anisoFun (i : Site4D N × Fin 4) : (Link4D N → ℝ) →ₗ[ℝ] ℝ where
  toFun X := ∑ a, linOrientedCurl X i.1 i.2 a
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold linOrientedCurl
    simp only [Pi.add_apply]
    ring
  map_smul' c X := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold linOrientedCurl
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The kernel of the pairing of the curls. -/
def curlKer : Link4D N → Link4D N → ℝ := sqKer curlFun

/-- The kernel of the second curvature invariant. -/
def anisoKer : Link4D N → Link4D N → ℝ := sqKer anisoFun

theorem kerForm_curlKer (X Y : Link4D N → ℝ) : kerForm curlKer X Y = curlPair X Y := by
  rw [curlPair_eq_sum]
  exact (sum_mul_eq_kerForm curlFun X Y).symm

theorem anisoPair_eq_sum_anisoFun (X Y : Link4D N → ℝ) :
    anisoPair X Y = ∑ i, anisoFun i X * anisoFun i Y := by
  rw [Fintype.sum_prod_type]
  rfl

theorem kerForm_anisoKer (X Y : Link4D N → ℝ) : kerForm anisoKer X Y = anisoPair X Y := by
  rw [anisoPair_eq_sum_anisoFun]
  exact (sum_mul_eq_kerForm anisoFun X Y).symm

theorem coarseCurlForm_single_le (e : Link4D N) :
    coarseCurlForm (Pi.single e (1 : ℝ) : Link4D N → ℝ) ≤ 24 := by
  have h := coarseCurlForm_le_linkNormSq (Pi.single e (1 : ℝ) : Link4D N → ℝ)
  rwa [linkNormSq_single_one, mul_one] at h

theorem abs_curlKer_le (e e' : Link4D N) :
    |curlKer e e'| ≤ 24 * 3 ^ 20 * distPow 20 (e'.1 - e.1) := by
  refine abs_sqKer_le (x := fun P : Plaquette4D N ↦ P.1) (fun P e h ↦ ?_) (fun e ↦ ?_) e e'
  · change (Pi.single e (1 : ℝ) : Link4D N → ℝ) (P.1, P.2.1.1) +
        (Pi.single e (1 : ℝ) : Link4D N → ℝ) (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
        (Pi.single e (1 : ℝ) : Link4D N → ℝ) (shiftSite4D P.1 P.2.1.2, P.2.1.1) -
        (Pi.single e (1 : ℝ) : Link4D N → ℝ) (P.1, P.2.1.2) = 0
    rw [single_far_eq_zero h ((siteInfDist_self P.1).le.trans zero_le_one),
      single_far_eq_zero h ((siteInfDist_self P.1).le.trans zero_le_one),
      single_far_eq_zero h (siteInfDist_shiftSite4D_le_one P.1 _),
      single_far_eq_zero h (siteInfDist_shiftSite4D_le_one P.1 _)]
    ring
  · refine le_trans (le_of_eq ?_) (coarseCurlForm_single_le e)
    unfold coarseCurlForm
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl

/-- The second invariant of one field is at most eight times its curl form. -/
theorem anisoPair_self_le (X : Link4D N → ℝ) : anisoPair X X ≤ 8 * coarseCurlForm X := by
  have h1 : anisoPair X X ≤ ∑ x, ∑ c, 4 * ∑ a, linOrientedCurl X x c a ^ 2 := by
    unfold anisoPair
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun a ↦ linOrientedCurl X x c a)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [← sq]
    exact_mod_cast h2
  have h3 : coarseCurlForm X = 1 / 2 * ∑ a, ∑ b, ∑ x, linOrientedCurl X x a b ^ 2 := by
    have h4 := curlPair_eq_half_sum X X
    rw [curlPair_eq_sum] at h4
    calc coarseCurlForm X = ∑ P, linPlaqCurl X P * linPlaqCurl X P := by
          unfold coarseCurlForm
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
      _ = _ := h4
      _ = _ := by simp only [sq]
  have h5 : ∑ x, ∑ c, 4 * ∑ a, linOrientedCurl X x c a ^ 2 =
      4 * ∑ a, ∑ b, ∑ x, linOrientedCurl X x a b ^ 2 := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [h5] at h1
  linarith

theorem abs_anisoKer_le (e e' : Link4D N) :
    |anisoKer e e'| ≤ 192 * 3 ^ 20 * distPow 20 (e'.1 - e.1) := by
  refine abs_sqKer_le (x := fun i : Site4D N × Fin 4 ↦ i.1) (fun i e h ↦ ?_) (fun e ↦ ?_) e e'
  · change ∑ a, linOrientedCurl (Pi.single e (1 : ℝ) : Link4D N → ℝ) i.1 i.2 a = 0
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    unfold linOrientedCurl
    rw [single_far_eq_zero h ((siteInfDist_self i.1).le.trans zero_le_one),
      single_far_eq_zero h ((siteInfDist_self i.1).le.trans zero_le_one),
      single_far_eq_zero h (siteInfDist_shiftSite4D_le_one i.1 _),
      single_far_eq_zero h (siteInfDist_shiftSite4D_le_one i.1 _)]
    ring
  · have h1 := anisoPair_self_le (Pi.single e (1 : ℝ) : Link4D N → ℝ)
    have h2 := coarseCurlForm_single_le e
    have h3 : ∑ i, anisoFun i (Pi.single e 1) ^ 2 =
        anisoPair (Pi.single e (1 : ℝ) : Link4D N → ℝ) (Pi.single e 1) := by
      rw [anisoPair_eq_sum_anisoFun]
      exact Finset.sum_congr rfl fun i _ ↦ sq _
    rw [h3]
    linarith

end Invariants

/-! ## Section 4. A gauge-null kernel less its marginal part -/

section Remainder

/-- **A gauge-null kernel with the symmetries of the cube**, on any torus: null on gradients,
    symmetric, unchanged by the translations, its moments unchanged by the permutations of the
    axes. On a torus with equal sides it is `CubicGaugeNullKernel`. -/
structure SymNullKernel {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) : Prop where
  gaugeNull : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
    ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0
  symm : ∀ e e' : Link4D N, q e e' = q e' e
  translation : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν)
  perm2 : ∀ (τ : Equiv.Perm (Fin 4)) (μ' ν α γ : Fin 4),
    stiffTensor (crossKernel q (τ μ') (τ ν)) (τ α) (τ γ) = stiffTensor (crossKernel q μ' ν) α γ
  perm1 : ∀ (τ : Equiv.Perm (Fin 4)) (μ' ν α : Fin 4),
    ∑ z : Site4D N, crossKernel q (τ μ') (τ ν) z * centredCoord (z (τ α)) =
      ∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z α)

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The coefficient of the pairing of the curls in a gauge-null kernel. -/
def margCurl (q : Link4D N → Link4D N → ℝ) : ℝ :=
  stiffTensor (crossKernel q 0 0) 1 1 + 4 * stiffTensor (crossKernel q 0 1) 1 2

/-- The coefficient, with the sign minus, of the second invariant in a gauge-null kernel. -/
def margAniso (q : Link4D N → Link4D N → ℝ) : ℝ := 2 * stiffTensor (crossKernel q 0 1) 1 2

/-- **A gauge-null kernel less its marginal part.** -/
def irrKer (q : Link4D N → Link4D N → ℝ) (e e' : Link4D N) : ℝ :=
  q e e' - (margCurl q * curlKer e e' - margAniso q * anisoKer e e')

theorem kerForm_irrKer (q : Link4D N → Link4D N → ℝ) (X Y : Link4D N → ℝ) :
    kerForm (irrKer q) X Y =
      kerForm q X Y - (margCurl q * curlPair X Y - margAniso q * anisoPair X Y) := by
  rw [← kerForm_curlKer, ← kerForm_anisoKer]
  unfold kerForm irrKer
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ by ring

/-- The number of the bounds of the irrelevant part. -/
def irrConst : ℝ := 256000000 + 32256 * 3 ^ 20

/-- The rows of a kernel with the power weight, weighted with the sixth power of the distance. -/
theorem sum_weighted_row_le {q : Link4D N → Link4D N → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) (e : Link4D N) :
    ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ 128 * η := by
  have h1 : ∀ e' : Link4D N, (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤
      η * distPow 14 (e'.1 - e.1) := by
    intro e'
    have h2 := distPow_mul_pow (s := 20) (k := 6) (by norm_num) (e'.1 - e.1)
    rw [← siteInfDist_eq_zero_sub] at h2
    rw [← h2]
    calc (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'|
        ≤ (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * (η * distPow 20 (e'.1 - e.1)) :=
          mul_le_mul_of_nonneg_left (hq e e') (by positivity)
      _ = η * (distPow 20 (e'.1 - e.1) * (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6) := by ring
  refine (Finset.sum_le_sum fun e' _ ↦ h1 e').trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ e' : Link4D N, distPow 14 (e'.1 - e.1) ≤ 128 := by
    rw [sum_links_from e.1]
    simp only [add_sub_cancel_left]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have h4 := sum_distPow_le (N := N) (by norm_num : 6 ≤ 14)
    push_cast
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hη
  linarith

/-- **THE IRRELEVANT PART OF A GAUGE-NULL KERNEL** with the power weight of the constant `η`, on
    a torus with the sides `M ≥ 2`: it keeps the power weight, its form reads the curl of one field
    and the Maxwell current of the other, and the two marginal numbers are at most `320 η` and
    `128 η`. -/
theorem irrKer_bounds {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    {q : Link4D N → Link4D N → ℝ} {η : ℝ} (hη : 0 ≤ η) (hs : SymNullKernel q)
    (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) :
    (|margCurl q| ≤ 320 * η ∧ |margAniso q| ≤ 128 * η) ∧
      (∀ e e', |irrKer q e e'| ≤ irrConst * η * distPow 20 (e'.1 - e.1)) ∧
      ∀ X Y : Link4D N → ℝ, |kerForm (irrKer q) X Y| ≤ irrConst * η *
        (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)) +
          √(linkNormSq X) * √(linkNormSq Y) / (M : ℝ) ^ 5) := by
  subst hN
  have hcub : CubicGaugeNullKernel q := ⟨hs.gaugeNull, hs.symm, hs.translation, hs.perm2, hs.perm1⟩
  have hrow := sum_weighted_row_le hη hq
  obtain ⟨n1, n2⟩ := abs_refNumbers_le hrow
  have m1 : |margCurl q| ≤ 320 * η := by
    have e : margCurl q = refKappa q + 4 * refThird q := rfl
    rw [e]
    linarith
  have m2 : |margAniso q| ≤ 128 * η := n2
  refine ⟨⟨m1, m2⟩, fun e e' ↦ ?_, fun X Y ↦ ?_⟩
  · have a1 := abs_curlKer_le e e'
    have a2 := abs_anisoKer_le e e'
    have hd := distPow_nonneg 20 (e'.1 - e.1)
    have b1 : |margCurl q * curlKer e e'| ≤
        320 * η * (24 * 3 ^ 20 * distPow 20 (e'.1 - e.1)) := by
      rw [abs_mul]
      exact mul_le_mul m1 a1 (abs_nonneg _) (by positivity)
    have b2 : |margAniso q * anisoKer e e'| ≤
        128 * η * (192 * 3 ^ 20 * distPow 20 (e'.1 - e.1)) := by
      rw [abs_mul]
      exact mul_le_mul m2 a2 (abs_nonneg _) (by positivity)
    have h1 : |irrKer q e e'| ≤
        |q e e'| + (|margCurl q * curlKer e e'| + |margAniso q * anisoKer e e'|) :=
      (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
    have h2 := hq e e'
    have h3 : 0 ≤ η * distPow 20 (e'.1 - e.1) := mul_nonneg hη hd
    unfold irrConst
    linarith
  · rw [kerForm_irrKer]
    have h1 := abs_gaugeNullForm_sub_twoInvariants_le hcub hM hrow X Y
    have e : kerForm q X Y - (margCurl q * curlPair X Y - margAniso q * anisoPair X Y) =
        ∑ e, ∑ e', q e e' * X e * Y e' -
          ((refKappa q + 4 * refThird q) * curlPair X Y - 2 * refThird q * anisoPair X Y) := rfl
    rw [e]
    refine h1.trans ?_
    set a := √(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)) with ha
    set b := √(linkNormSq X) * √(linkNormSq Y) with hb
    have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hb0 : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hM0 : (0 : ℝ) < (M : ℝ) ^ 5 := by
      have : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
      positivity
    have h2 : 65536 * (128 * η) / (M : ℝ) ^ 5 * b = 8388608 * (η * (b / (M : ℝ) ^ 5)) := by ring
    have h3 : 0 ≤ η * (b / (M : ℝ) ^ 5) := mul_nonneg hη (div_nonneg hb0 hM0.le)
    have h4 : 0 ≤ η * a := mul_nonneg hη ha0
    rw [h2]
    unfold irrConst
    linarith

end Remainder

/-! ## Section 5. A gauge-null form along the lifts of two coarse links -/

section Main

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {A S γ : ℝ} {m : ℕ} {e₁ e₂ : Link4D Nc}
  {y₁ y₂ : Link4D (scaleBox4D m Nc) → ℝ}

/-- **A GAUGE-NULL FORM ALONG THE LIFTS OF TWO COARSE LINKS IS ITS TWO MARGINAL NUMBERS UP TO A
    CONTRACTION.** For a gauge-null kernel `q` with the symmetries of the cube and the power weight
    of the constant `η` on the links of the fine torus, `m` block steps below a coarse torus with
    equal sides: along the lifts of two coarse links its form is `margCurl q` times the pairing of
    the curls less `margAniso q` times the second invariant, up to `irrFactor · irrConst · η` times
    the power weight of the distance of the two coarse links. -/
theorem abs_gaugeNull_lifts_sub_marginal_le {Mc : ℕ} (hNc : ∀ μ, Nc μ = Mc) (hA : 0 ≤ A)
    (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hm1 : 1 ≤ m)
    (hy₁ : TailedLift Nc m A S γ e₁ y₁) (hy₂ : TailedLift Nc m A S γ e₂ y₂)
    {q : Link4D (scaleBox4D m Nc) → Link4D (scaleBox4D m Nc) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hs : SymNullKernel q) (hq : ∀ e e', |q e e'| ≤ η * distPow 20 (e'.1 - e.1)) :
    |kerForm q y₁ y₂ - (margCurl q * curlPair y₁ y₂ - margAniso q * anisoPair y₁ y₂)| ≤
      irrFactor A S γ m * (irrConst * η) * distPow 20 (e₂.1 - e₁.1) := by
  have hMc : 0 < Mc := by
    rw [← hNc 0]
    exact NeZero.pos (Nc 0)
  have hL : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm1
  have hM0 : 0 < 2 ^ m * Mc := by positivity
  let _ : NeZero (2 ^ m * Mc) := ⟨hM0.ne'⟩
  have hN : scaleBox4D m Nc = cube4 (2 ^ m * Mc) := by
    funext μ
    rw [scaleBox4D_apply, hNc μ]
    rfl
  have hM2 : 2 ≤ 2 ^ m * Mc := hL.trans (Nat.le_mul_of_pos_right _ hMc)
  obtain ⟨-, hent, hform⟩ := irrKer_bounds hN hM2 hη hs hq
  have hc0 : (0 : ℝ) ≤ irrConst := by
    unfold irrConst
    positivity
  rw [← kerForm_irrKer]
  refine abs_kerForm_lifts_le hA hS hγ hγ1 hm1 hy₁ hy₂ (mul_nonneg hc0 hη) hent fun X Y ↦ ?_
  refine (hform X Y).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg hc0 hη))
  refine div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 5)
  have h1 : (1 : ℝ) ≤ Mc := by exact_mod_cast hMc
  push_cast
  exact le_mul_of_one_le_right (by positivity) h1

/-- The pairing of the curls of the lifts of two coarse links in the weight of their distance. -/
theorem abs_curlPair_lifts_le (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hm1 : 1 ≤ m)
    (hy₁ : TailedLift Nc m A S γ e₁ y₁) (hy₂ : TailedLift Nc m A S γ e₂ y₂) :
    |curlPair y₁ y₂| ≤ (nearPairFactor γ m * A ^ 2 +
      farPairConst S γ * (1 / 2) ^ m * (24 * 3 ^ 20)) * distPow 20 (e₂.1 - e₁.1) := by
  have hP : |kerForm curlKer y₁ y₂| ≤ A ^ 2 := by
    rw [kerForm_curlKer, curlPair_eq_sum]
    have b : ∀ {y : Link4D (scaleBox4D m Nc) → ℝ} {e : Link4D Nc}, TailedLift Nc m A S γ e y →
        ∑ P, linPlaqCurl y P ^ 2 ≤ A ^ 2 := by
      intro y e hy
      refine le_trans (le_of_eq ?_) hy.size.curl
      unfold coarseCurlForm
      exact Finset.sum_congr rfl fun P _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    exact abs_sum_mul_le_of_sq (sq_nonneg A) (b hy₁) (b hy₂)
  have h := abs_kerForm_lifts_le_of_near hS hγ hγ1 hm1 hy₁ hy₂ (by positivity) abs_curlKer_le hP
  rwa [kerForm_curlKer] at h

/-- The second curvature invariant of the lifts of two coarse links in the weight of their
    distance. -/
theorem abs_anisoPair_lifts_le (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) (hm1 : 1 ≤ m)
    (hy₁ : TailedLift Nc m A S γ e₁ y₁) (hy₂ : TailedLift Nc m A S γ e₂ y₂) :
    |anisoPair y₁ y₂| ≤ (nearPairFactor γ m * (8 * A ^ 2) +
      farPairConst S γ * (1 / 2) ^ m * (192 * 3 ^ 20)) * distPow 20 (e₂.1 - e₁.1) := by
  have hP : |kerForm anisoKer y₁ y₂| ≤ 8 * A ^ 2 := by
    rw [kerForm_anisoKer]
    have b : ∀ {y : Link4D (scaleBox4D m Nc) → ℝ} {e : Link4D Nc}, TailedLift Nc m A S γ e y →
        ∑ i, anisoFun i y ^ 2 ≤ 8 * A ^ 2 := by
      intro y e hy
      have h1 := anisoPair_self_le y
      have h2 := hy.size.curl
      have h3 : ∑ i, anisoFun i y ^ 2 = anisoPair y y := by
        rw [anisoPair_eq_sum_anisoFun]
        exact Finset.sum_congr rfl fun i _ ↦ sq _
      rw [h3]
      linarith
    rw [anisoPair_eq_sum_anisoFun]
    exact abs_sum_mul_le_of_sq (by positivity) (b hy₁) (b hy₂)
  have h := abs_kerForm_lifts_le_of_near hS hγ hγ1 hm1 hy₁ hy₂ (by positivity) abs_anisoKer_le hP
  rwa [kerForm_anisoKer] at h

end Main

end

end Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
