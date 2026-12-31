/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
import Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D

/-!
# The pair and the fourth cumulant of four clusters under a mixture of coarse fields

Namespace `Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D`.

## What it binds

The derivatives along right moves (`rightDer`, `rightDers`, root 2684) and the moves along an
exponential segment (`expMove`, `expSegment_lower`, `expSegment_upper`, `expSegment_osc_one`,
`expSegment_osc_two`, root 2759); the density of a few clusters with all other variables integrated
(`ClusterFrame`, `ManyFrame`, `clusterLaw_of_potential`, `abs_mean_sub_response_le_of_potential`,
the module LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D); the law of four weakly coupled
clusters, the responses and the three cycles (`ClusterLaw`, `Response`, `orderTerm_pair`,
`orderTerm_four_sub_pairs`, `abs_rawCumFour_sub_le`, `currentNum`, the module
FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D and the one before it).

## What it holds

1. TWO MOVES (`abs_expSegment_sub_second_le`, `abs_two_moves_sub_le`, `rightDers_two_add`,
   `rightDers_sum_smul`): at a point where the slope along `b` is small the move by `b` after the
   move by `a` changes a potential by its mixed second derivative along `a` and `b` and half of the
   second one along `b`, all at the point, WHEREVER THE MOVE BY `a` WENT, within half of the bounds
   of three third derivatives. With a family of directions and one direction `w` more, the
   background, this is a form of the coordinates, a linear form and a number (`hess`, `backNum`,
   `second_lift_eq`). WHAT FAR VARIABLES OF ANY SIZE DO, and what the background does with the
   integrated variables, is a function of these variables alone, within an error; it stands in the
   potential without the clusters (`restPot`, `NearMoves`, `NearMoves.abs_sub_le`): THE BACKGROUND
   NEEDS NO LIFT OF ITS OWN.
2. ONE CLUSTER IN THE FIELD OF A BACKGROUND (`selfPot`, `abs_mean_sub_response_le_of_moves`): with
   all other variables integrated the mean of a function of the cluster is its response at the
   linear form of the background.
3. FOUR CLUSTERS (`sum_four_pairs`, `selfForm`, `crossForm`, `half_form_eq`): the form of four
   clusters is each alone, less the coupling of six pairs. THE BACKGROUND IS ONE MORE LEG, OF THE
   VALUE ONE (`carries`, `backLeg`, `backForm`, `backCur`, `backLeg_none`, `backLeg_some`,
   `pairForm_back`, `pairSum_back`), and neither a response nor the number of two currents reads it
   (`response_back`, `pairEntry_back`).
4. `clusterLaw_of_moves`: THE LAW OF FOUR CLUSTERS AT A NEARLY CRITICAL POINT OF THEIR POTENTIAL IN
   THE FIELD OF A BACKGROUND is the exponential of their six pair forms and of the linear forms of
   the background, relative to the laws of the single clusters; the pair forms are minus the second
   derivative of the potential at the point between two lifted fields.
5. THE LOWEST ORDERS DO NOT READ THE BACKGROUND (`pairValue`, `fourValue`, `NearValues`,
   `nearValues_of_law`): the means of the products of two and of four functions are near numbers of
   the pair forms and of the responses alone.
6. THE MIXTURE (`abs_mixture_sub_le`, `NearValues.mixture`): so they stay near them when the coarse
   field is drawn from any law, with the mean over the rough coarse fields as an error. The
   covariance of two functions is `2 ∑ α i α j (g i j)²` within `50 (ε³ + ρ)`
   (`NearValues.abs_cov_sub_le`), and THE FOURTH CUMULANT OF FOUR is `16` times the weighted sum of
   the three cycles through the numbers `g` within `352000 (ε⁵ + ρ)`
   (`NearValues.abs_cumFour_sub_le`, with `pair_injective`, `exists_pair_eq`).

## From which hypotheses

1, 2, 4: a smooth potential on a complete real normed algebra, a point of it, for every coordinate
of a cluster a direction (the unit field of the link with its lift to the other links), on the near
sets the reading of the potential as two moves from the point, up to a function of the integrated
variables alone and an error, and the five numbers of 1, with `9 η + σ ≤ 1 / 2`. 5, 6: four
functions with responses, zero off the near sets, the integrals of their moduli at most one; the
couplings at most `ε ≤ 1 / 8`, `ρ ≤ 1 / 2`; a measurable set of good coarse fields, no condition on
the law of the coarse field.

## The constants at the values the hypotheses force

For a level of sharpness `κ` and near fields of the size `(log κ / κ)^(1/2)` up to a power of
`log κ`: `η` is `κ⁻¹ᐟ²` up to such a power, `ρ` the sum of it and of the probabilities of rough
fields. For four places at the distance `D` in units of the level the pair forms are of the order
`D⁻⁴`, and the linear forms of a background `n` levels above of the order `4⁻ⁿ`, up to powers of
`log κ`; with `4ⁿ` above `D⁴`, `ε` is `D⁻⁴` up to such powers. The main term of the fourth cumulant
is of the order `D⁻¹⁶`, the error `352000 ε⁵` of the order `D⁻²⁰`: with `D` a power of `log κ` above
those in `ε`, and then `κ` large, it is below the main term. `352000 = 11000 · 32`: the bound of the
cumulant at twice the coupling, in which the number of the density is replaced by one.

## The controls

`w = 0`: the linear forms vanish and the legs of the value one do nothing. A law of the coarse field
at one point: 6 is 5. Four functions of independent clusters in one random background: the numbers
`g` are zero, and the covariances that the background makes are of the order `ε⁴`, inside the
errors.

## The row

The module on four weakly coupled clusters has one law; here the law is a mixture over a field that
all four clusters read, and the functions see it from the second order on alone. Root 2759 has the
derivatives of a free energy at such a point; here the law of the clusters is read, for functions of
any form.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube fields: the four functions are the blocks of
the cube fields round four places at a level of the ladder, the coarse field is a level above the
distance of the places, and the sum of the three cycles has the floor of `exists_cluster_floor` (the
module FourTermOfClustersOfCurrentsRoundFourPointsOfTheMainDiagonalIsPositive4D). By 2 the block of
a function at a level gives its block at a coarser one.

## The names it supplies

`abs_expSegment_sub_second_le`; `abs_two_moves_sub_le`; `rightDers_sum_smul`; `hess`; `backNum`;
`second_lift_eq`; `rightDers_two_add`; `restPot`; `NearMoves`; `NearMoves.abs_sub_le`; `selfPot`;
`abs_mean_sub_response_le_of_moves`; `sum_four_pairs`; `selfForm`; `crossForm`; `half_form_eq`;
`carries`; `backLeg`; `backForm`; `backCur`; `backLeg_none`; `backLeg_some`; `pairForm_back`;
`pairSum_back`; `pairEntry_back`; `response_back`; `clusterLaw_of_moves`; `pairValue`;
`fourValue`; `NearValues`; `nearValues_of_law`; `abs_mixture_sub_le`; `NearValues.mixture`;
`pair_injective`; `exists_pair_eq`; `NearValues.abs_cov_sub_le`; `NearValues.abs_cumFour_sub_le`.

## The domain of the statement

1, 2, 4: every complete real normed algebra, every pair of probability spaces of a cluster and of
the other variables. 3 to 6: four clusters, every finite set of legs and of currents.
-/

set_option autoImplicit false

namespace Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D

open MeasureTheory
open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
open Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D
open Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D
open Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D (threeCycles)

noncomputable section

/-! ## Section 1. A potential at a point after two moves -/

section Moves

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {Q : A → ℝ}

/-- **(1) `abs_expSegment_sub_second_le`.** A smooth function along an exponential segment against
    its value, its slope and half of its second derivative at the start: the difference is at most
    half of a bound of the third derivative on the segment. -/
theorem abs_expSegment_sub_second_le (hQ : ContDiff ℝ ∞ Q) (u x : A) {T : ℝ}
    (hT : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDers [x, x, x] Q (expMove u x t)| ≤ T) :
    |Q (expMove u x 1) - Q u - rightDer x Q u - rightDers [x, x] Q u / 2| ≤ T / 2 := by
  have hd : ∀ t, HasDerivAt (fun t ↦ rightDers [x, x] Q (expMove u x t))
      (rightDers [x, x, x] Q (expMove u x t)) t :=
    hasDerivAt_rightMove (contDiff_rightDer (contDiff_rightDer hQ x) x) u x
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |rightDers [x, x] Q (expMove u x t) - rightDers [x, x] Q u| ≤ T := fun t ht ↦ by
    have k := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s hs ↦ (Real.norm_eq_abs _).trans_le (hT s hs))
      (Set.left_mem_Icc.mpr zero_le_one) ht
    rw [expMove_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at k
    exact k.trans (mul_le_of_le_one_right hT0 ht.2)
  have k1 := expSegment_lower hQ u x (c := rightDers [x, x] Q u - T) fun t ht ↦ by
    have h := (abs_le.mp (hb t ht)).1
    linarith
  have k2 := expSegment_upper hQ u x (c := rightDers [x, x] Q u + T) fun t ht ↦ by
    have h := (abs_le.mp (hb t ht)).2
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **(1) `abs_two_moves_sub_le`.** THE CHANGE OF A POTENTIAL BY A SECOND MOVE, WHEREVER THE FIRST
    ONE WENT: at a point where the slope along `b` is at most `τ₁` the move by `b` after the move by
    `a` changes the potential by its mixed second derivative along `a` and `b` at the point and half
    of the second derivative along `b`, within `τ₁` and half of the bounds of the three third
    derivatives. -/
theorem abs_two_moves_sub_le (hQ : ContDiff ℝ ∞ Q) (U₀ a b : A) {τ₁ T₁ T₂ T₃ : ℝ}
    (h1 : |rightDer b Q U₀| ≤ τ₁)
    (h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDers [a, a, b] Q (expMove U₀ a t)| ≤ T₁)
    (h4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDers [a, b, b] Q (expMove U₀ a t)| ≤ T₂)
    (h5 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |rightDers [b, b, b] Q (expMove (expMove U₀ a 1) b t)| ≤ T₃) :
    |Q (expMove (expMove U₀ a 1) b 1) - Q (expMove U₀ a 1) - rightDers [a, b] Q U₀ -
        rightDers [b, b] Q U₀ / 2| ≤ τ₁ + (T₁ + T₂ + T₃) / 2 := by
  have k1 := abs_expSegment_sub_second_le hQ (expMove U₀ a 1) b h5
  have k2 : |rightDer b Q (expMove U₀ a 1) - rightDer b Q U₀ - rightDers [a, b] Q U₀| ≤ T₁ / 2 := by
    have l1 : rightDer b Q U₀ + rightDers [a, b] Q U₀ + -T₁ / 2 ≤ rightDer b Q (expMove U₀ a 1) :=
      expSegment_lower (contDiff_rightDer hQ b) U₀ a fun t ht ↦ (abs_le.mp (h3 t ht)).1
    have l2 : rightDer b Q (expMove U₀ a 1) ≤ rightDer b Q U₀ + rightDers [a, b] Q U₀ + T₁ / 2 :=
      expSegment_upper (contDiff_rightDer hQ b) U₀ a fun t ht ↦ (abs_le.mp (h3 t ht)).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have k3 : |rightDers [b, b] Q (expMove U₀ a 1) - rightDers [b, b] Q U₀| ≤ T₂ :=
    expSegment_osc_one (contDiff_rightDer (contDiff_rightDer hQ b) b) U₀ a h4
  rw [abs_le] at h1 k1 k2 k3 ⊢
  constructor <;> linarith [h1.1, h1.2, k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

omit [CompleteSpace A] in
/-- **(1) `rightDers_sum_smul`.** The second derivative along a linear combination of directions
    is the quadratic form of the coefficients. -/
theorem rightDers_sum_smul (hQ : ContDiff ℝ ∞ Q) {J : Type*} [Fintype J] (E : J → A) (y : J → ℝ)
    (U₀ : A) : rightDers [∑ i, y i • E i, ∑ j, y j • E j] Q U₀ =
      ∑ i, ∑ j, y i * y j * rightDers [E i, E j] Q U₀ := by
  have e1 : ∀ (F : A → ℝ) (V : A),
      rightDer (∑ j, y j • E j) F V = ∑ j, y j * rightDer (E j) F V := fun F V ↦ by
    rw [rightDer_sum_dir]
    exact Finset.sum_congr rfl fun j _ ↦ rightDer_smul_dir _ _ _ _
  have e2 : ∀ i, rightDer (E i) (rightDer (∑ j, y j • E j) Q) U₀ =
      ∑ j, y j * rightDers [E i, E j] Q U₀ := fun i ↦ by
    have h : HasFDerivAt (fun V ↦ ∑ j, y j * rightDer (E j) Q V)
        (∑ j, y j • fderiv ℝ (rightDer (E j) Q) U₀) U₀ :=
      HasFDerivAt.fun_sum fun j _ ↦
        (hasFDerivAt_of_smooth (contDiff_rightDer hQ (E j)) U₀).const_mul (y j)
    rw [show rightDer (∑ j, y j • E j) Q = fun V ↦ ∑ j, y j * rightDer (E j) Q V from
      funext (e1 Q), rightDer_apply, h.fderiv, _root_.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  change rightDer (∑ i, y i • E i) (rightDer (∑ j, y j • E j) Q) U₀ = _
  rw [e1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

/-- **(1) `hess`.** The second derivatives of a potential at a point along a family of
    directions. -/
def hess (Q : A → ℝ) (U₀ : A) {I : Type*} (E : I → A) (i j : I) : ℝ := rightDers [E i, E j] Q U₀

/-- **(1) `backNum`.** The linear form that a further direction `w` puts on the coordinates of a
    family of directions: minus the mean of the two mixed second derivatives. -/
def backNum (Q : A → ℝ) (U₀ : A) {I : Type*} (E : I → A) (w : A) (i : I) : ℝ :=
  -((rightDers [E i, w] Q U₀ + rightDers [w, E i] Q U₀) / 2)

omit [CompleteSpace A] in
/-- **(1) `second_lift_eq`.** Half of the second derivative along a linear combination of the family
    and one direction `w` more: the form of the family, the linear form of `w`, and a number. -/
theorem second_lift_eq (hQ : ContDiff ℝ ∞ Q) {I : Type*} [Fintype I] (E : I → A) (w : A)
    (y : I → ℝ) (U₀ : A) : rightDers [∑ i, y i • E i + w, ∑ i, y i • E i + w] Q U₀ / 2 =
      (∑ i, ∑ j, y i * y j * hess Q U₀ E i j) / 2 - ∑ i, backNum Q U₀ E w i * y i +
        rightDers [w, w] Q U₀ / 2 := by
  have e0 : ∑ i, y i • E i + w = ∑ o : Option I, (o.elim 1 y : ℝ) • (o.elim w E : A) := by
    rw [Fintype.sum_option]
    change _ = (1 : ℝ) • w + ∑ i, y i • E i
    rw [one_smul, add_comm]
  have e2 : ∑ i, backNum Q U₀ E w i * y i =
      -((∑ i, y i * rightDers [E i, w] Q U₀ + ∑ i, y i * rightDers [w, E i] Q U₀) / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold backNum
    ring
  rw [e0, rightDers_sum_smul hQ (fun o : Option I ↦ (o.elim w E : A)) (fun o ↦ o.elim 1 y) U₀, e2]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_mul, mul_one]
  rw [Finset.sum_add_distrib]
  unfold hess
  ring

omit [CompleteSpace A] in
/-- **(1) `rightDers_two_add`.** The mixed second derivative along a sum of two directions. -/
theorem rightDers_two_add (hQ : ContDiff ℝ ∞ Q) (a b w U₀ : A) :
    rightDers [a, b + w] Q U₀ = rightDers [a, b] Q U₀ + rightDers [a, w] Q U₀ := by
  have e : rightDer (b + w) Q = fun V ↦ rightDer b Q V + rightDer w Q V :=
    funext fun V ↦ rightDer_add_dir b w Q V
  have h := (hasFDerivAt_of_smooth (contDiff_rightDer hQ b) U₀).fun_add
    (hasFDerivAt_of_smooth (contDiff_rightDer hQ w) U₀)
  change rightDer a (rightDer (b + w) Q) U₀ = _
  rw [e, rightDer_apply, h.fderiv]
  rfl

/-- **(1) `restPot`.** The potential of the integrated variables without the clusters: a function
    `g` of them alone, the potential after their move, and what the background does with it: its
    mixed second derivative with their move and its own number. -/
def restPot {Y : Type*} (Q : A → ℝ) (U₀ : A) (a : Y → A) (w : A) (g : Y → ℝ) (y : Y) : ℝ :=
  g y + (Q (expMove U₀ (a y) 1) + rightDers [a y, w] Q U₀ + rightDers [w, w] Q U₀ / 2)

/-- **(1) `NearMoves`.** THE POTENTIAL ON THE NEAR SETS AS A FUNCTION OF TWO MOVES: at the point
    `U₀` the move `a y` of the integrated variables, then a linear combination of a family `E` with
    the coordinates `F i x` of the field of the cluster, plus one direction `w` for every field, the
    background; and a function `g` of the integrated variables alone, which holds what far variables
    of any size do. The error of this reading, the slope along the second move, the mixed second
    derivative of the first move and of the family `E`, and half of the three third derivatives sum
    to at most `η`; nothing is asked of the mixed second derivative with the background. -/
structure NearMoves {X Y I : Type*} [Fintype I] (Q : A → ℝ) (U₀ : A) (a : Y → A) (E : I → A)
    (w : A) (g : Y → ℝ) (F : I → X → ℝ) (Φ : X × Y → ℝ) (N : Set X) (M : Set Y) (η : ℝ) :
    Prop where
  /-- the potential is smooth -/
  smooth : ContDiff ℝ ∞ Q
  /-- the reading of the potential on the near sets, and the five bounds -/
  small : ∃ τ₀ τ₁ τ₂ T₁ T₂ T₃ : ℝ, τ₀ + τ₁ + τ₂ + (T₁ + T₂ + T₃) / 2 ≤ η ∧
    ∀ x ∈ N, ∀ y ∈ M, ∀ b, b = ∑ i, F i x • E i + w →
      |Φ (x, y) - (g y + Q (expMove (expMove U₀ (a y) 1) b 1))| ≤ τ₀ ∧
      |rightDer b Q U₀| ≤ τ₁ ∧ |rightDers [a y, ∑ i, F i x • E i] Q U₀| ≤ τ₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDers [a y, a y, b] Q (expMove U₀ (a y) t)| ≤ T₁) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |rightDers [a y, b, b] Q (expMove U₀ (a y) t)| ≤ T₂) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |rightDers [b, b, b] Q (expMove (expMove U₀ (a y) 1) b t)| ≤ T₃

/-- **(1) `NearMoves.abs_sub_le`.** THE POTENTIAL AT A LIFTED FIELD, WHEREVER THE INTEGRATED
    VARIABLES ARE: the potential without the cluster, half of the form of the coordinates, less the
    linear form of the background, within `η`. -/
theorem NearMoves.abs_sub_le {X Y I : Type*} [Fintype I] {U₀ : A} {a : Y → A} {E : I → A} {w : A}
    {g : Y → ℝ} {F : I → X → ℝ} {Φ : X × Y → ℝ} {N : Set X} {M : Set Y} {η : ℝ}
    (H : NearMoves Q U₀ a E w g F Φ N M η) {x : X} (hx : x ∈ N) {y : Y} (hy : y ∈ M) :
    |Φ (x, y) - restPot Q U₀ a w g y -
      (∑ i, ∑ j, F i x * F j x * hess Q U₀ E i j) / 2 + ∑ i, backNum Q U₀ E w i * F i x| ≤ η := by
  obtain ⟨τ₀, τ₁, τ₂, T₁, T₂, T₃, hη, hb⟩ := H.small
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx y hy _ rfl
  have k := abs_two_moves_sub_le H.smooth U₀ (a y) _ h1 h3 h4 h5
  rw [second_lift_eq H.smooth E w (fun i ↦ F i x) U₀, rightDers_two_add H.smooth] at k
  unfold restPot
  rw [abs_le] at h0 h2 k ⊢
  constructor <;> linarith [h0.1, h0.2, h2.1, h2.2, k.1, k.2]

end Moves

/-! ## Section 2. One cluster at a nearly critical point, in the field of a background -/

section OneCluster

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {Q : A → ℝ} {U₀ : A}
  {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
  {m : Measure X} [IsProbabilityMeasure m] {l : Measure Y} [IsProbabilityMeasure l]
  {Φ : X × Y → ℝ} {N : Set X} {M : Set Y} {a : Y → A} {E : I → A} {w : A} {F : I → X → ℝ}

/-- **(2) `selfPot`.** Half of the form of the coordinates of one cluster. -/
def selfPot (H : I → I → ℝ) (F : I → X → ℝ) (x : X) : ℝ := (∑ i, ∑ j, F i x * F j x * H i j) / 2

/-- **(2) `abs_mean_sub_response_le_of_moves`.** THE MEAN OF A FUNCTION OF ONE CLUSTER AT A NEARLY
    CRITICAL POINT IN THE FIELD OF A BACKGROUND, all other variables integrated: the response of the
    function at the linear form that the background puts on the coordinates of the cluster, minus
    the second derivative of the potential between the background and the lifted directions. -/
theorem abs_mean_sub_response_le_of_moves {g : Y → ℝ} {η : ℝ}
    (H : NearMoves Q U₀ a E w g F Φ N M η)
    (HF : ClusterFrame m l Φ N M (selfPot (hess Q U₀ E) F))
    (h0 : IntegrableOn (fun y ↦ Real.exp (-restPot Q U₀ a w g y)) M l)
    {Z : X → ℝ} {α : J → ℝ} {c : J → I → ℝ}
    (HR : Response (nearLaw m N (selfPot (hess Q U₀ E) F)) F Z α c) (hZm : Measurable Z)
    (hZ : Integrable Z (nearLaw m N (selfPot (hess Q U₀ E) F))) (hZo : ∀ x, x ∉ N → Z x = 0)
    (hf : ∀ i, Measurable (F i)) {B : ℝ} (hB : ∀ i, ∀ x ∈ N, |F i x| ≤ B) {ε τ : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8) (hε : ε ≤ 1 / 8)
    (hE : ∀ x ∈ N, |∑ i, backNum Q U₀ E w i * F i x| ≤ ε)
    (hG : Integrable (fun p : X × Y ↦ Z p.1) (jointLaw m l Φ))
    (hτ : ∫ p in (N ×ˢ M)ᶜ, |Z p.1| ∂jointLaw m l Φ ≤ τ) :
    |∫ p, Z p.1 ∂jointLaw m l Φ -
        clusterNum m l Φ (restPot Q U₀ a w g) N M (selfPot (hess Q U₀ E) F) *
          ∑ j, α j * (∑ i, backNum Q U₀ E w i * c j i) ^ 2| ≤
      (3 * ε ^ 3 + 9 * η) * ∫ x, |Z x| ∂nearLaw m N (selfPot (hess Q U₀ E) F) + τ :=
  abs_mean_sub_response_le_of_potential HF h0 HR hZm hZ hZo hf hB (backNum Q U₀ E w)
    (fun _ hx _ hy ↦ H.abs_sub_le hx hy) hη0 hη hε hE hG hτ

end OneCluster

/-! ## Section 3. The form of four clusters, and a background as legs of the value one -/

section Split

variable {K : Type*} [Fintype K]

/-- **(3) `sum_four_pairs`.** A sum over all pairs of four indices is the sum over the diagonal
    and, twice, over the six pairs. -/
theorem sum_four_pairs (g : Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, g a b =
      ∑ a, g a a + ∑ p, (g (pairFst p) (pairSnd p) + g (pairSnd p) (pairFst p)) := by
  rw [Fin.sum_univ_six]
  simp only [Fin.sum_univ_four]
  change _ = g 0 0 + g 1 1 + g 2 2 + g 3 3 + (g 0 1 + g 1 0 + (g 0 2 + g 2 0) +
    (g 0 3 + g 3 0) + (g 1 2 + g 2 1) + (g 1 3 + g 3 1) + (g 2 3 + g 3 2))
  ring

/-- **(3) `selfForm`.** Half of the quadratic form of one cluster. -/
def selfForm (H : Fin 4 × K → Fin 4 × K → ℝ) (i : Fin 4) (u : K → ℝ) : ℝ :=
  pairForm (fun k l ↦ H (i, k) (i, l)) u u / 2

/-- **(3) `crossForm`.** The bilinear form that couples two clusters: minus the mean of the two
    mixed blocks of the form. -/
def crossForm (H : Fin 4 × K → Fin 4 × K → ℝ) (a a' : Fin 4) (k l : K) : ℝ :=
  -((H (a, k) (a', l) + H (a', l) (a, k)) / 2)

/-- **(3) `half_form_eq`.** HALF OF THE FORM OF FOUR CLUSTERS IS THE SUM OF THE FORMS OF THE SINGLE
    CLUSTERS LESS THE COUPLING OF THE SIX PAIRS. -/
theorem half_form_eq (H : Fin 4 × K → Fin 4 × K → ℝ) (u : Fin 4 → K → ℝ) :
    (∑ i : Fin 4 × K, ∑ j : Fin 4 × K, u i.1 i.2 * u j.1 j.2 * H i j) / 2 =
      ∑ i, selfForm H i (u i) - pairSum (pairNum (crossForm H)) u := by
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Fin 4 → ℝ,
      g = fun a b ↦ ∑ k, ∑ l, u a k * u b l * H (a, k) (b, l) := ⟨_, rfl⟩
  have e1 : (∑ i : Fin 4 × K, ∑ j : Fin 4 × K, u i.1 i.2 * u j.1 j.2 * H i j) =
      ∑ a, ∑ b, g a b := by
    rw [Fintype.sum_prod_type, hg]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have e2 : ∀ a, g a a / 2 = selfForm H a (u a) := fun a ↦ by
    rw [hg]
    unfold selfForm pairForm
    refine congrArg (· / 2) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
    ring
  have e3 : ∀ p, (g (pairFst p) (pairSnd p) + g (pairSnd p) (pairFst p)) / 2 =
      -pairForm (pairNum (crossForm H) p) (u (pairFst p)) (u (pairSnd p)) := fun p ↦ by
    have c : g (pairSnd p) (pairFst p) =
        ∑ k, ∑ l, u (pairSnd p) l * u (pairFst p) k * H (pairSnd p, l) (pairFst p, k) := by
      rw [hg]
      exact Finset.sum_comm
    rw [c, hg]
    unfold pairForm pairNum crossForm
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e1, sum_four_pairs, add_div, Finset.sum_div, Finset.sum_div]
  simp only [e2, e3, Finset.sum_neg_distrib]
  exact (sub_eq_add_neg _ _).symm

/-- **(3) `carries`.** The two pairs that carry the linear forms of the four clusters. -/
def carries (i j : Fin 4) : Prop := (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)

instance (i j : Fin 4) : Decidable (carries i j) := by
  unfold carries
  infer_instance

variable {X : Fin 4 → Type*}

/-- **(3) `backLeg`.** The legs of a cluster with one leg of the value one. -/
def backLeg (f : ∀ i, K → X i → ℝ) (i : Fin 4) : Option K → X i → ℝ
  | none => fun _ ↦ 1
  | some k => f i k

/-- **(3) `backForm`.** The forms of the pairs with a linear form `h i` of every cluster: the linear
    forms stand against the leg of the value one in the pairs `(0, 1)` and `(2, 3)`. -/
def backForm (β : Fin 4 → Fin 4 → K → K → ℝ) (h : Fin 4 → K → ℝ) (i j : Fin 4) :
    Option K → Option K → ℝ
  | some k, some l => β i j k l
  | some k, none => if carries i j then h i k else 0
  | none, some l => if carries i j then h j l else 0
  | none, none => 0

/-- **(3) `backCur`.** The currents of a response do not see the leg of the value one. -/
def backCur {I : Type*} (c : I → K → ℝ) (j : I) : Option K → ℝ
  | none => 0
  | some k => c j k

omit [Fintype K] in
theorem backLeg_none (f : ∀ i, K → X i → ℝ) (i : Fin 4) (y : X i) : backLeg f i none y = 1 := rfl

omit [Fintype K] in
theorem backLeg_some (f : ∀ i, K → X i → ℝ) (i : Fin 4) (k : K) (y : X i) :
    backLeg f i (some k) y = f i k y := rfl

theorem pairForm_back (β : Fin 4 → Fin 4 → K → K → ℝ) (h : Fin 4 → K → ℝ)
    (f : ∀ i, K → X i → ℝ) (i j : Fin 4) (y : X i) (z : X j) :
    pairForm (backForm β h i j) (fun k ↦ backLeg f i k y) (fun k ↦ backLeg f j k z) =
      pairForm (β i j) (fun k ↦ f i k y) (fun k ↦ f j k z) +
        if carries i j then ∑ k, h i k * f i k y + ∑ k, h j k * f j k z else 0 := by
  unfold pairForm
  simp only [Fintype.sum_option, backLeg_none, backLeg_some, backForm, mul_one, zero_add]
  rw [Finset.sum_add_distrib]
  split_ifs with hc
  · ring
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]

/-- **(3) `pairSum_back`.** The coupling with the leg of the value one is the coupling of the pairs
    plus the linear forms of the four clusters. -/
theorem pairSum_back (β : Fin 4 → Fin 4 → K → K → ℝ) (h : Fin 4 → K → ℝ)
    (f : ∀ i, K → X i → ℝ) (x : ∀ i, X i) :
    pairSum (pairNum (backForm β h)) (fun i k ↦ backLeg f i k (x i)) =
      pairSum (pairNum β) (fun i k ↦ f i k (x i)) + ∑ i, ∑ k, h i k * f i k (x i) := by
  have e : ∀ p : Fin 6, pairForm (pairNum (backForm β h) p)
      (fun k ↦ backLeg f (pairFst p) k (x (pairFst p)))
      (fun k ↦ backLeg f (pairSnd p) k (x (pairSnd p))) =
        pairForm (pairNum β p) (fun k ↦ f (pairFst p) k (x (pairFst p)))
          (fun k ↦ f (pairSnd p) k (x (pairSnd p))) +
        if carries (pairFst p) (pairSnd p) then ∑ k, h (pairFst p) k * f (pairFst p) k
          (x (pairFst p)) + ∑ k, h (pairSnd p) k * f (pairSnd p) k (x (pairSnd p)) else 0 :=
    fun p ↦ pairForm_back β h f (pairFst p) (pairSnd p) _ _
  unfold pairSum
  rw [Finset.sum_congr rfl fun p _ ↦ e p, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Fin.sum_univ_six, Fin.sum_univ_four,
    ite_eq_left (show carries (pairFst 0) (pairSnd 0) by decide),
    ite_eq_right (show ¬carries (pairFst 1) (pairSnd 1) by decide),
    ite_eq_right (show ¬carries (pairFst 2) (pairSnd 2) by decide),
    ite_eq_right (show ¬carries (pairFst 3) (pairSnd 3) by decide),
    ite_eq_right (show ¬carries (pairFst 4) (pairSnd 4) by decide),
    ite_eq_left (show carries (pairFst 5) (pairSnd 5) by decide)]
  change (∑ k, h 0 k * f 0 k (x 0) + ∑ k, h 1 k * f 1 k (x 1)) + 0 + 0 + 0 + 0 +
    (∑ k, h 2 k * f 2 k (x 2) + ∑ k, h 3 k * f 3 k (x 3)) = _
  ring

theorem pairEntry_back {I : Type*} (β : Fin 4 → Fin 4 → K → K → ℝ) (h : Fin 4 → K → ℝ)
    (c : Fin 4 → I → K → ℝ) (p : Fin 6) (j l : I) :
    pairEntry (pairNum (backForm β h)) (fun i ↦ backCur (c i)) p j l =
      pairEntry (pairNum β) c p j l := by
  unfold pairEntry pairForm pairNum
  simp only [Fintype.sum_option, backCur, backForm, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add]

omit [Fintype K] in
/-- **(3) `response_back`.** A function that sees neither the number one nor single legs has the
    same response with the leg of the value one. -/
theorem response_back {I : Type*} [Fintype I] {i : Fin 4} [MeasurableSpace (X i)]
    {ν : Measure (X i)}
    {f : ∀ i, K → X i → ℝ} {Z : X i → ℝ} {α : I → ℝ} {c : I → K → ℝ}
    (H : Response ν (f i) Z α c) : Response ν (backLeg f i) Z α (backCur c) where
  zero := H.zero
  one k := by
    cases k with
    | none => simpa only [backLeg_none, mul_one] using H.zero
    | some k => exact H.one k
  two k l := by
    cases k with
    | none =>
      have e : 2 * ∑ j, α j * (backCur c j none * backCur c j l) = 0 := by
        simp only [backCur, zero_mul, mul_zero, Finset.sum_const_zero]
      rw [e]
      cases l with
      | none => simpa only [backLeg_none, mul_one] using H.zero
      | some l => simpa only [backLeg_none, backLeg_some, one_mul] using H.one l
    | some k =>
      cases l with
      | none =>
        have e : 2 * ∑ j, α j * (backCur c j (some k) * backCur c j none) = 0 := by
          simp only [backCur, mul_zero, Finset.sum_const_zero]
        rw [e]
        simpa only [backLeg_none, backLeg_some, mul_one] using H.one k
      | some l => exact H.two k l

end Split

/-! ## Section 4. Four clusters at a nearly critical point, in the field of a background -/

section Four

variable {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)] {Y : Type*} [MeasurableSpace Y]
  {m : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (m i)] {l : Measure Y}
  [IsProbabilityMeasure l] {Φ : (∀ i, X i) × Y → ℝ} {N : ∀ i, Set (X i)} {M : Set Y}
  {K : Type*} [Fintype K] {f : ∀ i, K → X i → ℝ} {ε η σ B : ℝ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {Q : A → ℝ} {U₀ : A}
  {a : Y → A} {E : Fin 4 × K → A} {w : A}

/-- **(4) `clusterLaw_of_moves`.** THE LAW OF FOUR CLUSTERS AT A NEARLY CRITICAL POINT OF THEIR
    POTENTIAL, IN THE FIELD OF A BACKGROUND, all other variables integrated: relative to the laws of
    the single clusters the exponential of the six pair forms of the legs and of the linear forms of
    the background, the forms being minus the second derivative of the potential at the point
    between two lifted fields. -/
theorem clusterLaw_of_moves {g : Y → ℝ}
    (H : NearMoves Q U₀ a E w g (fun (i : Fin 4 × K) (x : ∀ i, X i) ↦ f i.1 i.2 (x i.1)) Φ
      (Set.univ.pi N) M η)
    (HF : ManyFrame m l Φ N M fun i y ↦ selfForm (hess Q U₀ E) i fun k ↦ f i k y)
    (h0 : IntegrableOn (fun y ↦ Real.exp (-restPot Q U₀ a w g y)) M l)
    (hf : ∀ i k, Measurable (f i k)) (hB1 : 1 ≤ B) (hB : ∀ i k, ∀ y ∈ N i, |f i k y| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hη : 0 ≤ η) (hr : 9 * η + σ ≤ 1 / 2)
    (hE : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) →
      |pairSum (pairNum (crossForm (hess Q U₀ E))) (fun i k ↦ f i k (x i)) +
        ∑ i, ∑ k, backNum Q U₀ E w (i, k) * f i k (x i)| ≤ ε)
    (hσ : (jointLaw (Measure.pi m) l Φ).real ((Set.univ.pi N) ×ˢ M)ᶜ ≤ σ) :
    ClusterLaw (fun i ↦ nearLaw (m i) (N i) fun y ↦ selfForm (hess Q U₀ E) i fun k ↦ f i k y) N
      (pairLeg (backLeg f)
        (pairNum (backForm (crossForm (hess Q U₀ E)) fun i k ↦ backNum Q U₀ E w (i, k)))) pairEnds
      (clusterDensity (Measure.pi m) l Φ (Set.univ.pi N) M
        fun x ↦ ∑ i, selfForm (hess Q U₀ E) i fun k ↦ f i k (x i))
      (clusterNum (Measure.pi m) l Φ (restPot Q U₀ a w g) (Set.univ.pi N) M
        fun x ↦ ∑ i, selfForm (hess Q U₀ E) i fun k ↦ f i k (x i)) ε (3 * η) σ := by
  refine clusterLaw_of_potential HF h0 (fun i k ↦ ?_) (B := B) (fun i k y hy ↦ ?_) hε hε1 hη hr
    (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_) hσ
  · cases k with
    | none => exact measurable_const
    | some k => exact hf i k
  · cases k with
    | none => exact (le_of_eq abs_one).trans hB1
    | some k => exact hB i k y hy
  · rw [pairSum_back]
    exact hE x hx
  · have k := H.abs_sub_le (fun i _ ↦ hx i) hy
    rw [half_form_eq (hess Q U₀ E) fun i k ↦ f i k (x i), Fintype.sum_prod_type] at k
    rw [pairSum_back]
    refine le_trans (le_of_eq (congrArg abs ?_)) k
    ring

end Four

/-! ## Section 5. The numbers of four functions, free of the background, and their mixtures -/

section Values

variable {I K : Type*} [Fintype I] [Fintype K] {β : Fin 4 → Fin 4 → K → K → ℝ} {α : Fin 4 → I → ℝ}
  {c : Fin 4 → I → K → ℝ} {ε ρ : ℝ}

/-- **(5) `pairValue`.** The covariance of the two functions of a pair at the lowest order. -/
def pairValue (β : Fin 4 → Fin 4 → K → K → ℝ) (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ)
    (p : Fin 6) : ℝ :=
  curSum (α (pairFst p)) fun j ↦ curSum (α (pairSnd p)) fun l ↦
    2 * pairEntry (pairNum β) c p j l ^ 2

/-- **(5) `fourValue`.** The fourth cumulant of the four functions at the lowest order. -/
def fourValue (β : Fin 4 → Fin 4 → K → K → ℝ) (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ) : ℝ :=
  fourSum α fun j₀ j₁ j₂ j₃ ↦ 16 * pairCycles (pairEntry (pairNum β) c) j₀ j₁ j₂ j₃

/-- **(5) `NearValues`.** THE MEANS OF THE PRODUCTS OF FOUR FUNCTIONS NEAR THEIR LOWEST ORDERS: the
    means of one function and of three are small, those of two are the covariances of the pairs, and
    that of four is the fourth cumulant and the three products of pairs. -/
structure NearValues (β : Fin 4 → Fin 4 → K → K → ℝ) (α : Fin 4 → I → ℝ) (c : Fin 4 → I → K → ℝ)
    (ε ρ : ℝ) (m : Finset (Fin 4) → ℝ) : Prop where
  /-- one function -/
  one : ∀ i, |m {i}| ≤ 6 * ε ^ 2 + ρ
  /-- two functions -/
  pair : ∀ p, |m {pairFst p, pairSnd p} - pairValue β α c p| ≤ 8 * ε ^ 3 + 2 * ρ
  /-- the size of the mean of two -/
  pair_le : ∀ p, |m {pairFst p, pairSnd p}| ≤ 6 * ε ^ 2 + ρ
  /-- three functions -/
  three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → |m {i, j, k}| ≤ 6 * ε ^ 3 + ρ
  /-- four functions -/
  four : |m {0, 1, 2, 3} - (fourValue β α c + pairValue β α c 0 * pairValue β α c 5 +
    pairValue β α c 1 * pairValue β α c 4 + pairValue β α c 2 * pairValue β α c 3)| ≤
      8 * ε ^ 5 + 2 * ρ
  /-- the size of the covariances -/
  pair_size : ∀ p, |pairValue β α c p| ≤ ε ^ 2
  /-- the size of the number of four -/
  four_size : |fourValue β α c + pairValue β α c 0 * pairValue β α c 5 +
    pairValue β α c 1 * pairValue β α c 4 + pairValue β α c 2 * pairValue β α c 3| ≤ ε ^ 4

/-- **(5) `nearValues_of_law`.** Under a law of four weakly coupled clusters in the field of a
    background the means of four functions with responses are near their lowest orders, AND THESE DO
    NOT READ THE BACKGROUND. -/
theorem nearValues_of_law {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)]
    {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)] {N : ∀ i, Set (X i)}
    {f : ∀ i, K → X i → ℝ} {h : Fin 4 → K → ℝ} {w : (∀ i, X i) → ℝ} {c₀ η σ : ℝ}
    (H : ClusterLaw ν N (pairLeg (backLeg f) (pairNum (backForm β h))) pairEnds w c₀ ε η σ)
    {Z : ∀ i, X i → ℝ} (hZm : ∀ i, Measurable (Z i)) (hZi : ∀ i, Integrable (Z i) (ν i))
    (hZo : ∀ i y, y ∉ N i → Z i y = 0) (hZ1 : ∀ i, ∫ y, |Z i y| ∂ν i ≤ 1)
    (HR : ∀ i, Response (ν i) (f i) (Z i) (α i) (c i)) {m : Finset (Fin 4) → ℝ}
    (hm : ∀ S : Finset (Fin 4), S.Nonempty →
      |m S - ∫ x, (∏ i ∈ S, Z i (x i)) * w x ∂Measure.pi ν| ≤ σ) :
    NearValues β α c ε (3 * η + σ) m := by
  have HR' : ∀ i, Response (ν i) (backLeg f i) (Z i) (α i) (backCur (c i)) := fun i ↦
    response_back (HR i)
  have HZ : ∀ i, NearFun (ν i) (N i)
      (fun τ ↦ pairLeg (backLeg f) (pairNum (backForm β h)) τ i) (fun τ ↦ pairEnds τ i) 2 (Z i) :=
    fun i ↦ nearFun_of_response (α := α) (c := fun i ↦ backCur (c i)) (hZm i) (hZi i) (hZo i)
      (hZ1 i) (HR' i) _
  have hnum := abs_number_sub_one_le H.legs H.tilt H.mass H.eps_nonneg H.eps_le H.eta_nonneg
    H.rest_le
  have hε := H.eps_nonneg
  have hε1 : ε ≤ 1 := H.eps_le.trans (by norm_num)
  have hσ : 0 ≤ σ := (abs_nonneg _).trans H.mass
  have hρ : 0 ≤ 3 * η + σ := add_nonneg (mul_nonneg (by norm_num) H.eta_nonneg) hσ
  -- a number of the order `K` against the mean, the factor in front replaced by one
  have swap : ∀ {r o : ℝ} {K : ℕ}, |r - c₀ * o| ≤ 4 * ε ^ (K + 1) + (3 * η + σ) → |o| ≤ ε ^ K →
      |r - o| ≤ 8 * ε ^ (K + 1) + 2 * (3 * η + σ) := fun {r o K} h1 h2 ↦ by
    have h3 : |(c₀ - 1) * o| ≤ (4 * ε + (3 * η + σ)) * ε ^ K := by
      rw [abs_mul]
      exact mul_le_mul hnum.2 h2 (abs_nonneg _) (by positivity)
    have h4 : (3 * η + σ) * ε ^ K ≤ 3 * η + σ := mul_le_of_le_one_right hρ (pow_le_one₀ hε hε1)
    have h5 : r - o = (r - c₀ * o) + (c₀ - 1) * o := by ring
    rw [h5]
    refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
    rw [add_mul, pow_succ]
    nlinarith
  have ov : ∀ p, orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h)))
      {pairFst p, pairSnd p} Z 2 = pairValue β α c p := fun p ↦ by
    rw [orderTerm_pair H.legs HZ HR' p]
    unfold pairValue
    simp only [pairEntry_back]
  have o4 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {0, 1, 2, 3} Z 4 =
      fourValue β α c + pairValue β α c 0 * pairValue β α c 5 +
        pairValue β α c 1 * pairValue β α c 4 + pairValue β α c 2 * pairValue β α c 3 := by
    have k := orderTerm_four_sub_pairs H.legs HZ HR'
    have e : (pairEntry (pairNum (backForm β h)) fun i ↦ backCur (c i)) =
        pairEntry (pairNum β) c := by
      funext p j l
      exact pairEntry_back β h c p j l
    rw [e] at k
    have k0 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {0, 1} Z 2 =
      pairValue β α c 0 := ov 0
    have k1 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {0, 2} Z 2 =
      pairValue β α c 1 := ov 1
    have k2 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {0, 3} Z 2 =
      pairValue β α c 2 := ov 2
    have k3 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {1, 2} Z 2 =
      pairValue β α c 3 := ov 3
    have k4 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {1, 3} Z 2 =
      pairValue β α c 4 := ov 4
    have k5 : orderTerm ν N (pairLeg (backLeg f) (pairNum (backForm β h))) {2, 3} Z 2 =
      pairValue β α c 5 := ov 5
    rw [k0, k1, k2, k3, k4, k5] at k
    unfold fourValue
    linarith
  have two : ∀ p, |m {pairFst p, pairSnd p} - c₀ * pairValue β α c p| ≤
      4 * ε ^ (2 + 1) + (3 * η + σ) ∧
        |m {pairFst p, pairSnd p}| ≤ 6 * ε ^ 2 + (3 * η + σ) := fun p ↦ by
    have k := H.abs_mean_sub_le (S := {pairFst p, pairSnd p}) (K := 2) (fun j _ ↦ HZ j)
      (H.lowOrder (Finset.card_pair (pairFst_ne_pairSnd p)))
      (hm {pairFst p, pairSnd p} (Finset.insert_nonempty (pairFst p) {pairSnd p}))
    rwa [ov p] at k
  have psize : ∀ p, |pairValue β α c p| ≤ ε ^ 2 := fun p ↦ by
    rw [← ov p]
    exact abs_orderTerm_le H.legs (fun j _ ↦ HZ j) hε
  have fsize : |fourValue β α c + pairValue β α c 0 * pairValue β α c 5 +
      pairValue β α c 1 * pairValue β α c 4 + pairValue β α c 2 * pairValue β α c 3| ≤ ε ^ 4 := by
    rw [← o4]
    exact abs_orderTerm_le H.legs (fun j _ ↦ HZ j) hε
  refine ⟨fun i ↦ ?_, fun p ↦ swap (two p).1 (psize p), fun p ↦ (two p).2,
    fun i j k hij hik hjk ↦ ?_, ?_, psize, fsize⟩
  · exact (H.abs_mean_sub_le (S := {i}) (K := 2) (fun j _ ↦ HZ j) (lowOrder_of_one H.one_end
      (Finset.mem_singleton_self i) le_rfl) (hm {i} (Finset.singleton_nonempty i))).2
  · exact (H.abs_mean_sub_le (S := {i, j, k}) (K := 3) (fun j _ ↦ HZ j)
      (H.lowOrder (Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩))
      (hm {i, j, k} (Finset.insert_nonempty i {j, k}))).2
  · have k := (H.abs_mean_sub_le (S := {0, 1, 2, 3}) (K := 4) (fun j _ ↦ HZ j)
      (H.lowOrder (by decide)) (hm {0, 1, 2, 3} (Finset.insert_nonempty 0 {1, 2, 3}))).1
    rw [o4] at k
    exact swap k fsize

end Values

/-! ## Section 6. The mixture over the coarse fields, the covariance and the fourth cumulant -/

section Mixture

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ] {G : Set V}

/-- **(6) `abs_mixture_sub_le`.** The mean of a function that is within `e` of a number on a good
    set: the rest of the law carries at most the mean of the modulus there and the number itself. -/
theorem abs_mixture_sub_le {g : V → ℝ} (hg : Integrable g μ) (hG : MeasurableSet G)
    {o e τ τ' : ℝ} (he : 0 ≤ e) (h : ∀ v ∈ G, |g v - o| ≤ e)
    (hτ : ∫ v in Gᶜ, |g v| ∂μ ≤ τ) (hτ' : μ.real Gᶜ * |o| ≤ τ') :
    |∫ v, g v ∂μ - o| ≤ e + τ + τ' := by
  have i0 : Integrable (fun v ↦ g v - o) μ := hg.sub (integrable_const o)
  have e1 : ∫ v, g v ∂μ - o = ∫ v in G, (g v - o) ∂μ + ∫ v in Gᶜ, (g v - o) ∂μ := by
    rw [integral_add_compl hG i0, integral_sub hg (integrable_const o), integral_const,
      probReal_univ, one_smul]
  have h1 : |∫ v in G, (g v - o) ∂μ| ≤ e := by
    have k : ∫ v in G, |g v - o| ∂μ ≤ ∫ _ in G, e ∂μ :=
      setIntegral_mono_on i0.abs.integrableOn (integrable_const e).integrableOn hG h
    rw [setIntegral_const, smul_eq_mul] at k
    exact abs_integral_le_integral_abs.trans (k.trans (mul_le_of_le_one_left he measureReal_le_one))
  have h2 : |∫ v in Gᶜ, (g v - o) ∂μ| ≤ τ + τ' := by
    have k : ∫ v in Gᶜ, |g v - o| ∂μ ≤ ∫ v in Gᶜ, (|g v| + |o|) ∂μ :=
      integral_mono i0.abs.integrableOn (hg.abs.add (integrable_const |o|)).integrableOn
        fun v ↦ abs_sub (g v) o
    have k2 : ∫ v in Gᶜ, (|g v| + |o|) ∂μ = ∫ v in Gᶜ, |g v| ∂μ + μ.real Gᶜ * |o| := by
      rw [integral_add hg.abs.integrableOn (integrable_const |o|).integrableOn, setIntegral_const,
        smul_eq_mul]
    rw [k2] at k
    exact abs_integral_le_integral_abs.trans (k.trans (add_le_add hτ hτ'))
  rw [e1]
  exact (abs_add_le _ _).trans (by linarith)

variable {I K : Type*} [Fintype I] [Fintype K] {β : Fin 4 → Fin 4 → K → K → ℝ} {α : Fin 4 → I → ℝ}
  {c : Fin 4 → I → K → ℝ} {ε ρ : ℝ}

/-- **(6) `NearValues.mixture`.** MEANS NEAR THEIR LOWEST ORDERS STAY SO UNDER A MIXTURE: the lowest
    orders are numbers free of the coarse field, so the mean over the coarse fields keeps them. -/
theorem NearValues.mixture {m : V → Finset (Fin 4) → ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hG : MeasurableSet G) (H : ∀ v ∈ G, NearValues β α c ε ρ (m v))
    (hi : ∀ S : Finset (Fin 4), S.Nonempty → Integrable (fun v ↦ m v S) μ) {τ : ℝ}
    (hτ : ∀ S : Finset (Fin 4), S.Nonempty → ∫ v in Gᶜ, |m v S| ∂μ ≤ τ) (hτ' : μ.real Gᶜ ≤ τ)
    (hτ1 : τ < 1) : NearValues β α c ε (ρ + τ) fun S ↦ ∫ v, m v S ∂μ := by
  have hτ0 : 0 ≤ τ := measureReal_nonneg.trans hτ'
  have hne : G.Nonempty := by
    by_contra hG0
    rw [Set.not_nonempty_iff_eq_empty] at hG0
    rw [hG0, Set.compl_empty, probReal_univ] at hτ'
    linarith
  obtain ⟨v₀, hv₀⟩ := hne
  -- the size of a mean
  have size : ∀ {S : Finset (Fin 4)} {e : ℝ}, S.Nonempty → 0 ≤ e →
      (∀ v ∈ G, |m v S| ≤ e + ρ) → |∫ v, m v S ∂μ| ≤ e + (ρ + τ) := fun {S e} hS he h ↦ by
    have k := abs_mixture_sub_le (hi S hS) hG (o := 0) (τ' := 0) (add_nonneg he hρ)
      (fun v hv ↦ by simpa only [sub_zero] using h v hv) (hτ S hS)
      (by rw [abs_zero, mul_zero])
    rw [sub_zero] at k
    linarith
  -- a mean against a number
  have near : ∀ {S : Finset (Fin 4)} {o e : ℝ}, S.Nonempty → 0 ≤ e → |o| ≤ 1 →
      (∀ v ∈ G, |m v S - o| ≤ e + 2 * ρ) → |∫ v, m v S ∂μ - o| ≤ e + 2 * (ρ + τ) :=
    fun {S o e} hS he ho h ↦ by
      have k := abs_mixture_sub_le (hi S hS) hG (τ' := τ) (add_nonneg he (by positivity)) h
        (hτ S hS) ((mul_le_of_le_one_right measureReal_nonneg ho).trans hτ')
      linarith
  have H₀ := H v₀ hv₀
  refine ⟨fun i ↦ size (Finset.singleton_nonempty i) (by positivity) fun v hv ↦ (H v hv).one i,
    fun p ↦ near (Finset.insert_nonempty _ _) (by positivity)
      ((H₀.pair_size p).trans (pow_le_one₀ hε hε1)) fun v hv ↦ (H v hv).pair p,
    fun p ↦ size (Finset.insert_nonempty _ _) (by positivity) fun v hv ↦ (H v hv).pair_le p,
    fun i j k hij hik hjk ↦ size (Finset.insert_nonempty _ _) (by positivity) fun v hv ↦
      (H v hv).three i j k hij hik hjk,
    near (Finset.insert_nonempty _ _) (by positivity)
      (H₀.four_size.trans (pow_le_one₀ hε hε1)) fun v hv ↦ (H v hv).four,
    H₀.pair_size, H₀.four_size⟩

theorem pair_injective : ∀ p q : Fin 6,
    ({pairFst p, pairSnd p} : Finset (Fin 4)) = {pairFst q, pairSnd q} → p = q := by
  decide

theorem exists_pair_eq : ∀ i j : Fin 4, i ≠ j →
    ∃ p : Fin 6, ({i, j} : Finset (Fin 4)) = {pairFst p, pairSnd p} := by
  decide

/-- **(6) `NearValues.abs_cov_sub_le`.** THE COVARIANCE OF TWO FUNCTIONS is twice the weighted sum
    of the squares of the numbers of their currents. -/
theorem NearValues.abs_cov_sub_le {m : Finset (Fin 4) → ℝ} (H : NearValues β α c ε ρ m)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (p : Fin 6) :
    |m {pairFst p, pairSnd p} - m {pairFst p} * m {pairSnd p} -
        ∑ i ∈ clusterSet I (pairFst p), α (pairFst p) i.2 * ∑ j ∈ clusterSet I (pairSnd p),
          α (pairSnd p) j.2 * (2 * currentNum β c i j ^ 2)| ≤ 50 * (ε ^ 3 + ρ) := by
  have h2 : ∑ i ∈ clusterSet I (pairFst p), α (pairFst p) i.2 *
      ∑ j ∈ clusterSet I (pairSnd p), α (pairSnd p) j.2 * (2 * currentNum β c i j ^ 2) =
        pairValue β α c p := by
    refine (sum_clusterSet (pairFst p) (α (pairFst p)) _).trans (curSum_congr fun j₀ ↦ ?_)
    exact sum_clusterSet (pairSnd p) (α (pairSnd p)) fun l ↦
      2 * currentNum β c (pairFst p, j₀) l ^ 2
  have h3 := abs_mul_le_of_abs_le (H.one (pairFst p)) (H.one (pairSnd p))
  have h4 : (6 * ε ^ 2 + ρ) * (6 * ε ^ 2 + ρ) ≤ 5 * ε ^ 3 + 2 * ρ := by
    have a1 : ε ^ 2 * ε ^ 2 ≤ 1 / 8 * ε ^ 3 := by
      rw [show ε ^ 2 * ε ^ 2 = ε * ε ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hε1 (pow_nonneg hε 3)
    have a2 : ε ^ 2 ≤ 1 / 64 := by nlinarith
    have a3 : ε ^ 2 * ρ ≤ 1 / 64 * ρ := mul_le_mul_of_nonneg_right a2 hρ
    have a4 : ρ * ρ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right hρ1 hρ
    nlinarith
  rw [h2, sub_right_comm]
  refine (abs_sub _ _).trans ((add_le_add (H.pair p) h3).trans ?_)
  linarith [pow_nonneg hε 3]

/-- **(6) `NearValues.abs_cumFour_sub_le`.** THE FOURTH CUMULANT OF FOUR FUNCTIONS is sixteen times
    the weighted sum of the three cycles through the numbers of their currents. -/
theorem NearValues.abs_cumFour_sub_le {m : Finset (Fin 4) → ℝ} (H : NearValues β α c ε ρ m)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) :
    |rawCumFour m - ∑ i ∈ clusterSet I 0, α 0 i.2 * ∑ j ∈ clusterSet I 1, α 1 j.2 *
        ∑ k ∈ clusterSet I 2, α 2 k.2 * ∑ l ∈ clusterSet I 3, α 3 l.2 *
          (16 * threeCycles (currentNum β c) i j k l)| ≤ 352000 * (ε ^ 5 + ρ) := by
  obtain ⟨o₂, ho₂⟩ : ∃ o₂ : Finset (Fin 4) → ℝ, o₂ = fun S ↦
    ∑ p, if S = {pairFst p, pairSnd p} then pairValue β α c p else 0 := ⟨_, rfl⟩
  have ov : ∀ p, o₂ {pairFst p, pairSnd p} = pairValue β α c p := fun p ↦ by
    rw [ho₂]
    exact (Finset.sum_eq_single p
      (fun q _ hq ↦ ite_eq_right fun h ↦ hq (pair_injective p q h).symm)
      fun h ↦ absurd (Finset.mem_univ p) h).trans (ite_eq_left rfl)
  have p2 : ∀ n : ℕ, 0 ≤ ε ^ n := fun n ↦ pow_nonneg hε n
  have t2 : (2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
  have t3 : (2 * ε) ^ 3 = 8 * ε ^ 3 := by ring
  have t4 : (2 * ε) ^ 4 = 16 * ε ^ 4 := by ring
  have t5 : (2 * ε) ^ 5 = 32 * ε ^ 5 := by ring
  have k := abs_rawCumFour_sub_le (ε := 2 * ε) (ρ := 2 * ρ) (by positivity) (by linarith)
    (by positivity) (by linarith) (m := m) (o₂ := o₂) (c := 1)
    (o₄ := fourValue β α c + pairValue β α c 0 * pairValue β α c 5 +
      pairValue β α c 1 * pairValue β α c 4 + pairValue β α c 2 * pairValue β α c 3)
    (by norm_num) (by rw [sub_self, abs_zero]; positivity)
    (fun i ↦ (H.one i).trans (by rw [t2]; linarith [p2 2]))
    (fun i j hij ↦ by
      obtain ⟨p, hp⟩ := exists_pair_eq i j hij
      rw [hp, t2]
      exact (H.pair_le p).trans (by linarith [p2 2]))
    (fun i j hij ↦ by
      obtain ⟨p, hp⟩ := exists_pair_eq i j hij
      rw [hp, ov, one_mul, t3]
      exact (H.pair p).trans (by linarith [p2 3]))
    (fun i j hij ↦ by
      obtain ⟨p, hp⟩ := exists_pair_eq i j hij
      rw [hp, ov, t2]
      exact (H.pair_size p).trans (by linarith [p2 2]))
    (fun i j n hij hin hjn ↦ (H.three i j n hij hin hjn).trans (by rw [t3]; linarith [p2 3]))
    (by
      rw [one_mul, t5]
      exact H.four.trans (by linarith [p2 5]))
    (H.four_size.trans (by rw [t4]; linarith [p2 4]))
  have o0 : o₂ {0, 1} = pairValue β α c 0 := ov 0
  have o1 : o₂ {0, 2} = pairValue β α c 1 := ov 1
  have o2 : o₂ {0, 3} = pairValue β α c 2 := ov 2
  have o3 : o₂ {1, 2} = pairValue β α c 3 := ov 3
  have o4 : o₂ {1, 3} = pairValue β α c 4 := ov 4
  have o5 : o₂ {2, 3} = pairValue β α c 5 := ov 5
  rw [o0, o1, o2, o3, o4, o5, t5] at k
  rw [sum_cycles_eq]
  change |rawCumFour m - fourValue β α c| ≤ _
  refine le_trans (le_of_eq (congrArg abs ?_)) (k.trans ?_)
  · ring
  · linarith [p2 5]

end Mixture

end

end Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D
