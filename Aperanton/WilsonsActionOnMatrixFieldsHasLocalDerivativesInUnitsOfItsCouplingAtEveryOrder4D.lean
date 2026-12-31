/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
import Aperanton.OneLoopBackgroundDetShift4D
/-!
# Wilson's action on matrix fields has local derivatives in units of its coupling at every order

Namespace
`Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linDer`, `rightDer`, `rightDers`, `gaugeExp`, `GaugeInvariantOn` (root 2684); `GaugeFun`,
`atLink`, `BoundTwo`, `BoundThree`, `BoundFour` (root 2688), the letters in which the third and the
fourth derivative of a gauge-invariant function are bounded; `linPlaqCurl`
(`OneLoopBackgroundDetShift4D`), the curl of a link field; `wilsonAction4D`,
`plaquetteHolonomy4D` (`LatticeGaugeModel4D`).

## What it proves

1. WORDS OF A FIELD. `FieldLetter`: a variable `U e`, the star of a variable, a fixed element;
   `fieldWordVal U w` the product of a word `w`; `wordDers X w` the list of the words of the
   derivative along the right move `U ↦ U + s U X`. `rightDers_wordFun`: THE ITERATED DERIVATIVE of
   `φ (word)` along any list of right moves is the sum of the words with the directions put at the
   variables, in all ways.
2. `abs_rightDers_wordFun_le`: AT EVERY ORDER and at every field whose values and their stars do not
   raise a norm from the left (`ContractiveField`),

       |D^k (φ ∘ w)(U)(X₁, …, X_k)| ≤ ‖φ‖ ‖1‖ (∏_i wordCount X_i w) · (norms of the fixed letters),

   `wordCount X w` the sum of the norms of `X` over the variables of `w`. `rightDers_wordsFun`,
   `abs_rightDers_wordsFun_le`: the same for finite sums of words with coefficients.
3. `sum_plaqCount_le`: a link is a side of plaquettes at most 24 times, counted with the place of
   the side.
4. `wilsonFieldPotential β φ`: `-β ∑_p φ (U₁ U₂ U₃* U₄*)` on the fields with values in a normed
   algebra with a star. `bounds_wilsonFieldPotential`: ITS LOCAL BOUNDS OF THE ORDERS TWO, THREE AND
   FOUR at every link and at every contractive field are `|β| C_k` with
   `C_k = 24 ‖φ‖ ‖1‖ (4/w₀)^(k-1)` times the product weights `w`, `w ⊗ w`, `w ⊗ w ⊗ w`, for every
   weight that is at least `w₀` on the sides of a plaquette.
5. `wilsonFieldPotential_gaugeExp`, `gaugeFun_wilsonFieldPotential`: for `φ` with the property of a
   trace it is a gauge function of the link fields in the sense of root 2688, for every space of
   skew directions closed under brackets.
6. `rightDers_two_wilson_one`: THE SECOND DERIVATIVE AT THE UNIT FIELD is
   `-β ∑_p φ (curl Y (p)²)`.
7. `wilsonFieldPotential_group`: at the fields `ρ ∘ U` of a group with `ρ (g⁻¹) = (ρ g)*` it is
   minus Wilson's action of the plaquette function `φ ∘ ρ` at the coupling `β`.

## The row

Root 1211 holds the words of the lattice (a transport, a stapled path, a plaquette), Wilson's
action, the action of a coarse link and the logarithm of its normalisation as functions of ONE real
variable along a one-parameter right move on the group, with TWO derivatives and their bounds;
root 1207 reads the second variation of a step in them. Here the potential is a function on ALL
matrix fields, as root 2688 asks, the derivatives are along lists of different directions at EVERY
order with one count of the variables of a word, and the bounds are in the form of the three local
bounds with product weights.

## The constants at the values the hypotheses force

For `φ = Re tr / d` on `d × d` unitary matrices with the operator norm `‖φ‖ = 1`, `‖1‖ = 1`; with
`w = exp (-θ |z|)` the sides of a plaquette are at most two steps apart, `w₀ = exp (-2 θ)`, and
`C₂ = 96 e^(2θ)`, `C₃ = 384 e^(4θ)`, `C₄ = 1536 e^(6θ)`. AGAINST THE QUANTITY THEY STAND BESIDE:
the second derivative at the unit field is `β` times the square sum of the curl, whose norm on
the link fields is 16 for this `φ`; the three constants hold no size of the lattice and no
coupling.

## The controls

`β = 0`: the potential and the bounds are zero. A word of fixed letters alone: every derivative of
the order one or more is zero, and so is `wordCount`. A direction that is a gradient of a site
function with commuting values: the curl is zero and so is 6. At `U = 1`, `Y = 0` both sides of 6
are zero.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, the text
(S4): the class of the weights of the levels asks for a gauge function on the matrix fields with
local bounds of the orders two to four in units of its stiffness; Wilson's weight is the first
member of the class, at the stiffness `β`, with the curl form at the unit field. The calculus of
words at every order serves the exponent of the block kernel, which is a sum of words of the field
of the level and of the coarser field. For the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845; parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`FieldLetter`; `fieldLetterVal`; `fieldWordVal`; `wordDers`; `wordDersList`; `fixedSize`;
`wordCount`; `fixedSize_nonneg`; `wordCount_nonneg`; `wordCount_of_mem_wordDers`;
`wordCount_of_mem_wordDersList`; `sum_fixedSize_wordDers`; `sum_map_flatMap_words`;
`sum_fixedSize_wordDersList`; `ContractiveField`; `norm_fieldWordVal_le`; `wordFun`;
`contDiff_fieldLetterVal`; `contDiff_fieldWordVal`; `contDiff_wordFun`;
`exists_hasFDerivAt_letter`; `exists_hasFDerivAt_word`; `rightDer_wordFun`; `rightDer_wordSum`;
`rightDers_wordFun`; `abs_rightDers_wordFun_le`; `wordsFun`; `contDiff_wordsFun`;
`rightDers_wordsFun`; `abs_rightDers_wordsFun_le`; `plaqLinkAt`; `plaquetteWord`; `plaqCount`;
`plaqCount_nonneg`; `plaqCount_le`; `exists_side_of_plaqCount_ne_zero`;
`shiftSite4D_injective'`; `plaqLinkAt_injective`; `sum_plaqCount_le`; `wordCount_atLink`;
`wilsonFieldPotential`; `contDiff_wilsonFieldPotential`; `abs_rightDers_wilson_le`;
`plaqCount_mul_le`; `bounds_wilsonFieldPotential`; `fieldWordVal_plaquetteWord`;
`wilsonFieldPotential_gaugeExp`; `gaugeFun_wilsonFieldPotential`; `rightDers_two_wilson_one`;
`wilsonFieldPotential_group`.

## The domain of the statements

Statements 1 and 2: every finite set of variables, every real normed algebra with a norm that is
kept by the star; 3 to 6: every four-dimensional torus with nonzero sides, every real linear
continuous function `φ` (5, 6: with `φ (a b) = φ (b a)`; 5: a complete algebra), every coupling;
7: every group with a homomorphism that takes inverses to stars.
-/

set_option autoImplicit false

namespace Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D

noncomputable section

open scoped ContDiff
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer contDiff_linDer linDer_const_mul_fun rightField brk rightDer contDiff_rightDer
    rightDers rightDers_cons contDiff_rightDers gaugeExp GaugeInvariantOn)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun atLink atLink_same atLink_ne BoundTwo BoundThree BoundFour boundTwo_of_links
    boundThree_of_links boundFour_of_links rightDer_add_fun rightDer_sum_fun)

/-! ## Section 1. Words of a field and their derivatives along right moves -/

section Words

/-- **A letter of a word of a field**: the variable at an index, the star of the variable at an
    index, a fixed element. -/
inductive FieldLetter (J M : Type*) where
  | link (e : J)
  | starLink (e : J)
  | fixed (c : M)

variable {J M : Type*} [NormedRing M] [StarRing M]

/-- The value of a letter at the field `U`. -/
def fieldLetterVal (U : J → M) : FieldLetter J M → M
  | .link e => U e
  | .starLink e => star (U e)
  | .fixed c => c

/-- The value of a word at the field `U`: the product of the values of its letters. -/
def fieldWordVal (U : J → M) : List (FieldLetter J M) → M
  | [] => 1
  | l :: w => fieldLetterVal U l * fieldWordVal U w

/-- **The words of the derivative along the right move of `X`**: at each variable `U e` the element
    `X e` is put behind it, at each star of a variable the star of `X e` before it. -/
def wordDers (X : J → M) : List (FieldLetter J M) → List (List (FieldLetter J M))
  | [] => []
  | .link e :: w => (.link e :: .fixed (X e) :: w) :: (wordDers X w).map (FieldLetter.link e :: ·)
  | .starLink e :: w => (.fixed (star (X e)) :: .starLink e :: w) ::
      (wordDers X w).map (FieldLetter.starLink e :: ·)
  | .fixed c :: w => (wordDers X w).map (FieldLetter.fixed c :: ·)

/-- The words of the iterated derivative along a list of right moves. -/
def wordDersList : List (J → M) → List (FieldLetter J M) → List (List (FieldLetter J M))
  | [], w => [w]
  | X :: l, w => (wordDersList l w).flatMap (wordDers X)

/-- The product of the norms of the fixed letters of a word. -/
def fixedSize : List (FieldLetter J M) → ℝ
  | [] => 1
  | .link _ :: w => fixedSize w
  | .starLink _ :: w => fixedSize w
  | .fixed c :: w => ‖c‖ * fixedSize w

/-- **The size of a direction along a word**: the sum of its norms over the variables. -/
def wordCount (X : J → M) : List (FieldLetter J M) → ℝ
  | [] => 0
  | .link e :: w => ‖X e‖ + wordCount X w
  | .starLink e :: w => ‖X e‖ + wordCount X w
  | .fixed _ :: w => wordCount X w

omit [StarRing M] in
theorem fixedSize_nonneg (w : List (FieldLetter J M)) : 0 ≤ fixedSize w := by
  induction w with
  | nil => exact zero_le_one
  | cons l w ih =>
    cases l with
    | link e => exact ih
    | starLink e => exact ih
    | fixed c => exact mul_nonneg (norm_nonneg c) ih

omit [StarRing M] in
theorem wordCount_nonneg (X : J → M) (w : List (FieldLetter J M)) : 0 ≤ wordCount X w := by
  induction w with
  | nil => exact le_refl _
  | cons l w ih =>
    cases l with
    | link e => exact add_nonneg (norm_nonneg _) ih
    | starLink e => exact add_nonneg (norm_nonneg _) ih
    | fixed c => exact ih

/-- The words of the derivative carry the variables of the word. -/
theorem wordCount_of_mem_wordDers (X Z : J → M) :
    ∀ (w w' : List (FieldLetter J M)), w' ∈ wordDers X w → wordCount Z w' = wordCount Z w := by
  intro w
  induction w with
  | nil =>
    intro w' h
    exact absurd h List.not_mem_nil
  | cons l w ih =>
    intro w' h
    cases l with
    | link e =>
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        rfl
      · obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
        rw [← hv']
        change ‖Z e‖ + wordCount Z v = ‖Z e‖ + wordCount Z w
        rw [ih v hv]
    | starLink e =>
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        rfl
      · obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
        rw [← hv']
        change ‖Z e‖ + wordCount Z v = ‖Z e‖ + wordCount Z w
        rw [ih v hv]
    | fixed c =>
      obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
      rw [← hv']
      exact ih v hv

theorem wordCount_of_mem_wordDersList (Z : J → M) (l : List (J → M)) :
    ∀ (w w' : List (FieldLetter J M)), w' ∈ wordDersList l w →
      wordCount Z w' = wordCount Z w := by
  induction l with
  | nil =>
    intro w w' h
    rw [List.mem_singleton.mp h]
  | cons X l ih =>
    intro w w' h
    obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp h
    rw [wordCount_of_mem_wordDers X Z v w' hv', ih w v hv]

/-- **THE SIZES OF THE WORDS OF THE DERIVATIVE SUM TO THE SIZE OF THE DIRECTION ALONG THE WORD**
    times the size of the word. -/
theorem sum_fixedSize_wordDers [NormedStarGroup M] (X : J → M) (w : List (FieldLetter J M)) :
    ((wordDers X w).map fixedSize).sum = wordCount X w * fixedSize w := by
  induction w with
  | nil => exact (zero_mul _).symm
  | cons l w ih =>
    cases l with
    | link e =>
      have h1 : ((wordDers X (FieldLetter.link e :: w)).map fixedSize).sum =
          ‖X e‖ * fixedSize w + ((wordDers X w).map fixedSize).sum := by
        change (((FieldLetter.link e :: FieldLetter.fixed (X e) :: w) ::
          (wordDers X w).map (FieldLetter.link e :: ·)).map fixedSize).sum = _
        rw [List.map_cons, List.sum_cons, List.map_map]
        rfl
      rw [h1, ih]
      change _ = (‖X e‖ + wordCount X w) * fixedSize w
      rw [add_mul]
    | starLink e =>
      have h1 : ((wordDers X (FieldLetter.starLink e :: w)).map fixedSize).sum =
          ‖star (X e)‖ * fixedSize w + ((wordDers X w).map fixedSize).sum := by
        change (((FieldLetter.fixed (star (X e)) :: FieldLetter.starLink e :: w) ::
          (wordDers X w).map (FieldLetter.starLink e :: ·)).map fixedSize).sum = _
        rw [List.map_cons, List.sum_cons, List.map_map]
        rfl
      rw [h1, ih, norm_star]
      change _ = (‖X e‖ + wordCount X w) * fixedSize w
      rw [add_mul]
    | fixed c =>
      have h1 : ((wordDers X (FieldLetter.fixed c :: w)).map fixedSize).sum =
          ‖c‖ * ((wordDers X w).map fixedSize).sum := by
        change (((wordDers X w).map (FieldLetter.fixed c :: ·)).map fixedSize).sum = _
        rw [List.map_map, ← List.sum_map_mul_left]
        rfl
      rw [h1, ih]
      change _ = wordCount X w * (‖c‖ * fixedSize w)
      ring

/-- The sum of a function over the words that a list of words gives. -/
theorem sum_map_flatMap_words {α γ : Type*} (f : γ → ℝ) (g : α → List γ) (L : List α) :
    ((L.flatMap g).map f).sum = (L.map fun a ↦ ((g a).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_fixedSize_wordDersList [NormedStarGroup M] (l : List (J → M))
    (w : List (FieldLetter J M)) :
    ((wordDersList l w).map fixedSize).sum =
      (l.map fun X ↦ wordCount X w).prod * fixedSize w := by
  induction l with
  | nil =>
    change fixedSize w + 0 = 1 * fixedSize w
    rw [add_zero, one_mul]
  | cons X l ih =>
    have h1 : ((wordDersList (X :: l) w).map fixedSize).sum =
        ((wordDersList l w).map fun v ↦ wordCount X w * fixedSize v).sum := by
      change (((wordDersList l w).flatMap (wordDers X)).map fixedSize).sum = _
      rw [sum_map_flatMap_words]
      refine congrArg List.sum (List.map_congr_left fun v hv ↦ ?_)
      rw [sum_fixedSize_wordDers, wordCount_of_mem_wordDersList X l w v hv]
    rw [h1, List.sum_map_mul_left, ih, List.map_cons, List.prod_cons]
    ring

/-- The field `U` does not raise a norm from the left, and neither does its star. -/
def ContractiveField (U : J → M) : Prop :=
  ∀ e a, ‖U e * a‖ ≤ ‖a‖ ∧ ‖star (U e) * a‖ ≤ ‖a‖

/-- **The value of a word** is at most the product of the norms of its fixed letters. -/
theorem norm_fieldWordVal_le {U : J → M} (hU : ContractiveField U)
    (w : List (FieldLetter J M)) : ‖fieldWordVal U w‖ ≤ fixedSize w * ‖(1 : M)‖ := by
  induction w with
  | nil => exact le_of_eq (one_mul _).symm
  | cons l w ih =>
    cases l with
    | link e => exact (hU e _).1.trans ih
    | starLink e => exact (hU e _).2.trans ih
    | fixed c =>
      refine (norm_mul_le _ _).trans ?_
      change ‖c‖ * ‖fieldWordVal U w‖ ≤ ‖c‖ * fixedSize w * ‖(1 : M)‖
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg c)

end Words

section WordDerivatives

variable {J M : Type*} [Fintype J] [NormedRing M] [NormedAlgebra ℝ M] [StarRing M]
  [NormedStarGroup M] [StarModule ℝ M]

/-- A real linear function of the value of a word. -/
def wordFun (φ : M →L[ℝ] ℝ) (w : List (FieldLetter J M)) (U : J → M) : ℝ :=
  φ (fieldWordVal U w)

/-- The value of a letter is a smooth function of the field. -/
theorem contDiff_fieldLetterVal (l : FieldLetter J M) :
    ContDiff ℝ ∞ fun U : J → M ↦ fieldLetterVal U l := by
  cases l with
  | link e => exact contDiff_apply ℝ (fun _ : J ↦ M) e
  | starLink e =>
    exact (starL' ℝ : M ≃L[ℝ] M).contDiff.comp (contDiff_apply ℝ (fun _ : J ↦ M) e)
  | fixed c => exact contDiff_const

theorem contDiff_fieldWordVal (w : List (FieldLetter J M)) :
    ContDiff ℝ ∞ fun U : J → M ↦ fieldWordVal U w := by
  induction w with
  | nil => exact contDiff_const
  | cons l w ih => exact (contDiff_fieldLetterVal l).mul ih

theorem contDiff_wordFun (φ : M →L[ℝ] ℝ) (w : List (FieldLetter J M)) :
    ContDiff ℝ ∞ (wordFun (J := J) φ w) := φ.contDiff.comp (contDiff_fieldWordVal w)

omit [Fintype J] in
/-- The derivative of the value of a letter along the right move of `X`. -/
theorem exists_hasFDerivAt_letter [Finite J] (l : FieldLetter J M) (U : J → M) :
    ∃ D : (J → M) →L[ℝ] M, HasFDerivAt (fun U : J → M ↦ fieldLetterVal U l) D U ∧
      ∀ X : J → M, D (U * X) = match l with
        | .link e => U e * X e
        | .starLink e => star (X e) * star (U e)
        | .fixed _ => 0 := by
  cases nonempty_fintype J
  cases l with
  | link e => exact ⟨ContinuousLinearMap.proj e, hasFDerivAt_apply e U, fun X ↦ rfl⟩
  | starLink e =>
    refine ⟨((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M).comp (ContinuousLinearMap.proj e),
      ((starL' ℝ : M ≃L[ℝ] M).hasFDerivAt).comp U (hasFDerivAt_apply e U), fun X ↦ ?_⟩
    change star (U e * X e) = star (X e) * star (U e)
    exact star_mul _ _
  | fixed c => exact ⟨0, hasFDerivAt_const c U, fun X ↦ rfl⟩

omit [Fintype J] in
/-- **THE DERIVATIVE OF A WORD ALONG THE RIGHT MOVE OF `X`** is the sum of its words
    `wordDers X w`. -/
theorem exists_hasFDerivAt_word [Finite J] (w : List (FieldLetter J M)) (U : J → M) :
    ∃ D : (J → M) →L[ℝ] M, HasFDerivAt (fun U : J → M ↦ fieldWordVal U w) D U ∧
      ∀ X : J → M, D (U * X) = ((wordDers X w).map (fieldWordVal U)).sum := by
  cases nonempty_fintype J
  induction w with
  | nil => exact ⟨0, hasFDerivAt_const (1 : M) U, fun X ↦ rfl⟩
  | cons l w ih =>
    obtain ⟨D, hD, hD'⟩ := ih
    obtain ⟨K, hK, hK'⟩ := exists_hasFDerivAt_letter l U
    refine ⟨_, hK.mul' hD, fun X ↦ ?_⟩
    change fieldLetterVal U l * D (U * X) + K (U * X) * fieldWordVal U w = _
    rw [hD', hK']
    cases l with
    | link e =>
      have h1 : (((FieldLetter.link e :: FieldLetter.fixed (X e) :: w) ::
          (wordDers X w).map (FieldLetter.link e :: ·)).map (fieldWordVal U)).sum =
          U e * (X e * fieldWordVal U w) +
            ((wordDers X w).map fun v ↦ U e * fieldWordVal U v).sum := by
        rw [List.map_cons, List.sum_cons, List.map_map]
        rfl
      change U e * _ + U e * X e * fieldWordVal U w =
        (((FieldLetter.link e :: FieldLetter.fixed (X e) :: w) ::
          (wordDers X w).map (FieldLetter.link e :: ·)).map (fieldWordVal U)).sum
      rw [h1, List.sum_map_mul_left, mul_assoc]
      exact add_comm _ _
    | starLink e =>
      have h1 : (((FieldLetter.fixed (star (X e)) :: FieldLetter.starLink e :: w) ::
          (wordDers X w).map (FieldLetter.starLink e :: ·)).map (fieldWordVal U)).sum =
          star (X e) * (star (U e) * fieldWordVal U w) +
            ((wordDers X w).map fun v ↦ star (U e) * fieldWordVal U v).sum := by
        rw [List.map_cons, List.sum_cons, List.map_map]
        rfl
      change star (U e) * _ + star (X e) * star (U e) * fieldWordVal U w =
        (((FieldLetter.fixed (star (X e)) :: FieldLetter.starLink e :: w) ::
          (wordDers X w).map (FieldLetter.starLink e :: ·)).map (fieldWordVal U)).sum
      rw [h1, List.sum_map_mul_left, mul_assoc]
      exact add_comm _ _
    | fixed c =>
      have h1 : (((wordDers X w).map (FieldLetter.fixed c :: ·)).map (fieldWordVal U)).sum =
          ((wordDers X w).map fun v ↦ c * fieldWordVal U v).sum := by
        rw [List.map_map]
        rfl
      change c * _ + 0 * fieldWordVal U w =
        (((wordDers X w).map (FieldLetter.fixed c :: ·)).map (fieldWordVal U)).sum
      rw [h1, List.sum_map_mul_left, zero_mul, add_zero]

theorem rightDer_wordFun (φ : M →L[ℝ] ℝ) (w : List (FieldLetter J M)) (X U : J → M) :
    rightDer X (wordFun φ w) U = ((wordDers X w).map fun v ↦ wordFun φ v U).sum := by
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_word w U
  have h : HasFDerivAt (wordFun (J := J) φ w) (φ.comp D) U := φ.hasFDerivAt.comp U hD
  change fderiv ℝ (wordFun φ w) U (U * X) = _
  rw [h.fderiv]
  change φ (D (U * X)) = _
  rw [hD', map_list_sum, List.map_map]
  rfl

/-- A sum over a list of words, differentiated along a right move. -/
theorem rightDer_wordSum (φ : M →L[ℝ] ℝ) (L : List (List (FieldLetter J M))) (X U : J → M) :
    ContDiff ℝ ∞ (fun U : J → M ↦ (L.map fun v ↦ wordFun φ v U).sum) ∧
      rightDer X (fun U ↦ (L.map fun v ↦ wordFun φ v U).sum) U =
        ((L.flatMap (wordDers X)).map fun v ↦ wordFun φ v U).sum := by
  induction L with
  | nil =>
    refine ⟨contDiff_const, ?_⟩
    change fderiv ℝ (fun _ : J → M ↦ (0 : ℝ)) U (U * X) = 0
    rw [fderiv_const_apply]
    rfl
  | cons v L ih =>
    refine ⟨(contDiff_wordFun φ v).add ih.1, ?_⟩
    have h := rightDer_add_fun (contDiff_wordFun φ v) ih.1 X U
    have e : (fun U : J → M ↦ ((v :: L).map fun v ↦ wordFun φ v U).sum) =
        fun U ↦ wordFun φ v U + (L.map fun v ↦ wordFun φ v U).sum := rfl
    rw [e, h, ih.2, rightDer_wordFun, List.flatMap_cons, List.map_append, List.sum_append]

/-- **THE ITERATED DERIVATIVE OF A WORD ALONG RIGHT MOVES** is the sum of the words with the
    directions put at the variables, in all ways. -/
theorem rightDers_wordFun (φ : M →L[ℝ] ℝ) (w : List (FieldLetter J M)) (l : List (J → M)) :
    rightDers l (wordFun φ w) = fun U ↦ ((wordDersList l w).map fun v ↦ wordFun φ v U).sum := by
  induction l with
  | nil =>
    funext U
    change wordFun φ w U = wordFun φ w U + 0
    rw [add_zero]
  | cons X l ih =>
    funext U
    rw [rightDers_cons, ih]
    exact (rightDer_wordSum φ (wordDersList l w) X U).2

/-- **THE BOUND OF THE ITERATED DERIVATIVE OF A WORD AT EVERY ORDER**: the product of the sizes of
    the directions along the word, at every contractive field. -/
theorem abs_rightDers_wordFun_le (φ : M →L[ℝ] ℝ) (w : List (FieldLetter J M))
    (l : List (J → M)) {U : J → M} (hU : ContractiveField U) :
    |rightDers l (wordFun φ w) U| ≤
      ‖φ‖ * ‖(1 : M)‖ * ((l.map fun X ↦ wordCount X w).prod * fixedSize w) := by
  rw [rightDers_wordFun]
  have h1 : ∀ L : List (List (FieldLetter J M)),
      |(L.map fun v ↦ wordFun φ v U).sum| ≤ ‖φ‖ * ‖(1 : M)‖ * (L.map fixedSize).sum := by
    intro L
    induction L with
    | nil =>
      change |(0 : ℝ)| ≤ ‖φ‖ * ‖(1 : M)‖ * 0
      rw [abs_zero, mul_zero]
    | cons v L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      have h2 : |φ (fieldWordVal U v)| ≤ ‖φ‖ * ‖fieldWordVal U v‖ := φ.le_opNorm _
      refine h2.trans ((mul_le_mul_of_nonneg_left (norm_fieldWordVal_le hU v)
        (norm_nonneg φ)).trans (le_of_eq ?_))
      ring
  refine (h1 _).trans (le_of_eq ?_)
  rw [sum_fixedSize_wordDersList]

/-! ## Section 2. Finite sums of words -/

/-- **A finite sum of words with coefficients.** -/
def wordsFun {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : M →L[ℝ] ℝ)
    (w : ι → List (FieldLetter J M)) (U : J → M) : ℝ :=
  ∑ i ∈ s, c i * wordFun φ (w i) U

theorem contDiff_wordsFun {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : M →L[ℝ] ℝ)
    (w : ι → List (FieldLetter J M)) : ContDiff ℝ ∞ (wordsFun s c φ w) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_wordFun φ (w i))

theorem rightDers_wordsFun {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : M →L[ℝ] ℝ)
    (w : ι → List (FieldLetter J M)) (l : List (J → M)) :
    rightDers l (wordsFun s c φ w) = fun U ↦ ∑ i ∈ s, c i * rightDers l (wordFun φ (w i)) U := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext U
    rw [rightDers_cons, ih]
    have h := rightDer_sum_fun s
      (F := fun i U ↦ c i * rightDers l (wordFun φ (w i)) U)
      (fun i ↦ contDiff_const.mul (contDiff_rightDers (contDiff_wordFun φ (w i)) l)) X U
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦
      linDer_const_mul_fun (contDiff_rightDers (contDiff_wordFun φ (w i)) l) (c i) (rightField X) U

theorem abs_rightDers_wordsFun_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : M →L[ℝ] ℝ)
    (w : ι → List (FieldLetter J M)) (l : List (J → M)) {U : J → M}
    (hU : ContractiveField U) :
    |rightDers l (wordsFun s c φ w) U| ≤ ‖φ‖ * ‖(1 : M)‖ *
      ∑ i ∈ s, |c i| * ((l.map fun X ↦ wordCount X (w i)).prod * fixedSize (w i)) := by
  rw [rightDers_wordsFun]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_rightDers_wordFun_le φ (w i) l hU)
    (abs_nonneg _)).trans (le_of_eq ?_)
  ring

end WordDerivatives

/-! ## Section 3. The word of a plaquette -/

section Plaquettes

variable {N : Fin 4 → ℕ} {M : Type*}

/-- The four links of a plaquette in the order of its holonomy. -/
def plaqLinkAt (p : Plaquette4D N) : Fin 4 → Link4D N :=
  ![(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)]

/-- **The word of the holonomy of a plaquette**, the inverses read as stars. -/
def plaquetteWord (p : Plaquette4D N) : List (FieldLetter (Link4D N) M) :=
  [.link (p.1, p.2.1.1), .link (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    .starLink (shiftSite4D p.1 p.2.1.2, p.2.1.1), .starLink (p.1, p.2.1.2)]

/-- The number of the sides of the plaquette `p` that are the link `e`. -/
def plaqCount (e : Link4D N) (p : Plaquette4D N) : ℝ :=
  ∑ i : Fin 4, if plaqLinkAt p i = e then 1 else 0

theorem plaqCount_nonneg (e : Link4D N) (p : Plaquette4D N) : 0 ≤ plaqCount e p :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

theorem plaqCount_le (e : Link4D N) (p : Plaquette4D N) : plaqCount e p ≤ 4 := by
  have h : plaqCount e p ≤ ∑ _i : Fin 4, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

theorem exists_side_of_plaqCount_ne_zero {e : Link4D N} {p : Plaquette4D N}
    (h : plaqCount e p ≠ 0) : ∃ i, plaqLinkAt p i = e := by
  by_contra hc
  refine h (Finset.sum_eq_zero fun i _ ↦ ?_)
  have hi : ¬ plaqLinkAt p i = e := fun hi ↦ hc ⟨i, hi⟩
  simp only [hi, ↓reduceIte]

theorem shiftSite4D_injective' (μ : Fin 4) :
    Function.Injective fun x : Site4D N ↦ shiftSite4D x μ := by
  intro x y h
  funext ν
  have hν := congrFun h ν
  by_cases hc : ν = μ
  · subst hc
    simp only [shiftSite4D, Function.update_self] at hν
    exact add_right_cancel hν
  · simp only [shiftSite4D, Function.update_of_ne hc] at hν
    exact hν

theorem plaqLinkAt_injective (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (i : Fin 4) :
    Function.Injective fun x : Site4D N ↦ plaqLinkAt (x, pq) i := by
  intro x y h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact shiftSite4D_injective' pq.1.1 (congrArg Prod.fst h)
  · exact shiftSite4D_injective' pq.1.2 (congrArg Prod.fst h)
  · exact congrArg Prod.fst h

/-- **A link lies on a bounded number of plaquettes.** -/
theorem sum_plaqCount_le [∀ μ, NeZero (N μ)] (e : Link4D N) :
    ∑ p : Plaquette4D N, plaqCount e p ≤ 24 := by
  have h1 : ∀ (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (i : Fin 4),
      ∑ x : Site4D N, (if plaqLinkAt (x, pq) i = e then (1 : ℝ) else 0) ≤ 1 := by
    intro pq i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (Finset.univ.filter fun x : Site4D N ↦ plaqLinkAt (x, pq) i = e).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ plaqLinkAt_injective pq i
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    exact_mod_cast hc
  have hcard : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  unfold plaqCount
  rw [Fintype.sum_prod_type_right]
  have h2 : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ x : Site4D N, ∑ i : Fin 4, (if plaqLinkAt (x, pq) i = e then (1 : ℝ) else 0) ≤ 4 := by
    intro pq
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ ↦ h1 pq i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  refine (Finset.sum_le_sum fun pq _ ↦ h2 pq).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  norm_num

/-- The size of a direction at one link along the word of a plaquette. -/
theorem wordCount_atLink [∀ μ, NeZero (N μ)] [NormedRing M] [NormedAlgebra ℝ M] (e : Link4D N)
    (a : M) (p : Plaquette4D N) :
    wordCount (atLink e a) (plaquetteWord p) = ‖a‖ * plaqCount e p := by
  have h : ∀ e' : Link4D N, ‖atLink e a e'‖ = ‖a‖ * if e' = e then 1 else 0 := by
    intro e'
    by_cases he : e' = e
    · rw [he, atLink_same]
      simp
    · rw [atLink_ne he, norm_zero]
      simp [he]
  change ‖atLink e a _‖ + (‖atLink e a _‖ + (‖atLink e a _‖ + (‖atLink e a _‖ + 0))) = _
  unfold plaqCount
  rw [h, h, h, h, Fin.sum_univ_four]
  change _ = ‖a‖ * ((if (p.1, p.2.1.1) = e then 1 else 0) +
    (if (shiftSite4D p.1 p.2.1.1, p.2.1.2) = e then 1 else 0) +
    (if (shiftSite4D p.1 p.2.1.2, p.2.1.1) = e then 1 else 0) +
    if (p.1, p.2.1.2) = e then 1 else 0)
  ring

end Plaquettes

/-! ## Section 4. Wilson's action as a function of matrix fields, and its local bounds -/

section Wilson

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [StarRing M] [NormedStarGroup M] [StarModule ℝ M]

/-- **MINUS WILSON'S ACTION ON THE FIELDS WITH VALUES IN AN ALGEBRA**: `-β` times the sum over the
    plaquettes of `φ (U₁ U₂ U₃* U₄*)`. -/
def wilsonFieldPotential (β : ℝ) (φ : M →L[ℝ] ℝ) : (Link4D N → M) → ℝ :=
  wordsFun Finset.univ (fun _ ↦ -β) φ plaquetteWord

theorem contDiff_wilsonFieldPotential (β : ℝ) (φ : M →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (wilsonFieldPotential (N := N) β φ) := contDiff_wordsFun _ _ _ _

/-- **THE DERIVATIVES OF WILSON'S ACTION AT EVERY ORDER**, along any directions, at every
    contractive field. -/
theorem abs_rightDers_wilson_le (β : ℝ) (φ : M →L[ℝ] ℝ) (l : List (Link4D N → M))
    {U : Link4D N → M} (hU : ContractiveField U) :
    |rightDers l (wilsonFieldPotential β φ) U| ≤ ‖φ‖ * ‖(1 : M)‖ * (|β| *
      ∑ p : Plaquette4D N, (l.map fun X ↦ wordCount X (plaquetteWord p)).prod) := by
  refine (abs_rightDers_wordsFun_le _ _ φ _ l hU).trans (le_of_eq ?_)
  rw [Finset.mul_sum (a := |β|)]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : fixedSize (plaquetteWord (M := M) p) = 1 := rfl
  rw [h1, mul_one, abs_neg]

omit [∀ μ, NeZero (N μ)] in
/-- The count of a second link on the plaquettes of a first one, against a weight. -/
theorem plaqCount_mul_le {w : Site4D N → ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : ∀ z, 0 ≤ w z)
    (hside : ∀ (p : Plaquette4D N) (i j : Fin 4),
      w₀ ≤ w ((plaqLinkAt p j).1 - (plaqLinkAt p i).1))
    (e₀ e : Link4D N) (p : Plaquette4D N) :
    plaqCount e₀ p * plaqCount e p ≤ plaqCount e₀ p * (4 / w₀ * w (e.1 - e₀.1)) := by
  have hr : 0 ≤ 4 / w₀ * w (e.1 - e₀.1) :=
    mul_nonneg (div_nonneg (by norm_num) hw₀.le) (hw _)
  by_cases h0 : plaqCount e₀ p = 0
  · rw [h0, zero_mul, zero_mul]
  by_cases h1 : plaqCount e p = 0
  · rw [h1, mul_zero]
    exact mul_nonneg (plaqCount_nonneg e₀ p) hr
  obtain ⟨i, hi⟩ := exists_side_of_plaqCount_ne_zero h0
  obtain ⟨j, hj⟩ := exists_side_of_plaqCount_ne_zero h1
  have h2 := hside p i j
  rw [hi, hj] at h2
  refine mul_le_mul_of_nonneg_left ((plaqCount_le e p).trans ?_) (plaqCount_nonneg e₀ p)
  rw [div_mul_eq_mul_div, le_div_iff₀ hw₀]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- **WILSON'S ACTION HAS THE LOCAL BOUNDS OF THE ORDERS TWO, THREE AND FOUR** at every link and at
    every contractive field, in units of `β`, with the weights `w`, `w ⊗ w`, `w ⊗ w ⊗ w` for every
    weight that is at least `w₀` on the sides of a plaquette. -/
theorem bounds_wilsonFieldPotential (β : ℝ) (φ : M →L[ℝ] ℝ) (T₀ : Submodule ℝ M)
    {U : Link4D N → M} (hU : ContractiveField U) {w : Site4D N → ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hw : ∀ z, 0 ≤ w z)
    (hside : ∀ (p : Plaquette4D N) (i j : Fin 4),
      w₀ ≤ w ((plaqLinkAt p j).1 - (plaqLinkAt p i).1)) (e₀ : Link4D N) :
    BoundTwo (wilsonFieldPotential β φ) T₀ U e₀
        (fun e ↦ |β| * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀)) * w (e.1 - e₀.1)) ∧
      BoundThree (wilsonFieldPotential β φ) T₀ U e₀
        (fun e e' ↦ |β| * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀) ^ 2) *
          (w (e.1 - e₀.1) * w (e'.1 - e₀.1))) ∧
      BoundFour (wilsonFieldPotential β φ) T₀ U e₀
        (fun e e' e'' ↦ |β| * (24 * (‖φ‖ * ‖(1 : M)‖) * (4 / w₀) ^ 3) *
          (w (e.1 - e₀.1) * (w (e'.1 - e₀.1) * w (e''.1 - e₀.1)))) := by
  have hF := contDiff_wilsonFieldPotential (N := N) β φ
  have hK : 0 ≤ ‖φ‖ * ‖(1 : M)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq : 0 ≤ 4 / w₀ := div_nonneg (by norm_num) hw₀.le
  have hr : ∀ e : Link4D N, 0 ≤ 4 / w₀ * w (e.1 - e₀.1) := fun e ↦ mul_nonneg hq (hw _)
  have hm := plaqCount_mul_le hw₀ hw hside e₀
  have h24 := sum_plaqCount_le e₀
  -- the three sums over the plaquettes
  have s2 : ∀ e, ∑ p : Plaquette4D N, plaqCount e₀ p * plaqCount e p ≤
      24 * (4 / w₀ * w (e.1 - e₀.1)) := fun e ↦ by
    refine (Finset.sum_le_sum fun p _ ↦ hm e p).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h24 (hr e)
  have s3 : ∀ e e', ∑ p : Plaquette4D N, plaqCount e₀ p * (plaqCount e p * plaqCount e' p) ≤
      24 * (4 / w₀ * w (e.1 - e₀.1) * (4 / w₀ * w (e'.1 - e₀.1))) := fun e e' ↦ by
    have h1 : ∀ p : Plaquette4D N, plaqCount e₀ p * (plaqCount e p * plaqCount e' p) ≤
        plaqCount e₀ p * (4 / w₀ * w (e.1 - e₀.1) * (4 / w₀ * w (e'.1 - e₀.1))) := fun p ↦ by
      have a1 := mul_le_mul_of_nonneg_right (hm e p) (plaqCount_nonneg e' p)
      have a2 := mul_le_mul_of_nonneg_right (hm e' p) (hr e)
      calc plaqCount e₀ p * (plaqCount e p * plaqCount e' p)
          = plaqCount e₀ p * plaqCount e p * plaqCount e' p := by ring
        _ ≤ plaqCount e₀ p * (4 / w₀ * w (e.1 - e₀.1)) * plaqCount e' p := a1
        _ = plaqCount e₀ p * plaqCount e' p * (4 / w₀ * w (e.1 - e₀.1)) := by ring
        _ ≤ plaqCount e₀ p * (4 / w₀ * w (e'.1 - e₀.1)) * (4 / w₀ * w (e.1 - e₀.1)) := a2
        _ = _ := by ring
    refine (Finset.sum_le_sum fun p _ ↦ h1 p).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h24 (mul_nonneg (hr e) (hr e'))
  have s4 : ∀ e e' e'', ∑ p : Plaquette4D N,
      plaqCount e₀ p * (plaqCount e p * (plaqCount e' p * plaqCount e'' p)) ≤
      24 * (4 / w₀ * w (e.1 - e₀.1) * (4 / w₀ * w (e'.1 - e₀.1) *
        (4 / w₀ * w (e''.1 - e₀.1)))) := fun e e' e'' ↦ by
    have h1 : ∀ p : Plaquette4D N,
        plaqCount e₀ p * (plaqCount e p * (plaqCount e' p * plaqCount e'' p)) ≤
        plaqCount e₀ p * (4 / w₀ * w (e.1 - e₀.1) * (4 / w₀ * w (e'.1 - e₀.1) *
          (4 / w₀ * w (e''.1 - e₀.1)))) := fun p ↦ by
      have n' := plaqCount_nonneg e' p
      have n'' := plaqCount_nonneg e'' p
      have a1 := mul_le_mul_of_nonneg_right (hm e p) (mul_nonneg n' n'')
      have a2 := mul_le_mul_of_nonneg_right (hm e' p) (mul_nonneg (hr e) n'')
      have a3 := mul_le_mul_of_nonneg_right (hm e'' p) (mul_nonneg (hr e) (hr e'))
      calc plaqCount e₀ p * (plaqCount e p * (plaqCount e' p * plaqCount e'' p))
          = plaqCount e₀ p * plaqCount e p * (plaqCount e' p * plaqCount e'' p) := by ring
        _ ≤ plaqCount e₀ p * (4 / w₀ * w (e.1 - e₀.1)) *
            (plaqCount e' p * plaqCount e'' p) := a1
        _ = plaqCount e₀ p * plaqCount e' p *
            (4 / w₀ * w (e.1 - e₀.1) * plaqCount e'' p) := by ring
        _ ≤ plaqCount e₀ p * (4 / w₀ * w (e'.1 - e₀.1)) *
            (4 / w₀ * w (e.1 - e₀.1) * plaqCount e'' p) := a2
        _ = plaqCount e₀ p * plaqCount e'' p *
            (4 / w₀ * w (e.1 - e₀.1) * (4 / w₀ * w (e'.1 - e₀.1))) := by ring
        _ ≤ plaqCount e₀ p * (4 / w₀ * w (e''.1 - e₀.1)) *
            (4 / w₀ * w (e.1 - e₀.1) * (4 / w₀ * w (e'.1 - e₀.1))) := a3
        _ = _ := by ring
    refine (Finset.sum_le_sum fun p _ ↦ h1 p).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h24
      (mul_nonneg (hr e) (mul_nonneg (hr e') (hr e'')))
  refine ⟨boundTwo_of_links hF fun e a _ b _ ↦ ?_,
    boundThree_of_links hF fun e e' a _ b _ c _ ↦ ?_,
    boundFour_of_links hF fun e e' e'' a _ b _ c _ d _ ↦ ?_⟩
  · refine (abs_rightDers_wilson_le β φ _ hU).trans ?_
    have e1 : ∑ p : Plaquette4D N, ([atLink e₀ a, atLink e b].map
        fun X ↦ wordCount X (plaquetteWord p)).prod =
        ‖a‖ * ‖b‖ * ∑ p : Plaquette4D N, plaqCount e₀ p * plaqCount e p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, wordCount_atLink]
      ring
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (s2 e) (mul_nonneg (norm_nonneg a) (norm_nonneg b))) (abs_nonneg β)) hK
    refine h1.trans (le_of_eq ?_)
    ring
  · refine (abs_rightDers_wilson_le β φ _ hU).trans ?_
    have e1 : ∑ p : Plaquette4D N, ([atLink e₀ a, atLink e b, atLink e' c].map
        fun X ↦ wordCount X (plaquetteWord p)).prod = ‖a‖ * (‖b‖ * ‖c‖) *
          ∑ p : Plaquette4D N, plaqCount e₀ p * (plaqCount e p * plaqCount e' p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, wordCount_atLink]
      ring
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (s3 e e') (mul_nonneg (norm_nonneg a) (mul_nonneg (norm_nonneg b) (norm_nonneg c))))
      (abs_nonneg β)) hK
    refine h1.trans (le_of_eq ?_)
    ring
  · refine (abs_rightDers_wilson_le β φ _ hU).trans ?_
    have e1 : ∑ p : Plaquette4D N, ([atLink e₀ a, atLink e b, atLink e' c, atLink e'' d].map
        fun X ↦ wordCount X (plaquetteWord p)).prod = ‖a‖ * (‖b‖ * (‖c‖ * ‖d‖)) *
          ∑ p : Plaquette4D N,
            plaqCount e₀ p * (plaqCount e p * (plaqCount e' p * plaqCount e'' p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, wordCount_atLink]
      ring
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (s4 e e' e'') (mul_nonneg (norm_nonneg a) (mul_nonneg (norm_nonneg b)
        (mul_nonneg (norm_nonneg c) (norm_nonneg d))))) (abs_nonneg β)) hK
    refine h1.trans (le_of_eq ?_)
    ring

end Wilson

/-! ## Section 5. Wilson's action is gauge invariant, and its form at the unit field -/

section WilsonGauge

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [StarRing M] [NormedStarGroup M] [StarModule ℝ M]

omit [∀ μ, NeZero (N μ)] [NormedAlgebra ℝ M] [NormedStarGroup M] [StarModule ℝ M] in
/-- The value of the word of a plaquette. -/
theorem fieldWordVal_plaquetteWord (U : Link4D N → M) (p : Plaquette4D N) :
    fieldWordVal U (plaquetteWord p) =
      U (p.1, p.2.1.1) * (U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (star (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)) * (star (U (p.1, p.2.1.2)) * 1))) := rfl

/-- **THE GAUGE INVARIANCE OF WILSON'S ACTION ON THE FIELDS WITH VALUES IN AN ALGEBRA**, for a real
    linear function with the property of a trace and skew directions. -/
theorem wilsonFieldPotential_gaugeExp [CompleteSpace M] (β : ℝ) {φ : M →L[ℝ] ℝ}
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) {ψ : Site4D N → M} (hψ : ∀ x, star (ψ x) = -ψ x) (r : ℝ)
    (U : Link4D N → M) :
    wilsonFieldPotential β φ (gaugeExp ψ r U) = wilsonFieldPotential β φ U := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  set g : Site4D N → M := fun x ↦ NormedSpace.exp (r • ψ x) with hg
  set g' : Site4D N → M := fun x ↦ NormedSpace.exp (-(r • ψ x)) with hg'
  have h1 : ∀ x, g' x * g x = 1 := fun x ↦ by
    rw [hg, hg']
    change NormedSpace.exp (-(r • ψ x)) * NormedSpace.exp (r • ψ x) = 1
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl (r • ψ x)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  have hs : ∀ x, star (r • ψ x) = -(r • ψ x) := fun x ↦ by
    rw [star_smul, hψ x, star_trivial, smul_neg]
  have h2 : ∀ x, star (g x) = g' x := fun x ↦ by
    change star (NormedSpace.exp (r • ψ x)) = NormedSpace.exp (-(r • ψ x))
    rw [NormedSpace.star_exp, hs]
  have h3 : ∀ x, star (g' x) = g x := fun x ↦ by rw [← h2, star_star]
  have hv : ∀ e : Link4D N, gaugeExp ψ r U e = g e.1 * U e * g' (shiftSite4D e.1 e.2) :=
    fun e ↦ rfl
  have hsv : ∀ e : Link4D N, star (gaugeExp ψ r U e) =
      g (shiftSite4D e.1 e.2) * star (U e) * g' e.1 := fun e ↦ by
    rw [hv, star_mul, star_mul, h2, h3, mul_assoc]
  unfold wilsonFieldPotential wordsFun
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  unfold wordFun
  rw [fieldWordVal_plaquetteWord, fieldWordVal_plaquetteWord, hv, hv, hsv, hsv]
  have hcomm : shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2 =
      shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1 := shiftSite4D_comm p.1 p.2.2.ne
  simp only [hcomm]
  set a := U (p.1, p.2.1.1)
  set b := U (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  set c := star (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))
  set d := star (U (p.1, p.2.1.2))
  have e1 : g p.1 * a * g' (shiftSite4D p.1 p.2.1.1) *
      (g (shiftSite4D p.1 p.2.1.1) * b * g' (shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1) *
        (g (shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1) * c * g' (shiftSite4D p.1 p.2.1.2) *
          (g (shiftSite4D p.1 p.2.1.2) * d * g' p.1 * 1))) =
      g p.1 * (a * (b * (c * (d * 1)))) * g' p.1 := by
    have t : ∀ (x : Site4D N) (u v : M), u * g' x * (g x * v) = u * v := fun x u v ↦ by
      rw [mul_assoc, ← mul_assoc (g' x), h1, one_mul]
    simp only [mul_one, mul_assoc]
    simp only [← mul_assoc (g' _) (g _), h1, one_mul]
  rw [e1, hφ, ← mul_assoc, h1, one_mul]

/-- **WILSON'S ACTION IS A GAUGE FUNCTION OF THE LINK FIELDS** in the sense of root 2688. -/
theorem gaugeFun_wilsonFieldPotential [CompleteSpace M] (β : ℝ) {φ : M →L[ℝ] ℝ}
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) {S₀ : Set M} {T₀ : Submodule ℝ M}
    (hmove : ∀ u ∈ S₀, ∀ a ∈ (T₀ : Set M), ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (hskew : ∀ a ∈ T₀, star a = -a) (hbrk : ∀ a ∈ T₀, ∀ b ∈ T₀, brk a b ∈ T₀) :
    GaugeFun (wilsonFieldPotential (N := N) β φ) S₀ T₀ where
  smooth := contDiff_wilsonFieldPotential β φ
  move := hmove
  inv := fun U _ _ hψ r ↦ wilsonFieldPotential_gaugeExp β hφ (fun x ↦ hskew _ (hψ x)) r U
  brk_mem := hbrk

/-- **THE SECOND DERIVATIVE OF WILSON'S ACTION AT THE UNIT FIELD** is minus `β` times the sum over
    the plaquettes of `φ` at the square of the curl of the direction. -/
theorem rightDers_two_wilson_one (β : ℝ) {φ : M →L[ℝ] ℝ} (hφ : ∀ a b, φ (a * b) = φ (b * a))
    {Y : Link4D N → M} (hY : ∀ e, star (Y e) = -Y e) :
    rightDers [Y, Y] (wilsonFieldPotential β φ) 1 =
      -β * ∑ p : Plaquette4D N, φ (linPlaqCurl Y p * linPlaqCurl Y p) := by
  unfold wilsonFieldPotential
  rw [rightDers_wordsFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [rightDers_wordFun]
  change ((wordDersList [Y, Y] (plaquetteWord p)).map fun v ↦ wordFun φ v 1).sum = _
  set a := Y (p.1, p.2.1.1)
  set b := Y (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  set c := Y (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  set d := Y (p.1, p.2.1.2)
  have hc : linPlaqCurl Y p = a + b - c - d := rfl
  rw [hc]
  have h1 : ((wordDersList [Y, Y] (plaquetteWord p)).map fun v ↦ wordFun φ v 1).sum =
      φ (a * a + b * b + c * c + d * d + 2 • (a * b) - 2 • (a * c) - 2 • (a * d) -
        2 • (b * c) - 2 • (b * d) + 2 • (c * d)) := by
    simp only [wordDersList, plaquetteWord, wordDers, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
      List.sum_cons, List.sum_nil, wordFun, fieldWordVal, fieldLetterVal, Pi.one_apply, star_one,
      one_mul, mul_one, hY]
    simp only [map_add, map_sub, map_neg, neg_mul, mul_neg, neg_neg, two_smul]
    ring
  rw [h1]
  have h2 : (a + b - c - d) * (a + b - c - d) =
      a * a + b * b + c * c + d * d + (a * b + b * a) - (a * c + c * a) - (a * d + d * a) -
        (b * c + c * b) - (b * d + d * b) + (c * d + d * c) := by noncomm_ring
  rw [h2]
  simp only [map_add, map_sub, two_smul, hφ b a, hφ c a, hφ d a, hφ c b, hφ d b, hφ d c]

omit [NormedStarGroup M] [StarModule ℝ M] in
/-- **WILSON'S WEIGHT.** At a field `ρ (U e)` of a group with `ρ (g⁻¹) = (ρ g)*` the potential is
    minus Wilson's action of the plaquette function `φ ∘ ρ`. -/
theorem wilsonFieldPotential_group {G : Type*} [Group G] (β : ℝ) (φ : M →L[ℝ] ℝ) (ρ : G →* M)
    (hρ : ∀ g, ρ g⁻¹ = star (ρ g)) (U : Link4D N → G) :
    wilsonFieldPotential β φ (fun e ↦ ρ (U e)) = -wilsonAction4D (fun g ↦ φ (ρ g)) β U := by
  unfold wilsonFieldPotential wordsFun wilsonAction4D
  rw [← Finset.mul_sum, neg_mul]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold wordFun
  rw [fieldWordVal_plaquetteWord]
  congr 1
  unfold plaquetteHolonomy4D
  simp only [map_mul, hρ, mul_one, mul_assoc]

end WilsonGauge

end

end Aperanton.WilsonsActionOnMatrixFieldsHasLocalDerivativesInUnitsOfItsCouplingAtEveryOrder4D
