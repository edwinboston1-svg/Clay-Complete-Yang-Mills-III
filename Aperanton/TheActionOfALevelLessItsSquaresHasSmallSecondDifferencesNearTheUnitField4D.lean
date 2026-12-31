/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
import Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
import Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
/-!
# The action of a level less its squares has small second differences near the unit field

Namespace `Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D`.

## What it binds

`F` is a function of the link fields of SU(2) on a torus that no gauge transformation changes: the
action of a level divided by its coupling. It is held by its second derivatives in ONE chart, the
chart of the unit field (set 1222th): their rows change by at most `h s` over the box with the half
side `s ≤ R`, and at the unit field their form is up to `ε` the quadratic form of a sum of squares,
the squares of weighted sums of the links of one box of `n` places a side, carried over the torus by
all its moves (sets 1222tk, 1222tq). `SmallFour Φ H₀ H₁ s₀` bounds the second difference of `Φ` over
four fields near the unit field in the size of four points (set 1222ud).

## What it proves

1. `two_mul_abs_form_le`: a symmetric table with small rows has a small form.
2. `abs_cross_sub_form_le`: THE SECOND DIFFERENCE OF A FUNCTION BESIDE THE FORM OF ITS SECOND
   DERIVATIVES AT A CRITICAL POINT is of the third order in the size of the four points.
3. `abs_cross_quad_le`: the second difference of a quadratic function with small values is as small.
4. `abs_cross_row_le`, `abs_cross_moveSum_le`: THE SQUARES OF THE ROWS OVER FOUR FIELDS agree with
   the squares of their linear parts up to the third order.
5. `smallFour_sub_squares`: THE ACTION OF A LEVEL LESS ITS SUM OF SQUARES HAS SMALL SECOND
   DIFFERENCES:
   `SmallFour (F - squares) (6 C ^ 2 ε) (33 h C ^ 3 + 4 W (5 + 3 C) ^ 2 (17 n) ^ 3) s₀`, with `W`
   the sum over the rows of the squares of the sums of their weights, and `C` the number of the
   chart of set 1222ue.

## The proof

The four fields have coordinates in the chart with the same size (set 1222ue). The function is half
the form of its second derivatives at the unit field and a rest. The second difference of the rest
is a second derivative at one point of the box, taken in the two differences, and a first derivative
in the direction of the second difference; both have one factor of the size more. The two quadratic
forms differ by a form with small values, and the bilinear form of such a form is small. The rows
are words to the second order in the ring of four points, and the difference of two squares is a
product of a difference and a sum.

## The row

The comparison of two fields by the tiles (sets 1222tf, 1222tu) reads the values of `F` near the
unit field. The same tiles give the second difference over four fields (set 1222ud), if `F` less its
squares has small second differences there. This is the statement 5. It is asked of a level with the
same three numbers `h`, `ε`, `W` as the comparison of two fields.

## The constants at the values the hypotheses force

`C` is a number of SU(2). `h` and `n` are powers of the logarithm of the side of a step, and `ε`
falls with a power of the coupling; the size `s` of a cell is below every such power, so `H₁ s` is
small.

## The controls

For four fields of which the first two and the last two are equal both sides may be zero. Four equal
fields give zero. The forged claim leaves out the bound of the change of the second derivatives.

## The field it works towards

The exchange of parts of two pairs over the action of a level, and with it the exchange of outsides
at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`form`; `form_add_left`; `form_add_right`; `form_smul_left`; `form_smul_right`; `form_sub_table`;
`form_symm`; `two_mul_abs_form_le`; `FourPoints`; `two_mul_abs_hess_sub_le`;
`two_mul_abs_fderiv_sub_le`; `between_le`; `abs_cross_sub_form_le`; `two_mul_abs_bilin_le`;
`abs_cross_quad_le`; `abs_re_le`; `sq_norm_sub_sq_norm`; `abs_cross_sq_sub_le`;
`fourSize_linear_le`; `fourSize_smul_le`; `fourRow_eq`; `fourForm_eq`; `abs_cross_row_le`;
`cross_sum`; `abs_cross_moveSum_le`; `rowForm_add`; `rowForm_smul`; `rowPair`; `rowPair_add`;
`rowPair_smul`; `rowPair_symm`; `rowPair_self`; `sum_sq_points_le`; `fourPoints_of_links`;
`smallFour_sub_squares`.

## The domain of the statements

SU(2) in four dimensions, every torus; the size `s₀` is below the radius of the chart, below
`1 / (34 n)` and below `R / (5 C)`.
-/

set_option autoImplicit false

namespace Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_one)
open Aperanton.TwistedSecondDerivative4D (hess hess_symm bilin_eq_sum exists_deriv_eq_sub
  hasDerivAt_along hasDerivAt_fderiv_along exists_mixed_difference)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (num)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev combLink
  combLink_map pullBack_map)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D (Place
  boxRow boxSquares rowForm)
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (rowForm_map)
open Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D (chartLin
  linkPart norm_sq_linkPart rowEnergy norm_chartLin_le sum_sq_rowForm_chart)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
open Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D

/-! ## Section 1. Bilinear forms of tables -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- The bilinear form of a table. -/
def form (T : ι → ι → ℝ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, T i j * (x i * y j)

theorem form_add_left (T : ι → ι → ℝ) (x x' y : ι → ℝ) :
    form T (x + x') y = form T x y + form T x' y := by
  unfold form
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Pi.add_apply]
  ring

theorem form_add_right (T : ι → ι → ℝ) (x y y' : ι → ℝ) :
    form T x (y + y') = form T x y + form T x y' := by
  unfold form
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Pi.add_apply]
  ring

theorem form_smul_left (T : ι → ι → ℝ) (t : ℝ) (x y : ι → ℝ) :
    form T (t • x) y = t * form T x y := by
  unfold form
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem form_smul_right (T : ι → ι → ℝ) (t : ℝ) (x y : ι → ℝ) :
    form T x (t • y) = t * form T x y := by
  unfold form
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem form_sub_table (T T' : ι → ι → ℝ) (x y : ι → ℝ) :
    form (fun i j ↦ T i j - T' i j) x y = form T x y - form T' x y := by
  unfold form
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ sub_mul _ _ _

theorem form_symm {T : ι → ι → ℝ} (hT : ∀ i j, T i j = T j i) (x y : ι → ℝ) :
    form T x y = form T y x := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [hT j i]
  ring

/-- **A SYMMETRIC TABLE WITH SMALL ROWS** has a small form. -/
theorem two_mul_abs_form_le {T : ι → ι → ℝ} {k : ℝ} (hs : ∀ i j, T i j = T j i)
    (hT : ∀ i, ∑ j, |T i j| ≤ k) (x y : ι → ℝ) :
    2 * |form T x y| ≤ k * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
  have h1 : |form T x y| ≤ ∑ i, ∑ j, |T i j * (x i * y j)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _)
  have h2 : 2 * ∑ i, ∑ j, |T i j * (x i * y j)| ≤
      ∑ i, ∑ j, (|T i j| * x i ^ 2 + |T i j| * y j ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have h3 : 2 * |x i * y j| ≤ x i ^ 2 + y j ^ 2 := by
      have h := two_mul_le_add_sq |x i| |y j|
      rw [sq_abs, sq_abs] at h
      rw [abs_mul]
      linarith only [h]
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (T i j))
    rw [abs_mul]
    linarith only [h4]
  have h5 : ∑ i, ∑ j, (|T i j| * x i ^ 2 + |T i j| * y j ^ 2) =
      ∑ i, (∑ j, |T i j|) * x i ^ 2 + ∑ j, (∑ i, |T i j|) * y j ^ 2 := by
    have h : ∀ i, ∑ j, (|T i j| * x i ^ 2 + |T i j| * y j ^ 2) =
        (∑ j, |T i j|) * x i ^ 2 + ∑ j, |T i j| * y j ^ 2 := fun i ↦ by
      rw [sum_add_distrib, sum_mul]
    have h' : ∑ i, ∑ j, |T i j| * y j ^ 2 = ∑ j, (∑ i, |T i j|) * y j ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ (sum_mul _ _ _).symm
    rw [sum_congr rfl fun i _ ↦ h i, sum_add_distrib, h']
  have h6 : ∑ i, (∑ j, |T i j|) * x i ^ 2 ≤ k * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hT i) (sq_nonneg _)
  have h7 : ∑ j, (∑ i, |T i j|) * y j ^ 2 ≤ k * ∑ j, y j ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_trans (le_of_eq (sum_congr rfl fun i _ ↦ by rw [hs i j])) (hT j)
  rw [h5] at h2
  linarith only [h1, h2, h6, h7]

/-- **FOUR POINTS WITH THE SIZE `X` IN EVERY COORDINATE AND `Z` IN THE SUM OF THE SQUARES**, for the
    points, for their differences in the two directions with the weights `a` and `b`, and for their
    second difference with the weight `a b`. -/
structure FourPoints (a b X Z : ℝ) (z : Fin 4 → ι → ℝ) : Prop where
  sup : ∀ k i, |z k i| ≤ X
  sq : ∀ k, ∑ i, z k i ^ 2 ≤ Z
  first : ∑ i, (a * (z 1 i - z 0 i)) ^ 2 ≤ Z
  second : ∑ i, (b * (z 2 i - z 0 i)) ^ 2 ≤ Z
  both : ∑ i, (a * b * cross z i) ^ 2 ≤ Z

end Forms

/-! ## Section 2. The second difference of a function near a critical point -/

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {R h : ℝ}

/-- The second derivatives at a point against those at zero, as forms. -/
theorem two_mul_abs_hess_sub_le (hf : ∀ z : ι → ℝ, (∀ i, |z i| ≤ R) → ContDiffAt ℝ 2 f z)
    (hh : ∀ s, s ≤ R → ∀ z : ι → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess f z i j - hess f 0 i j| ≤ h * s) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ R) {ζ : ι → ℝ}
    (hζ : ∀ i, |ζ i| ≤ s) (x y : ι → ℝ) :
    2 * |form (hess f ζ) x y - form (hess f 0) x y| ≤
      h * s * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
  have s1 := hess_symm (hf ζ fun i ↦ (hζ i).trans hs)
  have s2 := hess_symm (hf 0 fun i ↦ by
    rw [Pi.zero_apply, abs_zero]
    exact hs0.trans hs)
  have s3 : ∀ i j, hess f ζ i j - hess f 0 i j = hess f ζ j i - hess f 0 j i := fun i j ↦ by
    rw [s1 i j, s2 i j]
  rw [← form_sub_table]
  exact two_mul_abs_form_le s3 (hh s hs ζ hζ) x y

/-- **THE DERIVATIVE NEAR A CRITICAL POINT** is the form of the second derivatives there. -/
theorem two_mul_abs_fderiv_sub_le (hf : ∀ z : ι → ℝ, (∀ i, |z i| ≤ R) → ContDiffAt ℝ 2 f z)
    (h0 : fderiv ℝ f 0 = 0)
    (hh : ∀ s, s ≤ R → ∀ z : ι → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess f z i j - hess f 0 i j| ≤ h * s) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ R) {ζ : ι → ℝ}
    (hζ : ∀ i, |ζ i| ≤ s) (w : ι → ℝ) :
    2 * |fderiv ℝ f ζ w - form (hess f 0) ζ w| ≤ h * s * (∑ i, ζ i ^ 2 + ∑ i, w i ^ 2) := by
  have inbox : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |((0 : ι → ℝ) + t • ζ) i| ≤ s := by
    intro t ht i
    have e : ((0 : ι → ℝ) + t • ζ) i = t * ζ i := by
      rw [zero_add]
      rfl
    rw [e, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hζ i)
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ f ((0 : ι → ℝ) + t • ζ) w - t * form (hess f 0) ζ w)
      (fderiv ℝ (fderiv ℝ f) ((0 : ι → ℝ) + t • ζ) ζ w - form (hess f 0) ζ w) t := by
    intro t ht
    have h1 := hasDerivAt_fderiv_along (V := f) (p := 0) (A := w) (B := ζ) (t := t)
      (hf _ fun i ↦ (inbox t ht i).trans hs)
    have h2 := (hasDerivAt_id t).mul_const (form (hess f 0) ζ w)
    rw [one_mul] at h2
    exact h1.sub h2
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_sub d
  have e1 : fderiv ℝ (fderiv ℝ f) ((0 : ι → ℝ) + t • ζ) ζ w =
      form (hess f ((0 : ι → ℝ) + t • ζ)) ζ w := bilin_eq_sum _ ζ w
  have e2 : (0 : ι → ℝ) + (1 : ℝ) • ζ = ζ := by rw [zero_add, one_smul]
  have e3 : (0 : ι → ℝ) + (0 : ℝ) • ζ = 0 := by rw [zero_add, zero_smul]
  have e4 : fderiv ℝ f 0 w = 0 := by
    rw [h0]
    rfl
  rw [e1, e2, e3, e4, one_mul, zero_mul, sub_zero, sub_zero] at e
  rw [← e]
  exact two_mul_abs_hess_sub_le hf hh hs0 hs (inbox t ht) ζ w

/-- A point between two others, in one coordinate. -/
theorem between_le {p q t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |p + t * (q - p)| ≤ |p| + |q| ∧ (p + t * (q - p)) ^ 2 ≤ p ^ 2 + q ^ 2 := by
  have t1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have t2 : 1 - t ≤ 1 := sub_le_self 1 ht.1
  constructor
  · have e : p + t * (q - p) = (1 - t) * p + t * q := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg t1]
      exact mul_le_of_le_one_left (abs_nonneg p) t2
    · rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg q) ht.2
  · have h1 := mul_nonneg (mul_nonneg ht.1 t1) (sq_nonneg (p - q))
    have h2 := mul_nonneg ht.1 (sq_nonneg p)
    have h3 := mul_nonneg t1 (sq_nonneg q)
    linarith only [h1, h2, h3]

/-- **THE SECOND DIFFERENCE OF A FUNCTION BESIDE THE FORM OF ITS SECOND DERIVATIVES AT A CRITICAL
    POINT** is of the third order in the size of the four points, for all weights of the two
    differences. -/
theorem abs_cross_sub_form_le (hf : ∀ z : ι → ℝ, (∀ i, |z i| ≤ R) → ContDiffAt ℝ 2 f z)
    (h0 : fderiv ℝ f 0 = 0)
    (hh : ∀ s, s ≤ R → ∀ z : ι → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess f z i j - hess f 0 i j| ≤ h * s) (hh0 : 0 ≤ h) {a b X Z : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hX0 : 0 ≤ X) (hX : 5 * X ≤ R) {z : Fin 4 → ι → ℝ} (hz : FourPoints a b X Z z) :
    a * b * |cross fun k ↦ f (z k) - 1 / 2 * form (hess f 0) (z k) (z k)| ≤
      33 * (h * X * Z) := by
  have h5X : 0 ≤ 5 * X := by linarith only [hX0]
  have hZ0 : 0 ≤ Z := (sum_nonneg fun i _ ↦ sq_nonneg (z 0 i)).trans (hz.sq 0)
  have hT : ∀ i j, hess f 0 i j = hess f 0 j i := hess_symm (hf 0 fun i ↦ by
    rw [Pi.zero_apply, abs_zero]
    exact h5X.trans hX)
  obtain ⟨T, eT⟩ : ∃ T, T = hess f 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = z 1 - z 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z 2 - z 0 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = z 0 + u + v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = cross z := ⟨_, rfl⟩
  have e1 : z 1 = z 0 + u := by
    rw [hu]
    abel
  have e2 : z 2 = z 0 + v := by
    rw [hv]
    abel
  have e3 : z 3 = p + w := by
    rw [hp, hw, hu, hv]
    unfold cross
    abel
  have ui : ∀ i, u i = z 1 i - z 0 i := fun i ↦ by
    rw [hu]
    rfl
  have vi : ∀ i, v i = z 2 i - z 0 i := fun i ↦ by
    rw [hv]
    rfl
  have pi : ∀ i, p i = z 1 i + z 2 i - z 0 i := fun i ↦ by
    rw [hp]
    change z 0 i + u i + v i = _
    rw [ui, vi]
    ring
  have wi : ∀ i, w i = z 3 i - p i := fun i ↦ by
    rw [e3]
    exact (add_sub_cancel_left (p i) (w i)).symm
  have hu2 : ∀ i, |u i| ≤ 2 * X := fun i ↦ by
    rw [ui]
    exact (abs_sub _ _).trans (by linarith only [hz.sup 0 i, hz.sup 1 i])
  have hv2 : ∀ i, |v i| ≤ 2 * X := fun i ↦ by
    rw [vi]
    exact (abs_sub _ _).trans (by linarith only [hz.sup 0 i, hz.sup 2 i])
  have hp3 : ∀ i, |p i| ≤ 3 * X := fun i ↦ by
    rw [pi]
    have h1 := abs_sub (z 1 i + z 2 i) (z 0 i)
    have h2 := abs_add_le (z 1 i) (z 2 i)
    linarith only [h1, h2, hz.sup 0 i, hz.sup 1 i, hz.sup 2 i]
  rw [← eT] at hT
  -- the parallelogram
  obtain ⟨ξ, hξ, m1⟩ := exists_mixed_difference (V := f) (K := {ζ | ∀ i, |ζ i| ≤ 5 * X})
    (fun ζ hζ ↦ hf ζ fun i ↦ (hζ i).trans hX) (q := z 0) (A := u) (B := v) fun s hs t ht i ↦ by
      change |z 0 i + s * u i + t * v i| ≤ 5 * X
      have h1 : |s * u i| ≤ 2 * X := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hu2 i)
      have h2 : |t * v i| ≤ 2 * X := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hv2 i)
      have h3 := abs_add_le (z 0 i + s * u i) (t * v i)
      have h4 := abs_add_le (z 0 i) (s * u i)
      linarith only [h1, h2, h3, h4, hz.sup 0 i]
  have m2 : f (z 0 + u + v) - f (z 0 + u) - (f (z 0 + v) - f (z 0)) = form (hess f ξ) v u :=
    m1.trans (bilin_eq_sum _ v u)
  -- the way to the fourth point
  have ein : ∀ t i, (p + t • w + 0) i = p i + t * (z 3 i - p i) := fun t i ↦ by
    rw [add_zero, ← wi]
    rfl
  have inbox : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |(p + t • w + 0) i| ≤ 5 * X := by
    intro t ht i
    rw [ein]
    refine (between_le ht).1.trans ?_
    linarith only [hp3 i, hz.sup 3 i, hX0]
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ f (p + t • w + 0) - (t * form T p w + t ^ 2 / 2 * form T w w))
      (fderiv ℝ f (p + t • w + 0) w - (form T p w + t * form T w w)) t := by
    intro t ht
    have h1 := hasDerivAt_along (W := f) (p := p) (A := w) (c := 0) (s := t)
      (((hf _ fun i ↦ (inbox t ht i).trans hX).differentiableAt two_ne_zero).hasFDerivAt)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * form T p w) (form T p w) t := by
      have h := (hasDerivAt_id t).mul_const (form T p w)
      rw [one_mul] at h
      exact h
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * form T w w) (t * form T w w) t := by
      have h := ((hasDerivAt_pow 2 t).div_const 2).mul_const (form T w w)
      refine h.congr_deriv ?_
      norm_num
    exact h1.sub (h2.add h3)
  obtain ⟨t, ht, m3⟩ := exists_deriv_eq_sub d
  obtain ⟨ζ, eζ⟩ : ∃ ζ, ζ = p + t • w := ⟨_, rfl⟩
  have m4 : f (p + w) - f p - (form T p w + 1 / 2 * form T w w) =
      fderiv ℝ f ζ w - form T ζ w := by
    have e4 : p + (1 : ℝ) • w + 0 = p + w := by rw [one_smul, add_zero]
    have e5 : p + (0 : ℝ) • w + 0 = p := by rw [zero_smul, add_zero, add_zero]
    have e6 : form T ζ w = form T p w + t * form T w w := by
      rw [eζ, form_add_left, form_smul_left]
    rw [e4, e5, add_zero, ← eζ] at m3
    rw [e6, m3]
    ring
  -- the two parts of the second difference
  have key : (cross fun k ↦ f (z k) - 1 / 2 * form T (z k) (z k)) =
      form (hess f ξ) v u - form T v u + (fderiv ℝ f ζ w - form T ζ w) := by
    have q1 := form_symm hT u v
    have q2 := form_symm hT p w
    have q3 : form T (z 0 + u + v) (z 0 + u + v) - form T (z 0 + u) (z 0 + u) -
        (form T (z 0 + v) (z 0 + v) - form T (z 0) (z 0)) = form T u v + form T v u := by
      simp only [form_add_left, form_add_right]
      ring
    have q4 : form T (p + w) (p + w) = form T p p + form T p w + form T w p + form T w w := by
      simp only [form_add_left, form_add_right]
      ring
    rw [← hp] at m2 q3
    rw [← m2, ← m4]
    change f (z 0) - 1 / 2 * form T (z 0) (z 0) - (f (z 1) - 1 / 2 * form T (z 1) (z 1)) -
      (f (z 2) - 1 / 2 * form T (z 2) (z 2)) + (f (z 3) - 1 / 2 * form T (z 3) (z 3)) = _
    rw [e1, e2, e3, q4]
    linear_combination (-1 / 2 : ℝ) * q3 + (-1 / 2 : ℝ) * q1 + (1 / 2 : ℝ) * q2
  rw [← eT, key]
  -- the bounds
  have su : ∑ i, (a • u) i ^ 2 ≤ Z := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hz.first
    rw [Pi.smul_apply, smul_eq_mul, ui]
  have sv : ∑ i, (b • v) i ^ 2 ≤ Z := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hz.second
    rw [Pi.smul_apply, smul_eq_mul, vi]
  have sw : ∑ i, ((a * b) • w) i ^ 2 ≤ Z := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hz.both
    rw [Pi.smul_apply, smul_eq_mul, hw]
  have sζ : ∑ i, ζ i ^ 2 ≤ 10 * Z := by
    have h1 : ∀ i, ζ i ^ 2 ≤ 3 * (z 1 i ^ 2 + z 2 i ^ 2 + z 0 i ^ 2) + z 3 i ^ 2 := by
      intro i
      have h2 := (between_le (p := p i) (q := z 3 i) ht).2
      rw [← ein, add_zero, ← eζ] at h2
      have h3 : p i ^ 2 ≤ 3 * (z 1 i ^ 2 + z 2 i ^ 2 + z 0 i ^ 2) := by
        rw [pi]
        linarith only [sq_nonneg (z 1 i - z 2 i), sq_nonneg (z 1 i + z 0 i),
          sq_nonneg (z 2 i + z 0 i)]
      linarith only [h2, h3]
    refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
    linarith only [hz.sq 0, hz.sq 1, hz.sq 2, hz.sq 3]
  have bζ : ∀ i, |ζ i| ≤ 5 * X := fun i ↦ by
    have h1 := inbox t ht i
    rwa [add_zero, ← eζ] at h1
  have b1 := two_mul_abs_hess_sub_le hf hh h5X hX hξ (b • v) (a • u)
  have b2 := two_mul_abs_fderiv_sub_le hf h0 hh h5X hX bζ ((a * b) • w)
  rw [← eT] at b1 b2
  have c1 : form (hess f ξ) (b • v) (a • u) - form T (b • v) (a • u) =
      a * b * (form (hess f ξ) v u - form T v u) := by
    rw [form_smul_left, form_smul_right, form_smul_left, form_smul_right]
    ring
  have c2 : fderiv ℝ f ζ ((a * b) • w) - form T ζ ((a * b) • w) =
      a * b * (fderiv ℝ f ζ w - form T ζ w) := by
    rw [map_smul, form_smul_right, smul_eq_mul]
    ring
  have hab : 0 ≤ a * b := (mul_pos ha hb).le
  rw [c1, abs_mul, abs_of_nonneg hab] at b1
  rw [c2, abs_mul, abs_of_nonneg hab] at b2
  have hk : 0 ≤ h * (5 * X) := mul_nonneg hh0 h5X
  have b3 := b1.trans (mul_le_mul_of_nonneg_left (add_le_add sv su) hk)
  have b4 := b2.trans (mul_le_mul_of_nonneg_left (add_le_add sζ sw) hk)
  have b5 := mul_le_mul_of_nonneg_left
    (abs_add_le (form (hess f ξ) v u - form T v u) (fderiv ℝ f ζ w - form T ζ w)) hab
  have b6 : 0 ≤ h * X * Z := mul_nonneg (mul_nonneg hh0 hX0) hZ0
  refine b5.trans ?_
  linarith only [b3, b4, b6]

end Mixed

/-! ## Section 3. The second difference of a quadratic function with small values -/

section Small

variable {ι : Type*} [Fintype ι] {B : (ι → ℝ) → (ι → ℝ) → ℝ} {ε : ℝ}

/-- A symmetric bilinear function with small values on the diagonal is small. -/
theorem two_mul_abs_bilin_le (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (t : ℝ) x y, B (t • x) y = t * B x y) (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ y, |B y y| ≤ ε * ∑ i, y i ^ 2) (x y : ι → ℝ) :
    2 * |B x y| ≤ ε * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
  have quad : ∀ x y, B (x + y) (x + y) = B x x + 2 * B x y + B y y := fun x y ↦ by
    rw [hadd, hsymm x (x + y), hsymm y (x + y), hadd, hadd, hsymm y x]
    ring
  have e1 : B ((-1 : ℝ) • y) ((-1 : ℝ) • y) = B y y := by
    rw [hsmul, hsymm, hsmul]
    ring
  have e2 : B x ((-1 : ℝ) • y) = -B x y := by
    rw [hsymm, hsmul, hsymm]
    ring
  have h1 := hB (x + y)
  have h2 := hB (x + (-1 : ℝ) • y)
  rw [quad] at h1 h2
  rw [e1, e2] at h2
  have h3 : ∑ i, (x + y) i ^ 2 + ∑ i, (x + (-1 : ℝ) • y) i ^ 2 =
      2 * (∑ i, x i ^ 2 + ∑ i, y i ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    change (x i + y i) ^ 2 + (x i + -1 * y i) ^ 2 = 2 * (x i ^ 2 + y i ^ 2)
    ring
  have h4 : ε * ∑ i, (x + y) i ^ 2 + ε * ∑ i, (x + (-1 : ℝ) • y) i ^ 2 =
      ε * (2 * (∑ i, x i ^ 2 + ∑ i, y i ^ 2)) := by rw [← mul_add, h3]
  have h5 := abs_le.mp h1
  have h6 := abs_le.mp h2
  rcases abs_cases (B x y) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    linarith only [h4, h5.2, h6.1]
  · rw [h]
    linarith only [h4, h5.1, h6.2]

/-- **THE SECOND DIFFERENCE OF A QUADRATIC FUNCTION WITH SMALL VALUES** is as small, for all weights
    of the two differences. -/
theorem abs_cross_quad_le (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (t : ℝ) x y, B (t • x) y = t * B x y) (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ y, |B y y| ≤ ε * ∑ i, y i ^ 2) (hε : 0 ≤ ε) {a b X Z : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : Fin 4 → ι → ℝ} (hz : FourPoints a b X Z z) :
    a * b * |cross fun k ↦ B (z k) (z k)| ≤ 11 * (ε * Z) := by
  have hadd' : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z ↦ by
    rw [hsymm x, hadd, hsymm y, hsymm z]
  have hsmul' : ∀ (t : ℝ) x y, B x (t • y) = t * B x y := fun t x y ↦ by
    rw [hsymm x, hsmul, hsymm y]
  have hZ0 : 0 ≤ Z := (sum_nonneg fun i _ ↦ sq_nonneg (z 0 i)).trans (hz.sq 0)
  obtain ⟨u, hu⟩ : ∃ u, u = z 1 - z 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z 2 - z 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = cross z := ⟨_, rfl⟩
  have e1 : z 1 = z 0 + u := by
    rw [hu]
    abel
  have e2 : z 2 = z 0 + v := by
    rw [hv]
    abel
  have e3 : z 3 = z 0 + u + v + w := by
    rw [hw, hu, hv]
    unfold cross
    abel
  obtain ⟨x, hx⟩ : ∃ x, x = z 0 + u + (z 0 + v) + u + v + w := ⟨_, rfl⟩
  have xi : ∀ i, x i = z 1 i + z 2 i + z 3 i - z 0 i := fun i ↦ by
    have h : x = z 1 + z 2 + z 3 - z 0 := by
      rw [hx, e1, e2, e3]
      abel
    rw [h]
    rfl
  have key : (cross fun k ↦ B (z k) (z k)) = 2 * B u v + B x w := by
    change B (z 0) (z 0) - B (z 1) (z 1) - B (z 2) (z 2) + B (z 3) (z 3) = _
    rw [hx, e1, e2, e3]
    simp only [hadd, hadd']
    linear_combination hsymm v u + hsymm w (z 0) + hsymm w u + hsymm w v
  have su : ∑ i, (a • u) i ^ 2 ≤ Z := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hz.first
    rw [Pi.smul_apply, smul_eq_mul, hu]
    rfl
  have sv : ∑ i, (b • v) i ^ 2 ≤ Z := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hz.second
    rw [Pi.smul_apply, smul_eq_mul, hv]
    rfl
  have sw : ∑ i, ((a * b) • w) i ^ 2 ≤ Z := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hz.both
    rw [Pi.smul_apply, smul_eq_mul, hw]
  have sx : ∑ i, x i ^ 2 ≤ 16 * Z := by
    have h1 : ∀ i, x i ^ 2 ≤ 4 * (z 1 i ^ 2 + z 2 i ^ 2 + z 3 i ^ 2 + z 0 i ^ 2) := by
      intro i
      rw [xi]
      linarith only [sq_nonneg (z 1 i - z 2 i), sq_nonneg (z 1 i - z 3 i),
        sq_nonneg (z 2 i - z 3 i), sq_nonneg (z 1 i + z 0 i), sq_nonneg (z 2 i + z 0 i),
        sq_nonneg (z 3 i + z 0 i)]
    refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith only [hz.sq 0, hz.sq 1, hz.sq 2, hz.sq 3]
  have b1 := two_mul_abs_bilin_le hadd hsmul hsymm hB (a • u) (b • v)
  have b2 := two_mul_abs_bilin_le hadd hsmul hsymm hB x ((a * b) • w)
  have hab : 0 ≤ a * b := (mul_pos ha hb).le
  have c1 : B (a • u) (b • v) = a * b * B u v := by
    rw [hsmul, hsmul']
    ring
  rw [c1, abs_mul, abs_of_nonneg hab] at b1
  rw [hsmul', abs_mul, abs_of_nonneg hab] at b2
  have b3 := b1.trans (mul_le_mul_of_nonneg_left (add_le_add su sv) hε)
  have b4 := b2.trans (mul_le_mul_of_nonneg_left (add_le_add sx sw) hε)
  have b5 := mul_le_mul_of_nonneg_left (abs_add_le (2 * B u v) (B x w)) hab
  rw [abs_mul (2 : ℝ), abs_of_pos (two_pos : (0 : ℝ) < 2)] at b5
  have b6 : 0 ≤ ε * Z := mul_nonneg hε hZ0
  rw [key]
  refine b5.trans ?_
  linarith only [b3, b4, b6]

end Small

/-! ## Section 4. The squares of the rows of a box over four fields -/

section Squares

theorem abs_re_le (q : ℍ) : |q.re| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  linarith only [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- The difference of two squares as a product. -/
theorem sq_norm_sub_sq_norm (p q : ℍ) : ‖p‖ ^ 2 - ‖q‖ ^ 2 = ((p - q) * star (p + q)).re := by
  rw [sq ‖p‖, sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def',
    Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add]
  ring

variable {a b : ℝ}

/-- **THE SECOND DIFFERENCES OF THE SQUARES** of two times four quaternions. -/
theorem abs_cross_sq_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Fin 4 → ℍ) :
    a * b * |(cross fun i ↦ ‖p i‖ ^ 2) - cross fun i ↦ ‖q i‖ ^ 2| ≤
      fourSize a b (p - q) * fourSize a b (p + q) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℍ, y = (p - q) * fun i ↦ star ((p + q) i) := ⟨_, rfl⟩
  have h1 : ∀ i, ‖p i‖ ^ 2 - ‖q i‖ ^ 2 = (y i).re := fun i ↦ by
    rw [hy]
    exact sq_norm_sub_sq_norm (p i) (q i)
  have h2 : (cross fun i ↦ ‖p i‖ ^ 2) - (cross fun i ↦ ‖q i‖ ^ 2) = (cross y).re := by
    have h3 : (cross y).re = (y 0).re - (y 1).re - (y 2).re + (y 3).re := rfl
    rw [h3, ← h1, ← h1, ← h1, ← h1]
    unfold cross
    ring
  have h4 := mul_le_mul_of_nonneg_left (abs_re_le (cross y)) (mul_nonneg ha hb)
  have h5 := cross_le_fourSize ha hb y
  have h6 : fourSize a b y ≤ fourSize a b (p - q) * fourSize a b (p + q) := by
    have h7 := (ringSize_fourSize (A := ℍ) ha hb).mul (p - q) fun i ↦ star ((p + q) i)
    rw [fourSize_star, ← hy] at h7
    exact h7
  rw [h2]
  exact (h4.trans h5).trans h6

/-- The size of the images of four points under a linear map that raises no norm. -/
theorem fourSize_linear_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ha : 0 ≤ a) (hb : 0 ≤ b) (L : E →ₗ[ℝ] F) {k : ℝ}
    (hL : ∀ x, ‖L x‖ ≤ k * ‖x‖) (hk : 0 ≤ k) (x : Fin 4 → E) :
    fourSize a b (fun i ↦ L (x i)) ≤ k * fourSize a b x := by
  have h1 : ∀ i, ‖L (x i)‖ ≤ k * topOf x := fun i ↦
    (hL _).trans (mul_le_mul_of_nonneg_left (norm_le_topOf x i) hk)
  have h2 : ∀ i j, ‖L (x i) - L (x j)‖ ≤ k * ‖x i - x j‖ := fun i j ↦ by
    rw [← map_sub]
    exact hL _
  have h3 : ‖cross fun i ↦ L (x i)‖ ≤ k * ‖cross x‖ := by
    have e : (cross fun i ↦ L (x i)) = L (cross x) := by
      unfold cross
      rw [map_add, map_sub, map_sub]
    rw [e]
    exact hL _
  have h4 : fourSize a b (fun i ↦ L (x i)) ≤ k * topOf x + a * (k * firstOf x) +
      b * (k * secondOf x) + a * b * (k * ‖cross x‖) := fourSize_le ha hb h1
    ((h2 1 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _ : ‖x 1 - x 0‖ ≤ firstOf x) hk))
    ((h2 3 2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _ : ‖x 3 - x 2‖ ≤ firstOf x) hk))
    ((h2 2 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _ : ‖x 2 - x 0‖ ≤ secondOf x) hk))
    ((h2 3 1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _ : ‖x 3 - x 1‖ ≤ secondOf x) hk))
    h3
  refine h4.trans (le_of_eq ?_)
  unfold fourSize
  ring

theorem fourSize_smul_le (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) (x : Fin 4 → ℍ) :
    fourSize a b (r • x) ≤ |r| * fourSize a b x :=
  fourSize_linear_le ha hb (r • LinearMap.id) (fun y ↦ (norm_smul_le r y).trans (le_of_eq (by
    rw [Real.norm_eq_abs]))) (abs_nonneg r) x

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}

/-- The four rows of four fields as one weighted sum in the ring of four points. -/
theorem fourRow_eq (V : Link4D N → Fin 4 → SU2Group) (p : (Fin 4 → Bool) × Site4D N) (r : α) :
    (fun i ↦ boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r) =
      ∑ q, c r q •
        (quat4 (combLink (pullBack (isoMap p.1 p.2) V) 0 (num (w r)) (num q.1) q.2) - 1) := by
  funext i
  rw [Finset.sum_apply]
  refine sum_congr rfl fun q _ ↦ ?_
  have h1 := combLink_map (Pi.evalMonoidHom (fun _ : Fin 4 ↦ SU2Group) i)
    (pullBack (isoMap p.1 p.2) V) 0 (num (w r)) (num q.1) q.2
  have h2 : (fun e ↦ Pi.evalMonoidHom (fun _ : Fin 4 ↦ SU2Group) i
      (pullBack (isoMap p.1 p.2) V e)) = pullBack (isoMap p.1 p.2) (fieldOf V i) :=
    fieldOf_pullBack (isoMap p.1 p.2) V i
  rw [h2] at h1
  rw [h1]
  rfl

/-- The four linear parts as one linear part in the ring of four points. -/
theorem fourForm_eq (y : Link4D N → Fin 4 → ℍ) (p : (Fin 4 → Bool) × Site4D N) (r : α) :
    (fun i ↦ rowForm w c p (fun e ↦ y e i) r) = rowForm w c p y r :=
  funext fun i ↦
    rowForm_map w c (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℍ) i) p y r

/-- **ONE SQUARE OVER FOUR FIELDS NEAR THE UNIT FIELD** against the square of its linear part: the
    second differences of the two agree up to the third order in the size of the four fields. -/
theorem abs_cross_row_le (ha : 0 ≤ a) (hb : 0 ≤ b) {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hn0 : 1 ≤ n) (hn : ((17 * n : ℕ) : ℝ) * s ≤ 1 / 2) {V : Link4D N → Fin 4 → SU2Group}
    (hV : ∀ e, fourSize a b (quat4 (V e) - 1) ≤ s) {y : Link4D N → Fin 4 → ℍ}
    (hy : ∀ e, fourSize a b (y e) ≤ C * s)
    (hVy : ∀ e, fourSize a b (quat4 (V e) - 1 - y e) ≤ C * s ^ 2)
    (p : (Fin 4 → Bool) × Site4D N) (r : α) :
    a * b * |(cross fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2) -
        cross fun i ↦ ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2| ≤
      (∑ q, |c r q|) ^ 2 * ((5 + 3 * C) ^ 2 * (((17 * n : ℕ) : ℝ) * s) ^ 3) := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → ℍ,
      P = fun i ↦ boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 4 → ℍ, Q = fun i ↦ rowForm w c p (fun e ↦ y e i) r := ⟨_, rfl⟩
  have h0 : a * b * |(cross fun i ↦
      ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2) -
        cross fun i ↦ ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2| ≤
      fourSize a b (P - Q) * fourSize a b (P + Q) := by
    rw [hP, hQ]
    exact abs_cross_sq_sub_le ha hb _ _
  have hS := ringSize_fourSize (A := ℍ) ha hb
  have hsm := fourSize_smul_le ha hb
  have h1 := size_row_sub_le (w := w) (c := c) hS hsm hs hn quat4 hV
    (fun e ↦ (fourSize_quat4_inv_sub a b (V e)).le.trans (hV e)) p r
  have h2 := size_rowForm_le (w := w) (c := c) hS hsm (by positivity : 0 ≤ C * s ^ 2) hVy p r
  have h3 := size_rowForm_le (w := w) (c := c) hS hsm (mul_nonneg hC hs) hy p r
  rw [← fourRow_eq V p r, ← hP] at h1
  rw [rowForm_sub w c p (fun e ↦ quat4 (V e) - 1) y r] at h2
  rw [← fourForm_eq y p r, ← hQ] at h2 h3
  obtain ⟨L, hL⟩ : ∃ L, L = rowForm w c p (fun e ↦ quat4 (V e) - 1) r := ⟨_, rfl⟩
  rw [← hL] at h1 h2
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ((17 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ q, |c r q| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact sum_nonneg fun q _ ↦ abs_nonneg _
  have hν1 : 1 ≤ ν := by
    rw [hν]
    exact Nat.one_le_cast.mpr (by omega)
  rw [← hν] at hn h1 h2 h3 ⊢
  rw [← hM] at h1 h2 h3 ⊢
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ν * s := ⟨_, rfl⟩
  rw [← hσ] at hn h1 ⊢
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact mul_nonneg (zero_le_one.trans hν1) hs
  have k1 : ν * (C * s ^ 2) ≤ C * σ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hν1 (by positivity : 0 ≤ ν * (C * s ^ 2))
    rw [hσ]
    linarith only [h]
  have k2 : ν * (C * s) = C * σ := by
    rw [hσ]
    ring
  rw [k2] at h3
  have d1 : fourSize a b (P - Q) ≤ M * ((5 + C) * σ ^ 2) := by
    have e : P - Q = P - L + (L - Q) := by abel
    rw [e]
    refine (hS.add _ _).trans ((add_le_add h1 (h2.trans
      (mul_le_mul_of_nonneg_left k1 hM0))).trans (le_of_eq ?_))
    ring
  have d2 : fourSize a b (P + Q) ≤ M * ((5 + 3 * C) * σ) := by
    have e : P + Q = P - Q + (Q + Q) := by abel
    rw [e]
    have t1 := hS.add (P - Q) (Q + Q)
    have t2 := hS.add Q Q
    have t3 : (5 + C) * σ ^ 2 ≤ (5 + C) * σ := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC])
      rw [sq]
      exact mul_le_of_le_one_left hσ0 (by linarith only [hn])
    have t4 := mul_le_mul_of_nonneg_left t3 hM0
    linarith only [t1, t2, t4, d1, h3]
  refine (h0.trans (mul_le_mul d1 d2 (fourSize_nonneg ha hb _) (by positivity))).trans ?_
  have k3 : (5 + C) * (5 + 3 * C) ≤ (5 + 3 * C) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (by linarith only [hC])
  have k4 := mul_le_mul_of_nonneg_right k3 (by positivity : 0 ≤ M ^ 2 * σ ^ 3)
  linarith only [k4]

end Squares

/-! ## Section 5. The action of a level less its squares over four fields near the unit field -/

section Sums

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}

theorem cross_sum {κ : Type*} (S : Finset κ) (g : κ → Fin 4 → ℝ) :
    (cross fun i ↦ ∑ j ∈ S, g j i) = ∑ j ∈ S, cross (g j) := by
  unfold cross
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]

/-- **THE SUM OF SQUARES OVER FOUR FIELDS NEAR THE UNIT FIELD** against the squares of the linear
    parts, for all moves together. -/
theorem abs_cross_moveSum_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {C s : ℝ} (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hn0 : 1 ≤ n) (hn : ((17 * n : ℕ) : ℝ) * s ≤ 1 / 2)
    {V : Link4D N → Fin 4 → SU2Group} (hV : ∀ e, fourSize a b (quat4 (V e) - 1) ≤ s)
    {y : Link4D N → Fin 4 → ℍ} (hy : ∀ e, fourSize a b (y e) ≤ C * s)
    (hVy : ∀ e, fourSize a b (quat4 (V e) - 1 - y e) ≤ C * s ^ 2) :
    a * b * |(cross fun i ↦ moveSum (boxSquares w c) (fieldOf V i)) -
        cross fun i ↦ ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r,
          ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2| ≤
      4 * Fintype.card (Link4D N) * ((∑ r, (∑ q, |c r q|) ^ 2) *
        ((5 + 3 * C) ^ 2 * (((17 * n : ℕ) : ℝ) * s) ^ 3)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (5 + 3 * C) ^ 2 * (((17 * n : ℕ) : ℝ) * s) ^ 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → Bool) × Site4D N → α → ℝ, ∀ p r, g p r =
      (cross fun i ↦ ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2) -
        cross fun i ↦ ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h1 : ∀ p r, a * b * |g p r| ≤ (∑ q, |c r q|) ^ 2 * Y := fun p r ↦ by
    rw [hg, hY]
    exact abs_cross_row_le ha hb hC hs hn0 hn hV hy hVy p r
  have e1 : (cross fun i ↦ moveSum (boxSquares w c) (fieldOf V i)) =
      ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r, cross fun i ↦
        ‖boxRow w c (pullBack (isoMap p.1 p.2) (fieldOf V i)) r‖ ^ 2 := by
    unfold moveSum boxSquares
    rw [cross_sum]
    exact sum_congr rfl fun p _ ↦ cross_sum _ _
  have e2 : (cross fun i ↦ ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r,
      ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2) =
        ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r, cross fun i ↦
          ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2 := by
    rw [cross_sum]
    exact sum_congr rfl fun p _ ↦ cross_sum _ _
  have e3 : (cross fun i ↦ moveSum (boxSquares w c) (fieldOf V i)) -
      (cross fun i ↦ ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r,
        ‖rowForm w c p (fun e ↦ y e i) r‖ ^ 2) = ∑ p, ∑ r, g p r := by
    rw [e1, e2, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ (hg p r).symm
  have h2 : a * b * |∑ p, ∑ r, g p r| ≤
      ∑ _p : (Fin 4 → Bool) × Site4D N, ∑ r, (∑ q, |c r q|) ^ 2 * Y := by
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun p _ ↦ abs_sum_le_sum_abs _ _)) hab).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun r _ ↦ h1 p r
  have hcard : (Fintype.card ((Fin 4 → Bool) × Site4D N) : ℝ) = 4 * Fintype.card (Link4D N) := by
    have k1 : Fintype.card ((Fin 4 → Bool) × Site4D N) = 4 * Fintype.card (Link4D N) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      ring
    rw [k1, Nat.cast_mul]
    norm_num
  rw [e3, ← hY]
  refine h2.trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, hcard, ← sum_mul]

omit [∀ μ, NeZero (N μ)] [Fintype α] in
theorem rowForm_add (p : (Fin 4 → Bool) × Site4D N) (A A' : Link4D N → ℝ) (r : α) :
    rowForm w c p (fun e ↦ A e + A' e) r = rowForm w c p A r + rowForm w c p A' r := by
  have h1 := rowForm_map w c (LinearMap.fst ℝ ℝ ℝ) p (fun e ↦ (A e, A' e)) r
  have h2 := rowForm_map w c (LinearMap.snd ℝ ℝ ℝ) p (fun e ↦ (A e, A' e)) r
  have h3 := rowForm_map w c (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) p
    (fun e ↦ (A e, A' e)) r
  exact h3.trans (congrArg₂ (· + ·) h1.symm h2.symm)

omit [∀ μ, NeZero (N μ)] [Fintype α] in
theorem rowForm_smul (p : (Fin 4 → Bool) × Site4D N) (t : ℝ) (A : Link4D N → ℝ) (r : α) :
    rowForm w c p (fun e ↦ t * A e) r = t * rowForm w c p A r := by
  have h := rowForm_map w c (LinearMap.mulLeft ℝ t) p A r
  simpa only [LinearMap.mulLeft_apply] using h

/-- The bilinear form of the sum of the squares of the rows. -/
def rowPair (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (x y : Link4D N × Fin dim2 → ℝ) : ℝ :=
  ∑ k, ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r,
    rowForm w c p (fun e ↦ x (e, k)) r * rowForm w c p (fun e ↦ y (e, k)) r

theorem rowPair_add (x x' y : Link4D N × Fin dim2 → ℝ) :
    rowPair w c (x + x') y = rowPair w c x y + rowPair w c x' y := by
  unfold rowPair
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← add_mul]
  exact congrArg (· * _) (rowForm_add p (fun e ↦ x (e, k)) (fun e ↦ x' (e, k)) r)

theorem rowPair_smul (t : ℝ) (x y : Link4D N × Fin dim2 → ℝ) :
    rowPair w c (t • x) y = t * rowPair w c x y := by
  have h1 : ∀ (k : Fin dim2) (p : (Fin 4 → Bool) × Site4D N) (r : α),
      rowForm w c p (fun e ↦ (t • x) (e, k)) r = t * rowForm w c p (fun e ↦ x (e, k)) r :=
    fun k p r ↦ rowForm_smul p t (fun e ↦ x (e, k)) r
  unfold rowPair
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [h1, mul_assoc]

theorem rowPair_symm (x y : Link4D N × Fin dim2 → ℝ) : rowPair w c x y = rowPair w c y x :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem rowPair_self (y : Link4D N × Fin dim2 → ℝ) :
    rowPair w c y y = ∑ k, rowEnergy w c fun e ↦ y (e, k) :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (sq _).symm

/-- The squares of the coordinates of a point whose links have bounded coordinates. -/
theorem sum_sq_points_le {t B : ℝ} (ht : 0 ≤ t) {y : Link4D N × Fin dim2 → ℝ}
    (h : ∀ e, t * ‖linkPart y e‖ ≤ B) :
    ∑ i, (t * y i) ^ 2 ≤ B ^ 2 * Fintype.card (Link4D N) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ e, ∑ k, (t * y (e, k)) ^ 2 ≤ B ^ 2 := by
    intro e
    have h2 : ∑ k, (t * y (e, k)) ^ 2 = (t * ‖linkPart y e‖) ^ 2 := by
      rw [mul_pow, norm_sq_linkPart, mul_sum]
      exact sum_congr rfl fun k _ ↦ mul_pow _ _ _
    rw [h2]
    exact pow_le_pow_left₀ (mul_nonneg ht (norm_nonneg _)) (h e) 2
  refine (sum_le_sum fun e _ ↦ h1 e).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **FOUR FIELDS WHOSE LINKS ARE FOUR POINTS OF THE CHART WITH THE SIZE `X`.** -/
theorem fourPoints_of_links {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : Fin 4 → Link4D N × Fin dim2 → ℝ}
    (h : ∀ e, fourSize a b (fun k ↦ linkPart (z k) e) ≤ X) :
    FourPoints a b X (X ^ 2 * Fintype.card (Link4D N)) z where
  sup k i := by
    have h1 : ‖linkPart (z k) i.1‖ ≤ X :=
      (norm_le_topOf (fun k ↦ linkPart (z k) i.1) k).trans
        ((topOf_le_fourSize ha hb _).trans (h i.1))
    refine (abs_le_of_sq_le_sq ?_ (norm_nonneg (linkPart (z k) i.1))).trans h1
    rw [norm_sq_linkPart]
    exact single_le_sum (f := fun j ↦ z k (i.1, j) ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i.2)
  sq k := by
    have h1 := sum_sq_points_le (t := 1) (B := X) zero_le_one (y := z k) fun e ↦ by
      rw [one_mul]
      exact (norm_le_topOf (fun k ↦ linkPart (z k) e) k).trans
        ((topOf_le_fourSize ha hb _).trans (h e))
    simpa only [one_mul] using h1
  first := sum_sq_points_le ha (y := fun i ↦ z 1 i - z 0 i) fun e ↦
    (mul_le_mul_of_nonneg_left (le_max_left ‖linkPart (z 1) e - linkPart (z 0) e‖ _) ha).trans
      ((first_le_fourSize ha hb fun k ↦ linkPart (z k) e).trans (h e))
  second := sum_sq_points_le hb (y := fun i ↦ z 2 i - z 0 i) fun e ↦
    (mul_le_mul_of_nonneg_left (le_max_left ‖linkPart (z 2) e - linkPart (z 0) e‖ _) hb).trans
      ((second_le_fourSize ha hb fun k ↦ linkPart (z k) e).trans (h e))
  both := sum_sq_points_le (mul_nonneg ha hb) (y := cross z) fun e ↦
    (cross_le_fourSize ha hb fun k ↦ linkPart (z k) e).trans (h e)

/-- **THE ACTION OF A LEVEL LESS ITS SUM OF SQUARES HAS SMALL SECOND DIFFERENCES NEAR THE UNIT
    FIELD.** Let no gauge transformation change `F`, let the rows of its second derivatives in the
    chart of the unit field change by at most `h s` over the box with the half side `s`, and let
    their form at the unit field be the quadratic form of the squares up to `ε`. Then over four
    fields of the size `s ≤ s₀` near the unit, for all weights of the two differences, the second
    difference of `F` less the squares is at most `(6 C ^ 2 ε + H s) s ^ 2` over the product of the
    weights for each link; `C` is the number of the chart, and `H` reads `h`, the weights of the
    rows and the side of their box. -/
theorem smallFour_sub_squares {C ρ₀ : ℝ} (hC1 : 1 ≤ C) (hC : FourCoordinates C ρ₀)
    {F : (Link4D N → SU2Group) → ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V) {R h ε : ℝ}
    (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s)
    (h0 : 0 ≤ h) (hε0 : 0 ≤ ε)
    (hq : ∀ y : Link4D N × Fin dim2 → ℝ, |∑ i, ∑ j,
      hess (fun z : Link4D N × Fin dim2 → ℝ ↦ F (unitChart z)) 0 i j * (y i * y j) -
        ∑ k, rowEnergy w c fun e ↦ y (e, k)| ≤ ε * ∑ i, y i ^ 2)
    {s₀ : ℝ} (hs1 : s₀ ≤ 1) (hsρ : 3 * s₀ ≤ ρ₀) (hR0 : 0 ≤ R) (hR : 5 * (C * s₀) ≤ R)
    (hρ : 3 / 2 * s₀ < frobLogRadius su2Subgroup isClosed_su2Subgroup) (hn0 : 1 ≤ n)
    (hn : ((17 * n : ℕ) : ℝ) * s₀ ≤ 1 / 2) :
    SmallFour (fun V ↦ F V - moveSum (boxSquares w c) V) (6 * C ^ 2 * ε)
      (33 * h * C ^ 3 +
        4 * (∑ r, (∑ q, |c r q|) ^ 2) * (5 + 3 * C) ^ 2 * ((17 * n : ℕ) : ℝ) ^ 3) s₀ := by
  classical
  intro V a b s ha hb hs hss hV
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  -- the coordinates of the four fields
  have hV1 : ∀ k e, ‖quat (fieldOf V k e) - 1‖ ≤ s := fun k e ↦
    (norm_le_topOf (quat4 (V e) - 1) k).trans ((topOf_le_fourSize ha.le hb.le _).trans (hV e))
  choose z hz hz2 using fun k ↦ exists_unitChart (hV1 k)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hss (by norm_num)) hρ)
  have hx0 : ∀ e k, ‖linkPart (z k) e‖ ≤ ρ₀ := by
    intro e k
    refine le_trans (le_of_sq_le_sq ?_ (by positivity : 0 ≤ 3 * s)) (le_trans ?_ hsρ)
    · rw [norm_sq_linkPart]
      exact hz2 k e
    · exact mul_le_mul_of_nonneg_left hss (by norm_num)
  have hx1 : ∀ e, (fun k ↦ dev (chartE (linkPart (z k) e))) = quat4 (V e) - 1 := by
    intro e
    funext k
    have h1 : chartE (linkPart (z k) e) = V e k := congrFun (hz k) e
    rw [h1]
    rfl
  have hx : ∀ e, fourSize a b (fun k ↦ linkPart (z k) e) ≤ C * s ∧
      fourSize a b (fun k ↦ dev (chartE (linkPart (z k) e)) - chartLin (linkPart (z k) e)) ≤
        C * s ^ 2 := by
    intro e
    have h1 : fourSize a b (fun k ↦ dev (chartE (linkPart (z k) e))) ≤ s := by
      rw [hx1 e]
      exact hV e
    exact hC (fun k ↦ linkPart (z k) e) a b s ha.le hb.le (hss.trans hs1) (hx0 e) h1
  have hCs : 0 ≤ C * s := mul_nonneg hC0 hs
  have hCsR : 5 * (C * s) ≤ R :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hss hC0) (by norm_num)).trans hR
  have hfp := fourPoints_of_links ha.le hb.le fun e ↦ (hx e).1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (Link4D N) := ⟨_, rfl⟩
  rw [← hD] at hfp ⊢
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact Nat.cast_nonneg _
  obtain ⟨f, hf⟩ : ∃ f : (Link4D N × Fin dim2 → ℝ) → ℝ, f = fun z ↦ F (unitChart z) := ⟨_, rfl⟩
  have hd0 : fderiv ℝ f 0 = 0 := by
    rw [hf]
    exact fderiv_unit_eq_zero hg ((hd 0 fun i ↦ by
      rw [Pi.zero_apply, abs_zero]
      exact hR0).differentiableAt two_ne_zero)
  rw [← hf] at hd hq
  simp only [← hf] at hh
  -- the part beyond the second order
  have m1 := abs_cross_sub_form_le hd hd0 hh h0 ha hb hCs hCsR hfp
  -- the two quadratic forms
  obtain ⟨B, hB⟩ : ∃ B : (Link4D N × Fin dim2 → ℝ) → (Link4D N × Fin dim2 → ℝ) → ℝ,
      ∀ x y, B x y = form (hess f 0) x y - rowPair w c x y := ⟨_, fun _ _ ↦ rfl⟩
  have hsy : ∀ i j, hess f 0 i j = hess f 0 j i := hess_symm (hd 0 fun i ↦ by
    rw [Pi.zero_apply, abs_zero]
    exact hR0)
  have m2 := abs_cross_quad_le (B := B) (ε := ε)
    (fun x y z ↦ by
      rw [hB, hB, hB, form_add_left, rowPair_add]
      ring)
    (fun t x y ↦ by
      rw [hB, hB, form_smul_left, rowPair_smul]
      ring)
    (fun x y ↦ by rw [hB, hB, form_symm hsy x y, rowPair_symm x y])
    (fun y ↦ by
      rw [hB, rowPair_self]
      exact hq y) hε0 ha hb hfp
  -- the squares
  have m3 := abs_cross_moveSum_le (w := w) (c := c) ha.le hb.le hC0 hs hn0
    ((mul_le_mul_of_nonneg_left hss (Nat.cast_nonneg _)).trans hn) hV
    (y := fun e k ↦ chartLin (linkPart (z k) e))
    (fun e ↦ by
      have h1 := fourSize_linear_le ha.le hb.le chartLin (k := 1)
        (fun x ↦ (norm_chartLin_le x).trans (le_of_eq (one_mul _).symm)) zero_le_one
        fun k ↦ linkPart (z k) e
      rw [one_mul] at h1
      exact h1.trans (hx e).1)
    (fun e ↦ by
      rw [← hx1 e]
      exact (hx e).2)
  rw [← hD] at m3
  -- the sum
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → ℝ, A = fun k ↦ f (z k) - 1 / 2 * form (hess f 0) (z k) (z k) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin 4 → ℝ, G = fun k ↦ B (z k) (z k) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → ℝ, S = fun k ↦ moveSum (boxSquares w c) (fieldOf V k) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → ℝ, T = fun k ↦ ∑ p : (Fin 4 → Bool) × Site4D N, ∑ r,
      ‖rowForm w c p (fun e ↦ chartLin (linkPart (z k) e)) r‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ r, (∑ q, |c r q|) ^ 2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ((17 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have m1' : a * b * |cross A| ≤ 33 * (h * (C * s) * ((C * s) ^ 2 * D)) := by
    rw [hA]
    exact m1
  have m2' : a * b * |cross G| ≤ 11 * (ε * ((C * s) ^ 2 * D)) := by
    rw [hG]
    exact m2
  have m3' : a * b * |cross S - cross T| ≤
      4 * D * (W * ((5 + 3 * C) ^ 2 * (ν * s) ^ 3)) := by
    rw [hS, hT, hW, hν]
    exact m3
  have e1 : ∀ k, F (fieldOf V k) - moveSum (boxSquares w c) (fieldOf V k) =
      A k + 1 / 2 * G k - (S k - T k) := by
    intro k
    have h1 : f (z k) = F (fieldOf V k) := by
      rw [hf]
      exact congrArg F (hz k)
    have h2 : T k = 1 / 2 * rowPair w c (z k) (z k) := by
      rw [hT, rowPair_self]
      exact sum_sq_rowForm_chart (z k)
    have h3 : G k = form (hess f 0) (z k) (z k) - rowPair w c (z k) (z k) := by
      rw [hG]
      exact hB _ _
    have h4 : A k = f (z k) - 1 / 2 * form (hess f 0) (z k) (z k) := by rw [hA]
    have h5 : S k = moveSum (boxSquares w c) (fieldOf V k) := by rw [hS]
    rw [h2, h3, ← h1, h4, h5]
    ring
  have e2 : crossOf (fun V ↦ F V - moveSum (boxSquares w c) V) V =
      cross A + 1 / 2 * cross G - (cross S - cross T) := by
    change F (fieldOf V 0) - moveSum (boxSquares w c) (fieldOf V 0) -
      (F (fieldOf V 1) - moveSum (boxSquares w c) (fieldOf V 1)) -
        (F (fieldOf V 2) - moveSum (boxSquares w c) (fieldOf V 2)) +
          (F (fieldOf V 3) - moveSum (boxSquares w c) (fieldOf V 3)) = _
    rw [e1, e1, e1, e1]
    unfold cross
    ring
  have hab : 0 ≤ a * b := (mul_pos ha hb).le
  have m4 : |cross A + 1 / 2 * cross G - (cross S - cross T)| ≤
      |cross A| + 1 / 2 * |cross G| + |cross S - cross T| := by
    have t1 := abs_sub (cross A + 1 / 2 * cross G) (cross S - cross T)
    have t2 := abs_add_le (cross A) (1 / 2 * cross G)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
    linarith only [t1, t2]
  have m5 := mul_le_mul_of_nonneg_left m4 hab
  have m6 : 0 ≤ ε * ((C * s) ^ 2 * D) := by positivity
  rw [e2, ← hW, ← hν]
  refine m5.trans ?_
  linarith only [m1', m2', m3', m6]

end Sums

end

end Aperanton.TheActionOfALevelLessItsSquaresHasSmallSecondDifferencesNearTheUnitField4D
