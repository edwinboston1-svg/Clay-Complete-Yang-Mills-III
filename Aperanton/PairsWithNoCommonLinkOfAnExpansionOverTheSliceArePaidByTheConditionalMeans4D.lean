/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentredFormOfAnExpansionFromItsNearPairsAndTheVariancesOfTheConditionalMeans4D
import Aperanton.MeanOverTheFourLinksOfASquareOfTheSliceTheLinksOffItGiven4D

/-!
# The pairs with no common link of an expansion over the slice are paid by the conditional means

Namespace `Aperanton.PairsWithNoCommonLinkPaidByConditionalMeans4D`.

WHAT IT BINDS. `cenForm (sliceHaar3D G M) (spatW G w) ℓ ℓ` at a kernel `∑ a_i F_i(V) F_i(W)`
over continuous functions `F_i` of the links of the slice, `a_i ≥ 0`: the centred form of an
expansion of the layer under the law of the slice with the weight `w` of the planes. `wcov` is
the covariance under that law in the units `q²`, `condList G w l X` the mean of `X` over the
links of the list `l` with every other link given (root 1997).

WHAT IT PROVES.
* `wint_finset_sum`, `wcov_comm`, `wcov_sum_right`, `wcov_sum_sum`: the covariance under a
  weight is symmetric and linear over finite sums.
* `wcov_self_nonneg`, `wcov_sq_le`: `0 ≤ wcov f f` and THE CAUCHY-SCHWARZ INEQUALITY
  `wcov f g ² ≤ wcov f f · wcov g g`, for a continuous weight `ρ ≥ 0` on a compact space.
* `sum_mul_wcov_sq_le`: `(∑ c_j wcov(y, F_j))² ≤ wcov(y, y) ∑ c_j c_k wcov(F_j, F_k)`: the
  hypothesis `hCS` of root 2430 for `Y i j = wcov(y_i, F_j)` and
  `n i = wcov(y_i, y_i)`.
* `cenForm_rankOne_sum_le_near_add_of_means`: for continuous `y_i` with
  `wcov(F_i, F_j) = wcov(y_i, F_j)` at every far pair, the centred form of `∑ a_i F_i ⊗ F_i` is
  at most its sum over the pairs that are not far plus its square root times
  `∑ a_i wcov(y_i, y_i)`.
* `wcov_condList_of_free`: THE MEAN OVER THE LINKS OF A LIST PAYS A FUNCTION FREE OF THEM. For
  continuous `X` and `Φ` on the slice with `Φ` free of the links of `l`:
  `wcov X Φ = wcov (condList G w l X) Φ`.
* `cenForm_slice_le_near_add_condList`: THE STATEMENT. Lists `l i` of links and a relation `far`
  with `F_j` free of the links of `l i` at every far pair `(i, j)`: the centred form of
  `∑ a_i F_i ⊗ F_i` under the law of the slice is at most
  `(the sum of a_i a_j wcov(F_i, F_j)² over the pairs that are not far) +
  √(the centred form) · ∑ a_i wcov(condList (l i) F_i, condList (l i) F_i)`.

THE ROW. Root 2430 holds the statement for numbers with the Cauchy-Schwarz
inequality as a hypothesis. Here the hypothesis is proved for the covariance under a weight,
and the equality at the far pairs is the integral identity of the mean over a list of links
(`integral_condList`, root 1997). With `l i` the links that `F_i` reads and `far i j` the
relation "no link of `l i` is read by `F_j`", the last factor is the sum of `a_i` times the
variance, in the units `q²`, of the mean of `F_i` over its own links with every other link
given.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE. No constant: the statement is the one of
root 2430 with `n i = q²` times the variance of the conditional mean. That
variance is at most the square of half the range of the conditional mean over the outside
fields; for the closed walks of six links of the slice of side four at the window of the
second rung it reads below `0.001` in sampling runs
(`hand_20261210b/proofplan_1219/ro/hex/READINGS.md`; readings, no bounds).

THE CONTROLS. With every list empty `condList G w [] X = X`, `far` may be any relation with
`wcov(F_i, F_j)` unchanged, and the last factor is `∑ a_i wcov(F_i, F_i)`: the statement then
holds with the trace in the place of the conditional means. With `Φ` constant
`wcov_condList_of_free` reads `0 = 0`.

THE FIELD IT WORKS TOWARDS. The hypothesis `hrest` of
`su2_second_rung_from_tenth_of_rest_classes_at` (root 2405): the centred form of the rest of the
layer of SU(2) over the slice of side four.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairsWithNoCommonLinkPaidByConditionalMeans4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D

noncomputable section

/-! ## Section 1. The covariance under a weight -/

/-- A real quadratic that is nonnegative everywhere has a nonpositive discriminant. -/
theorem sq_le_mul_of_forall_nonneg {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) : b ^ 2 ≤ a * c := by
  have hd : discrim c (2 * b) a ≤ 0 :=
    discrim_le_zero fun s ↦ by
      have h1 := h s
      have e : c * (s * s) + 2 * b * s + a = a + 2 * s * b + s ^ 2 * c := by ring
      rw [e]
      exact h1
  unfold discrim at hd
  nlinarith [hd]

/-- The covariance under a weight is symmetric. -/
theorem wcov_comm {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ f g : X → ℝ) :
    wcov μ ρ f g = wcov μ ρ g f := by
  have e : (fun x ↦ f x * g x) = fun x ↦ g x * f x := by
    funext x
    exact mul_comm _ _
  simp only [wcov]
  rw [e]
  ring

section Weight

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral under a weight of a finite sum of continuous functions. -/
theorem wint_finset_sum {ρ : X → ℝ} (hρ : Continuous ρ) {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    wint μ ρ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, wint μ ρ (f i) := by
  unfold wint
  have e : ∀ x, ρ x * ∑ i ∈ s, f i x = ∑ i ∈ s, ρ x * f i x := fun x ↦ Finset.mul_sum _ _ _
  simp_rw [e]
  exact integral_finsetSum s fun i _ ↦
    (hρ.mul (hf i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The covariance under a weight is linear in its second argument over finite sums. -/
theorem wcov_sum_right {ρ : X → ℝ} (hρ : Continuous ρ) {f : X → ℝ} (hf : Continuous f)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) :
    wcov μ ρ f (fun x ↦ ∑ j ∈ s, c j * F j x) = ∑ j ∈ s, c j * wcov μ ρ f (F j) := by
  have e1 : (fun x ↦ f x * ∑ j ∈ s, c j * F j x) =
      fun x ↦ ∑ j ∈ s, c j * (f x * F j x) := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : wint μ ρ (fun x ↦ ∑ j ∈ s, c j * (f x * F j x)) =
      ∑ j ∈ s, c j * wint μ ρ (fun x ↦ f x * F j x) := by
    rw [wint_finset_sum μ hρ s (fun j x ↦ c j * (f x * F j x))
      fun j ↦ continuous_const.mul (hf.mul (hF j))]
    exact Finset.sum_congr rfl fun j _ ↦ wint_const_mul μ ρ (c j) fun x ↦ f x * F j x
  have h2 : wint μ ρ (fun x ↦ ∑ j ∈ s, c j * F j x) = ∑ j ∈ s, c j * wint μ ρ (F j) := by
    rw [wint_finset_sum μ hρ s (fun j x ↦ c j * F j x) fun j ↦ continuous_const.mul (hF j)]
    exact Finset.sum_congr rfl fun j _ ↦ wint_const_mul μ ρ (c j) (F j)
  simp only [wcov]
  rw [e1, h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The covariance under a weight of a finite sum with itself. -/
theorem wcov_sum_sum {ρ : X → ℝ} (hρ : Continuous ρ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) :
    wcov μ ρ (fun x ↦ ∑ j ∈ s, c j * F j x) (fun x ↦ ∑ j ∈ s, c j * F j x) =
      ∑ j ∈ s, ∑ k ∈ s, c j * c k * wcov μ ρ (F j) (F k) := by
  have hg : Continuous fun x ↦ ∑ j ∈ s, c j * F j x :=
    continuous_finsetSum s fun j _ ↦ continuous_const.mul (hF j)
  have h : ∀ k, wcov μ ρ (fun x ↦ ∑ j ∈ s, c j * F j x) (F k) =
      ∑ j ∈ s, c j * wcov μ ρ (F j) (F k) := fun k ↦ by
    rw [wcov_comm μ ρ _ (F k), wcov_sum_right μ hρ (hF k) s c F hF]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [wcov_comm μ ρ (F k) (F j)]
  rw [wcov_sum_right μ hρ hg s c F hF]
  have h3 : ∑ k ∈ s, c k * wcov μ ρ (fun x ↦ ∑ j ∈ s, c j * F j x) (F k) =
      ∑ k ∈ s, ∑ j ∈ s, c j * c k * wcov μ ρ (F j) (F k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [h k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h3]
  exact Finset.sum_comm

/-- The covariance of a continuous function with itself under a weight `ρ ≥ 0` is nonnegative. -/
theorem wcov_self_nonneg {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {f : X → ℝ}
    (hf : Continuous f) : 0 ≤ wcov μ ρ f f := by
  have h := wint_sq_le μ hρ hρ0 hf
  rw [sq] at h
  simp only [wcov]
  linarith

/-- **The Cauchy-Schwarz inequality of the covariance under a weight.** -/
theorem wcov_sq_le {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    wcov μ ρ f g ^ 2 ≤ wcov μ ρ f f * wcov μ ρ g g := by
  have key : ∀ s : ℝ,
      0 ≤ wcov μ ρ f f + 2 * s * wcov μ ρ f g + s ^ 2 * wcov μ ρ g g := by
    intro s
    have hh : Continuous fun x ↦ f x + s * g x := hf.add (continuous_const.mul hg)
    have h0 := wcov_self_nonneg μ hρ hρ0 hh
    have e : (fun x ↦ (f x + s * g x) * (f x + s * g x)) =
        fun x ↦ f x * f x + (2 * s * (f x * g x) + s ^ 2 * (g x * g x)) := by
      funext x
      ring
    have cff : Continuous fun x ↦ f x * f x := hf.mul hf
    have c1 : Continuous fun x ↦ 2 * s * (f x * g x) := continuous_const.mul (hf.mul hg)
    have c2 : Continuous fun x ↦ s ^ 2 * (g x * g x) := continuous_const.mul (hg.mul hg)
    have c3 : Continuous fun x ↦ 2 * s * (f x * g x) + s ^ 2 * (g x * g x) := c1.add c2
    have e1 : wint μ ρ (fun x ↦ (f x + s * g x) * (f x + s * g x)) =
        wint μ ρ (fun x ↦ f x * f x) + (2 * s * wint μ ρ (fun x ↦ f x * g x) +
          s ^ 2 * wint μ ρ (fun x ↦ g x * g x)) := by
      rw [e, wint_add μ hρ cff c3, wint_add μ hρ c1 c2, wint_const_mul, wint_const_mul]
    have csg : Continuous fun x ↦ s * g x := continuous_const.mul hg
    have e2 : wint μ ρ (fun x ↦ f x + s * g x) = wint μ ρ f + s * wint μ ρ g := by
      rw [wint_add μ hρ hf csg, wint_const_mul]
    simp only [wcov] at h0 ⊢
    rw [e1, e2] at h0
    nlinarith [h0]
  exact sq_le_mul_of_forall_nonneg key

/-- The Cauchy-Schwarz inequality of the covariance of a function `y` against a finite family:
`(∑ c_j wcov(y, F_j))² ≤ wcov(y, y) ∑ c_j c_k wcov(F_j, F_k)`. -/
theorem sum_mul_wcov_sq_le {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {y : X → ℝ}
    (hy : Continuous y) {ι : Type*} [Fintype ι] (c : ι → ℝ) (F : ι → X → ℝ)
    (hF : ∀ i, Continuous (F i)) :
    (∑ j, c j * wcov μ ρ y (F j)) ^ 2 ≤
      wcov μ ρ y y * ∑ j, ∑ k, c j * c k * wcov μ ρ (F j) (F k) := by
  have hg : Continuous fun x ↦ ∑ j, c j * F j x :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hF j)
  have h := wcov_sq_le μ hρ hρ0 hy hg
  rw [wcov_sum_right μ hρ hy Finset.univ c F hF, wcov_sum_sum μ hρ Finset.univ c F hF] at h
  exact h

/-- **The centred form of an expansion from its near pairs and functions that pay the far
pairs.** For a kernel `∑ a_i F_i(x) F_i(y)` with `a_i ≥ 0` and continuous `y_i` with
`wcov(F_i, F_j) = wcov(y_i, F_j)` at every far pair: the centred form is at most its sum over
the pairs that are not far plus its own square root times `∑ a_i wcov(y_i, y_i)`. -/
theorem cenForm_rankOne_sum_le_near_add_of_means [SecondCountableTopology X] {ρ : X → ℝ}
    (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {ι : Type*} [Fintype ι] (far : ι → ι → Prop)
    [DecidableRel far] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (F : ι → X → ℝ)
    (hF : ∀ i, Continuous (F i)) (y : ι → X → ℝ) (hy : ∀ i, Continuous (y i))
    (hfar : ∀ i j, far i j → wcov μ ρ (F i) (F j) = wcov μ ρ (y i) (F j)) :
    cenForm μ ρ (fun x z ↦ ∑ i, a i * (F i x * F i z))
        (fun x z ↦ ∑ i, a i * (F i x * F i z)) ≤
      (∑ i, ∑ j, if far i j then 0 else a i * a j * wcov μ ρ (F i) (F j) ^ 2) +
        Real.sqrt (cenForm μ ρ (fun x z ↦ ∑ i, a i * (F i x * F i z))
          (fun x z ↦ ∑ i, a i * (F i x * F i z))) * ∑ i, a i * wcov μ ρ (y i) (y i) :=
  cenForm_rankOne_sum_le_near_add μ hρ far a ha F hF (fun i j ↦ wcov μ ρ (y i) (F j))
    (fun i ↦ wcov μ ρ (y i) (y i)) (fun i ↦ wcov_self_nonneg μ hρ hρ0 (hy i)) hfar
    fun i c ↦ sum_mul_wcov_sq_le μ hρ hρ0 (hy i) c F hF

end Weight

/-! ## Section 2. The law of the slice and the mean over a list of links -/

section Slice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean over the links of a list pays a function free of them.** For continuous `X` and
`Φ` on the slice with `Φ` free of the links of the list `l`: the covariance of `X` and `Φ` under
the law of the slice is the covariance of `condList G w l X` and `Φ`. -/
theorem wcov_condList_of_free {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) (l : List (Link3D M)) {X Φ : (Link3D M → G) → ℝ}
    (hX : Continuous X) (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ l, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V) :
    wcov (sliceHaar3D G M) (spatW G w) X Φ =
      wcov (sliceHaar3D G M) (spatW G w) (condList G w l X) Φ := by
  have h1 : wint (sliceHaar3D G M) (spatW G w) (fun V ↦ X V * Φ V) =
      wint (sliceHaar3D G M) (spatW G w) (fun V ↦ condList G w l X V * Φ V) := by
    have h := integral_condList G hw hpos l hX hΦc hΦ
    unfold wint
    have e1 : ∀ V : Link3D M → G, spatW G w V * (X V * Φ V) = X V * Φ V * spatW G w V :=
      fun V ↦ by ring
    have e2 : ∀ V : Link3D M → G, spatW G w V * (condList G w l X V * Φ V) =
        condList G w l X V * Φ V * spatW G w V := fun V ↦ by ring
    simp_rw [e1, e2]
    exact h
  have h2 : wint (sliceHaar3D G M) (spatW G w) X =
      wint (sliceHaar3D G M) (spatW G w) (condList G w l X) := by
    have h := integral_condList G hw hpos l hX
      (continuous_const : Continuous fun _ : Link3D M → G ↦ (1 : ℝ)) fun _ _ _ _ ↦ rfl
    simp only [mul_one] at h
    unfold wint
    have e1 : ∀ V : Link3D M → G, spatW G w V * X V = X V * spatW G w V :=
      fun V ↦ mul_comm _ _
    have e2 : ∀ V : Link3D M → G, spatW G w V * condList G w l X V =
        condList G w l X V * spatW G w V := fun V ↦ mul_comm _ _
    simp_rw [e1, e2]
    exact h
  simp only [wcov]
  rw [h1, h2]

/-- **The pairs with no common link of an expansion over the slice are paid by the conditional
means.** Continuous functions `F_i` of the links of the slice, coefficients `a_i ≥ 0`, lists
`l i` of links and a relation `far` with `F_j` free of the links of `l i` at every far pair
`(i, j)`: the centred form of `∑ a_i F_i ⊗ F_i` under the law of the slice is at most the sum
of `a_i a_j wcov(F_i, F_j)²` over the pairs that are not far plus its own square root times the
sum of `a_i` times the covariance with itself of the mean of `F_i` over the links of `l i`. -/
theorem cenForm_slice_le_near_add_condList {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) {ι : Type*} [Fintype ι] (far : ι → ι → Prop)
    [DecidableRel far] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (F : ι → (Link3D M → G) → ℝ)
    (hF : ∀ i, Continuous (F i)) (l : ι → List (Link3D M))
    (hfree : ∀ i j, far i j → ∀ e ∈ l i, ∀ (V : Link3D M → G) (x : G),
      F j (Function.update V e x) = F j V) :
    cenForm (sliceHaar3D G M) (spatW G w) (fun V W ↦ ∑ i, a i * (F i V * F i W))
        (fun V W ↦ ∑ i, a i * (F i V * F i W)) ≤
      (∑ i, ∑ j, if far i j then 0 else
          a i * a j * wcov (sliceHaar3D G M) (spatW G w) (F i) (F j) ^ 2) +
        Real.sqrt (cenForm (sliceHaar3D G M) (spatW G w)
          (fun V W ↦ ∑ i, a i * (F i V * F i W))
          (fun V W ↦ ∑ i, a i * (F i V * F i W))) *
          ∑ i, a i * wcov (sliceHaar3D G M) (spatW G w) (condList G w (l i) (F i))
            (condList G w (l i) (F i)) := by
  have hWpos : ∀ V : Link3D M → G, 0 < spatW G w V := fun V ↦
    Finset.prod_pos fun p _ ↦ hpos _ _
  exact cenForm_rankOne_sum_le_near_add_of_means (sliceHaar3D G M) (continuous_spatW G hw)
    (fun V ↦ (hWpos V).le) far a ha F hF (fun i ↦ condList G w (l i) (F i))
    (fun i ↦ continuous_condList G hw hpos (l i) (hF i))
    fun i j hij ↦ wcov_condList_of_free G hw hpos (l i) (hF i) (hF j) (hfree i j hij)

end Slice

end

end Aperanton.PairsWithNoCommonLinkPaidByConditionalMeans4D
