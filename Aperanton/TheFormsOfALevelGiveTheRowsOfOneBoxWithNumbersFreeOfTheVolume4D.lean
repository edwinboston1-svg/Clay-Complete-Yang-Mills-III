/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
import Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
import Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
import Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
import Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
import Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
import Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D
/-!
# The forms of a level give the rows of one box, with numbers free of the volume

Namespace `Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D`.

## What it binds

`LevelForms W x δ C`: a finite family of linear forms `W b` of the real link fields of a torus, each
with a site `x b`. They do not see gradients; for every link the squares of their numbers at it,
with the weights `exp (δ d)` for the distance `d`, add up to at most `C`; and the square of a
plaquette is at most `C` times the sum of their squares with the weights `exp (- δ d)`. The curls of
the finest field and the currents of all levels between, as functions of a coarse field, are such a
family. `levelRows` are the numbers of each form at the inner links of the box with the half side
`m₀` round its site, all placed in one box at the origin, times the number `s₀` with `s₀ ^ 2` one
over the number of the moves of the torus.

## What it proves

1. `lt_dist_of_off_box`, `card_strips_le`: a link off the box is farther than `m₀` from its middle,
   and the number of the plaquettes between the middle and a link of the box is at most four times
   the distance.
2. `sum_sq_form_le`, `sum_sq_off_le`: the squares of all forms are at most a number times the square
   of the field, and the numbers off the boxes are small.
3. `sum_sq_rows_sub_le`, `abs_rowEnergy_sub_le`: THE QUADRATIC FORM OF THE ROWS IS THE MEAN OVER ALL
   MOVES of the squares of the forms at the moved field, up to any small share of it and `rowError`
   times the square of the field.
4. `sees_of_levelForms`: THE ROWS SEE EVERY PLAQUETTE (`SeesPlaquette`), with the weights
   `nearWeight` over the moves near it and `seeError` times the square of the field.
5. `sum_nearWeight_plaq_le`, `sum_nearWeight_sq_le`, `sum_sq_sum_abs_le`, `sum_sq_mass_le`: THE
   NUMBERS that the comparison of two clean fields asks for, all free of the volume and of the box.

## The proof

The mean over all moves makes the quadratic form invariant whatever the family is, and the
translations among the moves carry the lower bound for one plaquette. All sums are taken with the
weights of the distance by the inequality of Cauchy and Schwarz. The errors of the boxes are summed
over the moves as one field of vectors (set 1222tr), so the volume cancels against `s₀ ^ 2`.

## The row

The comparison of the actions of two clean fields (set 1222tp) takes rows of one box, weights for
each plaquette, and four numbers. This module makes them from the forms of a level.

## The constants at the values the hypotheses force

With `δ` and `C` absolute, as for a chain of block averages, `192 C shell δ` and `massNumber δ C`
are absolute. `rowError` and `seeError` are `m₀ ^ 2 exp (- δ m₀ / 2)` and `exp (- δ k)` up to
absolute numbers: with `m₀` and `k` the cube of the square root of the logarithm of the coupling
they are below every power of the coupling.

## The controls

For the family of all curls of single plaquettes, each at its corner, the rows are the plaquettes
themselves, and all numbers are those of one plaquette. The forged claim says that the masses of the
rows are zero.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`lt_dist_of_off_box`; `le_torusCoordDist`; `steps_le_dist`; `mid`; `card_strips_le`; `shell`;
`shell_nonneg`; `sum_exp_sites_le`; `sum_exp_links_le`; `LevelForms`; `fallOf`; `fallOf_nonneg`;
`forms_nonneg`; `sum_fallOf_le`; `sq_eq_exp_mul`; `sq_sum_abs_le`; `sum_sq_form_le`; `offNumber`;
`offNumber_nonneg`; `sum_sq_off_le`; `levelRows`; `starts`; `placedForm`; `rowError`;
`rowError_nonneg`; `sum_sq_rows_sub_le`; `sum_sq_placed_eq`; `card_moves`; `sum_sq_placed_le`;
`abs_sum_sq_sub_le`; `moveMean`; `rowEnergy_eq`; `abs_rowEnergy_sub_le`; `rowEnergy_le`;
`moveField_translate`; `plaqSum_translate`; `dist_translate`; `torusCoordDist_le`; `centre`;
`dist_centre_le`; `mem_nearMoves_of_dist`; `nearWeight`; `nearWeight_nonneg`; `nearWeight_far_le`;
`sum_translate_le`; `seeError`; `sees_of_levelForms`; `sum_nearWeight_plaq_le`; `sum_abs_row_eq`;
`sum_sq_abs_row_le`; `sum_sq_sum_abs_le`; `sum_nearWeight_sq_le`; `sq_mul_exp_le`; `massNumber`;
`sum_sq_mass_le`.

## The domain of the statements

Every torus in four dimensions with sides of at least `2 m₀ + 2`, for the bound of the plaquettes
more than twice `2 m₀ + 2 + k`; every finite family of forms with the three properties; every real
field.
-/

set_option autoImplicit false

namespace Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_symm
  siteInfDist_triangle)
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
  (torus4D_exp_siteInfDist_sum_le)
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D (cubeCorner
  relCoord_cubeCorner_le siteInfDist_le_iff)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_eq_zero_sub)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (pt_rel)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt num
  num_lt innerLinks sum_innerLinks rel rel_pt)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (mem_baseBox)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
  (moveBy_eq_isoMap)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (sumField)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D (rowEnergy)
open Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D

/-! ## Section 1. The box round a site, in the distance of the torus -/

section Geometry

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m₀ : ℕ}

/-- A link that is not an inner link of the box round `z` is farther from `z` than `m₀`. -/
theorem lt_dist_of_off_box (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) {z : Site4D N} {e : Link4D N}
    (h : e ∉ innerLinks (cubeCorner m₀ z) (2 * m₀ + 2)) : m₀ < siteInfDist z e.1 := by
  by_contra hc
  have h2 := (relCoord_cubeCorner_le (b := m₀) (fun μ ↦ by
    have h3 := hN μ
    omega) z e.1).mpr (Nat.not_lt.mp hc)
  have h4 : ∀ μ, rel (cubeCorner m₀ z) e.1 μ ≤ 2 * m₀ := h2
  refine h ?_
  unfold innerLinks
  refine mem_image.mpr ⟨(fun μ ↦ ⟨rel (cubeCorner m₀ z) e.1 μ,
    Nat.lt_of_le_of_lt (h4 μ) (Nat.lt_add_of_pos_right two_pos)⟩, e.2),
    mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · change rel (cubeCorner m₀ z) e.1 e.2 + 1 < 2 * m₀ + 2
    have h5 := h4 e.2
    omega
  · exact Prod.ext (pt_rel (cubeCorner m₀ z) e.1) rfl

/-- Two places of a ring that are `k` steps apart, `k` at most half the ring, have at least the
    distance `k`. -/
theorem le_torusCoordDist {n k : ℕ} [NeZero n] {u v : ZMod n} (h : v = u + k ∨ u = v + k)
    (hk : 2 * k ≤ n) : k ≤ torusCoordDist n u v := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · have hv : (k : ZMod n).val = k := ZMod.val_natCast_of_lt (by omega)
    have hne : (k : ZMod n) ≠ 0 := by
      intro h1
      rw [h1, ZMod.val_zero] at hv
      omega
    have hneg : (-(k : ZMod n)).val = n - k := by
      rw [ZMod.neg_val, ite_eq_right hne, hv]
    unfold torusCoordDist
    rcases h with h | h
    · have e1 : u - v = -(k : ZMod n) := by
        rw [h]
        ring
      have e2 : v - u = (k : ZMod n) := by
        rw [h]
        ring
      rw [e1, e2, hneg, hv]
      omega
    · have e1 : u - v = (k : ZMod n) := by
        rw [h]
        ring
      have e2 : v - u = -(k : ZMod n) := by
        rw [h]
        ring
      rw [e1, e2, hneg, hv]
      omega

/-- The distance of a place of the box from its centre is at least the number of the steps on every
    axis. -/
theorem steps_le_dist (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) (z : Site4D N) {a : Fin 4 → ℕ}
    (ha : ∀ μ, a μ < 2 * m₀ + 2) (κ : Fin 4) :
    max m₀ (a κ) - min m₀ (a κ) ≤ siteInfDist z (pt (cubeCorner m₀ z) a) := by
  have h1 : torusCoordDist (N κ) (z κ) (pt (cubeCorner m₀ z) a κ) ≤
      siteInfDist z (pt (cubeCorner m₀ z) a) :=
    (siteInfDist_le_iff z (pt (cubeCorner m₀ z) a) _).mp le_rfl κ
  refine le_trans (le_torusCoordDist ?_ ?_) h1
  · change z κ - (m₀ : ZMod (N κ)) + (a κ : ZMod (N κ)) =
        z κ + ((max m₀ (a κ) - min m₀ (a κ) : ℕ) : ZMod (N κ)) ∨
      z κ = z κ - (m₀ : ZMod (N κ)) + (a κ : ZMod (N κ)) +
        ((max m₀ (a κ) - min m₀ (a κ) : ℕ) : ZMod (N κ))
    rcases le_total m₀ (a κ) with h | h
    · left
      rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]
      ring
    · right
      rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
      ring
  · have h2 := hN κ
    have h3 := ha κ
    omega

/-- The middle of the box as a start of its comb. -/
def mid (m₀ : ℕ) : Fin 4 → Fin (2 * m₀ + 2) := fun _ ↦
  ⟨m₀, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left m₀ two_pos) (Nat.lt_add_of_pos_right two_pos)⟩

/-- The number of the plaquettes between the middle and a link of the box is at most four times the
    distance. -/
theorem card_strips_le (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) (z : Site4D N) (q : Place (2 * m₀ + 2)) :
    (strips (mid m₀) q).card ≤ 4 * siteInfDist z (pt (cubeCorner m₀ z) (num q.1)) := by
  unfold strips
  rw [card_sigma]
  have h1 : ∀ κ ∈ univ.filter (fun κ : Fin 4 ↦ q.2 < κ),
      (Ico (min (num (mid m₀) κ) (num q.1 κ)) (max (num (mid m₀) κ) (num q.1 κ))).card ≤
        siteInfDist z (pt (cubeCorner m₀ z) (num q.1)) := by
    intro κ _
    rw [Nat.card_Ico]
    exact steps_le_dist hN z (num_lt q.1) κ
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  exact (card_le_univ _).trans (le_of_eq (Fintype.card_fin 4))

end Geometry

/-! ## Section 2. Sums of exponentials of the distance -/

section Shell

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {γ : ℝ}

/-- The bound of the sum of the exponentials of the distance over the sites of a torus of any
    size. -/
def shell (γ : ℝ) : ℝ := (2 / (1 - Real.exp (-(γ / 4)))) ^ 4

theorem shell_nonneg (γ : ℝ) : 0 ≤ shell γ := by
  unfold shell
  positivity

theorem sum_exp_sites_le (hγ : 0 < γ) (z : Site4D N) :
    ∑ y : Site4D N, Real.exp (-(γ * siteInfDist z y)) ≤ shell γ := by
  refine le_trans (le_of_eq ?_) (torus4D_exp_siteInfDist_sum_le hγ z)
  exact sum_congr rfl fun y _ ↦ by rw [neg_mul]

theorem sum_exp_links_le (hγ : 0 < γ) (z : Site4D N) :
    ∑ e : Link4D N, Real.exp (-(γ * siteInfDist z e.1)) ≤ 4 * shell γ := by
  rw [Fintype.sum_prod_type_right]
  refine (sum_le_sum fun μ _ ↦ sum_exp_sites_le hγ z).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end Shell
/-! ## Section 3. The linear forms of a level: their squares, and their numbers off a box -/

section Forms

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ}

/-- **THE LINEAR FORMS OF A LEVEL.** A finite family of linear forms of the real link fields, each
    with a site `x b`, that do not see gradients, whose numbers fall with the rate `δ` in the square
    sum over the family, and whose squares near a plaquette bound the square of the plaquette. The
    curls of the finest field and the currents of the levels between, as functions of the coarse
    field, are such a family. -/
structure LevelForms (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (x : β → Site4D N) (δ C : ℝ) : Prop where
  null : ∀ b, NullOnGradients (W b)
  fall : ∀ e, ∑ b, Real.exp (δ * siteInfDist (x b) e.1) * W b (Pi.single e 1) ^ 2 ≤ C
  sees : ∀ (P : Plaquette4D N) (A : Link4D N → ℝ), plaqSum A P ^ 2 ≤
    C * ∑ b, Real.exp (-(δ * siteInfDist (x b) P.1)) * W b A ^ 2

/-- The square of a number of a form with the weight of its distance. -/
def fallOf (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (x : β → Site4D N) (δ : ℝ) (b : β)
    (e : Link4D N) : ℝ := Real.exp (δ * siteInfDist (x b) e.1) * W b (Pi.single e 1) ^ 2

omit [∀ μ, NeZero (N μ)] [Fintype β] in
theorem fallOf_nonneg (b : β) (e : Link4D N) : 0 ≤ fallOf W x δ b e :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

omit [∀ μ, NeZero (N μ)] in
theorem forms_nonneg (h : LevelForms W x δ C) : 0 ≤ C :=
  (sum_nonneg fun b _ ↦ fallOf_nonneg (W := W) (x := x) (δ := δ) b (0, 0)).trans (h.fall (0, 0))

theorem sum_fallOf_le (h : LevelForms W x δ C) :
    ∑ b, ∑ e, fallOf W x δ b e ≤ 4 * Fintype.card (Site4D N) * C := by
  rw [sum_comm]
  refine (sum_le_sum fun e _ ↦ h.fall e).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

omit [∀ μ, NeZero (N μ)] [Fintype β] in
/-- A square with the weight and its inverse. -/
theorem sq_eq_exp_mul (b : β) (e : Link4D N) (g : ℝ) :
    (g * |W b (Pi.single e 1)|) ^ 2 =
      g ^ 2 * Real.exp (-(δ * siteInfDist (x b) e.1)) * fallOf W x δ b e := by
  have h2 : Real.exp (-(δ * siteInfDist (x b) e.1)) * Real.exp (δ * siteInfDist (x b) e.1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold fallOf
  rw [mul_pow, sq_abs]
  linear_combination (-(g ^ 2 * W b (Pi.single e 1) ^ 2)) * h2

omit [Fintype β] in
/-- **A WEIGHTED SUM OF THE NUMBERS OF ONE FORM** by the sum of the weights with the fall. -/
theorem sq_sum_abs_le (b : β) (S : Finset (Link4D N)) (g : Link4D N → ℝ) {G : ℝ}
    (hG : ∑ e ∈ S, g e ^ 2 * Real.exp (-(δ * siteInfDist (x b) e.1)) ≤ G) :
    (∑ e ∈ S, g e * |W b (Pi.single e 1)|) ^ 2 ≤ G * ∑ e, fallOf W x δ b e := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun e ↦ g e * |W b (Pi.single e 1)|)
    (f := fun e ↦ g e ^ 2 * Real.exp (-(δ * siteInfDist (x b) e.1))) (g := fallOf W x δ b)
    (fun e _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun e _ ↦ fallOf_nonneg b e)
    fun e _ ↦ le_of_eq (sq_eq_exp_mul b e (g e))
  have h3 : 0 ≤ G :=
    (sum_nonneg fun e _ ↦ mul_nonneg (sq_nonneg (g e)) (Real.exp_pos _).le).trans hG
  have h4 : ∑ e ∈ S, fallOf W x δ b e ≤ ∑ e, fallOf W x δ b e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun e _ _ ↦ fallOf_nonneg b e
  exact h1.trans (mul_le_mul hG h4 (sum_nonneg fun e _ ↦ fallOf_nonneg b e) h3)

/-- **THE SQUARES OF THE FORMS ARE BOUNDED BY THE SQUARE OF THE FIELD**, with a number free of the
    volume. -/
theorem sum_sq_form_le (h : LevelForms W x δ C) (hδ : 0 < δ) (A : Link4D N → ℝ) :
    ∑ b, W b A ^ 2 ≤ 4 * shell δ * C * ∑ e, A e ^ 2 := by
  have h1 : ∀ b, W b A ^ 2 ≤ 4 * shell δ * ∑ e, fallOf W x δ b e * A e ^ 2 := by
    intro b
    have h0 : 0 ≤ ∑ e, fallOf W x δ b e * A e ^ 2 :=
      sum_nonneg fun e _ ↦ mul_nonneg (fallOf_nonneg b e) (sq_nonneg _)
    have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun e ↦ W b (Pi.single e 1) * A e)
      (f := fun e ↦ Real.exp (-(δ * siteInfDist (x b) e.1)))
      (g := fun e ↦ fallOf W x δ b e * A e ^ 2) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun e _ ↦ mul_nonneg (fallOf_nonneg b e) (sq_nonneg _)) fun e _ ↦ by
        have h3 := sq_eq_exp_mul (W := W) (x := x) (δ := δ) b e (A e)
        rw [mul_pow, sq_abs] at h3
        have h4 : (W b (Pi.single e 1) * A e) ^ 2 ≤
            Real.exp (-(δ * siteInfDist (x b) e.1)) * (fallOf W x δ b e * A e ^ 2) := by
          rw [mul_pow]
          linarith only [h3]
        exact h4
    rw [form_eq_sum (W b) A]
    exact h2.trans (mul_le_mul_of_nonneg_right (sum_exp_links_le hδ (x b)) h0)
  refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← mul_sum, sum_comm]
  have h3 : ∑ e, ∑ b, fallOf W x δ b e * A e ^ 2 ≤ C * ∑ e, A e ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.fall e) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (shell_nonneg δ))).trans
    (le_of_eq ?_)
  ring

variable {m₀ : ℕ}

/-- The number of the fall off a box with the half side `m₀`. -/
def offNumber (δ : ℝ) (m₀ : ℕ) : ℝ := Real.exp (-(δ * m₀ / 2)) * (4 * shell (δ / 2))

theorem offNumber_nonneg (δ : ℝ) (m₀ : ℕ) : 0 ≤ offNumber δ m₀ :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (shell_nonneg _))

/-- **THE NUMBERS OF THE FORMS OFF THEIR BOXES** are small in the square sum over the family. -/
theorem sum_sq_off_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) :
    ∑ b, (∑ e ∈ (innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2))ᶜ, |W b (Pi.single e 1)|) ^ 2 ≤
      offNumber δ m₀ * (4 * Fintype.card (Site4D N) * C) := by
  have h1 : ∀ b, (∑ e ∈ (innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2))ᶜ,
      |W b (Pi.single e 1)|) ^ 2 ≤ offNumber δ m₀ * ∑ e, fallOf W x δ b e := by
    intro b
    have hG : ∑ e ∈ (innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2))ᶜ,
        (1 : ℝ) ^ 2 * Real.exp (-(δ * siteInfDist (x b) e.1)) ≤ offNumber δ m₀ := by
      have h2 : ∀ e ∈ (innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2))ᶜ,
          (1 : ℝ) ^ 2 * Real.exp (-(δ * siteInfDist (x b) e.1)) ≤
            Real.exp (-(δ * m₀ / 2)) * Real.exp (-(δ / 2 * siteInfDist (x b) e.1)) := by
        intro e he
        have h3 : (m₀ : ℝ) ≤ siteInfDist (x b) e.1 :=
          Nat.cast_le.mpr (lt_dist_of_off_box hN (mem_compl.mp he)).le
        have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
        rw [one_pow, one_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith only [h4]
      refine (sum_le_sum h2).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine le_trans ?_ (sum_exp_links_le (half_pos hδ) (x b))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le
    have h5 := sq_sum_abs_le (W := W) (x := x) (δ := δ) b
      (innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2))ᶜ (fun _ ↦ 1) hG
    simpa only [one_mul] using h5
  refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_fallOf_le h) (offNumber_nonneg δ m₀)

/-- **THE ROWS OF A LEVEL IN ONE BOX**, each read from the middle of the box. -/
def levelRows (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (x : β → Site4D N) (s₀ : ℝ) (m₀ : ℕ) :
    β → Place (2 * m₀ + 2) → ℝ := boxCoeff W (fun b ↦ cubeCorner m₀ (x b)) s₀

/-- The start of the comb of every row: the middle of the box. -/
def starts (β : Type*) (m₀ : ℕ) : β → Fin 4 → Fin (2 * m₀ + 2) := fun _ ↦ mid m₀

/-- The form of a row at the field that its move places at its site. -/
def placedForm (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (x : β → Site4D N) (s₀ : ℝ) (m₀ : ℕ) (b : β)
    (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → ℝ) : ℝ :=
  s₀ * W b (moveField (placed (cubeCorner m₀ (x b)) p) A)

/-- The number of the errors of the rows. -/
def rowError (δ C : ℝ) (m₀ : ℕ) : ℝ :=
  1156 * (((2 * m₀ + 2 : ℕ) : ℝ)) ^ 2 * offNumber δ m₀ * C

omit [∀ μ, NeZero (N μ)] in
theorem rowError_nonneg (h : LevelForms W x δ C) : 0 ≤ rowError δ C m₀ :=
  mul_nonneg (mul_nonneg (by positivity) (offNumber_nonneg δ m₀)) (forms_nonneg h)

/-- **THE ROWS ARE THE FORMS AT THE MOVED FIELDS** up to a small number times the square of the
    field, in the square sum over all forms and all moves. -/
theorem sum_sq_rows_sub_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ)
    {s₀ : ℝ} (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (A : Link4D N → ℝ) :
    ∑ b, ∑ p, (rowForm (starts β m₀) (levelRows W x s₀ m₀) p A b -
      placedForm W x s₀ m₀ b p A) ^ 2 ≤ rowError δ C m₀ * ∑ e, A e ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : β → ℝ, ∀ b, T b =
    ∑ e ∈ (innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2))ᶜ, |W b (Pi.single e 1)| :=
      ⟨_, fun _ ↦ rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((2 * m₀ + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ e, A e ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ b, ∑ p, (rowForm (starts β m₀) (levelRows W x s₀ m₀) p A b -
      placedForm W x s₀ m₀ b p A) ^ 2 ≤ s₀ ^ 2 * (17 * n) ^ 2 * (16 * S) * T b ^ 2 := by
    intro b
    have h2 := sum_sq_rowForm_sub_le (w := starts β m₀) (y := fun b ↦ cubeCorner m₀ (x b))
      (s₀ := s₀) (h.null b) hN A
    rw [← hT, ← hn, ← hS] at h2
    refine le_trans h2 (le_of_eq ?_)
    ring
  refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← mul_sum]
  have h3 : ∑ b, T b ^ 2 ≤ offNumber δ m₀ * (4 * Fintype.card (Site4D N) * C) := by
    refine le_trans (le_of_eq ?_) (sum_sq_off_le h hδ hN)
    exact sum_congr rfl fun b _ ↦ by rw [hT]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  unfold rowError
  rw [← hn, ← hS]
  linear_combination (1156 * n ^ 2 * offNumber δ m₀ * C * S) * hs

/-- For each form the placed moves are all moves. -/
theorem sum_sq_placed_eq (s₀ : ℝ) (A : Link4D N → ℝ) :
    ∑ b, ∑ p, placedForm W x s₀ m₀ b p A ^ 2 =
      s₀ ^ 2 * ∑ g, ∑ b, W b (moveField g A) ^ 2 := by
  rw [sum_comm (s := (univ : Finset ((Fin 4 → Bool) × Site4D N))), mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → Bool) × Site4D N → ℝ, ∀ g, F g = W b (moveField g A) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have h2 : ∑ g, W b (moveField g A) ^ 2 = ∑ p, F (placed (cubeCorner m₀ (x b)) p) := by
    rw [(placed (cubeCorner m₀ (x b))).sum_comp F]
    exact sum_congr rfl fun g _ ↦ (hF g).symm
  rw [h2, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hF]
  exact mul_pow _ _ _

/-- The number of the moves of a torus. -/
theorem card_moves (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (Fintype.card ((Fin 4 → Bool) × Site4D N) : ℝ) = 16 * Fintype.card (Site4D N) := by
  have h5 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have h1 : Fintype.card ((Fin 4 → Bool) × Site4D N) = 16 * Fintype.card (Site4D N) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, h5]
  rw [h1, Nat.cast_mul, Nat.cast_ofNat]

/-- **THE SQUARES OF THE FORMS AT ALL MOVED FIELDS**, with the number `s₀ ^ 2` of the mean over the
    moves. -/
theorem sum_sq_placed_le (h : LevelForms W x δ C) (hδ : 0 < δ) {s₀ : ℝ}
    (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (A : Link4D N → ℝ) :
    ∑ b, ∑ p, placedForm W x s₀ m₀ b p A ^ 2 ≤ 4 * shell δ * C * ∑ e, A e ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 * shell δ * C * ∑ e, A e ^ 2 := ⟨_, rfl⟩
  have hC := forms_nonneg h
  have hsh := shell_nonneg δ
  have h1 := sum_sq_placed_eq (W := W) (x := x) (m₀ := m₀) s₀ A
  have h3 : ∀ g, ∑ b, W b (moveField g A) ^ 2 ≤ Q := by
    intro g
    refine (sum_sq_form_le h hδ (moveField g A)).trans ?_
    rw [hQ]
    exact mul_le_mul_of_nonneg_left (sum_sq_moveField_le g A) (by positivity)
  have h4 : ∑ g, ∑ b, W b (moveField g A) ^ 2 ≤ 16 * Fintype.card (Site4D N) * Q := by
    refine (sum_le_card_nsmul univ _ Q fun g _ ↦ h3 g).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul, card_moves]
  rw [h1, ← hQ]
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg s₀)).trans (le_of_eq ?_)
  linear_combination Q * hs

end Forms
/-! ## Section 4. The quadratic form of the rows and the mean over the moves -/

section Mean

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ} {m₀ : ℕ}

/-- The squares of two families of numbers against the squares of one of them and of the
    differences. -/
theorem abs_sum_sq_sub_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    |∑ i ∈ S, f i ^ 2 - ∑ i ∈ S, g i ^ 2| ≤
      η * ∑ i ∈ S, g i ^ 2 + (1 + η⁻¹) * ∑ i ∈ S, (f i - g i) ^ 2 := by
  have h1 : ∀ i, |f i ^ 2 - g i ^ 2| ≤ η * g i ^ 2 + (1 + η⁻¹) * (f i - g i) ^ 2 := by
    intro i
    obtain ⟨d, hd⟩ : ∃ d, d = f i - g i := ⟨_, rfl⟩
    have hi : η⁻¹ * η = 1 := inv_mul_cancel₀ (ne_of_gt hη)
    have hi0 : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
    have e1 : η⁻¹ * (η * g i + d) ^ 2 = η * g i ^ 2 + 2 * g i * d + η⁻¹ * d ^ 2 := by
      linear_combination (η * g i ^ 2 + 2 * g i * d) * hi
    have e2 : η⁻¹ * (η * g i - d) ^ 2 = η * g i ^ 2 - 2 * g i * d + η⁻¹ * d ^ 2 := by
      linear_combination (η * g i ^ 2 - 2 * g i * d) * hi
    have p1 : 0 ≤ η⁻¹ * (η * g i + d) ^ 2 := mul_nonneg hi0 (sq_nonneg _)
    have p2 : 0 ≤ η⁻¹ * (η * g i - d) ^ 2 := mul_nonneg hi0 (sq_nonneg _)
    have e3 : f i ^ 2 - g i ^ 2 = 2 * g i * d + d ^ 2 := by
      rw [hd]
      ring
    have p3 := sq_nonneg d
    rw [← hd, e3, abs_le]
    exact ⟨by linarith only [e1, p1, p3], by linarith only [e2, p2]⟩
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ h1 i).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- **THE MEAN OVER ALL MOVES** of the sum of the squares of the forms at the moved field. -/
def moveMean (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (x : β → Site4D N) (s₀ : ℝ) (m₀ : ℕ)
    (A : Link4D N → ℝ) : ℝ := ∑ b, ∑ p, placedForm W x s₀ m₀ b p A ^ 2

theorem rowEnergy_eq (s₀ : ℝ) (A : Link4D N → ℝ) :
    rowEnergy (starts β m₀) (levelRows W x s₀ m₀) A =
      ∑ i : β × ((Fin 4 → Bool) × Site4D N),
        rowForm (starts β m₀) (levelRows W x s₀ m₀) i.2 A i.1 ^ 2 := by
  have h1 : ∑ i : β × ((Fin 4 → Bool) × Site4D N),
      rowForm (starts β m₀) (levelRows W x s₀ m₀) i.2 A i.1 ^ 2 =
        ∑ b, ∑ p, rowForm (starts β m₀) (levelRows W x s₀ m₀) p A b ^ 2 := Fintype.sum_prod_type _
  rw [h1]
  unfold rowEnergy
  exact sum_comm

/-- **THE QUADRATIC FORM OF THE ROWS IS THE MEAN OVER THE MOVES** of the squares of the forms, up to
    any small share of it and the errors of the rows. -/
theorem abs_rowEnergy_sub_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ)
    {s₀ : ℝ} (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (A : Link4D N → ℝ) {η : ℝ}
    (hη : 0 < η) :
    |rowEnergy (starts β m₀) (levelRows W x s₀ m₀) A - moveMean W x s₀ m₀ A| ≤
      (η * (4 * shell δ * C) + (1 + η⁻¹) * rowError δ C m₀) * ∑ e, A e ^ 2 := by
  have h1 := abs_sum_sq_sub_le (univ : Finset (β × ((Fin 4 → Bool) × Site4D N)))
    (fun i ↦ rowForm (starts β m₀) (levelRows W x s₀ m₀) i.2 A i.1)
    (fun i ↦ placedForm W x s₀ m₀ i.1 i.2 A) hη
  have e0 : ∑ i : β × ((Fin 4 → Bool) × Site4D N), placedForm W x s₀ m₀ i.1 i.2 A ^ 2 =
      ∑ b, ∑ p, placedForm W x s₀ m₀ b p A ^ 2 := Fintype.sum_prod_type _
  have e1 : moveMean W x s₀ m₀ A = ∑ i : β × ((Fin 4 → Bool) × Site4D N),
      placedForm W x s₀ m₀ i.1 i.2 A ^ 2 := e0.symm
  have e2 : ∑ i : β × ((Fin 4 → Bool) × Site4D N),
      (rowForm (starts β m₀) (levelRows W x s₀ m₀) i.2 A i.1 - placedForm W x s₀ m₀ i.1 i.2 A) ^ 2 =
        ∑ b, ∑ p, (rowForm (starts β m₀) (levelRows W x s₀ m₀) p A b -
          placedForm W x s₀ m₀ b p A) ^ 2 := Fintype.sum_prod_type _
  have h2 := sum_sq_placed_le (m₀ := m₀) h hδ hs A
  have h3 := sum_sq_rows_sub_le h hδ hN hs A
  have h4 := mul_le_mul_of_nonneg_left h2 hη.le
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + η⁻¹)
  rw [rowEnergy_eq, e1]
  refine h1.trans ?_
  rw [← e1, e2]
  unfold moveMean
  linarith only [h4, h5]

/-- The quadratic form of the rows is bounded by the square of the field, free of the volume. -/
theorem rowEnergy_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) {s₀ : ℝ}
    (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (A : Link4D N → ℝ) :
    rowEnergy (starts β m₀) (levelRows W x s₀ m₀) A ≤
      (8 * shell δ * C + 2 * rowError δ C m₀) * ∑ e, A e ^ 2 := by
  have h1 := (abs_le.mp (abs_rowEnergy_sub_le h hδ hN hs A one_pos)).2
  have h2 := sum_sq_placed_le (m₀ := m₀) h hδ hs A
  rw [inv_one] at h1
  unfold moveMean at h1
  linarith only [h1, h2]

end Mean

/-! ## Section 5. The rows see every plaquette -/

section Sees

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- The field of a translation is the translated field. -/
theorem moveField_translate (v : Site4D N) (A : Link4D N → ℝ) :
    moveField (fun _ ↦ true, v) A = fun e ↦ A (e.1 + v, e.2) := by
  funext e
  have h1 := congrFun (pullBack_moveBy v (sumField A)) e
  rw [moveBy_eq_isoMap] at h1
  exact congrArg Multiplicative.toAdd h1

omit [∀ μ, NeZero (N μ)] in
/-- A plaquette of a translated field is the plaquette at the translated site. -/
theorem plaqSum_translate (A : Link4D N → ℝ) (v : Site4D N) (P : Plaquette4D N) :
    plaqSum (moveField (fun _ ↦ true, v) A) (P.1 - v, P.2) = plaqSum A P := by
  rw [moveField_translate, plaqSum_eq, plaqSum_eq]
  change A (P.1 - v + v, P.2.1.1) + A (shiftSite4D (P.1 - v) P.2.1.1 + v, P.2.1.2) +
    -A (shiftSite4D (P.1 - v) P.2.1.2 + v, P.2.1.1) + -A (P.1 - v + v, P.2.1.2) = _
  rw [shift_sub, shift_sub, sub_add_cancel, sub_add_cancel, sub_add_cancel]

omit [∀ μ, NeZero (N μ)] in
/-- The distance of a translated site. -/
theorem dist_translate (a v z : Site4D N) : siteInfDist a (z - v) = siteInfDist (a + v) z := by
  rw [siteInfDist_eq_zero_sub a, siteInfDist_eq_zero_sub (a + v)]
  exact congrArg (siteInfDist 0) (by abel)

/-- Two places of a ring that are `k` steps apart have at most the distance `k`. -/
theorem torusCoordDist_le {n k : ℕ} {u v : ZMod n} (h : v = u + k ∨ u = v + k) :
    torusCoordDist n u v ≤ k := by
  have h1 : (k : ZMod n).val ≤ k := by
    rw [ZMod.val_natCast]
    exact Nat.mod_le k n
  unfold torusCoordDist
  rcases h with h | h
  · refine (min_le_right _ _).trans ?_
    rw [h, add_sub_cancel_left]
    exact h1
  · refine (min_le_left _ _).trans ?_
    rw [h, add_sub_cancel_left]
    exact h1

variable {m₀ : ℕ}

/-- The middle of the box at the origin, as a site. -/
def centre (N : Fin 4 → ℕ) (m₀ : ℕ) : Site4D N := pt 0 fun _ ↦ m₀

omit [∀ μ, NeZero (N μ)] in
theorem dist_centre_le {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < 2 * m₀ + 2) :
    siteInfDist (centre N m₀) (pt 0 a) ≤ 2 * m₀ + 2 := by
  refine (siteInfDist_le_iff _ _ _).mpr fun κ ↦ ?_
  have h1 : max m₀ (a κ) - min m₀ (a κ) ≤ 2 * m₀ + 2 := by
    have h2 := ha κ
    omega
  refine (torusCoordDist_le ?_).trans h1
  change 0 + (a κ : ZMod (N κ)) = 0 + (m₀ : ZMod (N κ)) +
      ((max m₀ (a κ) - min m₀ (a κ) : ℕ) : ZMod (N κ)) ∨
    0 + (m₀ : ZMod (N κ)) = 0 + (a κ : ZMod (N κ)) +
      ((max m₀ (a κ) - min m₀ (a κ) : ℕ) : ZMod (N κ))
  rcases le_total m₀ (a κ) with h | h
  · left
    rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]
    ring
  · right
    rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
    ring

/-- **A TRANSLATION THAT TAKES THE MIDDLE OF THE BOX NEAR A PLAQUETTE** is one of the moves near
    it. -/
theorem mem_nearMoves_of_dist {k : ℕ} (hN : ∀ μ, 2 * (2 * m₀ + 2 + k) < N μ) {P : Plaquette4D N}
    {v : Site4D N} (hv : siteInfDist (centre N m₀ + v) P.1 ≤ k) :
    (fun _ ↦ true, v) ∈ nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P := by
  classical
  unfold nearMoves
  refine mem_filter.mpr ⟨mem_univ _, fun a ha ↦ ?_⟩
  have h1 : onSites (isoMap (fun _ ↦ true) v) (pt 0 a) = pt 0 a + v := rfl
  change onSites (isoMap (fun _ ↦ true) v) (pt 0 a) ∈ around (2 * m₀ + 2 + k) P.1
  rw [h1]
  have h2 : siteInfDist P.1 (pt 0 a + v) ≤ 2 * m₀ + 2 + k := by
    have h3 := siteInfDist_triangle P.1 (centre N m₀ + v) (pt 0 a + v)
    have h4 : siteInfDist (centre N m₀ + v) (pt 0 a + v) = siteInfDist (centre N m₀) (pt 0 a) := by
      rw [← dist_translate, add_sub_cancel_right]
    have h5 := dist_centre_le (N := N) ha
    have h6 := siteInfDist_symm P.1 (centre N m₀ + v)
    omega
  have h7 : ∀ κ, rel (cubeCorner (2 * m₀ + 2 + k) P.1) (pt 0 a + v) κ ≤ 2 * (2 * m₀ + 2 + k) :=
    (relCoord_cubeCorner_le hN P.1 (pt 0 a + v)).mpr h2
  have h8 := mem_baseBox (x₀ := cubeCorner (2 * m₀ + 2 + k) P.1)
    (n := fun _ ↦ 2 * (2 * m₀ + 2 + k) + 1) fun κ ↦ (h7 κ).trans (Nat.le_succ _)
  rw [pt_rel] at h8
  exact h8

variable {β : Type*} [Fintype β] {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ}

/-- **THE WEIGHT OF A MOVE FOR A PLAQUETTE**: for the translations it falls with the distance of the
    image of the middle of the box from the plaquette, and it is zero for the other moves. -/
def nearWeight (β : Type*) (δ C : ℝ) (m₀ : ℕ) (P : Plaquette4D N)
    (p : (Fin 4 → Bool) × Site4D N) (_ : β) : ℝ :=
  if p.1 = (fun _ ↦ true) then
    32 * C * Real.exp (-(δ * siteInfDist (centre N m₀ + p.2) P.1)) else 0

omit [∀ μ, NeZero (N μ)] [Fintype β] in
theorem nearWeight_nonneg (hC : 0 ≤ C) (P : Plaquette4D N) (p : (Fin 4 → Bool) × Site4D N) (b : β) :
    0 ≤ nearWeight β δ C m₀ P p b := by
  unfold nearWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) hC) (Real.exp_pos _).le
  · exact le_rfl

omit [Fintype β] in
/-- The weight of a move that is not near the plaquette is small. -/
theorem nearWeight_far_le (hδ : 0 < δ) (hC : 0 ≤ C) {k : ℕ}
    (hN : ∀ μ, 2 * (2 * m₀ + 2 + k) < N μ) {P : Plaquette4D N} {p : (Fin 4 → Bool) × Site4D N}
    (hp : p ∉ nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P) (b : β) :
    nearWeight β δ C m₀ P p b ≤ 32 * C * Real.exp (-(δ * k)) := by
  have hC' : 0 ≤ 32 * C := mul_nonneg (by norm_num) hC
  unfold nearWeight
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC'
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hδ.le
    by_contra hc
    refine hp ?_
    have h1 : p = (fun _ ↦ true, p.2) := Prod.ext h rfl
    rw [h1]
    exact mem_nearMoves_of_dist hN (Nat.lt_of_not_le hc).le
  · exact mul_nonneg hC' (Real.exp_pos _).le

/-- The translations, all shifted by one site, are a part of the moves. -/
theorem sum_translate_le {g : (Fin 4 → Bool) × Site4D N → ℝ} (hg : ∀ p, 0 ≤ g p) (y : Site4D N) :
    ∑ v, g (fun _ ↦ true, v + y) ≤ ∑ p, g p := by
  have h1 : ∑ v, g (fun _ ↦ true, v + y) = ∑ v, g (fun _ ↦ true, v) :=
    Equiv.sum_comp (Equiv.addRight y) fun v ↦ g (fun _ ↦ true, v)
  rw [h1, Fintype.sum_prod_type]
  exact single_le_sum (f := fun σ ↦ ∑ v, g (σ, v)) (fun σ _ ↦ sum_nonneg fun v _ ↦ hg _)
    (mem_univ fun _ ↦ true)

/-- The number that the rows leave of the square of the field for one plaquette. -/
def seeError (δ C : ℝ) (m₀ k : ℕ) : ℝ :=
  32 * C * rowError δ C m₀ +
    32 * C * Real.exp (-(δ * k)) * (8 * shell δ * C + 2 * rowError δ C m₀)

/-- **THE ROWS OF A LEVEL SEE EVERY PLAQUETTE**, with weights that fall with the distance and a
    small number times the square of the field. -/
theorem sees_of_levelForms (h : LevelForms W x δ C) (hδ : 0 < δ) {k : ℕ}
    (hN : ∀ μ, 2 * (2 * m₀ + 2 + k) < N μ) {s₀ : ℝ}
    (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (P : Plaquette4D N) :
    SeesPlaquette (starts β m₀) (levelRows W x s₀ m₀) (nearWeight β δ C m₀ P)
      (nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P) (seeError δ C m₀ k) P := by
  classical
  intro A
  have hC := forms_nonneg h
  have hN' : ∀ μ, 2 * m₀ + 2 ≤ N μ := fun μ ↦ by
    have h1 := hN μ
    omega
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ e, A e ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨R, hR⟩ : ∃ R : β → (Fin 4 → Bool) × Site4D N → ℝ,
    ∀ b p, R b p = rowForm (starts β m₀) (levelRows W x s₀ m₀) p A b := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : β → (Fin 4 → Bool) × Site4D N → ℝ,
    ∀ b p, D b p = R b p - placedForm W x s₀ m₀ b p A := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : β → (Fin 4 → Bool) × Site4D N → ℝ,
    ∀ b p, g b p = nearWeight β δ C m₀ P p b * R b p ^ 2 + 32 * C * D b p ^ 2 :=
      ⟨_, fun _ _ ↦ rfl⟩
  have hg0 : ∀ b p, 0 ≤ g b p := fun b p ↦ by
    rw [hg]
    exact add_nonneg (mul_nonneg (nearWeight_nonneg hC P p b) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
  -- one form under one translation
  have one : ∀ b v, 16 * s₀ ^ 2 * (C * (Real.exp (-(δ * siteInfDist (x b) (P.1 - v))) *
      W b (moveField (fun _ ↦ true, v) A) ^ 2)) ≤ g b (fun _ ↦ true, v + cubeCorner m₀ (x b)) := by
    intro b v
    obtain ⟨p, hp⟩ : ∃ p : (Fin 4 → Bool) × Site4D N,
      p = (fun _ ↦ true, v + cubeCorner m₀ (x b)) := ⟨_, rfl⟩
    have e1 : placed (cubeCorner m₀ (x b)) p = (fun _ ↦ true, v) := by
      rw [hp]
      refine Prod.ext rfl (funext fun κ ↦ ?_)
      change v κ + cubeCorner m₀ (x b) κ - cubeCorner m₀ (x b) κ = v κ
      ring
    have e2 : placedForm W x s₀ m₀ b p A = s₀ * W b (moveField (fun _ ↦ true, v) A) := by
      unfold placedForm
      rw [e1]
    have e3 : centre N m₀ + p.2 = x b + v := by
      rw [hp]
      funext κ
      change 0 + (m₀ : ZMod (N κ)) + (v κ + (x b κ - (m₀ : ZMod (N κ)))) = x b κ + v κ
      ring
    have e4 : nearWeight β δ C m₀ P p b =
        32 * C * Real.exp (-(δ * siteInfDist (x b) (P.1 - v))) := by
      have h1 : p.1 = fun _ ↦ true := by rw [hp]
      unfold nearWeight
      rw [ite_eq_left h1, e3, dist_translate]
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(δ * siteInfDist (x b) (P.1 - v))) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by
      rw [hE]
      exact (Real.exp_pos _).le
    have hE1 : E ≤ 1 := by
      rw [hE]
      refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (Nat.cast_nonneg _)))
    obtain ⟨y, hy⟩ : ∃ y, y = s₀ * W b (moveField (fun _ ↦ true, v) A) := ⟨_, rfl⟩
    have e5 : D b p = R b p - y := by rw [hD, e2, hy]
    rw [← hp, hg, e4, ← hE]
    have h2 : y ^ 2 ≤ 2 * R b p ^ 2 + 2 * D b p ^ 2 := by
      rw [e5]
      have h3 := sq_nonneg (2 * R b p - y)
      linarith only [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hE0)
    have h5 : C * E * D b p ^ 2 ≤ C * D b p ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hE1) (sq_nonneg _)
    have h6 : 16 * s₀ ^ 2 * (C * (E * W b (moveField (fun _ ↦ true, v) A) ^ 2)) =
        16 * (C * E * y ^ 2) := by
      rw [hy]
      ring
    rw [h6]
    linarith only [h4, h5]
  -- the sum over all translations and forms
  have two : plaqSum A P ^ 2 ≤ ∑ b, ∑ p, g b p := by
    have h1 : ∀ v : Site4D N, 16 * s₀ ^ 2 * plaqSum A P ^ 2 ≤
        ∑ b, g b (fun _ ↦ true, v + cubeCorner m₀ (x b)) := by
      intro v
      have h2 := h.sees (P.1 - v, P.2) (moveField (fun _ ↦ true, v) A)
      rw [plaqSum_translate] at h2
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun b _ ↦ one b v
    have h3 := sum_le_sum fun (v : Site4D N) (_ : v ∈ univ) ↦ h1 v
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at h3
    have h4 : (Fintype.card (Site4D N) : ℝ) * (16 * s₀ ^ 2 * plaqSum A P ^ 2) =
        plaqSum A P ^ 2 := by
      linear_combination plaqSum A P ^ 2 * hs
    rw [h4] at h3
    exact h3.trans (sum_le_sum fun b _ ↦ sum_translate_le (hg0 b) _)
  -- the errors of the rows and the far moves
  have three : ∑ b, ∑ p, g b p = ∑ p, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 +
      32 * C * ∑ b, ∑ p, D b p ^ 2 := by
    rw [sum_comm (s := (univ : Finset ((Fin 4 → Bool) × Site4D N))), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ hg b p
  have four : ∑ b, ∑ p, D b p ^ 2 ≤ rowError δ C m₀ * S := by
    rw [hS]
    refine le_trans (le_of_eq ?_) (sum_sq_rows_sub_le h hδ hN' hs A)
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun p _ ↦ by rw [hD, hR]
  obtain ⟨J, hJ⟩ : ∃ J, J = nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P := ⟨_, rfl⟩
  have five : ∑ p ∈ Jᶜ, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 ≤
      32 * C * Real.exp (-(δ * k)) * ((8 * shell δ * C + 2 * rowError δ C m₀) * S) := by
    have h1 : ∑ p ∈ Jᶜ, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 ≤
        ∑ p ∈ Jᶜ, 32 * C * Real.exp (-(δ * k)) * ∑ b, R b p ^ 2 := by
      refine sum_le_sum fun p hp ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine nearWeight_far_le hδ hC hN (fun h2 ↦ ?_) b
      rw [← hJ] at h2
      exact mem_compl.mp hp h2
    refine h1.trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hC)
      (Real.exp_pos _).le)
    rw [hS]
    refine le_trans ?_ (rowEnergy_le h hδ hN' hs A)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun p _ _ ↦ sum_nonneg fun b _ ↦ sq_nonneg _) (le_of_eq ?_)
    unfold rowEnergy
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun b _ ↦ by rw [hR]
  have six : ∑ p, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 =
      ∑ p ∈ J, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 +
        ∑ p ∈ Jᶜ, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 := (sum_add_sum_compl J _).symm
  have seven := mul_le_mul_of_nonneg_left four (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hC)
  have eight : ∑ p ∈ J, ∑ b, nearWeight β δ C m₀ P p b * R b p ^ 2 =
      ∑ p ∈ nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P, ∑ b, nearWeight β δ C m₀ P p b *
        rowForm (starts β m₀) (levelRows W x s₀ m₀) p A b ^ 2 := by
    rw [hJ]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun b _ ↦ by rw [hR]
  rw [← eight, ← hS]
  unfold seeError
  linarith only [two, three, five, six, seven]

end Sees
/-! ## Section 6. The numbers of the rows are free of the volume and of the box -/

section Numbers

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ} {m₀ : ℕ}

omit [Fintype β] in
/-- **THE WEIGHTS OF ONE MOVE OVER ALL PLAQUETTES** add up to a number free of the volume. -/
theorem sum_nearWeight_plaq_le (hδ : 0 < δ) (hC : 0 ≤ C) (P₁ : Finset (Plaquette4D N))
    (p : (Fin 4 → Bool) × Site4D N) (b : β) :
    ∑ P ∈ P₁, nearWeight β δ C m₀ P p b ≤ 192 * C * shell δ := by
  have hC' : 0 ≤ 32 * C := mul_nonneg (by norm_num) hC
  have h1 : ∀ P : Plaquette4D N, nearWeight β δ C m₀ P p b ≤
      32 * C * Real.exp (-(δ * siteInfDist (centre N m₀ + p.2) P.1)) := by
    intro P
    unfold nearWeight
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hC' (Real.exp_pos _).le
  have h2 : ∑ P : Plaquette4D N, Real.exp (-(δ * siteInfDist (centre N m₀ + p.2) P.1)) ≤
      6 * shell δ := by
    rw [Fintype.sum_prod_type_right]
    refine (sum_le_sum fun d _ ↦ sum_exp_sites_le hδ (centre N m₀ + p.2)).trans (le_of_eq ?_)
    have h3 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    rw [sum_const, card_univ, h3, nsmul_eq_mul, Nat.cast_ofNat]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ P₁)
    fun P _ _ ↦ nearWeight_nonneg hC P p b).trans ((sum_le_sum fun P _ ↦ h1 P).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h2 hC').trans (le_of_eq ?_)
  ring

omit [∀ μ, NeZero (N μ)] [Fintype β] in
/-- The sum over the places of the box of the numbers of a row is the one over the inner links. -/
theorem sum_abs_row_eq (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) (s₀ : ℝ) (b : β) (f : Link4D N → ℝ) :
    ∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q| *
        f (pt (cubeCorner m₀ (x b)) (num q.1), q.2) =
      |s₀| * ∑ e ∈ innerLinks (cubeCorner m₀ (x b)) (2 * m₀ + 2),
        f e * |W b (Pi.single e 1)| := by
  rw [sum_innerLinks (cubeCorner m₀ (x b)) hN, Fintype.sum_prod_type_right, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  change |s₀ * if num z i + 1 < 2 * m₀ + 2 then
      W b (Pi.single (pt (cubeCorner m₀ (x b)) (num z), i) 1) else 0| *
        f (pt (cubeCorner m₀ (x b)) (num z), i) =
    |s₀| * if num z i + 1 < 2 * m₀ + 2 then f (pt (cubeCorner m₀ (x b)) (num z), i) *
      |W b (Pi.single (pt (cubeCorner m₀ (x b)) (num z), i) 1)| else 0
  by_cases h : num z i + 1 < 2 * m₀ + 2
  · rw [ite_eq_left h, ite_eq_left h, abs_mul]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, abs_zero, zero_mul, mul_zero]

/-- The square of a weighted sum of the numbers of each row, summed over the family. -/
theorem sum_sq_abs_row_le (h : LevelForms W x δ C) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) {s₀ : ℝ}
    (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (f : β → Link4D N → ℝ) {G : ℝ}
    (hG0 : 0 ≤ G) (hG : ∀ b, ∑ e, f b e ^ 2 * Real.exp (-(δ * siteInfDist (x b) e.1)) ≤ G) :
    ∑ b, (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q| *
      f b (pt (cubeCorner m₀ (x b)) (num q.1), q.2)) ^ 2 ≤ G * C / 4 := by
  have h1 : ∀ b, (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q| *
      f b (pt (cubeCorner m₀ (x b)) (num q.1), q.2)) ^ 2 ≤
        s₀ ^ 2 * (G * ∑ e, fallOf W x δ b e) := by
    intro b
    rw [sum_abs_row_eq hN s₀ b (f b), mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s₀)
    refine sq_sum_abs_le b _ (f b) (le_trans ?_ (hG b))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun e _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_fallOf_le h) hG0)
    (sq_nonneg s₀)).trans (le_of_eq ?_)
  linear_combination (G * C / 4) * hs

/-- **THE SQUARES OF THE SUMS OF THE NUMBERS OF THE ROWS** add up to a number free of the volume and
    of the box. -/
theorem sum_sq_sum_abs_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ)
    {s₀ : ℝ} (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) :
    ∑ b, (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q|) ^ 2 ≤ C * shell δ := by
  have h1 := sum_sq_abs_row_le h hN hs (fun _ _ ↦ 1) (G := 4 * shell δ)
    (mul_nonneg (by norm_num) (shell_nonneg δ)) fun b ↦ by
      refine le_trans (le_of_eq ?_) (sum_exp_links_le hδ (x b))
      exact sum_congr rfl fun e _ ↦ by rw [one_pow, one_mul]
  simp only [mul_one] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **THE WEIGHTS OF THE MOVES NEAR A PLAQUETTE WITH THE SQUARES OF THE SUMS** of the numbers of the
    rows. -/
theorem sum_nearWeight_sq_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ)
    {s₀ : ℝ} (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) (P : Plaquette4D N)
    (J : Finset ((Fin 4 → Bool) × Site4D N)) :
    ∑ p ∈ J, ∑ b, nearWeight β δ C m₀ P p b *
      (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q|) ^ 2 ≤ 32 * (C * shell δ) ^ 2 := by
  classical
  have hC := forms_nonneg h
  have hsh := shell_nonneg δ
  obtain ⟨Q, hQ⟩ : ∃ Q : β → ℝ,
    ∀ b, Q b = (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q|) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hQ0 : ∀ b, 0 ≤ Q b := fun b ↦ by
    rw [hQ]
    exact sq_nonneg _
  have hQ1 : ∑ b, Q b ≤ C * shell δ := by
    refine le_trans (le_of_eq ?_) (sum_sq_sum_abs_le h hδ hN hs)
    exact sum_congr rfl fun b _ ↦ hQ b
  obtain ⟨v, hv⟩ : ∃ v : (Fin 4 → Bool) × Site4D N → ℝ, ∀ p, v p = if p.1 = (fun _ ↦ true) then
    32 * C * Real.exp (-(δ * siteInfDist (centre N m₀ + p.2) P.1)) else 0 := ⟨_, fun _ ↦ rfl⟩
  have hv0 : ∀ p, 0 ≤ v p := fun p ↦ by
    rw [hv]
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) hC) (Real.exp_pos _).le
    · exact le_rfl
  have hv1 : ∑ p, v p ≤ 32 * C * shell δ := by
    rw [Fintype.sum_prod_type, sum_eq_single fun _ ↦ true]
    · have h2 : ∀ z : Site4D N, v (fun _ ↦ true, z) =
          32 * C * Real.exp (-(δ * siteInfDist (P.1 - centre N m₀) z)) := by
        intro z
        rw [hv, ite_eq_left rfl]
        have h3 : siteInfDist (centre N m₀ + z) P.1 = siteInfDist (P.1 - centre N m₀) z := by
          rw [siteInfDist_eq_zero_sub (centre N m₀ + z), siteInfDist_symm (P.1 - centre N m₀) z,
            siteInfDist_eq_zero_sub z]
          exact congrArg (siteInfDist 0) (by abel)
        rw [h3]
      rw [sum_congr rfl fun z _ ↦ h2 z, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_sites_le hδ _) (mul_nonneg (by norm_num) hC)
    · intro σ _ hσ
      refine sum_eq_zero fun z _ ↦ ?_
      rw [hv]
      exact ite_eq_right hσ
    · exact fun h2 ↦ absurd (mem_univ _) h2
  have e1 : ∑ p ∈ J, ∑ b, nearWeight β δ C m₀ P p b *
      (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q|) ^ 2 = ∑ p ∈ J, v p * ∑ b, Q b := by
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hQ, hv]
    rfl
  rw [e1, ← sum_mul]
  have h4 : ∑ p ∈ J, v p ≤ 32 * C * shell δ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun p _ _ ↦ hv0 p).trans hv1
  refine (mul_le_mul h4 hQ1 (sum_nonneg fun b _ ↦ hQ0 b) (by positivity)).trans (le_of_eq ?_)
  ring

/-- The square of a distance against an exponential of half the rate. -/
theorem sq_mul_exp_le (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    (4 * t) ^ 2 * Real.exp (-(δ * t)) ≤ 128 / δ ^ 2 * Real.exp (-(δ / 2 * t)) := by
  have h1 := Real.pow_div_factorial_le_exp (δ / 2 * t) (mul_nonneg (half_pos hδ).le ht) 2
  have h2 : Real.exp (δ / 2 * t) * Real.exp (-(δ * t)) = Real.exp (-(δ / 2 * t)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h3 : (4 * t) ^ 2 = 128 / δ ^ 2 * ((δ / 2 * t) ^ 2 / ((2 : ℕ).factorial : ℝ)) := by
    have h4 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have h6 : δ ^ 2 * (δ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt hδ))
    rw [h4, div_eq_mul_inv 128]
    linear_combination (-(16 * t ^ 2)) * h6
  rw [h3, ← h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The bound of the squares of the masses of the rows. -/
def massNumber (δ C : ℝ) : ℝ := 128 * shell (δ / 2) * C / δ ^ 2

/-- **THE SQUARES OF THE MASSES OF THE ROWS** add up to a number free of the volume and of the box:
    the energy that the squares of a field cost. -/
theorem sum_sq_mass_le (h : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ) {s₀ : ℝ}
    (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1) :
    ∑ b, mass (starts β m₀ b) (levelRows W x s₀ m₀ b) ^ 2 ≤ massNumber δ C := by
  have h1 := sum_sq_abs_row_le h hN hs (fun b e ↦ 4 * (siteInfDist (x b) e.1 : ℝ))
    (G := 128 / δ ^ 2 * (4 * shell (δ / 2)))
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (shell_nonneg _))) fun b ↦ by
      refine (sum_le_sum fun e _ ↦ sq_mul_exp_le hδ (Nat.cast_nonneg (siteInfDist (x b) e.1))).trans
        ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_links_le (half_pos hδ) (x b)) (by positivity)
  have h2 : ∀ b, mass (starts β m₀ b) (levelRows W x s₀ m₀ b) ^ 2 ≤
      (∑ q : Place (2 * m₀ + 2), |levelRows W x s₀ m₀ b q| *
        (4 * (siteInfDist (x b) (pt (cubeCorner m₀ (x b)) (num q.1)) : ℝ))) ^ 2 := by
    intro b
    refine pow_le_pow_left₀ (mass_nonneg _ _) ?_ 2
    unfold mass
    refine sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 := card_strips_le hN (x b) q
    have h4 : ((strips (mid m₀) q).card : ℝ) ≤
        ((4 * siteInfDist (x b) (pt (cubeCorner m₀ (x b)) (num q.1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h3
    rw [Nat.cast_mul, Nat.cast_ofNat] at h4
    exact h4
  refine (sum_le_sum fun b _ ↦ h2 b).trans (h1.trans (le_of_eq ?_))
  unfold massNumber
  ring

end Numbers

end

end Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
