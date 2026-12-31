/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D
import Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
/-!
# Two clean fields are compared by the action of a level from its forms

Namespace `Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D`.

## What it binds

`movedPoint p z`: the coordinates of the pull-back by the move `p` of a point `z` of the chart of
the unit field; each colour is moved as a real field, with the opposite sign where the move turns
the link. `unitForm F y`: the form of the second derivatives of an action `F` at the unit field, in
the chart. `formError`, `restOf`: the numbers by which the action is near its sum of squares.

## What it proves

1. `form_eq_of_line`: two lines on which a function is the same have the same form of the second
   derivatives at a critical point.
2. `pullBack_unitChart`: THE PULL-BACK OF A POINT OF THE CHART IS A POINT OF THE CHART.
3. `unitForm_moved`: the form of an action that no move changes is the same at a point and at the
   point of its pull-back.
4. `unitForm_near_rows`: if the form of the second derivatives at the unit field is the sum of the
   squares of the forms of the level, up to `ε₁` times the square of the point, then it is the
   quadratic form of the rows of one box, up to `formError` times the square of the point.
5. `energy_le_drop_of_forms`: THE COMPARISON. The energy of a clean field `U` on a set of plaquettes
   is at most `768 C shell δ` times the drop `F U - F U'` to a clean field `U'` that is equal to it
   off the inner part of a box, a small part of the energy of `U` near the set, a number times the
   energy of `U'` near it, and the errors of the exchanges.

## The proof

The action does not change under a move, so the mean over all moves of the distance between its form
and the squares of the forms of the level is the distance between its form and the quadratic form of
the rows. The rows see every plaquette, so set 1222tp applies, with the numbers of set 1222tt.

## The row

The action of a level over its coupling, compared on two clean fields. The first field is one that
cannot save, the second is a competitor with a small energy in the box: then the first has a small
energy too. This is the step from a clean outside to a small energy inside for a level above the
first.

## The constants at the values the hypotheses force

`δ` and `C` belong to the linear theory and are absolute. `t` is a negative power of the square root
of the logarithm of the coupling, `X`; the sides `l`, `m₀`, `k` of the tiles, the box and the
neighbourhood are fixed powers of `X`; `h` is a power of `X`. Then `restOf` and `errNumber` are
negative powers of `X`, and the number of the energy of `U'` is absolute up to such a term.

## The controls

For `U = U'` the drop is zero and the number of the energy of `U'` is at least one. The forged claim
says that the number `restOf` does not grow with the size of the clean field.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`form_eq_of_line`; `pullBack_eq_moved`; `movedPoint`; `pullBack_unitChart`; `movedPoint_smul`;
`sum_sq_movedPoint_le`; `unitForm`; `unitForm_moved`; `unitForm_near_rows`; `smallNearUnit_mono`;
`formError`; `restOf`; `energy_le_drop_of_forms`.

## The domain of the statements

Every torus in four dimensions that carries tiles of the side `l`; every action on the link fields
of SU(2) with the listed properties; every pair of fields that are clean in a box and equal off its
inner part.
-/

set_option autoImplicit false

namespace Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.TwistedSecondDerivative4D (hess)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (chartE)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
open Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D
open Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
open Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D
open Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D

/-! ## Section 1. The form of the second derivatives does not see a symmetry of the function -/

section Line

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {r h : ℝ}

/-- **TWO LINES ON WHICH A FUNCTION IS THE SAME HAVE THE SAME FORM** of the second derivatives at a
    critical point. -/
theorem form_eq_of_line (hr : 0 < r) (h0 : 0 ≤ h)
    (hf : ∀ z : ι → ℝ, (∀ i, |z i| ≤ r) → ContDiffAt ℝ 2 f z) (hcrit : fderiv ℝ f 0 = 0)
    (hh : ∀ s, s ≤ r → ∀ z : ι → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess f z i j - hess f 0 i j| ≤ h * s) {y y' : ι → ℝ}
    (hy : ∀ t : ℝ, f (t • y') = f (t • y)) :
    ∑ i, ∑ j, hess f 0 i j * (y' i * y' j) = ∑ i, ∑ j, hess f 0 i j * (y i * y j) := by
  obtain ⟨H, hH⟩ : ∃ H : (ι → ℝ) → ℝ, ∀ z, H z = ∑ i, ∑ j, hess f 0 i j * (z i * z j) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : ℝ, 0 < M ∧ (∀ i, |y i| ≤ M) ∧ ∀ i, |y' i| ≤ M := by
    have p1 : 0 ≤ ∑ i, |y i| := sum_nonneg fun _ _ ↦ abs_nonneg _
    have p2 : 0 ≤ ∑ i, |y' i| := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨1 + ∑ i, |y i| + ∑ i, |y' i|, by linarith only [p1, p2], fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 := single_le_sum (f := fun i ↦ |y i|) (fun j _ ↦ abs_nonneg (y j)) (mem_univ i)
      linarith only [h1, p2]
    · have h1 := single_le_sum (f := fun i ↦ |y' i|) (fun j _ ↦ abs_nonneg (y' j)) (mem_univ i)
      linarith only [h1, p1]
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℝ, ∀ z, S z = ∑ i, z i ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hS0 : ∀ z, 0 ≤ S z := fun z ↦ by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have key : ∀ t : ℝ, 0 < t → t * M ≤ r → |H y' - H y| ≤ 2 * h * M * (S y' + S y) * t := by
    intro t ht htr
    have one : ∀ z : ι → ℝ, (∀ i, |z i| ≤ M) →
        |f (t • z) - f 0 - 1 / 2 * (t ^ 2 * H z)| ≤ h * (t * M) * (t ^ 2 * S z) := by
      intro z hz
      have h1 := abs_sub_second_le hf hcrit htr (hh (t * M) htr) (z := t • z) fun i ↦ by
        change |t * z i| ≤ t * M
        rw [abs_mul, abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left (hz i) ht.le
      have e1 : ∑ i, ∑ j, hess f 0 i j * ((t • z) i * (t • z) j) = t ^ 2 * H z := by
        rw [hH, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        change hess f 0 i j * (t * z i * (t * z j)) = t ^ 2 * (hess f 0 i j * (z i * z j))
        ring
      have e2 : ∑ i, (t • z) i ^ 2 = t ^ 2 * S z := by
        rw [hS, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        change (t * z i) ^ 2 = t ^ 2 * z i ^ 2
        ring
      rw [e1, e2] at h1
      exact h1
    have a := abs_le.mp (one y' hM2)
    have b := abs_le.mp (one y hM1)
    rw [hy t] at a
    have ht2 : 0 < t ^ 2 := by positivity
    have c : |t ^ 2 * (H y' - H y)| ≤ t ^ 2 * (2 * h * M * (S y' + S y) * t) := by
      rw [abs_le]
      constructor
      · linarith only [a.1, a.2, b.1, b.2]
      · linarith only [a.1, a.2, b.1, b.2]
    rw [abs_mul, abs_of_pos ht2] at c
    exact le_of_mul_le_mul_left c ht2
  have last : |H y' - H y| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ : ∃ K, K = 2 * h * M * (S y' + S y) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by
      rw [hK]
      exact mul_nonneg (by positivity) (add_nonneg (hS0 _) (hS0 _))
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (r / M) (ε / (K + 1)) := ⟨_, rfl⟩
    have t0 : 0 < t := by
      rw [ht]
      exact lt_min (by positivity) (by positivity)
    have t1 : t * M ≤ r := by
      have h1 : t ≤ r / M := by
        rw [ht]
        exact min_le_left _ _
      exact (le_div_iff₀ hM0).mp h1
    have t2 : t * (K + 1) ≤ ε := by
      have h1 : t ≤ ε / (K + 1) := by
        rw [ht]
        exact min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp h1
    have h2 := key t t0 t1
    rw [← hK] at h2
    linarith only [h2, t0, t2]
  rw [← hH, ← hH]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp last)

end Line

/-! ## Section 2. The moves of the torus in the chart of the unit field -/

section Moved

variable {N : Fin 4 → ℕ}

/-- The pull-back by a move reads one link, or its inverse. -/
theorem pullBack_eq_moved {G : Type*} [Group G] (p : (Fin 4 → Bool) × Site4D N) (U : Link4D N → G)
    (e : Link4D N) : pullBack (isoMap p.1 p.2) U e =
      if p.1 e.2 then U (movedLink p.1 p.2 e) else (U (movedLink p.1 p.2 e))⁻¹ := by
  change moveVal U (if p.1 e.2 then Move.up else Move.down) (onSites (isoMap p.1 p.2) e.1)
    (onSites (isoMap p.1 p.2) (shiftSite4D e.1 e.2)) e.2 = _
  unfold movedLink
  cases p.1 e.2 <;> rfl

/-- The coordinates of the pull-back of a point of the chart: each colour is moved as a real
    field. -/
def movedPoint (p : (Fin 4 → Bool) × Site4D N) (z : Link4D N × Fin dim2 → ℝ) :
    Link4D N × Fin dim2 → ℝ := fun i ↦ moveField p (fun e ↦ z (e, i.2)) i.1

/-- **THE PULL-BACK OF A POINT OF THE CHART IS A POINT OF THE CHART.** -/
theorem pullBack_unitChart (p : (Fin 4 → Bool) × Site4D N) (z : Link4D N × Fin dim2 → ℝ) :
    pullBack (isoMap p.1 p.2) (unitChart z) = unitChart (movedPoint p z) := by
  funext e
  rw [pullBack_eq_moved]
  rcases Bool.eq_false_or_eq_true (p.1 e.2) with hb | hb
  · have h3 : (fun k ↦ movedPoint p z (e, k)) = fun k ↦ z (movedLink p.1 p.2 e, k) :=
      funext fun k ↦ (moveField_eq p _ e).trans (ite_eq_left hb)
    rw [ite_eq_left hb]
    exact (congrArg (fun v ↦ chartE (WithLp.toLp 2 v)) h3).symm
  · have hb' : ¬p.1 e.2 = true := by
      rw [hb]
      exact Bool.false_ne_true
    have h3 : (fun k ↦ movedPoint p z (e, k)) = fun k ↦ (-z) (movedLink p.1 p.2 e, k) :=
      funext fun k ↦ (moveField_eq p _ e).trans (ite_eq_right hb')
    rw [ite_eq_right hb', ← unitChart_neg]
    exact (congrArg (fun v ↦ chartE (WithLp.toLp 2 v)) h3).symm

theorem movedPoint_smul (p : (Fin 4 → Bool) × Site4D N) (t : ℝ) (z : Link4D N × Fin dim2 → ℝ) :
    movedPoint p (t • z) = t • movedPoint p z := by
  funext i
  change moveField p (fun e ↦ t * z (e, i.2)) i.1 = t * moveField p (fun e ↦ z (e, i.2)) i.1
  rw [moveField_eq, moveField_eq]
  rcases Bool.eq_false_or_eq_true (p.1 i.1.2) with hb | hb
  · rw [ite_eq_left hb, ite_eq_left hb]
  · have hb' : ¬p.1 i.1.2 = true := by
      rw [hb]
      exact Bool.false_ne_true
    rw [ite_eq_right hb', ite_eq_right hb', mul_neg]

variable [∀ μ, NeZero (N μ)]

/-- A move does not make the square of a point of the chart larger. -/
theorem sum_sq_movedPoint_le (p : (Fin 4 → Bool) × Site4D N) (z : Link4D N × Fin dim2 → ℝ) :
    ∑ i, movedPoint p z i ^ 2 ≤ ∑ i, z i ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact sum_le_sum fun k _ ↦ sum_sq_moveField_le p fun e ↦ z (e, k)

end Moved
/-! ## Section 3. The quadratic form of the rows is that of the action -/

section Second

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ} {m₀ : ℕ}
  {F : (Link4D N → SU2Group) → ℝ}

/-- The form of the second derivatives of an action at the unit field, in the chart. -/
def unitForm (F : (Link4D N → SU2Group) → ℝ) (y : Link4D N × Fin dim2 → ℝ) : ℝ :=
  ∑ i, ∑ j, hess (fun z : Link4D N × Fin dim2 → ℝ ↦ F (unitChart z)) 0 i j * (y i * y j)

/-- **THE FORM OF AN ACTION THAT NO MOVE CHANGES** is the same at a point of the chart and at the
    point of its pull-back. -/
theorem unitForm_moved (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V) {R h : ℝ}
    (hR : 0 < R) (h0 : 0 ≤ h) (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s)
    (p : (Fin 4 → Bool) × Site4D N) (y : Link4D N × Fin dim2 → ℝ) :
    unitForm F (movedPoint p y) = unitForm F y := by
  have hcrit : fderiv ℝ (fun z : Link4D N × Fin dim2 → ℝ ↦ F (unitChart z)) 0 = 0 :=
    fderiv_unit_eq_zero hg ((hd 0 fun i ↦ by
      change |(0 : ℝ)| ≤ R
      rw [abs_zero]
      exact hR.le).differentiableAt (by norm_num))
  refine form_eq_of_line hR h0 hd hcrit hh fun t ↦ ?_
  rw [← movedPoint_smul, ← pullBack_unitChart, hiso]

/-- **THE QUADRATIC FORM OF THE ROWS IS THAT OF THE ACTION.** If at the unit field the form of the
    second derivatives of the action is the sum over the colours of the squares of the forms of the
    level, up to `ε₁` times the square of the point, then it is the quadratic form of the rows, up
    to this and the errors of the rows. -/
theorem unitForm_near_rows (hL : LevelForms W x δ C) (hδ : 0 < δ) (hN : ∀ μ, 2 * m₀ + 2 ≤ N μ)
    {s₀ : ℝ} (hs : s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V) {R h : ℝ}
    (hR : 0 < R) (h0 : 0 ≤ h) (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s)
    {ε₁ : ℝ} (hnear : ∀ y : Link4D N × Fin dim2 → ℝ,
      |unitForm F y - ∑ k, ∑ b, W b (fun e ↦ y (e, k)) ^ 2| ≤ ε₁ * ∑ i, y i ^ 2) (hε₁ : 0 ≤ ε₁)
    {η : ℝ} (hη : 0 < η) (y : Link4D N × Fin dim2 → ℝ) :
    |unitForm F y - ∑ k, rowEnergy (starts β m₀) (levelRows W x s₀ m₀) fun e ↦ y (e, k)| ≤
      (ε₁ + (η * (4 * shell δ * C) + (1 + η⁻¹) * rowError δ C m₀)) * ∑ i, y i ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, y i ^ 2 := ⟨_, rfl⟩
  have hSk : ∑ k, ∑ e, y (e, k) ^ 2 = S := by
    have h0 : ∑ i, y i ^ 2 = ∑ k, ∑ e, y (e, k) ^ 2 := Fintype.sum_prod_type_right _
    rw [hS, h0]
  have hcard : s₀ ^ 2 * (Fintype.card ((Fin 4 → Bool) × Site4D N) : ℝ) = 1 := by
    rw [card_moves]
    exact hs
  -- the mean over the moves of the distance of the two forms
  have h1 : unitForm F y - ∑ k, moveMean W x s₀ m₀ (fun e ↦ y (e, k)) =
      ∑ g, s₀ ^ 2 * (unitForm F (movedPoint g y) -
        ∑ k, ∑ b, W b (fun e ↦ movedPoint g y (e, k)) ^ 2) := by
    have h2 : ∑ k, moveMean W x s₀ m₀ (fun e ↦ y (e, k)) =
        s₀ ^ 2 * ∑ g, ∑ k, ∑ b, W b (fun e ↦ movedPoint g y (e, k)) ^ 2 := by
      rw [sum_comm (s := (univ : Finset ((Fin 4 → Bool) × Site4D N))), mul_sum]
      exact sum_congr rfl fun k _ ↦ sum_sq_placed_eq s₀ fun e ↦ y (e, k)
    have h3 : ∑ g : (Fin 4 → Bool) × Site4D N, unitForm F (movedPoint g y) =
        Fintype.card ((Fin 4 → Bool) × Site4D N) * unitForm F y := by
      rw [sum_congr rfl fun g _ ↦ unitForm_moved hg hiso hR h0 hd hh g y, sum_const, card_univ,
        nsmul_eq_mul]
    rw [← mul_sum, sum_sub_distrib, h2, h3]
    linear_combination (-(unitForm F y)) * hcard
  have h4 : |unitForm F y - ∑ k, moveMean W x s₀ m₀ fun e ↦ y (e, k)| ≤ ε₁ * S := by
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∀ g ∈ (univ : Finset ((Fin 4 → Bool) × Site4D N)),
        |s₀ ^ 2 * (unitForm F (movedPoint g y) -
          ∑ k, ∑ b, W b (fun e ↦ movedPoint g y (e, k)) ^ 2)| ≤ s₀ ^ 2 * (ε₁ * S) := by
      intro g _
      rw [abs_mul, abs_of_nonneg (sq_nonneg s₀)]
      refine mul_le_mul_of_nonneg_left ((hnear (movedPoint g y)).trans ?_) (sq_nonneg s₀)
      rw [hS]
      exact mul_le_mul_of_nonneg_left (sum_sq_movedPoint_le g y) hε₁
    refine (sum_le_card_nsmul _ _ _ h5).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul]
    linear_combination (ε₁ * S) * hcard
  -- the rows against the mean
  obtain ⟨K, hK⟩ : ∃ K, K = η * (4 * shell δ * C) + (1 + η⁻¹) * rowError δ C m₀ := ⟨_, rfl⟩
  have h6 : |∑ k, moveMean W x s₀ m₀ (fun e ↦ y (e, k)) -
      ∑ k, rowEnergy (starts β m₀) (levelRows W x s₀ m₀) fun e ↦ y (e, k)| ≤ K * S := by
    rw [← sum_sub_distrib, ← hSk, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_sub_comm, hK]
    exact abs_rowEnergy_sub_le hL hδ hN hs (fun e ↦ y (e, k)) hη
  rw [← hK, ← hS]
  have h7 := abs_add_le (unitForm F y - ∑ k, moveMean W x s₀ m₀ fun e ↦ y (e, k))
    (∑ k, moveMean W x s₀ m₀ (fun e ↦ y (e, k)) -
      ∑ k, rowEnergy (starts β m₀) (levelRows W x s₀ m₀) fun e ↦ y (e, k))
  rw [sub_add_sub_cancel] at h7
  linarith only [h7, h4, h6]

end Second

/-! ## Section 4. Two clean fields and the action of a level -/

section Compare

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C : ℝ}
  {F : (Link4D N → SU2Group) → ℝ}

theorem smallNearUnit_mono {Φ : (Link4D N → SU2Group) → ℝ} {H H' r t : ℝ} (hH : H ≤ H')
    (h : SmallNearUnit (offOne quatHom) Φ H r t) : SmallNearUnit (offOne quatHom) Φ H' r t := by
  intro V s s0 st hV he
  refine (h V s s0 st hV he).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg s)) (Nat.cast_nonneg _)

/-- The error of the quadratic form of the rows against that of the action. -/
def formError (δ C ε₁ η : ℝ) (m₀ : ℕ) : ℝ :=
  ε₁ + (η * (4 * shell δ * C) + (1 + η⁻¹) * rowError δ C m₀)

/-- The number by which the action is near its sum of squares, for tiles of the side `l`. -/
def restOf (δ C ε₁ η h t : ℝ) (m₀ l : ℕ) : ℝ :=
  restNumber (2 * m₀ + 2) h (formError δ C ε₁ η m₀) (6 * l) t (C * shell δ)

/-- **THE COMPARISON OF THE ACTIONS OF TWO CLEAN FIELDS FROM THE FORMS OF THE LEVEL.** Let `F` be
    the action of a level over its coupling: unchanged by gauge transformations and by the moves of
    the torus, with the exchanges for one link and for a box, with second derivatives in the chart
    of the unit field whose rows change by at most `h s` over the box with the half side `s`, and
    whose form at the unit field is that of the forms of the level up to `ε₁`. Let `U` and `U'` be
    clean in a box and equal off its inner part. Then the energy of `U` on a set of plaquettes is at
    most `768 C shell δ` times the drop `F U - F U'`, a small part of the energy of `U` near it, a
    number times the energy of `U'` near it, and the errors of the exchanges. No number sees the
    volume. -/
theorem energy_le_drop_of_forms (hL : LevelForms W x δ C) (hδ : 0 < δ) {m₀ k l K : ℕ}
    {mt r : Fin 4 → ℕ} {D : ℕ} (hN : ∀ μ, 2 * (2 * m₀ + 2 + k) + 2 < N μ) {t ηe ηb : ℝ}
    (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hD : 2 * m₀ + 2 + 1 ≤ D) (hl : D + 1 ≤ l)
    (T : TileNumbers N l K mt r) (hF : LinkExchange (offOne quatHom) (t + 4 * t) D ηe F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) ηb F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V) {R h : ℝ}
    (hR : 0 < R) (hh0 : 0 ≤ h) (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s)
    {ε₁ η : ℝ} (hε₁ : 0 ≤ ε₁) (hη : 0 < η) (hnear : ∀ y : Link4D N × Fin dim2 → ℝ,
      |unitForm F y - ∑ k, ∑ b, W b (fun e ↦ y (e, k)) ^ 2| ≤ ε₁ * ∑ i, y i ^ 2)
    (hR3 : 3 * (6 * (l : ℝ) * t) ≤ R)
    (hρ : 3 / 2 * (6 * (l : ℝ) * t) < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (h6 : 6 * (6 * (l : ℝ) * t) ≤ 1)
    (h85 : 85 * ((2 * m₀ + 2 : ℕ) : ℝ) * (6 * (l : ℝ) * t) ≤ 1) {U U' : Link4D N → SU2Group}
    (hU : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {P₁ S : Finset (Plaquette4D N)}
    {J : Finset ((Fin 4 → Bool) × Site4D N)} {B : Finset (Site4D N)}
    (hP₁ : ∀ P ∈ P₁, around (2 * m₀ + 2 + k) P.1 ⊆ heightBox N ((K + 1) * l))
    (hJ : ∀ P ∈ P₁, nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P ⊆ J)
    (hJ' : ∀ p, p ∉ J → ∀ e ∈ boxSet (0 : Site4D N) (2 * m₀ + 2),
      U (movedLink p.1 p.2 e) = U' (movedLink p.1 p.2 e))
    (hB : ∀ p ∈ J, ∀ a : Fin 4 → ℕ, (∀ μ, a μ < 2 * m₀ + 2) →
      onSites (isoMap p.1 p.2) (pt 0 a) ∈ B)
    (hS : ∀ (p : Plaquette4D N) z ν, U' (z, ν) ≠ U (z, ν) →
      (∀ κ, Within (2 * l) (z κ) (p.1 κ)) → p ∈ S)
    (hS₁ : ∀ P ∈ P₁, ∀ P', squaresIn (around (2 * m₀ + 2 + k) P.1) P' → P' ∈ S)
    (hS₂ : ∀ P : Plaquette4D N, P.1 ∈ B → P ∈ S) :
    ∑ P ∈ P₁, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤
      768 * C * shell δ * (F U - F U') +
        (errNumber (2 * m₀ + 2) (2 * m₀ + 2 + k) (32 * (C * shell δ) ^ 2) (seeError δ C m₀ k) t *
            (6 * (2 * ((2 * m₀ + 2 + k : ℕ) : ℝ) + 2) ^ 4) +
          768 * C * shell δ * (26244 * (l : ℝ) ^ 4 * restOf δ C ε₁ η h t m₀ l)) *
            ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 +
        768 * C * shell δ * (64 * massNumber δ C +
          26244 * (l : ℝ) ^ 4 * restOf δ C ε₁ η h t m₀ l) *
            ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U' P)‖ ^ 2 +
        768 * C * shell δ * exchangeError K l ηe ηb := by
  have hC := forms_nonneg hL
  have hsh := shell_nonneg δ
  have hN1 : ∀ μ, 2 * m₀ + 2 ≤ N μ := fun μ ↦ by
    have h1 := hN μ
    omega
  have hN2 : ∀ μ, 2 * (2 * m₀ + 2 + k) < N μ := fun μ ↦ by
    have h1 := hN μ
    omega
  have hcard : (0 : ℝ) < 16 * Fintype.card (Site4D N) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨s₀, hs⟩ : ∃ s₀ : ℝ, s₀ ^ 2 * (16 * Fintype.card (Site4D N)) = 1 := by
    refine ⟨(√(16 * (Fintype.card (Site4D N) : ℝ)))⁻¹, ?_⟩
    rw [inv_pow, Real.sq_sqrt hcard.le, inv_mul_cancel₀ (ne_of_gt hcard)]
  have hrow0 : 0 ≤ rowError δ C m₀ := rowError_nonneg hL
  have hform0 : 0 ≤ formError δ C ε₁ η m₀ := by
    unfold formError
    positivity
  -- the action beside its sum of squares near the unit field
  have hsmall := smallNearUnit_sub_squares (w := starts β m₀) (c := levelRows W x s₀ m₀) hg hd hh
    hh0 hform0 (fun y ↦ unitForm_near_rows hL hδ hN1 hs hg hiso hR hh0 hd hh hnear hε₁ hη y)
    (r := 6 * (l : ℝ)) (t := t) (by positivity) hR3 hρ h6 h85
  have hrest : restNumber (2 * m₀ + 2) h (formError δ C ε₁ η m₀) (6 * (l : ℝ)) t
      (∑ a, (∑ q, |levelRows W x s₀ m₀ a q|) ^ 2) ≤ restOf δ C ε₁ η h t m₀ l := by
    unfold restOf restNumber
    have h1 := mul_le_mul_of_nonneg_left (sum_sq_sum_abs_le hL hδ hN1 hs)
      (by positivity : 0 ≤ 12 * (85 * ((2 * m₀ + 2 : ℕ) : ℝ) * (6 * l)) ^ 3 * t)
    linarith only [h1]
  have hH0 : 0 ≤ restOf δ C ε₁ η h t m₀ l := by
    unfold restOf restNumber
    positivity
  -- the comparison of the two fields
  have main := energy_le_drop (w := starts β m₀) (c := levelRows W x s₀ m₀)
    (ω := nearWeight β δ C m₀) (m := 2 * m₀ + 2 + k) (τ := seeError δ C m₀ k)
    (W := 32 * (C * shell δ) ^ 2) (C := 192 * C * shell δ) inside_boxCoeff h0 hηe hH0 hD hl T hF hF'
    hg hiso (smallNearUnit_mono hrest hsmall) (fun P p b ↦ nearWeight_nonneg hC P p b)
    (by
      unfold seeError
      positivity) (fun P ↦ sees_of_levelForms hL hδ hN2 hs P) hN hU hU' hin hP₁ hJ hJ' hB hS hS₁ hS₂
    (by positivity) (fun p b ↦ sum_nearWeight_plaq_le hδ hC P₁ p b) (by positivity)
    fun P ↦ sum_nearWeight_sq_le hL hδ hN1 hs P _
  have hmass := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_sq_mass_le hL hδ hN1 hs)
    (by positivity : (0 : ℝ) ≤ 4 * (192 * C * shell δ) * 64))
    (sum_nonneg fun (P : Plaquette4D N) (_ : P ∈ S) ↦
      sq_nonneg ‖dev (plaquetteHolonomy4D U' P)‖)
  refine main.trans ?_
  linarith only [hmass]

end Compare

end

end Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D
