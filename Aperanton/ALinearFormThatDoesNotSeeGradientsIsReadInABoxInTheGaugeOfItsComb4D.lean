/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
/-!
# A linear form that does not see gradients is read in a box in the gauge of its comb

Namespace `Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D`.

## What it binds

A linear form `W` of the real link fields of a torus that is zero on all gradients: a curl, or a
current, of the fine fields above a coarse field, read as a function of the coarse field. A box with
`n` places a side at a site, and the comb of paths in it from one start. `combSum` is the sum of a
field round the loop of one link: along the comb to its start, through it, and back. `moveField p A`
is the pull-back of a field by a move `p` of the torus, a translation with or without a reflection
on every axis.

## What it proves

1. `norm_comb_le`: the sum of a field of vectors along a path of a comb is at most `2 n` times its
   size for each axis.
2. `combed_pt`, `norm_combed_le`: THE FIELD IN THE GAUGE OF THE COMB of the box, with the potential
   zero off the box, is `combSum` at the inner links and at most `17 n` times the size of the field
   at all links. `combed_map`: it goes with additive maps of the values.
3. `form_sub_boxValue`: THE FORM IS READ IN THE BOX. `W B` is the sum over the inner links of the
   box of its numbers times `combSum B` (`boxValue`), and its numbers off the box times the combed
   field.
4. `sum_sq_form_sub_box_le`: THE ERROR OVER A FAMILY OF FIELDS. If the squares of the fields add up
   to at most `M ^ 2` at every link, the squares of the errors add up to at most the square of
   `17 n M` times the sum of the numbers of the form off the box.
5. `combSum_shift`, `placed`, `combSum_placed`: a sum round a link of the box at the origin under a
   move is one of the box at the site `y` under the move placed at `y`; for a fixed `y` the placed
   moves are all moves, each once.
6. `movedLink_injective`, `sum_sq_moveField_le`, `sum_moves_sq_le`: a move reads each link at most
   once, and all moves together read at one link every link at most sixteen times.
7. `boxCoeff`, `rowForm_eq_boxValue`, `sum_sq_rowForm_sub_le`: THE ROWS OF A FAMILY OF FORMS, all
   placed in the box at the origin. The rows under all moves are the form at all moved fields, up to
   its numbers off the box, in the sum of the squares over all moves.

## The proof

A form that does not see gradients has the same value at the field and at the field in any gauge.
The gauge is taken from the comb inside the box and is zero off it, so the field in this gauge is
bounded at every link by a number of the side of the box, whatever the size of the torus is. A
family of fields is one field of vectors, for which the same bounds hold; so the number of the
fields of the family stands in no bound, and the errors over all moves carry no volume.

## The row

The quadratic part of the action of a level is the sum of the squares of the curls of the finest
field and of the currents of all levels between, each a linear form of the coarse field that does
not see gradients and falls exponentially. This module gives the rows of one box from them, as the
comparison of the action with a sum of squares asks (sets 1222tk, 1222tq).

## The constants at the values the hypotheses force

With `n` of the order of the cube of the square root of the logarithm of the coupling and forms that
fall at an absolute rate, the sum of the numbers off the box is below every power of the coupling,
against `17 n`.

## The controls

The form zero: both sides are zero. The forged claim leaves out the numbers off the box: it fails
for the curl of one plaquette off the box.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`norm_line_le`; `norm_seg_le`; `norm_comb_le`; `combPot`; `combed`; `combPot_pt`; `combed_pt`;
`norm_combPot_le`; `norm_combed_le`; `combed_map`; `NullOnGradients`; `form_combed`; `form_eq_sum`;
`boxValue`; `form_sub_boxValue`; `sum_sq_form_sub_box_le`; `pt_add`; `lineHol_shift`; `wire_shift`;
`seg_shift`; `comb_shift`; `combSum_shift`; `placed`; `onSites_placed`; `shift_sub`;
`moveField_placed`; `combSum_placed`; `moveField_eq`; `sq_moveField`; `movedLink_injective`;
`sum_sq_moveField_le`; `sum_moves_sq_le`; `boxCoeff`; `inside_boxCoeff`; `rowForm_eq_boxValue`;
`sum_sq_rowForm_sub_le`.

## The domain of the statements

Every torus in four dimensions with sides of at least `n`, every start of the comb in the box, every
linear form that is zero on gradients, every real field, every move.
-/

set_option autoImplicit false

namespace Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt shift_pt
  wire seg mix comb comb_succ num num_lt innerLinks sum_innerLinks rel rel_pt)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D (movedLink
  movedLink_apply)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (sumField combLink
  combSum comb_map)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D (Place
  Inside moveField rowForm)

/-! ## Section 1. The paths of a comb through a field of vectors -/

section Paths

variable {N : Fin 4 → ℕ} {E : Type*} [NormedAddCommGroup E] {B : Link4D N → E} {M : ℝ}

theorem norm_line_le (hB : ∀ e, ‖B e‖ ≤ M) (x : Site4D N) (μ : Fin 4) (m : ℕ) :
    ‖(axisHol (sumField B) x μ m).toAdd‖ ≤ m * M := by
  induction m with
  | zero =>
    refine le_of_eq ?_
    rw [axisHol_zero, Nat.cast_zero, zero_mul, toAdd_one, norm_zero]
  | succ m ih =>
    have h1 : (axisHol (sumField B) x μ (m + 1)).toAdd =
        (axisHol (sumField B) x μ m).toAdd + B (along x μ m, μ) := by
      rw [axisHol_succ]
      rfl
    rw [h1, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    linarith only [ih, hB (along x μ m, μ)]

theorem norm_seg_le (hB : ∀ e, ‖B e‖ ≤ M) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (p q : ℕ) :
    ‖(seg (sumField B) x₀ a k p q).toAdd‖ ≤ ((p : ℝ) + q) * M := by
  have h1 : (seg (sumField B) x₀ a k p q).toAdd =
      -(axisHol (sumField B) (pt x₀ (Function.update a k 0)) k p).toAdd +
        (axisHol (sumField B) (pt x₀ (Function.update a k 0)) k q).toAdd := rfl
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  linarith only [norm_line_le hB (pt x₀ (Function.update a k 0)) k p,
    norm_line_le hB (pt x₀ (Function.update a k 0)) k q]

/-- The path of a comb has at most `2 n` links on every axis. -/
theorem norm_comb_le (hB : ∀ e, ‖B e‖ ≤ M) (hM : 0 ≤ M) (x₀ : Site4D N) {n : ℕ}
    {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ ≤ n) (hz : ∀ μ, z μ ≤ n) (k : ℕ) :
    ‖(comb (sumField B) x₀ w z k).toAdd‖ ≤ 2 * n * k * M := by
  induction k with
  | zero =>
    have h1 : (comb (sumField B) x₀ w z 0).toAdd = 0 := rfl
    rw [h1, norm_zero]
    positivity
  | succ k ih =>
    have h0 : 2 * (n : ℝ) * k * M ≤ 2 * n * ((k + 1 : ℕ) : ℝ) * M := by
      have h2 : (0 : ℝ) ≤ 2 * n * M := by positivity
      rw [Nat.cast_succ]
      linarith only [h2]
    by_cases hk : k < 4
    · have e1 : (comb (sumField B) x₀ w z (k + 1)).toAdd = (comb (sumField B) x₀ w z k).toAdd +
          (seg (sumField B) x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩)).toAdd := by
        have h1 : comb (sumField B) x₀ w z (k + 1) = comb (sumField B) x₀ w z k *
            seg (sumField B) x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
          comb_succ (sumField B) x₀ w z ⟨k, hk⟩
        rw [h1]
        rfl
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have h2 := norm_seg_le hB x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩)
      have h3 : ((w ⟨k, hk⟩ : ℝ) + z ⟨k, hk⟩) * M ≤ 2 * n * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        have h4 : (w ⟨k, hk⟩ : ℝ) ≤ n := Nat.cast_le.mpr (hw _)
        have h5 : (z ⟨k, hk⟩ : ℝ) ≤ n := Nat.cast_le.mpr (hz _)
        linarith only [h4, h5]
      rw [Nat.cast_succ]
      linarith only [ih, h2, h3]
    · have e1 : comb (sumField B) x₀ w z (k + 1) = comb (sumField B) x₀ w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      rw [e1]
      exact ih.trans h0

end Paths

/-! ## Section 2. The field in the gauge of a comb in a box -/

section Combed

variable {N : Fin 4 → ℕ} {E : Type*} [NormedAddCommGroup E] {B : Link4D N → E} {M : ℝ}
  {x₀ : Site4D N} {w : Fin 4 → ℕ} {n : ℕ}

/-- The potential of a comb in the box with `n` places a side at `x₀`, and zero off the box. -/
def combPot (B : Link4D N → E) (x₀ : Site4D N) (w : Fin 4 → ℕ) (n : ℕ) (y : Site4D N) : E :=
  if ∀ μ, rel x₀ y μ < n then (comb (sumField B) x₀ w (rel x₀ y) 4).toAdd else 0

/-- **THE FIELD IN THE GAUGE OF THE COMB OF A BOX**: inside the box it is the sum round the loop of
    each link, and off the box it is the field. -/
def combed (B : Link4D N → E) (x₀ : Site4D N) (w : Fin 4 → ℕ) (n : ℕ) (e : Link4D N) : E :=
  combPot B x₀ w n e.1 + B e - combPot B x₀ w n (shiftSite4D e.1 e.2)

theorem combPot_pt (hn : ∀ μ, n ≤ N μ) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < n) :
    combPot B x₀ w n (pt x₀ a) = (comb (sumField B) x₀ w a 4).toAdd := by
  unfold combPot
  rw [rel_pt x₀ fun μ ↦ (ha μ).trans_le (hn μ)]
  exact ite_eq_left ha

/-- Inside the box the combed field is the linear part of a link in the gauge of the comb. -/
theorem combed_pt (hn : ∀ μ, n ≤ N μ) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < n) {i : Fin 4}
    (hi : a i + 1 < n) : combed B x₀ w n (pt x₀ a, i) = combSum B x₀ w a i := by
  have h1 : shiftSite4D (pt x₀ a) i = pt x₀ (Function.update a i (a i + 1)) := shift_pt x₀ a i
  have ha' : ∀ μ, Function.update a i (a i + 1) μ < n := by
    intro μ
    by_cases h : μ = i
    · rw [h, Function.update_self]
      exact hi
    · rw [Function.update_of_ne h]
      exact ha μ
  change combPot B x₀ w n (pt x₀ a) + B (pt x₀ a, i) -
    combPot B x₀ w n (shiftSite4D (pt x₀ a) i) = _
  rw [h1, combPot_pt hn ha, combPot_pt hn ha', sub_eq_add_neg]
  rfl

theorem norm_combPot_le (hB : ∀ e, ‖B e‖ ≤ M) (hM : 0 ≤ M) (hw : ∀ μ, w μ < n) (y : Site4D N) :
    ‖combPot B x₀ w n y‖ ≤ 8 * n * M := by
  unfold combPot
  by_cases h : ∀ μ, rel x₀ y μ < n
  · rw [ite_eq_left h]
    refine (norm_comb_le hB hM x₀ (fun μ ↦ (hw μ).le) (fun μ ↦ (h μ).le) 4).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [ite_eq_right h, norm_zero]
    positivity

theorem norm_combed_le (hB : ∀ e, ‖B e‖ ≤ M) (hM : 0 ≤ M) (hw : ∀ μ, w μ < n) (e : Link4D N) :
    ‖combed B x₀ w n e‖ ≤ 17 * n * M := by
  have h1 := norm_combPot_le (x₀ := x₀) hB hM hw e.1
  have h2 := norm_combPot_le (x₀ := x₀) hB hM hw (shiftSite4D e.1 e.2)
  have h3 : M ≤ n * M := by
    have h4 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) (hw 0))
    exact le_mul_of_one_le_left hM h4
  unfold combed
  refine (norm_sub_le _ _).trans ?_
  have h5 := norm_add_le (combPot B x₀ w n e.1) (B e)
  linarith only [h1, h2, h3, h5, hB e]

/-- The combed field goes with additive maps of the values. -/
theorem combed_map {E' : Type*} [NormedAddCommGroup E'] (f : E →+ E') (B : Link4D N → E)
    (x₀ : Site4D N) (w : Fin 4 → ℕ) (n : ℕ) (e : Link4D N) :
    combed (fun e ↦ f (B e)) x₀ w n e = f (combed B x₀ w n e) := by
  have h1 : ∀ y, combPot (fun e ↦ f (B e)) x₀ w n y = f (combPot B x₀ w n y) := by
    intro y
    have h2 : (comb (sumField fun e ↦ f (B e)) x₀ w (rel x₀ y) 4).toAdd =
        f (comb (sumField B) x₀ w (rel x₀ y) 4).toAdd :=
      congrArg Multiplicative.toAdd
        (comb_map (AddMonoidHom.toMultiplicative f) (sumField B) x₀ w (rel x₀ y) 4)
    unfold combPot
    by_cases h : ∀ μ, rel x₀ y μ < n
    · rw [ite_eq_left h, ite_eq_left h, h2]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  unfold combed
  rw [h1, h1, map_sub, map_add]

end Combed

/-! ## Section 3. The cut of a linear form that does not see gradients -/

section Cut

variable {N : Fin 4 → ℕ} {B : Link4D N → ℝ} {M : ℝ} {x₀ : Site4D N} {w : Fin 4 → ℕ} {n : ℕ}

/-- **A LINEAR FORM THAT DOES NOT SEE GRADIENTS.** -/
def NullOnGradients (W : (Link4D N → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : Site4D N → ℝ, W (fun e ↦ f e.1 - f (shiftSite4D e.1 e.2)) = 0

theorem form_combed {W : (Link4D N → ℝ) →ₗ[ℝ] ℝ} (hW : NullOnGradients W) :
    W (combed B x₀ w n) = W B := by
  have h1 : combed B x₀ w n =
      B + fun e ↦ combPot B x₀ w n e.1 - combPot B x₀ w n (shiftSite4D e.1 e.2) := by
    funext e
    change combPot B x₀ w n e.1 + B e - combPot B x₀ w n (shiftSite4D e.1 e.2) =
      B e + (combPot B x₀ w n e.1 - combPot B x₀ w n (shiftSite4D e.1 e.2))
    ring
  rw [h1, map_add, hW, add_zero]

variable [∀ μ, NeZero (N μ)]

/-- A linear form by its values at the fields of one link. -/
theorem form_eq_sum (W : (Link4D N → ℝ) →ₗ[ℝ] ℝ) (A : Link4D N → ℝ) :
    W A = ∑ e, W (Pi.single e 1) * A e := by
  have h1 : A = ∑ e, A e • (Pi.single e (1 : ℝ) : Link4D N → ℝ) := by
    funext e'
    rw [Finset.sum_apply, sum_eq_single e']
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro e _ he
      rw [Pi.smul_apply, Pi.single_apply, ite_eq_right fun h ↦ he h.symm, smul_zero]
    · exact fun h ↦ absurd (mem_univ e') h
  conv_lhs => rw [h1]
  rw [map_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The value of the form read in the box: the sum over the inner links of its numbers times the
    links in the gauge of the comb. -/
def boxValue (W : (Link4D N → ℝ) →ₗ[ℝ] ℝ) (x₀ : Site4D N) (w : Fin 4 → ℕ) (n : ℕ)
    (B : Link4D N → ℝ) : ℝ :=
  ∑ q : Place n, (if num q.1 q.2 + 1 < n then W (Pi.single (pt x₀ (num q.1), q.2) 1) else 0) *
    combSum B x₀ w (num q.1) q.2

/-- **A LINEAR FORM THAT DOES NOT SEE GRADIENTS IS READ IN A BOX IN THE GAUGE OF ITS COMB**, up to
    its numbers off the box times the combed field. -/
theorem form_sub_boxValue {W : (Link4D N → ℝ) →ₗ[ℝ] ℝ} (hW : NullOnGradients W)
    (hn : ∀ μ, n ≤ N μ) (B : Link4D N → ℝ) : W B - boxValue W x₀ w n B =
      ∑ e ∈ (innerLinks x₀ n)ᶜ, W (Pi.single e 1) * combed B x₀ w n e := by
  have h1 : boxValue W x₀ w n B =
      ∑ e ∈ innerLinks x₀ n, W (Pi.single e 1) * combed B x₀ w n e := by
    unfold boxValue
    rw [sum_innerLinks x₀ hn, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun z _ ↦ ?_
    change (if num z i + 1 < n then W (Pi.single (pt x₀ (num z), i) 1) else 0) *
        combSum B x₀ w (num z) i =
      if num z i + 1 < n then W (Pi.single (pt x₀ (num z), i) 1) *
        combed B x₀ w n (pt x₀ (num z), i) else 0
    by_cases h : num z i + 1 < n
    · rw [ite_eq_left h, ite_eq_left h, combed_pt hn (num_lt z) h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have h2 : W B = ∑ e, W (Pi.single e 1) * combed B x₀ w n e :=
    (form_combed hW).symm.trans (form_eq_sum W _)
  have h3 : ∑ e ∈ innerLinks x₀ n, W (Pi.single e 1) * combed B x₀ w n e +
      ∑ e ∈ (innerLinks x₀ n)ᶜ, W (Pi.single e 1) * combed B x₀ w n e =
        ∑ e, W (Pi.single e 1) * combed B x₀ w n e := sum_add_sum_compl _ _
  rw [h1, h2, ← h3, add_sub_cancel_left]

/-- **THE ERROR OF THE BOX IN THE SQUARE SUM OVER A FAMILY OF FIELDS.** If at every link the squares
    of the fields of the family add up to at most `M ^ 2`, the squares of the errors of the box add
    up to at most the square of `17 n M` times the numbers of the form off the box: the number of
    the fields does not stand in it. -/
theorem sum_sq_form_sub_box_le {Γ : Type*} [Fintype Γ] {W : (Link4D N → ℝ) →ₗ[ℝ] ℝ}
    (hW : NullOnGradients W) (hn : ∀ μ, n ≤ N μ) (hw : ∀ μ, w μ < n) {B : Γ → Link4D N → ℝ}
    (hB : ∀ e, ∑ g, B g e ^ 2 ≤ M ^ 2) (hM : 0 ≤ M) :
    ∑ g, (W (B g) - boxValue W x₀ w n (B g)) ^ 2 ≤
      (17 * n * M * ∑ e ∈ (innerLinks x₀ n)ᶜ, |W (Pi.single e 1)|) ^ 2 := by
  obtain ⟨V, hV⟩ : ∃ V : Link4D N → EuclideanSpace ℝ Γ, ∀ e g, V e g = B g e :=
    ⟨fun e ↦ WithLp.toLp 2 fun g ↦ B g e, fun _ _ ↦ rfl⟩
  have hVM : ∀ e, ‖V e‖ ≤ M := by
    intro e
    refine le_of_sq_le_sq ?_ hM
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (le_of_eq ?_) (hB e)
    exact sum_congr rfl fun g _ ↦ by rw [hV]
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ Γ,
    R = ∑ e ∈ (innerLinks x₀ n)ᶜ, W (Pi.single e 1) • combed V x₀ w n e := ⟨_, rfl⟩
  have h1 : ∀ g, W (B g) - boxValue W x₀ w n (B g) = R g := by
    intro g
    obtain ⟨f, hf⟩ : ∃ f : EuclideanSpace ℝ Γ →+ ℝ, ∀ v, f v = v g :=
      ⟨{ toFun := fun v ↦ v g
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
    have h2 : (fun e ↦ f (V e)) = B g := funext fun e ↦ (hf _).trans (hV e g)
    rw [form_sub_boxValue hW hn, ← hf R, hR, map_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    have h3 := combed_map f V x₀ w n e
    rw [h2] at h3
    rw [h3, hf, hf]
    rfl
  have h4 : ‖R‖ ≤ 17 * n * M * ∑ e ∈ (innerLinks x₀ n)ᶜ, |W (Pi.single e 1)| := by
    rw [hR, mul_sum]
    refine norm_sum_le_of_le _ fun e _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_combed_le hVM hM hw e) (abs_nonneg _)
  have h5 : ∑ g, (W (B g) - boxValue W x₀ w n (B g)) ^ 2 = ∑ g, R g ^ 2 :=
    sum_congr rfl fun g _ ↦ by rw [h1 g]
  rw [h5, ← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg R) h4 2

end Cut
/-! ## Section 3. The combs of a shifted field, and a row placed at another site -/

section Shift

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

theorem pt_add (x₀ v : Site4D N) (a : Fin 4 → ℕ) : pt (x₀ + v) a = pt x₀ a + v := by
  funext μ
  change x₀ μ + v μ + (a μ : ZMod (N μ)) = x₀ μ + (a μ : ZMod (N μ)) + v μ
  ring

theorem lineHol_shift (U : Link4D N → G) (v x : Site4D N) (μ : Fin 4) (m : ℕ) :
    axisHol (fun e ↦ U (e.1 + v, e.2)) x μ m = axisHol U (x + v) μ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : along x μ m + v = along (x + v) μ m := by
      change x + (Pi.single μ (m : ZMod (N μ)) : Site4D N) + v =
        x + v + (Pi.single μ (m : ZMod (N μ)) : Site4D N)
      exact add_right_comm _ _ _
    rw [axisHol_succ, axisHol_succ, ih]
    change axisHol U (x + v) μ m * U (along x μ m + v, μ) = _
    rw [h1]

theorem wire_shift (U : Link4D N → G) (v x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (m : ℕ) :
    wire (fun e ↦ U (e.1 + v, e.2)) x₀ a k m = wire U (x₀ + v) a k m := by
  have h1 : pt (x₀ + v) (Function.update a k 0) = pt x₀ (Function.update a k 0) + v :=
    pt_add x₀ v _
  change axisHol (fun e ↦ U (e.1 + v, e.2)) (pt x₀ (Function.update a k 0)) k m =
    axisHol U (pt (x₀ + v) (Function.update a k 0)) k m
  rw [h1]
  exact lineHol_shift U v _ k m

theorem seg_shift (U : Link4D N → G) (v x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (p q : ℕ) :
    seg (fun e ↦ U (e.1 + v, e.2)) x₀ a k p q = seg U (x₀ + v) a k p q := by
  unfold seg
  rw [wire_shift, wire_shift]

theorem comb_shift (U : Link4D N → G) (v x₀ : Site4D N) (w z : Fin 4 → ℕ) (k : ℕ) :
    comb (fun e ↦ U (e.1 + v, e.2)) x₀ w z k = comb U (x₀ + v) w z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < 4
    · have e1 : comb (fun e ↦ U (e.1 + v, e.2)) x₀ w z (k + 1) =
          comb (fun e ↦ U (e.1 + v, e.2)) x₀ w z k *
            seg (fun e ↦ U (e.1 + v, e.2)) x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
        comb_succ (fun e ↦ U (e.1 + v, e.2)) x₀ w z ⟨k, hk⟩
      have e2 : comb U (x₀ + v) w z (k + 1) = comb U (x₀ + v) w z k *
          seg U (x₀ + v) (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
        comb_succ U (x₀ + v) w z ⟨k, hk⟩
      rw [e1, e2, ih, seg_shift]
    · have e1 : comb (fun e ↦ U (e.1 + v, e.2)) x₀ w z (k + 1) =
          comb (fun e ↦ U (e.1 + v, e.2)) x₀ w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      have e2 : comb U (x₀ + v) w z (k + 1) = comb U (x₀ + v) w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      rw [e1, e2, ih]

/-- The sum round the loop of a link in a shifted field is the one at the shifted box. -/
theorem combSum_shift (A : Link4D N → ℝ) (v x₀ : Site4D N) (w z : Fin 4 → ℕ) (i : Fin 4) :
    combSum (fun e ↦ A (e.1 + v, e.2)) x₀ w z i = combSum A (x₀ + v) w z i := by
  have h1 : combLink (sumField fun e : Link4D N ↦ A (e.1 + v, e.2)) x₀ w z i =
      combLink (sumField A) (x₀ + v) w z i := by
    change comb (fun e : Link4D N ↦ sumField A (e.1 + v, e.2)) x₀ w z 4 *
        sumField A (pt x₀ z + v, i) *
        (comb (fun e : Link4D N ↦ sumField A (e.1 + v, e.2)) x₀ w
          (Function.update z i (z i + 1)) 4)⁻¹ =
      comb (sumField A) (x₀ + v) w z 4 * sumField A (pt (x₀ + v) z, i) *
        (comb (sumField A) (x₀ + v) w (Function.update z i (z i + 1)) 4)⁻¹
    rw [comb_shift (sumField A) v x₀ w z 4,
      comb_shift (sumField A) v x₀ w (Function.update z i (z i + 1)) 4, pt_add]
  exact congrArg Multiplicative.toAdd h1

/-- **THE MOVE THAT PLACES THE BOX AT THE ORIGIN AT THE SITE `y` BEFORE THE MOVE `p`**: for a fixed
    `y` these are all moves, each once. -/
def placed (y : Site4D N) : ((Fin 4 → Bool) × Site4D N) ≃ ((Fin 4 → Bool) × Site4D N) where
  toFun p := (p.1, fun κ ↦ if p.1 κ then p.2 κ - y κ else p.2 κ + y κ)
  invFun p := (p.1, fun κ ↦ if p.1 κ then p.2 κ + y κ else p.2 κ - y κ)
  left_inv p := by
    refine Prod.ext rfl (funext fun κ ↦ ?_)
    change (if p.1 κ then (if p.1 κ then p.2 κ - y κ else p.2 κ + y κ) + y κ
      else (if p.1 κ then p.2 κ - y κ else p.2 κ + y κ) - y κ) = p.2 κ
    cases p.1 κ
    · change p.2 κ + y κ - y κ = p.2 κ
      ring
    · change p.2 κ - y κ + y κ = p.2 κ
      ring
  right_inv p := by
    refine Prod.ext rfl (funext fun κ ↦ ?_)
    change (if p.1 κ then (if p.1 κ then p.2 κ + y κ else p.2 κ - y κ) - y κ
      else (if p.1 κ then p.2 κ + y κ else p.2 κ - y κ) + y κ) = p.2 κ
    cases p.1 κ
    · change p.2 κ - y κ + y κ = p.2 κ
      ring
    · change p.2 κ + y κ - y κ = p.2 κ
      ring

theorem onSites_placed (y : Site4D N) (p : (Fin 4 → Bool) × Site4D N) (x : Site4D N) :
    onSites (isoMap (placed y p).1 (placed y p).2) x = onSites (isoMap p.1 p.2) (x - y) := by
  funext κ
  change (if p.1 κ then x κ + (if p.1 κ then p.2 κ - y κ else p.2 κ + y κ)
      else (if p.1 κ then p.2 κ - y κ else p.2 κ + y κ) - x κ) =
    if p.1 κ then x κ - y κ + p.2 κ else p.2 κ - (x κ - y κ)
  cases p.1 κ
  · change p.2 κ + y κ - x κ = p.2 κ - (x κ - y κ)
    ring
  · change x κ + (p.2 κ - y κ) = x κ - y κ + p.2 κ
    ring

theorem shift_sub (x y : Site4D N) (μ : Fin 4) :
    shiftSite4D (x - y) μ = shiftSite4D x μ - y := by
  funext κ
  by_cases h : κ = μ
  · rw [h, shift_self_apply]
    change x μ - y μ + 1 = shiftSite4D x μ μ - y μ
    rw [shift_self_apply]
    ring
  · rw [shift_apply_of_ne _ h]
    change x κ - y κ = shiftSite4D x μ κ - y κ
    rw [shift_apply_of_ne _ h]

/-- **THE FIELD OF A PLACED MOVE IS THE SHIFTED FIELD OF THE MOVE.** -/
theorem moveField_placed (y : Site4D N) (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → ℝ) :
    moveField (placed y p) A = fun e ↦ moveField p A (e.1 + -y, e.2) := by
  funext e
  have h1 : pullBack (isoMap (placed y p).1 (placed y p).2) (sumField A) e =
      pullBack (isoMap p.1 p.2) (sumField A) (e.1 + -y, e.2) := by
    have h2 := onSites_placed y p e.1
    have h3 := onSites_placed y p (shiftSite4D e.1 e.2)
    rw [← shift_sub] at h3
    change moveVal (sumField A) (if p.1 e.2 then Move.up else Move.down)
        (onSites (isoMap (placed y p).1 (placed y p).2) e.1)
        (onSites (isoMap (placed y p).1 (placed y p).2) (shiftSite4D e.1 e.2)) e.2 =
      moveVal (sumField A) (if p.1 e.2 then Move.up else Move.down)
        (onSites (isoMap p.1 p.2) (e.1 + -y))
        (onSites (isoMap p.1 p.2) (shiftSite4D (e.1 + -y) e.2)) e.2
    rw [h2, h3, ← sub_eq_add_neg]
  exact congrArg Multiplicative.toAdd h1

/-- **A SUM ROUND A LINK AT THE ORIGIN IS ONE AT THE SITE `y`** of the field of the placed move. -/
theorem combSum_placed (y : Site4D N) (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → ℝ)
    (w z : Fin 4 → ℕ) (i : Fin 4) :
    combSum (moveField p A) 0 w z i = combSum (moveField (placed y p) A) y w z i := by
  rw [moveField_placed, combSum_shift (moveField p A) (-y) y w z i, add_neg_cancel]

end Shift

/-! ## Section 4. The size of the field of a move -/

section Size

variable {N : Fin 4 → ℕ}

/-- The field of a move is the field at the link that is read, up to a sign. -/
theorem moveField_eq (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → ℝ) (e : Link4D N) :
    moveField p A e = if p.1 e.2 then A (movedLink p.1 p.2 e) else -A (movedLink p.1 p.2 e) := by
  change (moveVal (sumField A) (if p.1 e.2 then Move.up else Move.down)
    (onSites (isoMap p.1 p.2) e.1) (onSites (isoMap p.1 p.2) (shiftSite4D e.1 e.2)) e.2).toAdd = _
  unfold movedLink
  cases p.1 e.2 <;> rfl

theorem sq_moveField (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → ℝ) (e : Link4D N) :
    moveField p A e ^ 2 = A (movedLink p.1 p.2 e) ^ 2 := by
  rw [moveField_eq]
  cases p.1 e.2
  · exact neg_sq _
  · rfl

/-- A move reads every link at most once. -/
theorem movedLink_injective (p : (Fin 4 → Bool) × Site4D N) :
    Function.Injective (movedLink p.1 p.2) := by
  intro e e' h
  have h0 : (movedLink p.1 p.2 e).2 = (movedLink p.1 p.2 e').2 := congrArg Prod.snd h
  have h2 : e.2 = e'.2 := h0
  refine Prod.ext (funext fun κ ↦ ?_) h2
  have h1 := congrFun (congrArg Prod.fst h) κ
  rw [movedLink_apply, movedLink_apply, h2] at h1
  revert h1
  cases p.1 κ
  · change (if κ = e'.2 then p.2 κ - (e.1 κ + 1) else p.2 κ - e.1 κ) =
      (if κ = e'.2 then p.2 κ - (e'.1 κ + 1) else p.2 κ - e'.1 κ) → e.1 κ = e'.1 κ
    by_cases h3 : κ = e'.2
    · rw [ite_eq_left h3, ite_eq_left h3]
      intro h1
      exact add_right_cancel (sub_right_inj.mp h1)
    · rw [ite_eq_right h3, ite_eq_right h3]
      intro h1
      exact sub_right_inj.mp h1
  · change e.1 κ + p.2 κ = e'.1 κ + p.2 κ → e.1 κ = e'.1 κ
    exact add_right_cancel

/-- **A MOVE DOES NOT MAKE THE SQUARE OF A FIELD LARGER.** -/
theorem sum_sq_moveField_le [∀ μ, NeZero (N μ)] (p : (Fin 4 → Bool) × Site4D N)
    (A : Link4D N → ℝ) : ∑ e, moveField p A e ^ 2 ≤ ∑ e, A e ^ 2 := by
  classical
  have h0 : Set.InjOn (movedLink p.1 p.2) (univ : Finset (Link4D N)) :=
    (movedLink_injective p).injOn
  have h1 : ∑ e, moveField p A e ^ 2 = ∑ e ∈ univ.image (movedLink p.1 p.2), A e ^ 2 := by
    rw [sum_image h0]
    exact sum_congr rfl fun e _ ↦ sq_moveField p A e
  rw [h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **ALL MOVES READ AT ONE LINK** every link at most sixteen times. -/
theorem sum_moves_sq_le [∀ μ, NeZero (N μ)] (A : Link4D N → ℝ) (e : Link4D N) :
    ∑ p, moveField p A e ^ 2 ≤ 16 * ∑ e', A e' ^ 2 := by
  classical
  have h1 : ∀ σ : Fin 4 → Bool, ∑ v, moveField (σ, v) A e ^ 2 ≤ ∑ e', A e' ^ 2 := by
    intro σ
    have h0 : Set.InjOn (fun v ↦ movedLink σ v e) (univ : Finset (Site4D N)) := by
      intro v _ v' _ h
      funext κ
      have h2 : (movedLink σ v e).1 κ = (movedLink σ v' e).1 κ := congrFun (congrArg Prod.fst h) κ
      rw [movedLink_apply, movedLink_apply] at h2
      revert h2
      cases σ κ
      · change (if κ = e.2 then v κ - (e.1 κ + 1) else v κ - e.1 κ) =
          (if κ = e.2 then v' κ - (e.1 κ + 1) else v' κ - e.1 κ) → v κ = v' κ
        by_cases h3 : κ = e.2
        · rw [ite_eq_left h3, ite_eq_left h3]
          exact sub_left_inj.mp
        · rw [ite_eq_right h3, ite_eq_right h3]
          exact sub_left_inj.mp
      · change e.1 κ + v κ = e.1 κ + v' κ → v κ = v' κ
        exact add_left_cancel
    have h2 : ∑ v, moveField (σ, v) A e ^ 2 =
        ∑ e' ∈ univ.image (fun v ↦ movedLink σ v e), A e' ^ 2 := by
      rw [sum_image h0]
      exact sum_congr rfl fun v _ ↦ sq_moveField (σ, v) A e
    rw [h2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun σ _ ↦ h1 σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Size

/-! ## Section 5. The rows of a family of linear forms, all placed in one box -/

section Rows

variable {N : Fin 4 → ℕ} {β : Type*} {n : ℕ} {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {y : β → Site4D N}
  {s₀ : ℝ} {w : β → Fin 4 → Fin n}

/-- **THE ROWS OF A FAMILY OF LINEAR FORMS**: the numbers of the form `W b` at the inner links of
    the box at the site `y b`, times one number, as weights of the links of the box at the
    origin. -/
def boxCoeff (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ) (y : β → Site4D N) (s₀ : ℝ) (b : β)
    (q : Place n) : ℝ :=
  s₀ * if num q.1 q.2 + 1 < n then W b (Pi.single (pt (y b) (num q.1), q.2) 1) else 0

theorem inside_boxCoeff : Inside (n := n) (boxCoeff W y s₀) := by
  intro b q hq
  have h : (if num q.1 q.2 + 1 < n then W b (Pi.single (pt (y b) (num q.1), q.2) 1) else 0) = 0 :=
    ite_eq_right (Nat.not_lt.mpr hq)
  unfold boxCoeff
  rw [h, mul_zero]

/-- A row under a move is the value in the box of the form at the field of the placed move. -/
theorem rowForm_eq_boxValue (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → ℝ) (b : β) :
    rowForm w (boxCoeff W y s₀) p A b =
      s₀ * boxValue (W b) (y b) (num (w b)) n (moveField (placed (y b) p) A) := by
  unfold rowForm boxValue
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [combSum_placed (y b), smul_eq_mul]
  exact mul_assoc _ _ _

/-- **THE ROWS UNDER ALL MOVES ARE THE LINEAR FORM AT ALL MOVED FIELDS**: the squares of the
    differences over all moves add up to at most the square of the numbers of the form off its box,
    with `17 n`, times sixteen times the square of the field. -/
theorem sum_sq_rowForm_sub_le [∀ μ, NeZero (N μ)] {b : β} (hW : NullOnGradients (W b))
    (hn : ∀ μ, n ≤ N μ) (A : Link4D N → ℝ) :
    ∑ p, (rowForm w (boxCoeff W y s₀) p A b - s₀ * W b (moveField (placed (y b) p) A)) ^ 2 ≤
      s₀ ^ 2 * (17 * n * ∑ e ∈ (innerLinks (y b) n)ᶜ, |W b (Pi.single e 1)|) ^ 2 *
        (16 * ∑ e, A e ^ 2) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ e ∈ (innerLinks (y b) n)ᶜ, |W b (Pi.single e 1)| := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = √(16 * ∑ e, A e ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 16 * ∑ e, A e ^ 2 := by
    rw [hM]
    exact Real.sq_sqrt (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h2 := sum_sq_form_sub_box_le (x₀ := y b) (M := M) hW hn (num_lt (w b))
    (B := fun p ↦ moveField p A) (fun e ↦ by
      rw [hM2]
      exact sum_moves_sq_le A e) hM0
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → Bool) × Site4D N → ℝ, ∀ g, F g =
    (W b (moveField g A) - boxValue (W b) (y b) (num (w b)) n (moveField g A)) ^ 2 :=
      ⟨_, fun _ ↦ rfl⟩
  have h3 : ∑ p, (rowForm w (boxCoeff W y s₀) p A b -
      s₀ * W b (moveField (placed (y b) p) A)) ^ 2 = s₀ ^ 2 * ∑ g, F g := by
    rw [← (placed (y b)).sum_comp F, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [rowForm_eq_boxValue, hF]
    ring
  have h4 : ∑ g, F g ≤ (17 * n * M * T) ^ 2 := by
    rw [hT]
    refine le_trans (le_of_eq ?_) h2
    exact sum_congr rfl fun g _ ↦ hF g
  rw [h3, ← hT, ← hM2]
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg s₀)).trans (le_of_eq ?_)
  ring

end Rows

end

end Aperanton.ALinearFormThatDoesNotSeeGradientsIsReadInABoxInTheGaugeOfItsComb4D
