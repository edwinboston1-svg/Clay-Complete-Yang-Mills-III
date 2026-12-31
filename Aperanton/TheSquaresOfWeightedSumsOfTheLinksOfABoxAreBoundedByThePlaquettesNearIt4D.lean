/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
import Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
import Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
/-!
# The squares of weighted sums of the links of a box are bounded by the plaquettes near it

Namespace `Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D`.

## What it binds

A field `U` of SU(2) on a torus and one box of `n` places a side at the origin. `boxRow w c U a` is
a weighted sum, with the real weights `c a`, of the links of the box, each carried to the start
`w a` of a comb (`combLink`) and read as a unit quaternion less one. `boxSquares w c U` is the sum
of the squares of the lengths of these sums over the finite index set of `a`. `moveSum` sums over
all moves of the torus, translations with and without reflections. `rowForm` is the linear part of a
weighted sum, a signed sum of the links. `mass` is the sum of the weights times the numbers of the
plaquettes between the start and the links.

## What it proves

1. `boxSquares_gauge`, `boxSquares_reads`, `tight_boxSet`: the squares do not change under gauge
   transformations and read the links of one box only.
2. `abs_moveSum_sub_form_le`: NEAR THE UNIT FIELD the sum of the squares over all moves is the
   quadratic form of the links, the sum of the squares of the linear parts, up to
   `3 (∑ |c|) ^ 2 (17 n s) ^ 3` for each row and each move, `s` the size of the links.
   `norm_rowForm_sub_le`: one weighted sum against its linear part.
3. `sq_loop_pullBack_le`: the square of a plaquette of a pulled-back field is at most the sum of the
   squares at the four corners of the image. `sum_moves_le`: the images of one site under all moves
   meet every site sixteen times.
4. `sum_boxSquares_le`: FOR EVERY FIELD the squares of the moves of a set add up to at most
   `64 ∑ mass ^ 2` times the sum of the squared plaquettes near the images of the box.

## The proof

A link in the gauge of a comb differs from the unit by at most the plaquettes of the strips between
the start and the link. So a weighted sum is at most a weighted sum of plaquettes, and by the
inequality of Cauchy and Schwarz its square is at most the mass times the weighted sum of the
squares. Over all translations every place of the box meets every plaquette once.

## The row

The quadratic part of the action of a level is a sum of squares: the curls of the finest field and
the noises of the least chain above the links. Written in the gauge of a comb of its own box, each
square is defined for every field, with no logarithm and no cut-off. This module gives its value
near the unit field and its upper bound by the plaquettes, with no assumption on the field.

## The constants at the values the hypotheses force

The weights of the chain fall at an absolute rate, so the masses are absolute numbers, and so is the
constant `64 ∑ mass ^ 2`. The error near the unit field has a power of the side `n`, a power of the
logarithm of the side of the block, against one more power of the size of the links.

## The controls

The unit field: all sums are zero. The forged claim leaves out the plaquettes: over a field with a
constant flux the squares grow with the number of the moves.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`boxSet`; `mem_boxSet`; `tight_boxSet`; `wire_congr`; `comb_congr_box`; `combLink_congr`; `Place`;
`Inside`; `boxRow`; `boxSquares`; `norm_boxRow_gauge`; `boxSquares_gauge`; `boxRow_congr`;
`boxSquares_reads`; `moveField`; `rowForm`; `second_place`; `abs_sq_boxRow_sub_le`;
`norm_rowForm_sub_le`; `abs_moveSum_sub_form_le`; `sq_loop_pullBack_le`; `sum_moves_le`; `strips`;
`stripPlace`; `mass`; `mass_nonneg`; `norm_dev_combLink_le`; `sq_boxRow_le`; `stripPlace_lt`;
`sum_sq_cell_le`; `sum_boxSquares_le`.

## The domain of the statements

Every torus in four dimensions, every side of the box and all weights that are zero at the links
that leave the box; the bound by the plaquettes holds for every field of SU(2).
-/

set_option autoImplicit false

namespace Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided offOne cell cell_nonneg)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt shift_pt
  wire wire_succ seg mix comb strip num num_lt quatHom twoSided_quatHom offOne_loop_le cell_eq_plaq)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D (Within)
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap isoMap_fit)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (isLength_offOne cell_eq_loop)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D

/-! ## Section 1. The links of a box that the combs read -/

section Box

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- The links with both ends in the box with `n` places a side at `x₀`. -/
def boxSet (x₀ : Site4D N) (n : ℕ) : Set (Link4D N) :=
  {e | ∃ (a : Fin 4 → ℕ) (k : Fin 4), (∀ μ, a μ < n) ∧ a k + 1 < n ∧ e = (pt x₀ a, k)}

theorem mem_boxSet {x₀ : Site4D N} {n : ℕ} {a : Fin 4 → ℕ} {k : Fin 4} (h : ∀ μ, a μ < n)
    (hk : a k + 1 < n) : (pt x₀ a, k) ∈ boxSet x₀ n := by
  unfold boxSet
  exact ⟨a, k, h, hk, rfl⟩

/-- The links of a box start within its side of each other. -/
theorem tight_boxSet (x₀ : Site4D N) (n : ℕ) : Tight n (boxSet x₀ n) := by
  rintro _ ⟨a, k, ha, _, rfl⟩ _ ⟨a', k', ha', _, rfl⟩ κ
  change Within n (x₀ κ + (a κ : ZMod (N κ))) (x₀ κ + (a' κ : ZMod (N κ)))
  have h1 := ha κ
  have h2 := ha' κ
  rcases le_total (a κ) (a' κ) with h | h
  · refine ⟨a' κ - a κ, by omega, Or.inl ?_⟩
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' h]
  · refine ⟨a κ - a' κ, by omega, Or.inr ?_⟩
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' h]

variable {U U' : Link4D N → G} {x₀ : Site4D N} {n : ℕ}

theorem wire_congr (h : ∀ e ∈ boxSet x₀ n, U e = U' e) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < n)
    {k : Fin 4} {m : ℕ} (hm : m < n) : wire U x₀ a k m = wire U' x₀ a k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : U (pt x₀ (Function.update a k m), k) = U' (pt x₀ (Function.update a k m), k) := by
      refine h _ (mem_boxSet (fun μ ↦ ?_) ?_)
      · by_cases hμ : μ = k
        · rw [hμ, Function.update_self]
          omega
        · rw [Function.update_of_ne hμ]
          exact ha μ
      · rw [Function.update_self]
        exact hm
    rw [wire_succ, wire_succ, ih (by omega), h1]

theorem comb_congr_box (h : ∀ e ∈ boxSet x₀ n, U e = U' e) {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ < n)
    (hz : ∀ μ, z μ < n) (k : ℕ) : comb U x₀ w z k = comb U' x₀ w z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : ∀ μ, mix k z w μ < n := by
      intro μ
      unfold mix
      split_ifs
      · exact hz μ
      · exact hw μ
    by_cases hk : k < 4
    · simp only [comb, hk, ↓reduceDIte, ih, seg]
      rw [wire_congr h hm (hw ⟨k, hk⟩), wire_congr h hm (hz ⟨k, hk⟩)]
    · simp only [comb, hk, ↓reduceDIte, ih]

/-- **A LINK IN THE GAUGE OF A COMB READS THE LINKS OF ITS BOX ONLY.** -/
theorem combLink_congr (h : ∀ e ∈ boxSet x₀ n, U e = U' e) {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ < n)
    (hz : ∀ μ, z μ < n) {i : Fin 4} (hi : z i + 1 < n) :
    combLink U x₀ w z i = combLink U' x₀ w z i := by
  have hz' : ∀ μ, Function.update z i (z i + 1) μ < n := by
    intro μ
    by_cases hμ : μ = i
    · rw [hμ, Function.update_self]
      exact hi
    · rw [Function.update_of_ne hμ]
      exact hz μ
  unfold combLink
  rw [comb_congr_box h hw hz 4, comb_congr_box h hw hz' 4, h _ (mem_boxSet hz hi)]

end Box

/-! ## Section 2. The sum of the squares of weighted sums of the links of a box -/

section Squares

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} [Fintype α]

/-- A link of a box: the place of its start and its axis. -/
abbrev Place (n : ℕ) : Type := (Fin 4 → Fin n) × Fin 4

/-- The weights are zero at the links that leave the box. -/
def Inside (c : α → Place n → ℝ) : Prop := ∀ a q, n ≤ num q.1 q.2 + 1 → c a q = 0

/-- **ONE WEIGHTED SUM OF THE LINKS OF THE BOX AT THE ORIGIN**, all in the gauge of the comb with
    the start `w a`. -/
def boxRow (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (U : Link4D N → SU2Group) (a : α) : ℍ :=
  ∑ q, c a q • dev (combLink U 0 (num (w a)) (num q.1) q.2)

/-- **THE SUM OF THE SQUARES.** -/
def boxSquares (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (U : Link4D N → SU2Group) : ℝ :=
  ∑ a, ‖boxRow w c U a‖ ^ 2

variable {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}

omit [Fintype α] in
theorem norm_boxRow_gauge (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) (a : α) :
    ‖boxRow w c (gaugeTransform4D g U) a‖ = ‖boxRow w c U a‖ := by
  have h : boxRow w c (gaugeTransform4D g U) a =
      ∑ q, c a q • dev (g (pt 0 (num (w a))) * combLink U 0 (num (w a)) (num q.1) q.2 *
        (g (pt 0 (num (w a))))⁻¹) :=
    sum_congr rfl fun q _ ↦ by rw [combLink_gauge]
  rw [h, norm_sum_dev_conj]
  rfl

/-- **THE SQUARES DO NOT CHANGE UNDER GAUGE TRANSFORMATIONS.** -/
theorem boxSquares_gauge (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) :
    boxSquares w c (gaugeTransform4D g U) = boxSquares w c U :=
  sum_congr rfl fun a _ ↦ by rw [norm_boxRow_gauge]

omit [Fintype α] in
theorem boxRow_congr (hc : Inside c) {U U' : Link4D N → SU2Group}
    (h : ∀ e ∈ boxSet (0 : Site4D N) n, U e = U' e) (a : α) :
    boxRow w c U a = boxRow w c U' a := by
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hq : num q.1 q.2 + 1 < n
  · rw [combLink_congr h (num_lt (w a)) (num_lt q.1) hq]
  · rw [hc a q (by omega), zero_smul, zero_smul]

/-- **THE SQUARES READ ONE BOX.** -/
theorem boxSquares_reads (hc : Inside c) :
    Reads (boxSet (0 : Site4D N) n) (boxSquares w c) :=
  fun _ _ h ↦ sum_congr rfl fun a _ ↦ by rw [boxRow_congr hc h a]

/-- The pull-back by a move of a field of an additive group. -/
def moveField {M : Type*} [AddGroup M] (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → M) :
    Link4D N → M := fun e ↦ (pullBack (isoMap p.1 p.2) (sumField A) e).toAdd

/-- **THE LINEAR PART OF A WEIGHTED SUM** of the links of the box that the move `p` takes to the box
    at the origin. -/
def rowForm {M : Type*} [AddCommGroup M] [Module ℝ M] (w : α → Fin 4 → Fin n)
    (c : α → Place n → ℝ) (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → M) (a : α) : M :=
  ∑ q, c a q • combSum (moveField p A) 0 (num (w a)) (num q.1) q.2

variable {s : ℝ} {V : Link4D N → SU2Group} {A : Link4D N → ℍ}

omit [Fintype α] in
theorem second_place (hs : 0 ≤ s) (hV : ∀ e, Second s 1 (V e) (A e))
    (p : (Fin 4 → Bool) × Site4D N) (a : α) (q : Place n) :
    Second s (17 * n) (combLink (pullBack (isoMap p.1 p.2) V) 0 (num (w a)) (num q.1) q.2)
      (combSum (moveField p A) 0 (num (w a)) (num q.1) q.2) :=
  second_combLink (A := moveField p A) hs (fun e ↦ second_pullBack hV p.1 p.2 e) 0
    (fun μ ↦ (num_lt (w a) μ).le) (fun μ ↦ (num_lt q.1 μ).le) (num_lt q.1 q.2)

omit [Fintype α] in
/-- **A SQUARE NEAR THE UNIT FIELD** is the square of its linear part up to a third power. -/
theorem abs_sq_boxRow_sub_le (hs : 0 ≤ s) (hs1 : ((17 * n : ℕ) : ℝ) * s ≤ 1)
    (hV : ∀ e, Second s 1 (V e) (A e)) (p : (Fin 4 → Bool) × Site4D N) (a : α) :
    |‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ ^ 2 - ‖rowForm w c p A a‖ ^ 2| ≤
      3 * (∑ q, |c a q|) ^ 2 * (((17 * n : ℕ) : ℝ) * s) ^ 3 :=
  abs_sq_sum_dev_sub_le univ (c a) hs1 fun q _ ↦ second_place hs hV p a q

omit [Fintype α] in
/-- The linear part of a weighted sum is at most the sum itself, up to a square. -/
theorem norm_rowForm_sub_le (hs : 0 ≤ s) (hV : ∀ e, Second s 1 (V e) (A e))
    (p : (Fin 4 → Bool) × Site4D N) (a : α) :
    ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a - rowForm w c p A a‖ ≤
      (∑ q, |c a q|) * (((17 * n : ℕ) : ℝ) * s) ^ 2 :=
  norm_sum_dev_sub_le univ (c a) fun q _ ↦ second_place hs hV p a q

variable [∀ μ, NeZero (N μ)]

/-- **THE SUM OF ALL SQUARES OVER ALL MOVES NEAR THE UNIT FIELD** is the quadratic form of the
    links, up to a third power for each move. -/
theorem abs_moveSum_sub_form_le (hs : 0 ≤ s) (hs1 : ((17 * n : ℕ) : ℝ) * s ≤ 1)
    (hV : ∀ e, Second s 1 (V e) (A e)) :
    |moveSum (boxSquares w c) V -
        ∑ p : (Fin 4 → Bool) × Site4D N, ∑ a, ‖rowForm w c p A a‖ ^ 2| ≤
      Fintype.card ((Fin 4 → Bool) × Site4D N) *
        ∑ a, 3 * (∑ q, |c a q|) ^ 2 * (((17 * n : ℕ) : ℝ) * s) ^ 3 := by
  have h1 : ∀ p ∈ (univ : Finset ((Fin 4 → Bool) × Site4D N)),
      |boxSquares w c (pullBack (isoMap p.1 p.2) V) - ∑ a, ‖rowForm w c p A a‖ ^ 2| ≤
        ∑ a, 3 * (∑ q, |c a q|) ^ 2 * (((17 * n : ℕ) : ℝ) * s) ^ 3 := by
    intro p _
    unfold boxSquares
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun a _ ↦ abs_sq_boxRow_sub_le hs hs1 hV p a)
  unfold moveSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_))
  rw [nsmul_eq_mul, card_univ]

end Squares

/-! ## Section 3. The squares are bounded by the plaquettes near the box -/

section Moved

variable {N' N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ}

/-- **THE SQUARE OF A PULLED-BACK PLAQUETTE** is at most the sum of the squares of the field at the
    four corners of the image. -/
theorem sq_loop_pullBack_le (hδ : IsLength δ) (U : Link4D N → G) {φ : CoordMap N' N}
    (hφ : FitMap φ) (x : Site4D N') {μ ν : Fin 4} (hne : μ ≠ ν) :
    δ (loop (pullBack φ U) x μ ν) ^ 2 ≤
      δ (loop U (onSites φ x) μ ν) ^ 2 + δ (loop U (onSites φ (shiftSite4D x μ)) μ ν) ^ 2 +
        (δ (loop U (onSites φ (shiftSite4D x ν)) μ ν) ^ 2 +
          δ (loop U (onSites φ (shiftSite4D (shiftSite4D x μ) ν)) μ ν) ^ 2) := by
  have e0 := shiftSite4D_comm x hne
  have g1 := goes_onSites hφ x μ
  have g2 := goes_onSites hφ (shiftSite4D x μ) ν
  have g3 := goes_onSites hφ (shiftSite4D x ν) μ
  have g4 := goes_onSites hφ x ν
  rw [dir_shift_of_ne φ x hne.symm] at g2
  rw [dir_shift_of_ne φ x hne, ← e0] at g3
  have e1 : loop (pullBack φ U) x μ ν = moveLoop U (φ.dir μ (x μ)) (φ.dir ν (x ν))
      (onSites φ x) (onSites φ (shiftSite4D x μ)) (onSites φ (shiftSite4D x ν))
      (onSites φ (shiftSite4D (shiftSite4D x μ) ν)) μ ν := by
    unfold loop pullBack moveLoop
    dsimp only
    rw [dir_shift_of_ne φ x hne.symm, dir_shift_of_ne φ x hne, ← e0]
  rw [e1]
  obtain ⟨a, ha⟩ : ∃ a, a = onSites φ x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = onSites φ (shiftSite4D x μ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = onSites φ (shiftSite4D x ν) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = onSites φ (shiftSite4D (shiftSite4D x μ) ν) := ⟨_, rfl⟩
  rw [← ha, ← hb] at g1
  rw [← hb, ← hd] at g2
  rw [← hc, ← hd] at g3
  rw [← ha, ← hc] at g4
  rw [← ha, ← hb, ← hc, ← hd]
  have p1 := sq_nonneg (δ (loop U a μ ν))
  have p2 := sq_nonneg (δ (loop U b μ ν))
  have p3 := sq_nonneg (δ (loop U c μ ν))
  have p4 := sq_nonneg (δ (loop U d μ ν))
  have m1 : (a = a ∨ a = b) ∨ a = c ∨ a = d := Or.inl (Or.inl rfl)
  have m2 : (b = a ∨ b = b) ∨ b = c ∨ b = d := Or.inl (Or.inr rfl)
  have m3 : (c = a ∨ c = b) ∨ c = c ∨ c = d := Or.inr (Or.inl rfl)
  have m4 : (d = a ∨ d = b) ∨ d = c ∨ d = d := Or.inr (Or.inr rfl)
  rcases length_moveLoop hδ U (A := {z | (z = a ∨ z = b) ∨ z = c ∨ z = d}) m1 m2 m3 m4 g1 g2 g3
    g4 with h | ⟨z, z1, _, _, _, h⟩
  · rw [h]
    linarith only [p1, p2, p3, p4]
  · rw [h]
    rcases z1 with (h1 | h1) | h1 | h1 <;> rw [h1] <;> linarith only [p1, p2, p3, p4]

end Moved

section Count

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE IMAGES OF ONE SITE UNDER ALL MOVES** meet every site sixteen times. -/
theorem sum_moves_le {f : Site4D N → ℝ} (hf : ∀ z, 0 ≤ f z) {x : Site4D N}
    {J : Finset ((Fin 4 → Bool) × Site4D N)} {B : Finset (Site4D N)}
    (h : ∀ p ∈ J, onSites (isoMap p.1 p.2) x ∈ B) :
    ∑ p ∈ J, f (onSites (isoMap p.1 p.2) x) ≤ 16 * ∑ z ∈ B, f z := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Site4D N → ℝ, ∀ z, F z = if z ∈ B then f z else 0 := ⟨_, fun _ ↦ rfl⟩
  have hF0 : ∀ z, 0 ≤ F z := by
    intro z
    rw [hF]
    split_ifs
    · exact hf z
    · exact le_rfl
  have h1 : ∑ p ∈ J, f (onSites (isoMap p.1 p.2) x) ≤
      ∑ p : (Fin 4 → Bool) × Site4D N, F (onSites (isoMap p.1 p.2) x) := by
    refine le_trans (le_of_eq (sum_congr rfl fun p hp ↦ ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun p _ _ ↦ hF0 _)
    rw [hF, ite_eq_left (h p hp)]
  have h2 : ∀ σ : Fin 4 → Bool, ∑ v : Site4D N, F (onSites (isoMap σ v) x) = ∑ z ∈ B, f z := by
    intro σ
    have e1 : ∀ v : Site4D N, onSites (isoMap σ v) x =
        v + fun κ ↦ if σ κ then x κ else -x κ := by
      intro v
      funext κ
      change (if σ κ then x κ + v κ else v κ - x κ) = v κ + if σ κ then x κ else -x κ
      split_ifs
      · exact add_comm _ _
      · exact sub_eq_add_neg _ _
    have e2 : ∑ v : Site4D N, F (v + fun κ ↦ if σ κ then x κ else -x κ) = ∑ v, F v :=
      Equiv.sum_comp (Equiv.addRight (fun κ ↦ if σ κ then x κ else -x κ : Site4D N)) F
    rw [sum_congr rfl fun v _ ↦ congrArg F (e1 v), e2, sum_congr rfl fun v _ ↦ hF v,
      sum_ite_mem, univ_inter]
  have h3 : Fintype.card (Fin 4 → Bool) = 16 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have h4 : ∑ p : (Fin 4 → Bool) × Site4D N, F (onSites (isoMap p.1 p.2) x) =
      ∑ σ : Fin 4 → Bool, ∑ v : Site4D N, F (onSites (isoMap σ v) x) := Fintype.sum_prod_type _
  refine h1.trans (le_of_eq ?_)
  rw [h4, sum_congr rfl fun σ _ ↦ h2 σ, sum_const, card_univ, nsmul_eq_mul, h3]
  norm_num

end Count

section Upper

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} [Fintype α]

/-- The plaquettes of the strips between the start `w` and the link at the place `q`: the axis and
    the height of each. -/
def strips (w : Fin 4 → Fin n) (q : Place n) : Finset ((_ : Fin 4) × ℕ) :=
  (univ.filter fun κ : Fin 4 ↦ q.2 < κ).sigma fun κ ↦
    Ico (min (num w κ) (num q.1 κ)) (max (num w κ) (num q.1 κ))

/-- The first corner of such a plaquette. -/
def stripPlace (w : Fin 4 → Fin n) (q : Place n) (r : (_ : Fin 4) × ℕ) : Fin 4 → ℕ :=
  Function.update (mix (r.1 : ℕ) (num q.1) (num w)) r.1 r.2

/-- The weighted number of the plaquettes between the start and the links of a row. -/
def mass (w : Fin 4 → Fin n) (c : Place n → ℝ) : ℝ := ∑ q, |c q| * (strips w q).card

theorem mass_nonneg (w : Fin 4 → Fin n) (c : Place n → ℝ) : 0 ≤ mass w c :=
  sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem norm_dev_combLink_le (U : Link4D N → SU2Group) (w : Fin 4 → Fin n) (q : Place n) :
    ‖dev (combLink U 0 (num w) (num q.1) q.2)‖ ≤
      ∑ r ∈ strips w q, cell quatHom U (pt 0 (stripPlace w q r)) r.1 q.2 := by
  have h := offOne_loop_le twoSided_quatHom U 0 q.2 (num w) (num q.1)
  refine le_trans h (le_of_eq ?_)
  unfold strips
  rw [sum_sigma]
  rfl

omit [Fintype α] in
/-- **ONE SQUARE BY THE PLAQUETTES OF ITS BOX.** -/
theorem sq_boxRow_le (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (U : Link4D N → SU2Group)
    (a : α) : ‖boxRow w c U a‖ ^ 2 ≤ mass (w a) (c a) * ∑ q, |c a q| *
      ∑ r ∈ strips (w a) q, cell quatHom U (pt 0 (stripPlace (w a) q r)) r.1 q.2 ^ 2 := by
  have h1 : ‖boxRow w c U a‖ ≤ ∑ q, |c a q| *
      ∑ r ∈ strips (w a) q, cell quatHom U (pt 0 (stripPlace (w a) q r)) r.1 q.2 := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_dev_combLink_le U (w a) q) (abs_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  unfold mass
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun q _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (fun q _ ↦ mul_nonneg (abs_nonneg _) (sum_nonneg fun r _ ↦ sq_nonneg _)) fun q _ ↦ ?_
  have h2 : (∑ r ∈ strips (w a) q, cell quatHom U (pt 0 (stripPlace (w a) q r)) r.1 q.2) ^ 2 ≤
      (strips (w a) q).card *
        ∑ r ∈ strips (w a) q, cell quatHom U (pt 0 (stripPlace (w a) q r)) r.1 q.2 ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_)
  ring

/-- The places of the strips of an inner link lie in the box, with the next places on both axes. -/
theorem stripPlace_lt {w : Fin 4 → Fin n} {q : Place n} (hq : num q.1 q.2 + 1 < n)
    {r : (_ : Fin 4) × ℕ} (hr : r ∈ strips w q) :
    q.2 < r.1 ∧ (∀ μ, stripPlace w q r μ < n) ∧ stripPlace w q r r.1 + 1 < n ∧
      stripPlace w q r q.2 + 1 < n := by
  obtain ⟨h1, h2⟩ := mem_sigma.mp hr
  have h3 : q.2 < r.1 := (mem_filter.mp h1).2
  have h4 := (mem_Ico.mp h2).2
  have h5 := num_lt w r.1
  have h6 := num_lt q.1 r.1
  have h7 : r.2 + 1 < n := by omega
  have h8 : ((q.2 : Fin 4) : ℕ) < (r.1 : ℕ) := h3
  have e1 : stripPlace w q r r.1 = r.2 := Function.update_self _ _ _
  have e2 : stripPlace w q r q.2 = num q.1 q.2 := by
    unfold stripPlace mix
    rw [Function.update_of_ne (ne_of_lt h3)]
    exact ite_eq_left h8
  refine ⟨h3, fun μ ↦ ?_, by rw [e1]; exact h7, by rw [e2]; exact hq⟩
  by_cases hμ : μ = r.1
  · rw [hμ, e1]
    omega
  · unfold stripPlace mix
    rw [Function.update_of_ne hμ]
    split_ifs
    · exact num_lt q.1 μ
    · exact num_lt w μ

variable [∀ μ, NeZero (N μ)]

/-- **ONE PLACE OF THE BOX OVER ALL MOVES**: the squares there add up to at most `64` times the
    energy near the images of the box. -/
theorem sum_sq_cell_le (U : Link4D N → SU2Group) {J : Finset ((Fin 4 → Bool) × Site4D N)}
    {B : Finset (Site4D N)}
    (hJ : ∀ p ∈ J, ∀ a : Fin 4 → ℕ, (∀ μ, a μ < n) → onSites (isoMap p.1 p.2) (pt 0 a) ∈ B)
    {y : Fin 4 → ℕ} {i κ : Fin 4} (hi : i < κ) (hy : ∀ μ, y μ < n) (h1 : y κ + 1 < n)
    (h2 : y i + 1 < n) :
    ∑ p ∈ J, cell quatHom (pullBack (isoMap p.1 p.2) U) (pt 0 y) κ i ^ 2 ≤
      64 * ∑ P ∈ B ×ˢ (univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 := by
  have hne : κ ≠ i := (ne_of_lt hi).symm
  obtain ⟨f, hf⟩ : ∃ f : Site4D N → ℝ, ∀ z, f z = offOne quatHom (loop U z κ i) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦ by rw [hf]; exact sq_nonneg _
  have up : ∀ {b : Fin 4 → ℕ} {k : Fin 4}, (∀ μ, b μ < n) → b k + 1 < n →
      ∀ μ, Function.update b k (b k + 1) μ < n := by
    intro b k hb hk μ
    by_cases hμ : μ = k
    · rw [hμ, Function.update_self]
      exact hk
    · rw [Function.update_of_ne hμ]
      exact hb μ
  have e1 : shiftSite4D (pt (0 : Site4D N) y) κ = pt 0 (Function.update y κ (y κ + 1)) :=
    shift_pt 0 y κ
  have e2 : shiftSite4D (pt (0 : Site4D N) y) i = pt 0 (Function.update y i (y i + 1)) :=
    shift_pt 0 y i
  have e3 : shiftSite4D (shiftSite4D (pt (0 : Site4D N) y) κ) i =
      pt 0 (Function.update (Function.update y κ (y κ + 1)) i
        (Function.update y κ (y κ + 1) i + 1)) := by
    rw [e1]
    exact shift_pt 0 _ i
  have hy' : Function.update y κ (y κ + 1) i + 1 < n := by
    rw [Function.update_of_ne hne.symm]
    exact h2
  have main : ∀ p ∈ J, cell quatHom (pullBack (isoMap p.1 p.2) U) (pt 0 y) κ i ^ 2 ≤
      f (onSites (isoMap p.1 p.2) (pt 0 y)) +
        f (onSites (isoMap p.1 p.2) (pt 0 (Function.update y κ (y κ + 1)))) +
      (f (onSites (isoMap p.1 p.2) (pt 0 (Function.update y i (y i + 1)))) +
        f (onSites (isoMap p.1 p.2) (pt 0 (Function.update (Function.update y κ (y κ + 1)) i
          (Function.update y κ (y κ + 1) i + 1))))) := by
    intro p _
    have h := sq_loop_pullBack_le (isLength_offOne twoSided_quatHom) U (isoMap_fit p.1 p.2)
      (pt 0 y) hne
    rw [e3, e1, e2] at h
    rw [cell_eq_loop, hf, hf, hf, hf]
    exact h
  have plane : ∑ z ∈ B, f z ≤
      ∑ P ∈ B ×ˢ (univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 := by
    rw [sum_product]
    refine sum_le_sum fun z _ ↦ ?_
    have h := single_le_sum (f := fun d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
      ‖dev (plaquetteHolonomy4D U (z, d))‖ ^ 2) (fun d _ ↦ sq_nonneg _) (mem_univ ⟨(i, κ), hi⟩)
    refine le_trans (le_of_eq ?_) h
    rw [hf, ← cell_eq_loop, cell_eq_plaq twoSided_quatHom U z hi]
    rfl
  refine (sum_le_sum main).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have k1 := sum_moves_le hf0 (J := J) (B := B) fun p hp ↦ hJ p hp y hy
  have k2 := sum_moves_le hf0 (J := J) (B := B) fun p hp ↦ hJ p hp _ (up hy h1)
  have k3 := sum_moves_le hf0 (J := J) (B := B) fun p hp ↦ hJ p hp _ (up hy h2)
  have k4 := sum_moves_le hf0 (J := J) (B := B) fun p hp ↦ hJ p hp _ (up (up hy h1) hy')
  linarith only [k1, k2, k3, k4, plane]

/-- **THE SQUARES OF ALL MOVES OF A SET ARE BOUNDED BY THE ENERGY NEAR THE IMAGES OF THE BOX**, with
    `64` times the sum of the squares of the masses of the rows, for EVERY field. -/
theorem sum_boxSquares_le {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ} (hc : Inside c)
    (U : Link4D N → SU2Group) {J : Finset ((Fin 4 → Bool) × Site4D N)} {B : Finset (Site4D N)}
    (hJ : ∀ p ∈ J, ∀ a : Fin 4 → ℕ, (∀ μ, a μ < n) → onSites (isoMap p.1 p.2) (pt 0 a) ∈ B) :
    ∑ p ∈ J, boxSquares w c (pullBack (isoMap p.1 p.2) U) ≤
      64 * (∑ a, mass (w a) (c a) ^ 2) *
        ∑ P ∈ B ×ˢ (univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
          ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ P ∈ B ×ˢ (univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
    ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : α → Place n → (_ : Fin 4) × ℕ → (Fin 4 → Bool) × Site4D N → ℝ,
      ∀ a q r p, T a q r p = cell quatHom (pullBack (isoMap p.1 p.2) U)
        (pt 0 (stripPlace (w a) q r)) r.1 q.2 ^ 2 := ⟨_, fun _ _ _ _ ↦ rfl⟩
  have hA : ∀ p a, ‖boxRow w c (pullBack (isoMap p.1 p.2) U) a‖ ^ 2 ≤
      mass (w a) (c a) * ∑ q, |c a q| * ∑ r ∈ strips (w a) q, T a q r p := by
    intro p a
    simp only [hT]
    exact sq_boxRow_le w c _ a
  have hB : ∀ a q, |c a q| * ∑ r ∈ strips (w a) q, ∑ p ∈ J, T a q r p ≤
      |c a q| * (strips (w a) q).card * (64 * E) := by
    intro a q
    by_cases hq : num q.1 q.2 + 1 < n
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun r hr ↦ ?_
      obtain ⟨h1, h2, h3, h4⟩ := stripPlace_lt hq hr
      simp only [hT]
      rw [hE]
      exact sum_sq_cell_le U hJ h1 h2 h3 h4
    · have h0 : c a q = 0 := hc a q (by omega)
      refine le_of_eq ?_
      rw [h0, abs_zero, zero_mul, zero_mul, zero_mul]
  rw [← hE]
  calc ∑ p ∈ J, boxSquares w c (pullBack (isoMap p.1 p.2) U)
      ≤ ∑ p ∈ J, ∑ a, mass (w a) (c a) * ∑ q, |c a q| * ∑ r ∈ strips (w a) q, T a q r p :=
        sum_le_sum fun p _ ↦ sum_le_sum fun a _ ↦ hA p a
    _ = ∑ a, mass (w a) (c a) * ∑ q, |c a q| * ∑ r ∈ strips (w a) q, ∑ p ∈ J, T a q r p := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sum, sum_comm]
        refine congrArg (mass (w a) (c a) * ·) (sum_congr rfl fun q _ ↦ ?_)
        rw [← mul_sum, sum_comm]
    _ ≤ ∑ a, mass (w a) (c a) * ∑ q, |c a q| * (strips (w a) q).card * (64 * E) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ hB a q)
          (mass_nonneg _ _)
    _ = 64 * (∑ a, mass (w a) (c a) ^ 2) * E := by
        rw [mul_assoc, sum_mul, mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← sum_mul]
        change mass (w a) (c a) * (mass (w a) (c a) * (64 * E)) = _
        ring

end Upper

end

end Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
