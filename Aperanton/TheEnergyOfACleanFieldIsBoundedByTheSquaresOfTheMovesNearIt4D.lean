/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D
/-!
# The energy of a clean field is bounded by the squares of the moves near it

Namespace `Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D`.

## What it binds

A field `U` of SU(2) on a torus and the squares of weighted sums of links of one box, taken at the
images of the box under the moves of the torus (`boxSquares`). `around m x` is the box of the sites
from `m` places below to `m + 1` places above the site `x`; `nearMoves n m P` are the moves that
take the box with `n` places a side at the origin into the box round the plaquette `P`. The weights
`ω P` are those with which the quadratic form of the rows sees the plaquette `P` for real fields
(`SeesPlaquette`), over the moves near `P`.

## What it proves

1. `squaresIn_around`, `movedLink_near`, `linksOf_near`: the plaquette and all the links that the
   moves near it read lie in its box. `card_linksIn_le`, `card_filter_around_le`: the numbers of the
   links of a box, and of the plaquettes whose box holds a given site.
2. `one_plaquette_le`: ONE PLAQUETTE of a field that is `t`-clean in its box is at most four times
   the weighted squares of the moves near it, and `errNumber` times the energy in the box.
3. `energy_le_squares`: THE ENERGY ON A SET OF PLAQUETTES is at most `4 C` times the squares of the
   moves of a set that holds the moves near them, `C` a bound of the sum of the weights over the
   plaquettes, and `6 (2 m + 2) ^ 4 errNumber` times the energy near them.

## The proof

In its own box the field is within `3 (2 m + 1) s` of the unit in one gauge, `s` the largest
plaquette of the box, whose square is at most the energy in the box. There the plaquette and the
rows are equal to their linear parts up to fourth powers of `s`, and a fourth power is `t ^ 2` times
a square. The sum over the plaquettes is exchanged with that over the moves.

## The row

Two clean fields that agree off a region are compared by the squares of the moves that read the
region. This module gives the lower bound: the energy of the first field in the region is paid by
its squares, with a constant that sees neither the region nor the side of the block.

## The constants at the values the hypotheses force

`C` is an absolute number, because the weights of a chain fall at an absolute rate. With `n` and `m`
powers of the logarithm of the side, `errNumber` is a power of this logarithm times `t ^ 2`, plus
one times `τ`: small for a clean field, `t` below an inverse power of the logarithm.

## The controls

The unit field: both sides are zero. The forged claim leaves out the energy near the region.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`around`; `mem_around`; `squaresIn_around`; `movedLink_mem`; `linksIn`; `nearMoves`;
`movedLink_near`; `linksOf_near`; `card_linksIn_le`; `card_filter_around_le`; `errNumber`;
`errNumber_nonneg`; `one_plaquette_le`; `energy_le_squares`.

## The domain of the statements

Every torus in four dimensions with more than `2 m + 2` sites a side, every finite set of
plaquettes, every field of SU(2) that is clean in the boxes round them.
-/

set_option autoImplicit false

namespace Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt num
  shift_pt quatHom twoSided_quatHom)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap isoMap_fit)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D

/-! ## Section 1. The box round a site, its links and its plaquettes -/

section Around

variable {N : Fin 4 → ℕ}

/-- The sites from `m` places below to `m + 1` places above the site `x` on every axis. -/
def around (m : ℕ) (x : Site4D N) : Set (Site4D N) :=
  baseBox (fun κ ↦ x κ - (m : ZMod (N κ))) fun _ ↦ 2 * m + 1

theorem mem_around {m : ℕ} {x : Site4D N} {a : Fin 4 → ℕ} (h : ∀ κ, a κ ≤ m + 1) :
    pt x a ∈ around m x := by
  have e : pt x a = pt (fun κ ↦ x κ - (m : ZMod (N κ))) fun κ ↦ m + a κ := funext fun κ ↦ by
    change x κ + (a κ : ZMod (N κ)) = x κ - (m : ZMod (N κ)) + ((m + a κ : ℕ) : ZMod (N κ))
    rw [Nat.cast_add]
    ring
  rw [e]
  refine mem_baseBox fun κ ↦ ?_
  have h1 := h κ
  omega

/-- **THE FOUR CORNERS OF A PLAQUETTE** lie in the box round its first corner. -/
theorem squaresIn_around (m : ℕ) (P : Plaquette4D N) : squaresIn (around m P.1) P := by
  have e0 : P.1 = pt P.1 fun _ ↦ 0 := funext fun κ ↦ by
    change P.1 κ = P.1 κ + ((0 : ℕ) : ZMod (N κ))
    rw [Nat.cast_zero, add_zero]
  have hne : P.2.1.1 ≠ P.2.1.2 := ne_of_lt P.2.2
  have e1 : ∀ μ, shiftSite4D P.1 μ = pt P.1 fun κ ↦ if κ = μ then 1 else 0 := fun μ ↦
    funext fun κ ↦ by
      change shiftSite4D P.1 μ κ = P.1 κ + ((if κ = μ then 1 else 0 : ℕ) : ZMod (N κ))
      by_cases h : κ = μ
      · rw [ite_eq_left h, h, shift_self_apply, Nat.cast_one]
      · rw [ite_eq_right h, shift_apply_of_ne _ h, Nat.cast_zero, add_zero]
  have e2 : shiftSite4D (shiftSite4D P.1 P.2.1.1) P.2.1.2 =
      pt P.1 fun κ ↦ if κ = P.2.1.1 ∨ κ = P.2.1.2 then 1 else 0 := funext fun κ ↦ by
    change shiftSite4D (shiftSite4D P.1 P.2.1.1) P.2.1.2 κ =
      P.1 κ + ((if κ = P.2.1.1 ∨ κ = P.2.1.2 then 1 else 0 : ℕ) : ZMod (N κ))
    by_cases h : κ = P.2.1.2
    · rw [ite_eq_left (Or.inr h), h, shift_self_apply, shift_apply_of_ne _ hne.symm, Nat.cast_one]
    · rw [shift_apply_of_ne _ h]
      by_cases h' : κ = P.2.1.1
      · rw [ite_eq_left (Or.inl h'), h', shift_self_apply, Nat.cast_one]
      · rw [ite_eq_right (not_or.mpr ⟨h', h⟩), shift_apply_of_ne _ h', Nat.cast_zero, add_zero]
  unfold squaresIn
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := mem_around (m := m) (x := P.1) (a := fun _ ↦ 0) fun _ ↦ Nat.zero_le _
    rwa [← e0] at h
  · rw [e1]
    refine mem_around fun κ ↦ ?_
    split_ifs <;> omega
  · rw [e1]
    refine mem_around fun κ ↦ ?_
    split_ifs <;> omega
  · rw [e2]
    refine mem_around fun κ ↦ ?_
    split_ifs <;> omega

/-- **THE LINK THAT A MOVE READS** joins the images of the two ends of the link. -/
theorem movedLink_mem {A : Set (Site4D N)} {σ : Fin 4 → Bool} {v x : Site4D N} {μ : Fin 4}
    (h1 : onSites (isoMap σ v) x ∈ A) (h2 : onSites (isoMap σ v) (shiftSite4D x μ) ∈ A) :
    (movedLink σ v (x, μ)).1 ∈ A ∧
      shiftSite4D (movedLink σ v (x, μ)).1 (movedLink σ v (x, μ)).2 ∈ A := by
  have g := goes_onSites (isoMap_fit σ v) x μ
  change (if σ μ then onSites (isoMap σ v) x else onSites (isoMap σ v) (shiftSite4D x μ)) ∈ A ∧
    shiftSite4D (if σ μ then onSites (isoMap σ v) x
      else onSites (isoMap σ v) (shiftSite4D x μ)) μ ∈ A
  change Goes (if σ μ then Move.up else Move.down) _ _ μ at g
  rcases Bool.eq_false_or_eq_true (σ μ) with hσ | hσ
  · simp only [hσ, ↓reduceIte] at g ⊢
    have e : onSites (isoMap σ v) (shiftSite4D x μ) = shiftSite4D (onSites (isoMap σ v) x) μ := g
    exact ⟨h1, by rw [← e]; exact h2⟩
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at g ⊢
    have e : onSites (isoMap σ v) x = shiftSite4D (onSites (isoMap σ v) (shiftSite4D x μ)) μ := g
    exact ⟨h2, by rw [← e]; exact h1⟩

variable [∀ μ, NeZero (N μ)]

open Classical in
/-- The links with both ends in a set. -/
def linksIn (A : Set (Site4D N)) : Finset (Link4D N) :=
  univ.filter fun e ↦ e.1 ∈ A ∧ shiftSite4D e.1 e.2 ∈ A

open Classical in
/-- **THE MOVES NEAR A PLAQUETTE**: those that take the box with `n` places a side at the origin
    into the box round the plaquette. -/
def nearMoves (n m : ℕ) (P : Plaquette4D N) : Finset ((Fin 4 → Bool) × Site4D N) :=
  univ.filter fun p ↦ ∀ a : Fin 4 → ℕ, (∀ μ, a μ < n) →
    onSites (isoMap p.1 p.2) (pt 0 a) ∈ around m P.1

/-- The images of the links of the box under the moves near a plaquette. -/
theorem movedLink_near {n m : ℕ} {P : Plaquette4D N} {p : (Fin 4 → Bool) × Site4D N}
    (hp : p ∈ nearMoves n m P) {e : Link4D N} (he : e ∈ boxSet (0 : Site4D N) n) :
    movedLink p.1 p.2 e ∈ linksIn (around m P.1) := by
  classical
  obtain ⟨a, k, ha, hk, rfl⟩ := he
  have h := (mem_filter.mp hp).2
  have ha' : ∀ μ, Function.update a k (a k + 1) μ < n := by
    intro μ
    by_cases hμ : μ = k
    · rw [hμ, Function.update_self]
      exact hk
    · rw [Function.update_of_ne hμ]
      exact ha μ
  refine mem_filter.mpr ⟨mem_univ _, movedLink_mem (h a ha) ?_⟩
  rw [shift_pt]
  exact h _ ha'

theorem linksOf_near (m : ℕ) (P : Plaquette4D N) {e : Link4D N} (he : e ∈ linksOf P) :
    e ∈ linksIn (around m P.1) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := squaresIn_around m P
  have hne : P.2.1.1 ≠ P.2.1.2 := ne_of_lt P.2.2
  have h5 : shiftSite4D (shiftSite4D P.1 P.2.1.2) P.2.1.1 ∈ around m P.1 := by
    rw [← shiftSite4D_comm P.1 hne]
    exact h4
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold linksOf at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h4⟩
  · exact ⟨h3, h5⟩
  · exact ⟨h1, h3⟩

/-- The number of the links of the box round a site. -/
theorem card_linksIn_le (m : ℕ) (x : Site4D N) :
    (linksIn (around m x)).card ≤ 4 * (2 * m + 2) ^ 4 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Fin 4 → Fin (2 * m + 2)) × Fin 4 → Link4D N,
      ∀ q, f q = (pt (fun κ ↦ x κ - (m : ZMod (N κ))) (num q.1), q.2) := ⟨_, fun _ ↦ rfl⟩
  have h1 : linksIn (around m x) ⊆ univ.image f := by
    intro e he
    obtain ⟨a, ha, h2⟩ := ((mem_filter.mp he).2).1
    refine mem_image.mpr ⟨(fun κ ↦ ⟨a κ, by
      have h3 : a κ ≤ 2 * m + 1 := ha κ
      omega⟩, e.2), mem_univ _, ?_⟩
    rw [hf]
    exact Prod.ext h2.symm rfl
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  ring

omit [∀ μ, NeZero (N μ)] in
/-- **THE NUMBER OF THE PLAQUETTES WHOSE BOX HOLDS A GIVEN SITE.** -/
theorem card_filter_around_le (m : ℕ) (z : Site4D N) (T : Finset (Plaquette4D N))
    (q : Plaquette4D N → Prop) [DecidablePred q] (hq : ∀ P, q P → z ∈ around m P.1) :
    (T.filter q).card ≤ 6 * (2 * m + 2) ^ 4 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Fin 4 → Fin (2 * m + 2)) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } →
      Plaquette4D N, ∀ r, f r = (fun κ ↦ z κ + (m : ZMod (N κ)) - ((num r.1 κ : ℕ) : ZMod (N κ)),
        r.2) := ⟨_, fun _ ↦ rfl⟩
  have h1 : T.filter q ⊆ univ.image f := by
    intro P hP
    obtain ⟨a, ha, h2⟩ := hq P (mem_filter.mp hP).2
    refine mem_image.mpr ⟨(fun κ ↦ ⟨a κ, by
      have h3 : a κ ≤ 2 * m + 1 := ha κ
      omega⟩, P.2), mem_univ _, ?_⟩
    rw [hf]
    refine Prod.ext (funext fun κ ↦ ?_) rfl
    have h3 : z κ = P.1 κ - (m : ZMod (N κ)) + (a κ : ZMod (N κ)) := congrFun h2 κ
    change z κ + (m : ZMod (N κ)) - (a κ : ZMod (N κ)) = P.1 κ
    rw [h3]
    ring
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  have h4 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h4]
  ring

end Around

/-! ## Section 2. The energy of a clean field in a region by the squares near it -/

section Energy

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n m : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {ω : Plaquette4D N → (Fin 4 → Bool) × Site4D N → α → ℝ} {τ t W : ℝ} {U : Link4D N → SU2Group}

/-- The number of the error of one plaquette: `W` bounds the weights with the squares of the rows,
    `t` is the size of the squares of the field. -/
def errNumber (n m : ℕ) (W τ t : ℝ) : ℝ :=
  4 * W * (51 * n * (2 * m + 1)) ^ 4 * t ^ 2 + 72 * τ * (2 * m + 2) ^ 4 * (2 * m + 1) ^ 2 +
    2 * (12 * (2 * m + 1)) ^ 4 * t ^ 2

theorem errNumber_nonneg (hW : 0 ≤ W) (hτ : 0 ≤ τ) : 0 ≤ errNumber n m W τ t := by
  unfold errNumber
  positivity

open Classical in
/-- **ONE PLAQUETTE OF A FIELD THAT IS CLEAN NEAR IT** by the weighted squares of the moves near it
    and a small part of the plaquettes near it. -/
theorem one_plaquette_le (hc : Inside c) (hτ : 0 ≤ τ) (hN : ∀ κ, 2 * m + 2 < N κ) (h0 : 0 ≤ t)
    {P : Plaquette4D N} (hω : ∀ p a, 0 ≤ ω P p a)
    (hS : SeesPlaquette w c (ω P) (nearMoves n m P) τ P)
    (hW : ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W)
    (hU : CleanOn (offOne quatHom) t (around m P.1) U) :
    ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤
      4 * ∑ p ∈ nearMoves n m P, ∑ a, ω P p a *
          ‖boxRow w c (pullBack (isoMap p.1 p.2) U) a‖ ^ 2 +
        errNumber n m W τ t * ∑ P' ∈ univ.filter (squaresIn (around m P.1)),
          ‖dev (plaquetteHolonomy4D U P')‖ ^ 2 := by
  obtain ⟨s, s0, s1, s2, s3⟩ := exists_size (isLength_offOne twoSided_quatHom) h0 hU
    (S := univ.filter (squaresIn (around m P.1))) fun p hp ↦ mem_filter.mpr ⟨mem_univ p, hp⟩
  obtain ⟨g, hg⟩ := exists_gauge_on_box twoSided_quatHom U (fun κ ↦ P.1 κ - (m : ZMod (N κ)))
    (n := fun _ ↦ 2 * m + 1) hN (L := 2 * m + 1) (fun _ ↦ le_rfl) s0 s2
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 3 * (((2 * m + 1 : ℕ) : ℝ) * s) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    positivity
  have hσ2 : σ = 3 * ((2 * (m : ℝ) + 1) * s) := by
    rw [hσ]
    push_cast
    ring
  have hK : ∀ e ∈ linksIn (around m P.1), ‖dev (gaugeTransform4D g U e)‖ ≤ σ := by
    intro e he
    have h1 := (mem_filter.mp he).2
    rw [hσ]
    exact hg e.1 e.2 h1.1 h1.2
  have main := sq_plaquette_le hc hω hS hσ0 hτ g hK (fun p hp e he ↦ movedLink_near hp he)
    fun e he ↦ linksOf_near m P he
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ P' ∈ univ.filter (squaresIn (around m P.1)),
    ‖dev (plaquetteHolonomy4D U P')‖ ^ 2 := ⟨_, rfl⟩
  have s4 : s ^ 2 ≤ E := by
    rw [hE]
    exact s3
  have hW0 : 0 ≤ W := le_trans
    (sum_nonneg fun p _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (hω p a) (sq_nonneg _)) hW
  -- the three errors are numbers times the square of the size
  have t2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ s0 s1 2
  have s6 : s ^ 4 ≤ t ^ 2 * s ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right t2 (sq_nonneg s)
    linarith only [h1]
  have a1 : 4 * (∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2) *
      (((17 * n : ℕ) : ℝ) * σ) ^ 4 ≤ 4 * W * (51 * n * (2 * m + 1)) ^ 4 * (t ^ 2 * s ^ 2) := by
    have e1 : (((17 * n : ℕ) : ℝ) * σ) ^ 4 = (51 * n * (2 * (m : ℝ) + 1)) ^ 4 * s ^ 4 := by
      rw [hσ2]
      push_cast
      ring
    rw [e1, ← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
      (by positivity)) s6 (by positivity) (by positivity)
  have a2 : 2 * (τ * ((linksIn (around m P.1)).card * σ ^ 2)) ≤
      72 * τ * (2 * m + 2) ^ 4 * (2 * m + 1) ^ 2 * s ^ 2 := by
    have k1 : ((linksIn (around m P.1)).card : ℝ) ≤ 4 * (2 * m + 2) ^ 4 := by
      have k2 := card_linksIn_le m P.1
      exact_mod_cast k2
    have k3 : ((linksIn (around m P.1)).card : ℝ) * σ ^ 2 ≤ 4 * (2 * m + 2) ^ 4 * σ ^ 2 :=
      mul_le_mul_of_nonneg_right k1 (sq_nonneg σ)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 hτ)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
    rw [hσ2]
    ring
  have a3 : 2 * (4 * σ) ^ 4 ≤ 2 * (12 * (2 * m + 1)) ^ 4 * (t ^ 2 * s ^ 2) := by
    have e1 : 2 * (4 * σ) ^ 4 = 2 * (12 * (2 * (m : ℝ) + 1)) ^ 4 * s ^ 4 := by
      rw [hσ2]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left s6 (by positivity)
  have a4 : errNumber n m W τ t * s ^ 2 ≤ errNumber n m W τ t * E :=
    mul_le_mul_of_nonneg_left s4 (errNumber_nonneg hW0 hτ)
  have e2 : errNumber n m W τ t * s ^ 2 =
      4 * W * (51 * n * (2 * m + 1)) ^ 4 * (t ^ 2 * s ^ 2) +
        72 * τ * (2 * m + 2) ^ 4 * (2 * m + 1) ^ 2 * s ^ 2 +
          2 * (12 * (2 * m + 1)) ^ 4 * (t ^ 2 * s ^ 2) := by
    unfold errNumber
    ring
  rw [← hE]
  linarith only [main, a1, a2, a3, a4, e2]

/-- **THE ENERGY OF A CLEAN FIELD ON A SET OF PLAQUETTES** is at most `4 C` times the squares of the
    moves of a set that holds the moves near them, and a small part of the energy near them. -/
theorem energy_le_squares (hc : Inside c) (hω : ∀ P p a, 0 ≤ ω P p a) (hτ : 0 ≤ τ)
    (hsee : ∀ P, SeesPlaquette w c (ω P) (nearMoves n m P) τ P) (hN : ∀ κ, 2 * m + 2 < N κ)
    (h0 : 0 ≤ t) {P₁ S : Finset (Plaquette4D N)} {J : Finset ((Fin 4 → Bool) × Site4D N)}
    (hU : ∀ P ∈ P₁, CleanOn (offOne quatHom) t (around m P.1) U)
    (hS : ∀ P ∈ P₁, ∀ P', squaresIn (around m P.1) P' → P' ∈ S)
    (hJ : ∀ P ∈ P₁, nearMoves n m P ⊆ J) {C : ℝ} (hC : ∀ p a, ∑ P ∈ P₁, ω P p a ≤ C)
    (hW0 : 0 ≤ W)
    (hW : ∀ P, ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W) :
    ∑ P ∈ P₁, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤
      4 * C * ∑ p ∈ J, boxSquares w c (pullBack (isoMap p.1 p.2) U) +
        errNumber n m W τ t * (6 * (2 * m + 2) ^ 4) *
          ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Plaquette4D N → ℝ, ∀ P, f P = ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hf0 : ∀ P, 0 ≤ f P := fun P ↦ by
    rw [hf]
    exact sq_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : (Fin 4 → Bool) × Site4D N → α → ℝ,
      ∀ p a, B p a = ‖boxRow w c (pullBack (isoMap p.1 p.2) U) a‖ ^ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hB0 : ∀ p a, 0 ≤ B p a := fun p a ↦ by
    rw [hB]
    exact sq_nonneg _
  have one : ∀ P ∈ P₁, f P ≤ 4 * ∑ p ∈ J, ∑ a, ω P p a * B p a +
      errNumber n m W τ t * ∑ P' ∈ S, if squaresIn (around m P.1) P' then f P' else 0 := by
    intro P hP
    have h1 := one_plaquette_le hc hτ hN h0 (hω P) (hsee P) (hW P) (hU P hP)
    simp only [← hf, ← hB] at h1
    have h2 : ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * B p a ≤ ∑ p ∈ J, ∑ a, ω P p a * B p a :=
      sum_le_sum_of_subset_of_nonneg (hJ P hP) fun p _ _ ↦
        sum_nonneg fun a _ ↦ mul_nonneg (hω P p a) (hB0 p a)
    have h3 : ∑ P' ∈ univ.filter (squaresIn (around m P.1)), f P' =
        ∑ P' ∈ S, if squaresIn (around m P.1) P' then f P' else 0 := by
      rw [← sum_filter]
      refine sum_congr (Finset.ext fun P' ↦ ?_) fun _ _ ↦ rfl
      rw [mem_filter, mem_filter]
      exact ⟨fun h ↦ ⟨hS P hP P' h.2, h.2⟩, fun h ↦ ⟨mem_univ _, h.2⟩⟩
    rw [h3] at h1
    linarith only [h1, h2]
  have h4 : ∑ P ∈ P₁, ∑ p ∈ J, ∑ a, ω P p a * B p a ≤ C * ∑ p ∈ J, ∑ a, B p a := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hC p a) (hB0 p a)
  have h5 : ∑ P ∈ P₁, ∑ P' ∈ S, (if squaresIn (around m P.1) P' then f P' else 0) ≤
      (6 * (2 * m + 2) ^ 4) * ∑ P' ∈ S, f P' := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun P' _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf0 P')
    have h6 := card_filter_around_le m P'.1 P₁ (fun P ↦ squaresIn (around m P.1) P')
      fun P h ↦ h.1
    exact_mod_cast h6
  have h7 : ∑ p ∈ J, boxSquares w c (pullBack (isoMap p.1 p.2) U) = ∑ p ∈ J, ∑ a, B p a :=
    sum_congr rfl fun p _ ↦ sum_congr rfl fun a _ ↦ (hB p a).symm
  simp only [← hf]
  rw [h7]
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h8 := mul_le_mul_of_nonneg_left h5 (errNumber_nonneg (n := n) (m := m) (t := t) hW0 hτ)
  linarith only [h4, h8]

end Energy

end

end Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
