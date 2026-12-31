/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
/-!
# The sum of a local function over all moves of a torus sees two far changes separately

Namespace `Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D`.

## What it binds

Functions of the link fields of a torus with values in any group. `Reads R Φ`: the function `Φ`
reads the links of the set `R` only. `Tight D R`: any two links of `R` start within `D` places of
each other on every axis. A move of the torus is a translation, with or without a reflection on
every axis (`isoMap`). `moveSum E U` is the sum of the values of `E` at the pull-backs of the field
`U` by all moves.

## What it proves

1. `linkExchange_of_reads`, `boxExchange_of_reads`: a function that reads a small set of links has
   the exchange for one link and for a set of links WITH NO ERROR. `linkExchange_sub`,
   `linkExchange_sum`, `linkExchange_mono` and the same three for sets of links: differences, sums,
   larger distances.
2. `compMap_isoMap`: one move after another is a move; `moveEquiv`: the moves after a fixed move are
   all moves, each once.
3. `moveSum_isoMap`, `moveSum_moveBy`: THE SUM OVER ALL MOVES DOES NOT CHANGE UNDER A MOVE, whatever
   the function `E` is. `moveSum_gauge`: gauge transformations do not change it, if they do not
   change `E`.
4. `tight_moved`, `reads_pullBack`: the pull-back reads a set of links that is tight up to one place
   more. `linkExchange_moveSum`, `boxExchange_moveSum`: THE SUM HAS BOTH EXCHANGES WITH NO ERROR.
5. `moveSum_sub_eq`: the change of the sum is the sum of the changes over the moves that read a
   changed link.

## The proof

If a changed link lies in the set that is read, the two surroundings agree on all of this set, so
the two changes are equal; if it does not, the function sees no change. The moves are a group, and
the composition with one of them is a bijection of the index set of the sum.

## The row

The action of a level is compared with a function that has the same second derivatives at the unit
field and is a sum of squares, so that its values are bounded from below. This function has to have
the invariance and the exchange of the action, because the comparison is made tile by tile (set
1222tf). A sum over all moves of ONE function that reads one box has them by construction.

## The constants at the values the hypotheses force

The errors of the exchange are zero, and the distance is the side of the box plus one.

## The controls

A constant function: the sum is the number of the moves times the constant, and every change is
zero. The forged claim keeps the distance `D` of the set: a reflection of one axis moves the start
of the links along this axis by one place against the others.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`Reads`; `Tight`; `linkExchange_of_reads`; `boxExchange_of_reads`; `linkExchange_mono`;
`boxExchange_mono`; `linkExchange_sub`; `boxExchange_sub`; `linkExchange_sum`; `boxExchange_sum`;
`compMap_isoMap`; `moveBy_eq_isoMap`; `moveEquiv`; `movedLink`; `pullBack_isoMap_congr`;
`movedLink_apply`; `within_symm`; `within_add`; `within_neg`; `within_pred`; `tight_moved`;
`reads_pullBack`; `moveSum`; `moveSum_isoMap`; `moveSum_moveBy`; `moveSum_gauge`;
`linkExchange_moveSum`; `boxExchange_moveSum`; `moveSum_sub_eq`.

## The domain of the statements

Every torus in four dimensions, every group, every function that reads a set of links; the sums ask
that the sides of the torus are not zero.
-/

set_option autoImplicit false

namespace Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop Clean)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D

/-! ## Section 1. A function that reads the links of one small set -/

section Reads

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ} {Φ Ψ : (Link4D N → G) → ℝ}
  {t t' η η' : ℝ} {D D' P : ℕ} {R : Set (Link4D N)}

/-- `Φ` reads the links of the set `R` only. -/
def Reads (R : Set (Link4D N)) (Φ : (Link4D N → G) → ℝ) : Prop :=
  ∀ V V' : Link4D N → G, (∀ e ∈ R, V e = V' e) → Φ V = Φ V'

/-- Any two links of `R` start within `D` places of each other. -/
def Tight (D : ℕ) (R : Set (Link4D N)) : Prop :=
  ∀ e ∈ R, ∀ e' ∈ R, ∀ κ, Within D (e.1 κ) (e'.1 κ)

/-- **A FUNCTION THAT READS A SMALL SET HAS THE EXCHANGE FOR ONE LINK WITH NO ERROR.** -/
theorem linkExchange_of_reads (hR : Tight D R) (hΦ : Reads R Φ) (t : ℝ) :
    LinkExchange δ t D 0 Φ := by
  intro e V₀ V₁ W₀ W₁ _ _ _ _ hV hW hWV he
  by_cases h : e ∈ R
  · have h1 : ∀ e' ∈ R, W₀ e' = V₀ e' := fun e' h' ↦ hWV e' (hR e h e' h')
    have h2 : ∀ e' ∈ R, W₁ e' = V₁ e' := by
      intro e' h'
      by_cases h3 : e' = e
      · rw [h3, he]
      · rw [hW e' h3, hV e' h3, h1 e' h']
    have h4 : Φ V₁ - Φ V₀ - Φ V₁ + Φ V₀ = 0 := by ring
    rw [hΦ _ _ h1, hΦ _ _ h2, h4, abs_zero]
  · have h1 : ∀ e' ∈ R, V₁ e' = V₀ e' := fun e' h' ↦ hV e' fun h3 ↦ h (by rwa [← h3])
    have h2 : ∀ e' ∈ R, W₁ e' = W₀ e' := fun e' h' ↦ hW e' fun h3 ↦ h (by rwa [← h3])
    have h4 : Φ V₀ - Φ V₀ - Φ W₀ + Φ W₀ = 0 := by ring
    rw [hΦ _ _ h1, hΦ _ _ h2, h4, abs_zero]

/-- **THE SAME FOR A SET OF LINKS.** -/
theorem boxExchange_of_reads (hR : Tight D R) (hΦ : Reads R Φ) (t : ℝ) (P : ℕ) :
    BoxExchange δ t D P 0 Φ := by
  intro A o V₀ V₁ W₀ W₁ _ hV hW hWV _
  by_cases h : ∃ e ∈ R, e ∈ A
  · obtain ⟨e, h, hA⟩ := h
    have h1 : ∀ e' ∈ R, W₀ e' = V₀ e' := fun e' h' ↦ (hWV e' ⟨e, hA, hR e h e' h'⟩).1
    have h2 : ∀ e' ∈ R, W₁ e' = V₁ e' := fun e' h' ↦ (hWV e' ⟨e, hA, hR e h e' h'⟩).2
    have h4 : Φ V₁ - Φ V₀ - Φ V₁ + Φ V₀ = 0 := by ring
    rw [hΦ _ _ h1, hΦ _ _ h2, h4, abs_zero]
  · have h1 : ∀ e' ∈ R, V₁ e' = V₀ e' := fun e' h' ↦ hV e' fun h3 ↦ h ⟨e', h', h3⟩
    have h2 : ∀ e' ∈ R, W₁ e' = W₀ e' := fun e' h' ↦ hW e' fun h3 ↦ h ⟨e', h', h3⟩
    have h4 : Φ V₀ - Φ V₀ - Φ W₀ + Φ W₀ = 0 := by ring
    rw [hΦ _ _ h1, hΦ _ _ h2, h4, abs_zero]

theorem linkExchange_mono (hD : D ≤ D') (ht : t' ≤ t) (h : LinkExchange δ t D η Φ) :
    LinkExchange δ t' D' η Φ := by
  intro e V₀ V₁ W₀ W₁ h1 h2 h3 h4 hV hW hWV he
  exact h e V₀ V₁ W₀ W₁ (h1.mono ht) (h2.mono ht) (h3.mono ht) (h4.mono ht) hV hW
    (fun e' h' ↦ hWV e' fun κ ↦ within_mono hD (h' κ)) he

theorem boxExchange_mono (hD : D ≤ D') (ht : t' ≤ t) (h : BoxExchange δ t D P η Φ) :
    BoxExchange δ t' D' P η Φ := by
  intro A o V₀ V₁ W₀ W₁ hA hV hW hWV hc
  have h1 : ∀ y, NearSet D A y → NearSet D' A y := fun y ⟨e, he, h2⟩ ↦
    ⟨e, he, fun κ ↦ within_mono hD (h2 κ)⟩
  exact h A o V₀ V₁ W₀ W₁ hA hV hW (fun e' h' ↦ hWV e' (h1 _ h')) fun x μ ν hμ hx ↦
    ⟨(hc x μ ν hμ (h1 _ hx)).1.trans ht, (hc x μ ν hμ (h1 _ hx)).2.trans ht⟩

theorem linkExchange_sub (h : LinkExchange δ t D η Φ) (h' : LinkExchange δ t D η' Ψ) :
    LinkExchange δ t D (η + η') fun V ↦ Φ V - Ψ V := by
  intro e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8
  have a := h e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8
  have b := h' e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8
  have e1 : Φ V₁ - Ψ V₁ - (Φ V₀ - Ψ V₀) - (Φ W₁ - Ψ W₁) + (Φ W₀ - Ψ W₀) =
      (Φ V₁ - Φ V₀ - Φ W₁ + Φ W₀) - (Ψ V₁ - Ψ V₀ - Ψ W₁ + Ψ W₀) := by ring
  change |Φ V₁ - Ψ V₁ - (Φ V₀ - Ψ V₀) - (Φ W₁ - Ψ W₁) + (Φ W₀ - Ψ W₀)| ≤ η + η'
  rw [e1]
  exact (abs_sub _ _).trans (add_le_add a b)

theorem boxExchange_sub (h : BoxExchange δ t D P η Φ) (h' : BoxExchange δ t D P η' Ψ) :
    BoxExchange δ t D P (η + η') fun V ↦ Φ V - Ψ V := by
  intro A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5
  have a := h A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5
  have b := h' A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5
  have e1 : Φ V₁ - Ψ V₁ - (Φ V₀ - Ψ V₀) - (Φ W₁ - Ψ W₁) + (Φ W₀ - Ψ W₀) =
      (Φ V₁ - Φ V₀ - Φ W₁ + Φ W₀) - (Ψ V₁ - Ψ V₀ - Ψ W₁ + Ψ W₀) := by ring
  change |Φ V₁ - Ψ V₁ - (Φ V₀ - Ψ V₀) - (Φ W₁ - Ψ W₁) + (Φ W₀ - Ψ W₀)| ≤ η + η'
  rw [e1]
  exact (abs_sub _ _).trans (add_le_add a b)

theorem linkExchange_sum {ι : Type*} (S : Finset ι) {F : ι → (Link4D N → G) → ℝ}
    (h : ∀ i ∈ S, LinkExchange δ t D 0 (F i)) :
    LinkExchange δ t D 0 fun V ↦ ∑ i ∈ S, F i V := by
  intro e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8
  change |∑ i ∈ S, F i V₁ - ∑ i ∈ S, F i V₀ - ∑ i ∈ S, F i W₁ + ∑ i ∈ S, F i W₀| ≤ 0
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_nonpos fun i hi ↦ h i hi e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8

theorem boxExchange_sum {ι : Type*} (S : Finset ι) {F : ι → (Link4D N → G) → ℝ}
    (h : ∀ i ∈ S, BoxExchange δ t D P 0 (F i)) :
    BoxExchange δ t D P 0 fun V ↦ ∑ i ∈ S, F i V := by
  intro A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5
  change |∑ i ∈ S, F i V₁ - ∑ i ∈ S, F i V₀ - ∑ i ∈ S, F i W₁ + ∑ i ∈ S, F i W₀| ≤ 0
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_nonpos fun i hi ↦ h i hi A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5

end Reads

/-! ## Section 2. The moves of a torus, one after the other -/

section Moves

variable {N : Fin 4 → ℕ}

/-- **ONE MOVE AFTER ANOTHER IS A MOVE.** -/
theorem compMap_isoMap (σ σ' : Fin 4 → Bool) (v v' : Site4D N) :
    compMap (isoMap σ' v') (isoMap σ v) =
      isoMap (fun κ ↦ σ κ == σ' κ) fun κ ↦ if σ' κ then v κ + v' κ else v' κ - v κ := by
  refine coordMap_ext (funext fun κ ↦ funext fun i ↦ ?_) (funext fun κ ↦ funext fun i ↦ ?_)
  · change (if σ' κ then (if σ κ then i + v κ else v κ - i) + v' κ
        else v' κ - (if σ κ then i + v κ else v κ - i)) =
      if σ κ == σ' κ then i + (if σ' κ then v κ + v' κ else v' κ - v κ)
        else (if σ' κ then v κ + v' κ else v' κ - v κ) - i
    cases σ κ <;> cases σ' κ
    · change v' κ - (v κ - i) = i + (v' κ - v κ)
      ring
    · change v κ - i + v' κ = v κ + v' κ - i
      ring
    · change v' κ - (i + v κ) = v' κ - v κ - i
      ring
    · change i + v κ + v' κ = i + (v κ + v' κ)
      ring
  · change (match (if σ κ then Move.up else Move.down) with
        | Move.up => (if σ' κ then Move.up else Move.down)
        | Move.stay => Move.stay
        | Move.down => backMove (if σ' κ then Move.up else Move.down)) =
      if σ κ == σ' κ then Move.up else Move.down
    cases σ κ <;> cases σ' κ <;> rfl

theorem moveBy_eq_isoMap (v : Site4D N) : moveBy v = isoMap (fun _ ↦ true) v :=
  coordMap_ext rfl rfl

/-- The moves after a fixed move are all moves, each once. -/
def moveEquiv (σ' : Fin 4 → Bool) (v' : Site4D N) :
    ((Fin 4 → Bool) × Site4D N) ≃ ((Fin 4 → Bool) × Site4D N) where
  toFun p := (fun κ ↦ p.1 κ == σ' κ, fun κ ↦ if σ' κ then p.2 κ + v' κ else v' κ - p.2 κ)
  invFun p := (fun κ ↦ p.1 κ == σ' κ, fun κ ↦ if σ' κ then p.2 κ - v' κ else v' κ - p.2 κ)
  left_inv p := by
    refine Prod.ext (funext fun κ ↦ ?_) (funext fun κ ↦ ?_)
    · change ((p.1 κ == σ' κ) == σ' κ) = p.1 κ
      cases p.1 κ <;> cases σ' κ <;> rfl
    · change (if σ' κ then (if σ' κ then p.2 κ + v' κ else v' κ - p.2 κ) - v' κ
          else v' κ - (if σ' κ then p.2 κ + v' κ else v' κ - p.2 κ)) = p.2 κ
      cases σ' κ
      · change v' κ - (v' κ - p.2 κ) = p.2 κ
        ring
      · change p.2 κ + v' κ - v' κ = p.2 κ
        ring
  right_inv p := by
    refine Prod.ext (funext fun κ ↦ ?_) (funext fun κ ↦ ?_)
    · change ((p.1 κ == σ' κ) == σ' κ) = p.1 κ
      cases p.1 κ <;> cases σ' κ <;> rfl
    · change (if σ' κ then (if σ' κ then p.2 κ - v' κ else v' κ - p.2 κ) + v' κ
          else v' κ - (if σ' κ then p.2 κ - v' κ else v' κ - p.2 κ)) = p.2 κ
      cases σ' κ
      · change v' κ - (v' κ - p.2 κ) = p.2 κ
        ring
      · change p.2 κ - v' κ + v' κ = p.2 κ
        ring

variable {G : Type*} [Group G]

/-- The link that the pull-back by a move reads at a link. -/
def movedLink (σ : Fin 4 → Bool) (v : Site4D N) (e : Link4D N) : Link4D N :=
  (if σ e.2 then onSites (isoMap σ v) e.1 else onSites (isoMap σ v) (shiftSite4D e.1 e.2), e.2)

theorem pullBack_isoMap_congr (σ : Fin 4 → Bool) (v : Site4D N) {U U' : Link4D N → G}
    {e : Link4D N} (h : U (movedLink σ v e) = U' (movedLink σ v e)) :
    pullBack (isoMap σ v) U e = pullBack (isoMap σ v) U' e := by
  obtain ⟨x, μ⟩ := e
  change U (if σ μ then onSites (isoMap σ v) x else onSites (isoMap σ v) (shiftSite4D x μ), μ) =
    U' (if σ μ then onSites (isoMap σ v) x else onSites (isoMap σ v) (shiftSite4D x μ), μ) at h
  change moveVal U (if σ μ then Move.up else Move.down) (onSites (isoMap σ v) x)
      (onSites (isoMap σ v) (shiftSite4D x μ)) μ =
    moveVal U' (if σ μ then Move.up else Move.down) (onSites (isoMap σ v) x)
      (onSites (isoMap σ v) (shiftSite4D x μ)) μ
  rcases Bool.eq_false_or_eq_true (σ μ) with hσ | hσ
  · simp only [hσ, ↓reduceIte] at h ⊢
    exact h
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact congrArg Inv.inv h

/-- The place of the link that is read, axis by axis. -/
theorem movedLink_apply (σ : Fin 4 → Bool) (v : Site4D N) (e : Link4D N) (κ : Fin 4) :
    (movedLink σ v e).1 κ = if σ κ then e.1 κ + v κ
      else if κ = e.2 then v κ - (e.1 κ + 1) else v κ - e.1 κ := by
  obtain ⟨x, μ⟩ := e
  change (if σ μ then onSites (isoMap σ v) x else onSites (isoMap σ v) (shiftSite4D x μ)) κ =
    if σ κ then x κ + v κ else if κ = μ then v κ - (x κ + 1) else v κ - x κ
  have h1 : onSites (isoMap σ v) x κ = if σ κ then x κ + v κ else v κ - x κ := rfl
  have h2 : onSites (isoMap σ v) (shiftSite4D x μ) κ =
      if σ κ then shiftSite4D x μ κ + v κ else v κ - shiftSite4D x μ κ := rfl
  by_cases hκ : κ = μ
  · subst hκ
    rcases Bool.eq_false_or_eq_true (σ κ) with hσ | hσ
    · simp only [hσ, ↓reduceIte] at h1 ⊢
      exact h1
    · rw [shift_self_apply] at h2
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact h2
  · rw [shift_apply_of_ne x hκ] at h2
    simp only [hκ, ↓reduceIte]
    split_ifs with h3 h4 h4
    · exact h1.trans (ite_eq_left h4)
    · exact h1.trans (ite_eq_right h4)
    · exact h2.trans (ite_eq_left h4)
    · exact h2.trans (ite_eq_right h4)

theorem within_symm {n D : ℕ} {a b : ZMod n} (h : Within D a b) : Within D b a := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, h.symm⟩

theorem within_add {n D : ℕ} {a b : ZMod n} (h : Within D a b) (v : ZMod n) :
    Within D (a + v) (b + v) := by
  obtain ⟨k, hk, h | h⟩ := h
  · exact ⟨k, hk, Or.inl (by rw [h]; ring)⟩
  · exact ⟨k, hk, Or.inr (by rw [h]; ring)⟩

theorem within_neg {n D : ℕ} {a b : ZMod n} (h : Within D a b) (v : ZMod n) :
    Within D (v - a) (v - b) := by
  obtain ⟨k, hk, h | h⟩ := h
  · exact ⟨k, hk, Or.inr (by rw [h]; ring)⟩
  · exact ⟨k, hk, Or.inl (by rw [h]; ring)⟩

theorem within_pred {n D : ℕ} {a b : ZMod n} (h : Within D a b) : Within (D + 1) a (b - 1) := by
  have h1 := within_neg (within_next (within_neg h 0)) 0
  have e1 : (0 : ZMod n) - (0 - a) = a := by ring
  have e2 : (0 : ZMod n) - (0 - b + 1) = b - 1 := by ring
  rwa [e1, e2] at h1

/-- **A MOVE KEEPS A SMALL SET SMALL**: the links that the pull-back reads start within one place
    more of each other. -/
theorem tight_moved {D : ℕ} {R : Set (Link4D N)} (hR : Tight D R) (σ : Fin 4 → Bool)
    (v : Site4D N) : Tight (D + 1) (movedLink σ v '' R) := by
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ κ
  have h := hR e he e' he' κ
  rw [movedLink_apply, movedLink_apply]
  have e1 : ∀ a : ZMod (N κ), v κ - (a + 1) = v κ - a - 1 := fun a ↦ by ring
  split_ifs
  · exact within_mono (Nat.le_succ D) (within_add h (v κ))
  · rw [e1, e1, sub_eq_add_neg _ (1 : ZMod (N κ)), sub_eq_add_neg _ (1 : ZMod (N κ))]
    exact within_mono (Nat.le_succ D) (within_add (within_neg h (v κ)) (-1))
  · rw [e1]
    exact within_symm (within_pred (within_symm (within_neg h (v κ))))
  · rw [e1]
    exact within_pred (within_neg h (v κ))
  · exact within_mono (Nat.le_succ D) (within_neg h (v κ))

theorem reads_pullBack {R : Set (Link4D N)} {E : (Link4D N → G) → ℝ} (hE : Reads R E)
    (σ : Fin 4 → Bool) (v : Site4D N) :
    Reads (movedLink σ v '' R) fun U : Link4D N → G ↦ E (pullBack (isoMap σ v) U) :=
  fun _ _ h ↦ hE _ _ fun e he ↦ pullBack_isoMap_congr σ v (h _ ⟨e, he, rfl⟩)

end Moves

/-! ## Section 3. The sum over all moves -/

section Sum

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G] {δ : G → ℝ}
  {E : (Link4D N → G) → ℝ} {R : Set (Link4D N)}

/-- **THE SUM OVER ALL MOVES**, the translations with and without a reflection on every axis, of a
    function of the pull-backs of a field. -/
def moveSum (E : (Link4D N → G) → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ p : (Fin 4 → Bool) × Site4D N, E (pullBack (isoMap p.1 p.2) U)

/-- **THE SUM OVER ALL MOVES DOES NOT CHANGE UNDER A MOVE**, whatever the function is. -/
theorem moveSum_isoMap (E : (Link4D N → G) → ℝ) (σ : Fin 4 → Bool) (v : Site4D N)
    (U : Link4D N → G) : moveSum E (pullBack (isoMap σ v) U) = moveSum E U := by
  have h := (moveEquiv σ v).sum_comp fun p : (Fin 4 → Bool) × Site4D N ↦
    E (pullBack (isoMap p.1 p.2) U)
  refine Eq.trans (sum_congr rfl fun p _ ↦ ?_) h
  rw [pullBack_comp _ (isoMap_fit p.1 p.2), compMap_isoMap]
  rfl

theorem moveSum_moveBy (E : (Link4D N → G) → ℝ) (v : Site4D N) (U : Link4D N → G) :
    moveSum E (pullBack (moveBy v) U) = moveSum E U := by
  rw [moveBy_eq_isoMap]
  exact moveSum_isoMap E _ v U

theorem moveSum_gauge (hE : ∀ (g : Site4D N → G) V, E (gaugeTransform4D g V) = E V)
    (g : Site4D N → G) (U : Link4D N → G) : moveSum E (gaugeTransform4D g U) = moveSum E U := by
  refine sum_congr rfl fun p _ ↦ ?_
  rw [pullBack_gauge (isoMap_fit p.1 p.2), hE]

/-- **TWO FAR CHANGES ARE SEEN SEPARATELY BY THE SUM**, with no error. -/
theorem linkExchange_moveSum {D : ℕ} (hR : Tight D R) (hE : Reads R E) (t : ℝ) :
    LinkExchange δ t (D + 1) 0 (moveSum E) := by
  have h : ∀ p : (Fin 4 → Bool) × Site4D N,
      LinkExchange δ t (D + 1) 0 fun U : Link4D N → G ↦ E (pullBack (isoMap p.1 p.2) U) :=
    fun p ↦ linkExchange_of_reads (tight_moved hR p.1 p.2) (reads_pullBack hE p.1 p.2) t
  intro e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8
  unfold moveSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_nonpos fun p _ ↦ h p e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8

theorem boxExchange_moveSum {D : ℕ} (hR : Tight D R) (hE : Reads R E) (t : ℝ) (P : ℕ) :
    BoxExchange δ t (D + 1) P 0 (moveSum E) := by
  have h : ∀ p : (Fin 4 → Bool) × Site4D N,
      BoxExchange δ t (D + 1) P 0 fun U : Link4D N → G ↦ E (pullBack (isoMap p.1 p.2) U) :=
    fun p ↦ boxExchange_of_reads (tight_moved hR p.1 p.2) (reads_pullBack hE p.1 p.2) t P
  intro A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5
  unfold moveSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_nonpos fun p _ ↦ h p A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5

/-- **THE CHANGE OF THE SUM IS THE CHANGE OF THE MOVES THAT READ A CHANGED LINK.** -/
theorem moveSum_sub_eq (hE : Reads R E) {U U' : Link4D N → G}
    {J : Finset ((Fin 4 → Bool) × Site4D N)}
    (hJ : ∀ p, p ∉ J → ∀ e ∈ R, U (movedLink p.1 p.2 e) = U' (movedLink p.1 p.2 e)) :
    moveSum E U - moveSum E U' =
      ∑ p ∈ J, (E (pullBack (isoMap p.1 p.2) U) - E (pullBack (isoMap p.1 p.2) U')) := by
  unfold moveSum
  rw [← sum_sub_distrib]
  refine (sum_subset (subset_univ J) fun p _ hp ↦ ?_).symm
  rw [sub_eq_zero]
  exact hE _ _ fun e he ↦ pullBack_isoMap_congr p.1 p.2 (hJ p hp e he)

end Sum

end

end Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
