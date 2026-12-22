/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfALinkOfSU2OnTheSliceAtWilsonsWeightIsALevelTimesAMember4D

/-!
# At most four squares hold a link of the slice

## What it binds
`Link3D`, `Plaquette3D`, `shiftSite3D` of `Aperanton.LatticeGaugeModel4D`; `plaqLinks3D` of
root 1972; `starSet` of root 1978; `su2_norm_integral_wordProd_le` and `su2Level` of root 1981.

## The statement it supplies
The number `n` of root 1981: the squares that hold a link are, for each of the two directions
other than the direction of the link, the square at the site of the link and the square one
step back in that direction; so at most four squares hold a link, and the bound of a word of
SU(2) (Lemma F (b) of `hand_20261210b/d2_1221/PROOF.md`, section 2) holds with `u` a bound of
the level on `0 ≤ κ ≤ 4 β`. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `backSite3D`, `backSite3D_shiftSite3D`: a step back, the inverse of a step.
* `mkPlane`, `mkPlane_fst`, `mkPlane_snd`: the plane of two directions.
* `candSquare`, `starSet_subset_image`, `card_starSet_le`: the squares that hold a link are
  among four candidates.
* `su2_norm_integral_wordProd_le_four`: the bound of a word of SU(2) at Wilson's weight with
  the level bounded on `0 ≤ κ ≤ 4 β`.

## From which hypotheses
None for the count. For the bound: those of `su2_norm_integral_wordProd_le` with `n = 4`.

## The domain of the theorems
Every slice; SU(2) with the defining representation on every slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.FourSquaresOfALink4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 Plane3 spatPlane spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.LinkOfSU2OnTheSlice4D

noncomputable section

/-! ## Section 1. The four candidates -/

section Count

variable {M : Fin 3 → ℕ}

/-- A step back in the direction `b`. -/
def backSite3D (x : Site3D M) (b : Fin 3) : Site3D M :=
  Function.update x b (x b - 1)

/-- A step back after a step gives the site back. -/
theorem backSite3D_shiftSite3D (y : Site3D M) (b : Fin 3) :
    backSite3D (shiftSite3D y b) b = y := by
  funext j
  unfold backSite3D shiftSite3D
  by_cases hj : j = b
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

/-- The plane of two different directions; a fixed plane when they are equal. -/
def mkPlane (a o : Fin 3) : Plane3 :=
  if h : a < o then ⟨(a, o), h⟩ else if h' : o < a then ⟨(o, a), h'⟩ else ⟨(0, 1), by decide⟩

theorem mkPlane_fst (q : Plane3) : mkPlane q.1.1 q.1.2 = q := by
  unfold mkPlane
  split
  · rfl
  · rename_i h
    exact absurd q.2 h

theorem mkPlane_snd (q : Plane3) : mkPlane q.1.2 q.1.1 = q := by
  unfold mkPlane
  split
  · rename_i h
    exact absurd h (not_lt.mpr (le_of_lt q.2))
  · split
    · rfl
    · rename_i h
      exact absurd q.2 h

/-- The candidate squares around a link: for a direction `o`, the square of the plane of the
link and `o` at the site of the link, and the same square one step back in the direction
`o`. -/
def candSquare (e : Link3D M) (c : Fin 3 × Bool) : Plaquette3D M :=
  (if c.2 then backSite3D e.1 c.1 else e.1, mkPlane e.2 c.1)

/-- **The squares that hold a link are among the four candidates.** -/
theorem starSet_subset_image [∀ a, NeZero (M a)] (e : Link3D M) :
    starSet e ⊆ (((Finset.univ : Finset (Fin 3)).erase e.2) ×ˢ
      (Finset.univ : Finset Bool)).image (candSquare e) := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_starSet.mp hp
  rw [Finset.mem_image]
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i <;> simp
  obtain ⟨y, q⟩ := p
  obtain ⟨x, a⟩ := e
  rcases h4 with rfl | rfl | rfl | rfl
  · have h1 : (y, q.1.1) = (x, a) := hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    refine ⟨(q.1.2, false), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ne_of_gt q.2, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    change ((if false = true then backSite3D y q.1.2 else y), mkPlane q.1.1 q.1.2) = (y, q)
    rw [mkPlane_fst]
    rfl
  · have h1 : (shiftSite3D y q.1.1, q.1.2) = (x, a) := hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    refine ⟨(q.1.1, true), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ne_of_lt q.2, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    change ((if true = true then backSite3D (shiftSite3D y q.1.1) q.1.1
      else shiftSite3D y q.1.1), mkPlane q.1.2 q.1.1) = (y, q)
    rw [mkPlane_snd, backSite3D_shiftSite3D]
    rfl
  · have h1 : (shiftSite3D y q.1.2, q.1.1) = (x, a) := hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    refine ⟨(q.1.2, true), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ne_of_gt q.2, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    change ((if true = true then backSite3D (shiftSite3D y q.1.2) q.1.2
      else shiftSite3D y q.1.2), mkPlane q.1.1 q.1.2) = (y, q)
    rw [mkPlane_fst, backSite3D_shiftSite3D]
    rfl
  · have h1 : (y, q.1.2) = (x, a) := hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    refine ⟨(q.1.1, false), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ne_of_lt q.2, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    change ((if false = true then backSite3D y q.1.1 else y), mkPlane q.1.2 q.1.1) = (y, q)
    rw [mkPlane_snd]
    rfl

/-- **At most four squares hold a link of the slice.** -/
theorem card_starSet_le [∀ a, NeZero (M a)] (e : Link3D M) : (starSet e).card ≤ 4 := by
  calc (starSet e).card
      ≤ ((((Finset.univ : Finset (Fin 3)).erase e.2) ×ˢ
          (Finset.univ : Finset Bool)).image (candSquare e)).card :=
        Finset.card_le_card (starSet_subset_image e)
    _ ≤ (((Finset.univ : Finset (Fin 3)).erase e.2) ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_image_le
    _ = 4 := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]

end Count

/-! ## Section 2. The bound of a word of SU(2) with the level on four couplings -/

section SU2

local notation "χ" => charPlaq SU2Group su2FundRep

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **Lemma F (b) for SU(2), with four squares at a link.** On a slice of even sides at
Wilson's weight with `β ≥ 0`, for `u` a bound of `‖su2Level κ‖` on `0 ≤ κ ≤ 4 β`: for a word
of `r` different links of a mutually free set `T`, each slot the defining representation or
its conjugate transpose, with `A` and the matrices between the links unitary and, with `Φ`,
free of the links of `T`, the integral of `tr (A word) Φ` against the weight of the slice is
at most `u ^ r 2` times the integral of `‖Φ‖` against the weight. -/
theorem su2_norm_integral_wordProd_le_four (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {Φ : (Link3D M → SU2Group) → ℂ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V)
    (l : List (Slot SU2Group M 2)) (hnd : (l.map Prod.fst).Nodup)
    (hl : SlotsOver SU2Group T l)
    (hρ : ∀ s ∈ l, s.2.1 = su2FundRep.ρ ∨ s.2.1 = fun g ↦ (su2FundRep.ρ g)ᴴ)
    {A : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ} (hA : MatCont A)
    (hAf : MatFree T A) (hAu : ∀ V : Link3D M → SU2Group, A V * (A V)ᴴ = 1)
    (hW : ∀ s ∈ l, ∀ V : Link3D M → SU2Group, s.2.2 V * (s.2.2 V)ᴴ = 1) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → ‖su2Level κ‖ ≤ u) :
    ‖∫ V, (A V * wordProd SU2Group l V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      u ^ l.length * ((2 : ℕ) : ℝ) *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  su2_norm_integral_wordProd_le hM hβ hT hΦc hΦ l hnd hl hρ hA hAf hAu hW (n := 4)
    (fun s _ ↦ card_starSet_le s.1)
    (fun κ h0 h1 ↦ hu κ h0 (by
      have h2 : β * ((4 : ℕ) : ℝ) = 4 * β := by push_cast; ring
      rw [h2] at h1
      exact h1))

end SU2

end

end Aperanton.FourSquaresOfALink4D
