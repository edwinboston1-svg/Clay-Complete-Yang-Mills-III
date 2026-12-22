/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ProductFormOfTheSliceWeightOnMutuallyFreeLinksAndTheMeanOverOneLink4D

/-!
# No other square holds two links of a square of the slice

## What it binds
`Site3D`, `Link3D`, `Plaquette3D`, `shiftSite3D` of `Aperanton.LatticeGaugeModel4D`;
`plaqLinks3D` of root 1972; `starSet` of root 1978.

## The statement it supplies
The first sentence of the proof of Lemma S (`hand_20261210b/d2_1221/PROOF.md`, section 4): on
a slice with every side at least three, a square that holds two different links of a square
`p` is `p`. So given the links off `p`, every other square sees at most one of the four links
of `p`. On a side of length two the statement fails: the square two steps away is the square
one step back. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `offZ`, `dirAt`, `offZ_zero_or_one`, `two_links_core`: the offsets of the four links of a
  square as vectors of integers, and the statement on integers, decided by the kernel over
  the nine pairs of planes and the places of the links.
* `shiftSite3D_apply`, `plaqLinks3D_eq_offZ`: the links of a square by these offsets.
* `eq_of_two_common_links`: a square that holds two different links of `p` is `p`.
* `not_mem_starSet_of_ne`, `mem_starSet_self`: the same on the sets of squares around the
  links of `p`.

## From which hypotheses
Every side of the slice is at least three.

## The domain of the theorems
Every slice with sides at least three.
-/

set_option autoImplicit false

namespace Aperanton.TwoLinksOfASquare4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D

section

/-! ## Section 1. The statement on integers -/

section Integers

/-- The offset of the site of the link at the place `k` of a square of the plane of the
directions `a`, `b`, as a vector of integers. -/
def offZ (a b : Fin 3) (k : Fin 4) : Fin 3 → ℤ :=
  if k = 1 then Pi.single a 1 else if k = 2 then Pi.single b 1 else 0

/-- The direction of the link at the place `k` of a square of the plane of the directions
`a`, `b`. -/
def dirAt (a b : Fin 3) (k : Fin 4) : Fin 3 :=
  if k = 0 ∨ k = 2 then a else b

theorem offZ_zero_or_one :
    ∀ (a b : Fin 3) (k : Fin 4) (c : Fin 3), offZ a b k c = 0 ∨ offZ a b k c = 1 := by
  decide

set_option maxRecDepth 100000 in
/-- **The statement on integers.** For two planes `a < b` and `c < d` and two different places
`i`, `j` of the first: if the links at the places `k`, `l` of a square of the second plane have
the directions of the links at `i`, `j`, and the two differences of offsets agree, then the
planes are equal and the difference is zero. -/
theorem two_links_core :
    ∀ a b c d : Fin 3, a < b → c < d → ∀ i j k l : Fin 4, i ≠ j →
      dirAt c d k = dirAt a b i → dirAt c d l = dirAt a b j →
      (∀ e : Fin 3, offZ a b i e - offZ c d k e - (offZ a b j e - offZ c d l e) = 0) →
      (c = a ∧ d = b) ∧ ∀ e : Fin 3, offZ a b i e - offZ c d k e = 0 := by
  decide

end Integers

/-! ## Section 2. The links of a square by their offsets -/

section Sites

variable {M : Fin 3 → ℕ}

theorem shiftSite3D_apply (x : Site3D M) (a c : Fin 3) :
    shiftSite3D x a c = x c + (((Pi.single a (1 : ℤ) : Fin 3 → ℤ) c : ℤ) : ZMod (M c)) := by
  unfold shiftSite3D
  by_cases h : c = a
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- The link at the place `k` of a square, by the offset of its site and its direction. -/
theorem plaqLinks3D_eq_offZ (p : Plaquette3D M) (k : Fin 4) :
    plaqLinks3D p k =
      ((fun c ↦ p.1 c + ((offZ p.2.1.1 p.2.1.2 k c : ℤ) : ZMod (M c)) : Site3D M),
        dirAt p.2.1.1 p.2.1.2 k) := by
  have h0 : ∀ x : Site3D M, x = (fun c ↦ x c + (((0 : Fin 3 → ℤ) c : ℤ) : ZMod (M c))) :=
    fun x ↦ by
      funext c
      simp
  have h1 : ∀ (x : Site3D M) (a : Fin 3), shiftSite3D x a =
      (fun c ↦ x c + (((Pi.single a (1 : ℤ) : Fin 3 → ℤ) c : ℤ) : ZMod (M c))) :=
    fun x a ↦ funext fun c ↦ shiftSite3D_apply x a c
  fin_cases k
  · exact Prod.ext (h0 p.1) rfl
  · exact Prod.ext (h1 p.1 p.2.1.1) rfl
  · exact Prod.ext (h1 p.1 p.2.1.2) rfl
  · exact Prod.ext (h0 p.1) rfl

/-- **A square that holds two different links of a square `p` is `p`**, on a slice with every
side at least three. -/
theorem eq_of_two_common_links (hM : ∀ a, 3 ≤ M a) {p q : Plaquette3D M} {i j k l : Fin 4}
    (hij : i ≠ j) (h1 : plaqLinks3D q k = plaqLinks3D p i)
    (h2 : plaqLinks3D q l = plaqLinks3D p j) : q = p := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  obtain ⟨y, ⟨⟨c, d⟩, hcd⟩⟩ := q
  rw [plaqLinks3D_eq_offZ, plaqLinks3D_eq_offZ] at h1 h2
  obtain ⟨hs1, hd1⟩ := Prod.mk.inj h1
  obtain ⟨hs2, hd2⟩ := Prod.mk.inj h2
  have hz : ∀ e : Fin 3, offZ a b i e - offZ c d k e - (offZ a b j e - offZ c d l e) = 0 := by
    intro e
    have e1 := congrFun hs1 e
    have e2 := congrFun hs2 e
    have : NeZero (M e) := ⟨by have := hM e; omega⟩
    have hcast : (((offZ a b i e - offZ c d k e - (offZ a b j e - offZ c d l e) : ℤ)) :
        ZMod (M e)) = 0 := by
      push_cast
      linear_combination e2 - e1
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M e)).mp hcast
    have h3 : (3 : ℤ) ≤ (M e : ℤ) := by exact_mod_cast hM e
    have b1 := offZ_zero_or_one a b i e
    have b2 := offZ_zero_or_one c d k e
    have b3 := offZ_zero_or_one a b j e
    have b4 := offZ_zero_or_one c d l e
    have hb : |offZ a b i e - offZ c d k e - (offZ a b j e - offZ c d l e)| < (M e : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    exact Int.eq_zero_of_abs_lt_dvd hdvd hb
  obtain ⟨⟨rfl, rfl⟩, hoff⟩ := two_links_core a b c d hab hcd i j k l hij hd1 hd2 hz
  have hyx : y = x := by
    funext e
    have e1 := congrFun hs1 e
    have h4 : offZ c d i e = offZ c d k e := by linarith [hoff e]
    rw [h4] at e1
    exact add_right_cancel e1
  subst hyx
  rfl

/-- A square lies around each of its own links. -/
theorem mem_starSet_self [∀ a, NeZero (M a)] (p : Plaquette3D M) (i : Fin 4) :
    p ∈ starSet (plaqLinks3D p i) :=
  mem_starSet.mpr ⟨i, rfl⟩

/-- **A square other than `p` lies around at most one link of `p`.** -/
theorem not_mem_starSet_of_ne [∀ a, NeZero (M a)] (hM : ∀ a, 3 ≤ M a) {p q : Plaquette3D M}
    (hqp : q ≠ p) {i j : Fin 4} (hij : i ≠ j) (hq : q ∈ starSet (plaqLinks3D p i)) :
    q ∉ starSet (plaqLinks3D p j) := by
  intro hq'
  obtain ⟨k, hk⟩ := mem_starSet.mp hq
  obtain ⟨l, hl⟩ := mem_starSet.mp hq'
  exact hqp (eq_of_two_common_links hM hij hk hl)

end Sites

end

end Aperanton.TwoLinksOfASquare4D
