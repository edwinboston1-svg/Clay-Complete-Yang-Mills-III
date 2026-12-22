/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGaugeModel4D

/-!
# Four colours of the links of the slice, and links that share no square

## What it binds
`Site3D`, `Link3D`, `Plaquette3D`, `shiftSite3D` and `plaquetteHolonomy3D` of
`Aperanton.LatticeGaugeModel4D`: the links and the squares of the spatial slice whose weight is
the product over the squares of a function of `plaquetteHolonomy3D`.

## The statement it supplies
Lemma C of the first rung (`hand_20261210b/d2_1221/PROOF.md`): on a slice of even sides the
links have a colouring with four colours in which the four links of every square differ. Its
classes are the sets of links on which the weight of the slice is a product of one factor for
each link once the other links are given: `plaquetteHolonomy3D_update_two_of_mutuallyFree` says
that the holonomy of a square sees at most one link of such a set. The statement that this
line works toward is the hypothesis `hlt` of `su2_first_rung_of_three_totals` (root 1970).

## What it proves
* `plaqLinks3D`, `plaquetteHolonomy3D_eq_plaqLinks3D`: the four links of a square, in the order
  of its holonomy.
* `sitePar`, `bump`, `sitePar_shiftSite3D`: the parities of the coordinates of a site, and their
  change under a step.
* `colourOfParity`, `colourOfParity_proper`, `linkColour`,
  `linkColour_injective_on_plaquette`: the colouring by the four-group `ZMod 2 × ZMod 2`
  (an x-link at `(x, y, z)` gets `(y, z)`, a y-link `(x + z, 1 + z)`, a z-link
  `(1 + y, 1 + x + y)`), and the four links of every square have four different colours.
* `MutuallyFree`, `mutuallyFree_colour_class`, `exists_mutuallyFree_subset`,
  `exists_mutuallyFree_subset_slice`: a set of links of which no square holds two; every colour
  class is one; every finite set `S` of links holds such a set `T` with `|S| ≤ 4 |T|`.
* `plaquetteHolonomy3D_update_of_forall_ne`,
  `plaquetteHolonomy3D_update_two_of_mutuallyFree`: the holonomy of a square does not change
  when a link off the square is changed, and when two links of a mutually free set are changed
  it is the holonomy with one of the two changes alone.

## From which hypotheses
The sides of the slice are even (`∀ a, 2 ∣ M a`); the slices `fun _ ↦ 2 * N` of the library
are of this kind.

## The domain of the theorems
Every slice `M : Fin 3 → ℕ` of even sides; the statements on holonomies hold for every group.
-/

set_option autoImplicit false

namespace Aperanton.FourColouringOfTheLinksOfTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D

section

variable {M : Fin 3 → ℕ}

/-! ## Section 1. The four links of a square -/

/-- The four links of a square of the slice, in the order of `plaquetteHolonomy3D`. -/
def plaqLinks3D (p : Plaquette3D M) : Fin 4 → Link3D M :=
  ![(p.1, p.2.1.1), (shiftSite3D p.1 p.2.1.1, p.2.1.2),
    (shiftSite3D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

/-- The holonomy of a square is the product of its four links in the order of `plaqLinks3D`. -/
theorem plaquetteHolonomy3D_eq_plaqLinks3D {H : Type*} [Group H] (V : Link3D M → H)
    (p : Plaquette3D M) :
    plaquetteHolonomy3D V p =
      V (plaqLinks3D p 0) * V (plaqLinks3D p 1) * (V (plaqLinks3D p 2))⁻¹ *
        (V (plaqLinks3D p 3))⁻¹ := by
  simp [plaquetteHolonomy3D, plaqLinks3D]

/-! ## Section 2. Parities -/

/-- The parities of the coordinates of a site of a slice of even sides. -/
def sitePar (hM : ∀ a, 2 ∣ M a) (s : Site3D M) : Fin 3 → ZMod 2 :=
  fun a ↦ ZMod.castHom (hM a) (ZMod 2) (s a)

/-- One more in the direction `a`. -/
def bump (q : Fin 3 → ZMod 2) (a : Fin 3) : Fin 3 → ZMod 2 :=
  fun i ↦ q i + if i = a then 1 else 0

/-- A step in the direction `a` changes the parity of the coordinate `a` and no other. -/
theorem sitePar_shiftSite3D (hM : ∀ a, 2 ∣ M a) (s : Site3D M) (a : Fin 3) :
    sitePar hM (shiftSite3D s a) = bump (sitePar hM s) a := by
  funext i
  by_cases h : i = a
  · subst h
    change ZMod.castHom (hM i) (ZMod 2) (Function.update s i (s i + 1) i) =
      ZMod.castHom (hM i) (ZMod 2) (s i) + if i = i then 1 else 0
    rw [Function.update_self, map_add, map_one]
    simp
  · change ZMod.castHom (hM i) (ZMod 2) (Function.update s a (s a + 1) i) =
      ZMod.castHom (hM i) (ZMod 2) (s i) + if i = a then 1 else 0
    rw [Function.update_of_ne h]
    simp [h]

/-! ## Section 3. The colouring -/

/-- The colour of a link, from the parities of its site and its direction. -/
def colourOfParity (q : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 × ZMod 2 :=
  ![(q 1, q 2), (q 0 + q 2, 1 + q 2), (1 + q 1, 1 + q 0 + q 1)]

/-- The four links of a square with the directions `a < b` at a site of parities `(x, y, z)`
have four different colours. -/
theorem colourOfParity_proper_vec : ∀ (x y z : ZMod 2) (a b : Fin 3), a < b →
    Function.Injective (![colourOfParity ![x, y, z] a, colourOfParity (bump ![x, y, z] a) b,
      colourOfParity (bump ![x, y, z] b) a, colourOfParity ![x, y, z] b] :
        Fin 4 → ZMod 2 × ZMod 2) := by
  decide

/-- The same for a function of parities. -/
theorem colourOfParity_proper (q : Fin 3 → ZMod 2) (a b : Fin 3) (hab : a < b) :
    Function.Injective (![colourOfParity q a, colourOfParity (bump q a) b,
      colourOfParity (bump q b) a, colourOfParity q b] : Fin 4 → ZMod 2 × ZMod 2) := by
  have h := colourOfParity_proper_vec (q 0) (q 1) (q 2) a b hab
  have hq : (![q 0, q 1, q 2] : Fin 3 → ZMod 2) = q := by
    funext i
    fin_cases i <;> rfl
  rwa [hq] at h

/-- The colour of a link of a slice of even sides. -/
def linkColour (hM : ∀ a, 2 ∣ M a) (e : Link3D M) : ZMod 2 × ZMod 2 :=
  colourOfParity (sitePar hM e.1) e.2

/-- The four links of every square of a slice of even sides have four different colours. -/
theorem linkColour_injective_on_plaquette (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) :
    Function.Injective (fun i : Fin 4 ↦ linkColour hM (plaqLinks3D p i)) := by
  have h := colourOfParity_proper (sitePar hM p.1) p.2.1.1 p.2.1.2 p.2.2
  have heq : (fun i : Fin 4 ↦ linkColour hM (plaqLinks3D p i)) =
      ![colourOfParity (sitePar hM p.1) p.2.1.1,
        colourOfParity (bump (sitePar hM p.1) p.2.1.1) p.2.1.2,
        colourOfParity (bump (sitePar hM p.1) p.2.1.2) p.2.1.1,
        colourOfParity (sitePar hM p.1) p.2.1.2] := by
    funext i
    fin_cases i <;> simp [plaqLinks3D, linkColour, sitePar_shiftSite3D]
  rw [heq]
  exact h

/-! ## Section 4. Links of which no square holds two -/

/-- A set of links of which no square holds two. -/
def MutuallyFree (T : Finset (Link3D M)) : Prop :=
  ∀ p : Plaquette3D M, ∀ i j : Fin 4, plaqLinks3D p i ∈ T → plaqLinks3D p j ∈ T → i = j

/-- Every colour class of a set of links is mutually free. -/
theorem mutuallyFree_colour_class (hM : ∀ a, 2 ∣ M a) (S : Finset (Link3D M))
    (k : ZMod 2 × ZMod 2) : MutuallyFree (S.filter (fun e ↦ linkColour hM e = k)) := by
  intro p i j hi hj
  have h1 : linkColour hM (plaqLinks3D p i) = k := (Finset.mem_filter.mp hi).2
  have h2 : linkColour hM (plaqLinks3D p j) = k := (Finset.mem_filter.mp hj).2
  exact linkColour_injective_on_plaquette hM p (h1.trans h2.symm)

/-- Every finite set of links of a slice of even sides holds a mutually free set with at least
a quarter of its links. -/
theorem exists_mutuallyFree_subset (hM : ∀ a, 2 ∣ M a) (S : Finset (Link3D M)) :
    ∃ T ⊆ S, MutuallyFree T ∧ S.card ≤ 4 * T.card := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 2 × ZMod 2))
    (fun k ↦ (S.filter (fun e ↦ linkColour hM e = k)).card) Finset.univ_nonempty
  refine ⟨S.filter (fun e ↦ linkColour hM e = k₀), Finset.filter_subset _ _,
    mutuallyFree_colour_class hM S k₀, ?_⟩
  calc S.card = ∑ k : ZMod 2 × ZMod 2, (S.filter (fun e ↦ linkColour hM e = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun e _ ↦ Finset.mem_univ (linkColour hM e))
    _ ≤ ∑ _k : ZMod 2 × ZMod 2, (S.filter (fun e ↦ linkColour hM e = k₀)).card :=
        Finset.sum_le_sum (fun k _ ↦ hk₀ k (Finset.mem_univ k))
    _ = 4 * (S.filter (fun e ↦ linkColour hM e = k₀)).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]

/-- The same on the slices `fun _ ↦ 2 * N` of the library. -/
theorem exists_mutuallyFree_subset_slice (N : ℕ)
    (S : Finset (Link3D (fun _ : Fin 3 ↦ 2 * N))) :
    ∃ T ⊆ S, MutuallyFree T ∧ S.card ≤ 4 * T.card :=
  exists_mutuallyFree_subset (fun _ ↦ dvd_mul_right 2 N) S

/-! ## Section 5. The holonomy of a square sees at most one link of a mutually free set -/

/-- The holonomy of a square does not change when a link off the square is changed. -/
theorem plaquetteHolonomy3D_update_of_forall_ne {H : Type*} [Group H] (V : Link3D M → H)
    (p : Plaquette3D M) (e : Link3D M) (g : H) (he : ∀ i, plaqLinks3D p i ≠ e) :
    plaquetteHolonomy3D (Function.update V e g) p = plaquetteHolonomy3D V p := by
  simp only [plaquetteHolonomy3D_eq_plaqLinks3D]
  rw [Function.update_of_ne (he 0), Function.update_of_ne (he 1),
    Function.update_of_ne (he 2), Function.update_of_ne (he 3)]

/-- When two links of a mutually free set are changed, the holonomy of a square is its
holonomy with one of the two changes alone. -/
theorem plaquetteHolonomy3D_update_two_of_mutuallyFree {H : Type*} [Group H]
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {e₁ e₂ : Link3D M} (h₁ : e₁ ∈ T)
    (h₂ : e₂ ∈ T) (hne : e₁ ≠ e₂) (V : Link3D M → H) (g₁ g₂ : H) (p : Plaquette3D M) :
    plaquetteHolonomy3D (Function.update (Function.update V e₁ g₁) e₂ g₂) p =
        plaquetteHolonomy3D (Function.update V e₁ g₁) p ∨
      plaquetteHolonomy3D (Function.update (Function.update V e₁ g₁) e₂ g₂) p =
        plaquetteHolonomy3D (Function.update V e₂ g₂) p := by
  by_cases h : ∀ i, plaqLinks3D p i ≠ e₂
  · exact Or.inl (plaquetteHolonomy3D_update_of_forall_ne _ p e₂ g₂ h)
  · right
    obtain ⟨j, hj'⟩ := not_forall.mp h
    have hj : plaqLinks3D p j = e₂ := not_not.mp hj'
    have h1 : ∀ i, plaqLinks3D p i ≠ e₁ := by
      intro i hi
      have hij : i = j := hT p i j (by rw [hi]; exact h₁) (by rw [hj]; exact h₂)
      exact hne (by rw [← hi, hij, hj])
    rw [Function.update_comm hne g₁ g₂ V]
    exact plaquetteHolonomy3D_update_of_forall_ne _ p e₁ g₁ h1

end

end Aperanton.FourColouringOfTheLinksOfTheSlice4D
