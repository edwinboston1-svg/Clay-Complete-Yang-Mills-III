/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ProductFormOfTheSliceWeightOnMutuallyFreeLinksAndTheMeanOverOneLink4D

/-!
# Four colours of the links of the even torus in four dimensions, and the mean over one link
# under a plaquette weight

Namespace
`Aperanton.FourColouringOfTheLinksOfTheEvenTorusAndTheMeanOverOneLinkUnderASquareWeight4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

`Site4D`, `Link4D`, `Plaquette4D`, `shiftSite4D`, `plaquetteHolonomy4D`, `wilsonBoltzmann4D`
and `linkHaar4D` of `Aperanton.LatticeGaugeModel4D`: the links and the squares of the torus in
four dimensions, Wilson's weight on it and the product of the Haar measures of the links.

## What it holds

Roots 1972 and 1978 hold these statements on the slice of three dimensions. This module holds
them on the torus of four dimensions.

1. THE FOUR COLOURS (`colour4`, `colour4_proper_vec`, `linkColour4`,
   `linkColour4_injective_on_plaquette`, `linkColour4_bijective_on_plaquette`,
   `existsUnique_link_of_colour`). On a torus of four even sides the links have a colouring
   by the four-group `ZMod 2 × ZMod 2`, linear in the parities `(x₀, x₁, x₂, x₃)` of the site:
   a link of the direction 0 gets `(x₁ + x₃, x₂ + x₃)`, of the direction 1
   `(x₀ + x₂, 1 + x₂ + x₃)`, of the direction 2 `(1 + x₁ + x₃, 1 + x₀ + x₁)`, of the direction 3
   `(1 + x₀ + x₂, x₀ + x₁)`. The four links of every square have four different colours: every
   square holds exactly one link of each colour.
2. MUTUALLY FREE LINKS (`MutuallyFree4`, `mutuallyFree4_colour_class`,
   `exists_mutuallyFree4_subset`, `mutuallyFree4_singleton`,
   `plaquetteHolonomy4D_update_of_forall_ne`, `plaquetteHolonomy4D_update_two_of_mutuallyFree4`).
   A set of links of which no square holds two; every colour class is one; every finite set `S`
   of links holds such a set `T` with `|S| ≤ 4 |T|`; one link is one; the holonomy of a square
   sees at most one link of such a set.
3. THE PRODUCT FORM (`plaqW4`, `starW4`, `restW4`, `plaqW4_eq_restW4_mul_prod_starW4`,
   `starW4_update_of_ne`, `restW4_update_of_mem`, `plaqW4_update_eq`,
   `wilsonBoltzmann4D_eq_plaqW4`). For a weight `w` of a square, the product of the weights of
   all the squares is, for a mutually free `T`, the product over the squares that hold no link
   of `T` times one factor for each link of `T`, and the factor of a link does not see the
   other links of `T`. Wilson's weight is the product of the weights `exp (β s)` of the squares.
4. THE MEAN OVER ONE LINK (`integral_link_resample4`, `linkTotal4`, `condLink4`,
   `integral_condLink4`, `condLink4_update_of_ne`, and the linearity `condLink4_indep_mul`,
   `condLink4_add`, `condLink4_sum`, `condLink4_of_indep`). For continuous `X` and `Φ`, with `Φ`
   free of the link `e`: the integral of `X Φ` against the product of the weights of the squares
   is the integral of `condLink4 X Φ`, the mean of `X` over the link `e`, the other links
   given. The mean over a link of a mutually free set does not see the other links of the set
   when `X` does not.

## From which hypotheses

The four sides of the torus are even for the colouring and for the statements that use it;
the weight of a square is continuous and positive; `X` and `Φ` are continuous.

## The domain of the theorems

Every compact group with a second countable Hausdorff topology, every torus of four even
sides; the statements on holonomies hold for every group.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.FourColouringOfTheLinksOfTheEvenTorusAndTheMeanOverOneLinkUnderASquareWeight4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (measurable_update_prod map_update_prod)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (continuous_integral_compact_complex)

noncomputable section

/-! ## Section 1. The four links of a square, the parities and the colouring -/

section Colouring

variable {N : Fin 4 → ℕ}

/-- The four links of a square of the torus, in the order of `plaquetteHolonomy4D`. -/
def plaqLinks4D (p : Plaquette4D N) : Fin 4 → Link4D N :=
  ![(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

/-- The holonomy of a square is the product of its four links in the order of `plaqLinks4D`. -/
theorem plaquetteHolonomy4D_eq_plaqLinks4D {H : Type*} [Group H] (V : Link4D N → H)
    (p : Plaquette4D N) :
    plaquetteHolonomy4D V p =
      V (plaqLinks4D p 0) * V (plaqLinks4D p 1) * (V (plaqLinks4D p 2))⁻¹ *
        (V (plaqLinks4D p 3))⁻¹ := by
  simp [plaquetteHolonomy4D, plaqLinks4D]

/-- The parities of the coordinates of a site of a torus of even sides. -/
def sitePar4 (hN : ∀ a, 2 ∣ N a) (s : Site4D N) : Fin 4 → ZMod 2 :=
  fun a ↦ ZMod.castHom (hN a) (ZMod 2) (s a)

/-- One more in the direction `a`. -/
def bump4 (q : Fin 4 → ZMod 2) (a : Fin 4) : Fin 4 → ZMod 2 :=
  fun i ↦ q i + if i = a then 1 else 0

/-- A step in the direction `a` changes the parity of the coordinate `a` and no other. -/
theorem sitePar4_shiftSite4D (hN : ∀ a, 2 ∣ N a) (s : Site4D N) (a : Fin 4) :
    sitePar4 hN (shiftSite4D s a) = bump4 (sitePar4 hN s) a := by
  funext i
  by_cases h : i = a
  · subst h
    change ZMod.castHom (hN i) (ZMod 2) (Function.update s i (s i + 1) i) =
      ZMod.castHom (hN i) (ZMod 2) (s i) + if i = i then 1 else 0
    rw [Function.update_self, map_add, map_one]
    simp
  · change ZMod.castHom (hN i) (ZMod 2) (Function.update s a (s a + 1) i) =
      ZMod.castHom (hN i) (ZMod 2) (s i) + if i = a then 1 else 0
    rw [Function.update_of_ne h]
    simp [h]

/-- The colour of a link, from the parities of its site and its direction. -/
def colour4 (q : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 × ZMod 2 :=
  ![(q 1 + q 3, q 2 + q 3), (q 0 + q 2, 1 + q 2 + q 3), (1 + q 1 + q 3, 1 + q 0 + q 1),
    (1 + q 0 + q 2, q 0 + q 1)]

/-- The four links of a square with the directions `a < b` at a site of parities
`(x, y, z, t)` have four different colours. -/
theorem colour4_proper_vec : ∀ (x y z t : ZMod 2) (a b : Fin 4), a < b →
    Function.Injective (![colour4 ![x, y, z, t] a, colour4 (bump4 ![x, y, z, t] a) b,
      colour4 (bump4 ![x, y, z, t] b) a, colour4 ![x, y, z, t] b] :
        Fin 4 → ZMod 2 × ZMod 2) := by
  decide +kernel

/-- The same for a function of parities. -/
theorem colour4_proper (q : Fin 4 → ZMod 2) (a b : Fin 4) (hab : a < b) :
    Function.Injective (![colour4 q a, colour4 (bump4 q a) b,
      colour4 (bump4 q b) a, colour4 q b] : Fin 4 → ZMod 2 × ZMod 2) := by
  have h := colour4_proper_vec (q 0) (q 1) (q 2) (q 3) a b hab
  have hq : (![q 0, q 1, q 2, q 3] : Fin 4 → ZMod 2) = q := by
    funext i
    fin_cases i <;> rfl
  rwa [hq] at h

/-- The colour of a link of a torus of even sides. -/
def linkColour4 (hN : ∀ a, 2 ∣ N a) (e : Link4D N) : ZMod 2 × ZMod 2 :=
  colour4 (sitePar4 hN e.1) e.2

/-- The four links of every square of a torus of even sides have four different colours. -/
theorem linkColour4_injective_on_plaquette (hN : ∀ a, 2 ∣ N a) (p : Plaquette4D N) :
    Function.Injective (fun i : Fin 4 ↦ linkColour4 hN (plaqLinks4D p i)) := by
  have h := colour4_proper (sitePar4 hN p.1) p.2.1.1 p.2.1.2 p.2.2
  have heq : (fun i : Fin 4 ↦ linkColour4 hN (plaqLinks4D p i)) =
      ![colour4 (sitePar4 hN p.1) p.2.1.1,
        colour4 (bump4 (sitePar4 hN p.1) p.2.1.1) p.2.1.2,
        colour4 (bump4 (sitePar4 hN p.1) p.2.1.2) p.2.1.1,
        colour4 (sitePar4 hN p.1) p.2.1.2] := by
    funext i
    fin_cases i <;> simp [plaqLinks4D, linkColour4, sitePar4_shiftSite4D]
  rw [heq]
  exact h

/-- Every square of a torus of even sides holds every colour. -/
theorem linkColour4_bijective_on_plaquette (hN : ∀ a, 2 ∣ N a) (p : Plaquette4D N) :
    Function.Bijective (fun i : Fin 4 ↦ linkColour4 hN (plaqLinks4D p i)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨linkColour4_injective_on_plaquette hN p, by simp⟩

/-- Every square of a torus of even sides holds exactly one link of each colour. -/
theorem existsUnique_link_of_colour (hN : ∀ a, 2 ∣ N a) (p : Plaquette4D N)
    (k : ZMod 2 × ZMod 2) : ∃! i : Fin 4, linkColour4 hN (plaqLinks4D p i) = k :=
  (linkColour4_bijective_on_plaquette hN p).existsUnique k

/-! ## Section 2. Links of which no square holds two -/

/-- A set of links of which no square holds two. -/
def MutuallyFree4 (T : Finset (Link4D N)) : Prop :=
  ∀ p : Plaquette4D N, ∀ i j : Fin 4, plaqLinks4D p i ∈ T → plaqLinks4D p j ∈ T → i = j

/-- A subset of a mutually free set is mutually free. -/
theorem MutuallyFree4.mono {T S : Finset (Link4D N)} (hT : MutuallyFree4 T) (hS : S ⊆ T) :
    MutuallyFree4 S :=
  fun p i j hi hj ↦ hT p i j (hS hi) (hS hj)

/-- Every colour class of a set of links is mutually free. -/
theorem mutuallyFree4_colour_class (hN : ∀ a, 2 ∣ N a) (S : Finset (Link4D N))
    (k : ZMod 2 × ZMod 2) : MutuallyFree4 (S.filter (fun e ↦ linkColour4 hN e = k)) := by
  intro p i j hi hj
  have h1 : linkColour4 hN (plaqLinks4D p i) = k := (Finset.mem_filter.mp hi).2
  have h2 : linkColour4 hN (plaqLinks4D p j) = k := (Finset.mem_filter.mp hj).2
  exact linkColour4_injective_on_plaquette hN p (h1.trans h2.symm)

/-- Every finite set of links of a torus of even sides holds a mutually free set with at least
a quarter of its links. -/
theorem exists_mutuallyFree4_subset (hN : ∀ a, 2 ∣ N a) (S : Finset (Link4D N)) :
    ∃ T ⊆ S, MutuallyFree4 T ∧ S.card ≤ 4 * T.card := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 2 × ZMod 2))
    (fun k ↦ (S.filter (fun e ↦ linkColour4 hN e = k)).card) Finset.univ_nonempty
  refine ⟨S.filter (fun e ↦ linkColour4 hN e = k₀), Finset.filter_subset _ _,
    mutuallyFree4_colour_class hN S k₀, ?_⟩
  calc S.card = ∑ k : ZMod 2 × ZMod 2, (S.filter (fun e ↦ linkColour4 hN e = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun e _ ↦ Finset.mem_univ (linkColour4 hN e))
    _ ≤ ∑ _k : ZMod 2 × ZMod 2, (S.filter (fun e ↦ linkColour4 hN e = k₀)).card :=
        Finset.sum_le_sum (fun k _ ↦ hk₀ k (Finset.mem_univ k))
    _ = 4 * (S.filter (fun e ↦ linkColour4 hN e = k₀)).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]

/-- On a torus of even sides one link is a mutually free set. -/
theorem mutuallyFree4_singleton (hN : ∀ a, 2 ∣ N a) (e : Link4D N) :
    MutuallyFree4 ({e} : Finset (Link4D N)) := by
  intro p i j hi hj
  have h1 : plaqLinks4D p i = e := Finset.mem_singleton.mp hi
  have h2 : plaqLinks4D p j = e := Finset.mem_singleton.mp hj
  exact linkColour4_injective_on_plaquette hN p
    (show linkColour4 hN (plaqLinks4D p i) = linkColour4 hN (plaqLinks4D p j) by rw [h1, h2])

/-- The holonomy of a square does not change when a link off the square is changed. -/
theorem plaquetteHolonomy4D_update_of_forall_ne {H : Type*} [Group H] (V : Link4D N → H)
    (p : Plaquette4D N) (e : Link4D N) (g : H) (he : ∀ i, plaqLinks4D p i ≠ e) :
    plaquetteHolonomy4D (Function.update V e g) p = plaquetteHolonomy4D V p := by
  simp only [plaquetteHolonomy4D_eq_plaqLinks4D]
  rw [Function.update_of_ne (he 0), Function.update_of_ne (he 1),
    Function.update_of_ne (he 2), Function.update_of_ne (he 3)]

/-- When two links of a mutually free set are changed, the holonomy of a square is its
holonomy with one of the two changes alone. -/
theorem plaquetteHolonomy4D_update_two_of_mutuallyFree4 {H : Type*} [Group H]
    {T : Finset (Link4D N)} (hT : MutuallyFree4 T) {e₁ e₂ : Link4D N} (h₁ : e₁ ∈ T)
    (h₂ : e₂ ∈ T) (hne : e₁ ≠ e₂) (V : Link4D N → H) (g₁ g₂ : H) (p : Plaquette4D N) :
    plaquetteHolonomy4D (Function.update (Function.update V e₁ g₁) e₂ g₂) p =
        plaquetteHolonomy4D (Function.update V e₁ g₁) p ∨
      plaquetteHolonomy4D (Function.update (Function.update V e₁ g₁) e₂ g₂) p =
        plaquetteHolonomy4D (Function.update V e₂ g₂) p := by
  by_cases h : ∀ i, plaqLinks4D p i ≠ e₂
  · exact Or.inl (plaquetteHolonomy4D_update_of_forall_ne _ p e₂ g₂ h)
  · right
    obtain ⟨j, hj'⟩ := not_forall.mp h
    have hj : plaqLinks4D p j = e₂ := not_not.mp hj'
    have h1 : ∀ i, plaqLinks4D p i ≠ e₁ := by
      intro i hi
      have hij : i = j := hT p i j (by rw [hi]; exact h₁) (by rw [hj]; exact h₂)
      exact hne (by rw [← hi, hij, hj])
    rw [Function.update_comm hne g₁ g₂ V]
    exact plaquetteHolonomy4D_update_of_forall_ne _ p e₁ g₁ h1

end Colouring

/-! ## Section 3. The squares around a link -/

section Sets

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)]

open Classical in
/-- The squares that hold the link `e`. -/
def starSet4 (e : Link4D N) : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ ∃ i, plaqLinks4D p i = e

open Classical in
/-- The squares that hold no link of `T`. -/
def restSet4 (T : Finset (Link4D N)) : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ ∀ i, plaqLinks4D p i ∉ T

theorem mem_starSet4 {p : Plaquette4D N} {e : Link4D N} :
    p ∈ starSet4 e ↔ ∃ i, plaqLinks4D p i = e := by
  unfold starSet4
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

theorem mem_restSet4 {p : Plaquette4D N} {T : Finset (Link4D N)} :
    p ∈ restSet4 T ↔ ∀ i, plaqLinks4D p i ∉ T := by
  unfold restSet4
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

/-- The squares around two different links of a mutually free set are disjoint. -/
theorem starSet4_pairwiseDisjoint {T : Finset (Link4D N)} (hT : MutuallyFree4 T) :
    (T : Set (Link4D N)).PairwiseDisjoint (fun e ↦ starSet4 e) := by
  intro e he e' he' hne
  change Disjoint (starSet4 e) (starSet4 e')
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨i, hi⟩ := mem_starSet4.mp hp
  obtain ⟨j, hj⟩ := mem_starSet4.mp hp'
  have hij : i = j := hT p i j (by rw [hi]; exact Finset.mem_coe.mp he)
    (by rw [hj]; exact Finset.mem_coe.mp he')
  exact hne (by rw [← hi, hij, hj])

/-- **The split of a product over the squares.** For a mutually free `T`, every square holds
no link of `T` or lies around exactly one link of `T`. -/
theorem prod_eq_rest_mul_stars4 {β : Type*} [CommMonoid β] (F : Plaquette4D N → β)
    {T : Finset (Link4D N)} (hT : MutuallyFree4 T) :
    ∏ p, F p = (∏ p ∈ restSet4 T, F p) * ∏ e ∈ T, ∏ p ∈ starSet4 e, F p := by
  classical
  have hbu := Finset.prod_biUnion (f := F) (starSet4_pairwiseDisjoint hT)
  have hcompl : T.biUnion (fun e ↦ starSet4 e) = (restSet4 T)ᶜ := by
    ext p
    simp only [Finset.mem_biUnion, mem_starSet4, Finset.mem_compl, mem_restSet4, not_forall,
      not_not]
    constructor
    · rintro ⟨e, he, i, hi⟩
      exact ⟨i, by rw [hi]; exact he⟩
    · rintro ⟨i, hi⟩
      exact ⟨plaqLinks4D p i, hi, i, rfl⟩
  rw [← hbu, hcompl]
  exact (Finset.prod_mul_prod_compl (restSet4 T) F).symm

end Sets

/-! ## Section 4. The product form of the weight -/

section Weights

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)] {H : Type*} [Group H]

/-- The product of the weights of all the squares. -/
def plaqW4 (w : H → ℝ) (V : Link4D N → H) : ℝ :=
  ∏ p : Plaquette4D N, w (plaquetteHolonomy4D V p)

/-- The weight of a link: the product of the weights of the squares that hold it. -/
def starW4 (w : H → ℝ) (V : Link4D N → H) (e : Link4D N) : ℝ :=
  ∏ p ∈ starSet4 e, w (plaquetteHolonomy4D V p)

/-- The product of the weights of the squares that hold no link of `T`. -/
def restW4 (w : H → ℝ) (T : Finset (Link4D N)) (V : Link4D N → H) : ℝ :=
  ∏ p ∈ restSet4 T, w (plaquetteHolonomy4D V p)

/-- Wilson's weight is the product of the weights `exp (β s)` of the squares. -/
theorem wilsonBoltzmann4D_eq_plaqW4 (s : H → ℝ) (β : ℝ) (V : Link4D N → H) :
    wilsonBoltzmann4D s β V = plaqW4 (fun g ↦ Real.exp (β * s g)) V := by
  unfold wilsonBoltzmann4D wilsonAction4D plaqW4
  rw [Finset.mul_sum, Real.exp_sum]

/-- The weight of a link of a mutually free set does not see the other links of the set. -/
theorem starW4_update_of_ne (w : H → ℝ) {T : Finset (Link4D N)} (hT : MutuallyFree4 T)
    {e e' : Link4D N} (he : e ∈ T) (he' : e' ∈ T) (hne : e' ≠ e) (V : Link4D N → H) (g : H) :
    starW4 w (Function.update V e' g) e = starW4 w V e := by
  unfold starW4
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨i, hi⟩ := mem_starSet4.mp hp
  have hno : ∀ j, plaqLinks4D p j ≠ e' := fun j hj ↦ hne (by
    have hij : j = i := hT p j i (by rw [hj]; exact he') (by rw [hi]; exact he)
    rw [← hj, hij, hi])
  rw [plaquetteHolonomy4D_update_of_forall_ne V p e' g hno]

/-- The product over the squares that hold no link of `T` does not see the links of `T`. -/
theorem restW4_update_of_mem (w : H → ℝ) {T : Finset (Link4D N)} {e' : Link4D N}
    (he' : e' ∈ T) (V : Link4D N → H) (g : H) :
    restW4 w T (Function.update V e' g) = restW4 w T V := by
  unfold restW4
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hno : ∀ j, plaqLinks4D p j ≠ e' := fun j hj ↦
    (mem_restSet4.mp hp) j (by rw [hj]; exact he')
  rw [plaquetteHolonomy4D_update_of_forall_ne V p e' g hno]

/-- **The product form of the weight on a mutually free set.** -/
theorem plaqW4_eq_restW4_mul_prod_starW4 (w : H → ℝ) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) (V : Link4D N → H) :
    plaqW4 w V = restW4 w T V * ∏ e ∈ T, starW4 w V e := by
  unfold plaqW4 restW4 starW4
  exact prod_eq_rest_mul_stars4 (fun p ↦ w (plaquetteHolonomy4D V p)) hT

/-- The product of the weights of the squares as a function of one link. -/
theorem plaqW4_update_eq (hN : ∀ a, 2 ∣ N a) (w : H → ℝ) (e : Link4D N)
    (V : Link4D N → H) (x : H) :
    plaqW4 w (Function.update V e x) = restW4 w {e} V * starW4 w (Function.update V e x) e := by
  rw [plaqW4_eq_restW4_mul_prod_starW4 w (mutuallyFree4_singleton hN e), Finset.prod_singleton,
    restW4_update_of_mem w (Finset.mem_singleton_self e)]

end Weights

/-! ## Section 5. The mean over one link, the other links given -/

section Measure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (N a)] in
/-- A link is replaced by a value: a continuous map of the field and the value. -/
theorem continuous_update_pair4 (e : Link4D N) :
    Continuous fun q : (Link4D N → G) × G ↦ Function.update q.1 e q.2 :=
  continuous_fst.update e continuous_snd

omit [T2Space G] in
/-- **One link of the torus is integrated first.** -/
theorem integral_link_resample4 (e : Link4D N) {F : (Link4D N → G) → ℂ} (hF : Continuous F) :
    ∫ V, F V ∂(linkHaar4D G N) =
      ∫ V, ∫ x, F (Function.update V e x) ∂(probHaar G) ∂(linkHaar4D G N) := by
  unfold linkHaar4D
  have hmeas := measurable_update_prod (ι := Link4D N) (E := G) e
  have hmap := map_update_prod (ι := Link4D N) (probHaar G) e
  have hcont : Continuous fun q : (Link4D N → G) × G ↦ F (Function.update q.1 e q.2) :=
    hF.comp (continuous_update_pair4 G e)
  have hint : Integrable (fun q : (Link4D N → G) × G ↦ F (Function.update q.1 e q.2))
      ((Measure.pi fun _ : Link4D N ↦ probHaar G).prod (probHaar G)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ V, F V ∂(Measure.pi fun _ : Link4D N ↦ probHaar G)
      = ∫ V, F V ∂(Measure.map (fun q : (Link4D N → G) × G ↦ Function.update q.1 e q.2)
          ((Measure.pi fun _ : Link4D N ↦ probHaar G).prod (probHaar G))) := by rw [hmap]
    _ = ∫ q, F (Function.update q.1 e q.2)
          ∂((Measure.pi fun _ : Link4D N ↦ probHaar G).prod (probHaar G)) :=
        integral_map hmeas.aemeasurable hF.aestronglyMeasurable
    _ = ∫ V, ∫ x, F (Function.update V e x) ∂(probHaar G)
          ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) :=
        integral_prod _ hint

/-- The total of the weight of the link `e` over its values, the other links given. -/
def linkTotal4 (w : G → ℝ) (e : Link4D N) (V : Link4D N → G) : ℝ :=
  ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G)

/-- The mean of `X` over the link `e`, the other links given. -/
def condLink4 (w : G → ℝ) (e : Link4D N) (X : (Link4D N → G) → ℂ)
    (V : Link4D N → G) : ℂ :=
  (∫ x, X (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ)
      ∂(probHaar G)) / ((linkTotal4 G w e V : ℝ) : ℂ)

omit [T2Space G] [SecondCountableTopology G] in
theorem linkTotal4_update_self (w : G → ℝ) (e : Link4D N) (V : Link4D N → G) (g : G) :
    linkTotal4 G w e (Function.update V e g) = linkTotal4 G w e V := by
  unfold linkTotal4
  simp only [Function.update_idem]

omit [T2Space G] [SecondCountableTopology G] in
theorem condLink4_update_self (w : G → ℝ) (e : Link4D N) (X : (Link4D N → G) → ℂ)
    (V : Link4D N → G) (g : G) :
    condLink4 G w e X (Function.update V e g) = condLink4 G w e X V := by
  unfold condLink4
  rw [linkTotal4_update_self]
  simp only [Function.update_idem]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_plaqW4 {w : G → ℝ} (hw : Continuous w) :
    Continuous fun V : Link4D N → G ↦ plaqW4 w V := by
  unfold plaqW4
  exact continuous_finsetProd _ fun p _ ↦ hw.comp (continuous_plaquetteHolonomy4D G p)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_starW4 {w : G → ℝ} (hw : Continuous w) (e : Link4D N) :
    Continuous fun V : Link4D N → G ↦ starW4 w V e := by
  unfold starW4
  exact continuous_finsetProd _ fun p _ ↦ hw.comp (continuous_plaquetteHolonomy4D G p)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_starW4_update {w : G → ℝ} (hw : Continuous w) (e : Link4D N) :
    Continuous fun q : (Link4D N → G) × G ↦ starW4 w (Function.update q.1 e q.2) e :=
  (continuous_starW4 G hw e).comp (continuous_update_pair4 G e)

omit [T2Space G] [SecondCountableTopology G] in
theorem linkTotal4_pos {w : G → ℝ} (hw : Continuous w) (hpos : ∀ g, 0 < w g) (e : Link4D N)
    (V : Link4D N → G) : 0 < linkTotal4 G w e V := by
  unfold linkTotal4
  have hc : Continuous fun x : G ↦ starW4 w (Function.update V e x) e :=
    (continuous_starW4_update G hw e).comp (continuous_const.prodMk continuous_id)
  have hp : ∀ x : G, 0 < starW4 w (Function.update V e x) e := fun x ↦
    Finset.prod_pos fun p _ ↦ hpos _
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  have hsupp : Function.support (fun x : G ↦ starW4 w (Function.update V e x) e) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hp x).ne'
  rw [hsupp, measure_univ]
  exact one_pos

theorem continuous_linkTotal4 {w : G → ℝ} (hw : Continuous w) (e : Link4D N) :
    Continuous fun V : Link4D N → G ↦ linkTotal4 G w e V :=
  continuous_integral_compact (probHaar G)
    (fun (V : Link4D N → G) (x : G) ↦ starW4 w (Function.update V e x) e)
    (continuous_starW4_update G hw e)

theorem continuous_condLink4 {w : G → ℝ} (hw : Continuous w) (hpos : ∀ g, 0 < w g)
    (e : Link4D N) {X : (Link4D N → G) → ℂ} (hX : Continuous X) :
    Continuous fun V : Link4D N → G ↦ condLink4 G w e X V := by
  unfold condLink4
  refine Continuous.div ?_ (Complex.continuous_ofReal.comp (continuous_linkTotal4 G hw e))
    fun V ↦ Complex.ofReal_ne_zero.mpr (linkTotal4_pos G hw hpos e V).ne'
  exact continuous_integral_compact_complex (probHaar G)
    (fun (V : Link4D N → G) (x : G) ↦
      X (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ))
    ((hX.comp (continuous_update_pair4 G e)).mul
      (Complex.continuous_ofReal.comp (continuous_starW4_update G hw e)))

omit [T2Space G] [SecondCountableTopology G] in
/-- A factor that does not depend on the link leaves the mean. -/
theorem condLink4_indep_mul (w : G → ℝ) (e : Link4D N) {c : (Link4D N → G) → ℂ}
    (hc : ∀ V x, c (Function.update V e x) = c V) (Y : (Link4D N → G) → ℂ)
    (V : Link4D N → G) :
    condLink4 G w e (fun V ↦ c V * Y V) V = c V * condLink4 G w e Y V := by
  unfold condLink4
  simp only [hc, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of a sum of two continuous functions. -/
theorem condLink4_add {w : G → ℝ} (hw : Continuous w) (e : Link4D N)
    {X Y : (Link4D N → G) → ℂ} (hX : Continuous X) (hY : Continuous Y) (V : Link4D N → G) :
    condLink4 G w e (fun V ↦ X V + Y V) V = condLink4 G w e X V + condLink4 G w e Y V := by
  unfold condLink4
  have hs : Continuous fun x : G ↦ ((starW4 w (Function.update V e x) e : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_starW4_update G hw e).comp (continuous_const.prodMk continuous_id))
  have hu : Continuous fun x : G ↦ Function.update V e x :=
    (continuous_update_pair4 G e).comp (continuous_const.prodMk continuous_id)
  have h1 : Integrable (fun x : G ↦
      X (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ))
      (probHaar G) :=
    ((hX.comp hu).mul hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : G ↦
      Y (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ))
      (probHaar G) :=
    ((hY.comp hu).mul hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [add_mul]
  rw [integral_add h1 h2, add_div]

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of a finite sum of continuous functions. -/
theorem condLink4_sum {w : G → ℝ} (hw : Continuous w) (e : Link4D N)
    {ι : Type*} (s : Finset ι) {X : ι → (Link4D N → G) → ℂ} (hX : ∀ i, Continuous (X i))
    (V : Link4D N → G) :
    condLink4 G w e (fun V ↦ ∑ i ∈ s, X i V) V = ∑ i ∈ s, condLink4 G w e (X i) V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold condLink4
      simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [condLink4_add G hw e (hX a) (continuous_finsetSum _ fun i _ ↦ hX i), ih]

omit [T2Space G] [SecondCountableTopology G] in
/-- A function that does not depend on the link is its own mean. -/
theorem condLink4_of_indep {w : G → ℝ} (hw : Continuous w) (hpos : ∀ g, 0 < w g)
    (e : Link4D N) {c : (Link4D N → G) → ℂ}
    (hc : ∀ V x, c (Function.update V e x) = c V) (V : Link4D N → G) :
    condLink4 G w e c V = c V := by
  have hz : ((linkTotal4 G w e V : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (linkTotal4_pos G hw hpos e V).ne'
  unfold condLink4
  simp only [hc]
  rw [integral_const_mul, integral_complex_ofReal]
  change c V * ((linkTotal4 G w e V : ℝ) : ℂ) / ((linkTotal4 G w e V : ℝ) : ℂ) = c V
  rw [mul_div_assoc, div_self hz, mul_one]

omit [T2Space G] in
/-- The integral against the weight of the torus with one link integrated first. -/
theorem integral_mul_plaqW4_eq (hN : ∀ a, 2 ∣ N a) {w : G → ℝ} (hw : Continuous w)
    (e : Link4D N) {Y Φ : (Link4D N → G) → ℂ}
    (hY : Continuous Y) (hΦc : Continuous Φ) (hΦ : ∀ V x, Φ (Function.update V e x) = Φ V) :
    ∫ V, Y V * Φ V * ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) =
      ∫ V, (∫ x, Y (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ)
          ∂(probHaar G)) * Φ V * ((restW4 w {e} V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
  have hH : Continuous fun V : Link4D N → G ↦ Y V * Φ V * ((plaqW4 w V : ℝ) : ℂ) :=
    (hY.mul hΦc).mul (Complex.continuous_ofReal.comp (continuous_plaqW4 G hw))
  rw [integral_link_resample4 G e hH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change ∫ x, Y (Function.update V e x) * Φ (Function.update V e x) *
      ((plaqW4 w (Function.update V e x) : ℝ) : ℂ) ∂(probHaar G) = _
  simp only [hΦ, plaqW4_update_eq hN w e V, Complex.ofReal_mul]
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- **The mean over one link under the weight of the torus.** For continuous `X` and `Φ`, with
`Φ` free of the link `e`: the integral of `X Φ` against the product of the weights of the
squares is the integral of `condLink4 X Φ`. -/
theorem integral_condLink4 (hN : ∀ a, 2 ∣ N a) {w : G → ℝ} (hw : Continuous w)
    (hpos : ∀ g, 0 < w g) (e : Link4D N)
    {X Φ : (Link4D N → G) → ℂ} (hX : Continuous X) (hΦc : Continuous Φ)
    (hΦ : ∀ V x, Φ (Function.update V e x) = Φ V) :
    ∫ V, X V * Φ V * ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) =
      ∫ V, condLink4 G w e X V * Φ V * ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
  rw [integral_mul_plaqW4_eq G hN hw e hX hΦc hΦ,
    integral_mul_plaqW4_eq G hN hw e (continuous_condLink4 G hw hpos e hX) hΦc hΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have hz : ((linkTotal4 G w e V : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (linkTotal4_pos G hw hpos e V).ne'
  have hin : ∫ x, condLink4 G w e X (Function.update V e x) *
      ((starW4 w (Function.update V e x) e : ℝ) : ℂ) ∂(probHaar G) =
      ∫ x, X (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ)
        ∂(probHaar G) := by
    simp only [condLink4_update_self]
    rw [integral_const_mul, integral_complex_ofReal]
    change condLink4 G w e X V * ((linkTotal4 G w e V : ℝ) : ℂ) = _
    unfold condLink4
    rw [div_mul_cancel₀ _ hz]
  change (∫ x, X (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ)
      ∂(probHaar G)) * Φ V * ((restW4 w {e} V : ℝ) : ℂ) =
    (∫ x, condLink4 G w e X (Function.update V e x) *
      ((starW4 w (Function.update V e x) e : ℝ) : ℂ) ∂(probHaar G)) * Φ V *
      ((restW4 w {e} V : ℝ) : ℂ)
  rw [hin]

omit [T2Space G] [SecondCountableTopology G] in
/-- The total of a link of a mutually free set does not see the other links of the set. -/
theorem linkTotal4_update_of_ne (w : G → ℝ) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {e e' : Link4D N} (he : e ∈ T) (he' : e' ∈ T) (hne : e' ≠ e)
    (V : Link4D N → G) (g : G) :
    linkTotal4 G w e (Function.update V e' g) = linkTotal4 G w e V := by
  unfold linkTotal4
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change starW4 w (Function.update (Function.update V e' g) e x) e =
    starW4 w (Function.update V e x) e
  rw [Function.update_comm hne g x V, starW4_update_of_ne w hT he he' hne]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean over a link of a mutually free set does not see the other links of the set**,
when `X` does not. -/
theorem condLink4_update_of_ne (w : G → ℝ) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {e e' : Link4D N} (he : e ∈ T) (he' : e' ∈ T) (hne : e' ≠ e)
    {X : (Link4D N → G) → ℂ} (hX : ∀ V x, X (Function.update V e' x) = X V)
    (V : Link4D N → G) (g : G) :
    condLink4 G w e X (Function.update V e' g) = condLink4 G w e X V := by
  unfold condLink4
  rw [linkTotal4_update_of_ne G w hT he he' hne]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change X (Function.update (Function.update V e' g) e x) *
      ((starW4 w (Function.update (Function.update V e' g) e x) e : ℝ) : ℂ) =
    X (Function.update V e x) * ((starW4 w (Function.update V e x) e : ℝ) : ℂ)
  rw [Function.update_comm hne g x V, starW4_update_of_ne w hT he he' hne, hX]

end Measure

end
end Aperanton.FourColouringOfTheLinksOfTheEvenTorusAndTheMeanOverOneLinkUnderASquareWeight4D
