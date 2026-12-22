/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D

/-!
# The second moment of a family of walks and squares of SU(2) on the slice

## What it binds
`walkVal`, `su2_integral_walk_sq_le_window`, `trace_slotRho_prod_re` of the set `1222ws`;
`su2_integral_square_moments_le` of root 2005; `sqSet`, `sqLinks`, `mem_sqSet`, `mem_sqLinks`
of root 1997; `MutuallyFree` of root 1978; `slotRho` of root 1998; `spatW` of
`Aperanton.BondMoveDecimation4D`; `wilsonP` of `Aperanton.LayerBlockSplit4D`; `sliceHaar3D` of
`Aperanton.LatticeGaugeModel4D`.

## The statement it supplies
The second moment of a product of functions of the field, one factor at a time: if every
factor `X i` has its square bounded by `c i` against every continuous non-negative function
free of a set `S i` of links, and the later factors of the list are free of `S i`, then the
integral of the product of the squares times a non-negative `Φ` free of all the sets is at most
the product of the `c i` times the integral of `Φ`. With the second moment of a walk (the set
`1222ws`) and of a square (root 2005) this bounds the second moment of the character of a
family of closed walks: for walks with their mutually free sets, no link of the set of one walk
on a later walk, the constant is the product of `1 + 3 (0.2035) ^ card T` over the walks; a
square enters with `1.0747`. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976) and its form with the bar `1/50`
(root 1994): the diagonal of the Gram matrix of the families in the sum of squares of the
centred form (the tag `1222ec`), and with the Cauchy–Schwarz inequality its other entries.

## What it proves
* `integral_prod_sq_le`: the second moment of a product, one factor at a time.
* `walkVal_update_of_not_mem`: the member along a walk does not see a link off the walk.
* `su2_walk_sq_bound`, `su2_square_sq_bound`: the two factors on the window.
* `continuous_trace_re`: the trace of a walk is continuous in the field.
* `su2_integral_family_sq_le_window`: the second moment of a family of walks on the window.

## From which hypotheses
The weights of the planes are continuous; the sides of the slice are even (and at least three
for a square); `32956/100000 ≤ β ≤ 32957/100000` in the statements on the window.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology in the section 1; SU(2) at
Wilson's weight on the window of the first rung in the section 2.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.SecondMomentOfAFamily4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (su2_integral_square_moments_le)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (slotRho)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The second moment of a product, one factor at a time -/

section Product

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The second moment of a product, one factor at a time.** Let every factor `X i` of a list
have its square bounded by `c i` against every continuous non-negative function free of the
set `S i` of links, and let the later factors of the list be free of `S i`. Then for a
continuous `Φ ≥ 0` free of all the sets, the integral of the product of the squares times `Φ`
against the weight of the slice is at most the product of the `c i` times the integral of
`Φ`. -/
theorem integral_prod_sq_le (w : Plane4 → G → ℝ) {ι : Type*}
    (X : ι → (Link3D M → G) → ℝ) (S : ι → Finset (Link3D M)) (c : ι → ℝ) (l : List ι)
    (hc : ∀ i ∈ l, 0 ≤ c i) (hXc : ∀ i ∈ l, Continuous (X i))
    (hb : ∀ i ∈ l, ∀ Ψ : (Link3D M → G) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
      (∀ e ∈ S i, ∀ (V : Link3D M → G) (x : G), Ψ (Function.update V e x) = Ψ V) →
      ∫ V, X i V ^ 2 * Ψ V * spatW G w V ∂(sliceHaar3D G M) ≤
        c i * ∫ V, Ψ V * spatW G w V ∂(sliceHaar3D G M))
    (hfree : l.Pairwise fun i j ↦
      ∀ e ∈ S i, ∀ (V : Link3D M → G) (x : G), X j (Function.update V e x) = X j V)
    {Φ : (Link3D M → G) → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hΦ : ∀ i ∈ l, ∀ e ∈ S i, ∀ (V : Link3D M → G) (x : G),
      Φ (Function.update V e x) = Φ V) :
    ∫ V, (l.map fun i ↦ X i V ^ 2).prod * Φ V * spatW G w V ∂(sliceHaar3D G M) ≤
      (l.map c).prod * ∫ V, Φ V * spatW G w V ∂(sliceHaar3D G M) := by
  induction l with
  | nil => simp
  | cons i l ih =>
      have hi : i ∈ i :: l := List.mem_cons.mpr (Or.inl rfl)
      have hl : ∀ j ∈ l, j ∈ i :: l := fun j hj ↦ List.mem_cons.mpr (Or.inr hj)
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hfree
      have hPc : Continuous fun V : Link3D M → G ↦ (l.map fun j ↦ X j V ^ 2).prod :=
        continuous_list_prod l fun j hj ↦ (hXc j (hl j hj)).pow 2
      have hP0 : ∀ V : Link3D M → G, 0 ≤ (l.map fun j ↦ X j V ^ 2).prod := fun V ↦
        List.prod_nonneg fun a ha ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
          exact sq_nonneg _
      have hPf : ∀ e ∈ S i, ∀ (V : Link3D M → G) (x : G),
          (l.map fun j ↦ X j (Function.update V e x) ^ 2).prod =
            (l.map fun j ↦ X j V ^ 2).prod := fun e he V x ↦
        congrArg List.prod (List.map_congr_left fun j hj ↦
          congrArg (fun t : ℝ ↦ t ^ 2) (hhead j hj e he V x))
      have h1 : ∫ V, X i V ^ 2 * ((l.map fun j ↦ X j V ^ 2).prod * Φ V) * spatW G w V
            ∂(sliceHaar3D G M) ≤
          c i * ∫ V, (l.map fun j ↦ X j V ^ 2).prod * Φ V * spatW G w V
            ∂(sliceHaar3D G M) :=
        hb i hi (fun V ↦ (l.map fun j ↦ X j V ^ 2).prod * Φ V) (hPc.mul hΦc)
          (fun V ↦ mul_nonneg (hP0 V) (hΦ0 V))
          (fun e he V x ↦ by simp only [hPf e he V x, hΦ i hi e he V x])
      have h2 := ih (fun j hj ↦ hc j (hl j hj)) (fun j hj ↦ hXc j (hl j hj))
        (fun j hj ↦ hb j (hl j hj)) htail (fun j hj ↦ hΦ j (hl j hj))
      have e1 : ∫ V, ((i :: l).map fun j ↦ X j V ^ 2).prod * Φ V * spatW G w V
            ∂(sliceHaar3D G M) =
          ∫ V, X i V ^ 2 * ((l.map fun j ↦ X j V ^ 2).prod * Φ V) * spatW G w V
            ∂(sliceHaar3D G M) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        simp only [List.map_cons, List.prod_cons, mul_assoc]
      rw [e1, List.map_cons, List.prod_cons, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (hc i hi))

end Product

/-! ## Section 2. Families of walks and squares of SU(2) on the window -/

section Families

variable {M : Fin 3 → ℕ}

/-- The member along a walk does not see a link off the walk. -/
theorem walkVal_update_of_not_mem {H : Type*} [Group H] {g : List (Link3D M × Bool)}
    {e : Link3D M} (he : e ∉ g.map Prod.fst) (V : Link3D M → H) (x : H) :
    walkVal g (Function.update V e x) = walkVal g V := by
  induction g with
  | nil => rfl
  | cons y g ih =>
      have h1 : y.1 ≠ e := fun h ↦ he (by
        rw [List.map_cons, ← h]
        exact List.mem_cons.mpr (Or.inl rfl))
      have h2 : e ∉ g.map Prod.fst := fun h ↦ he (by
        rw [List.map_cons]
        exact List.mem_cons.mpr (Or.inr h))
      rw [walkVal_cons, walkVal_cons, Function.update_of_ne h1, ih h2]

variable [∀ a, NeZero (M a)]

/-- **The second moment of a walk on the window, as a factor.** -/
theorem su2_walk_sq_bound (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)} (hT : MutuallyFree T)
    {g : List (Link3D M × Bool)} (hnd : (g.map Prod.fst).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    ∀ Ψ : (Link3D M → SU2Group) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
      (∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
        Ψ (Function.update V e x) = Ψ V) →
      ∫ V, χ (walkVal g V) ^ 2 * Ψ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        (1 + 3 * (2035 / 10000) ^ T.card) *
          ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  fun _ hc h0 hf ↦ su2_integral_walk_sq_le_window hM hβ1 hβ2 hT hnd hTg hc hf h0

/-- **The second moment of a square on the window, as a factor**: against every continuous
non-negative function free of the four links of the square it is at most `1.0747`. -/
theorem su2_square_sq_bound (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) :
    ∀ Ψ : (Link3D M → SU2Group) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
      (∀ e ∈ sqSet p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
        Ψ (Function.update V e x) = Ψ V) →
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Ψ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        10747 / 10000 *
          ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  fun _ hc h0 hf ↦
    (su2_integral_square_moments_le hM hM3 hβ1 hβ2 p hc
      (fun e he V x ↦ hf e (mem_sqSet.mpr (mem_sqLinks.mp he)) V x) h0).2.2.2

omit [∀ a, NeZero (M a)] in
/-- The real part of the trace of a walk is continuous in the field. -/
theorem continuous_trace_re (g : List (Link3D M × Bool)) :
    Continuous fun V : Link3D M → SU2Group ↦
      ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re := by
  have e : (fun V : Link3D M → SU2Group ↦
      ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re) = fun V ↦ χ (walkVal g V) :=
    funext fun V ↦ trace_slotRho_prod_re g V
  rw [e]
  exact (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)

/-- **The second moment of a family of walks on the window of the first rung.** For SU(2) at
Wilson's weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides: let every walk of a
list have different links and hold every link of its mutually free set `T`, and let no link of
the set of a walk lie on a later walk of the list. Then for a continuous `Φ ≥ 0` free of all
the sets, the integral of the product of the squares of the traces of the walks times `Φ`
against the weight of the slice is at most the product of `1 + 3 (0.2035) ^ card T` over the
walks times the integral of `Φ`. -/
theorem su2_integral_family_sq_le_window (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (fam : List (List (Link3D M × Bool) × Finset (Link3D M)))
    (hgood : ∀ p ∈ fam, MutuallyFree p.2 ∧ (p.1.map Prod.fst).Nodup ∧
      ∀ e ∈ p.2, e ∈ p.1.map Prod.fst)
    (hdisj : fam.Pairwise fun p q ↦ ∀ e ∈ p.2, e ∉ q.1.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hΦ : ∀ p ∈ fam, ∀ e ∈ p.2, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ∫ V, (fam.map fun p ↦
          ((p.1.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re ^ 2).prod * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      (fam.map fun p ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ p.2.card).prod *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := integral_prod_sq_le SU2Group (wilsonP χ β)
    (fun (p : List (Link3D M × Bool) × Finset (Link3D M)) (V : Link3D M → SU2Group) ↦
      χ (walkVal p.1 V))
    (fun p ↦ p.2) (fun p ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ p.2.card) fam
    (fun p _ ↦ by positivity)
    (fun p _ ↦ (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p.1))
    (fun p hp ↦ su2_walk_sq_bound hM hβ1 hβ2 (hgood p hp).1 (hgood p hp).2.1 (hgood p hp).2.2)
    (hdisj.imp fun {p q} hpq e he V x ↦
      congrArg (charPlaq SU2Group su2FundRep) (walkVal_update_of_not_mem (hpq e he) V x))
    hΦc hΦ0 hΦ
  simp only [trace_slotRho_prod_re]
  exact h

end Families

end

end Aperanton.SecondMomentOfAFamily4D
