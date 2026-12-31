/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TorusIntegralOfTheWaveOfAnIntegerMatrixAtSmallCharge4D

/-!
# The closed link fields of a box, and the lattice of its fluxes

Namespace `Aperanton.FluxLatticeOfABox4D`.

A box is a finite set of places with four moves, together with the walks on it (`Walk`): every walk
`w` in four dimensions ends at a place, one more step along the direction `μ` is the move `μ`, and
two walks end at one place exactly if they differ by a walk that comes home. A straight box, a box
that is turned as it closes and every double of a box are boxes of this kind. No size and no shape
is asked.

## What it proves

1. `Walk.exists_potential`, `Walk.closed_eq`: EVERY CLOSED LINK FIELD IS A WINDING AND A GRADIENT.
   For values in any abelian group: a link field whose curl vanishes round every square is
   `h (wind x μ) + (f (mv μ x) - f x)`, with `h` a homomorphism of the group of the walks that come
   home, `f` a function of the places, and `wind x μ` the walk home that a step along the link
   `(x, μ)` leaves over. `Walk.eq_zero_of_closed_eq`: `h` is determined, and `f` up to a constant.
2. `Walk.whole`: THE BOX HAS NO HIDDEN MINIMUM. The curl of a box is `B P` with integer matrices,
   `P` with an integer right inverse; the angles of `B` are all whole only at whole points. (A link
   field whose fluxes are all whole is closed modulo one; by 1 it is, modulo one, a closed field
   with real values; so its fluxes are the fluxes of a field of integers.)
3. `Walk.hodge`: `Dᵀ D + G Gᵀ` is the Laplacian of the places in each of the four directions, `D`
   the curl and `G` the gradient.
4. `Walk.flux_lattice`: THE LATTICE OF THE FLUXES. With `v` the number of the places and
   `T = det (Δ + e₀ 1ᵀ)`, `Δ` the Laplacian of the places (`T` is the product of the levels of `Δ`
   without the constant wave), the number `m` of the columns of `B` is `3 (v - 1)`, and
   `det (Bᵀ B) · v = T²`.

## The controls

For one place all links are closed, `m = 0`, `T = 1` and `det (Bᵀ B) = 1`. The square root of `v` in
`1 / √(det (Bᵀ B)) = √v / T` is what the constant fields and the constant turn leave over (4, 1 and
the index `v` of the walks that come home).

## The field it works towards

The total of light on a box at small charge, and the crossing number of light: the statement of
Section 10.6 of the preprint.
-/

set_option autoImplicit false

open Finset Matrix
open Aperanton.TorusIntegralOfAnIntegerMatrix4D

namespace Aperanton.FluxLatticeOfABox4D

noncomputable section

/-! ## The walks of a box -/

/-- **THE WALKS OF A BOX.** Places with four moves, the place that every walk ends at, and the walks
that come home. -/
structure Walk {V : Type*} (mv : Fin 4 → V → V) where
  /-- the place that a walk ends at -/
  place : (Fin 4 → ℤ) → V
  /-- every place is the end of a walk -/
  onto : Function.Surjective place
  /-- one more step along `μ` is the move `μ` -/
  step : ∀ μ w, place (w + Pi.single μ 1) = mv μ (place w)
  /-- the walks that come home -/
  home : Submodule ℤ (Fin 4 → ℤ)
  /-- two walks end at one place exactly if they differ by a walk that comes home -/
  same : ∀ w w', place w = place w' ↔ w - w' ∈ home

/-- What holds for the walk that stays, and is not changed by one more step, holds for every
walk. -/
lemma walk_induction {Q : (Fin 4 → ℤ) → Prop} (h0 : Q 0)
    (h : ∀ w μ, Q w ↔ Q (w + Pi.single μ 1)) (w : Fin 4 → ℤ) : Q w := by
  let S : AddSubgroup (Fin 4 → ℤ) :=
    { carrier := {u | ∀ w, Q w ↔ Q (w + u)}
      zero_mem' := show ∀ w, Q w ↔ Q (w + 0) from fun w ↦ by rw [add_zero]
      add_mem' := fun {a b} ha hb ↦ show ∀ w, Q w ↔ Q (w + (a + b)) from fun w ↦ by
        have h1 : Q w ↔ Q (w + a) := ha w
        have h2 : Q (w + a) ↔ Q (w + a + b) := hb (w + a)
        rw [← add_assoc]
        exact h1.trans h2
      neg_mem' := fun {a} ha ↦ show ∀ w, Q w ↔ Q (w + -a) from fun w ↦ by
        have h1 : Q (w + -a) ↔ Q (w + -a + a) := ha (w + -a)
        rw [neg_add_cancel_right] at h1
        exact h1.symm }
  have hw : w ∈ S := by
    have h1 : w = ∑ μ, w μ • (Pi.single μ 1 : Fin 4 → ℤ) := by
      funext ν
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    rw [h1]
    exact AddSubgroup.sum_mem S fun μ _ ↦ S.zsmul_mem
      (show (Pi.single μ 1 : Fin 4 → ℤ) ∈ S from fun w ↦ h w μ) _
  have h2 : Q 0 ↔ Q (0 + w) := hw 0
  rw [zero_add] at h2
  exact h2.mp h0

section Curl

variable {V : Type*} {mv : Fin 4 → V → V} {M : Type*} [AddCommGroup M]

/-- The curl of a link field round the square `(x; μ, ν)`. -/
def curl (mv : Fin 4 → V → V) (k : V × Fin 4 → M) (x : V) (μ ν : Fin 4) : M :=
  k (x, μ) + k (mv μ x, ν) - k (mv ν x, μ) - k (x, ν)

lemma curl_swap (k : V × Fin 4 → M) (x : V) (μ ν : Fin 4) :
    curl mv k x μ ν = -curl mv k x ν μ := by
  unfold curl; abel

lemma curl_self (k : V × Fin 4 → M) (x : V) (μ : Fin 4) : curl mv k x μ μ = 0 := by
  unfold curl; abel

lemma curl_add (k k' : V × Fin 4 → M) (x : V) (μ ν : Fin 4) :
    curl mv (fun e ↦ k e + k' e) x μ ν = curl mv k x μ ν + curl mv k' x μ ν := by
  simp only [curl]; abel

lemma curl_sub (k k' : V × Fin 4 → M) (x : V) (μ ν : Fin 4) :
    curl mv (fun e ↦ k e - k' e) x μ ν = curl mv k x μ ν - curl mv k' x μ ν := by
  simp only [curl]; abel

lemma closed_of_lt {k : V × Fin 4 → M} (h : ∀ x μ ν, μ < ν → curl mv k x μ ν = 0) (x : V)
    (μ ν : Fin 4) : curl mv k x μ ν = 0 := by
  rcases lt_trichotomy μ ν with h1 | h1 | h1
  · exact h x μ ν h1
  · rw [h1]; exact curl_self k x ν
  · rw [curl_swap, h x ν μ h1, neg_zero]

end Curl

namespace Walk

variable {V : Type*} {mv : Fin 4 → V → V} (W : Walk mv)

/-- A walk that ends at the place `x`. -/
def back (x : V) : Fin 4 → ℤ := Function.surjInv W.onto x

lemma place_back (x : V) : W.place (W.back x) = x := Function.surjInv_eq W.onto x

include W in
lemma mv_comm (μ ν : Fin 4) (x : V) : mv μ (mv ν x) = mv ν (mv μ x) := by
  obtain ⟨w, rfl⟩ := W.onto x
  have h1 : mv μ (mv ν (W.place w)) = W.place (w + Pi.single ν 1 + Pi.single μ 1) := by
    rw [W.step, W.step]
  have h2 : mv ν (mv μ (W.place w)) = W.place (w + Pi.single μ 1 + Pi.single ν 1) := by
    rw [W.step, W.step]
  rw [h1, h2, add_right_comm]

include W in
lemma mv_injective (μ : Fin 4) : Function.Injective (mv μ) := by
  intro x y h
  obtain ⟨w, rfl⟩ := W.onto x
  obtain ⟨w', rfl⟩ := W.onto y
  have h1 : W.place (w + Pi.single μ 1) = W.place (w' + Pi.single μ 1) := by
    rw [W.step, W.step, h]
  have h2 := (W.same _ _).mp h1
  rw [add_sub_add_right_eq_sub] at h2
  exact (W.same w w').mpr h2

include W in
lemma mv_bijective (μ : Fin 4) : Function.Bijective (mv μ) := by
  refine ⟨W.mv_injective μ, fun y ↦ ?_⟩
  obtain ⟨w, rfl⟩ := W.onto y
  exact ⟨W.place (w - Pi.single μ 1), by rw [← W.step, sub_add_cancel]⟩

include W in
lemma sum_mv [Fintype V] {M : Type*} [AddCommMonoid M] (μ : Fin 4) (g : V → M) :
    ∑ x, g (mv μ x) = ∑ x, g x :=
  Function.Bijective.sum_comp (W.mv_bijective μ) g

/-- **THE WINDING OF A LINK:** the walk home that a step along the link leaves over. -/
def wind (x : V) (μ : Fin 4) : W.home :=
  ⟨W.back x + Pi.single μ 1 - W.back (mv μ x), by
    rw [← W.same, W.step, W.place_back, W.place_back]⟩

lemma back_add (x : V) (μ : Fin 4) :
    W.back x + Pi.single μ 1 = W.back (mv μ x) + (W.wind x μ : Fin 4 → ℤ) := by
  change _ = W.back (mv μ x) + (W.back x + Pi.single μ 1 - W.back (mv μ x))
  abel

/-- The winding is closed. -/
lemma curl_wind (x : V) (μ ν : Fin 4) :
    curl mv (fun e : V × Fin 4 ↦ W.wind e.1 e.2) x μ ν = 0 := by
  apply Subtype.ext
  change (W.back x + Pi.single μ 1 - W.back (mv μ x)) +
      (W.back (mv μ x) + Pi.single ν 1 - W.back (mv ν (mv μ x))) -
      (W.back (mv ν x) + Pi.single μ 1 - W.back (mv μ (mv ν x))) -
      (W.back x + Pi.single ν 1 - W.back (mv ν x)) = 0
  rw [W.mv_comm μ ν x]
  abel

lemma curl_hom {M : Type*} [AddCommGroup M] (h : W.home →ₗ[ℤ] M) (x : V) (μ ν : Fin 4) :
    curl mv (fun e : V × Fin 4 ↦ h (W.wind e.1 e.2)) x μ ν = 0 := by
  have h1 := congrArg h (W.curl_wind x μ ν)
  unfold curl at h1 ⊢
  rwa [map_sub, map_sub, map_add, map_zero] at h1

include W in
lemma curl_grad {M : Type*} [AddCommGroup M] (f : V → M) (x : V) (μ ν : Fin 4) :
    curl mv (fun e : V × Fin 4 ↦ f (mv e.2 e.1) - f e.1) x μ ν = 0 := by
  unfold curl
  change f (mv μ x) - f x + (f (mv ν (mv μ x)) - f (mv μ x)) -
      (f (mv μ (mv ν x)) - f (mv ν x)) - (f (mv ν x) - f x) = 0
  rw [W.mv_comm μ ν x]
  abel

/-! ## Every closed link field is a winding and a gradient -/

/-- A closed link field, read along the walks, is the gradient of a function of the walks. -/
theorem exists_potential {M : Type*} [AddCommGroup M] (k : V × Fin 4 → M)
    (hk : ∀ x μ ν, curl mv k x μ ν = 0) :
    ∃ φ : (Fin 4 → ℤ) → M, φ 0 = 0 ∧
      ∀ w μ, φ (w + Pi.single μ 1) = φ w + k (W.place w, μ) := by
  classical
  have hbij : ∀ μ, Function.Bijective fun p : M × V ↦ (p.1 + k (p.2, μ), mv μ p.2) := by
    intro μ
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ h
      have h1 : s + k (x, μ) = t + k (y, μ) := congrArg Prod.fst h
      have h2 : mv μ x = mv μ y := congrArg Prod.snd h
      have h3 : x = y := W.mv_injective μ h2
      subst h3
      rw [add_right_cancel h1]
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := (W.mv_bijective μ).2 y
      refine ⟨(t - k (x, μ), x), ?_⟩
      change (t - k (x, μ) + k (x, μ), mv μ x) = (t, y)
      rw [sub_add_cancel, hx]
  let g : Fin 4 → Equiv.Perm (M × V) := fun μ ↦ Equiv.ofBijective _ (hbij μ)
  have hcomm : ∀ μ ν, Commute (g μ) (g ν) := by
    intro μ ν
    change g μ * g ν = g ν * g μ
    refine Equiv.ext fun p ↦ ?_
    change g μ (g ν p) = g ν (g μ p)
    have h := hk p.2 μ ν
    unfold curl at h
    rw [sub_sub, sub_eq_zero] at h
    refine Prod.ext ?_ (W.mv_comm μ ν p.2)
    change p.1 + k (p.2, ν) + k (mv ν p.2, μ) = p.1 + k (p.2, μ) + k (mv μ p.2, ν)
    rw [add_assoc, add_assoc, h, add_comm (k (mv ν p.2, μ))]
  let ϕ : Fin 4 → Multiplicative ℤ →* Equiv.Perm (M × V) := fun μ ↦ zpowersHom _ (g μ)
  have hϕ : Pairwise fun μ ν ↦ ∀ a b, Commute (ϕ μ a) (ϕ ν b) := fun μ ν _ a b ↦ by
    simp only [ϕ, zpowersHom_apply]
    exact (hcomm μ ν).zpow_zpow _ _
  let ρ : (Fin 4 → Multiplicative ℤ) →* Equiv.Perm (M × V) := MonoidHom.noncommPiCoprod ϕ hϕ
  let a : (Fin 4 → ℤ) → Fin 4 → Multiplicative ℤ := fun w μ ↦ Multiplicative.ofAdd (w μ)
  have hstep : ∀ w μ, ρ (a (w + Pi.single μ 1)) = g μ * ρ (a w) := by
    intro w μ
    have h1 : a (w + Pi.single μ 1) = Pi.mulSingle μ (Multiplicative.ofAdd (1 : ℤ)) * a w := by
      funext ν
      by_cases h : ν = μ
      · subst h
        simp only [a, Pi.add_apply, Pi.single_eq_same, Pi.mul_apply, Pi.mulSingle_eq_same,
          ofAdd_add]
        exact mul_comm _ _
      · simp only [a, Pi.add_apply, Pi.single_eq_of_ne h, add_zero, Pi.mul_apply,
          Pi.mulSingle_eq_of_ne h, one_mul]
    have h2 : ρ (Pi.mulSingle μ (Multiplicative.ofAdd (1 : ℤ))) = g μ := by
      have h3 : ρ (Pi.mulSingle μ (Multiplicative.ofAdd (1 : ℤ))) =
          ϕ μ (Multiplicative.ofAdd (1 : ℤ)) := MonoidHom.noncommPiCoprod_mulSingle _ _ _
      rw [h3]
      simp only [ϕ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rw [h1, map_mul, h2]
  let p₀ : M × V := (0, W.place 0)
  have h0 : ρ (a 0) = 1 := by
    have h1 : a 0 = 1 := by funext μ; rfl
    rw [h1, map_one]
  have hsnd : ∀ w, (ρ (a w) p₀).2 = W.place w := by
    refine walk_induction ?_ fun w μ ↦ ?_
    · exact congrArg (fun σ : Equiv.Perm (M × V) ↦ (σ p₀).2) h0
    · rw [hstep, W.step]
      change (ρ (a w) p₀).2 = W.place w ↔ mv μ (ρ (a w) p₀).2 = mv μ (W.place w)
      exact (W.mv_injective μ).eq_iff.symm
  refine ⟨fun w ↦ (ρ (a w) p₀).1, ?_, fun w μ ↦ ?_⟩
  · exact congrArg (fun σ : Equiv.Perm (M × V) ↦ (σ p₀).1) h0
  · change (ρ (a (w + Pi.single μ 1)) p₀).1 = (ρ (a w) p₀).1 + k (W.place w, μ)
    rw [hstep, ← hsnd w]
    rfl

/-- **EVERY CLOSED LINK FIELD IS A WINDING AND A GRADIENT,** for values in any abelian group. -/
theorem closed_eq {M : Type*} [AddCommGroup M] (k : V × Fin 4 → M)
    (hk : ∀ x μ ν, curl mv k x μ ν = 0) :
    ∃ (h : W.home →ₗ[ℤ] M) (f : V → M),
      ∀ x μ, k (x, μ) = h (W.wind x μ) + (f (mv μ x) - f x) := by
  obtain ⟨φ, h0, hφ⟩ := W.exists_potential k hk
  have hadd : ∀ (l : W.home) (w : Fin 4 → ℤ), φ (w + (l : Fin 4 → ℤ)) = φ w + φ l := by
    intro l
    refine walk_induction ?_ fun w μ ↦ ?_
    · rw [zero_add, h0, zero_add]
    · have h1 : W.place (w + (l : Fin 4 → ℤ)) = W.place w :=
        (W.same _ _).mpr (by rw [add_sub_cancel_left]; exact l.2)
      have h2 : φ (w + Pi.single μ 1 + (l : Fin 4 → ℤ)) =
          φ (w + (l : Fin 4 → ℤ)) + k (W.place w, μ) := by
        rw [add_right_comm, hφ, h1]
      change φ (w + (l : Fin 4 → ℤ)) = φ w + φ l ↔
        φ (w + Pi.single μ 1 + (l : Fin 4 → ℤ)) = φ (w + Pi.single μ 1) + φ l
      rw [h2, hφ, add_right_comm (φ w), add_left_inj]
  let h : W.home →+ M :=
    { toFun := fun l ↦ φ l
      map_zero' := h0
      map_add' := fun l l' ↦ hadd l' l }
  refine ⟨h.toIntLinearMap, fun x ↦ φ (W.back x), fun x μ ↦ ?_⟩
  have h1 := hφ (W.back x) μ
  rw [W.place_back, W.back_add, hadd] at h1
  change k (x, μ) = φ (W.wind x μ) + (φ (W.back (mv μ x)) - φ (W.back x))
  have h2 : k (x, μ) = φ (W.back (mv μ x)) + φ (W.wind x μ) - φ (W.back x) := by
    rw [h1, add_sub_cancel_left]
  rw [h2]
  abel

/-- The winding part of a closed link field is determined, and the function of the places up to a
constant. -/
theorem eq_zero_of_closed_eq {M : Type*} [AddCommGroup M] (h : W.home →ₗ[ℤ] M) (f : V → M)
    (hz : ∀ x μ, h (W.wind x μ) + (f (mv μ x) - f x) = 0) :
    h = 0 ∧ ∀ x, f x = f (W.place 0) := by
  have hr : ∀ w, w - W.back (W.place w) ∈ W.home := fun w ↦
    (W.same _ _).mp (W.place_back _).symm
  let r : (Fin 4 → ℤ) → W.home := fun w ↦ ⟨w - W.back (W.place w), hr w⟩
  have hφ : ∀ w, f (W.place w) + h (r w) = f (W.place 0) + h (r 0) := by
    refine walk_induction ?_ fun w μ ↦ ?_
    · rfl
    have h1 : r (w + Pi.single μ 1) = r w + W.wind (W.place w) μ := by
      apply Subtype.ext
      change w + Pi.single μ 1 - W.back (W.place (w + Pi.single μ 1)) =
        w - W.back (W.place w) +
          (W.back (W.place w) + Pi.single μ 1 - W.back (mv μ (W.place w)))
      rw [W.step]
      abel
    have h3 : f (W.place (w + Pi.single μ 1)) + h (r (w + Pi.single μ 1)) =
        f (W.place w) + h (r w) := by
      rw [h1, map_add, W.step]
      have h2 := hz (W.place w) μ
      have h4 : f (mv μ (W.place w)) + (h (r w) + h (W.wind (W.place w) μ)) -
          (f (W.place w) + h (r w)) = 0 := by
        rw [← h2]; abel
      exact sub_eq_zero.mp h4
    change f (W.place w) + h (r w) = f (W.place 0) + h (r 0) ↔
      f (W.place (w + Pi.single μ 1)) + h (r (w + Pi.single μ 1)) = f (W.place 0) + h (r 0)
    rw [h3]
  have hh : ∀ l : W.home, h l = 0 := fun l ↦ by
    have h1 := hφ (l : Fin 4 → ℤ)
    have h2 : W.place (l : Fin 4 → ℤ) = W.place 0 :=
      (W.same _ _).mpr (by rw [sub_zero]; exact l.2)
    have h3 : r (l : Fin 4 → ℤ) = l + r 0 := by
      apply Subtype.ext
      change (l : Fin 4 → ℤ) - W.back (W.place (l : Fin 4 → ℤ)) =
        (l : Fin 4 → ℤ) + (0 - W.back (W.place 0))
      rw [h2]
      abel
    rw [h2, h3, map_add] at h1
    have h4 : h l + h (r 0) = 0 + h (r 0) := by rw [zero_add]; exact add_left_cancel h1
    exact add_right_cancel h4
  refine ⟨LinearMap.ext hh, fun x ↦ ?_⟩
  obtain ⟨w, rfl⟩ := W.onto x
  have h1 := hφ w
  rw [hh, hh, add_zero, add_zero] at h1
  exact h1

/-! ## The walks that come home -/

/-- The walks that come home have the number of the places as their index. -/
lemma card_quotient [Fintype V] :
    Nat.card ((Fin 4 → ℤ) ⧸ W.home) = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : V ↦ (Submodule.Quotient.mk (W.back x) : (Fin 4 → ℤ) ⧸ W.home)) ⟨?_, ?_⟩)).symm
  · intro x y h
    have h1 : W.back x - W.back y ∈ W.home := (Submodule.Quotient.eq W.home).mp h
    have h2 := (W.same _ _).mpr h1
    rwa [W.place_back, W.place_back] at h2
  · intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W.home q
    refine ⟨W.place w, (Submodule.Quotient.eq W.home).mpr ((W.same _ _).mp ?_)⟩
    exact W.place_back _

/-- The walks that come home have a basis of four walks. -/
lemma exists_basis [Finite V] : Nonempty (Module.Basis (Fin 4) ℤ W.home) := by
  cases nonempty_fintype V
  have : Nonempty V := ⟨W.place 0⟩
  have : Finite ((Fin 4 → ℤ) ⧸ W.home) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [W.card_quotient]
    exact Fintype.card_ne_zero
  have h1 : Module.finrank ℤ W.home = 4 := by
    rw [(Submodule.finiteQuotient_iff W.home).mp inferInstance]
    simp
  exact ⟨Module.finBasisOfFinrankEq ℤ W.home h1⟩

end Walk

/-! ## The curl as an integer matrix -/

section CurlMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] {mv : Fin 4 → V → V}

/-- The six planes. -/
abbrev Plane : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- The matrix of the curl: rows the squares, columns the links. -/
def curlMat (mv : Fin 4 → V → V) : Matrix (V × Plane) (V × Fin 4) ℤ := fun p e ↦
  (if e = (p.1, p.2.1.1) then 1 else 0) + (if e = (mv p.2.1.1 p.1, p.2.1.2) then 1 else 0) -
    (if e = (mv p.2.1.2 p.1, p.2.1.1) then 1 else 0) - (if e = (p.1, p.2.1.2) then 1 else 0)

lemma sum_curlMat {R : Type*} [CommRing R] (k : V × Fin 4 → R) (p : V × Plane) :
    ∑ e, ((curlMat mv p e : ℤ) : R) * k e = curl mv k p.1 p.2.1.1 p.2.1.2 := by
  unfold curlMat curl
  simp [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end CurlMatrix

/-! ## Integer matrices with a free image -/

section Factor

variable {F E κ : Type*} [Fintype F] [Fintype E] [Fintype κ]

omit [Fintype F] in
lemma ang_mul (A : Matrix F E ℤ) (S : Matrix E κ ℤ) (u : κ → ℝ) (f : F) :
    ang (A * S) u f = ∑ e, (A f e : ℝ) * ang S u e := by
  unfold ang
  simp_rw [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

omit [Fintype F] in
/-- Every integer matrix is `B P`, with `P` onto the whole points and `B` one to one. -/
theorem exists_factorization (D : Matrix F E ℤ) :
    ∃ (m : ℕ) (B : Matrix F (Fin m) ℤ) (P : Matrix (Fin m) E ℤ) (S : Matrix E (Fin m) ℤ),
      D = B * P ∧ P * S = 1 ∧ ∀ v : Fin m → ℤ, B *ᵥ v = 0 → v = 0 := by
  classical
  let L : (E → ℤ) →ₗ[ℤ] (F → ℤ) := Matrix.toLin' D
  let R : Submodule ℤ (F → ℤ) := LinearMap.range L
  let b : Module.Basis (Fin (Module.finrank ℤ R)) ℤ R := Module.finBasis ℤ R
  let p : (E → ℤ) →ₗ[ℤ] (Fin (Module.finrank ℤ R) → ℤ) :=
    b.equivFun.toLinearMap ∘ₗ L.rangeRestrict
  let i : (Fin (Module.finrank ℤ R) → ℤ) →ₗ[ℤ] (F → ℤ) :=
    R.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hp : Function.Surjective p :=
    b.equivFun.surjective.comp L.surjective_rangeRestrict
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hL : i ∘ₗ p = L := by
    refine LinearMap.ext fun v ↦ ?_
    change ((b.equivFun.symm (b.equivFun (L.rangeRestrict v)) : R) : F → ℤ) = L v
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply (L.rangeRestrict v))
  refine ⟨_, LinearMap.toMatrix' i, LinearMap.toMatrix' p, LinearMap.toMatrix' s, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hL]
    exact (LinearMap.toMatrix'_toLin' D).symm
  · rw [← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id]
  · intro v hv
    rw [LinearMap.toMatrix'_mulVec] at hv
    have h1 : b.equivFun.symm v = 0 := Subtype.ext hv
    exact (LinearEquiv.map_eq_zero_iff _).mp h1

omit [Fintype κ] in
lemma gram_eq_map (B : Matrix F κ ℤ) : gram B = (Bᵀ * B).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Aperanton.TorusIntegralOfAnIntegerMatrix4D.gram, Matrix.mul_apply]

omit [Fintype F] in
/-- An integer matrix that is one to one on whole points is one to one. -/
lemma eq_zero_of_ang [Finite F] (B : Matrix F κ ℤ)
    (hB : ∀ v : κ → ℤ, B *ᵥ v = 0 → v = 0) {y : κ → ℝ} (hy : ∀ f, ang B y f = 0) : y = 0 := by
  classical
  cases nonempty_fintype F
  have hdet : (Bᵀ * B).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv0 (hB v ?_)
    have h1 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      calc (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = (v ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, dotProduct_zero]
    have h2 : ∑ f, (B *ᵥ v) f * (B *ᵥ v) f = 0 := h1
    funext f
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun f _ ↦ mul_self_nonneg ((B *ᵥ v) f))).mp h2 f (Finset.mem_univ f))
  have hreal : (gram B).det ≠ 0 := by
    have h1 : (gram B).det = (((Bᵀ * B).det : ℤ) : ℝ) := by
      rw [gram_eq_map]
      exact ((Int.castRingHom ℝ).map_det (Bᵀ * B)).symm
    rw [h1]
    exact_mod_cast hdet
  refine Matrix.eq_zero_of_mulVec_eq_zero hreal ?_
  have h2 : B.map (Int.cast : ℤ → ℝ) *ᵥ y = 0 := funext hy
  unfold Aperanton.TorusIntegralOfAnIntegerMatrix4D.gram
  rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

end Factor

/-! ## The box has no hidden minimum -/

namespace Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {mv : Fin 4 → V → V} (W : Walk mv)

include W in
/-- **THE BOX HAS NO HIDDEN MINIMUM.** Whatever has whole fluxes round all squares has the fluxes of
a field of integers. -/
theorem whole {m : ℕ} {B : Matrix (V × Plane) (Fin m) ℤ} {P : Matrix (Fin m) (V × Fin 4) ℤ}
    {S : Matrix (V × Fin 4) (Fin m) ℤ} (hD : curlMat mv = B * P) (hS : P * S = 1)
    (hB : ∀ v : Fin m → ℤ, B *ᵥ v = 0 → v = 0) : Whole B := by
  intro u hu
  choose n hn using hu
  let θ : V × Fin 4 → ℝ := fun e ↦ ang S u e
  have hBS : B = curlMat mv * S := by rw [hD, Matrix.mul_assoc, hS, Matrix.mul_one]
  have hθ : ∀ p : V × Plane, curl mv θ p.1 p.2.1.1 p.2.1.2 = n p := fun p ↦ by
    have h1 := sum_curlMat (mv := mv) θ p
    have h2 := ang_mul (curlMat mv) S u p
    rw [← hBS] at h2
    exact h1.symm.trans (h2.symm.trans (hn p))
  let θ' : V × Fin 4 → UnitAddCircle := fun e ↦ ((θ e : ℝ) : UnitAddCircle)
  have hclosed : ∀ x μ ν, curl mv θ' x μ ν = 0 := closed_of_lt fun x μ ν h ↦ by
    have h1 : curl mv θ x μ ν = n (x, ⟨(μ, ν), h⟩) := hθ (x, ⟨(μ, ν), h⟩)
    have h2 : curl mv θ' x μ ν = ((curl mv θ x μ ν : ℝ) : UnitAddCircle) := by
      simp only [curl, θ', AddCircle.coe_add, AddCircle.coe_sub]
    rw [h2, h1]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n (x, ⟨(μ, ν), h⟩), by simp⟩
  obtain ⟨h', f', hdec⟩ := W.closed_eq θ' hclosed
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ x, ((f x : ℝ) : UnitAddCircle) = f' x :=
    ⟨fun x ↦ (QuotientAddGroup.mk_surjective (f' x)).choose,
      fun x ↦ (QuotientAddGroup.mk_surjective (f' x)).choose_spec⟩
  let q : ℝ →ₗ[ℤ] UnitAddCircle :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).toIntLinearMap
  obtain ⟨h, hh⟩ := Module.projective_lifting_property q h' (QuotientAddGroup.mk'_surjective _)
  have hhl : ∀ l, ((h l : ℝ) : UnitAddCircle) = h' l := fun l ↦ LinearMap.congr_fun hh l
  have hz : ∀ e : V × Fin 4, ∃ z : ℤ,
      θ e - (h (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)) = z := by
    intro e
    have h1 : ((θ e - (h (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)) : ℝ) : UnitAddCircle) =
        0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_sub, hhl, hf, hf]
      exact sub_eq_zero.mpr (hdec e.1 e.2)
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    exact ⟨z, by rw [← hz]; simp⟩
  choose z hz using hz
  have hcz : ∀ p : V × Plane, curl mv (fun e ↦ (z e : ℝ)) p.1 p.2.1.1 p.2.1.2 = ang B u p := by
    intro p
    have h1 : (fun e : V × Fin 4 ↦ (z e : ℝ)) =
        fun e ↦ θ e - (h (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)) :=
      funext fun e ↦ (hz e).symm
    rw [h1, curl_sub θ (fun e ↦ h (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)),
      curl_add (fun e : V × Fin 4 ↦ h (W.wind e.1 e.2)) (fun e ↦ f (mv e.2 e.1) - f e.1),
      W.curl_hom, W.curl_grad, hθ, hn, add_zero, sub_zero]
  let y : Fin m → ℝ := fun i ↦ (((P *ᵥ z) i : ℤ) : ℝ)
  have hPz : ∀ i, y i = ang P (fun e ↦ (z e : ℝ)) i := fun i ↦ by
    simp [y, ang, Matrix.mulVec, dotProduct]
  have h3 : ∀ p, ang B y p = ang B u p := fun p ↦ by
    rw [← hcz p, ← sum_curlMat, hD]
    have h4 := ang_mul B P (fun e ↦ (z e : ℝ)) p
    simp_rw [← hPz] at h4
    exact h4.symm
  have h5 : u + (-1 : ℝ) • y = 0 := eq_zero_of_ang B hB fun p ↦ by
    rw [ang_add, ang_smul, h3 p]; ring
  intro i
  refine ⟨(P *ᵥ z) i, ?_⟩
  have h6 := congrFun h5 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h6
  change u i = y i
  linarith

end Walk

/-! ## The gradient, the Laplacian and the curl -/

section Hodge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The move along `μ`, on functions of the places. -/
def shiftMat (mv : Fin 4 → V → V) (μ : Fin 4) : Matrix V V ℝ := fun x y ↦
  if y = mv μ x then 1 else 0

/-- The difference along `μ`. -/
def dif (mv : Fin 4 → V → V) (μ : Fin 4) : Matrix V V ℝ := shiftMat mv μ - 1

omit [Fintype V] in
lemma dif_apply (mv : Fin 4 → V → V) (μ : Fin 4) (x y : V) :
    dif mv μ x y = (if y = mv μ x then 1 else 0) - (if y = x then 1 else 0) := by
  have h1 : (1 : Matrix V V ℝ) x y = if y = x then 1 else 0 := by
    rw [Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  unfold dif
  rw [Matrix.sub_apply, h1]
  rfl

/-- The gradient: rows the links, columns the places. -/
def grad (mv : Fin 4 → V → V) : Matrix (V × Fin 4) V ℝ := fun e y ↦ dif mv e.2 e.1 y

/-- The Laplacian of the places. -/
def lap (mv : Fin 4 → V → V) : Matrix V V ℝ := (grad mv)ᵀ * grad mv

/-- The row of ones. -/
def ones (V : Type*) : Matrix Unit V ℝ := fun _ _ ↦ 1

/-- The row of the root. -/
def root (o : V) : Matrix Unit V ℝ := fun _ y ↦ if y = o then 1 else 0

/-- The constant fields: rows the links, columns the directions. -/
def constMat (V : Type*) : Matrix (V × Fin 4) (Fin 4) ℝ := fun e j ↦ if e.2 = j then 1 else 0

/-- The Laplacian with a root. -/
def rooted (mv : Fin 4 → V → V) (o : V) : Matrix V V ℝ := lap mv + (root o)ᵀ * ones V

lemma grad_mul_ones (mv : Fin 4 → V → V) : grad mv * (ones V)ᵀ = 0 := by
  ext e u
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [grad, dif_apply, ones, Matrix.transpose_apply, mul_one]
  rw [Finset.sum_sub_distrib]
  simp

lemma ones_mul_grad (mv : Fin 4 → V → V) : ones V * (grad mv)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (grad_mul_ones mv)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h

lemma ones_mul_lap (mv : Fin 4 → V → V) : ones V * lap mv = 0 := by
  unfold lap
  rw [← Matrix.mul_assoc, ones_mul_grad, Matrix.zero_mul]

lemma sum_planes {M : Type*} [AddCommMonoid M] (G : Fin 4 → Fin 4 → M) :
    ∑ pl : Plane, G pl.1.1 pl.1.2 = G 0 1 + G 0 2 + G 0 3 + G 1 2 + G 1 3 + G 2 3 := by
  have h : (Finset.univ : Finset Plane) = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
      ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- The sum over the six planes in the identity `Dᵀ D + G Gᵀ = Δ`. -/
lemma plane_identity (q : Fin 4 → Fin 4 → ℝ) (μ μ' : Fin 4) :
    ∑ pl : Plane, ((if μ = pl.1.2 then 1 else 0) * (if μ' = pl.1.2 then 1 else 0) *
          q pl.1.1 pl.1.1 -
        (if μ = pl.1.2 then 1 else 0) * (if μ' = pl.1.1 then 1 else 0) * q pl.1.1 pl.1.2 -
        (if μ = pl.1.1 then 1 else 0) * (if μ' = pl.1.2 then 1 else 0) * q pl.1.2 pl.1.1 +
        (if μ = pl.1.1 then 1 else 0) * (if μ' = pl.1.1 then 1 else 0) * q pl.1.2 pl.1.2) +
      q μ' μ = if μ = μ' then ∑ ρ, q ρ ρ else 0 := by
  rw [sum_planes (fun ρ σ ↦ (if μ = σ then 1 else 0) * (if μ' = σ then 1 else 0) * q ρ ρ -
    (if μ = σ then 1 else 0) * (if μ' = ρ then 1 else 0) * q ρ σ -
    (if μ = ρ then 1 else 0) * (if μ' = σ then 1 else 0) * q σ ρ +
    (if μ = ρ then 1 else 0) * (if μ' = ρ then 1 else 0) * q σ σ), Fin.sum_univ_four]
  fin_cases μ <;> fin_cases μ' <;> simp <;> ring

end Hodge

lemma mulVec_dot_self {ι V : Type*} [Fintype ι] [Fintype V] (A : Matrix ι V ℝ) (g : V → ℝ) :
    (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = g ⬝ᵥ ((Aᵀ * A) *ᵥ g) := by
  calc (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = (g ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ g) := by rw [Matrix.vecMul_transpose]
    _ = g ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ g)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = g ⬝ᵥ ((Aᵀ * A) *ᵥ g) := by rw [Matrix.mulVec_mulVec]

lemma map_cast_mul {l m n : Type*} [Fintype m] (X : Matrix l m ℤ) (Y : Matrix m n ℤ) :
    (X * Y).map (Int.cast : ℤ → ℝ) = X.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

namespace Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {mv : Fin 4 → V → V} (W : Walk mv)

include W in
lemma shift_mul_transpose (μ : Fin 4) : shiftMat mv μ * (shiftMat mv μ)ᵀ = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [shiftMat, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, (W.mv_injective μ).eq_iff]

include W in
lemma shift_comm (μ ν : Fin 4) :
    shiftMat mv μ * shiftMat mv ν = shiftMat mv ν * shiftMat mv μ := by
  have h : ∀ (α β : Fin 4) (x y : V), (shiftMat mv α * shiftMat mv β) x y =
      if y = mv β (mv α x) then 1 else 0 := fun α β x y ↦ by
    rw [Matrix.mul_apply]
    simp only [shiftMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext x y
  rw [h, h, W.mv_comm]

include W in
lemma shift_transpose_comm (μ ν : Fin 4) :
    shiftMat mv μ * (shiftMat mv ν)ᵀ = (shiftMat mv ν)ᵀ * shiftMat mv μ := by
  have h1 := W.shift_mul_transpose ν
  have h2 : (shiftMat mv ν)ᵀ * shiftMat mv ν = 1 := mul_eq_one_comm.mp h1
  calc shiftMat mv μ * (shiftMat mv ν)ᵀ
      = ((shiftMat mv ν)ᵀ * shiftMat mv ν) * (shiftMat mv μ * (shiftMat mv ν)ᵀ) := by
        rw [h2, Matrix.one_mul]
    _ = (shiftMat mv ν)ᵀ * ((shiftMat mv ν * shiftMat mv μ) * (shiftMat mv ν)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (shiftMat mv ν)ᵀ * ((shiftMat mv μ * shiftMat mv ν) * (shiftMat mv ν)ᵀ) := by
        rw [W.shift_comm μ ν]
    _ = (shiftMat mv ν)ᵀ * shiftMat mv μ := by
        rw [Matrix.mul_assoc (shiftMat mv μ), h1, Matrix.mul_one]

include W in
lemma dif_transpose_comm (μ ν : Fin 4) :
    dif mv μ * (dif mv ν)ᵀ = (dif mv ν)ᵀ * dif mv μ := by
  unfold dif
  rw [Matrix.transpose_sub, Matrix.transpose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    W.shift_transpose_comm μ ν]
  abel

lemma ite_and_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℝ) else 0) = (if q then 1 else 0) * (if p then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

omit [Fintype V] in
/-- The row of the curl in the differences. -/
lemma curlMat_eq (x x' : V) (pl : Plane) (μ : Fin 4) :
    ((curlMat mv (x, pl) (x', μ) : ℤ) : ℝ) =
      (if μ = pl.1.2 then 1 else 0) * dif mv pl.1.1 x x' -
        (if μ = pl.1.1 then 1 else 0) * dif mv pl.1.2 x x' := by
  unfold curlMat
  push_cast
  simp only [dif_apply, Prod.mk.injEq, ite_and_mul]
  ring

include W in
/-- **THE LAPLACIAN OF THE LINKS.** The curl and the gradient together give the Laplacian of the
places in each of the four directions. -/
theorem hodge :
    ((curlMat mv).map (Int.cast : ℤ → ℝ))ᵀ * (curlMat mv).map (Int.cast : ℤ → ℝ) +
        grad mv * (grad mv)ᵀ = Matrix.blockDiagonal fun _ : Fin 4 ↦ lap mv := by
  ext ⟨x, μ⟩ ⟨x', μ'⟩
  let q : Fin 4 → Fin 4 → ℝ := fun α β ↦ ((dif mv α)ᵀ * dif mv β) x x'
  have hq : ∀ α β, ∑ z, dif mv α z x * dif mv β z x' = q α β := fun α β ↦ by
    simp only [q, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : (((curlMat mv).map (Int.cast : ℤ → ℝ))ᵀ * (curlMat mv).map (Int.cast : ℤ → ℝ))
      (x, μ) (x', μ') = ∑ pl : Plane,
        ((if μ = pl.1.2 then 1 else 0) * (if μ' = pl.1.2 then 1 else 0) * q pl.1.1 pl.1.1 -
          (if μ = pl.1.2 then 1 else 0) * (if μ' = pl.1.1 then 1 else 0) * q pl.1.1 pl.1.2 -
          (if μ = pl.1.1 then 1 else 0) * (if μ' = pl.1.2 then 1 else 0) * q pl.1.2 pl.1.1 +
          (if μ = pl.1.1 then 1 else 0) * (if μ' = pl.1.1 then 1 else 0) * q pl.1.2 pl.1.2) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pl _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply, curlMat_eq]
    simp only [← hq, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have h2 : (grad mv * (grad mv)ᵀ) (x, μ) (x', μ') = q μ' μ := by
    have h3 : (grad mv * (grad mv)ᵀ) (x, μ) (x', μ') = (dif mv μ * (dif mv μ')ᵀ) x x' := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, grad]
    exact h3.trans (congrFun (congrFun (W.dif_transpose_comm μ μ') x) x')
  have h4 : lap mv x x' = ∑ ρ, q ρ ρ := by
    unfold lap
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ ↦ hq ρ ρ
  rw [Matrix.add_apply, h1, h2, plane_identity q μ μ', Matrix.blockDiagonal_apply]
  change (if μ = μ' then ∑ ρ, q ρ ρ else 0) = if μ = μ' then lap mv x x' else 0
  rw [h4]

include W in
lemma grad_mul_const : (grad mv)ᵀ * constMat V = 0 := by
  ext y j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.zero_apply]
  simp only [Matrix.transpose_apply, grad, constMat, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, dif_apply]
  rw [Finset.sum_sub_distrib, W.sum_mv j (fun x ↦ if y = x then (1 : ℝ) else 0), sub_self]

include W in
lemma curl_mul_grad : (curlMat mv).map (Int.cast : ℤ → ℝ) * grad mv = 0 := by
  ext p y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 := sum_curlMat (mv := mv)
    (fun e : V × Fin 4 ↦ (if y = mv e.2 e.1 then (1 : ℝ) else 0) - (if y = e.1 then 1 else 0)) p
  rw [W.curl_grad (fun x ↦ if y = x then (1 : ℝ) else 0)] at h1
  refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) h1
  exact congrArg (fun t : ℝ ↦ ((curlMat mv p e : ℤ) : ℝ) * t) (dif_apply mv e.2 e.1 y)

/-- The windings, read in a basis of the walks that come home. -/
def windMat (b : Module.Basis (Fin 4) ℤ W.home) : Matrix (V × Fin 4) (Fin 4) ℤ := fun e i ↦
  b.coord i (W.wind e.1 e.2)

lemma curl_mul_wind (b : Module.Basis (Fin 4) ℤ W.home) :
    (curlMat mv).map (Int.cast : ℤ → ℝ) * (W.windMat b).map (Int.cast : ℤ → ℝ) = 0 := by
  ext p i
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 := sum_curlMat (mv := mv) (fun e : V × Fin 4 ↦
    ((Algebra.linearMap ℤ ℝ) ∘ₗ b.coord i) (W.wind e.1 e.2)) p
  rw [W.curl_hom] at h1
  refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) h1
  simp [windMat]

/-! ## The determinant of the windings -/

omit [DecidableEq V] in
/-- The sum of the windings over the links of one direction is `v` steps along it. -/
lemma sum_wind (j : Fin 4) :
    ((∑ x, W.wind x j : W.home) : Fin 4 → ℤ) = Fintype.card V • (Pi.single j 1 : Fin 4 → ℤ) := by
  rw [Submodule.coe_sum]
  have h1 : ∀ x, ((W.wind x j : W.home) : Fin 4 → ℤ) =
      W.back x + Pi.single j 1 - W.back (mv j x) := fun _ ↦ rfl
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, W.sum_mv j W.back, add_sub_cancel_left,
    Finset.sum_const, Finset.card_univ]

/-- The winding numbers of the constant fields. -/
def periodMat (b : Module.Basis (Fin 4) ℤ W.home) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦
  b.coord i (∑ x, W.wind x j)

omit [DecidableEq V] in
lemma wind_mul_const (b : Module.Basis (Fin 4) ℤ W.home) :
    ((W.windMat b).map (Int.cast : ℤ → ℝ))ᵀ * constMat V =
      (W.periodMat b).map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, Matrix.map_apply, constMat, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, windMat, periodMat, map_sum, Int.cast_sum]

omit [DecidableEq V] in
/-- **THE DETERMINANT OF THE WINDINGS OF THE CONSTANT FIELDS.** -/
theorem det_periodMat_sq (b : Module.Basis (Fin 4) ℤ W.home) :
    (W.periodMat b).det ^ 2 = (Fintype.card V : ℤ) ^ 6 := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := fun a i ↦ (b i : Fin 4 → ℤ) a
  have h1 : A * W.periodMat b = (Fintype.card V : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext a j
    have h2 : ∑ i, b.coord i (∑ x, W.wind x j) • (b i : Fin 4 → ℤ) =
        ((∑ x, W.wind x j : W.home) : Fin 4 → ℤ) := by
      have h3 : ∑ i, b.repr (∑ x, W.wind x j) i • b i = ∑ x, W.wind x j := b.sum_repr _
      refine Eq.trans ?_ (congrArg (fun l : W.home ↦ (l : Fin 4 → ℤ)) h3)
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    have h4 := congrFun h2 a
    rw [W.sum_wind, Finset.sum_apply] at h4
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.single_apply] at h4 ⊢
    rw [← h4]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h5 : A.det.natAbs = Fintype.card V := by
    have h6 := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin 4)) W.home b
    rw [W.card_quotient, Pi.basisFun_det] at h6
    have h7 : A.det = Matrix.detRowAlternating (((↑) : W.home → Fin 4 → ℤ) ∘ b) := by
      rw [← Matrix.det_transpose]
      rfl
    rw [h7]
    exact h6
  have h8 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h8
  have h9 : A.det ^ 2 = (Fintype.card V : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq A.det, h5]
  have : Nonempty V := ⟨W.place 0⟩
  have hv : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h10 : (Fintype.card V : ℤ) ^ 2 * (W.periodMat b).det ^ 2 =
      (Fintype.card V : ℤ) ^ 2 * (Fintype.card V : ℤ) ^ 6 := by
    calc (Fintype.card V : ℤ) ^ 2 * (W.periodMat b).det ^ 2
        = (A.det * (W.periodMat b).det) ^ 2 := by rw [mul_pow, h9]
      _ = _ := by rw [h8]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hv) h10

/-! ## The determinant with a root -/

/-- The Laplacian with a root, and the Laplacian with the constant wave lifted. -/
lemma det_lap_add_ones (o : V) :
    (lap mv + (ones V)ᵀ * ones V).det = (Fintype.card V : ℝ) * (rooted mv o).det := by
  have h1 : (1 + (ones V - root o)ᵀ * ones V) * rooted mv o = lap mv + (ones V)ᵀ * ones V := by
    unfold rooted
    have h2 : ones V * (root o)ᵀ = 1 := by
      ext u u'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp [ones, root]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_add, ones_mul_lap, zero_add,
      ← Matrix.mul_assoc (ones V), h2, Matrix.one_mul, Matrix.transpose_sub, Matrix.sub_mul]
    abel
  have h3 : (1 + (ones V - root o)ᵀ * ones V).det = (Fintype.card V : ℝ) := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply]
    simp [ones, root, Finset.sum_sub_distrib]
  rw [← h1, Matrix.det_mul, h3]

include W in
/-- The determinant with a root does not vanish. -/
lemma det_rooted_ne_zero (o : V) : (rooted mv o).det ≠ 0 := by
  intro h0
  have h1 : (lap mv + (ones V)ᵀ * ones V).det = 0 := by
    rw [det_lap_add_ones o, h0, mul_zero]
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
  have h2 : (grad mv *ᵥ g) ⬝ᵥ (grad mv *ᵥ g) + (ones V *ᵥ g) ⬝ᵥ (ones V *ᵥ g) = 0 := by
    rw [mulVec_dot_self (grad mv), mulVec_dot_self (ones V), ← dotProduct_add, ← Matrix.add_mulVec]
    change g ⬝ᵥ ((lap mv + (ones V)ᵀ * ones V) *ᵥ g) = 0
    rw [hg, dotProduct_zero]
  have h4 : 0 ≤ (grad mv *ᵥ g) ⬝ᵥ (grad mv *ᵥ g) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h5 : 0 ≤ (ones V *ᵥ g) ⬝ᵥ (ones V *ᵥ g) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h6d : (grad mv *ᵥ g) ⬝ᵥ (grad mv *ᵥ g) = 0 := by linarith
  have h7d : (ones V *ᵥ g) ⬝ᵥ (ones V *ᵥ g) = 0 := by linarith
  have h6 : ∑ e, (grad mv *ᵥ g) e * (grad mv *ᵥ g) e = 0 := h6d
  have h7 : ∑ u, (ones V *ᵥ g) u * (ones V *ᵥ g) u = 0 := h7d
  have h8 : ∀ e : V × Fin 4, g (mv e.2 e.1) - g e.1 = 0 := fun e ↦ by
    have h9 := mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun e _ ↦ mul_self_nonneg ((grad mv *ᵥ g) e))).mp h6 e (Finset.mem_univ e))
    have h10 : (grad mv *ᵥ g) e = g (mv e.2 e.1) - g e.1 := by
      simp [Matrix.mulVec, dotProduct, grad, dif_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← h10, h9]
  have h11 : ∑ x, g x = 0 := by
    have h12 := mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ mul_self_nonneg ((ones V *ᵥ g) u))).mp h7 () (Finset.mem_univ ()))
    simpa [Matrix.mulVec, dotProduct, ones] using h12
  obtain ⟨_, hconst⟩ := W.eq_zero_of_closed_eq (0 : W.home →ₗ[ℤ] ℝ) g fun x μ ↦ by
    rw [LinearMap.zero_apply, zero_add]; exact h8 (x, μ)
  refine hg0 (funext fun x ↦ ?_)
  have h13 : (Fintype.card V : ℝ) * g (W.place 0) = 0 := by
    rw [← h11, Finset.sum_congr rfl fun x _ ↦ hconst x, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have : Nonempty V := ⟨x⟩
  have hv : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hconst x]
  exact (mul_eq_zero.mp h13).resolve_left hv

end Walk

/-! ## An integer basis of the link fields -/

section Unimodular

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- An integer matrix that is one to one and onto has an integer inverse. -/
lemma exists_inverse (U : Matrix a b ℤ) (hi : ∀ v, U *ᵥ v = 0 → v = 0)
    (hs : ∀ w, ∃ v, U *ᵥ v = w) : ∃ U' : Matrix b a ℤ, U * U' = 1 ∧ U' * U = 1 := by
  have hbij : Function.Bijective (Matrix.toLin' U) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ hi v ?_, fun w ↦ ?_⟩
    · rwa [Matrix.toLin'_apply] at hv
    · obtain ⟨v, hv⟩ := hs w
      exact ⟨v, by rw [Matrix.toLin'_apply, hv]⟩
  let e : (b → ℤ) ≃ₗ[ℤ] (a → ℤ) := LinearEquiv.ofBijective (Matrix.toLin' U) hbij
  have h1 : Matrix.toLin' U ∘ₗ e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun w ↦ e.apply_symm_apply w
  have h2 : e.symm.toLinearMap ∘ₗ Matrix.toLin' U = LinearMap.id :=
    LinearMap.ext fun w ↦ e.symm_apply_apply w
  have h3 : LinearMap.toMatrix' (Matrix.toLin' U) = U := LinearMap.toMatrix'_toLin' U
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩
  · have h4 := LinearMap.toMatrix'_comp (Matrix.toLin' U) e.symm.toLinearMap
    rw [h1, h3, LinearMap.toMatrix'_id] at h4
    exact h4.symm
  · have h4 := LinearMap.toMatrix'_comp e.symm.toLinearMap (Matrix.toLin' U)
    rw [h2, h3, LinearMap.toMatrix'_id] at h4
    exact h4.symm

/-- A change of basis over the integers does not change the determinant of a form. -/
lemma det_form {U : Matrix a b ℤ} {U' : Matrix b a ℤ} (h1 : U * U' = 1) (h2 : U' * U = 1)
    (M : Matrix a a ℝ) :
    ((U.map (Int.cast : ℤ → ℝ))ᵀ * M * U.map (Int.cast : ℤ → ℝ)).det = M.det := by
  have h1' : U.map (Int.cast : ℤ → ℝ) * U'.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_cast_mul, h1, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have h2' : U'.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_cast_mul, h2, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have h3 : (U.map (Int.cast : ℤ → ℝ))ᵀ * (U'.map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, h2', Matrix.transpose_one]
  have h4 : (U'.map (Int.cast : ℤ → ℝ))ᵀ * (U.map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1', Matrix.transpose_one]
  have h5 : (U * Uᵀ).det * (U'ᵀ * U').det = 1 := by
    rw [← Matrix.det_mul]
    have h6 : U * Uᵀ * (U'ᵀ * U') = 1 := by
      calc U * Uᵀ * (U'ᵀ * U') = U * (Uᵀ * U'ᵀ) * U' := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one, Matrix.mul_one, h1]
    rw [h6, Matrix.det_one]
  have h7 : (U.map (Int.cast : ℤ → ℝ) * (U.map (Int.cast : ℤ → ℝ))ᵀ).det =
      (((U * Uᵀ).det : ℤ) : ℝ) := by
    have h8 : U.map (Int.cast : ℤ → ℝ) * (U.map (Int.cast : ℤ → ℝ))ᵀ =
        (U * Uᵀ).map (Int.cast : ℤ → ℝ) := by
      rw [map_cast_mul, Matrix.transpose_map]
    rw [h8]
    exact ((Int.castRingHom ℝ).map_det (U * Uᵀ)).symm
  have h9 : 0 ≤ (U.map (Int.cast : ℤ → ℝ) * (U.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    have h10 := Matrix.posSemidef_self_mul_conjTranspose (U.map (Int.cast : ℤ → ℝ))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h10
    exact h10.det_nonneg
  have h11 : (U * Uᵀ).det = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h5 with h | h
    · exact h
    · rw [h7, h] at h9
      norm_num at h9
  rw [Matrix.mul_assoc, Matrix.det_comm' h3 h4, Matrix.mul_assoc, Matrix.det_mul, h7, h11,
    Int.cast_one, mul_one]

end Unimodular

namespace Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {mv : Fin 4 → V → V} (W : Walk mv)

/-- The gradient with integer entries. -/
def gradZ (mv : Fin 4 → V → V) : Matrix (V × Fin 4) V ℤ := fun e y ↦
  (if y = mv e.2 e.1 then 1 else 0) - (if y = e.1 then 1 else 0)

/-- The row of the root, with integer entries. -/
def rootZ (o : V) : Matrix Unit V ℤ := fun _ y ↦ if y = o then 1 else 0

/-- The integer basis: gradients, windings and a complement, with one row for the root. -/
def basisMat (b : Module.Basis (Fin 4) ℤ W.home) {m : ℕ} (S : Matrix (V × Fin 4) (Fin m) ℤ) :
    Matrix ((V × Fin 4) ⊕ Unit) ((V ⊕ Fin 4) ⊕ Fin m) ℤ :=
  Matrix.fromCols
    (Matrix.fromBlocks (gradZ mv) (W.windMat b) (rootZ (W.place 0)) 0)
    (Matrix.fromRows S 0)

lemma basisMat_mulVec_inl (b : Module.Basis (Fin 4) ℤ W.home) {m : ℕ}
    (S : Matrix (V × Fin 4) (Fin m) ℤ) (t : (V ⊕ Fin 4) ⊕ Fin m → ℤ) (e : V × Fin 4) :
    (W.basisMat b S *ᵥ t) (Sum.inl e) =
      (∑ i, b.coord i (W.wind e.1 e.2) * t (Sum.inl (Sum.inr i)) +
        (t (Sum.inl (Sum.inl (mv e.2 e.1))) - t (Sum.inl (Sum.inl e.1)))) +
      ∑ j, S e j * t (Sum.inr j) := by
  simp only [basisMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromRows_apply_inl, windMat, gradZ, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma basisMat_mulVec_inr (b : Module.Basis (Fin 4) ℤ W.home) {m : ℕ}
    (S : Matrix (V × Fin 4) (Fin m) ℤ) (t : (V ⊕ Fin 4) ⊕ Fin m → ℤ) (u : Unit) :
    (W.basisMat b S *ᵥ t) (Sum.inr u) = t (Sum.inl (Sum.inl (W.place 0))) := by
  simp only [basisMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromRows_apply_inr, rootZ, Matrix.zero_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]

/-- The homomorphism of the walks that come home with the values `c` on a basis. -/
def homOf (b : Module.Basis (Fin 4) ℤ W.home) (c : Fin 4 → ℤ) : W.home →ₗ[ℤ] ℤ :=
  ∑ i, c i • b.coord i

omit [Fintype V] [DecidableEq V] in
lemma homOf_apply (b : Module.Basis (Fin 4) ℤ W.home) (c : Fin 4 → ℤ) (l : W.home) :
    W.homOf b c l = ∑ i, b.coord i l * c i := by
  unfold homOf
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- **AN INTEGER BASIS OF THE LINK FIELDS.** Gradients, windings and a complement of the closed
fields, with one more row for the root, have an integer inverse. -/
theorem exists_inverse_basisMat (b : Module.Basis (Fin 4) ℤ W.home) {m : ℕ}
    {B : Matrix (V × Plane) (Fin m) ℤ} {P : Matrix (Fin m) (V × Fin 4) ℤ}
    {S : Matrix (V × Fin 4) (Fin m) ℤ} (hD : curlMat mv = B * P) (hS : P * S = 1)
    (hB : ∀ v : Fin m → ℤ, B *ᵥ v = 0 → v = 0) :
    ∃ U' : Matrix ((V ⊕ Fin 4) ⊕ Fin m) ((V × Fin 4) ⊕ Unit) ℤ,
      W.basisMat b S * U' = 1 ∧ U' * W.basisMat b S = 1 := by
  have hBS : B = curlMat mv * S := by rw [hD, Matrix.mul_assoc, hS, Matrix.mul_one]
  have hcurl : ∀ (k : V × Fin 4 → ℤ) (p : V × Plane),
      (curlMat mv *ᵥ k) p = curl mv k p.1 p.2.1.1 p.2.1.2 := fun k p ↦ by
    have h := sum_curlMat (mv := mv) k p
    simpa [Matrix.mulVec, dotProduct] using h
  refine exists_inverse _ (fun t ht ↦ ?_) (fun w ↦ ?_)
  · -- one to one
    let y : Fin m → ℤ := fun j ↦ t (Sum.inr j)
    let c : Fin 4 → ℤ := fun i ↦ t (Sum.inl (Sum.inr i))
    let f : V → ℤ := fun x ↦ t (Sum.inl (Sum.inl x))
    have h1 : ∀ e : V × Fin 4, (W.homOf b c (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)) +
        (S *ᵥ y) e = 0 := fun e ↦ by
      have h2 := congrFun ht (Sum.inl e)
      rw [W.basisMat_mulVec_inl] at h2
      rw [W.homOf_apply]
      exact h2
    have h3 : S *ᵥ y = fun e ↦ 0 - (W.homOf b c (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)) :=
      funext fun e ↦ by rw [zero_sub]; exact eq_neg_of_add_eq_zero_right (h1 e)
    have h4 : B *ᵥ y = 0 := by
      funext p
      rw [hBS, ← Matrix.mulVec_mulVec, hcurl, h3,
        curl_sub (fun _ ↦ (0 : ℤ)) (fun e : V × Fin 4 ↦
          W.homOf b c (W.wind e.1 e.2) + (f (mv e.2 e.1) - f e.1)),
        curl_add (fun e : V × Fin 4 ↦ W.homOf b c (W.wind e.1 e.2))
          (fun e ↦ f (mv e.2 e.1) - f e.1), W.curl_hom, W.curl_grad]
      simp [curl]
    have hy : y = 0 := hB y h4
    have h5 : ∀ x μ, W.homOf b c (W.wind x μ) + (f (mv μ x) - f x) = 0 := fun x μ ↦ by
      have h6 := h1 (x, μ)
      rw [hy, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at h6
      exact h6
    obtain ⟨hh, hconst⟩ := W.eq_zero_of_closed_eq (W.homOf b c) f h5
    have hroot : f (W.place 0) = 0 := by
      have h7 := congrFun ht (Sum.inr ())
      rw [W.basisMat_mulVec_inr] at h7
      exact h7
    have hc : ∀ i, c i = 0 := fun i ↦ by
      have h8 := LinearMap.congr_fun hh (b i)
      rw [W.homOf_apply, LinearMap.zero_apply] at h8
      simpa [Module.Basis.coord_apply, Finsupp.single_apply] using h8
    funext s
    rcases s with (x | i) | j
    · exact (hconst x).trans hroot
    · exact hc i
    · exact congrFun hy j
  · -- onto
    let k : V × Fin 4 → ℤ := fun e ↦ w (Sum.inl e)
    let y : Fin m → ℤ := P *ᵥ k
    have h1 : ∀ x μ ν, curl mv (fun e ↦ k e - (S *ᵥ y) e) x μ ν = 0 :=
      closed_of_lt fun x μ ν h ↦ by
        have h2 := hcurl k (x, ⟨(μ, ν), h⟩)
        have h3 := hcurl (S *ᵥ y) (x, ⟨(μ, ν), h⟩)
        rw [Matrix.mulVec_mulVec, ← hBS] at h3
        rw [hD, ← Matrix.mulVec_mulVec] at h2
        rw [curl_sub]
        exact sub_eq_zero.mpr (h2.symm.trans h3)
    obtain ⟨h, f₀, hdec⟩ := W.closed_eq _ h1
    let f : V → ℤ := fun x ↦ f₀ x - f₀ (W.place 0) + w (Sum.inr ())
    refine ⟨Sum.elim (Sum.elim f fun i ↦ h (b i)) y, funext fun s ↦ ?_⟩
    rcases s with e | ⟨⟩
    · rw [W.basisMat_mulVec_inl]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h4 : ∑ i, b.coord i (W.wind e.1 e.2) * h (b i) = h (W.wind e.1 e.2) := by
        conv_rhs => rw [← b.sum_repr (W.wind e.1 e.2)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
      have h5 : k e - (S *ᵥ y) e = h (W.wind e.1 e.2) + (f₀ (mv e.2 e.1) - f₀ e.1) := hdec e.1 e.2
      have h6 : ∑ j, S e j * y j = (S *ᵥ y) e := rfl
      rw [h4, h6]
      change h (W.wind e.1 e.2) + ((f₀ (mv e.2 e.1) - f₀ (W.place 0) + w (Sum.inr ())) -
        (f₀ e.1 - f₀ (W.place 0) + w (Sum.inr ()))) + (S *ᵥ y) e = k e
      linarith
    · rw [W.basisMat_mulVec_inr]
      change f₀ (W.place 0) - f₀ (W.place 0) + w (Sum.inr ()) = w (Sum.inr ())
      rw [sub_self, zero_add]

local notation "cst" => (Int.cast : ℤ → ℝ)

/-- **THE LATTICE OF THE FLUXES OF A BOX.** Let `v` be the number of the places of the box and `T`
the determinant of its Laplacian with a root. The curl is `B P` with integer matrices, `P` with an
integer right inverse, the angles of `B` whole only at whole points, `B` with `3 (v - 1)` columns,
and `det (Bᵀ B) · v = T²`. -/
theorem flux_lattice :
    ∃ (m : ℕ) (B : Matrix (V × Plane) (Fin m) ℤ) (P : Matrix (Fin m) (V × Fin 4) ℤ)
      (S : Matrix (V × Fin 4) (Fin m) ℤ), curlMat mv = B * P ∧ P * S = 1 ∧ Whole B ∧
        m + 3 = 3 * Fintype.card V ∧
        (gram B).det * Fintype.card V = (rooted mv (W.place 0)).det ^ 2 := by
  obtain ⟨b⟩ := W.exists_basis
  obtain ⟨m, B, P, S, hD, hS, hB⟩ := exists_factorization (curlMat mv)
  obtain ⟨U', hU1, hU2⟩ := W.exists_inverse_basisMat b hD hS hB
  refine ⟨m, B, P, S, hD, hS, W.whole hD hS hB, ?_, ?_⟩
  · have h1 := Matrix.square_of_invertible _ _ hU1 hU2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  · let Dr : Matrix (V × Plane) (V × Fin 4) ℝ := (curlMat mv).map cst
    let Kr : Matrix ((V × Fin 4) ⊕ Unit) (V ⊕ Fin 4) ℝ :=
      Matrix.fromBlocks (grad mv) ((W.windMat b).map cst) (root (W.place 0)) 0
    let Sr : Matrix ((V × Fin 4) ⊕ Unit) (Fin m) ℝ := Matrix.fromRows (S.map cst) 0
    let Dt : Matrix (V × Plane) ((V × Fin 4) ⊕ Unit) ℝ := Matrix.fromCols Dr 0
    let Jt : Matrix ((V × Fin 4) ⊕ Unit) (V ⊕ Fin 4) ℝ :=
      Matrix.fromBlocks (grad mv) (constMat V) (ones V) 0
    have hUr : (W.basisMat b S).map cst = Matrix.fromCols Kr Sr := by
      ext (e | u) ((y | i) | j)
      · simp [basisMat, Kr, gradZ, grad, dif_apply]
      · simp [basisMat, Kr]
      · simp [basisMat, Sr]
      · simp [basisMat, Kr, root, rootZ]
      · simp [basisMat, Kr]
      · simp [basisMat, Sr]
    have hBr : Dr * S.map cst = B.map cst := by
      have h1 : B = curlMat mv * S := by rw [hD, Matrix.mul_assoc, hS, Matrix.mul_one]
      rw [h1]
      exact (map_cast_mul (curlMat mv) S).symm
    have hDK : Dt * Kr = 0 := by
      have h1 : Dr * grad mv = 0 := W.curl_mul_grad
      have h2 : Dr * (W.windMat b).map cst = 0 := W.curl_mul_wind b
      simp only [Dt, Kr, Matrix.fromCols_mul_fromBlocks, h1, h2, Matrix.zero_mul, add_zero]
      ext p (y | i) <;> simp
    have hDS : Dt * Sr = B.map cst := by
      simp only [Dt, Sr, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
      exact hBr
    let Y : Matrix (V ⊕ Fin 4) (V ⊕ Fin 4) ℝ := Krᵀ * Jt
    let Z : Matrix (Fin m) (V ⊕ Fin 4) ℝ := Srᵀ * Jt
    -- the form in the new basis
    have hform : ((W.basisMat b S).map cst)ᵀ * (Dtᵀ * Dt + Jt * Jtᵀ) * (W.basisMat b S).map cst =
        Matrix.fromBlocks Y 0 Z 1 * Matrix.fromBlocks Yᵀ Zᵀ 0 (gram B) := by
      rw [hUr, Matrix.transpose_fromCols]
      have h1 : Matrix.fromRows Krᵀ Srᵀ * (Dtᵀ * Dt + Jt * Jtᵀ) * Matrix.fromCols Kr Sr =
          (Matrix.fromRows Krᵀ Srᵀ * Dtᵀ) * (Dt * Matrix.fromCols Kr Sr) +
            (Matrix.fromRows Krᵀ Srᵀ * Jt) * (Jtᵀ * Matrix.fromCols Kr Sr) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have h2 : Dt * Matrix.fromCols Kr Sr = Matrix.fromCols 0 (B.map cst) := by
        rw [Matrix.mul_fromCols, hDK, hDS]
      have h3 : Matrix.fromRows Krᵀ Srᵀ * Dtᵀ = Matrix.fromRows 0 (B.map cst)ᵀ := by
        rw [Matrix.fromRows_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hDK, hDS,
          Matrix.transpose_zero]
      have h4 : Matrix.fromRows Krᵀ Srᵀ * Jt = Matrix.fromRows Y Z := Matrix.fromRows_mul _ _ _
      have h5 : Jtᵀ * Matrix.fromCols Kr Sr = Matrix.fromCols Yᵀ Zᵀ := by
        rw [Matrix.mul_fromCols]
        simp only [Y, Z, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [h1, h2, h3, h4, h5, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols,
        Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, zero_add, add_zero]
      rw [add_comm (Z * Zᵀ)]
      rfl
    have hY : Y.det = (rooted mv (W.place 0)).det * (((W.periodMat b).det : ℤ) : ℝ) := by
      have h1 : Y = Matrix.fromBlocks (rooted mv (W.place 0)) 0
          (((W.windMat b).map cst)ᵀ * grad mv) ((W.periodMat b).map cst) := by
        simp only [Y, Kr, Jt, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
        rw [W.grad_mul_const, W.wind_mul_const b]
        rfl
      rw [h1, Matrix.det_fromBlocks_zero₁₂]
      congr 1
      exact ((Int.castRingHom ℝ).map_det (W.periodMat b)).symm
    have hM : (Dtᵀ * Dt + Jt * Jtᵀ).det =
        (lap mv + (ones V)ᵀ * ones V).det ^ 4 * Fintype.card V := by
      have h1 : Dtᵀ * Dt + Jt * Jtᵀ = Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin 4 ↦ lap mv + (ones V)ᵀ * ones V) 0 0
          (ones V * (ones V)ᵀ) := by
        have h2 : constMat V * (constMat V)ᵀ =
            Matrix.blockDiagonal fun _ : Fin 4 ↦ (ones V)ᵀ * ones V := by
          ext ⟨x, μ⟩ ⟨x', μ'⟩
          rw [Matrix.mul_apply, Matrix.blockDiagonal_apply]
          have h5 : ((ones V)ᵀ * ones V) x x' = 1 := by simp [ones, Matrix.mul_apply]
          change ∑ j, (if μ = j then (1 : ℝ) else 0) * (if μ' = j then (1 : ℝ) else 0) =
            if μ = μ' then ((ones V)ᵀ * ones V) x x' else 0
          rw [h5]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact if_congr eq_comm rfl rfl
        have h3 : Drᵀ * Dr + (grad mv * (grad mv)ᵀ + constMat V * (constMat V)ᵀ) =
            Matrix.blockDiagonal fun _ : Fin 4 ↦ lap mv + (ones V)ᵀ * ones V := by
          have h4 : Drᵀ * Dr + grad mv * (grad mv)ᵀ =
              Matrix.blockDiagonal fun _ : Fin 4 ↦ lap mv := W.hodge
          rw [← add_assoc, h4, h2]
          exact (Matrix.blockDiagonal_add (fun _ ↦ lap mv) fun _ ↦ (ones V)ᵀ * ones V).symm
        simp only [Dt, Jt, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
          Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.fromBlocks_add, zero_add]
        rw [h3, grad_mul_ones, ones_mul_grad]
      rw [h1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal,
        Matrix.det_unique (ones V * (ones V)ᵀ),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp [ones, Matrix.mul_apply]
    have hdet := det_form hU1 hU2 (Dtᵀ * Dt + Jt * Jtᵀ)
    rw [hform, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_transpose, Matrix.det_one, mul_one, hM, hY, det_lap_add_ones (W.place 0)]
      at hdet
    have hper : (((W.periodMat b).det : ℤ) : ℝ) ^ 2 = (Fintype.card V : ℝ) ^ 6 := by
      exact_mod_cast W.det_periodMat_sq b
    have hT := W.det_rooted_ne_zero (W.place 0)
    have : Nonempty V := ⟨W.place 0⟩
    have hv : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    set T : ℝ := (rooted mv (W.place 0)).det
    set v : ℝ := (Fintype.card V : ℝ)
    set D₀ : ℝ := (((W.periodMat b).det : ℤ) : ℝ)
    set g : ℝ := (gram B).det
    have h1 : T ^ 2 * v ^ 5 * (g * v) = T ^ 2 * v ^ 5 * T ^ 2 := by
      have h2 : T ^ 2 * D₀ ^ 2 * g = (v * T) ^ 4 * v := by rw [← hdet]; ring
      rw [hper] at h2
      linear_combination h2
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 5 hv)) h1

end Walk

end

end Aperanton.FluxLatticeOfABox4D
