/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D

/-!
# Repairs at isolated places leave a region clean or untouched

Namespace `Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D`.

## What it binds

`cubeRepair`, `cubeRepair_plaquette_le`, `cubeRepair_plaquette_inside`, `cubeRepair_congr`,
`CleanSurface`, `ConjLength` (the repair of a fine field in one cube); `repairList`, `markWeight`,
`markWeight_ne_zero` (the kernel that repairs first); `siteInfDist`, the largest coordinate distance
on a torus, and `torusCoordDist`.

## What it holds

1. THE CUBE ABOUT A SITE: `cubeCorner`; the cube of the half side `b` about `x` is the ball of the
   radius `b` (`val_from_corner`, `siteInfDist_le_iff`, `relCoord_cubeCorner_le`,
   `dist_le_of_inside`), its sides are at the distance `b` (`dist_of_side`), and what is nearer is
   inside (`relCoord_lt_of_near`).
2. ISOLATED PLACES: `Isolated`: a place that asks for a repair such that every marked place within
   `q` of it lies within `s`. For `2 s ≤ q` isolated places within `q` of each other form groups
   (`friends`, `mem_friends`, `friends_eq`); `centres` holds one place of each group
   (`choice_mem_friends`, `mem_centres`, `isolated_of_mem_centres`, `exists_centre`), and two
   centres are farther than `q` apart (`centres_far`). No chain of places is followed.
3. THE REPAIRS OF FAR CUBES ACT ONE BY ONE: `repairAt` (`repairAt_outside`, `repairAt_inside`,
   `holonomy_congr`, `dist_of_corner`, `repairAt_near`, `repairAt_off`).
4. THE FIELD AFTER THE REPAIRS: `repairedField`: a link far from the places that ask is kept
   (`repairedField_eq_of_far`); the surface of each cube holds no mark (`cleanSurface_of_isolated`),
   so no plaquette grows by more than `17 (2 (s + 1))² ε`, `ε` the bound of the unmarked ones
   (`repairedField_le`), and within `s` of a centre the field is flat (`repairedField_flat`).
   A REGION IS CLEAN OR UNTOUCHED (`clean_or_untouched`): if the marked places within `R` of a site
   lie within `ρ` of it, `2 ρ ≤ q`, `ρ + q ≤ R`, then either no link of the region is changed, and
   for `2 ρ ≤ s` no place of it asks for a repair, or every plaquette of the region is at most
   `(1 + 17 (2 (s + 1))²) r'`, `r'` the bound of the unmarked ones.
5. THE RULE FROM MARKS OF TWO KINDS: `askPlaces`, `allPlaces`, `askPlaces_subset`, `cubesOf`,
   `repairList_cubesOf`, `cubesOf_empty`; with the chances `Thresholds` (a repair is asked for
   surely above `r` and never below `r / 2`, a mark is set surely above `r'` and never below
   `r' / 2`) every draw that can occur has these properties (`le_of_notMem_askPlaces`,
   `le_of_notMem_allPlaces`, `lt_of_mem_askPlaces`, `lt_of_mem_allPlaces`): a link is changed only
   within `s + 1` of a plaquette above `r / 2` (`drawn_eq_of_far`), and a region whose plaquettes
   above `r' / 2` lie close together is clean or untouched (`drawn_clean_or_untouched`).

## From which hypotheses

`2 (s + 1) + 1 < N μ`, `2 s + 4 ≤ q`, a length `f` on the group that conjugations keep, `r' ≤ r`.
No measure enters; the statements hold for every field and every draw of the marks with a chance
that is not zero.

## The names that this module holds

`cubeCorner`; `val_from_corner`; `siteInfDist_le_iff`; `relCoord_cubeCorner_le`; `dist_of_side`;
`dist_le_of_inside`; `relCoord_lt_of_near`; `Isolated`; `friends`; `mem_friends`; `friends_eq`;
`centres`; `choice_mem_friends`; `mem_centres`; `isolated_of_mem_centres`; `exists_centre`;
`centres_far`; `repairAt`; `repairAt_outside`; `repairAt_inside`; `holonomy_congr`;
`dist_of_corner`; `repairAt_near`; `repairAt_off`; `repairedField`; `repairedField_eq_of_far`;
`cleanSurface_of_isolated`; `repairedField_le`; `repairedField_flat`; `clean_or_untouched`;
`askPlaces`; `allPlaces`; `askPlaces_subset`; `cubesOf`; `repairList_cubesOf`; `cubesOf_empty`;
`Thresholds`; `le_of_notMem_askPlaces`; `le_of_notMem_allPlaces`; `lt_of_mem_askPlaces`;
`lt_of_mem_allPlaces`; `drawn_eq_of_far`; `drawn_clean_or_untouched`.

## The domain of the statement

Every torus of four dimensions, every group with such a length, every field.

## The proof

An isolated place has no marked place at a distance between `s + 1` and `q`, so the cube of the half
side `s + 1` about it has a surface without a mark. Two isolated places within `q` of each other are
within `s`, so to be within `q` is an equivalence on them, and one choice serves a group. A
plaquette near a cube is within `s + 2` of its centre, so for `2 s + 4 ≤ q` it is near no second
one. If a region holds a centre, all its marked places are within `2 ρ ≤ q` of the centre, so within
`s`, where the field is flat. If it holds none and `2 ρ ≤ s`, a place that asks for a repair would
be isolated.

## The constants at the values the hypotheses force

With `s = 34` the number `1 + 17 (2 (s + 1))²` is 83301. AGAINST THE QUANTITY IT IS DIVIDED BY: it
multiplies the lower threshold `r'`, so it asks `r' ≤ r / (8 · 83301)` for a repaired field that is
below `r / 8`.

## The controls

A field without a mark: no cube (`cubesOf_empty`), nothing is changed. One threshold in the place of
two: the bound after the repairs is above the mark. The forged claim says that a repaired region
keeps the bound `r'` of the unmarked plaquettes: it is false for a cube with a flux on its surface.

## The row

The count of the marked places of all levels (`PlaceLadder.sum_card_marks_le`) reads clusters by
chains of places and no field. Here the field after the repairs is read, at one level.

## The field it works towards

Statement H of the recursion for the chance of a rough place of a level at every outside
(`ANSWERS_AND_ROUTE.md`, "Statement H from root 2904 and the repair"), which the one-step theorem
(root 2900) reads as `hσ`, for the second premise of the end theorem of SU(2) (root 2769).
-/

set_option autoImplicit false

namespace Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D

noncomputable section

/-! ## Section 1. The cube about a site, in the distance of the torus -/

section Geometry

variable {N : Fin 4 → ℕ}

/-- **(1) `cubeCorner`.** The corner of the cube of the half side `b` about the site `x`. -/
def cubeCorner (b : ℕ) (x : Site4D N) : Site4D N := fun μ ↦ x μ - (b : ZMod (N μ))

/-- One coordinate: the coordinate from the corner against the distance from the centre. -/
theorem val_from_corner {n b : ℕ} [NeZero n] (hn : 2 * b < n) (u v : ZMod n) :
    ((v - (u - (b : ZMod n))).val ≤ 2 * b ↔ torusCoordDist n u v ≤ b) ∧
      ((v - (u - (b : ZMod n))).val = 0 ∨ (v - (u - (b : ZMod n))).val = 2 * b →
        torusCoordDist n u v = b) := by
  obtain ⟨d, hd⟩ : ∃ d : ZMod n, d = v - u := ⟨_, rfl⟩
  have e1 : v - (u - (b : ZMod n)) = d + (b : ZMod n) := by
    rw [hd]
    ring
  have e2 : u - v = -d := by
    rw [hd]
    ring
  have hb : (b : ZMod n).val = b := ZMod.val_natCast_of_lt (by omega)
  have hlt : d.val < n := ZMod.val_lt d
  have h1 : (d + (b : ZMod n)).val = (d.val + b) % n := by rw [ZMod.val_add, hb]
  have h2 : torusCoordDist n u v = min (-d).val d.val := by
    unfold torusCoordDist
    rw [e2, ← hd]
  rw [e1, h1, h2]
  by_cases h0 : d = 0
  · have k1 : d.val = 0 := by rw [h0, ZMod.val_zero]
    have k2 : (-d).val = 0 := by rw [h0, neg_zero, ZMod.val_zero]
    have k3 : (d.val + b) % n = b := by
      rw [k1, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [k3, k2, k1]
    refine ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, fun h ↦ by omega⟩
  · have k1 : d.val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero d).1 h)
    have k2 : (-d).val = n - d.val := by
      rw [ZMod.neg_val]
      exact ite_eq_right h0
    rw [k2]
    rcases lt_or_ge (d.val + b) n with h | h
    · rw [Nat.mod_eq_of_lt h]
      refine ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
    · have k3 : (d.val + b) % n = d.val + b - n := by
        rw [Nat.mod_eq_sub_mod h]
        exact Nat.mod_eq_of_lt (by omega)
      rw [k3]
      refine ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩

theorem siteInfDist_le_iff (x y : Site4D N) (b : ℕ) :
    siteInfDist x y ≤ b ↔ ∀ k, torusCoordDist (N k) (x k) (y k) ≤ b := by
  unfold siteInfDist
  rw [Finset.sup_le_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

variable [∀ μ, NeZero (N μ)] {b : ℕ}

/-- **(1) `relCoord_cubeCorner_le`.** The cube of the half side `b` about `x` is the ball of the
    radius `b` about `x`. -/
theorem relCoord_cubeCorner_le (hN : ∀ μ, 2 * b < N μ) (x y : Site4D N) :
    (∀ k, relCoord (cubeCorner b x) y k ≤ 2 * b) ↔ siteInfDist x y ≤ b := by
  rw [siteInfDist_le_iff]
  exact forall_congr' fun k ↦ (val_from_corner (hN k) (x k) (y k)).1

/-- A site of a side of the cube is at the distance `b` from the centre. -/
theorem dist_of_side (hN : ∀ μ, 2 * b < N μ) {x y : Site4D N}
    (h : ∀ k, relCoord (cubeCorner b x) y k ≤ 2 * b) {k : Fin 4}
    (hk : relCoord (cubeCorner b x) y k = 0 ∨ relCoord (cubeCorner b x) y k = 2 * b) :
    siteInfDist x y = b := by
  refine le_antisymm ((relCoord_cubeCorner_le hN x y).1 h) ?_
  have h1 : torusCoordDist (N k) (x k) (y k) = b := (val_from_corner (hN k) (x k) (y k)).2 hk
  have h2 : torusCoordDist (N k) (x k) (y k) ≤ siteInfDist x y :=
    Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist (N μ) (x μ) (y μ)) (Finset.mem_univ k)
  omega

theorem dist_le_of_inside (hN : ∀ μ, 2 * b < N μ) {x : Site4D N} {e : Link4D N}
    (h : InsideLink (cubeCorner b x) (2 * b) e) : siteInfDist x e.1 ≤ b :=
  (relCoord_cubeCorner_le hN x e.1).1 h.1

theorem relCoord_lt_of_near (hN : ∀ μ, 2 * b < N μ) {x y : Site4D N}
    (h : siteInfDist x y + 1 ≤ b) (k : Fin 4) : relCoord (cubeCorner b x) y k < 2 * b := by
  have h0 := (relCoord_cubeCorner_le hN x y).2 (by omega)
  refine lt_of_le_of_ne (h0 k) fun h' ↦ ?_
  have h1 := dist_of_side hN h0 (Or.inr h')
  omega

end Geometry

/-! ## Section 2. Isolated places and their centres -/

section Places

variable {N : Fin 4 → ℕ}

/-- **(2) `Isolated`.** AN ISOLATED PLACE: a place of `A₁` such that every place of `A` within `q`
    of it lies within `s` of it. -/
def Isolated (s q : ℕ) (A₁ A : Finset (Site4D N)) (x : Site4D N) : Prop :=
  x ∈ A₁ ∧ ∀ y ∈ A, siteInfDist x y ≤ q → siteInfDist x y ≤ s

variable [∀ μ, NeZero (N μ)]

open Classical in
/-- The isolated places within `q` of a site. -/
def friends (s q : ℕ) (A₁ A : Finset (Site4D N)) (x : Site4D N) : Finset (Site4D N) :=
  Finset.univ.filter fun y ↦ Isolated s q A₁ A y ∧ siteInfDist x y ≤ q

theorem mem_friends {s q : ℕ} {A₁ A : Finset (Site4D N)} {x y : Site4D N} :
    y ∈ friends s q A₁ A x ↔ Isolated s q A₁ A y ∧ siteInfDist x y ≤ q := by
  classical
  unfold friends
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

/-- Two isolated places within `q` of each other have the same friends. -/
theorem friends_eq {s q : ℕ} {A₁ A : Finset (Site4D N)} (hq : 2 * s ≤ q) (hA : A₁ ⊆ A)
    {x x' : Site4D N} (hx : Isolated s q A₁ A x) (hx' : Isolated s q A₁ A x')
    (h : siteInfDist x x' ≤ q) : friends s q A₁ A x = friends s q A₁ A x' := by
  have h1 : siteInfDist x x' ≤ s := hx.2 x' (hA hx'.1) h
  have h1' : siteInfDist x' x ≤ s := by rwa [siteInfDist_symm]
  ext y
  rw [mem_friends, mem_friends]
  constructor
  · rintro ⟨hy, hd⟩
    have h2 := hx.2 y (hA hy.1) hd
    have h3 := siteInfDist_triangle x' x y
    exact ⟨hy, by omega⟩
  · rintro ⟨hy, hd⟩
    have h2 := hx'.2 y (hA hy.1) hd
    have h3 := siteInfDist_triangle x x' y
    exact ⟨hy, by omega⟩

open Classical in
/-- **(2) `centres`.** ONE CENTRE FOR EACH GROUP OF ISOLATED PLACES: an isolated place chosen from
    the friends of the group, the same for all of them. -/
def centres (s q : ℕ) (A₁ A : Finset (Site4D N)) : Finset (Site4D N) :=
  (Finset.univ.filter fun x ↦ Isolated s q A₁ A x).image fun x ↦
    Classical.epsilon fun y ↦ y ∈ friends s q A₁ A x

theorem choice_mem_friends {s q : ℕ} {A₁ A : Finset (Site4D N)} {x : Site4D N}
    (hx : Isolated s q A₁ A x) :
    (Classical.epsilon fun y ↦ y ∈ friends s q A₁ A x) ∈ friends s q A₁ A x := by
  have h : x ∈ friends s q A₁ A x := mem_friends.2 ⟨hx, by
    rw [siteInfDist_self]
    exact Nat.zero_le q⟩
  exact Classical.epsilon_spec (p := fun y ↦ y ∈ friends s q A₁ A x) ⟨x, h⟩

theorem mem_centres {s q : ℕ} {A₁ A : Finset (Site4D N)} {c : Site4D N}
    (h : c ∈ centres s q A₁ A) : ∃ x, Isolated s q A₁ A x ∧ c ∈ friends s q A₁ A x ∧
      c = Classical.epsilon fun y ↦ y ∈ friends s q A₁ A x := by
  classical
  unfold centres at h
  obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
  have hx' : Isolated s q A₁ A x := (Finset.mem_filter.1 hx).2
  have e' : (Classical.epsilon fun y ↦ y ∈ friends s q A₁ A x) = c := e
  refine ⟨x, hx', ?_, e'.symm⟩
  rw [← e']
  exact choice_mem_friends hx'

/-- A centre is an isolated place. -/
theorem isolated_of_mem_centres {s q : ℕ} {A₁ A : Finset (Site4D N)} {c : Site4D N}
    (h : c ∈ centres s q A₁ A) : Isolated s q A₁ A c := by
  obtain ⟨x, -, hc, -⟩ := mem_centres h
  exact (mem_friends.1 hc).1

/-- Every isolated place has a centre within `s`. -/
theorem exists_centre {s q : ℕ} {A₁ A : Finset (Site4D N)} (hA : A₁ ⊆ A) {x : Site4D N}
    (hx : Isolated s q A₁ A x) : ∃ c ∈ centres s q A₁ A, siteInfDist x c ≤ s := by
  classical
  have h := mem_friends.1 (choice_mem_friends hx)
  refine ⟨_, ?_, hx.2 _ (hA h.1.1) h.2⟩
  unfold centres
  exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩, rfl⟩

/-- **(2) `centres_far`.** Two centres within `q` of each other are equal. -/
theorem centres_far {s q : ℕ} {A₁ A : Finset (Site4D N)} (hq : 2 * s ≤ q) (hA : A₁ ⊆ A)
    {c c' : Site4D N} (hc : c ∈ centres s q A₁ A) (hc' : c' ∈ centres s q A₁ A)
    (h : siteInfDist c c' ≤ q) : c = c' := by
  obtain ⟨x, hx, h1, e⟩ := mem_centres hc
  obtain ⟨x', hx', h1', e'⟩ := mem_centres hc'
  have k1 := friends_eq hq hA hx (mem_friends.1 h1).1 (mem_friends.1 h1).2
  have k2 := friends_eq hq hA hx' (mem_friends.1 h1').1 (mem_friends.1 h1').2
  have k3 := friends_eq hq hA (mem_friends.1 h1).1 (mem_friends.1 h1').1 h
  have k : friends s q A₁ A x = friends s q A₁ A x' := k1.trans (k3.trans k2.symm)
  rw [k] at e
  exact e.trans e'.symm

end Places

/-! ## Section 3. The repairs of far cubes act one by one -/

section Repairs

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]

/-- **(3) `repairAt`.** The repairs of the cubes of the half side `b` about the sites of a list. -/
def repairAt (b : ℕ) (l : List (Site4D N)) (U : Link4D N → G) : Link4D N → G :=
  repairList (l.map fun c ↦ (cubeCorner b c, 2 * b)) U

omit [∀ μ, NeZero (N μ)] in
/-- A link that is inside of no cube keeps its value. -/
theorem repairAt_outside {b : ℕ} (U : Link4D N → G) {e : Link4D N} :
    ∀ l : List (Site4D N), (∀ c ∈ l, ¬InsideLink (cubeCorner b c) (2 * b) e) →
      repairAt b l U e = U e
  | [], _ => rfl
  | c :: l, h => by
    change cubeRepair (cubeCorner b c) (2 * b) (repairAt b l U) e = U e
    rw [cubeRepair_outside _ (h c List.mem_cons_self)]
    exact repairAt_outside U l fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')

/-- A link inside of one cube is repaired as if this cube stood alone. -/
theorem repairAt_inside {b : ℕ} (hN : ∀ μ, 2 * b + 1 < N μ) (U : Link4D N → G) {c : Site4D N}
    {e : Link4D N} (he : InsideLink (cubeCorner b c) (2 * b) e) :
    ∀ l : List (Site4D N), l.Nodup → c ∈ l →
      (∀ c₁ ∈ l, ∀ c₂ ∈ l, ∀ e' : Link4D N, InsideLink (cubeCorner b c₁) (2 * b) e' →
        InsideLink (cubeCorner b c₂) (2 * b) e' → c₁ = c₂) →
      repairAt b l U e = cubeRepair (cubeCorner b c) (2 * b) U e
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: l, hnd, hc, hD => by
    change cubeRepair (cubeCorner b a) (2 * b) (repairAt b l U) e = _
    have hal : a ∉ l := (List.nodup_cons.1 hnd).1
    by_cases hac : c = a
    · rw [← hac]
      refine cubeRepair_congr hN (fun ℓ hℓ ↦ repairAt_outside U l fun c' hc' h' ↦ ?_) he
      have k : c = c' := hD c hc c' (List.mem_cons_of_mem _ hc') ℓ hℓ h'
      rw [← k, hac] at hc'
      exact hal hc'
    · have hcl : c ∈ l := (List.mem_cons.1 hc).resolve_left hac
      have hna : ¬InsideLink (cubeCorner b a) (2 * b) e := fun h' ↦
        hac (hD c hc a List.mem_cons_self e he h')
      rw [cubeRepair_outside _ hna]
      exact repairAt_inside hN U he l (List.nodup_cons.1 hnd).2 hcl fun c₁ h₁ c₂ h₂ ↦
        hD c₁ (List.mem_cons_of_mem _ h₁) c₂ (List.mem_cons_of_mem _ h₂)

omit [∀ μ, NeZero (N μ)] in
/-- The product round a plaquette reads its four links. -/
theorem holonomy_congr {U U' : Link4D N → G} {p : Plaquette4D N}
    (h : ∀ e : Link4D N, (e.1 = p.1 ∨ ∃ μ, e.1 = shiftSite4D p.1 μ) → U e = U' e) :
    plaquetteHolonomy4D U p = plaquetteHolonomy4D U' p := by
  unfold plaquetteHolonomy4D
  dsimp only
  rw [h (p.1, p.2.1.1) (Or.inl rfl), h (shiftSite4D p.1 p.2.1.1, p.2.1.2) (Or.inr ⟨_, rfl⟩),
    h (shiftSite4D p.1 p.2.1.2, p.2.1.1) (Or.inr ⟨_, rfl⟩), h (p.1, p.2.1.2) (Or.inl rfl)]

theorem dist_of_corner {p : Plaquette4D N} {e : Link4D N}
    (h : e.1 = p.1 ∨ ∃ μ, e.1 = shiftSite4D p.1 μ) : siteInfDist p.1 e.1 ≤ 1 := by
  rcases h with h | ⟨μ, h⟩
  · rw [h, siteInfDist_self]
    exact Nat.zero_le 1
  · rw [h]
    exact siteInfDist_shiftSite4D_le_one p.1 μ

/-- **(3) `repairAt_near`.** A plaquette near one cube is changed as if this cube stood alone. -/
theorem repairAt_near {b : ℕ} (hN : ∀ μ, 2 * b + 1 < N μ) (U : Link4D N → G)
    {l : List (Site4D N)} (hnd : l.Nodup)
    (hfar : ∀ c ∈ l, ∀ c' ∈ l, siteInfDist c c' ≤ 2 * b + 2 → c = c') {c : Site4D N}
    (hc : c ∈ l) {p : Plaquette4D N} (hp : siteInfDist c p.1 ≤ b + 1) :
    plaquetteHolonomy4D (repairAt b l U) p =
      plaquetteHolonomy4D (cubeRepair (cubeCorner b c) (2 * b) U) p := by
  have hN' : ∀ μ, 2 * b < N μ := fun μ ↦ by
    have := hN μ
    omega
  refine holonomy_congr fun e he ↦ ?_
  have h1 := dist_of_corner he
  by_cases hi : InsideLink (cubeCorner b c) (2 * b) e
  · refine repairAt_inside hN U hi l hnd hc fun c₁ h₁ c₂ h₂ e' k₁ k₂ ↦ hfar c₁ h₁ c₂ h₂ ?_
    have j1 := dist_le_of_inside hN' k₁
    have j2 := dist_le_of_inside hN' k₂
    have j3 := siteInfDist_triangle c₁ e'.1 c₂
    rw [siteInfDist_symm e'.1 c₂] at j3
    omega
  · rw [cubeRepair_outside U hi]
    refine repairAt_outside U l fun c' hc' h' ↦ hi ?_
    have j1 := dist_le_of_inside hN' h'
    have j2 := siteInfDist_triangle c' e.1 c
    have j3 := siteInfDist_triangle e.1 p.1 c
    rw [siteInfDist_symm e.1 p.1, siteInfDist_symm p.1 c] at j3
    have k : c' = c := hfar c' hc' c hc (by omega)
    rwa [k] at h'

/-- A plaquette near no cube keeps its value. -/
theorem repairAt_off {b : ℕ} (hN : ∀ μ, 2 * b < N μ) (U : Link4D N → G) {l : List (Site4D N)}
    {p : Plaquette4D N} (hp : ∀ c ∈ l, b + 1 < siteInfDist c p.1) :
    plaquetteHolonomy4D (repairAt b l U) p = plaquetteHolonomy4D U p := by
  refine holonomy_congr fun e he ↦ repairAt_outside U l fun c hc hi ↦ ?_
  have h1 := dist_of_corner he
  have h2 := dist_le_of_inside hN hi
  have h3 := siteInfDist_triangle c e.1 p.1
  rw [siteInfDist_symm e.1 p.1] at h3
  have h4 := hp c hc
  omega

end Repairs

/-! ## Section 4. The field after the repairs at the isolated places -/

section After

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]

/-- **(4) `repairedField`.** THE REPAIRS AT THE CENTRES of the isolated places, in the cubes of the
    half side `s + 1`. -/
def repairedField (s q : ℕ) (A₁ A : Finset (Site4D N)) (U : Link4D N → G) : Link4D N → G :=
  repairAt (s + 1) (centres s q A₁ A).toList U

/-- A link farther than `s + 1` from every place of `A₁` keeps its value. -/
theorem repairedField_eq_of_far {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) < N μ)
    {A₁ A : Finset (Site4D N)} (U : Link4D N → G) {e : Link4D N}
    (h : ∀ y ∈ A₁, s + 1 < siteInfDist y e.1) : repairedField s q A₁ A U e = U e := by
  refine repairAt_outside (b := s + 1) U (centres s q A₁ A).toList fun c hc hi ↦ ?_
  have h1 := h c (isolated_of_mem_centres (Finset.mem_toList.1 hc)).1
  have h2 := dist_le_of_inside hN hi
  omega

/-- The surface of the cube about an isolated place holds no place of `A`. -/
theorem cleanSurface_of_isolated {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) < N μ) (hq : s + 1 ≤ q)
    {A₁ A : Finset (Site4D N)} {f : G → ℝ} {ε : ℝ} {U : Link4D N → G}
    (hU : ∀ p : Plaquette4D N, p.1 ∉ A → f (plaquetteHolonomy4D U p) ≤ ε) {c : Site4D N}
    (hc : Isolated s q A₁ A c) :
    CleanSurface f ε (cubeCorner (s + 1) c) (2 * (s + 1)) U := by
  rintro p h0 - - ⟨k, -, -, hk⟩
  have hd := dist_of_side hN h0 hk
  refine hU p fun hp ↦ ?_
  have h1 := hc.2 p.1 hp (by omega)
  omega

/-- **(4) `repairedField_le`.** NO PLAQUETTE GROWS BY MORE THAN `17 (2 (s + 1))² ε`, where `ε`
    bounds the plaquettes off the places of `A`. -/
theorem repairedField_le {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) + 1 < N μ) (hq : 2 * s + 4 ≤ q)
    {A₁ A : Finset (Site4D N)} (hA : A₁ ⊆ A) {f : G → ℝ} (hf : ConjLength f) {ε : ℝ}
    (hε : 0 ≤ ε) {U : Link4D N → G}
    (hU : ∀ p : Plaquette4D N, p.1 ∉ A → f (plaquetteHolonomy4D U p) ≤ ε) (p : Plaquette4D N) :
    f (plaquetteHolonomy4D (repairedField s q A₁ A U) p) ≤
      f (plaquetteHolonomy4D U p) + 17 * ((2 * (s + 1) : ℕ) : ℝ) ^ 2 * ε := by
  have hN' : ∀ μ, 2 * (s + 1) < N μ := fun μ ↦ by
    have := hN μ
    omega
  by_cases h : ∃ c ∈ (centres s q A₁ A).toList, siteInfDist c p.1 ≤ s + 1 + 1
  · obtain ⟨c, hc, hp⟩ := h
    have hc' := Finset.mem_toList.1 hc
    unfold repairedField
    rw [repairAt_near hN U (Finset.nodup_toList _) (fun c₁ h₁ c₂ h₂ k ↦
      centres_far (by omega) hA (Finset.mem_toList.1 h₁) (Finset.mem_toList.1 h₂) (by omega)) hc hp]
    exact cubeRepair_plaquette_le (cleanSurface_of_isolated hN' (by omega) hU
      (isolated_of_mem_centres hc')) hf hε hN p
  · unfold repairedField
    rw [repairAt_off hN' U fun c hc ↦ not_le.1 fun k ↦ h ⟨c, hc, k⟩]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hε)

/-- **(4) `repairedField_flat`.** Within `s` of a centre the field is flat after the repairs. -/
theorem repairedField_flat {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) + 1 < N μ) (hq : 2 * s + 4 ≤ q)
    {A₁ A : Finset (Site4D N)} (hA : A₁ ⊆ A) (U : Link4D N → G) {c : Site4D N}
    (hc : c ∈ centres s q A₁ A) {p : Plaquette4D N} (hp : siteInfDist c p.1 ≤ s) :
    plaquetteHolonomy4D (repairedField s q A₁ A U) p = 1 := by
  have hN' : ∀ μ, 2 * (s + 1) < N μ := fun μ ↦ by
    have := hN μ
    omega
  unfold repairedField
  rw [repairAt_near hN U (Finset.nodup_toList _) (fun c₁ h₁ c₂ h₂ k ↦
    centres_far (by omega) hA (Finset.mem_toList.1 h₁) (Finset.mem_toList.1 h₂) (by omega))
      (Finset.mem_toList.2 hc) (by omega)]
  have h1 := relCoord_lt_of_near hN' (x := c) (y := p.1) (by omega)
  exact cubeRepair_plaquette_inside hN U (fun k ↦ (h1 k).le) (h1 _) (h1 _)

/-- **(4) `clean_or_untouched`.** A REGION WHOSE PLACES LIE CLOSE TOGETHER IS CLEAN OR UNTOUCHED
    AFTER THE REPAIRS. Let the plaquettes off the places of `A` be at most `r'` and those off the
    places of `A₁` at most `r`, and let the places of `A` within `R` of a site `c₀` lie within `ρ`
    of it, `2 ρ ≤ q` and `ρ + q ≤ R`. Then either no link of the region is changed, and if `2 ρ ≤ s`
    the region holds no place of `A₁`; or every plaquette of the region is at most
    `r' + 17 (2 (s + 1))² r'` after the repairs. -/
theorem clean_or_untouched {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) + 1 < N μ) (hq : 2 * s + 4 ≤ q)
    {A₁ A : Finset (Site4D N)} (hA : A₁ ⊆ A) {f : G → ℝ} (hf : ConjLength f) {r r' : ℝ}
    (hr' : 0 ≤ r') {U : Link4D N → G}
    (hU : ∀ p : Plaquette4D N, p.1 ∉ A → f (plaquetteHolonomy4D U p) ≤ r')
    (hU₁ : ∀ p : Plaquette4D N, p.1 ∉ A₁ → f (plaquetteHolonomy4D U p) ≤ r) {c₀ : Site4D N}
    {ρ R : ℕ} (hρ : 2 * ρ ≤ q) (hR : ρ + q ≤ R)
    (hh : ∀ y ∈ A, siteInfDist c₀ y ≤ R → siteInfDist c₀ y ≤ ρ) :
    ((∀ e : Link4D N, siteInfDist c₀ e.1 + (s + 1) ≤ R → repairedField s q A₁ A U e = U e) ∧
        (2 * ρ ≤ s → ∀ p : Plaquette4D N, siteInfDist c₀ p.1 ≤ R →
          f (plaquetteHolonomy4D U p) ≤ r)) ∨
      ∀ p : Plaquette4D N, siteInfDist c₀ p.1 ≤ R →
        f (plaquetteHolonomy4D (repairedField s q A₁ A U) p) ≤
          r' + 17 * ((2 * (s + 1) : ℕ) : ℝ) ^ 2 * r' := by
  have hN' : ∀ μ, 2 * (s + 1) < N μ := fun μ ↦ by
    have := hN μ
    omega
  have h17 : 0 ≤ 17 * ((2 * (s + 1) : ℕ) : ℝ) ^ 2 * r' := mul_nonneg (by positivity) hr'
  by_cases h : ∃ c ∈ centres s q A₁ A, siteInfDist c₀ c ≤ R
  · right
    obtain ⟨c, hc, hcR⟩ := h
    have hi := isolated_of_mem_centres hc
    have hcρ := hh c (hA hi.1) hcR
    intro p hp
    by_cases hpA : p.1 ∈ A
    · have h1 := hh p.1 hpA hp
      have h2 := siteInfDist_triangle c c₀ p.1
      rw [siteInfDist_symm c c₀] at h2
      have h3 := hi.2 p.1 hpA (by omega)
      rw [repairedField_flat hN hq hA U hc h3, hf.one]
      exact add_nonneg hr' h17
    · have k1 := repairedField_le hN hq hA hf hr' hU p
      have k2 := hU p hpA
      linarith
  · left
    refine ⟨fun e he ↦ repairAt_outside (b := s + 1) U (centres s q A₁ A).toList fun c hc hi ↦
      h ⟨c, Finset.mem_toList.1 hc, ?_⟩, fun hs p hp ↦ hU₁ p fun hp₁ ↦ h ?_⟩
    · have h1 := dist_le_of_inside hN' hi
      have h2 := siteInfDist_triangle c₀ e.1 c
      rw [siteInfDist_symm e.1 c] at h2
      omega
    · have h1 := hh p.1 (hA hp₁) hp
      have hiso : Isolated s q A₁ A p.1 := ⟨hp₁, fun y hy hd ↦ by
        have h2 := siteInfDist_triangle c₀ p.1 y
        have h3 := hh y hy (by omega)
        have h4 := siteInfDist_triangle p.1 c₀ y
        rw [siteInfDist_symm p.1 c₀] at h4
        omega⟩
      obtain ⟨c, hc, hd⟩ := exists_centre hA hiso
      have h2 := siteInfDist_triangle c₀ p.1 c
      exact ⟨c, hc, by omega⟩

end After

/-! ## Section 5. The rule from the marks -/

section Marks

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]

open Classical in
/-- The sites of the plaquettes with a mark of the kind `true`, the marks that ask for a repair. -/
def askPlaces (m : Finset (Bool × Plaquette4D N)) : Finset (Site4D N) :=
  (m.filter fun q ↦ q.1 = true).image fun q ↦ q.2.1

open Classical in
/-- The sites of all marked plaquettes. -/
def allPlaces (m : Finset (Bool × Plaquette4D N)) : Finset (Site4D N) := m.image fun q ↦ q.2.1

omit [∀ μ, NeZero (N μ)] in
theorem askPlaces_subset (m : Finset (Bool × Plaquette4D N)) : askPlaces m ⊆ allPlaces m := by
  unfold askPlaces allPlaces
  exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- **(5) `cubesOf`.** THE RULE: the cubes of the half side `s + 1` about the centres of the
    isolated places, read from the marks of two kinds. -/
def cubesOf (s q : ℕ) (m : Finset (Bool × Plaquette4D N)) : List (Site4D N × ℕ) :=
  (centres s q (askPlaces m) (allPlaces m)).toList.map fun c ↦
    (cubeCorner (s + 1) c, 2 * (s + 1))

theorem repairList_cubesOf (s q : ℕ) (m : Finset (Bool × Plaquette4D N)) (U : Link4D N → G) :
    repairList (cubesOf s q m) U = repairedField s q (askPlaces m) (allPlaces m) U := rfl

/-- Without a mark there is no cube. -/
theorem cubesOf_empty (s q : ℕ) : cubesOf s q (∅ : Finset (Bool × Plaquette4D N)) = [] := by
  have h : centres s q (askPlaces (∅ : Finset (Bool × Plaquette4D N))) (allPlaces ∅) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
    have h1 := (isolated_of_mem_centres hc).1
    unfold askPlaces at h1
    simp at h1
  unfold cubesOf
  rw [h, Finset.toList_empty, List.map_nil]

/-- **(5) `Thresholds`.** The chances of the two kinds of marks: a plaquette with `f ≥ r` surely
    asks for a repair, one with `f ≤ r / 2` never; one with `f ≥ r'` is surely marked, one with
    `f ≤ r' / 2` never. -/
structure Thresholds (χ : Bool → ℝ → ℝ) (r r' : ℝ) : Prop where
  ask_one : ∀ x, r ≤ x → χ true x = 1
  ask_zero : ∀ x, x ≤ r / 2 → χ true x = 0
  mark_one : ∀ x, r' ≤ x → χ false x = 1
  mark_zero : ∀ x, x ≤ r' / 2 → χ false x = 0

variable {f : G → ℝ} {χ : Bool → ℝ → ℝ} {r r' : ℝ} {m : Finset (Bool × Plaquette4D N)}
  {U : Link4D N → G}

theorem le_of_notMem_askPlaces (h : Thresholds χ r r') (hm : markWeight χ f m U ≠ 0)
    {p : Plaquette4D N} (hp : p.1 ∉ askPlaces m) : f (plaquetteHolonomy4D U p) ≤ r := by
  by_contra hc
  refine (markWeight_ne_zero hm (true, p)).2 (fun k ↦ hp ?_) (h.ask_one _ (not_le.1 hc).le)
  unfold askPlaces
  exact Finset.mem_image.2 ⟨(true, p), Finset.mem_filter.2 ⟨k, rfl⟩, rfl⟩

theorem le_of_notMem_allPlaces (h : Thresholds χ r r') (hm : markWeight χ f m U ≠ 0)
    {p : Plaquette4D N} (hp : p.1 ∉ allPlaces m) : f (plaquetteHolonomy4D U p) ≤ r' := by
  by_contra hc
  refine (markWeight_ne_zero hm (false, p)).2 (fun k ↦ hp ?_) (h.mark_one _ (not_le.1 hc).le)
  unfold allPlaces
  exact Finset.mem_image.2 ⟨(false, p), k, rfl⟩

theorem lt_of_mem_askPlaces (h : Thresholds χ r r') (hm : markWeight χ f m U ≠ 0)
    {y : Site4D N} (hy : y ∈ askPlaces m) :
    ∃ p : Plaquette4D N, p.1 = y ∧ r / 2 < f (plaquetteHolonomy4D U p) := by
  unfold askPlaces at hy
  obtain ⟨⟨k, p⟩, hq, e⟩ := Finset.mem_image.1 hy
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  refine ⟨p, e, not_le.1 fun hc ↦ ?_⟩
  have hk : k = true := hq2
  rw [hk] at hq1
  exact (markWeight_ne_zero hm (true, p)).1 hq1 (h.ask_zero _ hc)

theorem lt_of_mem_allPlaces (h : Thresholds χ r r') (hrr : r' ≤ r)
    (hm : markWeight χ f m U ≠ 0) {y : Site4D N} (hy : y ∈ allPlaces m) :
    ∃ p : Plaquette4D N, p.1 = y ∧ r' / 2 < f (plaquetteHolonomy4D U p) := by
  unfold allPlaces at hy
  obtain ⟨⟨k, p⟩, hq, e⟩ := Finset.mem_image.1 hy
  refine ⟨p, e, not_le.1 fun hc ↦ ?_⟩
  cases k with
  | false => exact (markWeight_ne_zero hm (false, p)).1 hq (h.mark_zero _ hc)
  | true => exact (markWeight_ne_zero hm (true, p)).1 hq (h.ask_zero _ (by linarith))

/-- **(5) `drawn_eq_of_far`.** AT EVERY DRAW THAT CAN OCCUR a link is changed only within `s + 1` of
    a plaquette above `r / 2`. -/
theorem drawn_eq_of_far {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) < N μ) (h : Thresholds χ r r')
    (hm : markWeight χ f m U ≠ 0) {e : Link4D N}
    (he : ∀ p : Plaquette4D N, siteInfDist p.1 e.1 ≤ s + 1 → f (plaquetteHolonomy4D U p) ≤ r / 2) :
    repairList (cubesOf s q m) U e = U e := by
  rw [repairList_cubesOf]
  refine repairedField_eq_of_far hN U fun y hy ↦ not_le.1 fun hd ↦ ?_
  obtain ⟨p, hp, hlt⟩ := lt_of_mem_askPlaces h hm hy
  rw [← hp] at hd
  exact absurd (he p hd) (not_le.2 hlt)

/-- **(5) `drawn_clean_or_untouched`.** AT EVERY DRAW THAT CAN OCCUR: if the plaquettes above `r' /
    2` within `R` of a site `c₀` lie within `ρ` of it, `2 ρ ≤ q`, `ρ + q ≤ R`, then either no link
    of the region is changed, and for `2 ρ ≤ s` no plaquette of the region is above `r`; or every
    plaquette of the region is at most `r' + 17 (2 (s + 1))² r'` after the repairs. -/
theorem drawn_clean_or_untouched {s q : ℕ} (hN : ∀ μ, 2 * (s + 1) + 1 < N μ)
    (hq : 2 * s + 4 ≤ q) (hf : ConjLength f) (hr' : 0 ≤ r') (hrr : r' ≤ r)
    (h : Thresholds χ r r') (hm : markWeight χ f m U ≠ 0) {c₀ : Site4D N} {ρ R : ℕ}
    (hρ : 2 * ρ ≤ q) (hR : ρ + q ≤ R)
    (hh : ∀ p : Plaquette4D N, siteInfDist c₀ p.1 ≤ R → ρ < siteInfDist c₀ p.1 →
      f (plaquetteHolonomy4D U p) ≤ r' / 2) :
    ((∀ e : Link4D N, siteInfDist c₀ e.1 + (s + 1) ≤ R → repairList (cubesOf s q m) U e = U e) ∧
        (2 * ρ ≤ s → ∀ p : Plaquette4D N, siteInfDist c₀ p.1 ≤ R →
          f (plaquetteHolonomy4D U p) ≤ r)) ∨
      ∀ p : Plaquette4D N, siteInfDist c₀ p.1 ≤ R →
        f (plaquetteHolonomy4D (repairList (cubesOf s q m) U) p) ≤
          r' + 17 * ((2 * (s + 1) : ℕ) : ℝ) ^ 2 * r' := by
  rw [repairList_cubesOf]
  refine clean_or_untouched hN hq (askPlaces_subset m) hf hr'
    (fun p hp ↦ le_of_notMem_allPlaces h hm hp) (fun p hp ↦ le_of_notMem_askPlaces h hm hp) hρ hR
    fun y hy hd ↦ not_lt.1 fun hlt ↦ ?_
  obtain ⟨p, hp, hpf⟩ := lt_of_mem_allPlaces h hrr hm hy
  rw [← hp] at hd hlt
  exact absurd (hh p hd hlt) (not_le.2 hpf)

end Marks

end

end Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
