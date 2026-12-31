/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D
/-!
# The plaquettes of a graded mesh on the planes through its corners, in the mean over its places

Namespace
`Aperanton.ThePlaquettesOfAGradedMeshOnThePlanesThroughItsCornersInTheMeanOverItsPlaces4D`.

## What it binds

`MeshWith` (the module `AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D`): a mesh
with `J` shells of cells of the sides `1, 2, …, 2 ^ (J - 1)` round a middle of the side `M` with
cells of the side `T = 2 ^ J`, and with given products on the coarse edges inside the middle;
`shiftField`, `near`, `dev` of root 2911.

## What it proves

1. `card_pairs_le`: THE NUMBER OF PAIRS of a place of a new plaquette and a position of the mesh for
   one old plaquette. Let the old plaquette lie within `2 P` of the place, on the planes of a grid
   of the side `g`, `P ≤ 2 g`, and let the place lie on the planes of the grid of the side `T` along
   the axes of a set `K`. The number of the pairs, times `T` for each axis of `K`, is at most
   `36 ^ 4 P ^ 2 T ^ 4`, and less by the factor `P / T` for each axis in which the place lies in a
   slab of the thickness `2 P`. The bound does not read `K`.
2. `sum_off_le`, `sum_shell_le`, `sum_corners_le`: the sums over all positions of the mesh of the
   old plaquettes near the places off the mesh, in one shell and at the walls of the middle.
3. `sum_planes_mesh_le`: THE PLAQUETTES OF THE MESH ON THE PLANES THROUGH ITS CORNERS, IN THE MEAN
   OVER ITS POSITIONS. For each of the `T ^ 4` positions `v` let `W v` be a mesh for the field read
   from `v`. The squares of the plaquettes of `W v` within five sides of the middle that lie on the
   planes of the grid of the side `T` along the axes of `K`, times `T` for each axis of `K`, add up
   over the positions to at most `36 ^ 4 (1 + 640 C ^ 2) T ^ 4` times the sum of the squares of the
   old plaquettes in a layer round the middle, and `512 C ^ 2` times the sum of the squares of the
   bounds of the products round the squares of the coarse edges.

## The proof

An old plaquette at `b` is met by the place `x` at the position `v` when `b - v` lies near `x`; the
four axes separate (`card_axis_le`). On an axis of `K` the position is fixed modulo `T` by the
place; on an axis of the grid of the side `g` that the plaquette does not span, the position is
fixed modulo `g`; in a slab the place is fixed up to `2 P`. The case of an axis of `K` in a slab is
there only for a slab as thick as the cells (`wide_of_dvd`), since the walls of the boxes with
smaller cells hold no plane of the grid of the side `T`. The shell `i` costs `1 / 4 ^ i` for the
square of the defect and `8 ^ i 8 ^ J` for the count; the sum of `2 ^ i` over the shells is at most
`T`.

## The row

Root 2911 (`sum_shellSum_le`, `exists_place`) has the mean over the positions for the energy of the
mesh, which is the case `K = ∅`, with a sum over the shells that is cut off for large energies.
The case of the planes, with the factor `T` for each axis, is what the frames of a block step read
from one corner of the mesh cost.

## The constants at the values the hypotheses force

`36 ^ 4 (1 + 640 C ^ 2)` and `512 C ^ 2`, free of `J`, `M`, `K` and of the fields. AGAINST THE
QUANTITY IT STANDS BESIDE: `T ^ 4` is the number of the positions, so in the mean over them the
planes of a mesh, each with its factor, cost a number times the old energy of the layer. The layer
lies within six sides of the middle and less than three sides inside, so it holds none of the old
plaquettes deep in the middle.

## The controls

`K = ∅`: the energy of the mesh in the mean over its positions. The old field and the products one:
both sides are zero. The forged claim leaves the bounds `s` of the products free of any condition:
a mesh with a coarse square far from the unit over a field equal to one refutes it for `s = 0`.

## The field it works towards

The energy of the frames and the noise of the links of a block step of the side `T` for a field with
new values in a box: with it the statement that a field which no change in a box lowers by much has
an energy of the size of that of its coarse field, for the chance of a rough place at every outside
and the orders of the annulus means (root 2371) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`card_le_of_fibres`; `AxisPair`; `card_axis_le`; `card_pairs_le`; `offsets`; `mem_offsets`;
`card_offsets`; `fieldSum`; `fieldSum_nonneg`; `sum_near_offsets_le`; `mesh_numbers`;
`grid_numbers`; `WallSite`; `wallSite_of`; `OffSite`; `offSite_of`; `region`; `mem_region`; `layer`;
`mem_layer`; `cells`; `mem_cells`; `AtWall`; `onPlanes`; `mem_onPlanes`; `pow_mul_sum_near_le`;
`sum_off_le`; `wide_of_dvd`; `sum_shell_le`; `sum_corners_le`; `sq_defect_le_parts`;
`card_cell_planes_le`; `sum_middle_le`; `sum_part_off_le`; `sum_part_shell_le`;
`sum_part_middle_le`; `fieldSum_mesh_le`; `sum_two_pow_le`; `planes_region`; `sum_off_positions_le`;
`sum_shell_positions_le`; `sum_corner_positions_le`; `sum_planes_mesh_le`.

## The domain of the statements

Fields of unit quaternions on the links of `ℤ⁴`; every `J`, every `M` that `2 ^ J` divides, every
set `K` of axes. Every statement is one about finite sums.
-/

set_option autoImplicit false

namespace Aperanton.ThePlaquettesOfAGradedMeshOnThePlanesThroughItsCornersInTheMeanOverItsPlaces4D



noncomputable section

open Finset
open scoped Quaternion BigOperators
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D
open Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D

/-! ## Section 1. One axis: the places of a plaquette and the positions of the mesh -/

section Axis

theorem card_le_of_fibres {s : Finset (ℤ × ℤ)} {A : Finset ℤ} {B : ℤ → Finset ℤ} {m n : ℕ}
    (hA : ∀ p ∈ s, p.1 ∈ A) (hB : ∀ p ∈ s, p.2 ∈ B p.1) (hm : A.card ≤ m)
    (hn : ∀ a ∈ A, (B a).card ≤ n) : s.card ≤ m * n := by
  classical
  have h1 : s ⊆ A.biUnion fun a ↦ (B a).image fun v ↦ (a, v) := fun p hp ↦
    Finset.mem_biUnion.mpr ⟨p.1, hA p hp, Finset.mem_image.mpr ⟨p.2, hB p hp, rfl⟩⟩
  calc s.card ≤ ∑ a ∈ A, ((B a).image fun v ↦ (a, v)).card :=
        (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, n := Finset.sum_le_sum fun a ha ↦ Finset.card_image_le.trans (hn a ha)
    _ = A.card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hm

/-- **(1) `AxisPair`.** The conditions of one axis on the coordinate `p.1` of a new plaquette and
    the coordinate `p.2` of the position of the mesh, for an old plaquette with the coordinate `b`:
    the two plaquettes are near each other, and, where `G`, `K` or `S` holds, the old one lies on a
    plane of the grid of the side `g`, the new one on a plane of the grid of the side `T`, and the
    new one in the slab of the width `2 P` at `u`. -/
structure AxisPair (T P g : ℕ) (G K S : Prop) (b u : ℤ) (p : ℤ × ℤ) : Prop where
  left : b - 2 * P ≤ p.1
  right : p.1 ≤ b + 2 * P
  start : 0 ≤ p.2
  stop : p.2 < T
  grid : G → (g : ℤ) ∣ b - p.2
  plane : K → (T : ℤ) ∣ p.1 - p.2
  slab : S → u ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ u + 2 * P
  wide : K → S → T ≤ 4 * P

/-- **(1) `card_axis_le`.** THE NUMBER OF PAIRS ON ONE AXIS: `P T`, less by a factor `P` for the
    grid, by a factor `T` for the plane, and by a factor `T / P` for the slab. -/
theorem card_axis_le {T P g : ℕ} (hP : 1 ≤ P) (hg : 1 ≤ g) (hPg : P ≤ 2 * g) (hgT : g ∣ T)
    (hPT : P ≤ T) {G K S : Prop} [Decidable G] [Decidable K] [Decidable S] {b u : ℤ}
    {s : Finset (ℤ × ℤ)} (hs : ∀ p ∈ s, AxisPair T P g G K S b u p) :
    (s.card : ℝ) * (if K then (T : ℝ) else 1) ≤
      36 * (P * T) * (if G then 1 / (P : ℝ) else 1) * (if S then (P : ℝ) / T else 1) := by
  have hT : 1 ≤ T := hP.trans hPT
  have hgT' : g ≤ T := Nat.le_of_dvd hT hgT
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hPT' : (P : ℝ) ≤ T := by exact_mod_cast hPT
  have hPg' : (P : ℝ) ≤ 2 * g := by exact_mod_cast hPg
  have hP0 : (0 : ℝ) < P := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hg0 : (0 : ℝ) < g := by linarith
  have e11 : 36 * ((P : ℝ) * T) * (1 / (P : ℝ)) * ((P : ℝ) / T) = 36 * P := by field_simp
  have e10 : 36 * ((P : ℝ) * T) * (1 / (P : ℝ)) * 1 = 36 * T := by field_simp
  have e01 : 36 * ((P : ℝ) * T) * 1 * ((P : ℝ) / T) = 36 * (P * P) := by field_simp
  have hn4 : 4 * P / g ≤ 8 := Nat.div_le_of_le_mul (by omega)
  have hn2 : 2 * P / g ≤ 4 := Nat.div_le_of_le_mul (by omega)
  have hA : ∀ p ∈ s, p.1 ∈ Finset.Icc (b - 2 * (P : ℤ)) (b + 2 * (P : ℤ)) := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(hs p hp).left, (hs p hp).right⟩
  have hAc : (Finset.Icc (b - 2 * (P : ℤ)) (b + 2 * (P : ℤ))).card ≤ 5 * P := by
    rw [Int.card_Icc]
    omega
  rcases s.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
    have h1 : (0 : ℝ) ≤ if G then 1 / (P : ℝ) else 1 := by split_ifs <;> positivity
    have h2 : (0 : ℝ) ≤ if S then (P : ℝ) / T else 1 := by split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (by positivity) h1) h2
  by_cases hK : K
  · -- the position is fixed by the place
    rw [ite_eq_left hK]
    have hB : ∀ p ∈ s, p.2 ∈ (Finset.Icc (0 : ℤ) (0 + ((T - 1 : ℕ) : ℤ))).filter
        fun t ↦ (T : ℤ) ∣ p.1 - t := fun p hp ↦ by
      have h := hs p hp
      have h1 := h.stop
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.start, by omega⟩, h.plane hK⟩
    have hBc : ∀ a : ℤ, ((Finset.Icc (0 : ℤ) (0 + ((T - 1 : ℕ) : ℤ))).filter
        fun t ↦ (T : ℤ) ∣ a - t).card ≤ 1 := fun a ↦ by
      have h := card_grid_le (g := T) (by omega) a 0 (T - 1)
      rwa [Nat.div_eq_of_lt (by omega)] at h
    have hw : S → (T : ℝ) ≤ 4 * P := fun hS ↦ by exact_mod_cast (hs p₀ hp₀).wide hK hS
    by_cases hG : G
    · have hA' : ∀ p ∈ s, p.1 ∈ (Finset.Icc (b - 2 * (P : ℤ))
          (b - 2 * (P : ℤ) + ((4 * P : ℕ) : ℤ))).filter fun t ↦ (g : ℤ) ∣ b - t := fun p hp ↦ by
        have h := hs p hp
        have h1 := h.left
        have h2 := h.right
        have h3 : (g : ℤ) ∣ T := by exact_mod_cast hgT
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by push_cast; omega⟩, ?_⟩
        have h4 := dvd_sub (h.grid hG) (dvd_trans h3 (h.plane hK))
        rwa [sub_sub_sub_cancel_right] at h4
      have h1 : s.card ≤ 9 * 1 := card_le_of_fibres hA' hB
        ((card_grid_le (g := g) (by omega) b (b - 2 * (P : ℤ)) (4 * P)).trans (by omega))
        fun a _ ↦ hBc a
      have h2 : (s.card : ℝ) ≤ 9 := by exact_mod_cast h1
      rw [ite_eq_left hG]
      by_cases hS : S
      · rw [ite_eq_left hS, e11]
        nlinarith [hw hS]
      · rw [ite_eq_right hS, e10]
        nlinarith
    · have h1 : s.card ≤ 5 * P * 1 := card_le_of_fibres hA hB hAc fun a _ ↦ hBc a
      have h2 : (s.card : ℝ) ≤ 5 * P := by
        rw [mul_one] at h1
        exact_mod_cast h1
      rw [ite_eq_right hG]
      by_cases hS : S
      · rw [ite_eq_left hS, e01]
        nlinarith [hw hS, mul_le_mul_of_nonneg_left (hw hS) hP0.le]
      · rw [ite_eq_right hS]
        nlinarith [mul_le_mul_of_nonneg_right h2 hT0.le]
  · rw [ite_eq_right hK, mul_one]
    by_cases hG : G
    · rw [ite_eq_left hG]
      by_cases hS : S
      · rw [ite_eq_left hS, e11]
        have h1 : s.card ≤ 5 * P * 5 := card_le_of_fibres
          (B := fun a ↦ (Finset.Icc (a - u - 2 * (P : ℤ))
            (a - u - 2 * (P : ℤ) + ((2 * P : ℕ) : ℤ))).filter fun t ↦ (g : ℤ) ∣ b - t) hA
          (fun p hp ↦ by
            have h := (hs p hp).slab hS
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by push_cast; omega⟩, (hs p hp).grid hG⟩) hAc
          fun a _ ↦ (card_grid_le (g := g) (by omega) b _ (2 * P)).trans (by omega)
        have h2 : (s.card : ℝ) ≤ 5 * P * 5 := by exact_mod_cast h1
        linarith
      · rw [ite_eq_right hS, e10]
        have h1 : s.card ≤ 5 * P * (T / g + 1) := card_le_of_fibres
          (B := fun _ ↦ (Finset.Icc (0 : ℤ) (0 + (T : ℤ))).filter fun t ↦ (g : ℤ) ∣ b - t) hA
          (fun p hp ↦ by
            have h := hs p hp
            have h2 := h.stop
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨h.start, by omega⟩, h.grid hG⟩) hAc
          fun a _ ↦ card_grid_le (g := g) (by omega) b 0 T
        have h2 : (s.card : ℝ) ≤ 5 * P * (((T / g : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        have h3 : ((T / g : ℕ) : ℝ) ≤ (T : ℝ) / g := Nat.cast_div_le
        have h4 : (1 : ℝ) ≤ (T : ℝ) / g := (one_le_div hg0).mpr (by exact_mod_cast hgT')
        have h5 : (P : ℝ) * ((T : ℝ) / g) ≤ 2 * T := by
          rw [← mul_div_assoc, div_le_iff₀ hg0]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add h3 h4) hP0.le]
    · rw [ite_eq_right hG]
      by_cases hS : S
      · rw [ite_eq_left hS, e01]
        have h1 : s.card ≤ 5 * P * (3 * P) := card_le_of_fibres
          (B := fun a ↦ Finset.Icc (a - u - 2 * (P : ℤ)) (a - u)) hA
          (fun p hp ↦ by
            have h := (hs p hp).slab hS
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hAc fun a _ ↦ by
              rw [Int.card_Icc]
              omega
        have h2 : (s.card : ℝ) ≤ 5 * P * (3 * P) := by exact_mod_cast h1
        nlinarith
      · rw [ite_eq_right hS]
        have h1 : s.card ≤ 5 * P * T := card_le_of_fibres
          (B := fun _ ↦ Finset.Ico (0 : ℤ) T) hA
          (fun p hp ↦ Finset.mem_Ico.mpr ⟨(hs p hp).start, (hs p hp).stop⟩) hAc fun a _ ↦ by
              rw [Int.card_Ico]
              omega
        have h2 : (s.card : ℝ) ≤ 5 * P * T := by exact_mod_cast h1
        have h3 : (0 : ℝ) ≤ P * T := by positivity
        nlinarith

end Axis

/-! ## Section 2. Four axes -/

section Pairs

/-- **(1) `card_pairs_le`.** THE NUMBER OF PAIRS of a place of a new plaquette and a position of the
    mesh for one old plaquette, times `T` for each axis of `K`. The bound does not read `K`. -/
theorem card_pairs_le {T P g : ℕ} (hP : 1 ≤ P) (hg : 1 ≤ g) (hPg : P ≤ 2 * g) (hgT : g ∣ T)
    (hPT : P ≤ T) (K : Finset (Fin 4)) {α β : Fin 4} (hαβ : α ≠ β) (b : Fin 4 → ℤ)
    (S : Fin 4 → Prop) [DecidablePred S] (u : ℤ) {s : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ))}
    (hs : ∀ p ∈ s, ∀ m, AxisPair T P g (¬(m = α ∨ m = β)) (m ∈ K) (S m) (b m) u
      (p.1 m + p.2 m, p.2 m)) :
    (T : ℝ) ^ K.card * s.card ≤
      36 ^ 4 * (P : ℝ) ^ 2 * (T : ℝ) ^ 4 * ∏ m, if S m then (P : ℝ) / T else 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 4 → ℤ) × (Fin 4 → ℤ) → Fin 4 → ℤ × ℤ,
      ∀ p m, φ p m = (p.1 m + p.2 m, p.2 m) := ⟨fun p m ↦ (p.1 m + p.2 m, p.2 m), fun _ _ ↦ rfl⟩
  have hinj : Function.Injective φ := by
    rintro ⟨x, v⟩ ⟨x', v'⟩ h
    have h1 : ∀ m, x m + v m = x' m + v' m ∧ v m = v' m := fun m ↦ by
      have h2 := congrFun h m
      rw [hφ, hφ] at h2
      exact Prod.mk.inj h2
    have h2 : v = v' := funext fun m ↦ (h1 m).2
    have h3 : x = x' := funext fun m ↦ by
      have h4 := h1 m
      omega
    rw [h2, h3]
  have h1 : s.card ≤ ∏ m, (s.image fun p ↦ φ p m).card := by
    rw [← Finset.card_image_of_injective s hinj, ← Fintype.card_piFinset]
    refine Finset.card_le_card fun f hf ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun m ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have h2 : (T : ℝ) ^ K.card = ∏ m, if m ∈ K then (T : ℝ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hP.trans hPT
  have h3 : ∀ m, (0 : ℝ) ≤ if m ∈ K then (T : ℝ) else 1 := fun m ↦ by
    split_ifs <;> positivity
  have h4 : ((s.card : ℕ) : ℝ) ≤ ∏ m, ((s.image fun p ↦ φ p m).card : ℝ) := by
    exact_mod_cast h1
  have h5 : ∏ m : Fin 4, (if ¬(m = α ∨ m = β) then 1 / (P : ℝ) else 1) = (1 / (P : ℝ)) ^ 2 := by
    have hc : ∀ α β : Fin 4, α ≠ β →
        (Finset.univ.filter fun m ↦ ¬(m = α ∨ m = β)).card = 2 := by decide
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    convert hc α β hαβ
  calc (T : ℝ) ^ K.card * s.card
      ≤ (∏ m, if m ∈ K then (T : ℝ) else 1) * ∏ m, ((s.image fun p ↦ φ p m).card : ℝ) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h4 (Finset.prod_nonneg fun m _ ↦ h3 m)
    _ = ∏ m, (((s.image fun p ↦ φ p m).card : ℝ) * if m ∈ K then (T : ℝ) else 1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun m _ ↦ mul_comm _ _
    _ ≤ ∏ m, 36 * (P * T) * (if ¬(m = α ∨ m = β) then 1 / (P : ℝ) else 1) *
          (if S m then (P : ℝ) / T else 1) := by
        refine Finset.prod_le_prod₀ (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (h3 m)) fun m _ ↦
          card_axis_le hP hg hPg hgT hPT (b := b m) (u := u) fun q hq ↦ ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [hφ]
        exact hs p hp m
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h5, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        field_simp

end Pairs

/-! ## Section 3. The exchange of the sums -/

section Exchange

/-- **(2) `offsets`.** The positions of the mesh: the sites of one block of the side `T`. -/
def offsets (T : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Ico 0 (T : ℤ)

theorem mem_offsets {T : ℕ} {v : Fin 4 → ℤ} : v ∈ offsets T ↔ ∀ i, 0 ≤ v i ∧ v i < T := by
  rw [offsets, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Ico

theorem card_offsets (T : ℕ) : (offsets T).card = T ^ 4 := by
  rw [offsets, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- **(2) `fieldSum`.** The sum of the squares of the plaquettes at the sites of a set. -/
def fieldSum (Z : Finset (Fin 4 → ℤ)) (U : Field4) : ℝ :=
  ∑ b ∈ Z, ∑ α, ∑ β, defect U b α β ^ 2

theorem fieldSum_nonneg (Z : Finset (Fin 4 → ℤ)) (U : Field4) : 0 ≤ fieldSum Z U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Classical in
/-- **(2) `sum_near_offsets_le`.** Over all positions `v` in `V` and all places `x` in `X` the sums
    of the plaquettes of the field near `x` on the grid of the side `g`, read from `v`, use every
    plaquette at most as often as there are pairs for it. -/
theorem sum_near_offsets_le (U : Field4) {X V Z : Finset (Fin 4 → ℤ)} {R g : ℕ} {N : ℝ}
    (hZ : ∀ v ∈ V, ∀ x ∈ X, ∀ y ∈ sitesNear x R, y + v ∈ Z)
    (hcard : ∀ b ∈ Z, ∀ α β : Fin 4, α ≠ β → (((X ×ˢ V).filter fun p ↦
      b - p.2 ∈ sitesNear p.1 R ∧ OnGrid g (b - p.2) α β).card : ℝ) ≤ N) :
    ∑ v ∈ V, ∑ x ∈ X, near g R (shiftField U v) x ≤ N * fieldSum Z U := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → ℤ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ, ∀ v x b, F v x b =
      ∑ α, ∑ β, if b - v ∈ sitesNear x R ∧ OnGrid g (b - v) α β then
        defect U b α β ^ 2 else 0 := ⟨_, fun _ _ _ ↦ rfl⟩
  have h1 : ∀ v ∈ V, ∀ x ∈ X, near g R (shiftField U v) x ≤ ∑ b ∈ Z, F v x b := by
    intro v hv x hx
    have h2 : near g R (shiftField U v) x = ∑ y ∈ sitesNear x R, F v x (y + v) := by
      rw [near]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hF]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [add_sub_cancel_right, defect_shiftField]
      simp only [hy, true_and]
    rw [h2]
    exact sum_comp_le (φ := fun y ↦ y + v) (F := F v x) (fun y hy ↦ hZ v hv x hx y hy)
      (fun y _ y' _ h ↦ add_right_cancel h) fun b _ ↦ by
        rw [hF]
        exact Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ ite_sq_nonneg _ _
  have h3 : ∀ b ∈ Z, ∑ v ∈ V, ∑ x ∈ X, F v x b ≤ N * ∑ α, ∑ β, defect U b α β ^ 2 := by
    intro b hb
    have h4 : ∑ v ∈ V, ∑ x ∈ X, F v x b = ∑ p ∈ X ×ˢ V, F p.2 p.1 b :=
      (Finset.sum_product_right X V fun p ↦ F p.2 p.1 b).symm
    rw [h4, Finset.mul_sum]
    simp only [hF]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rcases eq_or_ne α β with h | h
    · subst h
      rw [defect_self]
      norm_num
    · exact mul_le_mul_of_nonneg_right (hcard b hb α β h) (sq_nonneg _)
  calc _ ≤ ∑ v ∈ V, ∑ x ∈ X, ∑ b ∈ Z, F v x b :=
        Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun x hx ↦ h1 v hv x hx
    _ = ∑ v ∈ V, ∑ b ∈ Z, ∑ x ∈ X, F v x b :=
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    _ = ∑ b ∈ Z, ∑ v ∈ V, ∑ x ∈ X, F v x b := Finset.sum_comm
    _ ≤ ∑ b ∈ Z, N * ∑ α, ∑ β, defect U b α β ^ 2 := Finset.sum_le_sum h3
    _ = _ := (Finset.mul_sum _ _ _).symm

end Exchange

/-! ## Section 4. The sites off the mesh, at the walls of its boxes, and the cells at the walls -/

section Walls

variable {M J T : ℕ} {x z : Fin 4 → ℤ} {μ ν : Fin 4}

theorem mesh_numbers (M : ℕ) {i : ℕ} (hi : i < J) : ∃ P T : ℕ, P = 2 ^ i ∧ T = 2 ^ J ∧ 1 ≤ P ∧
    2 * P ≤ T ∧ lo J i = 2 * (P : ℤ) - 2 * T ∧
    lo J i + (side M J i : ℤ) = M + 2 * (T : ℤ) - 2 * P ∧ lo J (i + 1) = 4 * (P : ℤ) - 2 * T ∧
    lo J (i + 1) + (side M J (i + 1) : ℤ) = M + 2 * (T : ℤ) - 4 * P := by
  have h1 : 2 ^ (i + 1) ≤ 2 ^ J := two_pow_le hi
  have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
  refine ⟨2 ^ i, 2 ^ J, rfl, rfl, Nat.one_le_two_pow, by omega, rfl, lo_add_side hi.le, ?_, ?_⟩
  · rw [lo, h2]
    push_cast
    ring
  · rw [lo_add_side hi, h2]
    push_cast
    ring

theorem grid_numbers {i : ℕ} (hi : i ≤ J) : 1 ≤ 2 ^ (i - 1) ∧ 1 ≤ 2 ^ i ∧
    2 ^ i ≤ 2 * 2 ^ (i - 1) ∧ 2 ^ (i - 1) ∣ 2 ^ J ∧ 2 ^ i ≤ 2 ^ J := by
  refine ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, ?_, pow_dvd_pow 2 (by omega), two_pow_le hi⟩
  rw [← pow_succ']
  exact two_pow_le (by omega)

/-- **(3) `WallSite`.** The site is the corner of a plaquette between the boxes `i` and `i + 1`. -/
def WallSite (M J i : ℕ) (x : Fin 4 → ℤ) : Prop :=
  (∀ k, lo J i ≤ x k ∧ x k ≤ lo J i + side M J i) ∧
    ∃ k, x k < lo J (i + 1) ∨ lo J (i + 1) + side M J (i + 1) ≤ x k

theorem wallSite_of {i : ℕ} (h1 : InMesh M J i x μ ν) (h2 : ¬InMesh M J (i + 1) x μ ν) :
    WallSite M J i x := by
  obtain ⟨h3, h4, h5, h6⟩ := inMesh_iff.mp h1
  refine ⟨h4, ?_⟩
  by_contra hc
  push Not at hc
  exact h2 (inMesh_iff.mpr ⟨h3, fun k ↦ ⟨(hc k).1, (hc k).2.le⟩, (hc μ).2, (hc ν).2⟩)

/-- **(3) `OffSite`.** The site is not the corner of a plaquette inside the first box in every
    plane. -/
def OffSite (M J : ℕ) (x : Fin 4 → ℤ) : Prop :=
  ∃ k, x k < lo J 0 ∨ lo J 0 + side M J 0 ≤ x k

theorem offSite_of (hne : μ ≠ ν) (h : ¬InMesh M J 0 x μ ν) : OffSite M J x := by
  by_contra hc
  unfold OffSite at hc
  push Not at hc
  exact h (inMesh_iff.mpr ⟨hne, fun k ↦ ⟨(hc k).1, (hc k).2.le⟩, (hc μ).2, (hc ν).2⟩)

/-- **(3) `region`.** The sites within five sides `T` of the middle. -/
def region (M T : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(5 * (T : ℤ))) (M + 5 * (T : ℤ))

theorem mem_region : x ∈ region M T ↔ ∀ i, -(5 * (T : ℤ)) ≤ x i ∧ x i ≤ M + 5 * (T : ℤ) := by
  rw [region, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Icc

/-- **(3) `layer`.** The layer round the middle: the sites within six sides `T` of it that lie less
    than three sides inside. -/
def layer (M T : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Finset.Icc (-(5 * (T : ℤ))) (M + 6 * (T : ℤ))).filter
    fun b ↦ ∃ k, b k < 3 * (T : ℤ) ∨ M - 3 * (T : ℤ) ≤ b k

theorem mem_layer : x ∈ layer M T ↔ (∀ i, -(5 * (T : ℤ)) ≤ x i ∧ x i ≤ M + 6 * (T : ℤ)) ∧
    ∃ k, x k < 3 * (T : ℤ) ∨ M - 3 * (T : ℤ) ≤ x k := by
  rw [layer, Finset.mem_filter, Fintype.mem_piFinset]
  exact and_congr_left' (forall_congr' fun i ↦ Finset.mem_Icc)

/-- **(3) `cells`.** The cells of the side `T` of the middle, by their first corners. -/
def cells (M T : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Finset.Icc 0 (M : ℤ)).filter
    fun z ↦ (∀ i, (T : ℤ) ∣ z i) ∧ ∀ i, z i + T ≤ M

theorem mem_cells : z ∈ cells M T ↔ (∀ i, (T : ℤ) ∣ z i) ∧ ∀ i, 0 ≤ z i ∧ z i + T ≤ M := by
  rw [cells, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun i ↦ ⟨(Finset.mem_Icc.mp (h1 i)).1, h3 i⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ Finset.mem_Icc.mpr ⟨(h2 i).1, by have := (h2 i).2; omega⟩, h1, fun i ↦ (h2 i).2⟩

/-- **(3) `AtWall`.** The cell of the side `T` with the first corner `z` lies at a wall of the
    middle. -/
def AtWall (M T : ℕ) (z : Fin 4 → ℤ) : Prop := ∃ i, z i = 0 ∨ z i + (T : ℤ) = M

/-- **(3) `onPlanes`.** The sites of a set on the planes of the grid of the side `T` along the axes
    of `K`. -/
def onPlanes (T : ℕ) (K : Finset (Fin 4)) (Y : Finset (Fin 4 → ℤ)) : Finset (Fin 4 → ℤ) :=
  Y.filter fun x ↦ ∀ l ∈ K, (T : ℤ) ∣ x l

theorem mem_onPlanes {K : Finset (Fin 4)} {Y : Finset (Fin 4 → ℤ)} :
    x ∈ onPlanes T K Y ↔ x ∈ Y ∧ ∀ l ∈ K, (T : ℤ) ∣ x l := Finset.mem_filter

end Walls

/-! ## Section 5. The three sums over the positions -/

section Sums

variable {M J : ℕ}

open scoped Classical in
theorem pow_mul_sum_near_le (U : Field4) {T : ℕ} (hT : 1 ≤ T) (K : Finset (Fin 4))
    {X Z : Finset (Fin 4 → ℤ)} {R g : ℕ} {B : ℝ}
    (hZ : ∀ v ∈ offsets T, ∀ x ∈ X, ∀ y ∈ sitesNear x R, y + v ∈ Z)
    (hcard : ∀ b ∈ Z, ∀ α β : Fin 4, α ≠ β →
      (T : ℝ) ^ K.card * (((X ×ˢ offsets T).filter fun p ↦
        b - p.2 ∈ sitesNear p.1 R ∧ OnGrid g (b - p.2) α β).card : ℝ) ≤ B) :
    (T : ℝ) ^ K.card * ∑ v ∈ offsets T, ∑ x ∈ X, near g R (shiftField U v) x ≤
      B * fieldSum Z U := by
  have hT0 : (0 : ℝ) < (T : ℝ) ^ K.card := pow_pos (by exact_mod_cast hT) _
  have h := sum_near_offsets_le U (N := B / (T : ℝ) ^ K.card) hZ fun b hb α β hαβ ↦
    (le_div_iff₀' hT0).mpr (hcard b hb α β hαβ)
  calc _ ≤ (T : ℝ) ^ K.card * (B / (T : ℝ) ^ K.card * fieldSum Z U) :=
        mul_le_mul_of_nonneg_left h hT0.le
    _ = B * fieldSum Z U := by field_simp

/-- **(4) `sum_off_le`.** Off the mesh the new field is the old one, and over all positions every
    plaquette lies on the planes the right number of times. -/
theorem sum_off_le (U : Field4) {T : ℕ} (hT : 1 ≤ T) (K : Finset (Fin 4))
    {X Z : Finset (Fin 4 → ℤ)} (hX : ∀ x ∈ X, ∀ l ∈ K, (T : ℤ) ∣ x l)
    (hZ : ∀ v ∈ offsets T, ∀ x ∈ X, x + v ∈ Z) :
    (T : ℝ) ^ K.card * ∑ v ∈ offsets T, fieldSum X (shiftField U v) ≤
      36 ^ 4 * (T : ℝ) ^ 4 * fieldSum Z U := by
  classical
  have h1 : ∀ v ∈ offsets T, fieldSum X (shiftField U v) ≤
      ∑ x ∈ X, near 1 0 (shiftField U v) x := fun v _ ↦ by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hx : x ∈ sitesNear x 0 := mem_sitesNear.mpr fun i ↦ by push_cast; omega
    have hgr : ∀ a b, OnGrid 1 x a b := fun a b i _ _ ↦ by
      rw [Nat.cast_one]
      exact one_dvd _
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ near_term_nonneg 1 (shiftField U v) y a b) hx)
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ite_eq_left (hgr a b)]
  have hT0 : (0 : ℝ) < (T : ℝ) ^ K.card := pow_pos (by exact_mod_cast hT) _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hT0.le).trans ?_
  refine pow_mul_sum_near_le U hT K (fun v hv x hx y hy ↦ ?_) fun b _ α β hαβ ↦ ?_
  · have h2 := mem_sitesNear.mp hy
    have h3 : y = x := funext fun i ↦ by
      have h4 := h2 i
      push_cast at h4
      omega
    rw [h3]
    exact hZ v hv x hx
  · have h2 := card_pairs_le (T := T) (P := 1) (g := 1) le_rfl le_rfl (by norm_num) (one_dvd _) hT K
      hαβ b (fun _ ↦ False) 0 (s := (X ×ˢ offsets T).filter fun p ↦
        b - p.2 ∈ sitesNear p.1 0 ∧ OnGrid 1 (b - p.2) α β) fun p hp m ↦ by
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp hp
      obtain ⟨h6, h7⟩ := Finset.mem_product.mp h3
      have h8 := mem_sitesNear.mp h4 m
      have h9 := mem_offsets.mp h7 m
      rw [Pi.sub_apply] at h8
      push_cast at h8
      exact ⟨by push_cast; omega, by push_cast; omega, h9.1, h9.2, fun _ ↦ by
        rw [Nat.cast_one]
        exact one_dvd _, fun h ↦ by
          rw [add_sub_cancel_right]
          exact hX p.1 h6 m h, fun h ↦ h.elim, fun _ h ↦ h.elim⟩
    refine h2.trans (le_of_eq ?_)
    simp

/-- A multiple of `T` near a wall of a box is there only for a wide slab. -/
theorem wide_of_dvd {P T : ℕ} {t : ℤ} (hM : (T : ℤ) ∣ M) (ht : (T : ℤ) ∣ t)
    (h : 2 * (P : ℤ) - 2 * T ≤ t ∧ t < 4 * (P : ℤ) - 2 * T ∨
      M + 2 * (T : ℤ) - 4 * P ≤ t ∧ t ≤ M + 2 * (T : ℤ) - 2 * P) (hP : 1 ≤ P) :
    T ≤ 4 * P := by
  by_contra hc
  rcases h with h | h
  · have h1 : (T : ℤ) ∣ -(2 * (T : ℤ)) := (Dvd.intro_left 2 rfl).neg_right
    have h2 := add_le_of_dvd h1 ht (by omega)
    omega
  · have h1 : (T : ℤ) ∣ M + 2 * (T : ℤ) := dvd_add hM (Dvd.intro_left 2 rfl)
    have h2 := add_le_of_dvd ht h1 (by omega)
    omega

/-- **(4) `sum_shell_le`.** THE SHELL NUMBER `i` OVER ALL POSITIONS. The plaquettes of the old field
    near the corners of the shell that lie on the planes of `K`, times `T` for each axis of `K`: at
    most a number times `8 ^ i 8 ^ J` times the sum over the layer. -/
theorem sum_shell_le (U : Field4) (hM : 2 ^ J ∣ M) {i : ℕ} (hi : i < J) (K : Finset (Fin 4))
    {X Z : Finset (Fin 4 → ℤ)}
    (hX : ∀ x ∈ X, (∀ l ∈ K, ((2 ^ J : ℕ) : ℤ) ∣ x l) ∧ WallSite M J i x)
    (hZ : ∀ v ∈ offsets (2 ^ J), ∀ x ∈ X, ∀ y ∈ sitesNear x (2 * 2 ^ i), y + v ∈ Z) :
    ((2 ^ J : ℕ) : ℝ) ^ K.card * ∑ v ∈ offsets (2 ^ J), ∑ x ∈ X,
        near (2 ^ (i - 1)) (2 * 2 ^ i) (shiftField U v) x ≤
      8 * (36 ^ 4 * ((2 ^ i : ℕ) : ℝ) ^ 3 * ((2 ^ J : ℕ) : ℝ) ^ 3) * fieldSum Z U := by
  classical
  obtain ⟨hg1, hP1, hPg, hgT, hPT⟩ := grid_numbers hi.le
  obtain ⟨P, T, hP, hT, -, h2P, e1, e2, e3, e4⟩ := mesh_numbers M hi
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (i - 1) := ⟨_, rfl⟩
  rw [← hT] at hM hX hZ hgT hPT ⊢
  rw [← hP] at hZ hP1 hPg hPT ⊢
  rw [← hg] at hg1 hPg hgT ⊢
  have hT1 : 1 ≤ T := hP1.trans hPT
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP1
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have hMz : (T : ℤ) ∣ M := by exact_mod_cast hM
  refine pow_mul_sum_near_le U hT1 K hZ fun b _ α β hαβ ↦ ?_
  obtain ⟨F, hF⟩ : ∃ F, F = (X ×ˢ offsets T).filter fun p ↦
    b - p.2 ∈ sitesNear p.1 (2 * P) ∧ OnGrid g (b - p.2) α β := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨Sl, hSl⟩ : ∃ Sl : Fin 4 → ℤ → Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)), ∀ k w, Sl k w =
      F.filter fun p ↦ w ≤ p.1 k ∧ p.1 k ≤ w + 2 * P ∧ (k ∈ K → T ≤ 4 * P) := ⟨_, fun _ _ ↦ rfl⟩
  have hslab : ∀ k w, (T : ℝ) ^ K.card * ((Sl k w).card : ℝ) ≤
      36 ^ 4 * (P : ℝ) ^ 3 * (T : ℝ) ^ 3 := by
    intro k w
    have h1 := card_pairs_le hP1 hg1 hPg hgT hPT K hαβ b (fun m ↦ m = k) w (s := Sl k w)
      fun p hp m ↦ by
        rw [hSl, hF] at hp
        obtain ⟨h2, h3, h4, h5⟩ := Finset.mem_filter.mp hp
        obtain ⟨h6, h7, h8⟩ := Finset.mem_filter.mp h2
        obtain ⟨h9, h10⟩ := Finset.mem_product.mp h6
        have h11 := mem_sitesNear.mp h7 m
        have h12 := mem_offsets.mp h10 m
        rw [Pi.sub_apply] at h11
        push_cast at h11
        refine ⟨by omega, by omega, h12.1, h12.2, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h h' ↦ ?_⟩
        · rw [not_or] at h
          exact h8 m h.1 h.2
        · rw [add_sub_cancel_right]
          exact (hX p.1 h9).1 m h
        · rw [add_sub_cancel_right, h]
          exact ⟨h3, h4⟩
        · exact h5 (h' ▸ h)
    refine h1.trans (le_of_eq ?_)
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]
    field_simp
  have hcov : F ⊆ Finset.univ.biUnion fun k ↦
      Sl k (2 * (P : ℤ) - 2 * T) ∪ Sl k (M + 2 * (T : ℤ) - 4 * P) := by
    intro p hp
    have hp' := hp
    rw [hF] at hp'
    have h1 := hX p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1
    obtain ⟨h2, k, h3⟩ := h1.2
    have h4 := h2 k
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    rcases h3 with h3 | h3
    · refine Finset.mem_union_left _ ?_
      rw [hSl]
      exact Finset.mem_filter.mpr ⟨hp, by omega, by omega, fun h ↦
        wide_of_dvd hMz (h1.1 k h) (Or.inl (by omega)) hP1⟩
    · refine Finset.mem_union_right _ ?_
      rw [hSl]
      exact Finset.mem_filter.mpr ⟨hp, by omega, by omega, fun h ↦
        wide_of_dvd hMz (h1.1 k h) (Or.inr (by omega)) hP1⟩
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun k _ ↦ Finset.card_union_le (Sl k (2 * (P : ℤ) - 2 * T))
      (Sl k (M + 2 * (T : ℤ) - 4 * P))))
  have h2 : (F.card : ℝ) ≤ ∑ k : Fin 4, (((Sl k (2 * (P : ℤ) - 2 * T)).card : ℝ) +
      (Sl k (M + 2 * (T : ℤ) - 4 * P)).card) := by exact_mod_cast h1
  calc (T : ℝ) ^ K.card * (F.card : ℝ)
      ≤ (T : ℝ) ^ K.card * ∑ k : Fin 4, (((Sl k (2 * (P : ℤ) - 2 * T)).card : ℝ) +
          (Sl k (M + 2 * (T : ℤ) - 4 * P)).card) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∑ k : Fin 4, ((T : ℝ) ^ K.card * ((Sl k (2 * (P : ℤ) - 2 * T)).card : ℝ) +
          (T : ℝ) ^ K.card * ((Sl k (M + 2 * (T : ℤ) - 4 * P)).card : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _
    _ ≤ ∑ _k : Fin 4, 2 * (36 ^ 4 * (P : ℝ) ^ 3 * (T : ℝ) ^ 3) :=
        Finset.sum_le_sum fun k _ ↦ by
          linarith [hslab k (2 * (P : ℤ) - 2 * T), hslab k (M + 2 * (T : ℤ) - 4 * P)]
    _ = 8 * (36 ^ 4 * (P : ℝ) ^ 3 * (T : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **(4) `sum_corners_le`.** The plaquettes near the corners of the cells, over all positions. -/
theorem sum_corners_le (U : Field4) {X Z : Finset (Fin 4 → ℤ)}
    (hX : ∀ x ∈ X, ∀ l, ((2 ^ J : ℕ) : ℤ) ∣ x l)
    (hZ : ∀ v ∈ offsets (2 ^ J), ∀ x ∈ X, ∀ y ∈ sitesNear x (2 * 2 ^ J), y + v ∈ Z) :
    ∑ v ∈ offsets (2 ^ J), ∑ x ∈ X, near (2 ^ (J - 1)) (2 * 2 ^ J) (shiftField U v) x ≤
      36 ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 2 * fieldSum Z U := by
  classical
  obtain ⟨hg1, hT1, hTg, hgT, -⟩ := grid_numbers (le_refl J)
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ J := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ (J - 1) := ⟨_, rfl⟩
  rw [← hT] at hX hZ hT1 hTg hgT ⊢
  rw [← hg] at hg1 hTg hgT ⊢
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have h := pow_mul_sum_near_le U hT1 Finset.univ (g := g) (B := 36 ^ 4 * (T : ℝ) ^ 2 * (T : ℝ) ^ 4)
    hZ fun b _ α β hαβ ↦ by
      have h1 := card_pairs_le hT1 hg1 hTg hgT le_rfl Finset.univ hαβ b (fun _ ↦ False) 0
        (s := (X ×ˢ offsets T).filter fun p ↦
          b - p.2 ∈ sitesNear p.1 (2 * T) ∧ OnGrid g (b - p.2) α β) fun p hp m ↦ by
          obtain ⟨h6, h7, h8⟩ := Finset.mem_filter.mp hp
          obtain ⟨h9, h10⟩ := Finset.mem_product.mp h6
          have h11 := mem_sitesNear.mp h7 m
          have h12 := mem_offsets.mp h10 m
          rw [Pi.sub_apply] at h11
          push_cast at h11
          refine ⟨by omega, by omega, h12.1, h12.2, fun h ↦ ?_, fun _ ↦ ?_, fun h ↦ h.elim,
            fun _ h ↦ h.elim⟩
          · rw [not_or] at h
            exact h8 m h.1 h.2
          · rw [add_sub_cancel_right]
            exact hX p.1 h9 m
      refine h1.trans (le_of_eq ?_)
      simp
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hT4 : (0 : ℝ) < (T : ℝ) ^ 4 := by positivity
  refine le_of_mul_le_mul_left ?_ hT4
  refine h.trans (le_of_eq ?_)
  ring

end Sums

/-! ## Section 6. The plaquettes of one mesh, part by part -/

section Parts

variable {M J : ℕ}

open scoped Classical in
/-- Every plaquette is off the first box, in one shell, or in the middle. -/
theorem sq_defect_le_parts (M J : ℕ) (W : Field4) (x : Fin 4 → ℤ) (μ ν : Fin 4) :
    defect W x μ ν ^ 2 ≤ (if ¬InMesh M J 0 x μ ν then defect W x μ ν ^ 2 else 0) +
      (∑ i ∈ Finset.range J, if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then
        defect W x μ ν ^ 2 else 0) +
      (if InMesh M J J x μ ν then defect W x μ ν ^ 2 else 0) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i, t i =
      if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then defect W x μ ν ^ 2 else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [← ht]
  have h0 : ∀ i ∈ Finset.range J, 0 ≤ t i := fun i _ ↦ by
    rw [ht]
    exact ite_sq_nonneg _ _
  have h1 := Finset.sum_nonneg h0
  have h2 := ite_sq_nonneg (¬InMesh M J 0 x μ ν) (defect W x μ ν)
  have h3 := ite_sq_nonneg (InMesh M J J x μ ν) (defect W x μ ν)
  by_cases hl : InMesh M J J x μ ν
  · have h4 : (if InMesh M J J x μ ν then defect W x μ ν ^ 2 else 0) = defect W x μ ν ^ 2 :=
      ite_eq_left hl
    linarith
  · by_cases hf : InMesh M J 0 x μ ν
    · obtain ⟨i, hi, h5⟩ : ∃ i < J, InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν := by
        by_contra hc
        push Not at hc
        have h6 : ∀ n ≤ J, InMesh M J n x μ ν := fun n ↦ by
          induction n with
          | zero => exact fun _ ↦ hf
          | succ n ih => exact fun hn ↦ hc n hn (ih (Nat.le_of_succ_le hn))
        exact hl (h6 J le_rfl)
      have h6 := Finset.single_le_sum h0 (Finset.mem_range.mpr hi)
      have h7 : t i = defect W x μ ν ^ 2 := (ht i).trans (ite_eq_left h5)
      linarith
    · have h4 : (if ¬InMesh M J 0 x μ ν then defect W x μ ν ^ 2 else 0) = defect W x μ ν ^ 2 :=
        ite_eq_left hf
      linarith

/-- The number of the sites of one closed cell on the planes of `K`. -/
theorem card_cell_planes_le {T : ℕ} (hT : 1 ≤ T) (K : Finset (Fin 4)) (Y : Finset (Fin 4 → ℤ))
    (z : Fin 4 → ℤ) : (T : ℝ) ^ K.card *
      (((onPlanes T K Y).filter fun x ↦ ∀ i, z i ≤ x i ∧ x i ≤ z i + T).card : ℝ) ≤
        16 * (T : ℝ) ^ 4 := by
  classical
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : (((onPlanes T K Y).filter fun x ↦ ∀ i, z i ≤ x i ∧ x i ≤ z i + T).card : ℝ) ≤
      ∏ i, if i ∈ K then (2 : ℝ) else 2 * T := by
    refine card_le_of_sides (B := fun i ↦ if i ∈ K then
      (Finset.Icc (z i) (z i + (T : ℤ))).filter fun t ↦ (T : ℤ) ∣ 0 - t else
        Finset.Icc (z i) (z i + (T : ℤ))) (fun x hx i ↦ ?_) fun i ↦ ?_
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
      have h4 := Finset.mem_Icc.mpr (h3 i)
      by_cases hi : i ∈ K
      · rw [ite_eq_left hi]
        exact Finset.mem_filter.mpr ⟨h4, (dvd_zero _).sub ((mem_onPlanes.mp h2).2 i hi)⟩
      · rw [ite_eq_right hi]
        exact h4
    · by_cases hi : i ∈ K
      · rw [ite_eq_left hi, ite_eq_left hi]
        have h2 := card_grid_le (g := T) (by omega) 0 (z i) T
        rw [Nat.div_self (by omega)] at h2
        exact_mod_cast h2
      · rw [ite_eq_right hi, ite_eq_right hi]
        refine card_Icc_le ?_ (by positivity)
        push_cast
        linarith
  have h2 : (T : ℝ) ^ K.card = ∏ m, if m ∈ K then (T : ℝ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  calc _ ≤ (T : ℝ) ^ K.card * ∏ i, (if i ∈ K then (2 : ℝ) else 2 * T) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∏ _i : Fin 4, 2 * (T : ℝ) := by
        rw [h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    _ = 16 * (T : ℝ) ^ 4 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

open scoped Classical in
/-- **(5) `sum_middle_le`.** The plaquettes of the middle on the planes of `K` by the bounds of its
    cells. -/
theorem sum_middle_le {T : ℕ} (hT : 1 ≤ T) (hM : T ∣ M) {W : Field4} {A : (Fin 4 → ℤ) → ℝ}
    (hA0 : ∀ z, 0 ≤ A z) (hA : ∀ z ∈ cells M T, ∀ x μ ν, PlaqIn z T Finset.univ x μ ν →
      defect W x μ ν ^ 2 ≤ A z) {Q : (Fin 4 → ℤ) → Fin 4 → Fin 4 → Prop}
    (hQ : ∀ x μ ν, Q x μ ν → PlaqIn (0 : Fin 4 → ℤ) M Finset.univ x μ ν) (K : Finset (Fin 4))
    (Y : Finset (Fin 4 → ℤ)) :
    (T : ℝ) ^ K.card * ∑ x ∈ onPlanes T K Y, ∑ μ, ∑ ν,
        (if Q x μ ν then defect W x μ ν ^ 2 else 0) ≤
      256 * (T : ℝ) ^ 4 * ∑ z ∈ cells M T, A z := by
  have h1 : ∀ x ∈ onPlanes T K Y, ∑ μ, ∑ ν, (if Q x μ ν then defect W x μ ν ^ 2 else 0) ≤
      16 * ∑ z ∈ cells M T, if ∀ i, z i ≤ x i ∧ x i ≤ z i + T then A z else 0 := by
    intro x _
    have h0 : ∀ z ∈ cells M T, (0 : ℝ) ≤ if ∀ i, z i ≤ x i ∧ x i ≤ z i + T then A z else 0 :=
      fun z _ ↦ by
        split_ifs
        · exact hA0 z
        · exact le_rfl
    rw [← sum_axes_const]
    refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
    by_cases hq : Q x μ ν
    · rw [ite_eq_left hq]
      obtain ⟨z, hz, hzR, hpz⟩ := exists_cell (by omega) (fun _ ↦ dvd_zero _) hM (hQ x μ ν hq)
      have hzc : z ∈ cells M T := mem_cells.mpr ⟨hz, fun i ↦ by
        have h2 := hzR i
        have h3 : (0 : Fin 4 → ℤ) i = 0 := rfl
        omega⟩
      have h2 : ∀ i, z i ≤ x i ∧ x i ≤ z i + T := (plaqIn_univ_iff.mp hpz).2.1
      refine (hA z hzc x μ ν hpz).trans ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 hzc)
      exact (ite_eq_left h2).symm
    · rw [ite_eq_right hq]
      exact Finset.sum_nonneg h0
  calc _ ≤ (T : ℝ) ^ K.card * ∑ x ∈ onPlanes T K Y, 16 * ∑ z ∈ cells M T,
        (if ∀ i, z i ≤ x i ∧ x i ≤ z i + T then A z else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
    _ = ∑ z ∈ cells M T, 16 * A z * ((T : ℝ) ^ K.card *
          (((onPlanes T K Y).filter fun x ↦ ∀ i, z i ≤ x i ∧ x i ≤ z i + T).card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ z ∈ cells M T, 16 * A z * (16 * (T : ℝ) ^ 4) :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (card_cell_planes_le hT K Y z)
          (mul_nonneg (by norm_num) (hA0 z))
    _ = 256 * (T : ℝ) ^ 4 * ∑ z ∈ cells M T, A z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring

variable {U h W : Field4} {C : ℝ}

open scoped Classical in
/-- Off the first box the mesh is the old field. -/
theorem sum_part_off_le (hW : MeshWith C M J U h W) (X : Finset (Fin 4 → ℤ)) :
    ∑ x ∈ X, ∑ μ, ∑ ν, (if ¬InMesh M J 0 x μ ν then defect W x μ ν ^ 2 else 0) ≤
      fieldSum (X.filter (OffSite M J)) U := by
  rw [fieldSum, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : OffSite M J x
  · rw [ite_eq_left hx]
    refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
    by_cases hm : InMesh M J 0 x μ ν
    · rw [ite_eq_right (not_not.mpr hm)]
      exact sq_nonneg _
    · rw [ite_eq_left hm]
      rcases eq_or_ne μ ν with h1 | h1
      · rw [h1, defect_self, defect_self]
      · rw [defect_eq_of_not_in hW.out h1 hm]
  · rw [ite_eq_right hx]
    refine le_of_eq (Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_)
    by_cases hm : InMesh M J 0 x μ ν
    · exact ite_eq_right (not_not.mpr hm)
    · rw [ite_eq_left hm]
      rcases eq_or_ne μ ν with h1 | h1
      · rw [h1, defect_self]
        norm_num
      · exact absurd (offSite_of h1 hm) hx

open scoped Classical in
/-- In the shell number `i` the plaquettes of the mesh are paid by the old field near them. -/
theorem sum_part_shell_le (hW : MeshWith C M J U h W) {i : ℕ} (hi : i < J)
    (X : Finset (Fin 4 → ℤ)) :
    ∑ x ∈ X, ∑ μ, ∑ ν, (if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then
        defect W x μ ν ^ 2 else 0) ≤
      16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 *
        ∑ x ∈ X.filter (WallSite M J i), near (2 ^ (i - 1)) (2 * 2 ^ i) U x := by
  have hP : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos two_pos
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = ((2 ^ i : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : WallSite M J i x
  · rw [ite_eq_left hx]
    have hn := near_nonneg (2 ^ (i - 1)) (2 * 2 ^ i) U x
    have e : 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x =
        16 * (C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x) := by ring
    rw [e, ← sum_axes_const]
    refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
    by_cases hm : InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν
    · rw [ite_eq_left hm]
      have h1 := hW.shell i hi x μ ν hm.1 hm.2
      have h2 : dev (2 ^ i) (2 ^ (i - 1)) U x ^ 2 ≤
          ((2 ^ i : ℕ) : ℝ) ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x := by
        rw [sq_dev]
        exact min_le_right _ _
      have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (defect_nonneg W x μ ν)) h1 2
      rw [← hPd] at h2 h3 hP ⊢
      rw [mul_pow, mul_pow] at h3
      have h4 : (P ^ 2) ^ 2 * defect W x μ ν ^ 2 ≤
          C ^ 2 * (P ^ 2 * near (2 ^ (i - 1)) (2 * 2 ^ i) U x) :=
        h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C))
      have hP2 : (0 : ℝ) < P ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hP2]
      refine le_of_mul_le_mul_left ?_ hP2
      linarith
    · rw [ite_eq_right hm]
      positivity
  · rw [ite_eq_right hx]
    refine le_of_eq (Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_)
    exact ite_eq_right fun hm ↦ hx (wallSite_of hm.1 hm.2)

open scoped Classical in
/-- In the middle the plaquettes of the mesh are paid by the products round the squares of the
    coarse edges, and near its walls by the old field too. -/
theorem sum_part_middle_le (hM : 2 ^ J ∣ M) (hW : MeshWith C M J U h W) {s : (Fin 4 → ℤ) → ℝ}
    (hs0 : ∀ z, 0 ≤ s z) (hs : ∀ z ∈ cells M (2 ^ J), ∀ z' i k, i ≠ k →
      FaceOf z (2 ^ J) z' {i, k} → edgeSquare U h M (2 ^ J) z' i k ≤ s z) (K : Finset (Fin 4))
    (Y : Finset (Fin 4 → ℤ)) :
    ((2 ^ J : ℕ) : ℝ) ^ K.card * ∑ x ∈ onPlanes (2 ^ J) K Y, ∑ μ, ∑ ν,
        (if InMesh M J J x μ ν then defect W x μ ν ^ 2 else 0) ≤
      512 * C ^ 2 * ∑ z ∈ cells M (2 ^ J), s z ^ 2 + 512 * C ^ 2 * ((2 ^ J : ℕ) : ℝ) ^ 2 *
        ∑ z ∈ (cells M (2 ^ J)).filter (AtWall M (2 ^ J)),
          near (2 ^ (J - 1)) (2 * 2 ^ J) U z := by
  have hT : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos two_pos
  obtain ⟨B, hB⟩ : ∃ B : (Fin 4 → ℤ) → ℝ, ∀ z, B z = if AtWall M (2 ^ J) z then
        ((2 ^ J : ℕ) : ℝ) ^ 2 * near (2 ^ (J - 1)) (2 * 2 ^ J) U z else 0 := ⟨_, fun _ ↦ rfl⟩
  have hB0 : ∀ z, 0 ≤ B z := fun z ↦ by
    rw [hB]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (near_nonneg _ _ _ _)
    · exact le_rfl
  have h1 := sum_middle_le (T := 2 ^ J) Nat.one_le_two_pow hM (W := W)
    (A := fun z ↦ C ^ 2 / ((2 ^ J : ℕ) : ℝ) ^ 4 * (2 * s z ^ 2 + 2 * B z))
    (fun z ↦ mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (hB0 z))))
    (fun z hz x μ ν hp ↦ ?_) (Q := InMesh M J J) (fun x μ ν hm ↦ ?_) K Y
  · refine h1.trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_filter]
    have e : ∑ z ∈ cells M (2 ^ J), B z = ((2 ^ J : ℕ) : ℝ) ^ 2 * ∑ z ∈ cells M (2 ^ J),
        if AtWall M (2 ^ J) z then near (2 ^ (J - 1)) (2 * 2 ^ J) U z else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hB, mul_ite, mul_zero]
    rw [e]
    field_simp
    ring
  · -- one plaquette of a cell
    obtain ⟨hz1, hz2⟩ := mem_cells.mp hz
    obtain ⟨S, hS⟩ : ∃ S, S = s z + √(B z) := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ add_nonneg (hs0 z) (Real.sqrt_nonneg _)
    have h2 := hW.cell z S hS0 hz1 hz2 (fun z' i k hik hf ↦
      (hs z hz z' i k hik hf).trans (by
        rw [hS]
        linarith [Real.sqrt_nonneg (B z)])) (fun hw ↦ by
          have hw' : AtWall M (2 ^ J) z := hw
          have h3 : dev (2 ^ J) (2 ^ (J - 1)) U z ≤ √(B z) := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [sq_dev, hB, ite_eq_left hw']
            exact min_le_right _ _
          rw [hS]
          linarith [hs0 z]) x μ ν hp
    have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (defect_nonneg W x μ ν)) h2 2
    have h4 : S ^ 2 ≤ 2 * s z ^ 2 + 2 * B z := by
      have h5 := Real.sq_sqrt (hB0 z)
      rw [hS]
      nlinarith [sq_nonneg (s z - √(B z))]
    rw [mul_pow, mul_pow] at h3
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg C))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h5
    ring
  · unfold InMesh at hm
    rwa [cor_last, side_last] at hm

open scoped Classical in
/-- **(5) `fieldSum_mesh_le`.** The plaquettes of one mesh on the planes of the grid: off the first
    box, in the shells, and in the middle. -/
theorem fieldSum_mesh_le (hM : 2 ^ J ∣ M) (hW : MeshWith C M J U h W) {s : (Fin 4 → ℤ) → ℝ}
    (hs0 : ∀ z, 0 ≤ s z) (hs : ∀ z ∈ cells M (2 ^ J), ∀ z' i k, i ≠ k →
      FaceOf z (2 ^ J) z' {i, k} → edgeSquare U h M (2 ^ J) z' i k ≤ s z) (K : Finset (Fin 4))
    (Y : Finset (Fin 4 → ℤ)) :
    ((2 ^ J : ℕ) : ℝ) ^ K.card * fieldSum (onPlanes (2 ^ J) K Y) W ≤
      ((2 ^ J : ℕ) : ℝ) ^ K.card * fieldSum ((onPlanes (2 ^ J) K Y).filter (OffSite M J)) U +
      ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 *
        (((2 ^ J : ℕ) : ℝ) ^ K.card * ∑ x ∈ (onPlanes (2 ^ J) K Y).filter (WallSite M J i),
          near (2 ^ (i - 1)) (2 * 2 ^ i) U x) +
      (512 * C ^ 2 * ∑ z ∈ cells M (2 ^ J), s z ^ 2 + 512 * C ^ 2 * ((2 ^ J : ℕ) : ℝ) ^ 2 *
        ∑ z ∈ (cells M (2 ^ J)).filter (AtWall M (2 ^ J)),
          near (2 ^ (J - 1)) (2 * 2 ^ J) U z) := by
  have a3 := sum_part_middle_le hM hW hs0 hs K Y
  obtain ⟨X, hX⟩ : ∃ X, X = onPlanes (2 ^ J) K Y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hX, ← ht] at a3
  rw [← hX, ← ht]
  have ht0 : 0 < t := by
    rw [ht]
    exact_mod_cast Nat.pow_pos two_pos
  have a1 := sum_part_off_le hW X
  have a4 : fieldSum X W ≤
      ∑ x ∈ X, ∑ μ, ∑ ν, (if ¬InMesh M J 0 x μ ν then defect W x μ ν ^ 2 else 0) +
      ∑ i ∈ Finset.range J, ∑ x ∈ X, ∑ μ, ∑ ν,
        (if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then defect W x μ ν ^ 2 else 0) +
      ∑ x ∈ X, ∑ μ, ∑ ν, (if InMesh M J J x μ ν then defect W x μ ν ^ 2 else 0) := by
    have b1 : ∑ i ∈ Finset.range J, ∑ x ∈ X, ∑ μ, ∑ ν,
        (if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then defect W x μ ν ^ 2 else 0) =
        ∑ x ∈ X, ∑ μ, ∑ ν, ∑ i ∈ Finset.range J,
        (if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then
          defect W x μ ν ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
    rw [b1, fieldSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ν _ ↦ sq_defect_le_parts M J W x μ ν
  have a5 : ∑ i ∈ Finset.range J, ∑ x ∈ X, ∑ μ, ∑ ν,
      (if InMesh M J i x μ ν ∧ ¬InMesh M J (i + 1) x μ ν then defect W x μ ν ^ 2 else 0) ≤
      ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 *
        ∑ x ∈ X.filter (WallSite M J i), near (2 ^ (i - 1)) (2 * 2 ^ i) U x :=
    Finset.sum_le_sum fun i hi ↦ sum_part_shell_le hW (Finset.mem_range.mp hi) X
  have a6 : t ^ K.card * ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 *
      ∑ x ∈ X.filter (WallSite M J i), near (2 ^ (i - 1)) (2 * 2 ^ i) U x =
      ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 * (t ^ K.card *
        ∑ x ∈ X.filter (WallSite M J i), near (2 ^ (i - 1)) (2 * 2 ^ i) U x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  rw [← a6]
  have ht1 : 0 ≤ t ^ K.card := by positivity
  have a7 := mul_le_mul_of_nonneg_left a4 ht1
  rw [mul_add, mul_add] at a7
  exact a7.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a1 ht1)
    (mul_le_mul_of_nonneg_left a5 ht1)) a3)

end Parts

/-! ## Section 7. The sums on the planes over all positions of the mesh -/

section Total

variable {M J : ℕ}

theorem sum_two_pow_le (J : ℕ) :
    ∑ i ∈ Finset.range J, ((2 ^ i : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    linarith

theorem planes_region {K : Finset (Fin 4)} {x : Fin 4 → ℤ}
    (hx : x ∈ onPlanes (2 ^ J) K (region M (2 ^ J))) :
    (∀ i, -(5 * ((2 ^ J : ℕ) : ℤ)) ≤ x i ∧ x i ≤ M + 5 * ((2 ^ J : ℕ) : ℤ)) ∧
      ∀ l ∈ K, ((2 ^ J : ℕ) : ℤ) ∣ x l :=
  ⟨mem_region.mp (mem_onPlanes.mp hx).1, (mem_onPlanes.mp hx).2⟩

open scoped Classical in
/-- The part off the mesh, over all positions. -/
theorem sum_off_positions_le (M J : ℕ) (U : Field4) (K : Finset (Fin 4)) :
    ((2 ^ J : ℕ) : ℝ) ^ K.card * ∑ v ∈ offsets (2 ^ J), fieldSum
        ((onPlanes (2 ^ J) K (region M (2 ^ J))).filter (OffSite M J)) (shiftField U v) ≤
      36 ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4 * fieldSum (layer M (2 ^ J)) U := by
  refine sum_off_le U Nat.one_le_two_pow K
    (fun x hx ↦ (planes_region (Finset.mem_filter.mp hx).1).2) fun v hv x hx ↦ ?_
  obtain ⟨h3, k, h4⟩ := Finset.mem_filter.mp hx
  have h5 := (planes_region h3).1
  have h6 := mem_offsets.mp hv
  have h7 : lo J 0 = 2 - 2 * ((2 ^ J : ℕ) : ℤ) := by
    rw [lo, pow_zero]
    norm_num
  have h8 : lo J 0 + (side M J 0 : ℤ) = M + 2 * ((2 ^ J : ℕ) : ℤ) - 2 := by
    rw [lo_add_side (Nat.zero_le J), pow_zero]
    norm_num
  have h10 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  refine mem_layer.mpr ⟨fun i ↦ ?_, k, ?_⟩
  · have h9 := h5 i
    have h10 := h6 i
    rw [Pi.add_apply]
    omega
  · have h9 := h6 k
    rw [Pi.add_apply]
    omega

open scoped Classical in
/-- The part of one shell, over all positions. -/
theorem sum_shell_positions_le (hM : 2 ^ J ∣ M) (U : Field4) (K : Finset (Fin 4)) {i : ℕ}
    (hi : i < J) :
    ((2 ^ J : ℕ) : ℝ) ^ K.card * ∑ v ∈ offsets (2 ^ J),
        ∑ x ∈ (onPlanes (2 ^ J) K (region M (2 ^ J))).filter (WallSite M J i),
          near (2 ^ (i - 1)) (2 * 2 ^ i) (shiftField U v) x ≤
      8 * (36 ^ 4 * ((2 ^ i : ℕ) : ℝ) ^ 3 * ((2 ^ J : ℕ) : ℝ) ^ 3) *
        fieldSum (layer M (2 ^ J)) U := by
  refine sum_shell_le U hM hi K (fun x hx ↦ ⟨(planes_region (Finset.mem_filter.mp hx).1).2,
    (Finset.mem_filter.mp hx).2⟩) fun v hv x hx y hy ↦ ?_
  obtain ⟨P, T, hP, hT, hP1, h2P, e1, e2, e3, e4⟩ := mesh_numbers M hi
  obtain ⟨h4, k, h5⟩ := (Finset.mem_filter.mp hx).2
  have h6 := mem_offsets.mp hv
  have h7 := mem_sitesNear.mp hy
  rw [← hP] at h7
  rw [← hT] at h6
  push_cast at h7
  rw [← hT]
  refine mem_layer.mpr ⟨fun j ↦ ?_, k, ?_⟩
  · have h8 := h4 j
    have h9 := h6 j
    have h10 := h7 j
    rw [Pi.add_apply]
    omega
  · have h8 := h4 k
    have h9 := h6 k
    have h10 := h7 k
    rw [Pi.add_apply]
    omega

open scoped Classical in
/-- The part of the cells at the walls of the middle, over all positions. -/
theorem sum_corner_positions_le (M J : ℕ) (U : Field4) :
    ∑ v ∈ offsets (2 ^ J), ∑ z ∈ (cells M (2 ^ J)).filter (AtWall M (2 ^ J)),
        near (2 ^ (J - 1)) (2 * 2 ^ J) (shiftField U v) z ≤
      36 ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 2 * fieldSum (layer M (2 ^ J)) U := by
  refine sum_corners_le U (fun x hx ↦ (mem_cells.mp (Finset.mem_filter.mp hx).1).1)
    fun v hv x hx y hy ↦ ?_
  obtain ⟨h5, k, h6⟩ := Finset.mem_filter.mp hx
  have h7 := (mem_cells.mp h5).2
  have h8 := mem_offsets.mp hv
  have h9 := mem_sitesNear.mp hy
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ J := ⟨_, rfl⟩
  rw [← hT] at h6 h7 h8 h9 ⊢
  push_cast at h9
  refine mem_layer.mpr ⟨fun j ↦ ?_, k, ?_⟩
  · have a1 := h7 j
    have a2 := h8 j
    have a3 := h9 j
    rw [Pi.add_apply]
    omega
  · have a1 := h7 k
    have a2 := h8 k
    have a3 := h9 k
    rw [Pi.add_apply]
    omega

/-- **(6) `sum_planes_mesh_le`.** THE PLAQUETTES OF THE MESH ON THE PLANES THROUGH ITS CORNERS, IN
    THE MEAN OVER ITS POSITIONS. For every position `v` of the mesh let `W v` be a mesh for the
    field read from `v`, with any products `h v` on the coarse edges. Over all `T ^ 4` positions the
    squares of the plaquettes of `W v` within five sides of the middle that lie on the planes of the
    grid of the side `T` along the axes of `K`, times `T` for each axis of `K`, add up to at most a
    number times `T ^ 4` times the sum for the old field over the layer, and a number times the
    squares of the bounds `s v z` of the products of the coarse edges round the squares of the
    cells. The numbers read neither the sizes nor the set `K`. -/
theorem sum_planes_mesh_le {C : ℝ} (hM : 2 ^ J ∣ M) (U : Field4)
    {h W : (Fin 4 → ℤ) → Field4} {s : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ}
    (hW : ∀ v ∈ offsets (2 ^ J), MeshWith C M J (shiftField U v) (h v) (W v))
    (hs0 : ∀ v z, 0 ≤ s v z)
    (hs : ∀ v ∈ offsets (2 ^ J), ∀ z ∈ cells M (2 ^ J), ∀ z' i k, i ≠ k →
      FaceOf z (2 ^ J) z' {i, k} →
        edgeSquare (shiftField U v) (h v) M (2 ^ J) z' i k ≤ s v z) (K : Finset (Fin 4)) :
    ∑ v ∈ offsets (2 ^ J), ((2 ^ J : ℕ) : ℝ) ^ K.card *
        fieldSum (onPlanes (2 ^ J) K (region M (2 ^ J))) (W v) ≤
      36 ^ 4 * (1 + 640 * C ^ 2) * ((2 ^ J : ℕ) : ℝ) ^ 4 * fieldSum (layer M (2 ^ J)) U +
        512 * C ^ 2 * ∑ v ∈ offsets (2 ^ J), ∑ z ∈ cells M (2 ^ J), s v z ^ 2 := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = onPlanes (2 ^ J) K (region M (2 ^ J)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = fieldSum (layer M (2 ^ J)) U := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((2 ^ J : ℕ) : ℝ) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ fieldSum_nonneg _ _
  have ht0 : 0 < t := by
    rw [ht]
    exact_mod_cast Nat.pow_pos two_pos
  have h1 : ∀ v ∈ offsets (2 ^ J), t ^ K.card * fieldSum X (W v) ≤
      t ^ K.card * fieldSum (X.filter (OffSite M J)) (shiftField U v) +
      ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 * (t ^ K.card *
        ∑ x ∈ X.filter (WallSite M J i), near (2 ^ (i - 1)) (2 * 2 ^ i) (shiftField U v) x) +
      (512 * C ^ 2 * ∑ z ∈ cells M (2 ^ J), s v z ^ 2 + 512 * C ^ 2 * t ^ 2 *
        ∑ z ∈ (cells M (2 ^ J)).filter (AtWall M (2 ^ J)),
          near (2 ^ (J - 1)) (2 * 2 ^ J) (shiftField U v) z) := by
    intro v hv
    have h := fieldSum_mesh_le hM (hW v hv) (hs0 v) (hs v hv) K (region M (2 ^ J))
    rw [← hX, ← ht] at h
    exact h
  have h2 : t ^ K.card * ∑ v ∈ offsets (2 ^ J),
      fieldSum (X.filter (OffSite M J)) (shiftField U v) ≤ 36 ^ 4 * t ^ 4 * F := by
    have h := sum_off_positions_le M J U K
    rw [← hX, ← ht, ← hF] at h
    exact h
  have h3 : ∀ i ∈ Finset.range J, t ^ K.card * ∑ v ∈ offsets (2 ^ J),
      ∑ x ∈ X.filter (WallSite M J i), near (2 ^ (i - 1)) (2 * 2 ^ i) (shiftField U v) x ≤
        8 * (36 ^ 4 * ((2 ^ i : ℕ) : ℝ) ^ 3 * t ^ 3) * F := by
    intro i hi
    have h := sum_shell_positions_le hM U K (Finset.mem_range.mp hi)
    rw [← hX, ← ht, ← hF] at h
    exact h
  have h4 : ∑ v ∈ offsets (2 ^ J), ∑ z ∈ (cells M (2 ^ J)).filter (AtWall M (2 ^ J)),
        near (2 ^ (J - 1)) (2 * 2 ^ J) (shiftField U v) z ≤ 36 ^ 4 * t ^ 2 * F := by
    have h := sum_corner_positions_le M J U
    rw [← ht, ← hF] at h
    exact h
  have h5 : ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 *
      (8 * (36 ^ 4 * ((2 ^ i : ℕ) : ℝ) ^ 3 * t ^ 3) * F) ≤ 128 * 36 ^ 4 * C ^ 2 * t ^ 4 * F := by
    calc _ = ∑ i ∈ Finset.range J, 128 * 36 ^ 4 * C ^ 2 * t ^ 3 * F * ((2 ^ i : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hP : ((2 ^ i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.pow_pos two_pos).ne'
          obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = ((2 ^ i : ℕ) : ℝ) := ⟨_, rfl⟩
          rw [← hPd] at hP ⊢
          field_simp
          ring
      _ = 128 * 36 ^ 4 * C ^ 2 * t ^ 3 * F * ∑ i ∈ Finset.range J, ((2 ^ i : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 128 * 36 ^ 4 * C ^ 2 * t ^ 3 * F * t :=
          mul_le_mul_of_nonneg_left (ht ▸ sum_two_pow_le J) (by positivity)
      _ = _ := by ring
  rw [← hX, ← hF, ← ht]
  have e1 : ∑ v ∈ offsets (2 ^ J), t ^ K.card *
      fieldSum (X.filter (OffSite M J)) (shiftField U v) ≤ 36 ^ 4 * t ^ 4 * F := by
    rw [← Finset.mul_sum]
    exact h2
  have e2 : ∑ v ∈ offsets (2 ^ J), ∑ i ∈ Finset.range J, 16 * C ^ 2 / ((2 ^ i : ℕ) : ℝ) ^ 2 *
      (t ^ K.card * ∑ x ∈ X.filter (WallSite M J i),
        near (2 ^ (i - 1)) (2 * 2 ^ i) (shiftField U v) x) ≤
      128 * 36 ^ 4 * C ^ 2 * t ^ 4 * F := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans h5
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h3 i hi) (by positivity)
  have e3 : ∑ v ∈ offsets (2 ^ J), 512 * C ^ 2 * ∑ z ∈ cells M (2 ^ J), s v z ^ 2 =
      512 * C ^ 2 * ∑ v ∈ offsets (2 ^ J), ∑ z ∈ cells M (2 ^ J), s v z ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  have e4 : ∑ v ∈ offsets (2 ^ J), 512 * C ^ 2 * t ^ 2 *
      ∑ z ∈ (cells M (2 ^ J)).filter (AtWall M (2 ^ J)),
        near (2 ^ (J - 1)) (2 * 2 ^ J) (shiftField U v) z ≤
      512 * C ^ 2 * t ^ 2 * (36 ^ 4 * t ^ 2 * F) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e3]
  refine (add_le_add (add_le_add e1 e2) (add_le_add le_rfl e4)).trans (le_of_eq ?_)
  ring

end Total

end

end Aperanton.ThePlaquettesOfAGradedMeshOnThePlanesThroughItsCornersInTheMeanOverItsPlaces4D
