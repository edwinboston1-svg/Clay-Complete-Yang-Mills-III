/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
/-!
# The frames and the lines of a field read from one site along the comb paths

Namespace `Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D`.

## What it binds

`along`, `lineHol`, `offOne`, `cell`, `TwoSided` (the module
`TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D`): straight
lines and plaquettes of a lattice field, and the distance of an element from the unit under a
homomorphism into the elements of a normed ring that raise no norm; `pt`, `wire`, `seg`, `mix`,
`comb`, `strip`, `offOne_loop_le`, `norm_ladder_sub_le` (the module
`FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D`): the paths from a site
along the four axes in their order.

## What it proves

1. `sum_fibres_le`: a sum over places that are used several times. If a point of a cube of the side
   `n` agrees with the place off the axes of `D` and the two together give the term back, every
   place is used at most `n ^ |D|` times.
2. `sum_sq_loops_from_le`: THE LINKS OF A CUBE READ IN THE FRAMES OF THE COMB PATHS FROM ONE SITE.
   For every field, every cube with `n` sites a side and EVERY site `q` of it the squares of the
   distances from the unit of the links of the cube, read in the frames of the comb paths from `q`,
   add up to at most `3 n ^ 2` times the sum over the four axes `κ` of the squares of the plaquettes
   at the sites of the cube on the planes through `q` along the axes after `κ`, times `n` for each
   of these axes.
3. `norm_line_from_le`: THE LINE OF A COARSE LINK READ IN THE COMB FRAMES OF ITS TWO ENDS. The
   straight line of `L` links along `ν` from `z`, with the comb path from `q` to `z` before it and
   that from `q + L ν` to `z + L ν` back after it, differs from the straight line from `q` by at
   most the plaquettes of three rectangles.
4. `sum_sq_lines_from_le`: the squares of these differences over all starts `z` of a block of the
   side `L` add up to at most `3 L ^ 4` times the sum over the axes `κ ≠ ν` of the squares of the
   plaquettes at the sites of the double block on the planes through `q` along the axes after `κ`
   other than `ν`, times `L` for each of these axes.

## The proof

The strip that a link along `i` sweeps on its way along the axis `κ` lies at the coordinates of the
link before `κ` and at those of `q` after `κ`, so on a plane through `q`; the number of the links
whose strips meet one plaquette is that of the free coordinates (`sum_strip_places_le`). A line of
`L` links is carried along an axis link by link (`norm_line_ladder_le`), and along its own axis for
nothing, since the segment of the comb path of the far end and that of the near end cancel against
the line (`norm_comb_line_le`); so the axis `ν` is not among the planes of item 4, and the
rectangles of the axis `κ` meet a plaquette from `L ^ 2` more places (`sum_rect_places_le`).

## The row

`exists_frames` (root 2965) chooses the start of the comb paths by the mean over the cube and has
the energy of all plaquettes of the cube. Here the start is given: a field that is changed in a box
by a mesh has known products at the corners of the mesh, and frames that are read from the corner
turn them into the coarse field. The price is the sum on the planes through the corner, each with
its factor, which the mean over the positions of the mesh brings back to the energy.

## The constants at the values the hypotheses force

`3 n ^ 2` and `3 L ^ 4`, free of the field, of the torus and of `q`. AGAINST THE QUANTITY THEY STAND
BESIDE: over all starts `q` of the cube the planes with their factors add up to `n ^ 4` times the
energy for each `κ`, so the mean of item 2 over them is `12 n ^ 2` times the energy, against the
`3 n ^ 2` of root 2965 for the best start; item 4 with the weight `1 / L ^ 4` of the starts is a
number times the energy of the double block.

## The controls

A field with all plaquettes one: all links are one in the comb frames, and all lines of a coarse
link agree. `q` at the last corner of the cube: the paths run backwards, and the statements are the
same. The forged claim leaves out the factors of the planes in item 4: a field whose only links off
the unit are those of the line from `q` along the last axis refutes it for a large side, since the
squares of its plaquettes add up to a number times `L` and the square of its line grows like
`L ^ 2`.

## The field it works towards

The energy of the frames and the noise of the links of a block step for a field with new values in a
box, with the values of a mesh at its corners: the statement that a field which no change in a box
lowers by much has an energy of the size of that of its coarse field, for the chance of a rough
place at every outside and the orders of the annulus means (root 2371) in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`boxN`; `mem_boxN`; `sum_fibres_le`; `above`; `aboveOff`; `starSum`; `starSum_nonneg`;
`sq_loop_from_le`; `sum_strip_places_le`; `sum_sq_loops_from_le`; `wire_add`; `axisHol_eq_seg`;
`seg_update_self`; `norm_mul_sub_mul_le`; `norm_line_ladder_le`; `rect`; `rect_nonneg`;
`mix_update_add`; `norm_comb_line_le`; `norm_line_from_le`; `sq_rect_le`; `sum_rect_places_le`;
`card_ne_eq`; `sum_sq_lines_from_le`.

## The domain of the statements

Every group with a homomorphism into the elements of a normed ring that raise no norm from either
side, every torus of four dimensions, every field, every site `q` of the cube.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D



noncomputable section

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne offOne_nonneg cell cell_nonneg)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D

/-! ## Section 1. Sums over places that are used several times -/

section Fibres

/-- **(1) `boxN`.** The coordinates of a cube with `n` sites a side and the first corner `l`. -/
def boxN (l : Fin 4 → ℕ) (n : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun m ↦ Finset.Ico (l m) (l m + n)

theorem mem_boxN {l a : Fin 4 → ℕ} {n : ℕ} :
    a ∈ boxN l n ↔ ∀ m, l m ≤ a m ∧ a m < l m + n := by
  rw [boxN, Fintype.mem_piFinset]
  exact forall_congr' fun m ↦ Finset.mem_Ico

/-- **(1) `sum_fibres_le`.** A sum over places `φ a` that are used several times: if a point `π a`
    of a cube agrees with the place off the axes of `D` and the two together give `a` back, every
    place is used at most `n` times for each axis of `D`. -/
theorem sum_fibres_le {α : Type*} {S : Finset α} {t : Finset (Fin 4 → ℕ)}
    {φ π : α → Fin 4 → ℕ} {l : Fin 4 → ℕ} {n : ℕ} (D : Finset (Fin 4)) (ht : ∀ a ∈ S, φ a ∈ t)
    (hbox : ∀ a ∈ S, π a ∈ boxN l n) (hfix : ∀ a ∈ S, ∀ m, m ∉ D → π a m = φ a m)
    (hinj : ∀ a ∈ S, ∀ a' ∈ S, φ a = φ a' → π a = π a' → a = a')
    {g : (Fin 4 → ℕ) → ℝ} (hg : ∀ p ∈ t, 0 ≤ g p) :
    ∑ a ∈ S, g (φ a) ≤ (n : ℝ) ^ D.card * ∑ p ∈ t, g p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to ht, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have h1 : ∑ a ∈ S.filter (fun a ↦ φ a = p), g (φ a) =
      ((S.filter fun a ↦ φ a = p).card : ℝ) * g p := by
    rw [Finset.sum_congr rfl fun a ha ↦ congrArg g (Finset.mem_filter.mp ha).2, Finset.sum_const,
      nsmul_eq_mul]
  refine (le_of_eq h1).trans (mul_le_mul_of_nonneg_right ?_ (hg p hp))
  have h2 : (S.filter fun a ↦ φ a = p).card ≤ (Fintype.piFinset fun m ↦
      if m ∈ D then Finset.Ico (l m) (l m + n) else {p m}).card := by
    refine Finset.card_le_card_of_injOn π (fun a ha ↦ ?_) fun a ha a' ha' h ↦ ?_
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun m ↦ ?_)
      by_cases hm : m ∈ D
      · rw [ite_eq_left hm]
        exact Finset.mem_Ico.mpr (mem_boxN.mp (hbox a h3) m)
      · rw [ite_eq_right hm, Finset.mem_singleton, hfix a h3 m hm, h4]
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha')
      exact hinj a h3 a' h5 (h4.trans h6.symm) h
  have h3 : (Fintype.piFinset fun m ↦
      if m ∈ D then Finset.Ico (l m) (l m + n) else {p m}).card = n ^ D.card := by
    have h4 : ∀ m, (if m ∈ D then Finset.Ico (l m) (l m + n) else {p m}).card =
        if m ∈ D then n else 1 := fun m ↦ by
      split_ifs
      · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      · exact Finset.card_singleton _
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun m _ ↦ h4 m, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const]
  exact_mod_cast h2.trans_eq h3

/-- The axes after `κ`. -/
def above (κ : Fin 4) : Finset (Fin 4) := Finset.univ.filter fun m ↦ κ < m

/-- The axes after `κ` other than `ν`. -/
def aboveOff (κ ν : Fin 4) : Finset (Fin 4) := Finset.univ.filter fun m ↦ κ < m ∧ m ≠ ν

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M]

/-- **(1) `starSum`.** The squares of the plaquettes at the sites of a cube that lie on the planes
    through the site `q` along the axes of `K`. -/
def starSum (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ)
    (q : Fin 4 → ℕ) (K : Finset (Fin 4)) : ℝ :=
  ∑ p ∈ (boxN l n).filter (fun p ↦ ∀ m ∈ K, p m = q m), ∑ κ, ∑ i, cell ρ U (pt x₀ p) κ i ^ 2

theorem starSum_nonneg (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ)
    (q : Fin 4 → ℕ) (K : Finset (Fin 4)) : 0 ≤ starSum ρ U x₀ l n q K :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Fibres

/-! ## Section 2. The loops of the links through the comb paths from one start -/

section Loops

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- The square of a loop by the squares of the plaquettes of its strips. -/
theorem sq_loop_from_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    {l : Fin 4 → ℕ} {n : ℕ} {q a : Fin 4 → ℕ} (hq : q ∈ boxN l n) (ha : a ∈ boxN l n)
    (i : Fin 4) :
    offOne ρ (comb U x₀ q a 4 * U (pt x₀ a, i) *
        (comb U x₀ q (Function.update a i (a i + 1)) 4)⁻¹) ^ 2 ≤
      3 * n * ∑ κ : Fin 4, ∑ j ∈ Finset.Ico (l κ) (l κ + n),
        cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 := by
  have h1 := offOne_loop_le hρ U x₀ i q a
  have h2 : ∀ κ, strip ρ U x₀ i q a κ ^ 2 ≤ n * ∑ j ∈ Finset.Ico (l κ) (l κ + n),
      cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 := by
    intro κ
    have h3 := mem_boxN.mp hq κ
    have h4 := mem_boxN.mp ha κ
    have h5 : Finset.Ico (min (q κ) (a κ)) (max (q κ) (a κ)) ⊆ Finset.Ico (l κ) (l κ + n) :=
      fun j hj ↦ by
        have h6 := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr (by omega)
    have h6 : ((Finset.Ico (min (q κ) (a κ)) (max (q κ) (a κ))).card : ℝ) ≤ n := by
      have h7 : (Finset.Ico (min (q κ) (a κ)) (max (q κ) (a κ))).card ≤ n := by
        rw [Nat.card_Ico]
        omega
      exact_mod_cast h7
    calc strip ρ U x₀ i q a κ ^ 2
        ≤ (Finset.Ico (min (q κ) (a κ)) (max (q κ) (a κ))).card *
          ∑ j ∈ Finset.Ico (min (q κ) (a κ)) (max (q κ) (a κ)),
            cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul h6 (Finset.sum_le_sum_of_subset_of_nonneg h5 fun _ _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
  have h3 : ((Finset.univ.filter fun κ : Fin 4 ↦ i < κ).card : ℝ) ≤ 3 := by
    exact_mod_cast card_above_le i
  have h4 : 0 ≤ ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), strip ρ U x₀ i q a κ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc _ ≤ (∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), strip ρ U x₀ i q a κ) ^ 2 :=
        pow_le_pow_left₀ (offOne_nonneg ρ _) h1 2
    _ ≤ (Finset.univ.filter fun κ : Fin 4 ↦ i < κ).card *
          ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), strip ρ U x₀ i q a κ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 3 * ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ i < κ), strip ρ U x₀ i q a κ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ 3 * ∑ κ : Fin 4, strip ρ U x₀ i q a κ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _) (by norm_num)
    _ ≤ 3 * ∑ κ : Fin 4, n * ∑ j ∈ Finset.Ico (l κ) (l κ + n),
          cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ h2 κ) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- The places of the strips along one axis, over all ends of the paths. -/
theorem sum_strip_places_le (U : Link4D N → G) (x₀ : Site4D N) {l : Fin 4 → ℕ} {n : ℕ}
    {q : Fin 4 → ℕ} (hq : q ∈ boxN l n) (κ : Fin 4) :
    ∑ a ∈ boxN l n, ∑ j ∈ Finset.Ico (l κ) (l κ + n),
        ∑ i, cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 ≤
      n * ((n : ℝ) ^ (above κ).card * starSum ρ U x₀ l n q (above κ)) := by
  have hq' := mem_boxN.mp hq
  have hκ : κ ∉ above κ := fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2
  have h1 := sum_fibres_le (S := boxN l n ×ˢ Finset.Ico (l κ) (l κ + n))
    (t := (boxN l n).filter fun p ↦ ∀ m ∈ above κ, p m = q m)
    (φ := fun a ↦ Function.update (mix (κ : ℕ) a.1 q) κ a.2) (π := fun a ↦ a.1) (l := l) (n := n)
    (insert κ (above κ)) (fun a ha ↦ ?_) (fun a ha ↦ (Finset.mem_product.mp ha).1)
    (fun a ha m hm ↦ ?_) (fun a ha a' ha' h h' ↦ ?_)
    (g := fun p ↦ ∑ i, cell ρ U (pt x₀ p) κ i ^ 2)
    fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [Finset.sum_product, Finset.card_insert_of_notMem hκ, pow_succ] at h1
    refine h1.trans ?_
    have h2 : ∑ p ∈ (boxN l n).filter (fun p ↦ ∀ m ∈ above κ, p m = q m),
        ∑ i, cell ρ U (pt x₀ p) κ i ^ 2 ≤ starSum ρ U x₀ l n q (above κ) :=
      Finset.sum_le_sum fun p _ ↦ Finset.single_le_sum
        (f := fun κ ↦ ∑ i, cell ρ U (pt x₀ p) κ i ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ)
    calc _ ≤ (n : ℝ) ^ (above κ).card * n * starSum ρ U x₀ l n q (above κ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · obtain ⟨h2, h3⟩ := Finset.mem_product.mp ha
    have h4 := mem_boxN.mp h2
    refine Finset.mem_filter.mpr ⟨mem_boxN.mpr fun m ↦ ?_, fun m hm ↦ ?_⟩
    · by_cases hm : m = κ
      · rw [hm, Function.update_self]
        exact Finset.mem_Ico.mp h3
      · rw [Function.update_of_ne hm]
        unfold mix
        split_ifs
        · exact h4 m
        · exact hq' m
    · have h5 : κ < m := (Finset.mem_filter.mp hm).2
      have h6 : ¬((m : ℕ) < κ) := not_lt.mpr (le_of_lt h5)
      rw [Function.update_of_ne h5.ne']
      unfold mix
      exact ite_eq_right h6
  · have h2 : m ≠ κ := fun h ↦ hm (Finset.mem_insert.mpr (Or.inl h))
    have h3 : ¬κ < m := fun h ↦ hm (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)))
    have h4 : (m : ℕ) < κ := lt_of_le_of_ne (not_lt.mp h3) fun h ↦ h2 (Fin.ext h)
    change a.1 m = Function.update (mix (κ : ℕ) a.1 q) κ a.2 m
    rw [Function.update_of_ne h2]
    unfold mix
    exact (ite_eq_left h4).symm
  · have h2 := congrFun h κ
    change Function.update (mix (κ : ℕ) a.1 q) κ a.2 κ =
      Function.update (mix (κ : ℕ) a'.1 q) κ a'.2 κ at h2
    rw [Function.update_self, Function.update_self] at h2
    exact Prod.ext h' h2

/-- **(2) `sum_sq_loops_from_le`.** THE LINKS OF A CUBE READ IN THE FRAMES OF THE COMB PATHS FROM
    ONE SITE `q`. The squares of the distances of the loops from the unit add up to at most
    `3 n ^ 2` times the squares of the plaquettes on the planes through `q`, each plane with `n`
    for every axis along which it is fixed. -/
theorem sum_sq_loops_from_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    {l : Fin 4 → ℕ} {n : ℕ} {q : Fin 4 → ℕ} (hq : q ∈ boxN l n) :
    ∑ a ∈ boxN l n, ∑ i, offOne ρ (comb U x₀ q a 4 * U (pt x₀ a, i) *
        (comb U x₀ q (Function.update a i (a i + 1)) 4)⁻¹) ^ 2 ≤
      3 * (n : ℝ) ^ 2 * ∑ κ, (n : ℝ) ^ (above κ).card * starSum ρ U x₀ l n q (above κ) := by
  calc _ ≤ ∑ a ∈ boxN l n, ∑ i, 3 * (n : ℝ) * ∑ κ : Fin 4, ∑ j ∈ Finset.Ico (l κ) (l κ + n),
        cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun i _ ↦
          sq_loop_from_le hρ U x₀ hq ha i
    _ = 3 * (n : ℝ) * ∑ κ : Fin 4, ∑ a ∈ boxN l n, ∑ j ∈ Finset.Ico (l κ) (l κ + n), ∑ i,
          cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a q) κ j)) κ i ^ 2 := by
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm (s := Finset.univ) (t := boxN l n)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_comm
    _ ≤ 3 * (n : ℝ) * ∑ κ : Fin 4,
          n * ((n : ℝ) ^ (above κ).card * starSum ρ U x₀ l n q (above κ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ sum_strip_places_le U x₀ hq κ)
          (by positivity)
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

end Loops

/-! ## Section 3. A straight line carried along the comb path -/

section Lines

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

theorem wire_add (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (p m : ℕ) :
    wire U x₀ a k (p + m) =
      wire U x₀ a k p * axisHol U (pt x₀ (Function.update a k p)) k m := by
  induction m with
  | zero => rw [axisHol_zero, mul_one, Nat.add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, wire_succ, ih, axisHol_succ, along_pt, Function.update_self,
      Function.update_idem, mul_assoc]

/-- A straight line as a transport along its own axis. -/
theorem axisHol_eq_seg (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (p m : ℕ) :
    axisHol U (pt x₀ (Function.update a k p)) k m = seg U x₀ a k p (p + m) := by
  unfold seg
  rw [wire_add, inv_mul_cancel_left]

theorem seg_update_self (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4)
    (b p q : ℕ) : seg U x₀ (Function.update a k b) k p q = seg U x₀ a k p q := by
  unfold seg wire
  rw [Function.update_idem]

variable {M : Type*} [NormedRing M] {ρ : G →* M}

theorem norm_mul_sub_mul_le (hρ : ∀ g, TwoSided (ρ g)) (g h g' h' : G) :
    ‖ρ (g * h) - ρ (g' * h')‖ ≤ ‖ρ g - ρ g'‖ + ‖ρ h - ρ h'‖ := by
  have h1 := norm_sub_mul_mul_le hρ 1 h g g'
  have h2 := norm_sub_mul_mul_le hρ g' 1 h h'
  rw [one_mul, one_mul] at h1
  rw [mul_one, mul_one] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ρ (g' * h)) _).trans (add_le_add h1 h2)

/-- **(3) `norm_line_ladder_le`.** A STRAIGHT LINE CARRIED ALONG AN AXIS costs the plaquettes of the
    rectangle between. -/
theorem norm_line_ladder_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (a : Fin 4 → ℕ) {ν κ : Fin 4} (h : ν ≠ κ) (p q L : ℕ) :
    ‖ρ (seg U x₀ a κ p q * axisHol U (pt x₀ (Function.update a κ q)) ν L *
        (seg U x₀ (Function.update a ν (a ν + L)) κ p q)⁻¹) -
      ρ (axisHol U (pt x₀ (Function.update a κ p)) ν L)‖ ≤
      ∑ t ∈ Finset.range L, ∑ j ∈ Finset.Ico (min p q) (max p q),
        cell ρ U (pt x₀ (Function.update (Function.update a ν (a ν + t)) κ j)) κ ν := by
  induction L with
  | zero =>
    have e : Function.update a ν (a ν + 0) = a := by rw [Nat.add_zero, Function.update_eq_self]
    rw [e, axisHol_zero, axisHol_zero, mul_one, mul_inv_cancel, sub_self, norm_zero,
      Finset.sum_range_zero]
  | succ L ih =>
    obtain ⟨b, hb⟩ : ∃ b, b = Function.update a ν (a ν + L) := ⟨_, rfl⟩
    have e1 : ∀ c, along (pt x₀ (Function.update a κ c)) ν L = pt x₀ (Function.update b κ c) := by
      intro c
      rw [along_pt, Function.update_of_ne h, hb, Function.update_comm h]
    have e2 : Function.update b ν (b ν + 1) = Function.update a ν (a ν + (L + 1)) := by
      rw [hb, Function.update_self, Function.update_idem, Nat.add_assoc]
    have h1 := norm_ladder_sub_le hρ U x₀ b h p q
    rw [e2] at h1
    rw [← hb] at ih
    rw [axisHol_succ, axisHol_succ, e1, e1, Finset.sum_range_succ, ← hb]
    have e3 : seg U x₀ a κ p q * (axisHol U (pt x₀ (Function.update a κ q)) ν L *
        U (pt x₀ (Function.update b κ q), ν)) *
          (seg U x₀ (Function.update a ν (a ν + (L + 1))) κ p q)⁻¹ =
        (seg U x₀ a κ p q * axisHol U (pt x₀ (Function.update a κ q)) ν L *
          (seg U x₀ b κ p q)⁻¹) *
        (seg U x₀ b κ p q * U (pt x₀ (Function.update b κ q), ν) *
          (seg U x₀ (Function.update a ν (a ν + (L + 1))) κ p q)⁻¹) := by group
    rw [e3]
    exact (norm_mul_sub_mul_le hρ _ _ _ _).trans (add_le_add ih h1)

/-- **(3) `rect`.** The plaquettes of the rectangle that the line of `L` links along `ν` sweeps when
    the comb path from `q` to `z` runs along the axis `κ`. -/
def rect (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (ν : Fin 4) (L : ℕ) (q z : Fin 4 → ℕ)
    (κ : Fin 4) : ℝ :=
  ∑ t ∈ Finset.range L, ∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)),
    cell ρ U (pt x₀ (Function.update (Function.update (mix (κ : ℕ) z q) ν
      (mix (κ : ℕ) z q ν + t)) κ j)) κ ν

theorem rect_nonneg (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (ν : Fin 4) (L : ℕ)
    (q z : Fin 4 → ℕ) (κ : Fin 4) : 0 ≤ rect ρ U x₀ ν L q z κ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cell_nonneg _ _ _ _ _

theorem mix_update_add (k : ℕ) (z q : Fin 4 → ℕ) (ν : Fin 4) (L : ℕ) :
    mix k (Function.update z ν (z ν + L)) (Function.update q ν (q ν + L)) =
      Function.update (mix k z q) ν (mix k z q ν + L) := by
  funext m
  by_cases hm : m = ν
  · subst hm
    rw [Function.update_self]
    unfold mix
    split_ifs <;> rw [Function.update_self]
  · rw [Function.update_of_ne hm]
    unfold mix
    split_ifs <;> rw [Function.update_of_ne hm]

/-- The line carried along the first `k` axes of the comb path. -/
theorem norm_comb_line_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (ν : Fin 4) (L : ℕ) (q z : Fin 4 → ℕ) (k : ℕ) (hk : k ≤ 4) :
    ‖ρ (comb U x₀ q z k * axisHol U (pt x₀ (mix k z q)) ν L *
        (comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L)) k)⁻¹) -
      ρ (axisHol U (pt x₀ q) ν L)‖ ≤
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν ∧ (κ : ℕ) < k), rect ρ U x₀ ν L q z κ := by
  induction k with
  | zero =>
    have h0 : mix 0 z q = q := funext fun μ ↦ by
      simp only [mix, Nat.not_lt_zero, ↓reduceIte]
    have e : comb U x₀ q z 0 * axisHol U (pt x₀ (mix 0 z q)) ν L *
        (comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L)) 0)⁻¹ =
        axisHol U (pt x₀ q) ν L := by
      rw [h0]
      change 1 * _ * (1 : G)⁻¹ = _
      rw [one_mul, inv_one, mul_one]
    rw [e, sub_self, norm_zero]
    exact Finset.sum_nonneg fun κ _ ↦ rect_nonneg _ _ _ _ _ _ _ _
  | succ k ih =>
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 4, (κ : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    have ih' := ih (Nat.le_of_succ_le hk)
    obtain ⟨a, ha⟩ : ∃ a, a = mix (κ : ℕ) z q := ⟨_, rfl⟩
    have haκ : Function.update a κ (q κ) = a := by rw [ha, update_mix_self]
    have e1 : comb U x₀ q z ((κ : ℕ) + 1) = comb U x₀ q z κ * seg U x₀ a κ (q κ) (z κ) := by
      rw [comb_succ, ha]
    have e2 : comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L))
        ((κ : ℕ) + 1) =
        comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L)) κ *
          seg U x₀ (Function.update a ν (a ν + L)) κ (Function.update q ν (q ν + L) κ)
            (Function.update z ν (z ν + L) κ) := by
      rw [comb_succ, mix_update_add, ← ha]
    have e3 : mix ((κ : ℕ) + 1) z q = Function.update a κ (z κ) := by rw [mix_succ, ha]
    obtain ⟨A, hA⟩ : ∃ A, A = comb U x₀ q z κ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = comb U x₀ (Function.update q ν (q ν + L))
      (Function.update z ν (z ν + L)) κ := ⟨_, rfl⟩
    rw [← hA, ← hB, ← ha] at ih'
    rw [e1, e2, e3, ← hA, ← hB]
    by_cases hκ : κ = ν
    · subst hκ
      have h1 : (Finset.univ.filter fun κ' : Fin 4 ↦ κ' ≠ κ ∧ (κ' : ℕ) < (κ : ℕ) + 1) =
          Finset.univ.filter fun κ' : Fin 4 ↦ κ' ≠ κ ∧ (κ' : ℕ) < κ := by
        refine Finset.filter_congr fun κ' _ ↦ and_congr_right fun h ↦ ?_
        have h2 : (κ' : ℕ) ≠ κ := fun h3 ↦ h (Fin.ext h3)
        omega
      rw [h1, Function.update_self, Function.update_self, seg_update_self, axisHol_eq_seg]
      have e4 : A * seg U x₀ a κ (q κ) (z κ) * seg U x₀ a κ (z κ) (z κ + L) *
          (B * seg U x₀ a κ (q κ + L) (z κ + L))⁻¹ =
          A * axisHol U (pt x₀ a) κ L * B⁻¹ := by
        have e5 : axisHol U (pt x₀ a) κ L = seg U x₀ a κ (q κ) (q κ + L) := by
          rw [← axisHol_eq_seg, haκ]
        rw [e5]
        unfold seg
        group
      rw [e4]
      exact ih'
    · rw [Function.update_of_ne hκ, Function.update_of_ne hκ]
      have h1 := norm_line_ladder_le hρ U x₀ a (Ne.symm hκ) (q κ) (z κ) L
      rw [haκ] at h1
      have e4 : A * seg U x₀ a κ (q κ) (z κ) * axisHol U (pt x₀ (Function.update a κ (z κ))) ν L *
          (B * seg U x₀ (Function.update a ν (a ν + L)) κ (q κ) (z κ))⁻¹ =
          A * (seg U x₀ a κ (q κ) (z κ) * axisHol U (pt x₀ (Function.update a κ (z κ))) ν L *
            (seg U x₀ (Function.update a ν (a ν + L)) κ (q κ) (z κ))⁻¹) * B⁻¹ := by group
      have h2 := (norm_sub_mul_mul_le hρ A B⁻¹ _ _).trans h1
      rw [← e4] at h2
      have h3 : (Finset.univ.filter fun κ' : Fin 4 ↦ κ' ≠ ν ∧ (κ' : ℕ) < (κ : ℕ) + 1) =
          insert κ (Finset.univ.filter fun κ' : Fin 4 ↦ κ' ≠ ν ∧ (κ' : ℕ) < κ) := by
        ext κ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h4, h5⟩
          by_cases h6 : κ' = κ
          · exact Or.inl h6
          · have h7 : (κ' : ℕ) ≠ κ := fun h8 ↦ h6 (Fin.ext h8)
            exact Or.inr ⟨h4, by omega⟩
        · rintro (h4 | ⟨h4, h5⟩)
          · rw [h4]
            exact ⟨hκ, Nat.lt_add_one _⟩
          · exact ⟨h4, Nat.lt_succ_of_lt h5⟩
      have h4 : κ ∉ Finset.univ.filter fun κ' : Fin 4 ↦ κ' ≠ ν ∧ (κ' : ℕ) < κ := fun h ↦
        lt_irrefl _ (Finset.mem_filter.mp h).2.2
      rw [h3, Finset.sum_insert h4]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h2.trans ?_) ih')
      unfold rect
      rw [← ha]

/-- **(3) `norm_line_from_le`.** THE LINE OF A COARSE LINK READ IN THE COMB FRAMES OF ITS TWO ENDS:
    from a site `z`, against the line from the start `q` itself, it costs the plaquettes of three
    rectangles. -/
theorem norm_line_from_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (ν : Fin 4) (L : ℕ) (q z : Fin 4 → ℕ) :
    ‖ρ (comb U x₀ q z 4 * axisHol U (pt x₀ z) ν L *
        (comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L)) 4)⁻¹) -
      ρ (axisHol U (pt x₀ q) ν L)‖ ≤
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν), rect ρ U x₀ ν L q z κ := by
  have h := norm_comb_line_le hρ U x₀ ν L q z 4 le_rfl
  have h1 : (Finset.univ.filter fun κ : Fin 4 ↦ κ ≠ ν ∧ (κ : ℕ) < 4) =
      Finset.univ.filter fun κ : Fin 4 ↦ κ ≠ ν :=
    Finset.filter_congr fun κ _ ↦ and_iff_left κ.2
  rw [mix_four, h1] at h
  exact h

end Lines

/-! ## Section 4. The squares of the lines of one block -/

section Blocks

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

theorem sq_rect_le (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (ν : Fin 4) {l : Fin 4 → ℕ}
    {L : ℕ} {q z : Fin 4 → ℕ} (hq : q ∈ boxN l L) (hz : z ∈ boxN l L) (κ : Fin 4) :
    rect ρ U x₀ ν L q z κ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ t ∈ Finset.range L,
      ∑ j ∈ Finset.Ico (l κ) (l κ + L), cell ρ U (pt x₀ (Function.update
        (Function.update (mix (κ : ℕ) z q) ν (mix (κ : ℕ) z q ν + t)) κ j)) κ ν ^ 2 := by
  have h3 := mem_boxN.mp hq κ
  have h4 := mem_boxN.mp hz κ
  have h5 : Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)) ⊆ Finset.Ico (l κ) (l κ + L) :=
    fun j hj ↦ by
      have h6 := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr (by omega)
  have h6 : ((Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ))).card : ℝ) ≤ L := by
    have h7 : (Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ))).card ≤ L := by
      rw [Nat.card_Ico]
      omega
    exact_mod_cast h7
  have h7 : ∀ c : ℕ → ℝ, (∑ j ∈ Finset.Ico (min (q κ) (z κ)) (max (q κ) (z κ)), c j) ^ 2 ≤
      L * ∑ j ∈ Finset.Ico (l κ) (l κ + L), c j ^ 2 := fun c ↦
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul h6
      (Finset.sum_le_sum_of_subset_of_nonneg h5 fun _ _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg L))
  unfold rect
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_range]
  calc _ ≤ (L : ℝ) * ∑ t ∈ Finset.range L, L * ∑ j ∈ Finset.Ico (l κ) (l κ + L),
        cell ρ U (pt x₀ (Function.update (Function.update (mix (κ : ℕ) z q) ν
          (mix (κ : ℕ) z q ν + t)) κ j)) κ ν ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ h7 _) (Nat.cast_nonneg L)
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-- The places of the rectangles along one axis, over all starts of the lines. -/
theorem sum_rect_places_le (ρ : G →* M) (U : Link4D N → G) (x₀ : Site4D N) (ν : Fin 4)
    {l : Fin 4 → ℕ} {L : ℕ} {q : Fin 4 → ℕ} (hq : q ∈ boxN l L) {κ : Fin 4} (hκ : κ ≠ ν) :
    ∑ z ∈ boxN l L, ∑ t ∈ Finset.range L, ∑ j ∈ Finset.Ico (l κ) (l κ + L),
        cell ρ U (pt x₀ (Function.update (Function.update (mix (κ : ℕ) z q) ν
          (mix (κ : ℕ) z q ν + t)) κ j)) κ ν ^ 2 ≤
      (L : ℝ) ^ 2 * ((L : ℝ) ^ (aboveOff κ ν).card *
        starSum ρ U x₀ l (2 * L) q (aboveOff κ ν)) := by
  have hq' := mem_boxN.mp hq
  have hκK : κ ∉ insert ν (aboveOff κ ν) := fun h ↦ by
    rcases Finset.mem_insert.mp h with h | h
    · exact hκ h
    · exact lt_irrefl _ (Finset.mem_filter.mp h).2.1
  have hνK : ν ∉ aboveOff κ ν := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
  have hmix : ∀ z ∈ boxN l L, ∀ m, l m ≤ mix (κ : ℕ) z q m ∧ mix (κ : ℕ) z q m < l m + L := by
    intro z hz m
    unfold mix
    split_ifs
    · exact mem_boxN.mp hz m
    · exact hq' m
  have h1 := sum_fibres_le
    (S := boxN l L ×ˢ (Finset.range L ×ˢ Finset.Ico (l κ) (l κ + L)))
    (t := (boxN l (2 * L)).filter fun p ↦ ∀ m ∈ aboveOff κ ν, p m = q m)
    (φ := fun a ↦ Function.update (Function.update (mix (κ : ℕ) a.1 q) ν
      (mix (κ : ℕ) a.1 q ν + a.2.1)) κ a.2.2) (π := fun a ↦ a.1) (l := l) (n := L)
    (insert κ (insert ν (aboveOff κ ν))) (fun a ha ↦ ?_)
    (fun a ha ↦ (Finset.mem_product.mp ha).1) (fun a ha m hm ↦ ?_)
    (fun a ha a' ha' h h' ↦ ?_) (g := fun p ↦ cell ρ U (pt x₀ p) κ ν ^ 2) fun p _ ↦ sq_nonneg _
  · rw [Finset.sum_product, Finset.card_insert_of_notMem hκK, Finset.card_insert_of_notMem hνK]
      at h1
    simp only [Finset.sum_product] at h1
    refine h1.trans ?_
    have h2 : ∑ p ∈ (boxN l (2 * L)).filter (fun p ↦ ∀ m ∈ aboveOff κ ν, p m = q m),
        cell ρ U (pt x₀ p) κ ν ^ 2 ≤ starSum ρ U x₀ l (2 * L) q (aboveOff κ ν) :=
      Finset.sum_le_sum fun p _ ↦ (Finset.single_le_sum (f := fun i ↦ cell ρ U (pt x₀ p) κ i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ν)).trans (Finset.single_le_sum
          (f := fun κ ↦ ∑ i, cell ρ U (pt x₀ p) κ i ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ))
    calc _ ≤ (L : ℝ) ^ ((aboveOff κ ν).card + 1 + 1) *
          starSum ρ U x₀ l (2 * L) q (aboveOff κ ν) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · obtain ⟨h2, h3⟩ := Finset.mem_product.mp ha
    obtain ⟨h4, h5⟩ := Finset.mem_product.mp h3
    have h6 := Finset.mem_range.mp h4
    have h7 := Finset.mem_Ico.mp h5
    refine Finset.mem_filter.mpr ⟨mem_boxN.mpr fun m ↦ ?_, fun m hm ↦ ?_⟩
    · by_cases hm : m = κ
      · rw [hm, Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        have h8 := hmix a.1 h2 m
        by_cases hm' : m = ν
        · subst hm'
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hm']
          omega
    · obtain ⟨h8, h9⟩ := (Finset.mem_filter.mp hm).2
      have h10 : ¬((m : ℕ) < κ) := not_lt.mpr (le_of_lt h8)
      rw [Function.update_of_ne h8.ne', Function.update_of_ne h9]
      unfold mix
      exact ite_eq_right h10
  · have h2 : m ≠ κ := fun h ↦ hm (Finset.mem_insert.mpr (Or.inl h))
    have h3 : m ≠ ν := fun h ↦ hm (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
    have h4 : ¬κ < m := fun h ↦ hm (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h, h3⟩)))
    have h5 : (m : ℕ) < κ := lt_of_le_of_ne (not_lt.mp h4) fun h ↦ h2 (Fin.ext h)
    change a.1 m = Function.update (Function.update (mix (κ : ℕ) a.1 q) ν
      (mix (κ : ℕ) a.1 q ν + a.2.1)) κ a.2.2 m
    rw [Function.update_of_ne h2, Function.update_of_ne h3]
    unfold mix
    exact (ite_eq_left h5).symm
  · have h2 := congrFun h κ
    have h3 := congrFun h ν
    change a.1 = a'.1 at h'
    change Function.update (Function.update (mix (κ : ℕ) a.1 q) ν
      (mix (κ : ℕ) a.1 q ν + a.2.1)) κ a.2.2 κ = Function.update (Function.update
        (mix (κ : ℕ) a'.1 q) ν (mix (κ : ℕ) a'.1 q ν + a'.2.1)) κ a'.2.2 κ at h2
    change Function.update (Function.update (mix (κ : ℕ) a.1 q) ν
      (mix (κ : ℕ) a.1 q ν + a.2.1)) κ a.2.2 ν = Function.update (Function.update
        (mix (κ : ℕ) a'.1 q) ν (mix (κ : ℕ) a'.1 q ν + a'.2.1)) κ a'.2.2 ν at h3
    rw [Function.update_self, Function.update_self] at h2
    rw [Function.update_of_ne hκ.symm, Function.update_of_ne hκ.symm, Function.update_self,
      Function.update_self, h'] at h3
    exact Prod.ext h' (Prod.ext (Nat.add_left_cancel h3) h2)

theorem card_ne_eq (ν : Fin 4) : (Finset.univ.filter fun κ : Fin 4 ↦ κ ≠ ν).card = 3 := by
  revert ν
  decide

/-- **(4) `sum_sq_lines_from_le`.** THE LINES OF A COARSE LINK FROM ALL SITES OF A BLOCK, read in
    the comb frames of its two ends, against the line from the start `q`: their squares add up to at
    most `3 L ^ 4` times the squares of the plaquettes on the planes through `q`, each plane with
    `L` for every axis along which it is fixed. -/
theorem sum_sq_lines_from_le (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    (ν : Fin 4) {l : Fin 4 → ℕ} {L : ℕ} {q : Fin 4 → ℕ} (hq : q ∈ boxN l L) :
    ∑ z ∈ boxN l L, ‖ρ (comb U x₀ q z 4 * axisHol U (pt x₀ z) ν L *
        (comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L)) 4)⁻¹) -
      ρ (axisHol U (pt x₀ q) ν L)‖ ^ 2 ≤
      3 * (L : ℝ) ^ 4 * ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν),
        (L : ℝ) ^ (aboveOff κ ν).card * starSum ρ U x₀ l (2 * L) q (aboveOff κ ν) := by
  have h1 : ∀ z ∈ boxN l L, ‖ρ (comb U x₀ q z 4 * axisHol U (pt x₀ z) ν L *
        (comb U x₀ (Function.update q ν (q ν + L)) (Function.update z ν (z ν + L)) 4)⁻¹) -
      ρ (axisHol U (pt x₀ q) ν L)‖ ^ 2 ≤
      3 * ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν), (L : ℝ) ^ 2 *
        ∑ t ∈ Finset.range L, ∑ j ∈ Finset.Ico (l κ) (l κ + L), cell ρ U (pt x₀ (Function.update
          (Function.update (mix (κ : ℕ) z q) ν (mix (κ : ℕ) z q ν + t)) κ j)) κ ν ^ 2 := by
    intro z hz
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_line_from_le hρ U x₀ ν L q z) 2).trans
      (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [card_ne_eq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ ↦ sq_rect_le ρ U x₀ ν hq hz κ)
      (by norm_num)
  calc _ ≤ ∑ z ∈ boxN l L, 3 * ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν), (L : ℝ) ^ 2 *
        ∑ t ∈ Finset.range L, ∑ j ∈ Finset.Ico (l κ) (l κ + L), cell ρ U (pt x₀ (Function.update
          (Function.update (mix (κ : ℕ) z q) ν (mix (κ : ℕ) z q ν + t)) κ j)) κ ν ^ 2 :=
        Finset.sum_le_sum h1
    _ = 3 * ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν), (L : ℝ) ^ 2 * ∑ z ∈ boxN l L,
        ∑ t ∈ Finset.range L, ∑ j ∈ Finset.Ico (l κ) (l κ + L), cell ρ U (pt x₀ (Function.update
          (Function.update (mix (κ : ℕ) z q) ν (mix (κ : ℕ) z q ν + t)) κ j)) κ ν ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun κ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν), (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 *
          ((L : ℝ) ^ (aboveOff κ ν).card * starSum ρ U x₀ l (2 * L) q (aboveOff κ ν))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ hκ ↦ mul_le_mul_of_nonneg_left
          (sum_rect_places_le ρ U x₀ ν hq (Finset.mem_filter.mp hκ).2) (by positivity))
          (by norm_num)
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun κ _ ↦ by ring

end Blocks

end

end Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
