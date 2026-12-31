/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D
/-!
# A graded mesh with a middle of any size and new products on its coarse edges

Namespace `Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D`.

## What it binds

Fields of unit quaternions on the links of `ℤ⁴` (`Field4`, `UnitField`), their products along
straight lines (`run`) and the distance of a plaquette from the unit (`defect`) of root 2907; the
grids, the step of a mesh (`RefillsWith`, `exists_refill`), the corners `cor J j` of its boxes and
the size `dev` of a field near a site of root 2911.

## What it proves

1. `exists_mesh_with_edges`: EVERY FIELD HAS A MESH WITH A MIDDLE OF ANY SIZE AND ANY PRODUCTS ON
   THE COARSE EDGES INSIDE THE MIDDLE. There is one number `C` such that for every `J > 0`, every
   side `M` that is a multiple of `T = 2 ^ J`, every field `U` and every field `h` there is a field
   `W` (`MeshWith`) with these properties. It is equal to `U` off the inner links of the first box,
   which lies within two sides `T` of the middle `[0, M]⁴`, and on the lines of the grid of the side
   `T` that do not run inside the middle. Along an edge of the grid of the side `T` that runs inside
   the middle its product is the element that `h` gives; along every other edge it is that of `U`.
2. THE PLAQUETTES OF THE SHELLS: between the boxes `i` and `i + 1` the defect of `W` is at most
   `C / 4 ^ i` times the size of `U` near the site at the scale `2 ^ i`.
3. THE PLAQUETTES OF THE MIDDLE: in a cell of the side `T` the defect of `W` is at most `C / T ^ 2`
   times any number `S` that bounds the products of the coarse edges round the squares of the cell
   and, for a cell at a wall of the middle, the size of `U` near the cell.

## The proof

The boxes are those of root 2911 with the side of the middle as a further number (`side`, `InMesh`),
and the steps with cells of the sides `2, 4, …, 2 ^ (J - 1)` are the same (`mstage_succ`): a step
keeps the products of the edges of its cells, so its constant is the same at every shell. Before the
last step, with cells of the side `T`, the field is turned on the first link of every coarse edge
inside the middle (`turned`), so that the product along the edge becomes the element asked for
(`run_turned`); the other links, the walls of the middle and the lines outside keep their values.
The last step fills the cells of the middle from the products of their squares, which are now those
of the new edges, and at a wall from the plaquettes of the wall too.

## The row

Root 2911 (`exists_mesh`) has one cell in the middle and keeps all products of the old field: it
gives a field of small energy when the shell has one. A field of small energy over a GIVEN coarse
field has the products of the coarse links on its coarse edges, up to the frames, in a middle with
many cells: this is the mesh with the elements `h`.

## The constants at the values the hypotheses force

`C` is one number, free of `J`, `M`, `U` and `h`. AGAINST THE QUANTITY IT STANDS BESIDE: a coarse
plaquette at the distance `S` from the unit has `T ^ 2` fine plaquettes to be spread over, and a
defect of `S / T ^ 2` at each of the `T ^ 4` sites of a cell has the energy `S ^ 2`, that of the
coarse plaquette.

## The controls

`h` equal to the products of `U` along its edges: the mesh keeps the products of `U`, as in root
2911. `U` and `h` equal to one: `W` has the defect zero at every plaquette of the boxes. The forged
claim takes any field `h`, not asked to have the norm one: the product of unit quaternions along an
edge has the norm one, so `h = 0` refutes it for `M = 2 T`.

## The field it works towards

The energy of a fine field of SU(2) that no change in a box lowers by much, over a coarse field
with small plaquettes, for a block step of the side `T` with frames: the statement that the chance
of a rough place asks at every outside, for the orders of the annulus means (root 2371) in the
second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`side`; `InMesh`; `lo_add_side`; `inMesh_iff`; `active_side_mono`; `inMesh_mono`; `MStage`;
`mstage_zero`; `mstage_succ`; `exists_mstage`; `edge`; `edgeSquare`; `norm_edge`;
`edgeSquare_le_two`; `turned`; `unit_turned`; `active_one_of_active`; `turned_of_not_active`;
`turned_up`; `run_turned_succ`; `star_mul_self_unit`; `run_turned`; `MeshWith`; `cor_last`;
`side_last`; `not_active_of_wall`; `exists_mesh_with_edges`.

## The domain of the statements

Fields of unit quaternions on the links of `ℤ⁴`; every `J > 0`, every `M` that `2 ^ J` divides.
-/

set_option autoImplicit false

namespace Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D



noncomputable section

open Finset
open scoped Quaternion BigOperators
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D

/-! ## Section 1. The boxes of a mesh with a middle of the side `M` -/

section Boxes

variable {M J j : ℕ} {x : Fin 4 → ℤ} {μ ν : Fin 4} {U W : Field4}

/-- **(1) `side`.** The side of the box number `j` of a mesh with `J` shells round a middle of the
    side `M`. -/
def side (M J j : ℕ) : ℕ := M + 4 * 2 ^ J - 4 * 2 ^ j

/-- **(1) `InMesh`.** The plaquette lies in the box number `j`. -/
def InMesh (M J j : ℕ) (x : Fin 4 → ℤ) (μ ν : Fin 4) : Prop :=
  PlaqIn (cor J j) (side M J j) Finset.univ x μ ν

theorem lo_add_side (h : j ≤ J) :
    lo J j + (side M J j : ℤ) = M + 2 * ((2 ^ J : ℕ) : ℤ) - 2 * ((2 ^ j : ℕ) : ℤ) := by
  have h1 := two_pow_le h
  have h2 : 4 * 2 ^ j ≤ M + 4 * 2 ^ J := by omega
  rw [lo, side, Nat.cast_sub h2]
  push_cast
  ring

theorem inMesh_iff : InMesh M J j x μ ν ↔ μ ≠ ν ∧
    (∀ i, lo J j ≤ x i ∧ x i ≤ lo J j + side M J j) ∧
    x μ < lo J j + side M J j ∧ x ν < lo J j + side M J j := plaqIn_univ_iff

theorem active_side_mono {i : ℕ} (hij : i ≤ j) (hj : j ≤ J)
    (h : Active (cor J j) (side M J j) 1 x {μ}) : Active (cor J i) (side M J i) 1 x {μ} := by
  have h1 := two_pow_le hij
  have h2 := lo_add_side (M := M) hj
  have h3 := lo_add_side (M := M) (hij.trans hj)
  have h4 : lo J i ≤ lo J j := by
    rw [lo, lo]
    omega
  intro k
  have h5 : (k ∈ ({μ} : Finset (Fin 4)) → lo J j ≤ x k ∧
      x k + (1 : ℕ) ≤ lo J j + side M J j) ∧
    (k ∉ ({μ} : Finset (Fin 4)) → lo J j < x k ∧ x k < lo J j + side M J j) := h k
  have h6 : (k ∈ ({μ} : Finset (Fin 4)) → lo J i ≤ x k ∧
      x k + (1 : ℕ) ≤ lo J i + side M J i) ∧
      (k ∉ ({μ} : Finset (Fin 4)) → lo J i < x k ∧ x k < lo J i + side M J i) := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have := h5.1 hk
      omega
    · have := h5.2 hk
      omega
  exact h6

theorem inMesh_mono {i : ℕ} (hij : i ≤ j) (hj : j ≤ J) (h : InMesh M J j x μ ν) :
    InMesh M J i x μ ν := by
  have h1 := two_pow_le hij
  have h2 := lo_add_side (M := M) hj
  have h3 := lo_add_side (M := M) (hij.trans hj)
  have h4 : lo J i ≤ lo J j := by
    rw [lo, lo]
    omega
  obtain ⟨h5, h6, h7, h8⟩ := inMesh_iff.mp h
  refine inMesh_iff.mpr ⟨h5, fun k ↦ ?_, by omega, by omega⟩
  have := h6 k
  omega

/-- **(1) `MStage`.** The state of the mesh after the step with cells of the side `2 ^ j`, as in
    root 2911, for a middle of any size: the field is the old one outside the first box and on the
    lines of the grid; its plaquettes in the cells off the boundary of the box number `j`, in the
    whole box, and in the shells that are done, are bounded by the size of the old field near
    them. -/
structure MStage (C₀ C₁ : ℝ) (M J j : ℕ) (U W : Field4) : Prop where
  unit : UnitField W
  out : ∀ x μ, ¬Active (cor J 0) (side M J 0) 1 x {μ} → W x μ = U x μ
  grid : ∀ x μ, (∀ i, i ≠ μ → ((2 ^ j : ℕ) : ℤ) ∣ x i) → W x μ = U x μ
  inner : ∀ x μ ν,
    (∀ i, lo J j + (2 ^ j : ℕ) ≤ x i ∧ x i + 2 * (2 ^ j : ℕ) ≤ lo J j + side M J j) →
      ((2 ^ j : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C₀ * dev (2 ^ j) (2 ^ j) U x
  all : ∀ x μ ν, InMesh M J j x μ ν →
    ((2 ^ j : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C₁ * dev (2 ^ j) (2 ^ (j - 1)) U x
  done : ∀ i < j, ∀ x μ ν, InMesh M J i x μ ν → ¬InMesh M J (i + 1) x μ ν →
    ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C₁ * dev (2 ^ i) (2 ^ (i - 1)) U x

theorem mstage_zero {C₀ C₁ : ℝ} (h₀ : 1 ≤ C₀) (h₁ : 1 ≤ C₁) (hU : UnitField U) :
    MStage C₀ C₁ M J 0 U U := by
  have key : ∀ C : ℝ, 1 ≤ C → ∀ x μ ν, ((2 ^ 0 : ℕ) : ℝ) ^ 2 * defect U x μ ν ≤
      C * dev (2 ^ 0) (2 ^ 0) U x := by
    intro C hC x μ ν
    rw [pow_zero, Nat.cast_one, one_pow, one_mul]
    exact (defect_le_dev hU x μ ν).trans (le_mul_of_one_le_left (dev_nonneg _ _ _ _) hC)
  exact ⟨hU, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun x μ ν _ ↦ key C₀ h₀ x μ ν,
    fun x μ ν _ ↦ key C₁ h₁ x μ ν, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩

/-- The next stage, with the same constants. -/
theorem mstage_succ {c : ℝ → ℝ} (hc : RefillsWith c) (hMd : 2 ^ J ∣ M) (hj : j + 1 ≤ J)
    (hU : UnitField U) (h : MStage (c 2) (4 * c 2 * c (8 * c 2)) M J j U W) :
    ∃ W', MStage (c 2) (4 * c 2 * c (8 * c 2)) M J (j + 1) U W' := by
  have hc2 : 1 ≤ c 2 := hc.1 2
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 ^ (j + 1) := ⟨_, rfl⟩
  have hLP : L = 2 * P := by rw [hL, hP, pow_succ, mul_comm]
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have hL0 : 0 < L := by omega
  have hLd : L ∣ 2 ^ J := hL ▸ pow_dvd_pow 2 hj
  have hPL : P ∣ L := ⟨2, by rw [hLP, mul_comm]⟩
  have hlo : lo J (j + 1) = lo J j + 2 * P := by
    rw [lo, lo, ← hL, ← hP, hLP]
    push_cast
    ring
  have hhi : lo J (j + 1) + (side M J (j + 1) : ℤ) = lo J j + side M J j - 2 * P := by
    rw [lo_add_side hj, lo_add_side (Nat.le_of_succ_le hj), ← hL, ← hP, hLP]
    push_cast
    ring
  have ha : ∀ i, (L : ℤ) ∣ cor J (j + 1) i := fun i ↦ by
    have h1 : cor J (j + 1) i = 2 * (L : ℤ) - 2 * ((2 ^ J : ℕ) : ℤ) := by rw [cor, lo, ← hL]
    rw [h1]
    exact dvd_sub (Dvd.dvd.mul_left dvd_rfl _) (Dvd.dvd.mul_left (by exact_mod_cast hLd) _)
  have hM : L ∣ side M J (j + 1) := by
    rw [side, ← hL]
    exact Nat.dvd_sub (dvd_add (hLd.trans hMd) (Dvd.dvd.mul_left hLd _))
      (Dvd.dvd.mul_left dvd_rfl _)
  obtain ⟨W', hu', hout', hgrid', hcell'⟩ :=
    hc.2 W L (cor J (j + 1)) (side M J (j + 1)) h.unit hL0 ha hM
  have hWL : ∀ x μ, (∀ i, i ≠ μ → (L : ℤ) ∣ x i) → W x μ = U x μ := fun x μ hx ↦
    h.grid x μ fun i hi ↦ hP ▸ dvd_trans (by exact_mod_cast hPL) (hx i hi)
  have hsq : ∀ {x z z' : Fin 4 → ℤ} {S' : Finset (Fin 4)}, (∀ i, (L : ℤ) ∣ z i) →
      (∀ i, z i ≤ x i ∧ x i ≤ z i + L) → FaceOf z L z' S' → ∀ {i k : Fin 4}, i ≠ k →
      square W L z' i k ≤ dev L L U x := by
    intro x z z' S' hz hx hf i k hik
    rw [square_congr hWL (hf.dvd hz)]
    exact square_le_dev hU (hf.dvd hz) (hf.near hx) hik
  refine ⟨W', hu', fun x μ hx ↦ ?_, fun x μ hx ↦ ?_, fun x μ ν hx ↦ ?_, fun x μ ν hx ↦ ?_,
    fun i hi x μ ν h1 h2 ↦ ?_⟩
  · rw [hout' x μ fun h' ↦ hx (active_side_mono (Nat.zero_le _) hj h')]
    exact h.out x μ hx
  · rw [← hL] at hx
    rw [hgrid' x μ hx]
    exact hWL x μ hx
  · rw [← hL] at hx ⊢
    rcases eq_or_ne μ ν with hne | hne
    · subst hne
      rw [defect_self, mul_zero]
      exact mul_nonneg (zero_le_one.trans hc2) (dev_nonneg _ _ _ _)
    have h1 : ∀ i, lo J (j + 1) + L ≤ corner L x i ∧
        corner L x i + 2 * L ≤ lo J (j + 1) + side M J (j + 1) := by
      intro i
      have h2 := hx i
      have h3 := lt_corner_add hL0 x i
      have h4 := corner_le hL0 x i
      refine ⟨?_, by omega⟩
      by_contra hc'
      have h5 := add_le_of_dvd (corner_dvd L x i) (dvd_add (ha i) dvd_rfl) (not_le.mp hc')
      have h6 : cor J (j + 1) i = lo J (j + 1) := rfl
      omega
    have h2 : ∀ i, corner L x i ≤ x i ∧ x i ≤ corner L x i + L := fun i ↦
      ⟨corner_le hL0 x i, (lt_corner_add hL0 x i).le⟩
    refine scaled_le hL0 (hcell' 2 (dev L L U x) (corner L x) (dev_nonneg _ _ _ _)
      (dev_le_two _ _ _ _) (corner_dvd L x) (fun i ↦ ?_) (fun z' i k hik hf _ ↦
        hsq (corner_dvd L x) h2 hf hik) (fun y α β hy hyr ↦ ?_) x μ ν
      (plaqIn_univ_iff.mpr ⟨hne, h2, lt_corner_add hL0 x μ, lt_corner_add hL0 x ν⟩))
    · have h3 := h1 i
      have h6 : cor J (j + 1) i = lo J (j + 1) := rfl
      omega
    · exfalso
      obtain ⟨_, i, _, _, _, hw⟩ := hyr
      have h3 := h1 i
      have h4 := (plaqIn_univ_iff.mp hy).2.1 i
      have h5 : y i = lo J (j + 1) ∨ y i = lo J (j + 1) + side M J (j + 1) := hw
      omega
  · have e : j + 1 - 1 = j := rfl
    rw [e, ← hL, ← hP]
    obtain ⟨z, hz, hzR, hp⟩ := exists_cell hL0 ha hM hx
    have hxQ := (plaqIn_univ_iff.mp hp).2.1
    have hd0 := dev_nonneg L P U x
    have hd2 := dev_le_two L P U x
    have h5 : ∀ z' i k, i ≠ k → FaceOf z L z' {i, k} → (∀ j', j' ≠ i → j' ≠ k →
        cor J (j + 1) j' < z' j' ∧ z' j' < cor J (j + 1) j' + side M J (j + 1)) →
        square W L z' i k ≤ 4 * c 2 * dev L P U x := by
      intro z' i k hik hf _
      have h6 := hsq hz hxQ hf hik
      have h7 : dev L L U x ≤ dev L P U x := dev_le_dev le_rfl hPL subset_rfl
      nlinarith
    have h6 : ∀ y α β, PlaqIn z L Finset.univ y α β →
        RimPlaq (cor J (j + 1)) (side M J (j + 1)) Finset.univ y α β →
        defect W y α β ≤ 4 * c 2 * dev L P U x / (L : ℝ) ^ 2 := by
      intro y α β hy hyr
      have h7 : ∀ i, lo J (j + 1) ≤ y i ∧ y i ≤ lo J (j + 1) + side M J (j + 1) :=
        (plaqIn_univ_iff.mp hyr.1).2.1
      have h8 := (plaqIn_univ_iff.mp hy).2.1
      have h9 := h.inner y α β fun i ↦ by
        have := h7 i
        rw [← hP]
        omega
      rw [← hP] at h9
      have h10 : dev P P U y ≤ dev L P U x := by
        refine dev_le_dev (by omega) dvd_rfl fun w hw ↦ mem_sitesNear.mpr fun i ↦ ?_
        have h11 := mem_sitesNear.mp hw i
        have h12 := h8 i
        have h13 := hxQ i
        push_cast at h11 ⊢
        omega
      have h14 : (L : ℝ) = 2 * P := by exact_mod_cast hLP
      rw [le_div_iff₀ (by positivity), h14]
      nlinarith [mul_le_mul_of_nonneg_left h10 (zero_le_one.trans hc2)]
    have h7 := scaled_le hL0 (hcell' (8 * c 2) (4 * c 2 * dev L P U x) z (by positivity)
      (by nlinarith) hz hzR h5 h6 x μ ν hp)
    refine h7.trans (le_of_eq ?_)
    ring
  · have hne := (inMesh_iff.mp h1).1
    have h3 : ¬InMesh M J (j + 1) x μ ν := fun h' ↦ h2 (inMesh_mono (by omega) hj h')
    rw [defect_eq_of_not_in hout' hne h3]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · exact h.done i hi' x μ ν h1 h2
    · subst hi'
      exact h.all x μ ν h1

theorem exists_mstage {c : ℝ → ℝ} (hc : RefillsWith c) (hMd : 2 ^ J ∣ M) (hU : UnitField U) :
    ∀ j ≤ J, ∃ W, MStage (c 2) (4 * c 2 * c (8 * c 2)) M J j U W := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := hc.1 2
    have h2 := hc.1 (8 * c 2)
    exact ⟨U, mstage_zero h1 (by nlinarith) hU⟩
  | succ j ih =>
    intro hj
    obtain ⟨W, hW⟩ := ih (Nat.le_of_succ_le hj)
    exact mstage_succ hc hMd hj hU hW

end Boxes

/-! ## Section 2. New products on the coarse edges -/

section Edges

variable {M T : ℕ} {x z : Fin 4 → ℤ} {μ : Fin 4} {U W h : Field4}

open scoped Classical in
/-- **(2) `edge`.** The product asked on the edge of the side `T` at `z` along `μ`: the new one `h`
    if the edge lies inside the middle and not in its boundary, and the old one otherwise. -/
def edge (U h : Field4) (M T : ℕ) (z : Fin 4 → ℤ) (μ : Fin 4) : ℍ :=
  if Active (0 : Fin 4 → ℤ) M T z {μ} then h z μ else run U z μ T

/-- **(2) `edgeSquare`.** The product of the edges round the square of the side `T` at `z` in the
    plane of `i` and `k`, against the unit. -/
def edgeSquare (U h : Field4) (M T : ℕ) (z : Fin 4 → ℤ) (i k : Fin 4) : ℝ :=
  ‖edge U h M T z k * edge U h M T (up z k T) i - edge U h M T z i * edge U h M T (up z i T) k‖

theorem norm_edge (hU : UnitField U) (hh : UnitField h) (z : Fin 4 → ℤ) (μ : Fin 4) :
    ‖edge U h M T z μ‖ = 1 := by
  classical
  unfold edge
  split_ifs
  · exact hh z μ
  · exact norm_run hU z μ T

theorem edgeSquare_le_two (hU : UnitField U) (hh : UnitField h) (z : Fin 4 → ℤ) (i k : Fin 4) :
    edgeSquare U h M T z i k ≤ 2 := by
  unfold edgeSquare
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_edge hU hh, norm_edge hU hh, norm_edge hU hh, norm_edge hU hh]
  norm_num

open scoped Classical in
/-- **(2) `turned`.** The field with the first link of every coarse edge inside the middle changed
    so that the product along the edge is the new one. -/
def turned (W h : Field4) (M T : ℕ) : Field4 := fun x μ ↦
  if (∀ i, (T : ℤ) ∣ x i) ∧ Active (0 : Fin 4 → ℤ) M T x {μ} then
    h x μ * star (run W x μ T) * W x μ else W x μ

theorem unit_turned (hW : UnitField W) (hh : UnitField h) : UnitField (turned W h M T) := by
  classical
  intro x μ
  unfold turned
  split_ifs
  · rw [norm_mul, norm_mul, norm_star, norm_run hW, hh, hW, mul_one, mul_one]
  · exact hW x μ

/-- An edge inside a box has all its links inside the box. -/
theorem active_one_of_active {a : Fin 4 → ℤ} (hT : 0 < T) (h : Active a M T x {μ}) :
    Active a M 1 x {μ} := by
  intro i
  refine ⟨fun hi ↦ ?_, (h i).2⟩
  have h1 := (h i).1 hi
  constructor
  · exact h1.1
  · push_cast
    omega

theorem turned_of_not_active (hT : 0 < T) (h' : ¬Active (0 : Fin 4 → ℤ) M 1 x {μ}) :
    turned W h M T x μ = W x μ := by
  classical
  exact ite_eq_right fun hx ↦ h' (active_one_of_active hT hx.2)

theorem turned_up (hz : ∀ i, (T : ℤ) ∣ z i) {n : ℕ} (h0 : 0 < n) (hn : n < T) :
    turned W h M T (up z μ n) μ = W (up z μ n) μ := by
  classical
  refine ite_eq_right fun hx ↦ ?_
  have h1 := hx.1 μ
  rw [up_self] at h1
  have h2 : (T : ℤ) ∣ n := (dvd_add_right (hz μ)).mp h1
  have h3 : T ∣ n := by exact_mod_cast h2
  exact absurd (Nat.le_of_dvd h0 h3) (not_le.mpr hn)

/-- The product along an edge inside the middle, link by link. -/
theorem run_turned_succ (hz : ∀ i, (T : ℤ) ∣ z i)
    (hact : Active (0 : Fin 4 → ℤ) M T z {μ}) (n : ℕ) (hn : n < T) :
    run (turned W h M T) z μ (n + 1) =
      h z μ * star (run W z μ T) * run W z μ (n + 1) := by
  classical
  induction n with
  | zero =>
    rw [run_succ, run_succ, run_zero, run_zero, one_mul, one_mul, up_zero]
    exact ite_eq_left ⟨hz, hact⟩
  | succ n ih =>
    rw [run_succ (turned W h M T) z μ (n + 1), ih (by omega), turned_up hz n.succ_pos hn,
      run_succ W z μ (n + 1)]
    exact mul_assoc _ _ _

theorem star_mul_self_unit {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  rfl

/-- The edges of the turned field have the products that are asked. -/
theorem run_turned (hT : 0 < T) (hW : UnitField W) (hz : ∀ i, (T : ℤ) ∣ z i)
    (hWU : run W z μ T = run U z μ T) :
    run (turned W h M T) z μ T = edge U h M T z μ := by
  classical
  unfold edge
  split_ifs with hact
  · obtain ⟨n, hn⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    have h1 := run_turned_succ (h := h) (W := W) hz hact n (by omega)
    rw [← hn] at h1
    rw [h1, mul_assoc, star_mul_self_unit (norm_run hW z μ T), mul_one]
  · have h1 : ∀ n ≤ T, run (turned W h M T) z μ n = run W z μ n := by
      intro n
      induction n with
      | zero => exact fun _ ↦ rfl
      | succ n ih =>
        intro hn
        rw [run_succ, run_succ, ih (Nat.le_of_succ_le hn)]
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          rw [up_zero]
          exact congrArg _ (ite_eq_right fun hx ↦ hact hx.2)
        · rw [turned_up hz h0 hn]
    rw [h1 T le_rfl, hWU]

end Edges

/-! ## Section 3. The mesh with new products on its coarse edges -/

section Mesh

/-- **(3) `MeshWith`.** THE MESH ROUND A MIDDLE OF THE SIDE `M` with the products `h` on the coarse
    edges inside the middle. The new field `W` is the old one outside the first box and on every
    coarse line off the inside of the middle; its products along the coarse edges are those of
    `edge`; in the shell number `i` its plaquettes are within `C / 4 ^ i` times the size of the old
    field near them; in a cell of the middle they are within `C S / 4 ^ J` for every `S` that
    bounds the products of the edges round the squares of the cell and, if the cell touches the
    boundary of the middle, the size of the old field near it. -/
structure MeshWith (C : ℝ) (M J : ℕ) (U h W : Field4) : Prop where
  unit : UnitField W
  out : ∀ x μ, ¬Active (cor J 0) (side M J 0) 1 x {μ} → W x μ = U x μ
  line : ∀ x μ, (∀ i, i ≠ μ → ((2 ^ J : ℕ) : ℤ) ∣ x i) →
    ¬Active (0 : Fin 4 → ℤ) M 1 x {μ} → W x μ = U x μ
  run_edge : ∀ z μ, (∀ i, ((2 ^ J : ℕ) : ℤ) ∣ z i) →
    run W z μ (2 ^ J) = edge U h M (2 ^ J) z μ
  shell : ∀ i < J, ∀ x μ ν, InMesh M J i x μ ν → ¬InMesh M J (i + 1) x μ ν →
    ((2 ^ i : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C * dev (2 ^ i) (2 ^ (i - 1)) U x
  cell : ∀ (z : Fin 4 → ℤ) (S : ℝ), 0 ≤ S → (∀ i, ((2 ^ J : ℕ) : ℤ) ∣ z i) →
    (∀ i, 0 ≤ z i ∧ z i + (2 ^ J : ℕ) ≤ M) →
    (∀ z' i k, i ≠ k → FaceOf z (2 ^ J) z' {i, k} → edgeSquare U h M (2 ^ J) z' i k ≤ S) →
    ((∃ i, z i = 0 ∨ z i + (2 ^ J : ℕ) = M) → dev (2 ^ J) (2 ^ (J - 1)) U z ≤ S) →
    ∀ x μ ν, PlaqIn z (2 ^ J) Finset.univ x μ ν →
      ((2 ^ J : ℕ) : ℝ) ^ 2 * defect W x μ ν ≤ C * S

variable {M J : ℕ} {U : Field4}

theorem cor_last (J : ℕ) : cor J J = 0 := funext fun _ ↦ sub_self _

theorem side_last (M J : ℕ) : side M J J = M := Nat.add_sub_cancel M _

/-- A link that lies in the boundary of the middle is not inside it. -/
theorem not_active_of_wall {y : Fin 4 → ℤ} {κ k : Fin 4} (hk : k ≠ κ)
    (hw : y k = 0 ∨ y k = M) : ¬Active (0 : Fin 4 → ℤ) M 1 y {κ} := by
  intro h
  have h1 := (active_link h).2 k hk
  have h2 : (0 : Fin 4 → ℤ) k = 0 := rfl
  omega

/-- **(3) `exists_mesh_with_edges`.** EVERY FIELD HAS A MESH WITH A MIDDLE OF ANY SIZE AND ANY
    PRODUCTS ON THE COARSE EDGES INSIDE THE MIDDLE, with one constant for all fields, all products,
    all numbers `J` of shells and all sides `M` of the middle that are multiples of `2 ^ J`. -/
theorem exists_mesh_with_edges : ∃ C : ℝ, 0 < C ∧ ∀ (M J : ℕ) (U h : Field4), 0 < J →
    2 ^ J ∣ M → UnitField U → UnitField h → ∃ W : Field4, MeshWith C M J U h W := by
  obtain ⟨c, hc⟩ := exists_refill
  have hc2 : 1 ≤ c 2 := hc.1 2
  have hc8 : 1 ≤ c (8 * c 2) := hc.1 _
  refine ⟨4 * c 2 * c (8 * c 2), by positivity, fun M J U h hJ hMd hU hh ↦ ?_⟩
  obtain ⟨W, hW⟩ := exists_mstage hc hMd hU (J - 1) (Nat.sub_le J 1)
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ J := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (J - 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have hTP : T = 2 * P := by
    rw [hP, hT, ← pow_succ']
    congr 1
    omega
  have hT0 : 0 < T := by omega
  have hPT : (P : ℤ) ∣ T := ⟨2, by rw [hTP]; push_cast; ring⟩
  have hlo1 : lo J (J - 1) = 2 * (P : ℤ) - 2 * (T : ℤ) := by rw [lo, ← hP, ← hT]
  have hhi1 : lo J (J - 1) + (side M J (J - 1) : ℤ) = M + 2 * (T : ℤ) - 2 * (P : ℤ) := by
    rw [lo_add_side (Nat.sub_le J 1), ← hP, ← hT]
  obtain ⟨b, hb⟩ : ∃ b, b = turned W h M T := ⟨_, rfl⟩
  have hbu : UnitField b := hb ▸ unit_turned hW.unit hh
  rw [← hT] at hMd
  obtain ⟨W', hu', hout', hgrid', hcell'⟩ := hc.2 b T 0 M hbu hT0 (fun _ ↦ dvd_zero _) hMd
  have hWT : ∀ x μ, (∀ i, i ≠ μ → (T : ℤ) ∣ x i) → W x μ = U x μ := fun x μ hx ↦
    hW.grid x μ fun i hi ↦ hP ▸ dvd_trans hPT (hx i hi)
  have hbW : ∀ x μ, ¬Active (0 : Fin 4 → ℤ) M 1 x {μ} → b x μ = W x μ := fun x μ hx ↦ by
    rw [hb]
    exact turned_of_not_active hT0 hx
  have hbe : ∀ z μ, (∀ i, (T : ℤ) ∣ z i) → run b z μ T = edge U h M T z μ := fun z μ hz ↦ by
    rw [hb]
    exact run_turned hT0 hW.unit hz (run_congr hWT (fun i _ ↦ hz i) T)
  have hup : ∀ (z : Fin 4 → ℤ) (i : Fin 4), (∀ j, (T : ℤ) ∣ z j) → ∀ j, (T : ℤ) ∣ up z i T j := by
    intro z i hz j
    rw [up_apply]
    refine dvd_add (hz j) ?_
    split_ifs
    · exact dvd_rfl
    · exact dvd_zero _
  have hsq : ∀ z i k, (∀ j, (T : ℤ) ∣ z j) → square b T z i k = edgeSquare U h M T z i k := by
    intro z i k hz
    rw [square, edgeSquare, hbe z k hz, hbe _ i (hup z k hz), hbe z i hz, hbe _ k (hup z i hz)]
  have hWW : ∀ x μ, ¬Active (0 : Fin 4 → ℤ) M 1 x {μ} → W' x μ = W x μ := fun x μ hx ↦
    (hout' x μ hx).trans (hbW x μ hx)
  have hbox : ∀ x μ ν, ¬InMesh M J J x μ ν → ¬PlaqIn (0 : Fin 4 → ℤ) M Finset.univ x μ ν := by
    intro x μ ν hx h'
    refine hx ?_
    unfold InMesh
    rwa [cor_last, side_last]
  refine ⟨W', hu', fun x μ hx ↦ ?_, fun x μ hx hx' ↦ ?_, fun z μ hz ↦ ?_,
    fun i hi x μ ν h1 h2 ↦ ?_, fun z S hS hz hzR hq hd x μ ν hp ↦ ?_⟩
  · have h1 : ¬Active (0 : Fin 4 → ℤ) M 1 x {μ} := fun h' ↦ by
      refine hx (active_side_mono (Nat.zero_le J) le_rfl ?_)
      rwa [cor_last, side_last]
    rw [hWW x μ h1]
    exact hW.out x μ hx
  · rw [← hT] at hx
    rw [hWW x μ hx']
    exact hWT x μ hx
  · rw [← hT] at hz ⊢
    rw [run_congr hgrid' (fun i _ ↦ hz i) T]
    exact hbe z μ hz
  · have hne := (inMesh_iff.mp h1).1
    have h3 : ¬InMesh M J J x μ ν := fun h' ↦ h2 (inMesh_mono (by omega) le_rfl h')
    rw [defect_eq_of_not_in hWW hne (hbox x μ ν h3)]
    rcases Nat.lt_or_ge i (J - 1) with hi' | hi'
    · exact hW.done i hi' x μ ν h1 h2
    · have e : i = J - 1 := by omega
      subst e
      exact hW.all x μ ν h1
  · rw [← hT] at hz hzR hq hd hp ⊢
    rw [← hP] at hd
    have hm0 : 0 ≤ min 2 S := le_min zero_le_two hS
    have hm2 : min 2 S ≤ 2 := min_le_left _ _
    have hD : min 2 S ≤ 4 * c 2 * min 2 S := by nlinarith
    have hxQ := (plaqIn_univ_iff.mp hp).2.1
    have h5 : ∀ z' i k, i ≠ k → FaceOf z T z' {i, k} → (∀ j, j ≠ i → j ≠ k →
        (0 : Fin 4 → ℤ) j < z' j ∧ z' j < (0 : Fin 4 → ℤ) j + M) →
        square b T z' i k ≤ 4 * c 2 * min 2 S := by
      intro z' i k hik hf _
      rw [hsq z' i k (hf.dvd hz)]
      exact (le_min (edgeSquare_le_two hU hh z' i k) (hq z' i k hik hf)).trans hD
    have h6 : ∀ y α β, PlaqIn z T Finset.univ y α β →
        RimPlaq (0 : Fin 4 → ℤ) M Finset.univ y α β →
        defect b y α β ≤ 4 * c 2 * min 2 S / (T : ℝ) ^ 2 := by
      intro y α β hy hyr
      obtain ⟨hyM, k, _, hkα, hkβ, hw⟩ := hyr
      have h0 : (0 : Fin 4 → ℤ) k = 0 := rfl
      have hw' : y k = 0 ∨ y k = M := by
        rcases hw with h1 | h1
        · exact Or.inl h1
        · right
          omega
      have h7 : ∀ i, 0 ≤ y i ∧ y i ≤ M := fun i ↦ by
        have h1 := (plaqIn_univ_iff.mp hyM).2.1 i
        have h2 : (0 : Fin 4 → ℤ) i = 0 := rfl
        omega
      have h8 := (plaqIn_univ_iff.mp hy).2.1
      have e : defect b y α β = defect W y α β := by
        have h1 : ∀ i, k ≠ i → next y i k = y k := fun i hi ↦ next_ne _ hi
        rw [defect, defect, hbW y α (not_active_of_wall hkα hw'),
          hbW (next y α) β (not_active_of_wall hkβ (by rw [h1 α hkα]; exact hw')),
          hbW y β (not_active_of_wall hkβ hw'),
          hbW (next y β) α (not_active_of_wall hkα (by rw [h1 β hkβ]; exact hw'))]
      have h9 := hW.inner y α β fun i ↦ by
        have := h7 i
        rw [← hP]
        omega
      rw [← hP] at h9
      have h10 : dev P P U y ≤ dev T P U z := by
        refine dev_le_dev (by omega) dvd_rfl fun w hw ↦ mem_sitesNear.mpr fun i ↦ ?_
        have h11 := mem_sitesNear.mp hw i
        have h12 := h8 i
        push_cast at h11 ⊢
        omega
      have h11 : dev T P U z ≤ min 2 S := by
        refine le_min (dev_le_two _ _ _ _) (hd ⟨k, ?_⟩)
        have h12 := h8 k
        have h13 := hzR k
        omega
      have h14 : (T : ℝ) = 2 * P := by exact_mod_cast hTP
      rw [e, le_div_iff₀ (by positivity), h14]
      nlinarith [mul_le_mul_of_nonneg_left (h10.trans h11) (zero_le_one.trans hc2)]
    have hzR' : ∀ i, (0 : Fin 4 → ℤ) i ≤ z i ∧ z i + T ≤ (0 : Fin 4 → ℤ) i + M := fun i ↦ by
      have h1 := hzR i
      have h2 : (0 : Fin 4 → ℤ) i = 0 := rfl
      omega
    have h7 := scaled_le hT0 (hcell' (8 * c 2) (4 * c 2 * min 2 S) z (by positivity)
      (by nlinarith) hz hzR' h5 h6 x μ ν hp)
    refine h7.trans ?_
    calc c (8 * c 2) * (4 * c 2 * min 2 S) ≤ c (8 * c 2) * (4 * c 2 * S) := by
          gcongr
          exact min_le_right _ _
      _ = 4 * c 2 * c (8 * c 2) * S := by ring

end Mesh

end

end Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D
