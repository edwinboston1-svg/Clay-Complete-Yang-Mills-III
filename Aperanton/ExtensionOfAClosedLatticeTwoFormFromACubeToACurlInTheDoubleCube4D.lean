/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D
import Aperanton.CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D

/-!
# Extension of a closed lattice two-form from a cube to a curl in the double cube

Namespace `Aperanton.ExtensionOfAClosedLatticeTwoFormFromACubeToACurlInTheDoubleCube4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The box `boxZ4`, the distance `infNormZ4`, the curl `fieldStrengthZ4` and the defect
`bianchiDefectZ4` of the integer lattice of four dimensions (the module
`WeitzenbockLatticeGreenTent4D`), the planes `Plane` of root 1747, the potential `pot` of
root 2346 and the cutoff `cutPot` of root 2347.

## What it proves

1. `foldZ`, `lowZ`, `sgnZ`, `reflPot`, `fieldStrength_reflPot`: THE REFLECTED POTENTIAL. The fold
   of every coordinate onto the interval from `-r` to `r` by the reflections at its two ends
   carries a link to a link, run forwards inside the interval and backwards outside it. The
   potential carried back by the fold has at every face `i ≠ j` the curl of the potential at the
   image of the face, times the signs of the two links.
2. `reflPot_eq`, `fieldStrength_reflPot_eq`: on the links and on the faces of the box of the
   radius `r` the reflected potential and its curl are the potential and its curl.
3. `sum_comp_le_card_mul`: a sum over the values of a map that is one to one on each of finitely
   many labelled parts is at most the number of the labels times the sum over the target.
   `sum_sq_reflPot_le`, `sum_sq_curl_reflPot_le`: for `1 ≤ r` the sums over the box of the radius
   `2 r` of the squares of the reflected potential, and of one component of its curl, are at most
   `81` times the sums over the box of the radius `r`, the curl over the faces of that box.
4. `inBox`, `inBox_skew`, `inBox_closed`: a skew family that is closed at the cubes of the box,
   cut to the faces with all corners in the box, is skew and closed at the cubes of the box.
5. `exists_extension`: THE EXTENSION. For `1 ≤ r` and a skew family `G` whose defect is zero at
   the cubes of the box of the radius `r` there is a link function that is zero from the distance
   `2 r` on, has the curl `G` at the faces `i < j` with all corners in the box, and whose curl has
   a sum of squares over the box of the radius `2 r` at most `315171` times the sum of the squares
   of `G` over the faces of the box of the radius `r`. No power of `r` enters.

## The row

Roots 2346 and 2347 hold a potential of norm of the order of the side and the cutoff over a
collar. A cutoff of a potential of the form on the double cube bounds the extension by the form on
the double cube. The fold bounds it by the form on the cube alone: the potential on the double
cube is made of at most `81` mirror images of the potential on the cube.

## The constants

`315171 = 3 * 81 + 36 * 81 * 12 * 9`: `3 * 81` from the curl of the reflected potential, and
`36 / r ^ 2` of root 2347 times `81` times `12 * (2 r + 1) ^ 2` of root 2346, with
`(2 r + 1) ^ 2 ≤ 9 r ^ 2` for `1 ≤ r`. An extension holds the form on the cube, so no constant
under `1` is possible.

## The controls

At `r = 0` the box has no link and `lowZ_mem` fails; the statement asks `1 ≤ r`. The lower end
`lowZ` takes the value `-1` three times on the interval from `-2 r` to `2 r` (at `-1`, at `2 r`
and at `-2 r`): the count is three to one in each coordinate, not two to one, and `81 = 3 ^ 4`.
For a family that is not closed at the cubes of the box the potential of root 2346 does not have
the curl `G` (the control of that root).

## The field it works towards

The lower bound of the variance of the observable of the core of the free lattice field by the
field of the boundary on the core, with a constant that does not hold the side: the reference law
of the first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of root 1594) and of
the joint moment clause in the third premise of root 1594.

## The proofs

Statement 1: in one coordinate `foldZ_lowZ_pos` and `foldZ_lowZ_neg`; the image of the link
`(x, j)` shifted along another axis `i` is the image of the face shifted along `i`, or the image
of the face, as the link along `i` runs forwards or backwards (`linkBase_shift_pos`,
`linkBase_shift_neg`). Statement 3: the line is cut into three parts, below the interval, inside
it, at its upper end and above; on each the fold and the lower end are affine, so the images of
the sites and of the faces are one to one on each of the `81` products of the parts
(`Finset.sum_fiberwise`, `Finset.sum_image`). Statement 5: the potential `pot r (inBox r G)` of
root 2346, its reflection, and the cutoff between the radii `r` and `2 r` of root 2347.
-/

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (spanLength)
open Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D
open Aperanton.CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D

namespace Aperanton.ExtensionOfAClosedLatticeTwoFormFromACubeToACurlInTheDoubleCube4D

noncomputable section

/-! ## Section 1. The fold of a line onto an interval -/

/-- The fold of the line onto the interval from `-r` to `r` by the reflections at its two ends. -/
def foldZ (r : ℕ) (k : ℤ) : ℤ :=
  if k < -(r : ℤ) then -2 * (r : ℤ) - k else if k < (r : ℤ) then k else 2 * (r : ℤ) - k

/-- The lower end of the image of the link from `k` to `k + 1` under the fold. -/
def lowZ (r : ℕ) (k : ℤ) : ℤ :=
  if k < -(r : ℤ) then -2 * (r : ℤ) - k - 1 else if k < (r : ℤ) then k else 2 * (r : ℤ) - k - 1

/-- The sign of the image of the link from `k` to `k + 1` under the fold. -/
def sgnZ (r : ℕ) (k : ℤ) : ℝ := if -(r : ℤ) ≤ k ∧ k < (r : ℤ) then 1 else -1

/-- The part of the line a point lies in: below the interval, in it, or at its upper end and
    above. -/
def labZ (r : ℕ) (k : ℤ) : Fin 3 :=
  if k < -(r : ℤ) then 0 else if k < (r : ℤ) then 1 else 2

theorem sgnZ_pos {r : ℕ} {k : ℤ} (h : -(r : ℤ) ≤ k ∧ k < (r : ℤ)) : sgnZ r k = 1 := by
  unfold sgnZ
  exact ite_eq_left h

theorem sgnZ_neg {r : ℕ} {k : ℤ} (h : ¬(-(r : ℤ) ≤ k ∧ k < (r : ℤ))) : sgnZ r k = -1 := by
  unfold sgnZ
  exact ite_eq_right h

theorem sgnZ_sq (r : ℕ) (k : ℤ) : sgnZ r k ^ 2 = 1 := by
  by_cases h : -(r : ℤ) ≤ k ∧ k < (r : ℤ)
  · rw [sgnZ_pos h]
    norm_num
  · rw [sgnZ_neg h]
    norm_num

/-- A link inside the interval is carried to itself. -/
theorem foldZ_lowZ_pos {r : ℕ} {k : ℤ} (h : -(r : ℤ) ≤ k ∧ k < (r : ℤ)) :
    foldZ r k = lowZ r k ∧ foldZ r (k + 1) = lowZ r k + 1 := by
  unfold foldZ lowZ
  constructor <;> split_ifs <;> omega

/-- A link outside the interval is carried to a link run backwards. -/
theorem foldZ_lowZ_neg {r : ℕ} {k : ℤ} (h : ¬(-(r : ℤ) ≤ k ∧ k < (r : ℤ))) :
    foldZ r k = lowZ r k + 1 ∧ foldZ r (k + 1) = lowZ r k := by
  unfold foldZ lowZ
  constructor <;> split_ifs <;> omega

theorem foldZ_mem {r : ℕ} {k : ℤ} (h1 : -((2 * r : ℕ) : ℤ) ≤ k) (h2 : k ≤ ((2 * r : ℕ) : ℤ)) :
    -(r : ℤ) ≤ foldZ r k ∧ foldZ r k ≤ (r : ℤ) := by
  unfold foldZ
  split_ifs <;> omega

theorem lowZ_mem {r : ℕ} (hr : 1 ≤ r) {k : ℤ} (h1 : -((2 * r : ℕ) : ℤ) ≤ k)
    (h2 : k ≤ ((2 * r : ℕ) : ℤ)) : -(r : ℤ) ≤ lowZ r k ∧ lowZ r k < (r : ℤ) := by
  unfold lowZ
  split_ifs <;> omega

theorem foldZ_eq {r : ℕ} {k : ℤ} (h1 : -(r : ℤ) ≤ k) (h2 : k ≤ (r : ℤ)) : foldZ r k = k := by
  unfold foldZ
  split_ifs <;> omega

theorem lowZ_eq {r : ℕ} {k : ℤ} (h1 : -(r : ℤ) ≤ k) (h2 : k < (r : ℤ)) : lowZ r k = k := by
  unfold lowZ
  split_ifs <;> omega

/-- On one part of the line the fold is one to one. -/
theorem foldZ_inj {r : ℕ} {a b : ℤ} (hl : labZ r a = labZ r b) (hf : foldZ r a = foldZ r b) :
    a = b := by
  unfold labZ at hl
  unfold foldZ at hf
  split_ifs at hl hf <;> omega

theorem lowZ_inj {r : ℕ} {a b : ℤ} (hl : labZ r a = labZ r b) (hf : lowZ r a = lowZ r b) :
    a = b := by
  unfold labZ at hl
  unfold lowZ at hf
  split_ifs at hl hf <;> omega

theorem card_labels : (Fintype.card (Fin 4 → Fin 3) : ℝ) = 81 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-! ## Section 2. The reflected potential and its curl -/

/-- The base of the image of the link `(x, j)` under the fold of every coordinate. -/
def linkBase (r : ℕ) (j : Fin 4) (x : SiteZ4) : SiteZ4 :=
  fun k ↦ if k = j then lowZ r (x k) else foldZ r (x k)

/-- The base of the image of the face of the plane `(i, j)` at `x` under the fold. -/
def faceBase (r : ℕ) (i j : Fin 4) (x : SiteZ4) : SiteZ4 :=
  fun k ↦ if k = i ∨ k = j then lowZ r (x k) else foldZ r (x k)

/-- **THE REFLECTED POTENTIAL**: the potential carried back by the fold of every coordinate. -/
def reflPot (r : ℕ) (A : SiteZ4 → Fin 4 → ℝ) (x : SiteZ4) (j : Fin 4) : ℝ :=
  sgnZ r (x j) * A (linkBase r j x) j

theorem linkBase_apply (r : ℕ) (j : Fin 4) (x : SiteZ4) (k : Fin 4) :
    linkBase r j x k = if k = j then lowZ r (x k) else foldZ r (x k) := rfl

theorem faceBase_apply (r : ℕ) (i j : Fin 4) (x : SiteZ4) (k : Fin 4) :
    faceBase r i j x k = if k = i ∨ k = j then lowZ r (x k) else foldZ r (x k) := rfl

theorem faceBase_comm (r : ℕ) (i j : Fin 4) (x : SiteZ4) :
    faceBase r i j x = faceBase r j i x := by
  funext k
  rw [faceBase_apply, faceBase_apply]
  by_cases h : k = i ∨ k = j
  · rw [ite_eq_left h, ite_eq_left (Or.symm h : k = j ∨ k = i)]
  · rw [ite_eq_right h, ite_eq_right (fun h' : k = j ∨ k = i ↦ h (Or.symm h'))]

theorem linkBase_shift_pos {r : ℕ} {i j : Fin 4} (hij : i ≠ j) {x : SiteZ4}
    (h : -(r : ℤ) ≤ x i ∧ x i < (r : ℤ)) :
    linkBase r j x = faceBase r i j x ∧
      linkBase r j (shiftZ4 x i) = shiftZ4 (faceBase r i j x) i := by
  obtain ⟨h1, h2⟩ := foldZ_lowZ_pos h
  constructor
  · funext k
    rw [linkBase_apply, faceBase_apply]
    by_cases hkj : k = j
    · rw [ite_eq_left hkj, ite_eq_left (Or.inr hkj : k = i ∨ k = j)]
    · by_cases hki : k = i
      · rw [ite_eq_right hkj, ite_eq_left (Or.inl hki : k = i ∨ k = j), hki, h1]
      · rw [ite_eq_right hkj, ite_eq_right (not_or.mpr ⟨hki, hkj⟩ : ¬(k = i ∨ k = j))]
  · funext k
    rw [shift_apply, linkBase_apply, faceBase_apply]
    by_cases hkj : k = j
    · have hki : k ≠ i := fun e ↦ hij (e.symm.trans hkj)
      rw [ite_eq_left hkj, ite_eq_left (Or.inr hkj : k = i ∨ k = j), ite_eq_right hki, add_zero,
        shift_ne x hki]
    · by_cases hki : k = i
      · rw [ite_eq_right hkj, ite_eq_left (Or.inl hki : k = i ∨ k = j), ite_eq_left hki, hki,
          shift_same, h2]
      · rw [ite_eq_right hkj, ite_eq_right (not_or.mpr ⟨hki, hkj⟩ : ¬(k = i ∨ k = j)),
          ite_eq_right hki, add_zero, shift_ne x hki]

theorem linkBase_shift_neg {r : ℕ} {i j : Fin 4} (hij : i ≠ j) {x : SiteZ4}
    (h : ¬(-(r : ℤ) ≤ x i ∧ x i < (r : ℤ))) :
    linkBase r j x = shiftZ4 (faceBase r i j x) i ∧
      linkBase r j (shiftZ4 x i) = faceBase r i j x := by
  obtain ⟨h1, h2⟩ := foldZ_lowZ_neg h
  constructor
  · funext k
    rw [shift_apply, linkBase_apply, faceBase_apply]
    by_cases hkj : k = j
    · have hki : k ≠ i := fun e ↦ hij (e.symm.trans hkj)
      rw [ite_eq_left hkj, ite_eq_left (Or.inr hkj : k = i ∨ k = j), ite_eq_right hki, add_zero]
    · by_cases hki : k = i
      · rw [ite_eq_right hkj, ite_eq_left (Or.inl hki : k = i ∨ k = j), ite_eq_left hki, hki, h1]
      · rw [ite_eq_right hkj, ite_eq_right (not_or.mpr ⟨hki, hkj⟩ : ¬(k = i ∨ k = j)),
          ite_eq_right hki, add_zero]
  · funext k
    rw [linkBase_apply, faceBase_apply]
    by_cases hkj : k = j
    · have hki : k ≠ i := fun e ↦ hij (e.symm.trans hkj)
      rw [ite_eq_left hkj, ite_eq_left (Or.inr hkj : k = i ∨ k = j), shift_ne x hki]
    · by_cases hki : k = i
      · rw [ite_eq_right hkj, ite_eq_left (Or.inl hki : k = i ∨ k = j), hki, shift_same, h2]
      · rw [ite_eq_right hkj, ite_eq_right (not_or.mpr ⟨hki, hkj⟩ : ¬(k = i ∨ k = j)),
          shift_ne x hki]

/-- The difference of the reflected potential along an axis across its own. -/
theorem fwdDiff_reflPot {r : ℕ} (A : SiteZ4 → Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j)
    (x : SiteZ4) :
    fwdDiffZ4 i (fun y ↦ reflPot r A y j) x =
      sgnZ r (x i) * sgnZ r (x j) * fwdDiffZ4 i (fun y ↦ A y j) (faceBase r i j x) := by
  have hj : shiftZ4 x i j = x j := shift_ne x hij.symm
  simp only [fwdDiffZ4, reflPot]
  rw [hj]
  by_cases h : -(r : ℤ) ≤ x i ∧ x i < (r : ℤ)
  · obtain ⟨e1, e2⟩ := linkBase_shift_pos (j := j) hij h
    rw [e1, e2, sgnZ_pos h]
    ring
  · obtain ⟨e1, e2⟩ := linkBase_shift_neg (j := j) hij h
    rw [e1, e2, sgnZ_neg h]
    ring

/-- **THE CURL OF THE REFLECTED POTENTIAL** is the curl of the potential at the image of the face,
    with the signs of the two links. -/
theorem fieldStrength_reflPot {r : ℕ} (A : SiteZ4 → Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j)
    (x : SiteZ4) :
    fieldStrengthZ4 (reflPot r A) i j x =
      sgnZ r (x i) * sgnZ r (x j) * fieldStrengthZ4 A i j (faceBase r i j x) := by
  unfold fieldStrengthZ4
  rw [fwdDiff_reflPot A hij x, fwdDiff_reflPot A hij.symm x, faceBase_comm r j i x]
  ring

theorem linkBase_eq {r : ℕ} {j : Fin 4} {x : SiteZ4} (hx : x ∈ boxZ4 r) (hj : x j < (r : ℤ)) :
    linkBase r j x = x := by
  funext k
  have hk := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k)
  rw [linkBase_apply]
  by_cases h : k = j
  · rw [ite_eq_left h]
    exact lowZ_eq hk.1 (by rw [h]; exact hj)
  · rw [ite_eq_right h]
    exact foldZ_eq hk.1 hk.2

theorem faceBase_eq {r : ℕ} {i j : Fin 4} {x : SiteZ4} (hx : x ∈ boxZ4 r) (hi : x i < (r : ℤ))
    (hj : x j < (r : ℤ)) : faceBase r i j x = x := by
  funext k
  have hk := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k)
  rw [faceBase_apply]
  by_cases h : k = i ∨ k = j
  · rw [ite_eq_left h]
    refine lowZ_eq hk.1 ?_
    rcases h with h | h
    · rw [h]
      exact hi
    · rw [h]
      exact hj
  · rw [ite_eq_right h]
    exact foldZ_eq hk.1 hk.2

/-- On the links of the box the reflected potential is the potential. -/
theorem reflPot_eq {r : ℕ} (A : SiteZ4 → Fin 4 → ℝ) {j : Fin 4} {x : SiteZ4} (hx : x ∈ boxZ4 r)
    (hj : x j < (r : ℤ)) : reflPot r A x j = A x j := by
  have hk := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) j)
  rw [reflPot, linkBase_eq hx hj, sgnZ_pos ⟨hk.1, hj⟩, one_mul]

/-- On the faces of the box the curl of the reflected potential is the curl of the potential. -/
theorem fieldStrength_reflPot_eq {r : ℕ} (A : SiteZ4 → Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j)
    {x : SiteZ4} (hx : x ∈ boxZ4 r) (hi : x i < (r : ℤ)) (hj : x j < (r : ℤ)) :
    fieldStrengthZ4 (reflPot r A) i j x = fieldStrengthZ4 A i j x := by
  have hki := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) i)
  have hkj := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) j)
  rw [fieldStrength_reflPot A hij x, faceBase_eq hx hi hj, sgnZ_pos ⟨hki.1, hi⟩,
    sgnZ_pos ⟨hkj.1, hj⟩, one_mul, one_mul]

/-! ## Section 3. The sums over the double box -/

/-- A sum over the values of a map that is one to one on each of finitely many parts is at most
    the number of the parts times the sum over the target. -/
theorem sum_comp_le_card_mul {α β κ : Type*} [Fintype κ]
    (s : Finset α) (t : Finset β) (g : α → β) (σ : α → κ) {u : β → ℝ} (hu : ∀ y, 0 ≤ u y)
    (hmap : ∀ x ∈ s, g x ∈ t)
    (hinj : ∀ x ∈ s, ∀ x' ∈ s, σ x = σ x' → g x = g x' → x = x') :
    ∑ x ∈ s, u (g x) ≤ (Fintype.card κ : ℝ) * ∑ y ∈ t, u y := by
  classical
  have h : ∀ c : κ, ∑ x ∈ s with σ x = c, u (g x) ≤ ∑ y ∈ t, u y := by
    intro c
    have hinj' : Set.InjOn g ((s.filter fun x ↦ σ x = c : Finset α) : Set α) := by
      intro x hx x' hx' hxx
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hx')
      exact hinj x h1.1 x' h2.1 (h1.2.trans h2.2.symm) hxx
    rw [← Finset.sum_image (f := u) hinj']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ hu y
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hmap x (Finset.mem_filter.mp hx).1
  calc ∑ x ∈ s, u (g x) = ∑ c : κ, ∑ x ∈ s with σ x = c, u (g x) :=
        (Finset.sum_fiberwise s σ fun x ↦ u (g x)).symm
    _ ≤ ∑ _c : κ, ∑ y ∈ t, u y := Finset.sum_le_sum fun c _ ↦ h c
    _ = (Fintype.card κ : ℝ) * ∑ y ∈ t, u y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem linkBase_mem {r : ℕ} (hr : 1 ≤ r) (j : Fin 4) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * r)) :
    linkBase r j x ∈ boxZ4 r := by
  have hb : ∀ k, -((2 * r : ℕ) : ℤ) ≤ x k ∧ x k ≤ ((2 * r : ℕ) : ℤ) := fun k ↦
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k)
  rw [boxZ4, Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc, linkBase_apply]
  by_cases h : k = j
  · rw [ite_eq_left h]
    have h1 := lowZ_mem hr (hb k).1 (hb k).2
    exact ⟨h1.1, h1.2.le⟩
  · rw [ite_eq_right h]
    exact foldZ_mem (hb k).1 (hb k).2

theorem faceBase_mem {r : ℕ} (hr : 1 ≤ r) (i j : Fin 4) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * r)) :
    faceBase r i j x ∈ boxZ4 r ∧ faceBase r i j x i < (r : ℤ) ∧ faceBase r i j x j < (r : ℤ) := by
  have hb : ∀ k, -((2 * r : ℕ) : ℤ) ≤ x k ∧ x k ≤ ((2 * r : ℕ) : ℤ) := fun k ↦
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k)
  refine ⟨?_, ?_, ?_⟩
  · rw [boxZ4, Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_Icc, faceBase_apply]
    by_cases h : k = i ∨ k = j
    · rw [ite_eq_left h]
      have h1 := lowZ_mem hr (hb k).1 (hb k).2
      exact ⟨h1.1, h1.2.le⟩
    · rw [ite_eq_right h]
      exact foldZ_mem (hb k).1 (hb k).2
  · rw [faceBase_apply, ite_eq_left (Or.inl rfl : i = i ∨ i = j)]
    exact (lowZ_mem hr (hb i).1 (hb i).2).2
  · rw [faceBase_apply, ite_eq_left (Or.inr rfl : j = i ∨ j = j)]
    exact (lowZ_mem hr (hb j).1 (hb j).2).2

theorem linkBase_inj {r : ℕ} (j : Fin 4) {x x' : SiteZ4}
    (hl : (fun k ↦ labZ r (x k)) = fun k ↦ labZ r (x' k))
    (hg : linkBase r j x = linkBase r j x') : x = x' := by
  funext k
  have h1 : labZ r (x k) = labZ r (x' k) := congrFun hl k
  have h2 := congrFun hg k
  rw [linkBase_apply, linkBase_apply] at h2
  by_cases h : k = j
  · rw [ite_eq_left h, ite_eq_left h] at h2
    exact lowZ_inj h1 h2
  · rw [ite_eq_right h, ite_eq_right h] at h2
    exact foldZ_inj h1 h2

theorem faceBase_inj {r : ℕ} (i j : Fin 4) {x x' : SiteZ4}
    (hl : (fun k ↦ labZ r (x k)) = fun k ↦ labZ r (x' k))
    (hg : faceBase r i j x = faceBase r i j x') : x = x' := by
  funext k
  have h1 : labZ r (x k) = labZ r (x' k) := congrFun hl k
  have h2 := congrFun hg k
  rw [faceBase_apply, faceBase_apply] at h2
  by_cases h : k = i ∨ k = j
  · rw [ite_eq_left h, ite_eq_left h] at h2
    exact lowZ_inj h1 h2
  · rw [ite_eq_right h, ite_eq_right h] at h2
    exact foldZ_inj h1 h2

/-- The sum of the squares of the reflected potential over the double box. -/
theorem sum_sq_reflPot_le {r : ℕ} (hr : 1 ≤ r) (A : SiteZ4 → Fin 4 → ℝ) :
    ∑ x ∈ boxZ4 (2 * r), ∑ j, reflPot r A x j ^ 2 ≤ 81 * ∑ y ∈ boxZ4 r, ∑ j, A y j ^ 2 := by
  rw [Finset.sum_comm (s := boxZ4 (2 * r)), Finset.sum_comm (s := boxZ4 r), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h : ∑ x ∈ boxZ4 (2 * r), A (linkBase r j x) j ^ 2 ≤
      (Fintype.card (Fin 4 → Fin 3) : ℝ) * ∑ y ∈ boxZ4 r, A y j ^ 2 :=
    sum_comp_le_card_mul (boxZ4 (2 * r)) (boxZ4 r) (linkBase r j)
      (fun x k ↦ labZ r (x k)) (u := fun y ↦ A y j ^ 2) (fun y ↦ sq_nonneg _)
      (fun x hx ↦ linkBase_mem hr j hx) (fun x _ x' _ hl hg ↦ linkBase_inj j hl hg)
  rw [card_labels] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
  rw [reflPot, mul_pow, sgnZ_sq, one_mul]

/-- The sum of the squares of one component of the curl of the reflected potential over the double
    box is at most `81` times that of the curl of the potential over the faces of the box. -/
theorem sum_sq_curl_reflPot_le {r : ℕ} (hr : 1 ≤ r) (A : SiteZ4 → Fin 4 → ℝ) {i j : Fin 4}
    (hij : i ≠ j) :
    ∑ x ∈ boxZ4 (2 * r), fieldStrengthZ4 (reflPot r A) i j x ^ 2 ≤
      81 * ∑ y ∈ boxZ4 r,
        (if y i < (r : ℤ) ∧ y j < (r : ℤ) then fieldStrengthZ4 A i j y ^ 2 else 0) := by
  have h : ∑ x ∈ boxZ4 (2 * r), fieldStrengthZ4 A i j (faceBase r i j x) ^ 2 ≤
      (Fintype.card (Fin 4 → Fin 3) : ℝ) *
        ∑ y ∈ (boxZ4 r).filter (fun y ↦ y i < (r : ℤ) ∧ y j < (r : ℤ)),
          fieldStrengthZ4 A i j y ^ 2 :=
    sum_comp_le_card_mul (boxZ4 (2 * r))
      ((boxZ4 r).filter fun y ↦ y i < (r : ℤ) ∧ y j < (r : ℤ))
      (faceBase r i j) (fun x k ↦ labZ r (x k)) (u := fun y ↦ fieldStrengthZ4 A i j y ^ 2)
      (fun y ↦ sq_nonneg _)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨(faceBase_mem hr i j hx).1, (faceBase_mem hr i j hx).2⟩)
      (fun x _ x' _ hl hg ↦ faceBase_inj i j hl hg)
  rw [card_labels, Finset.sum_filter] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
  rw [fieldStrength_reflPot A hij x, mul_pow, mul_pow, sgnZ_sq, sgnZ_sq, one_mul, one_mul]

/-! ## Section 4. The extension -/

/-- The family `G` on the faces with all corners in the box of the radius `r`, and zero on the
    other faces. -/
def inBox (r : ℕ) (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) (i j : Fin 4) (x : SiteZ4) : ℝ :=
  if x ∈ boxZ4 r ∧ x i < (r : ℤ) ∧ x j < (r : ℤ) then G i j x else 0

theorem inBox_eq {r : ℕ} (G : Fin 4 → Fin 4 → SiteZ4 → ℝ) (i j : Fin 4) {x : SiteZ4}
    (hx : x ∈ boxZ4 r) (hi : x i < (r : ℤ)) (hj : x j < (r : ℤ)) :
    inBox r G i j x = G i j x := by
  unfold inBox
  exact ite_eq_left ⟨hx, hi, hj⟩

theorem inBox_skew {r : ℕ} {G : Fin 4 → Fin 4 → SiteZ4 → ℝ}
    (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y) (i j : Fin 4) (y : SiteZ4) :
    inBox r G j i y = -inBox r G i j y := by
  unfold inBox
  by_cases h : y ∈ boxZ4 r ∧ y i < (r : ℤ) ∧ y j < (r : ℤ)
  · rw [ite_eq_left h,
      ite_eq_left (⟨h.1, h.2.2, h.2.1⟩ : y ∈ boxZ4 r ∧ y j < (r : ℤ) ∧ y i < (r : ℤ)), hsk]
  · rw [ite_eq_right h, ite_eq_right
      (fun h' : y ∈ boxZ4 r ∧ y j < (r : ℤ) ∧ y i < (r : ℤ) ↦ h ⟨h'.1, h'.2.2, h'.2.1⟩),
      neg_zero]

/-- The defect of a skew family is zero where two of the three axes agree. -/
theorem bianchi_of_skew_of_eq {F : Fin 4 → Fin 4 → SiteZ4 → ℝ}
    (hsk : ∀ (i j : Fin 4) (y : SiteZ4), F j i y = -F i j y) {k i j : Fin 4}
    (h : k = i ∨ i = j ∨ k = j) (y : SiteZ4) : bianchiDefectZ4 F k i j y = 0 := by
  have hd : ∀ (a : Fin 4) (z : SiteZ4), F a a z = 0 := fun a z ↦ by linarith [hsk a a z]
  rcases h with rfl | rfl | rfl
  · unfold bianchiDefectZ4 fwdDiffZ4
    linarith [hsk k j (shiftZ4 y k), hsk k j y, hd k (shiftZ4 y j), hd k y]
  · unfold bianchiDefectZ4 fwdDiffZ4
    linarith [hsk i k (shiftZ4 y i), hsk i k y, hd i (shiftZ4 y k), hd i y]
  · unfold bianchiDefectZ4 fwdDiffZ4
    linarith [hsk i k (shiftZ4 y k), hsk i k y, hd k (shiftZ4 y i), hd k y]

/-- The family cut to the faces of the box is closed at the cubes of the box. -/
theorem inBox_closed {r : ℕ} {G : Fin 4 → Fin 4 → SiteZ4 → ℝ}
    (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < (r : ℤ) → y i < (r : ℤ) →
      y j < (r : ℤ) → bianchiDefectZ4 G k i j y = 0)
    (k i j : Fin 4) (y : SiteZ4) (hy : y ∈ boxZ4 r) (hk : y k < (r : ℤ)) (hi : y i < (r : ℤ))
    (hj : y j < (r : ℤ)) : bianchiDefectZ4 (inBox r G) k i j y = 0 := by
  by_cases h : k = i ∨ i = j ∨ k = j
  · exact bianchi_of_skew_of_eq (inBox_skew hsk) h y
  · rw [not_or, not_or] at h
    obtain ⟨hki, hij, hkj⟩ := h
    have e := hcl k i j y hy hk hi hj
    unfold bianchiDefectZ4 fwdDiffZ4 at e ⊢
    rw [inBox_eq G i j (shift_mem_box hy hk) (by rw [shift_ne y (Ne.symm hki)]; exact hi)
        (by rw [shift_ne y (Ne.symm hkj)]; exact hj),
      inBox_eq G i j hy hi hj,
      inBox_eq G j k (shift_mem_box hy hi) (by rw [shift_ne y (Ne.symm hij)]; exact hj)
        (by rw [shift_ne y hki]; exact hk),
      inBox_eq G j k hy hj hk,
      inBox_eq G k i (shift_mem_box hy hj) (by rw [shift_ne y hkj]; exact hk)
        (by rw [shift_ne y hij]; exact hi),
      inBox_eq G k i hy hk hi]
    exact e

/-- **THE EXTENSION OF A CLOSED FORM FROM A CUBE.** For `1 ≤ r` and a skew family `G` whose defect
    is zero at the cubes of the box of the radius `r`, there is a link function that is zero from
    the distance `2 r` on, has the curl `G` at the faces with all corners in the box, and whose
    curl has a sum of squares over the box of the radius `2 r` at most `315171` times the sum of
    the squares of `G` over the faces of the box of the radius `r`. No power of `r` enters. -/
theorem exists_extension {r : ℕ} (hr : 1 ≤ r) {G : Fin 4 → Fin 4 → SiteZ4 → ℝ}
    (hsk : ∀ (i j : Fin 4) (y : SiteZ4), G j i y = -G i j y)
    (hcl : ∀ (k i j : Fin 4) (y : SiteZ4), y ∈ boxZ4 r → y k < (r : ℤ) → y i < (r : ℤ) →
      y j < (r : ℤ) → bianchiDefectZ4 G k i j y = 0) :
    ∃ a : SiteZ4 → Fin 4 → ℝ,
      (∀ x, 2 * r ≤ infNormZ4 x → ∀ j, a x j = 0) ∧
      (∀ x ∈ boxZ4 r, ∀ i j : Fin 4, i < j → x i < (r : ℤ) → x j < (r : ℤ) →
        fieldStrengthZ4 a i j x = G i j x) ∧
      ∑ x ∈ boxZ4 (2 * r), ∑ p : Plane, fieldStrengthZ4 a p.1.1 p.1.2 x ^ 2 ≤
        315171 * ∑ x ∈ boxZ4 r, ∑ p : Plane,
          (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then G p.1.1 p.1.2 x ^ 2 else 0) := by
  have hrs : r < 2 * r := by omega
  obtain ⟨A, hA⟩ : ∃ A : SiteZ4 → Fin 4 → ℝ, A = pot r (inBox r G) := ⟨_, rfl⟩
  have hcurlA : ∀ x ∈ boxZ4 r, ∀ i j : Fin 4, i < j → x i < (r : ℤ) → x j < (r : ℤ) →
      fieldStrengthZ4 A i j x = G i j x := by
    intro x hx i j hij hi hj
    rw [hA, fieldStrength_pot (inBox_skew hsk) (inBox_closed hsk hcl) hx i j hij hi hj,
      inBox_eq G i j hx hi hj]
  refine ⟨cutPot r (2 * r) (reflPot r A), fun x hx j ↦ cutPot_eq_zero hrs _ hx j, ?_, ?_⟩
  · intro x hx i j hij hi hj
    have hxi : infNormZ4 (shiftZ4 x i) ≤ r := (mem_boxZ4_iff r _).mp (shift_mem_box hx hi)
    have hxj : infNormZ4 (shiftZ4 x j) ≤ r := (mem_boxZ4_iff r _).mp (shift_mem_box hx hj)
    rw [fieldStrength_cutPot_eq hrs _ i j ((mem_boxZ4_iff r x).mp hx) hxi hxj,
      fieldStrength_reflPot_eq A (ne_of_lt hij) hx hi hj]
    exact hcurlA x hx i j hij hi hj
  · have h1 : ∑ x ∈ boxZ4 (2 * r), ∑ p : Plane,
          fieldStrengthZ4 (cutPot r (2 * r) (reflPot r A)) p.1.1 p.1.2 x ^ 2 ≤
        3 * ∑ x ∈ boxZ4 (2 * r), ∑ p : Plane, fieldStrengthZ4 (reflPot r A) p.1.1 p.1.2 x ^ 2 +
          36 / (((2 * r : ℕ) : ℝ) - r) ^ 2 * ∑ y ∈ boxZ4 (2 * r), ∑ k, reflPot r A y k ^ 2 :=
      sum_sq_curl_cutPot_le hrs (reflPot r A) (fun i j x ↦ fieldStrengthZ4 (reflPot r A) i j x)
        (fun x _ i j _ _ ↦ rfl)
    have h2 : ∑ x ∈ boxZ4 (2 * r), ∑ p : Plane, fieldStrengthZ4 (reflPot r A) p.1.1 p.1.2 x ^ 2 ≤
        81 * ∑ x ∈ boxZ4 r, ∑ p : Plane,
          (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then G p.1.1 p.1.2 x ^ 2 else 0) := by
      rw [Finset.sum_comm (s := boxZ4 (2 * r)), Finset.sum_comm (s := boxZ4 r), Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      refine (sum_sq_curl_reflPot_le hr A (ne_of_lt p.2)).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      by_cases h : y p.1.1 < (r : ℤ) ∧ y p.1.2 < (r : ℤ)
      · rw [ite_eq_left h, ite_eq_left h, hcurlA y hy p.1.1 p.1.2 p.2 h.1 h.2]
      · rw [ite_eq_right h, ite_eq_right h]
    have h3 := sum_sq_reflPot_le hr A
    have h4 := sum_sq_pot_le r (inBox r G)
    rw [← hA] at h4
    have h5 : ∑ x ∈ boxZ4 r, ∑ p : Plane, inBox r G p.1.1 p.1.2 x ^ 2 =
        ∑ x ∈ boxZ4 r, ∑ p : Plane,
          (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then G p.1.1 p.1.2 x ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      unfold inBox
      by_cases h : x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ)
      · rw [ite_eq_left h, ite_eq_left
          (⟨hx, h.1, h.2⟩ : x ∈ boxZ4 r ∧ x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ))]
      · rw [ite_eq_right h, ite_eq_right
          (fun h' : x ∈ boxZ4 r ∧ x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) ↦ h h'.2)]
        norm_num
    have hN0 : 0 ≤ ∑ x ∈ boxZ4 r, ∑ p : Plane,
        (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then G p.1.1 p.1.2 x ^ 2 else 0) :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    rw [h5] at h4
    obtain ⟨N, hN⟩ : ∃ N : ℝ, ∑ x ∈ boxZ4 r, ∑ p : Plane,
        (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then G p.1.1 p.1.2 x ^ 2 else 0) = N :=
      ⟨_, rfl⟩
    rw [hN] at h2 h4 hN0 ⊢
    have hrr : (((2 * r : ℕ) : ℝ) - r) = r := by
      push_cast
      ring
    have h1r : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have hsp : spanLength r ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by
      unfold spanLength
      nlinarith [mul_nonneg (sub_nonneg.mpr h1r) (by linarith : (0 : ℝ) ≤ 5 * (r : ℝ) + 1)]
    rw [hrr] at h1
    have hS3 : ∑ y ∈ boxZ4 r, ∑ k, A y k ^ 2 ≤ 12 * (9 * (r : ℝ) ^ 2) * N :=
      h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp (by norm_num)) hN0)
    have hS2 : ∑ y ∈ boxZ4 (2 * r), ∑ k, reflPot r A y k ^ 2 ≤
        81 * (12 * (9 * (r : ℝ) ^ 2) * N) :=
      h3.trans (mul_le_mul_of_nonneg_left hS3 (by norm_num))
    have h6 : 36 / (r : ℝ) ^ 2 * ∑ y ∈ boxZ4 (2 * r), ∑ k, reflPot r A y k ^ 2 ≤ 314928 * N := by
      calc 36 / (r : ℝ) ^ 2 * ∑ y ∈ boxZ4 (2 * r), ∑ k, reflPot r A y k ^ 2
          ≤ 36 / (r : ℝ) ^ 2 * (81 * (12 * (9 * (r : ℝ) ^ 2) * N)) :=
            mul_le_mul_of_nonneg_left hS2 (by positivity)
        _ = 314928 * N := by
            field_simp
            ring
    linarith

end

end Aperanton.ExtensionOfAClosedLatticeTwoFormFromACubeToACurlInTheDoubleCube4D
