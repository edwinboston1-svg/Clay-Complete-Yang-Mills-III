/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CeilingsOfTheEntriesOfThePairsWithACycleOfTheLengthEight4D

/-!
# The sum over the pairs of a cycle of the length eight and a cycle of the lengths four and six

## What it binds
`pairX`, `bOX`, `bXO`, `m2O`, `tN8` of the ceilings with a cycle of the length eight; `descsO`,
`shapesO`, `shapeCodesO`, `shapeOf`, `valid_of_mem_descsO` of the cycles of the length eight;
`lsum`, `sumAcc`, `shiftD`, `rep`, `Valid`, `ofShapes_shift_perm`, `sHit_shiftD`, `kOff_shiftD`
of the sum over the pairs of the lengths four and six (root 2053); `descs`, `descsP`, `descsL`,
`descsH`, `shapesP`, `shapesH`, `sites64`, `maskD`, `codesD`, `tcodesD` of the cycles of the
lengths four and six; `maskOf`, `testBit_maskOf` of the walks by moves; `wSel`, `omSel`, `m2N`,
`isP`, `sHit`, `kOff` of the ceilings of the pairs of the lengths four and six.

## The statement it supplies
The sum of the ceilings `pairX d x` over the `39360 × 2800` pairs of a cycle `d` of the length
eight and a member `x` of the lengths four and six:

    ∑_{d ∈ descsO} ∑_{x ∈ descs} pairX d x  =  7839952444065563266698538905934565215232

(`cross_eq`); over `10⁴⁴` it is `7.83995… · 10⁻⁵`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: this is the block of a cycle of the length eight and a cycle
of the lengths four and six in the sum over the pairs of the index set in
`centred_le_of_expansion_posType` (root 2026).

## What it proves
* `pairX_shiftD`: the ceiling of a pair does not change when both descriptors are shifted;
  `GO_shift`: the sum of the ceilings of the cycles of the length eight with one descriptor does
  not change when the descriptor is shifted.
* `cross_shape`: the sum over the pairs is the sum over the 615 shapes of the length eight of
  `crossS`: 64 times the sum over the 43 shapes of the squares and the cycles of the length six
  at the origin, plus 16 times the sum over the three lines at the origin, each of the sum `ZZ`
  over the 64 shifts of the cycle of the length eight.
* `pairX_far`: when no free link of the first descriptor is a link of the second and no link
  that the peeling of the second reads is a link of the first (`farB`, two conjunctions of
  masks), the ceiling is `mainX`, a function of the numbers of the free links and the lengths.
* `ck_0` to `ck_122`: the kernel evaluates `crossS` at the 615 shapes, five in each: at each
  shift it tests `farB` and evaluates `pairX` only when the test fails.

## From which hypotheses
None: the statements are on natural numbers.

## The domain of the theorems
The slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

namespace Aperanton.CrossSumEight4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.PairSumFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.PairCeilingsEight4D

noncomputable section

/-! ## Section 1. Sums over short lists, and sums of a function that the shifts do not change -/

theorem lsum_single {α : Type} (f : α → ℕ) (a : α) : lsum f [a] = f a := by
  have h : lsum f [a] = [a].length * f a :=
    lsum_const fun b hb ↦ by rw [List.mem_singleton.mp hb]
  rw [h, List.length_singleton, Nat.one_mul]

/-- The shapes of the three lines around the torus. -/
def lineShapes : List (List ℕ × List ℕ) :=
  [([0, 0, 0, 0], [0, 1, 2, 3]), ([2, 2, 2, 2], [0, 1, 2, 3]), ([4, 4, 4, 4], [0, 1, 2, 3])]

theorem lsum_lineShapes (f : List ℕ × List ℕ → ℕ) :
    lsum f lineShapes = f ([0, 0, 0, 0], [0, 1, 2, 3]) +
      (f ([2, 2, 2, 2], [0, 1, 2, 3]) + f ([4, 4, 4, 4], [0, 1, 2, 3])) := by
  have e : lineShapes = [([0, 0, 0, 0], [0, 1, 2, 3])] ++
      ([([2, 2, 2, 2], [0, 1, 2, 3])] ++ [([4, 4, 4, 4], [0, 1, 2, 3])]) := rfl
  rw [e, lsum_append, lsum_append, lsum_single, lsum_single, lsum_single]

/-- **The sum of a function that the shifts do not change over the descriptors of a list of
shapes at the 64 sites** is `64` times the sum over the shapes at the origin. -/
theorem lsum_inv_ofShapes {Γ : Desc → ℕ}
    (hΓ : ∀ (y : ℕ × ℕ × ℕ) {r : Desc}, Valid r → Γ (shiftD y r) = Γ r)
    {shp : List (List ℕ × List ℕ)} (hv : ∀ s ∈ shp, Valid (rep s)) :
    lsum Γ (ofShapes shp) = 64 * lsum (fun s ↦ Γ (rep s)) shp := by
  have h1 : lsum Γ (ofShapes shp) = lsum (fun s ↦ lsum Γ (sites64.map fun c : ℕ × ℕ × ℕ ↦
      (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc))) shp := by
    unfold ofShapes
    exact lsum_flatMap Γ _ shp
  rw [h1, ← lsum_mul_left]
  refine lsum_congr fun s hs ↦ ?_
  have h2 : lsum Γ (sites64.map fun c : ℕ × ℕ × ℕ ↦
      (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc)) = sites64.length * Γ (rep s) := by
    rw [lsum_map]
    refine lsum_const fun c hc ↦ ?_
    obtain ⟨a0, a1, a2⟩ := mem_sites64.mp hc
    rw [← shiftD_zero_coords c a0 a1 a2 s]
    exact hΓ c (hv s hs)
  rw [length_sites64] at h2
  exact h2

/-- The sum of a function that the shifts do not change over a list of shifts of one
descriptor in range. -/
theorem lsum_inv_of_shifts {Γ : Desc → ℕ}
    (hΓ : ∀ (y : ℕ × ℕ × ℕ) {r : Desc}, Valid r → Γ (shiftD y r) = Γ r)
    {l : List Desc} {r : Desc} {n : ℕ} (hv : Valid r)
    (hn : l.length = n) (h : ∀ d ∈ l, ∃ y : ℕ × ℕ × ℕ, d = shiftD y r) :
    lsum Γ l = n * Γ r := by
  rw [← hn]
  exact lsum_const fun d hd ↦ by
    obtain ⟨y, rfl⟩ := h d hd
    exact hΓ y hv

/-- **The sum of a function that the shifts do not change over the 48 lines** is `16` times
the sum over the three lines at the origin. -/
theorem lsum_inv_descsL {Γ : Desc → ℕ}
    (hΓ : ∀ (y : ℕ × ℕ × ℕ) {r : Desc}, Valid r → Γ (shiftD y r) = Γ r) :
    lsum Γ descsL = 16 * lsum (fun σ ↦ Γ (rep σ)) lineShapes := by
  have v0 : Valid (rep ([0, 0, 0, 0], [0, 1, 2, 3])) := by
    unfold Valid
    decide +kernel
  have v1 : Valid (rep ([2, 2, 2, 2], [0, 1, 2, 3])) := by
    unfold Valid
    decide +kernel
  have v2 : Valid (rep ([4, 4, 4, 4], [0, 1, 2, 3])) := by
    unfold Valid
    decide +kernel
  have b0 : lsum Γ ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨0, u, v, [0, 0, 0, 0], [0, 1, 2, 3]⟩ : Desc)) =
      16 * Γ (rep ([0, 0, 0, 0], [0, 1, 2, 3])) := by
    refine lsum_inv_of_shifts hΓ v0 (by decide +kernel) ?_
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u < 4, ∃ v < 4,
        (⟨0, u, v, [0, 0, 0, 0], [0, 1, 2, 3]⟩ : Desc) = d := by
      simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hd
    exact ⟨(0, u, v),
      (shiftD_zero_coords (0, u, v) (by norm_num) hu hv ([0, 0, 0, 0], [0, 1, 2, 3])).symm⟩
  have b1 : lsum Γ ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨u, 0, v, [2, 2, 2, 2], [0, 1, 2, 3]⟩ : Desc)) =
      16 * Γ (rep ([2, 2, 2, 2], [0, 1, 2, 3])) := by
    refine lsum_inv_of_shifts hΓ v1 (by decide +kernel) ?_
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u < 4, ∃ v < 4,
        (⟨u, 0, v, [2, 2, 2, 2], [0, 1, 2, 3]⟩ : Desc) = d := by
      simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hd
    exact ⟨(u, 0, v),
      (shiftD_zero_coords (u, 0, v) hu (by norm_num) hv ([2, 2, 2, 2], [0, 1, 2, 3])).symm⟩
  have b2 : lsum Γ ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨u, v, 0, [4, 4, 4, 4], [0, 1, 2, 3]⟩ : Desc)) =
      16 * Γ (rep ([4, 4, 4, 4], [0, 1, 2, 3])) := by
    refine lsum_inv_of_shifts hΓ v2 (by decide +kernel) ?_
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u < 4, ∃ v < 4,
        (⟨u, v, 0, [4, 4, 4, 4], [0, 1, 2, 3]⟩ : Desc) = d := by
      simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hd
    exact ⟨(u, v, 0),
      (shiftD_zero_coords (u, v, 0) hu hv (by norm_num) ([4, 4, 4, 4], [0, 1, 2, 3])).symm⟩
  unfold descsL
  rw [lsum_append, lsum_append, b0, b1, b2, lsum_lineShapes]
  omega

/-! ## Section 2. The ceiling of a pair under a shift of both descriptors -/

/-- **The ceiling of a cycle of the length eight and a member does not change when both are
shifted.** -/
theorem pairX_shiftD (y : ℕ × ℕ × ℕ) {d x : Desc} (hd : Valid d) (hx : Valid x) :
    pairX (shiftD y d) (shiftD y x) = pairX d x := by
  unfold pairX bOX bXO
  rw [kOff_shiftD y hd hx, sHit_shiftD y hx hd, kOff_shiftD y hx hd]
  rfl

/-- The cycles of the length eight shifted are the same list in another order. -/
theorem descsO_shift_perm (y : ℕ × ℕ × ℕ) : (descsO.map (shiftD y)).Perm descsO :=
  ofShapes_shift_perm y shapesO

/-- The sum of the ceilings of the cycles of the length eight with one descriptor. -/
def GO (x : Desc) : ℕ := lsum (fun d ↦ pairX d x) descsO

theorem GO_def (x : Desc) : GO x = lsum (fun d ↦ pairX d x) descsO := rfl

/-- The sum over the 64 shifts of a descriptor of its ceilings with another descriptor. -/
def ZZ (r x : Desc) : ℕ := lsum (fun z ↦ pairX (shiftD z r) x) sites64

theorem ZZ_def (r x : Desc) : ZZ r x = lsum (fun z ↦ pairX (shiftD z r) x) sites64 := rfl

-- the two sums are read through `GO_def` and `ZZ_def` from here on
attribute [irreducible] GO ZZ

/-- **The sum `GO` does not change when its descriptor is shifted.** -/
theorem GO_shift (y : ℕ × ℕ × ℕ) {x : Desc} (hx : Valid x) : GO (shiftD y x) = GO x :=
  calc GO (shiftD y x)
      = lsum (fun d ↦ pairX d (shiftD y x)) descsO := GO_def _
    _ = lsum (fun d ↦ pairX d (shiftD y x)) (descsO.map (shiftD y)) :=
        (lsum_perm _ (descsO_shift_perm y)).symm
    _ = lsum (fun d ↦ pairX (shiftD y d) (shiftD y x)) descsO := lsum_map _ _ _
    _ = lsum (fun d ↦ pairX d x) descsO := lsum_congr fun _ hd ↦
        pairX_shiftD y (valid_of_mem_descsO hd) hx
    _ = GO x := (GO_def x).symm

/-- The sum `GO` at a descriptor, by the shapes of the length eight. -/
theorem GO_shapes (x : Desc) : GO x = lsum (fun s ↦ ZZ (rep s) x) shapesO := by
  have h1 : lsum (fun d ↦ pairX d x) descsO =
      lsum (fun s ↦ lsum (fun d ↦ pairX d x)
        (sites64.map fun c : ℕ × ℕ × ℕ ↦ (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc))) shapesO := by
    unfold descsO ofShapes
    exact lsum_flatMap _ _ shapesO
  rw [GO_def, h1]
  refine lsum_congr fun s _ ↦ ?_
  rw [ZZ_def, lsum_map]
  refine lsum_congr fun z hz ↦ ?_
  obtain ⟨a0, a1, a2⟩ := mem_sites64.mp hz
  rw [shiftD_zero_coords z a0 a1 a2 s]

/-- The sum of `GO` over the descriptors at the origin of a list of shapes, by the shapes of
the length eight. -/
theorem lsum_GO_reps (l : List (List ℕ × List ℕ)) :
    lsum (fun σ ↦ GO (rep σ)) l =
      lsum (fun s ↦ lsum (fun σ ↦ ZZ (rep s) (rep σ)) l) shapesO := by
  have h1 : lsum (fun σ ↦ GO (rep σ)) l =
      lsum (fun σ ↦ lsum (fun s ↦ ZZ (rep s) (rep σ)) shapesO) l :=
    lsum_congr fun σ _ ↦ GO_shapes (rep σ)
  rw [h1]
  exact lsum_comm (fun σ s ↦ ZZ (rep s) (rep σ)) shapesO l

/-! ## Section 3. The sum over the pairs, shape by shape -/

/-- The part of the sum that a shape of the length eight carries: 64 times its sums with the
shapes of the squares and the cycles of the length six at the origin, and 16 times its sums
with the three lines at the origin. -/
def crossS (s : List ℕ × List ℕ) : ℕ :=
  64 * lsum (fun σ ↦ ZZ (rep s) (rep σ)) (shapesP ++ shapesH) +
    16 * lsum (fun σ ↦ ZZ (rep s) (rep σ)) lineShapes

theorem crossS_def (s : List ℕ × List ℕ) :
    crossS s = 64 * lsum (fun σ ↦ ZZ (rep s) (rep σ)) (shapesP ++ shapesH) +
      16 * lsum (fun σ ↦ ZZ (rep s) (rep σ)) lineShapes := rfl

attribute [irreducible] crossS

/-- **The sum over the pairs of a cycle of the length eight and a member of the lengths four
and six**, shape by shape. -/
theorem cross_shape :
    lsum (fun d ↦ lsum (fun x ↦ pairX d x) descs) descsO = lsum crossS shapesO := by
  have h0 : lsum (fun d ↦ lsum (fun x ↦ pairX d x) descs) descsO =
      lsum (fun x ↦ lsum (fun d ↦ pairX d x) descsO) descs :=
    lsum_comm (fun d x ↦ pairX d x) descs descsO
  have h1 : lsum (fun x ↦ lsum (fun d ↦ pairX d x) descsO) descs = lsum GO descs :=
    lsum_congr fun x _ ↦ (GO_def x).symm
  have hΓ : ∀ (y : ℕ × ℕ × ℕ) {r : Desc}, Valid r → GO (shiftD y r) = GO r :=
    fun y _ hr ↦ GO_shift y hr
  have hP : lsum GO descsP = 64 * lsum (fun σ ↦ GO (rep σ)) shapesP :=
    lsum_inv_ofShapes hΓ fun σ hσ ↦ valid_of_mem (mem_descs_of_mem_descsP (rep_mem hσ))
  have hH : lsum GO descsH = 64 * lsum (fun σ ↦ GO (rep σ)) shapesH :=
    lsum_inv_ofShapes hΓ fun σ hσ ↦ valid_of_mem (mem_descs_of_mem_descsH (rep_mem hσ))
  have hL : lsum GO descsL = 16 * lsum (fun σ ↦ GO (rep σ)) lineShapes := lsum_inv_descsL hΓ
  have hsplit : lsum GO descs = lsum GO descsP + (lsum GO descsL + lsum GO descsH) := by
    unfold descs
    rw [lsum_append, lsum_append]
  have hS : lsum crossS shapesO =
      64 * (lsum (fun s ↦ lsum (fun σ ↦ ZZ (rep s) (rep σ)) shapesP) shapesO +
          lsum (fun s ↦ lsum (fun σ ↦ ZZ (rep s) (rep σ)) shapesH) shapesO) +
        16 * lsum (fun s ↦ lsum (fun σ ↦ ZZ (rep s) (rep σ)) lineShapes) shapesO := by
    have e : lsum crossS shapesO = lsum (fun s ↦
        64 * (lsum (fun σ ↦ ZZ (rep s) (rep σ)) shapesP +
            lsum (fun σ ↦ ZZ (rep s) (rep σ)) shapesH) +
          16 * lsum (fun σ ↦ ZZ (rep s) (rep σ)) lineShapes) shapesO :=
      lsum_congr fun s _ ↦ by rw [crossS_def, lsum_append]
    rw [e, lsum_add, lsum_mul_left, lsum_mul_left, lsum_add]
  rw [h0, h1, hsplit, hP, hH, hL, lsum_GO_reps shapesP, lsum_GO_reps shapesH,
    lsum_GO_reps lineShapes, hS]
  omega

/-! ## Section 4. Two descriptors far from each other -/

/-- The codes that the peeling of a descriptor reads: all its links for a square, its free
links otherwise. -/
def relC (x : Desc) : List ℕ := if isP x then codesD x else tcodesD x

/-- The test of two descriptors far from each other: no free link of the first is a link of the
second, and no link that the peeling of the second reads is a link of the first. -/
def farB (d x : Desc) : Bool :=
  Nat.beq (Nat.land (maskOf (tcodesD d)) (maskD x)) 0 &&
    Nat.beq (Nat.land (maskOf (relC x)) (maskD d)) 0

/-- The ceiling of two descriptors far from each other. -/
def mainX (d x : Desc) : ℕ :=
  tN8 (d.mvs.length + x.mvs.length) *
    min (wSel d.fr.length (m2O d) * m2N x)
      ((if isP x then omSel 0 (m2N x) else wSel x.fr.length (m2N x)) * m2O d)

theorem mainX_shiftD (z : ℕ × ℕ × ℕ) (r x : Desc) : mainX (shiftD z r) x = mainX r x := rfl

/-- A bit of a number whose conjunction with another number is zero is not a bit of the
other. -/
theorem testBit_false_of_land {A B c : ℕ} (h : Nat.land A B = 0) (hA : A.testBit c = true) :
    B.testBit c = false := by
  have h1 : (A &&& B).testBit c = false := by
    have e : A &&& B = 0 := h
    rw [e]
    exact Nat.zero_testBit c
  rw [Nat.testBit_land, hA, Bool.true_and] at h1
  exact h1

theorem length_tcodesD (d : Desc) : (tcodesD d).length = d.fr.length := by
  unfold tcodesD
  exact List.length_map _

/-- **The ceiling of two descriptors far from each other** is `mainX`. -/
theorem pairX_far {d x : Desc} (h : farB d x = true) : pairX d x = mainX d x := by
  unfold farB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : Nat.land (maskOf (tcodesD d)) (maskD x) = 0 := Nat.eq_of_beq_eq_true h1
  have e2 : Nat.land (maskOf (relC x)) (maskD d) = 0 := Nat.eq_of_beq_eq_true h2
  -- no free link of the first is a link of the second
  have k1 : kOff d x = d.fr.length := by
    have hall : ∀ c ∈ tcodesD d, (!(maskD x).testBit c) = true := by
      intro c hc
      have hA : (maskOf (tcodesD d)).testBit c = true := by
        rw [testBit_maskOf]
        exact decide_eq_true hc
      rw [testBit_false_of_land e1 hA]
      rfl
    rw [kOff, List.countP_eq_length.mpr hall, length_tcodesD]
  unfold pairX mainX bOX bXO
  rw [k1]
  cases hP : isP x
  · -- not a square: no free link of the second is a link of the first
    have hrel : relC x = tcodesD x := by
      simp only [relC, hP, Bool.false_eq_true, ↓reduceIte]
    have k2 : kOff x d = x.fr.length := by
      have hall : ∀ c ∈ tcodesD x, (!(maskD d).testBit c) = true := by
        intro c hc
        have hA : (maskOf (relC x)).testBit c = true := by
          rw [hrel, testBit_maskOf]
          exact decide_eq_true hc
        rw [testBit_false_of_land e2 hA]
        rfl
      rw [kOff, List.countP_eq_length.mpr hall, length_tcodesD]
    simp only [Bool.false_eq_true, ↓reduceIte, k2]
  · -- a square: none of its links is a link of the first
    have hrel : relC x = codesD x := by
      simp only [relC, hP, ↓reduceIte]
    have k2 : sHit x d = 0 := by
      have hall : ∀ c ∈ codesD x, ¬(maskD d).testBit c = true := by
        intro c hc
        have hA : (maskOf (relC x)).testBit c = true := by
          rw [hrel, testBit_maskOf]
          exact decide_eq_true hc
        rw [testBit_false_of_land e2 hA]
        exact Bool.false_ne_true
      rw [sHit, List.countP_eq_zero.mpr hall]
    simp only [↓reduceIte, k2]

/-! ## Section 5. The form the kernel evaluates -/

/-- The ceiling of a shift of a descriptor and another descriptor: the value far from each
other when the test holds. -/
def cellX (r x : Desc) (z : ℕ × ℕ × ℕ) : ℕ :=
  if farB (shiftD z r) x then mainX r x else pairX (shiftD z r) x

theorem cellX_eq (r x : Desc) (z : ℕ × ℕ × ℕ) : cellX r x z = pairX (shiftD z r) x := by
  unfold cellX
  split_ifs with h
  · rw [pairX_far h, mainX_shiftD]
  · rfl

/-- The sum over the 64 shifts in the form the kernel evaluates. -/
def ZK (r x : Desc) : ℕ := sumAcc (fun z ↦ cellX r x z) sites64 0

theorem ZK_eq (r x : Desc) : ZK r x = ZZ r x := by
  rw [ZK, sumAcc_eq, Nat.zero_add, ZZ_def]
  exact lsum_congr fun z _ ↦ cellX_eq r x z

/-- The part of a shape in the form the kernel evaluates. -/
def crossK (s : List ℕ × List ℕ) : ℕ :=
  64 * sumAcc (fun σ ↦ ZK (rep s) (rep σ)) (shapesP ++ shapesH) 0 +
    16 * sumAcc (fun σ ↦ ZK (rep s) (rep σ)) lineShapes 0

theorem crossK_eq (s : List ℕ × List ℕ) : crossK s = crossS s := by
  have e : ∀ l : List (List ℕ × List ℕ), sumAcc (fun σ ↦ ZK (rep s) (rep σ)) l 0 =
      lsum (fun σ ↦ ZZ (rep s) (rep σ)) l := by
    intro l
    rw [sumAcc_eq, Nat.zero_add]
    exact lsum_congr fun σ _ ↦ ZK_eq (rep s) (rep σ)
  rw [crossS_def, crossK, e, e]

/-! ## Section 6. The sums at the shapes, evaluated by the kernel -/

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_0 : lsum (fun c ↦ crossS (shapeOf c)) oc_0 =
    100096894083557934990096982846942600320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_0 0 =
      100096894083557934990096982846942600320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_1 : lsum (fun c ↦ crossS (shapeOf c)) oc_1 =
    98609240755482672359145570189327668736 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_1 0 =
      98609240755482672359145570189327668736 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_2 : lsum (fun c ↦ crossS (shapeOf c)) oc_2 =
    97959259561561787854485628257989876480 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_2 0 =
      97959259561561787854485628257989876480 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_3 : lsum (fun c ↦ crossS (shapeOf c)) oc_3 =
    98673003386112472907894893681358451456 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_3 0 =
      98673003386112472907894893681358451456 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_4 : lsum (fun c ↦ crossS (shapeOf c)) oc_4 =
    98156833599206070213986425787238596480 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_4 0 =
      98156833599206070213986425787238596480 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_5 : lsum (fun c ↦ crossS (shapeOf c)) oc_5 =
    98210535775463109549667275827024453760 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_5 0 =
      98210535775463109549667275827024453760 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_6 : lsum (fun c ↦ crossS (shapeOf c)) oc_6 =
    98329941110252481689517028541967811456 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_6 0 =
      98329941110252481689517028541967811456 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_7 : lsum (fun c ↦ crossS (shapeOf c)) oc_7 =
    98082317485333257625634045638493653760 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_7 0 =
      98082317485333257625634045638493653760 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_8 : lsum (fun c ↦ crossS (shapeOf c)) oc_8 =
    98853595471140199893077789887832450048 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_8 0 =
      98853595471140199893077789887832450048 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_9 : lsum (fun c ↦ crossS (shapeOf c)) oc_9 =
    99297970418318586026969017537520416896 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_9 0 =
      99297970418318586026969017537520416896 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_10 : lsum (fun c ↦ crossS (shapeOf c)) oc_10 =
    98428605284130352351770492231143316864 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_10 0 =
      98428605284130352351770492231143316864 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_11 : lsum (fun c ↦ crossS (shapeOf c)) oc_11 =
    99558403947557632515718809727375304960 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_11 0 =
      99558403947557632515718809727375304960 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_12 : lsum (fun c ↦ crossS (shapeOf c)) oc_12 =
    97764305909291393925063001912410864128 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_12 0 =
      97764305909291393925063001912410864128 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_13 : lsum (fun c ↦ crossS (shapeOf c)) oc_13 =
    98379159765362000744376574323428399616 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_13 0 =
      98379159765362000744376574323428399616 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_14 : lsum (fun c ↦ crossS (shapeOf c)) oc_14 =
    97813355599971841225999148400095870976 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_14 0 =
      97813355599971841225999148400095870976 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_15 : lsum (fun c ↦ crossS (shapeOf c)) oc_15 =
    97461264869042308716612421598153954176 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_15 0 =
      97461264869042308716612421598153954176 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_16 : lsum (fun c ↦ crossS (shapeOf c)) oc_16 =
    98593432061942189069586176508114914560 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_16 0 =
      98593432061942189069586176508114914560 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_17 : lsum (fun c ↦ crossS (shapeOf c)) oc_17 =
    98592544267719320880143108909827677312 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_17 0 =
      98592544267719320880143108909827677312 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_18 : lsum (fun c ↦ crossS (shapeOf c)) oc_18 =
    97394475930720101638588998086484034176 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_18 0 =
      97394475930720101638588998086484034176 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_19 : lsum (fun c ↦ crossS (shapeOf c)) oc_19 =
    97334113880131896269991328916686306432 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_19 0 =
      97334113880131896269991328916686306432 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_20 : lsum (fun c ↦ crossS (shapeOf c)) oc_20 =
    98919022290534842984309694883543439616 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_20 0 =
      98919022290534842984309694883543439616 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_21 : lsum (fun c ↦ crossS (shapeOf c)) oc_21 =
    98732161729507120098428027487052787328 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_21 0 =
      98732161729507120098428027487052787328 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_22 : lsum (fun c ↦ crossS (shapeOf c)) oc_22 =
    98940005135119912069128559097391291392 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_22 0 =
      98940005135119912069128559097391291392 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_23 : lsum (fun c ↦ crossS (shapeOf c)) oc_23 =
    99014962091674362134234576760898995456 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_23 0 =
      99014962091674362134234576760898995456 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_24 : lsum (fun c ↦ crossS (shapeOf c)) oc_24 =
    100236369032841791843646105043605779072 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_24 0 =
      100236369032841791843646105043605779072 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_25 : lsum (fun c ↦ crossS (shapeOf c)) oc_25 =
    99432596938138883706149709196947484288 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_25 0 =
      99432596938138883706149709196947484288 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_26 : lsum (fun c ↦ crossS (shapeOf c)) oc_26 =
    78453748610445657114282015180869594880 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_26 0 =
      78453748610445657114282015180869594880 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_27 : lsum (fun c ↦ crossS (shapeOf c)) oc_27 =
    63227226626430906119426218610095739520 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_27 0 =
      63227226626430906119426218610095739520 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_28 : lsum (fun c ↦ crossS (shapeOf c)) oc_28 =
    61968917255851451853599739187645785088 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_28 0 =
      61968917255851451853599739187645785088 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_29 : lsum (fun c ↦ crossS (shapeOf c)) oc_29 =
    56653286375932193961444570803606218240 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_29 0 =
      56653286375932193961444570803606218240 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_30 : lsum (fun c ↦ crossS (shapeOf c)) oc_30 =
    56922507607050352915070409204275796480 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_30 0 =
      56922507607050352915070409204275796480 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_31 : lsum (fun c ↦ crossS (shapeOf c)) oc_31 =
    57459889176764881373824540950360330240 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_31 0 =
      57459889176764881373824540950360330240 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_32 : lsum (fun c ↦ crossS (shapeOf c)) oc_32 =
    56440944911174756377938437528357150720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_32 0 =
      56440944911174756377938437528357150720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_33 : lsum (fun c ↦ crossS (shapeOf c)) oc_33 =
    56670894677591764248506195514883182080 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_33 0 =
      56670894677591764248506195514883182080 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_34 : lsum (fun c ↦ crossS (shapeOf c)) oc_34 =
    56848739708249635284842966655686147840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_34 0 =
      56848739708249635284842966655686147840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_35 : lsum (fun c ↦ crossS (shapeOf c)) oc_35 =
    56635498308720030549267288686800029440 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_35 0 =
      56635498308720030549267288686800029440 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_36 : lsum (fun c ↦ crossS (shapeOf c)) oc_36 =
    56740705444234859430683309815579036160 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_36 0 =
      56740705444234859430683309815579036160 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_37 : lsum (fun c ↦ crossS (shapeOf c)) oc_37 =
    56866132297368535735366195850340646400 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_37 0 =
      56866132297368535735366195850340646400 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_38 : lsum (fun c ↦ crossS (shapeOf c)) oc_38 =
    56932024988608851688621340359532885760 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_38 0 =
      56932024988608851688621340359532885760 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_39 : lsum (fun c ↦ crossS (shapeOf c)) oc_39 =
    57115308837386770643050838303343878400 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_39 0 =
      57115308837386770643050838303343878400 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_40 : lsum (fun c ↦ crossS (shapeOf c)) oc_40 =
    56673062239499630977440987709994746880 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_40 0 =
      56673062239499630977440987709994746880 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_41 : lsum (fun c ↦ crossS (shapeOf c)) oc_41 =
    56804041988554928795695122438285973760 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_41 0 =
      56804041988554928795695122438285973760 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_42 : lsum (fun c ↦ crossS (shapeOf c)) oc_42 =
    56769669061948508401746460663592977920 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_42 0 =
      56769669061948508401746460663592977920 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_43 : lsum (fun c ↦ crossS (shapeOf c)) oc_43 =
    57086579662003535655880389091302472960 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_43 0 =
      57086579662003535655880389091302472960 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_44 : lsum (fun c ↦ crossS (shapeOf c)) oc_44 =
    56653538292184675650977632804757035520 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_44 0 =
      56653538292184675650977632804757035520 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_45 : lsum (fun c ↦ crossS (shapeOf c)) oc_45 =
    57481870085752475066422136240304766720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_45 0 =
      57481870085752475066422136240304766720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_46 : lsum (fun c ↦ crossS (shapeOf c)) oc_46 =
    56790870665159022006143102359807267840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_46 0 =
      56790870665159022006143102359807267840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_47 : lsum (fun c ↦ crossS (shapeOf c)) oc_47 =
    56718399067564883506619255063269128960 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_47 0 =
      56718399067564883506619255063269128960 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_48 : lsum (fun c ↦ crossS (shapeOf c)) oc_48 =
    56713774018795822149498250829374877440 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_48 0 =
      56713774018795822149498250829374877440 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_49 : lsum (fun c ↦ crossS (shapeOf c)) oc_49 =
    56922782772222580395035964950086356480 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_49 0 =
      56922782772222580395035964950086356480 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_50 : lsum (fun c ↦ crossS (shapeOf c)) oc_50 =
    56779529422779748834436548383228090880 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_50 0 =
      56779529422779748834436548383228090880 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_51 : lsum (fun c ↦ crossS (shapeOf c)) oc_51 =
    57003804927685032997232675926135390720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_51 0 =
      57003804927685032997232675926135390720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_52 : lsum (fun c ↦ crossS (shapeOf c)) oc_52 =
    57370265717322168183311006969558878720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_52 0 =
      57370265717322168183311006969558878720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_53 : lsum (fun c ↦ crossS (shapeOf c)) oc_53 =
    56704292571523282738826796267004512000 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_53 0 =
      56704292571523282738826796267004512000 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_54 : lsum (fun c ↦ crossS (shapeOf c)) oc_54 =
    56699129162319488910813345565665342720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_54 0 =
      56699129162319488910813345565665342720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_55 : lsum (fun c ↦ crossS (shapeOf c)) oc_55 =
    56708576017076811364120568806933566720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_55 0 =
      56708576017076811364120568806933566720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_56 : lsum (fun c ↦ crossS (shapeOf c)) oc_56 =
    57081711447462843494863143776221059840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_56 0 =
      57081711447462843494863143776221059840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_57 : lsum (fun c ↦ crossS (shapeOf c)) oc_57 =
    56166466230745849710113986711235736320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_57 0 =
      56166466230745849710113986711235736320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_58 : lsum (fun c ↦ crossS (shapeOf c)) oc_58 =
    55460432251055198262842623057960317440 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_58 0 =
      55460432251055198262842623057960317440 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_59 : lsum (fun c ↦ crossS (shapeOf c)) oc_59 =
    56246730590633165180336537713953172480 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_59 0 =
      56246730590633165180336537713953172480 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_60 : lsum (fun c ↦ crossS (shapeOf c)) oc_60 =
    55195424420241162118632327301110680320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_60 0 =
      55195424420241162118632327301110680320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_61 : lsum (fun c ↦ crossS (shapeOf c)) oc_61 =
    55977589399599401235773149592262181120 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_61 0 =
      55977589399599401235773149592262181120 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_62 : lsum (fun c ↦ crossS (shapeOf c)) oc_62 =
    55577686796160631211474045973735334400 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_62 0 =
      55577686796160631211474045973735334400 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_63 : lsum (fun c ↦ crossS (shapeOf c)) oc_63 =
    56451606429381744516688410394030333440 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_63 0 =
      56451606429381744516688410394030333440 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_64 : lsum (fun c ↦ crossS (shapeOf c)) oc_64 =
    55750032969570745108435221216049802240 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_64 0 =
      55750032969570745108435221216049802240 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_65 : lsum (fun c ↦ crossS (shapeOf c)) oc_65 =
    55737282400678527780752974824326938880 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_65 0 =
      55737282400678527780752974824326938880 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_66 : lsum (fun c ↦ crossS (shapeOf c)) oc_66 =
    56031389793211729243294996729277072640 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_66 0 =
      56031389793211729243294996729277072640 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_67 : lsum (fun c ↦ crossS (shapeOf c)) oc_67 =
    57176128127206601318117292432288883200 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_67 0 =
      57176128127206601318117292432288883200 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_68 : lsum (fun c ↦ crossS (shapeOf c)) oc_68 =
    58022753911601674485269580626122270592 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_68 0 =
      58022753911601674485269580626122270592 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_69 : lsum (fun c ↦ crossS (shapeOf c)) oc_69 =
    56101697871340044475533228011323321600 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_69 0 =
      56101697871340044475533228011323321600 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_70 : lsum (fun c ↦ crossS (shapeOf c)) oc_70 =
    55403207924662959110266873851095096320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_70 0 =
      55403207924662959110266873851095096320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_71 : lsum (fun c ↦ crossS (shapeOf c)) oc_71 =
    55952993191753878330727451083686201600 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_71 0 =
      55952993191753878330727451083686201600 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_72 : lsum (fun c ↦ crossS (shapeOf c)) oc_72 =
    57093565741186846722458552800254284800 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_72 0 =
      57093565741186846722458552800254284800 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_73 : lsum (fun c ↦ crossS (shapeOf c)) oc_73 =
    55552533574306306917400858464035742720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_73 0 =
      55552533574306306917400858464035742720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_74 : lsum (fun c ↦ crossS (shapeOf c)) oc_74 =
    55816645026000372956910712698790819840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_74 0 =
      55816645026000372956910712698790819840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_75 : lsum (fun c ↦ crossS (shapeOf c)) oc_75 =
    56707554734486026165522774766917459200 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_75 0 =
      56707554734486026165522774766917459200 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_76 : lsum (fun c ↦ crossS (shapeOf c)) oc_76 =
    55906383285974150617022984972090496000 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_76 0 =
      55906383285974150617022984972090496000 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_77 : lsum (fun c ↦ crossS (shapeOf c)) oc_77 =
    56271770821162956230984359433986981120 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_77 0 =
      56271770821162956230984359433986981120 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_78 : lsum (fun c ↦ crossS (shapeOf c)) oc_78 =
    57204322049424188558808068104378585600 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_78 0 =
      57204322049424188558808068104378585600 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_79 : lsum (fun c ↦ crossS (shapeOf c)) oc_79 =
    58017821991613305972368536245371048832 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_79 0 =
      58017821991613305972368536245371048832 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_80 : lsum (fun c ↦ crossS (shapeOf c)) oc_80 =
    55944331149540797656657553192879788800 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_80 0 =
      55944331149540797656657553192879788800 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_81 : lsum (fun c ↦ crossS (shapeOf c)) oc_81 =
    56752826274985318990352300753629790720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_81 0 =
      56752826274985318990352300753629790720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_82 : lsum (fun c ↦ crossS (shapeOf c)) oc_82 =
    56985312201879201280380998559283614720 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_82 0 =
      56985312201879201280380998559283614720 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_83 : lsum (fun c ↦ crossS (shapeOf c)) oc_83 =
    56234622909371495541347596139280520960 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_83 0 =
      56234622909371495541347596139280520960 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_84 : lsum (fun c ↦ crossS (shapeOf c)) oc_84 =
    57045258047003209947398989127416129280 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_84 0 =
      57045258047003209947398989127416129280 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_85 : lsum (fun c ↦ crossS (shapeOf c)) oc_85 =
    58007427774455067676076947749554762112 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_85 0 =
      58007427774455067676076947749554762112 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_86 : lsum (fun c ↦ crossS (shapeOf c)) oc_86 =
    55689872620784456950693191478934688000 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_86 0 =
      55689872620784456950693191478934688000 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_87 : lsum (fun c ↦ crossS (shapeOf c)) oc_87 =
    55545337533513269451835538456677112320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_87 0 =
      55545337533513269451835538456677112320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_88 : lsum (fun c ↦ crossS (shapeOf c)) oc_88 =
    55685938027470365038785252200282945280 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_88 0 =
      55685938027470365038785252200282945280 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_89 : lsum (fun c ↦ crossS (shapeOf c)) oc_89 =
    55662166795888809087047871978999233280 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_89 0 =
      55662166795888809087047871978999233280 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_90 : lsum (fun c ↦ crossS (shapeOf c)) oc_90 =
    55453765216033354511351447683486771200 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_90 0 =
      55453765216033354511351447683486771200 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_91 : lsum (fun c ↦ crossS (shapeOf c)) oc_91 =
    55400898332701845805564020143396610560 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_91 0 =
      55400898332701845805564020143396610560 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_92 : lsum (fun c ↦ crossS (shapeOf c)) oc_92 =
    58387970536605294330969911529804889472 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_92 0 =
      58387970536605294330969911529804889472 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_93 : lsum (fun c ↦ crossS (shapeOf c)) oc_93 =
    58496106189643248889047913202819227904 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_93 0 =
      58496106189643248889047913202819227904 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_94 : lsum (fun c ↦ crossS (shapeOf c)) oc_94 =
    57010526339996899344707169759796592640 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_94 0 =
      57010526339996899344707169759796592640 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_95 : lsum (fun c ↦ crossS (shapeOf c)) oc_95 =
    56737587596730521487512012282534874880 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_95 0 =
      56737587596730521487512012282534874880 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_96 : lsum (fun c ↦ crossS (shapeOf c)) oc_96 =
    56643637467705438622491250062699984640 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_96 0 =
      56643637467705438622491250062699984640 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_97 : lsum (fun c ↦ crossS (shapeOf c)) oc_97 =
    57086973053496284925664489633525783040 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_97 0 =
      57086973053496284925664489633525783040 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_98 : lsum (fun c ↦ crossS (shapeOf c)) oc_98 =
    56615682263813717350249867780521283840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_98 0 =
      56615682263813717350249867780521283840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_99 : lsum (fun c ↦ crossS (shapeOf c)) oc_99 =
    47037782199135768745467391698100766080 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_99 0 =
      47037782199135768745467391698100766080 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_100 : lsum (fun c ↦ crossS (shapeOf c)) oc_100 =
    46694766649526140717664198138117476608 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_100 0 =
      46694766649526140717664198138117476608 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_101 : lsum (fun c ↦ crossS (shapeOf c)) oc_101 =
    46889568010563083273662252096455626112 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_101 0 =
      46889568010563083273662252096455626112 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_102 : lsum (fun c ↦ crossS (shapeOf c)) oc_102 =
    46676412425150933139004349175736088320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_102 0 =
      46676412425150933139004349175736088320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_103 : lsum (fun c ↦ crossS (shapeOf c)) oc_103 =
    46694766649526140717664198138117476608 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_103 0 =
      46694766649526140717664198138117476608 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_104 : lsum (fun c ↦ crossS (shapeOf c)) oc_104 =
    47037782199135768745467391698100766080 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_104 0 =
      47037782199135768745467391698100766080 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_105 : lsum (fun c ↦ crossS (shapeOf c)) oc_105 =
    46628962595225389896309558824895422208 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_105 0 =
      46628962595225389896309558824895422208 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_106 : lsum (fun c ↦ crossS (shapeOf c)) oc_106 =
    45616288180537235357187945909666689152 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_106 0 =
      45616288180537235357187945909666689152 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_107 : lsum (fun c ↦ crossS (shapeOf c)) oc_107 =
    45069601560787608514912565829524572928 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_107 0 =
      45069601560787608514912565829524572928 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_108 : lsum (fun c ↦ crossS (shapeOf c)) oc_108 =
    45503927833389579413220129932963910656 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_108 0 =
      45503927833389579413220129932963910656 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_109 : lsum (fun c ↦ crossS (shapeOf c)) oc_109 =
    46325401238640260727509017047522300160 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_109 0 =
      46325401238640260727509017047522300160 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_110 : lsum (fun c ↦ crossS (shapeOf c)) oc_110 =
    46676412425150933139004349175736088320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_110 0 =
      46676412425150933139004349175736088320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_111 : lsum (fun c ↦ crossS (shapeOf c)) oc_111 =
    45272367679108243493023020662880935680 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_111 0 =
      45272367679108243493023020662880935680 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_112 : lsum (fun c ↦ crossS (shapeOf c)) oc_112 =
    46325401238640260727509017047522300160 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_112 0 =
      46325401238640260727509017047522300160 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_113 : lsum (fun c ↦ crossS (shapeOf c)) oc_113 =
    46546552460953455245859058536472336640 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_113 0 =
      46546552460953455245859058536472336640 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_114 : lsum (fun c ↦ crossS (shapeOf c)) oc_114 =
    46325401238640260727509017047522300160 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_114 0 =
      46325401238640260727509017047522300160 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_115 : lsum (fun c ↦ crossS (shapeOf c)) oc_115 =
    46260471256541521780936371727890424320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_115 0 =
      46260471256541521780936371727890424320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_116 : lsum (fun c ↦ crossS (shapeOf c)) oc_116 =
    46260471256541521780936371727890424320 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_116 0 =
      46260471256541521780936371727890424320 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_117 : lsum (fun c ↦ crossS (shapeOf c)) oc_117 =
    46195541274442782834363726408258548480 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_117 0 =
      46195541274442782834363726408258548480 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_118 : lsum (fun c ↦ crossS (shapeOf c)) oc_118 =
    46325401238640260727509017047522300160 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_118 0 =
      46325401238640260727509017047522300160 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_119 : lsum (fun c ↦ crossS (shapeOf c)) oc_119 =
    46039320034228327262586330238940387840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_119 0 =
      46039320034228327262586330238940387840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_120 : lsum (fun c ↦ crossS (shapeOf c)) oc_120 =
    46039320034228327262586330238940387840 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_120 0 =
      46039320034228327262586330238940387840 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_121 : lsum (fun c ↦ crossS (shapeOf c)) oc_121 =
    47037782199135768745467391698100766080 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_121 0 =
      47037782199135768745467391698100766080 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sums of five shapes
theorem ck_122 : lsum (fun c ↦ crossS (shapeOf c)) oc_122 =
    46502389998297020896101191392124288896 := by
  have h : sumAcc (fun c ↦ crossK (shapeOf c)) oc_122 0 =
      46502389998297020896101191392124288896 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact (lsum_congr fun c _ ↦ (crossK_eq (shapeOf c)).symm).trans h

/-- **The sum over the pairs of a cycle of the length eight and a member of the lengths four
and six.** -/
theorem cross_eq : lsum (fun d ↦ lsum (fun x ↦ pairX d x) descs) descsO =
    7839952444065563266698538905934565215232 := by
  rw [cross_shape, shapesO, lsum_map]
  simp only [shapeCodesO, lsum_append, ck_0, ck_1, ck_2, ck_3, ck_4, ck_5, ck_6, ck_7, ck_8,
    ck_9, ck_10, ck_11, ck_12, ck_13, ck_14, ck_15, ck_16, ck_17, ck_18, ck_19, ck_20, ck_21,
    ck_22, ck_23, ck_24, ck_25, ck_26, ck_27, ck_28, ck_29, ck_30, ck_31, ck_32, ck_33, ck_34,
    ck_35, ck_36, ck_37, ck_38, ck_39, ck_40, ck_41, ck_42, ck_43, ck_44, ck_45, ck_46, ck_47,
    ck_48, ck_49, ck_50, ck_51, ck_52, ck_53, ck_54, ck_55, ck_56, ck_57, ck_58, ck_59, ck_60,
    ck_61, ck_62, ck_63, ck_64, ck_65, ck_66, ck_67, ck_68, ck_69, ck_70, ck_71, ck_72, ck_73,
    ck_74, ck_75, ck_76, ck_77, ck_78, ck_79, ck_80, ck_81, ck_82, ck_83, ck_84, ck_85, ck_86,
    ck_87, ck_88, ck_89, ck_90, ck_91, ck_92, ck_93, ck_94, ck_95, ck_96, ck_97, ck_98, ck_99,
    ck_100, ck_101, ck_102, ck_103, ck_104, ck_105, ck_106, ck_107, ck_108, ck_109, ck_110,
    ck_111, ck_112, ck_113, ck_114, ck_115, ck_116, ck_117, ck_118, ck_119, ck_120, ck_121,
    ck_122, Nat.reduceAdd]

end

end Aperanton.CrossSumEight4D
