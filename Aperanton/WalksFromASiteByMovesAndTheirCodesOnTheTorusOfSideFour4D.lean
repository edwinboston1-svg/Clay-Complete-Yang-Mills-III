/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosedTrailsOfALengthAreAtMostTheClosedWalksOverTwiceTheLength4D
import Aperanton.MeanOverTheFourLinksOfASquareOfTheSliceTheLinksOffItGiven4D

/-!
# Walks from a site by a list of moves, and their codes on the torus of side four

## What it binds
`stepAt`, `disp`, `Move`, `coord`, `code`, `mv` of root 2029; `linkSet` of root 2034; `Chained`
of root 2027; `walkVal` of root 2016; `plaqLinks3D`, `MutuallyFree` of root 1972;
`plaquetteHolonomy3D`, `shiftSite3D` of `Aperanton.LatticeGaugeModel4D`.

## The statement it supplies
`walkOf x ms` is the walk from the site `x` with the list of moves `ms` (an axis and a
direction each); it is a walk from `x` to `endOf x ms` (`chained_walkOf`). The walk with the
moves `a, b, −a, −b` is the square of the slice at `x` with the axes `a < b`: its member is the
holonomy of the square and its links are the four links of the square in their order
(`walkVal_walkOf_square`, `links_walkOf_square`).

On the slice `fun _ ↦ 2 * 2` every statement on the links of such a walk is a statement on
natural numbers: a link has the code `lcode` (three times the code of its site, plus its axis),
a one-to-one map, and the codes of the links of `walkOf x ms` are the list `linkCodes` computed
from the coordinates of `x` and the codes of the moves (`map_lcode_walkOf`); the walk is closed
when `endC` returns the coordinates of `x` (`endOf_eq_self_of_endC`); a link lies on the walk
exactly when its code is in the list, or when its bit is set in the mask of the list
(`mem_links_iff`, `testBit_maskOf`); the links of the walk are different when the codes are
(`nodup_links_of_codes`); and a set of links whose codes lie in a list `L` with
`nonAdjB L = true` is mutually free (`mutuallyFree_of_codes`), because the test `adjC` holds at
every two links of one square (`adjC_plcode`, evaluated by the kernel on the 192 squares). The
set `linksIn w L` of the links of a walk with codes in `L` has `L.length` members
(`card_linksIn`).

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the index set of the sum of squares of root 2015 is built
from such walks, and the classes of its pairs are computed on the codes.

## From which hypotheses
None beyond those written.

## The domain of the theorems
Every slice `M : Fin 3 → ℕ` in the section 1; the slice `fun _ ↦ 2 * 2` in the section 2.
-/

set_option autoImplicit false

namespace Aperanton.WalksByMovesOnTheTorus4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D (linkSet)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D (plaqLinks3D_ne)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal dirVal)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulWBM (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1. Walks by moves on every slice -/

section General

variable {M : Fin 3 → ℕ}

theorem disp_fwd (a : Fin 3) : (disp ((a, false) : Move) : Site3D M) = Pi.single a 1 := rfl

theorem disp_bwd (a : Fin 3) : (disp ((a, true) : Move) : Site3D M) = -Pi.single a 1 := rfl

/-- The walk from the site `x` with the moves `ms`. -/
def walkOf : Site3D M → List Move → List (Step M)
  | _, [] => []
  | x, m :: ms => stepAt x m :: walkOf (x + disp m) ms

/-- The site where the walk from `x` with the moves `ms` ends. -/
def endOf : Site3D M → List Move → Site3D M
  | x, [] => x
  | x, m :: ms => endOf (x + disp m) ms

theorem walkOf_cons (x : Site3D M) (m : Move) (ms : List Move) :
    walkOf x (m :: ms) = stepAt x m :: walkOf (x + disp m) ms := rfl

theorem length_walkOf : ∀ (ms : List Move) (x : Site3D M), (walkOf x ms).length = ms.length
  | [], _ => rfl
  | m :: ms, x => by
      rw [walkOf_cons, List.length_cons, List.length_cons, length_walkOf ms]

theorem chained_walkOf_of_eq : ∀ (ms : List Move) (x y : Site3D M), y = x →
    Chained y (walkOf x ms) (endOf x ms)
  | [], _, _, h => h
  | m :: ms, x, _, h =>
      ⟨(stepSrc_stepAt x m).trans h.symm,
        chained_walkOf_of_eq ms (x + disp m) _ (stepDst_stepAt x m)⟩

/-- The walk from `x` with the moves `ms` is a walk from `x` to `endOf x ms`. -/
theorem chained_walkOf (ms : List Move) (x : Site3D M) :
    Chained x (walkOf x ms) (endOf x ms) :=
  chained_walkOf_of_eq ms x x rfl

/-- The walk with the moves `a, b, −a, −b` runs along the four links of the square at `x` with
the axes `a`, `b`, the last two against their direction. -/
theorem walkOf_square (x : Site3D M) (a b : Fin 3) :
    walkOf x [(a, false), (b, false), (a, true), (b, true)] =
      [((x, a), false), ((shiftSite3D x a, b), false), ((shiftSite3D x b, a), true),
        ((x, b), true)] := by
  have e1 : x + disp ((a, false) : Move) = shiftSite3D x a := by
    rw [shiftSite3D_eq_add, disp_fwd]
  have e2 : x + disp ((a, false) : Move) + disp ((b, false) : Move) +
      disp ((a, true) : Move) = shiftSite3D x b := by
    rw [shiftSite3D_eq_add, disp_fwd, disp_fwd, disp_bwd]
    abel
  have e3 : x + disp ((a, false) : Move) + disp ((b, false) : Move) +
      disp ((a, true) : Move) + disp ((b, true) : Move) = x := by
    rw [disp_fwd, disp_fwd, disp_bwd, disp_bwd]
    abel
  change [((x, a), false), ((x + disp ((a, false) : Move), b), false),
    ((x + disp ((a, false) : Move) + disp ((b, false) : Move) + disp ((a, true) : Move), a),
      true),
    ((x + disp ((a, false) : Move) + disp ((b, false) : Move) + disp ((a, true) : Move) +
      disp ((b, true) : Move), b), true)] = _
  rw [e3, e2, e1]

/-- The member along the walk with the moves `a, b, −a, −b` is the holonomy of the square. -/
theorem walkVal_walkOf_square {G : Type*} [Group G] (x : Site3D M) (a b : Fin 3) (hab : a < b)
    (V : Link3D M → G) :
    walkVal (walkOf x [(a, false), (b, false), (a, true), (b, true)]) V =
      plaquetteHolonomy3D V (x, ⟨(a, b), hab⟩) := by
  rw [walkOf_square]
  simp [walkVal, dirVal, plaquetteHolonomy3D, mul_assoc]

/-- The links of the walk with the moves `a, b, −a, −b` are the four links of the square, in
their order. -/
theorem links_walkOf_square (x : Site3D M) (a b : Fin 3) (hab : a < b) :
    (walkOf x [(a, false), (b, false), (a, true), (b, true)]).map Prod.fst =
      [plaqLinks3D (x, ⟨(a, b), hab⟩) 0, plaqLinks3D (x, ⟨(a, b), hab⟩) 1,
        plaqLinks3D (x, ⟨(a, b), hab⟩) 2, plaqLinks3D (x, ⟨(a, b), hab⟩) 3] := by
  rw [walkOf_square]
  rfl

/-- A subset of a mutually free set is mutually free. -/
theorem mutuallyFree_mono {T T' : Finset (Link3D M)} (h : T' ⊆ T) (hT : MutuallyFree T) :
    MutuallyFree T' :=
  fun p i j hi hj ↦ hT p i j (h hi) (h hj)

end General

/-! ## Section 2. The codes on the torus of side four -/

section SideFour

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- A site of the torus of side four is its three coordinates. -/
theorem site_ext_coord {x y : Site3D M4} (h0 : coord x 0 = coord y 0)
    (h1 : coord x 1 = coord y 1) (h2 : coord x 2 = coord y 2) : x = y := by
  funext i
  fin_cases i
  · exact ZMod.val_injective _ h0
  · exact ZMod.val_injective _ h1
  · exact ZMod.val_injective _ h2

/-- The site with the coordinates `c0, c1, c2`. -/
def siteOf (c0 c1 c2 : ℕ) : Site3D M4 := fun a ↦ ((![c0, c1, c2] a : ℕ) : ZMod (2 * 2))

theorem coord_siteOf0 {c0 : ℕ} (c1 c2 : ℕ) (h : c0 < 4) : coord (siteOf c0 c1 c2) 0 = c0 := by
  change ((c0 : ℕ) : ZMod (2 * 2)).val = c0
  rw [ZMod.val_natCast]
  omega

theorem coord_siteOf1 (c0 : ℕ) {c1 : ℕ} (c2 : ℕ) (h : c1 < 4) : coord (siteOf c0 c1 c2) 1 = c1 := by
  change ((c1 : ℕ) : ZMod (2 * 2)).val = c1
  rw [ZMod.val_natCast]
  omega

theorem coord_siteOf2 (c0 c1 : ℕ) {c2 : ℕ} (h : c2 < 4) : coord (siteOf c0 c1 c2) 2 = c2 := by
  change ((c2 : ℕ) : ZMod (2 * 2)).val = c2
  rw [ZMod.val_natCast]
  omega

/-- The move of a code: the axis `j / 2`, backward when `j` is odd. -/
def moveOfCode (j : ℕ) : Move := (⟨j / 2 % 3, Nat.mod_lt _ (by norm_num)⟩, decide (j % 2 = 1))

theorem code_moveOfCode {j : ℕ} (hj : j < 6) : code (moveOfCode j) = j := by
  interval_cases j <;> rfl

theorem map_code_map_moveOfCode : ∀ {js : List ℕ}, (∀ j ∈ js, j < 6) →
    (js.map moveOfCode).map code = js
  | [], _ => rfl
  | j :: js, h => by
      rw [List.map_cons, List.map_cons, code_moveOfCode (h j (List.mem_cons.mpr (Or.inl rfl))),
        map_code_map_moveOfCode fun i hi ↦ h i (List.mem_cons_of_mem _ hi)]

/-- The code of a link: three times the code of its site, plus its axis. -/
def lcode (e : Link3D M4) : ℕ :=
  3 * (coord e.1 0 + 4 * coord e.1 1 + 16 * coord e.1 2) + e.2.val

theorem lcode_lt (e : Link3D M4) : lcode e < 192 := by
  have h0 := coord_lt e.1 0
  have h1 := coord_lt e.1 1
  have h2 := coord_lt e.1 2
  have ha := e.2.isLt
  unfold lcode
  omega

/-- Two links with one code are one link. -/
theorem lcode_injective : Function.Injective lcode := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  have hx0 := coord_lt x 0
  have hx1 := coord_lt x 1
  have hx2 := coord_lt x 2
  have hy0 := coord_lt y 0
  have hy1 := coord_lt y 1
  have hy2 := coord_lt y 2
  have ha := a.isLt
  have hb := b.isLt
  have h' : 3 * (coord x 0 + 4 * coord x 1 + 16 * coord x 2) + a.val =
      3 * (coord y 0 + 4 * coord y 1 + 16 * coord y 2) + b.val := h
  have e0 : coord x 0 = coord y 0 := by omega
  have e1 : coord x 1 = coord y 1 := by omega
  have e2 : coord x 2 = coord y 2 := by omega
  have ea : a.val = b.val := by omega
  rw [site_ext_coord e0 e1 e2, Fin.ext ea]

/-- The code of the link of the step from the site of the coordinates `c0, c1, c2` with the
move of the code `j`. -/
def stepLink (c0 c1 c2 j : ℕ) : ℕ :=
  if j % 2 = 0 then 3 * (c0 + 4 * c1 + 16 * c2) + j / 2
  else 3 * (mv 0 j c0 + 4 * mv 1 j c1 + 16 * mv 2 j c2) + j / 2

theorem lcode_stepAt (x : Site3D M4) (m : Move) :
    lcode (stepAt x m).1 = stepLink (coord x 0) (coord x 1) (coord x 2) (code m) := by
  rcases m with ⟨a, b⟩
  cases b
  · have ec : code ((a, false) : Move) = 2 * a.val := by simp [code]
    change 3 * (coord x 0 + 4 * coord x 1 + 16 * coord x 2) + a.val =
      stepLink (coord x 0) (coord x 1) (coord x 2) (code ((a, false) : Move))
    rw [ec]
    unfold stepLink
    split_ifs <;> omega
  · have ec : code ((a, true) : Move) = 2 * a.val + 1 := by simp [code]
    change 3 * (coord (x + disp ((a, true) : Move)) 0 +
        4 * coord (x + disp ((a, true) : Move)) 1 +
        16 * coord (x + disp ((a, true) : Move)) 2) + a.val =
      stepLink (coord x 0) (coord x 1) (coord x 2) (code ((a, true) : Move))
    rw [coord_add_disp0, coord_add_disp1, coord_add_disp2, ec]
    unfold stepLink
    split_ifs <;> omega

/-- The codes of the links of the walk from the site of the coordinates `c0, c1, c2` with the
moves of the codes `js`. -/
def linkCodes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | _, _, _, [] => []
  | c0, c1, c2, j :: js => stepLink c0 c1 c2 j :: linkCodes (mv 0 j c0) (mv 1 j c1) (mv 2 j c2) js

theorem linkCodes_cons (c0 c1 c2 j : ℕ) (js : List ℕ) :
    linkCodes c0 c1 c2 (j :: js) =
      stepLink c0 c1 c2 j :: linkCodes (mv 0 j c0) (mv 1 j c1) (mv 2 j c2) js := rfl

theorem length_linkCodes : ∀ (js : List ℕ) (c0 c1 c2 : ℕ),
    (linkCodes c0 c1 c2 js).length = js.length
  | [], _, _, _ => rfl
  | j :: js, c0, c1, c2 => by
      rw [linkCodes_cons, List.length_cons, List.length_cons, length_linkCodes js]

/-- **The codes of the links of a walk by moves** are computed from the coordinates of its
first site and the codes of its moves. -/
theorem map_lcode_walkOf : ∀ (ms : List Move) (x : Site3D M4),
    (walkOf x ms).map (fun s ↦ lcode s.1) =
      linkCodes (coord x 0) (coord x 1) (coord x 2) (ms.map code)
  | [], _ => rfl
  | m :: ms, x => by
      have ih := map_lcode_walkOf ms (x + disp m)
      rw [coord_add_disp0, coord_add_disp1, coord_add_disp2] at ih
      rw [walkOf_cons, List.map_cons, List.map_cons, lcode_stepAt, ih, linkCodes_cons]

/-- The coordinates of the site where the walk ends. -/
def endC : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ × ℕ
  | c0, c1, c2, [] => (c0, c1, c2)
  | c0, c1, c2, j :: js => endC (mv 0 j c0) (mv 1 j c1) (mv 2 j c2) js

theorem coord_endOf : ∀ (ms : List Move) (x : Site3D M4),
    (coord (endOf x ms) 0, coord (endOf x ms) 1, coord (endOf x ms) 2) =
      endC (coord x 0) (coord x 1) (coord x 2) (ms.map code)
  | [], _ => rfl
  | m :: ms, x => by
      have ih := coord_endOf ms (x + disp m)
      rw [coord_add_disp0, coord_add_disp1, coord_add_disp2] at ih
      exact ih

/-- The walk is closed when `endC` returns the coordinates of its first site. -/
theorem endOf_eq_self_of_endC {x : Site3D M4} {ms : List Move}
    (h : endC (coord x 0) (coord x 1) (coord x 2) (ms.map code) =
      (coord x 0, coord x 1, coord x 2)) : endOf x ms = x := by
  have h2 := (coord_endOf ms x).trans h
  have e0 : coord (endOf x ms) 0 = coord x 0 := (Prod.ext_iff.mp h2).1
  have h3 : (coord (endOf x ms) 1, coord (endOf x ms) 2) = (coord x 1, coord x 2) :=
    (Prod.ext_iff.mp h2).2
  exact site_ext_coord e0 (Prod.ext_iff.mp h3).1 (Prod.ext_iff.mp h3).2

/-- A link lies on a walk exactly when its code is in the list of the codes of the walk. -/
theorem mem_links_iff {w : List (Step M4)} {cs : List ℕ}
    (h : w.map (fun s ↦ lcode s.1) = cs) (e : Link3D M4) :
    e ∈ w.map Prod.fst ↔ lcode e ∈ cs := by
  rw [← h]
  constructor
  · intro he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  · intro he
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp he
    rw [← lcode_injective hse]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- The links of a walk are different when their codes are. -/
theorem nodup_links_of_codes {w : List (Step M4)} {cs : List ℕ}
    (h : w.map (fun s ↦ lcode s.1) = cs) (hn : cs.Nodup) : (w.map Prod.fst).Nodup := by
  have h2 : ((w.map Prod.fst).map lcode).Nodup := by
    rw [List.map_map]
    rw [← h] at hn
    exact hn
  exact List.Nodup.of_map _ h2

/-- The mask of a list of codes: the bit `c` is set exactly when `c` is in the list. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | c :: cs => 2 ^ c ||| maskOf cs

theorem testBit_maskOf : ∀ (cs : List ℕ) (c : ℕ), (maskOf cs).testBit c = decide (c ∈ cs)
  | [], c => by simp [maskOf]
  | a :: cs, c => by
      rw [maskOf, Nat.testBit_lor, testBit_maskOf cs c, Nat.testBit_two_pow]
      by_cases h : a = c
      · subst h
        simp
      · have h' : c ≠ a := fun e ↦ h e.symm
        simp [h, h']

/-- The difference of the coordinate `i` of the sites of two link codes, a number under
four. -/
def dAt (c c' i : ℕ) : ℕ := (c' / (3 * 4 ^ i) % 4 + 4 - c / (3 * 4 ^ i) % 4) % 4

/-- The test of two link codes: it holds at every two different links of one square. -/
def adjC (c c' : ℕ) : Bool :=
  if c % 3 = c' % 3 then
    (dAt c c' (c % 3) == 0) &&
      (((dAt c c' ((c % 3 + 1) % 3) == 0) &&
          ((dAt c c' ((c % 3 + 2) % 3) == 1) || (dAt c c' ((c % 3 + 2) % 3) == 3))) ||
        ((dAt c c' ((c % 3 + 2) % 3) == 0) &&
          ((dAt c c' ((c % 3 + 1) % 3) == 1) || (dAt c c' ((c % 3 + 1) % 3) == 3))))
  else
    (dAt c c' (3 - c % 3 - c' % 3) == 0) &&
      ((dAt c c' (c % 3) == 0) || (dAt c c' (c % 3) == 1)) &&
      ((dAt c c' (c' % 3) == 0) || (dAt c c' (c' % 3) == 3))

/-- The code of the `i`-th link of the square at the site of the coordinates `c0, c1, c2` with
the axes `a`, `b`. -/
def plcode (c0 c1 c2 a b i : ℕ) : ℕ :=
  if i = 0 then 3 * (c0 + 4 * c1 + 16 * c2) + a
  else if i = 1 then 3 * (mv 0 (2 * a) c0 + 4 * mv 1 (2 * a) c1 + 16 * mv 2 (2 * a) c2) + b
  else if i = 2 then 3 * (mv 0 (2 * b) c0 + 4 * mv 1 (2 * b) c1 + 16 * mv 2 (2 * b) c2) + a
  else 3 * (c0 + 4 * c1 + 16 * c2) + b

/-- The coordinates of the next site in the direction `a`. -/
theorem coord_shift (x : Site3D M4) (a i : Fin 3) :
    coord (shiftSite3D x a) i = mv i.val (2 * a.val) (coord x i) := by
  have e : shiftSite3D x a = x + disp ((a, false) : Move) := shiftSite3D_eq_add x a
  have ec : code ((a, false) : Move) = 2 * a.val := by simp [code]
  rw [e, coord_add_disp, ec]

theorem lcode_plaqLinks (p : Plaquette3D M4) (i : Fin 4) :
    lcode (plaqLinks3D p i) =
      plcode (coord p.1 0) (coord p.1 1) (coord p.1 2) p.2.1.1.val p.2.1.2.val i.val := by
  fin_cases i
  · rfl
  · change 3 * (coord (shiftSite3D p.1 p.2.1.1) 0 + 4 * coord (shiftSite3D p.1 p.2.1.1) 1 +
        16 * coord (shiftSite3D p.1 p.2.1.1) 2) + p.2.1.2.val = _
    rw [coord_shift, coord_shift, coord_shift]
    rfl
  · change 3 * (coord (shiftSite3D p.1 p.2.1.2) 0 + 4 * coord (shiftSite3D p.1 p.2.1.2) 1 +
        16 * coord (shiftSite3D p.1 p.2.1.2) 2) + p.2.1.1.val = _
    rw [coord_shift, coord_shift, coord_shift]
    rfl
  · rfl

/-- The test at the twelve pairs of different links of each of the 192 squares, as one truth
value. -/
def adjAllB : Bool :=
  (List.range 4).all fun c0 ↦ (List.range 4).all fun c1 ↦ (List.range 4).all fun c2 ↦
    (List.range 3).all fun b ↦ (List.range b).all fun a ↦ (List.range 4).all fun i ↦
      (List.range 4).all fun j ↦
        i == j || adjC (plcode c0 c1 c2 a b i) (plcode c0 c1 c2 a b j)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the test at the twelve pairs of links of each of the 192 squares
theorem adjAllB_eq : adjAllB = true := by decide +kernel

/-- The test holds at every two different links of every square. -/
theorem adjC_plcode {c0 c1 c2 a b i j : ℕ} (h0 : c0 < 4) (h1 : c1 < 4) (h2 : c2 < 4)
    (hb : b < 3) (ha : a < b) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    adjC (plcode c0 c1 c2 a b i) (plcode c0 c1 c2 a b j) = true := by
  have h := adjAllB_eq
  unfold adjAllB at h
  have h3 := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp
          (List.all_eq_true.mp
            (List.all_eq_true.mp
              (List.all_eq_true.mp h c0 (List.mem_range.mpr h0)) c1 (List.mem_range.mpr h1))
            c2 (List.mem_range.mpr h2)) b (List.mem_range.mpr hb)) a (List.mem_range.mpr ha))
      i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  rcases (Bool.or_eq_true _ _).mp h3 with h4 | h4
  · exact absurd (beq_iff_eq.mp h4) hij
  · exact h4

/-- A list of codes no two of which pass the test. -/
def nonAdjB (L : List ℕ) : Bool := L.all fun c ↦ L.all fun c' ↦ c == c' || !adjC c c'

/-- **A set of links whose codes pass no test is mutually free.** -/
theorem mutuallyFree_of_codes {T : Finset (Link3D M4)} {L : List ℕ}
    (hT : ∀ e ∈ T, lcode e ∈ L) (hL : nonAdjB L = true) : MutuallyFree T := by
  intro p i j hi hj
  by_contra hij
  have h1 := adjC_plcode (coord_lt p.1 0) (coord_lt p.1 1) (coord_lt p.1 2) p.2.1.2.isLt
    (Fin.lt_def.mp p.2.2) i.isLt j.isLt (fun e ↦ hij (Fin.ext e))
  rw [← lcode_plaqLinks p i, ← lcode_plaqLinks p j] at h1
  have h2 := List.all_eq_true.mp hL _ (hT _ hi)
  have h3 := List.all_eq_true.mp h2 _ (hT _ hj)
  rw [h1] at h3
  simp only [Bool.not_true, Bool.or_false, beq_iff_eq] at h3
  exact plaqLinks3D_ne (fun _ ↦ dvd_mul_right 2 2) p hij (lcode_injective h3)

/-- The links of a walk whose codes are in the list `L`. -/
def linksIn (w : List (Step M4)) (L : List ℕ) : Finset (Link3D M4) :=
  (linkSet w).filter fun e ↦ lcode e ∈ L

theorem mem_linksIn {w : List (Step M4)} {L : List ℕ} {e : Link3D M4} :
    e ∈ linksIn w L ↔ e ∈ w.map Prod.fst ∧ lcode e ∈ L := by
  rw [linksIn, Finset.mem_filter, linkSet, List.mem_toFinset]

theorem mutuallyFree_linksIn (w : List (Step M4)) {L : List ℕ} (hL : nonAdjB L = true) :
    MutuallyFree (linksIn w L) :=
  mutuallyFree_of_codes (fun _ he ↦ (mem_linksIn.mp he).2) hL

/-- **The number of the links of a walk with codes in a list**: the length of the list, when
its members are different codes of links of the walk. -/
theorem card_linksIn {w : List (Step M4)} {cs : List ℕ}
    (h : w.map (fun s ↦ lcode s.1) = cs) {L : List ℕ} (hLn : L.Nodup)
    (hL : ∀ c ∈ L, c ∈ cs) : (linksIn w L).card = L.length := by
  have himg : (linksIn w L).image lcode = L.toFinset := by
    ext c
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (mem_linksIn.mp he).2
    · intro hc
      have hc2 := hL c hc
      rw [← h] at hc2
      obtain ⟨s, hs, hsc⟩ := List.mem_map.mp hc2
      refine ⟨s.1, mem_linksIn.mpr ⟨List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩, hsc⟩
      rw [hsc]
      exact hc
  rw [← Finset.card_image_of_injective _ lcode_injective, himg,
    List.toFinset_card_of_nodup hLn]

end SideFour

end

end Aperanton.WalksByMovesOnTheTorus4D
