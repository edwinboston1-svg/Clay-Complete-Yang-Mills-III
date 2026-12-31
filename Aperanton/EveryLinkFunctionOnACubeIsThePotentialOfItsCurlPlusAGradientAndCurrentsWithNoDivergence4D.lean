/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D
import Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound

/-!
# Every link function on a cube is the potential of its curl plus a gradient

Namespace `Aperanton.CubeHomotopyAndCurrentsWithNoDivergence4D`.

## What it binds

The primitive along one axis `prim`, the mean along one axis `lineAvg`, the potential `pot` of a
family on the box of the radius `r` with its three components `pot1`, `pot2`, `pot3`, and
`sum_sq_pot_le` (the sum of the squares of the potential is at most `12 (2 r + 1)²` times that
of the family), all of root 2346; the box `boxZ4`, the curl `fieldStrengthZ4`, the differences
`fwdDiffZ4`, `bwdDiffZ4` of the integer lattice of four dimensions (root 705); `Pot` and
`Supported` of root 1749; `spanLength r = 2 r + 1` of root 1829.

## What it proves

1. `cone r Y` and `link_eq_pot_add_grad`: THE HOMOTOPY ON A CUBE. For EVERY link function `Y` of
   `ℤ⁴` (no hypothesis on its curl), at every site `x` with `-r ≤ x i` for all `i` and every
   direction `j`:

       Y x j = pot r (fieldStrengthZ4 Y) x j + fwdDiffZ4 j (cone r Y) x.

   The link function is the potential of root 2346 of its own curl plus the gradient of an
   explicit function of the sites. `prim_curl`, `fwdDiff_cone_zero`, `fwdDiff_cone_one`,
   `fwdDiff_cone_two`, `fwdDiff_cone_three`, `pot1_curl`, `pot2_curl`, `pot3_curl` are its steps.
2. `sum_mul_shift_eq`, `sum_mul_fwdDiff_eq`: SUMMATION BY PARTS ON A BOX. For a link function `h`
   that vanishes at the sites beyond the radius `t < r` and every function `φ` of the sites:
   `∑ x ∈ boxZ4 r, ∑ j, h x j * fwdDiffZ4 j φ x = -∑ x ∈ boxZ4 r, φ x * ∑ j, bwdDiffZ4 j (h · j) x`.
   `sum_mul_fwdDiff_eq_zero`: a current with no divergence does not pair with a gradient.
3. `pair_eq_pair_pot`: for such a current with no divergence and every link function `Y`:
   `∑ x ∈ boxZ4 r, ∑ j, h x j * Y x j = ∑ x ∈ boxZ4 r, ∑ j, h x j * pot r (fieldStrengthZ4 Y) x j`.
4. `sq_pair_le`: THE PAIRING OF A CURRENT WITH NO DIVERGENCE IS BOUNDED BY THE CURL. For `h` that
   vanishes beyond the radius `t < r`, with no divergence, and every link function `Y`:

       (∑ x ∈ boxZ4 r, ∑ j, h x j * Y x j)² ≤
         12 (2 r + 1)² · (∑ x ∈ boxZ4 r, ∑ j, h x j²) · ∑ x ∈ boxZ4 r, ∑ p, (curl Y) p x ².

## From which hypotheses

Statement 1: none. Statements 3 and 4: the current vanishes at the sites beyond the radius
`t < r` and its divergence `∑ j, bwdDiffZ4 j (h · j) x` is zero at every site.

## The constants at the values the hypotheses force

The constant `12 (2 r + 1)²` is that of `sum_sq_pot_le` of root 2346. For the current of one
face (`h` the four links of a face with the signs of its boundary, `t = 1`, `r = 2`) statement 4
reads `(curl Y at the face)² ≤ 12 · 25 · 4 · ∑ (curl Y)²`: the bound is `1200` where `1` holds.
The constant grows as the square of the side of the cube.

## The controls

A current with a divergence: `h` one link. Its pairing with `Y` is the value of `Y` at that
link, which no curl bounds (`Y` a gradient has the curl zero): the hypothesis of no divergence
is used, through statement 2. For the constant family `G 0 1 = 1` root 2346 records the
potential `x 0` along the axis `1`; here `Y x 1 = x 0` gives `cone r Y` constant along the axes
`0` and `1` and statement 1 reads `x 0 = x 0`.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4), which the two-point
clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every
level: the pull of a current through `J` levels has no divergence and is carried in a cube of
the side of the order `2^J`; by statement 4 its pairing with a link field is bounded by the curl
of the field on that cube, so it is the pairing of a field of the faces of the cube with the curl,
with the sum of squares at most `12 (2 r + 1)²` times that of the current. Root 2605 carries
that field of the faces to the periodic lattice.

## The row

Root 2346 gives a CLOSED family on a cube a potential with its norm (`fieldStrength_pot`,
`sum_sq_pot_le`); roots 1749 and 1829 give compact primitives of the curls of the links of a
box. A search of the statement index of 2026-12-22 23:22 (356,371 statements): the statements
that conclude on `pot r` are the eight of root 2346 (its curl and its norm); no statement
concludes the existence of a function of the sites with given differences (`∃ … fwdDiffZ4`), and
none takes the vanishing of a curl `fieldStrengthZ4 … = 0` or of a divergence
`∑ … bwdDiffZ4 … = 0` as a hypothesis.

## The proofs

Statement 1: the function is `prim 0 Y₀ + avg 0 (prim 1 Y₁) + avg 0 (avg 1 (prim 2 Y₂)) +
avg 0 (avg 1 (avg 2 (prim 3 Y₃)))`; the primitive along `i` of the component `(i, j)` of the curl
is `Y_j` less its mean along `i` less the difference along `j` of the primitive of `Y_i`
(`prim_curl`, from `prim_fwdDiff` and `fwdDiff_prim_ne` of root 2346), and the means telescope.
Statement 2: the shift of the box by one step along `j` is a bijection between the sites that
carry the two sums. Statement 4: statement 3, the inequality of Cauchy and Schwarz, and
`sum_sq_pot_le`.
-/

namespace Aperanton.CubeHomotopyAndCurrentsWithNoDivergence4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (spanLength)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (Pot Supported)
open Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D

set_option autoImplicit false
noncomputable section

/-! ## The components of a link function and the means of a difference of three functions -/

/-- The component of a link function along one axis, as a function of the sites. -/
def axisPart (Y : Pot) (j : Fin 4) (y : SiteZ4) : ℝ := Y y j

theorem lineAvg_sub3 (r : ℕ) (i : Fin 4) (a b c : SiteZ4 → ℝ) (x : SiteZ4) :
    lineAvg r i (fun y ↦ a y - b y - c y) x =
      lineAvg r i a x - lineAvg r i b x - lineAvg r i c x := by
  rw [lineAvg_sub r i (fun y ↦ a y - b y) c x, lineAvg_sub r i a b x]

theorem lineAvg_sub3_fun (r : ℕ) (i : Fin 4) (a b c : SiteZ4 → ℝ) :
    lineAvg r i (fun y ↦ a y - b y - c y) =
      fun z ↦ lineAvg r i a z - lineAvg r i b z - lineAvg r i c z :=
  funext fun z ↦ lineAvg_sub3 r i a b c z

variable {r : ℕ} {x : SiteZ4}

/-- **THE PRIMITIVE OF A COMPONENT OF A CURL.** The primitive along the axis `i` of the component
`(i, j)` of the curl of a link function is the component `j` of the function less its mean along
`i` less the difference along `j` of the primitive of its component `i`. -/
theorem prim_curl {i j : Fin 4} (hij : j ≠ i) (Y : Pot) (hx : -(r : ℤ) ≤ x i) :
    prim r i (fieldStrengthZ4 Y i j) x =
      Y x j - lineAvg r i (axisPart Y j) x - fwdDiffZ4 j (prim r i (axisPart Y i)) x := by
  have e : fieldStrengthZ4 Y i j =
      fun y ↦ fwdDiffZ4 i (axisPart Y j) y - fwdDiffZ4 j (axisPart Y i) y := rfl
  rw [e, prim_sub, prim_fwdDiff (axisPart Y j) hx, fwdDiff_prim_ne hij]
  rfl

/-! ## The function of the sites and its differences -/

/-- The function of the sites whose differences are a link function less the potential of its
curl: the primitives of the components along their own axes, each averaged over the axes before
its own. -/
def cone (r : ℕ) (Y : Pot) (x : SiteZ4) : ℝ :=
  prim r 0 (axisPart Y 0) x + lineAvg r 0 (prim r 1 (axisPart Y 1)) x +
    lineAvg r 0 (lineAvg r 1 (prim r 2 (axisPart Y 2))) x +
      lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3)))) x

theorem fwdDiff_cone (j : Fin 4) (Y : Pot) (x : SiteZ4) :
    fwdDiffZ4 j (cone r Y) x =
      fwdDiffZ4 j (prim r 0 (axisPart Y 0)) x +
        fwdDiffZ4 j (lineAvg r 0 (prim r 1 (axisPart Y 1))) x +
          fwdDiffZ4 j (lineAvg r 0 (lineAvg r 1 (prim r 2 (axisPart Y 2)))) x +
            fwdDiffZ4 j (lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3))))) x := by
  unfold fwdDiffZ4 cone
  ring

theorem fwdDiff_cone_zero (Y : Pot) (hx0 : -(r : ℤ) ≤ x 0) :
    fwdDiffZ4 0 (cone r Y) x = Y x 0 := by
  rw [fwdDiff_cone, fwdDiff_prim_same (axisPart Y 0) hx0, fwdDiff_lineAvg_same,
    fwdDiff_lineAvg_same, fwdDiff_lineAvg_same, add_zero, add_zero, add_zero]
  rfl

theorem fwdDiff_cone_one (Y : Pot) (hx1 : -(r : ℤ) ≤ x 1) :
    fwdDiffZ4 1 (cone r Y) x =
      fwdDiffZ4 1 (prim r 0 (axisPart Y 0)) x + lineAvg r 0 (axisPart Y 1) x := by
  have h1 : fwdDiffZ4 1 (lineAvg r 0 (prim r 1 (axisPart Y 1))) x =
      lineAvg r 0 (axisPart Y 1) x := by
    rw [fwdDiff_lineAvg_ne (by decide : (1 : Fin 4) ≠ 0)]
    exact lineAvg_congr fun a _ ↦ fwdDiff_prim_same (axisPart Y 1) (by
      rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      exact hx1)
  have h2 : fwdDiffZ4 1 (lineAvg r 0 (lineAvg r 1 (prim r 2 (axisPart Y 2)))) x = 0 := by
    rw [fwdDiff_lineAvg_ne (by decide : (1 : Fin 4) ≠ 0)]
    have e : fwdDiffZ4 1 (lineAvg r 1 (prim r 2 (axisPart Y 2))) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ fwdDiff_lineAvg_same r 1 _ y
    rw [e, lineAvg_zero]
  have h3 : fwdDiffZ4 1
      (lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3))))) x = 0 := by
    rw [fwdDiff_lineAvg_ne (by decide : (1 : Fin 4) ≠ 0)]
    have e : fwdDiffZ4 1 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3)))) =
        fun _ ↦ (0 : ℝ) := funext fun y ↦ fwdDiff_lineAvg_same r 1 _ y
    rw [e, lineAvg_zero]
  rw [fwdDiff_cone, h1, h2, h3, add_zero, add_zero]

theorem fwdDiff_cone_two (Y : Pot) (hx2 : -(r : ℤ) ≤ x 2) :
    fwdDiffZ4 2 (cone r Y) x =
      fwdDiffZ4 2 (prim r 0 (axisPart Y 0)) x +
        lineAvg r 0 (fwdDiffZ4 2 (prim r 1 (axisPart Y 1))) x +
          lineAvg r 0 (lineAvg r 1 (axisPart Y 2)) x := by
  have h1 : fwdDiffZ4 2 (lineAvg r 0 (prim r 1 (axisPart Y 1))) x =
      lineAvg r 0 (fwdDiffZ4 2 (prim r 1 (axisPart Y 1))) x :=
    fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 0) _ x
  have h2 : fwdDiffZ4 2 (lineAvg r 0 (lineAvg r 1 (prim r 2 (axisPart Y 2)))) x =
      lineAvg r 0 (lineAvg r 1 (axisPart Y 2)) x := by
    rw [fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 0)]
    refine lineAvg_congr fun c _ ↦ ?_
    rw [fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 1)]
    exact lineAvg_congr fun b _ ↦ fwdDiff_prim_same (axisPart Y 2) (by
      rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
      exact hx2)
  have h3 : fwdDiffZ4 2
      (lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3))))) x = 0 := by
    rw [fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 0)]
    have e : fwdDiffZ4 2 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3)))) =
        fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [fwdDiff_lineAvg_ne (by decide : (2 : Fin 4) ≠ 1)]
      have e2 : fwdDiffZ4 2 (lineAvg r 2 (prim r 3 (axisPart Y 3))) = fun _ ↦ (0 : ℝ) :=
        funext fun z ↦ fwdDiff_lineAvg_same r 2 _ z
      rw [e2, lineAvg_zero]
    rw [e, lineAvg_zero]
  rw [fwdDiff_cone, h1, h2, h3, add_zero]

theorem fwdDiff_cone_three (Y : Pot) (hx3 : -(r : ℤ) ≤ x 3) :
    fwdDiffZ4 3 (cone r Y) x =
      fwdDiffZ4 3 (prim r 0 (axisPart Y 0)) x +
        lineAvg r 0 (fwdDiffZ4 3 (prim r 1 (axisPart Y 1))) x +
          lineAvg r 0 (lineAvg r 1 (fwdDiffZ4 3 (prim r 2 (axisPart Y 2)))) x +
            lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (axisPart Y 3))) x := by
  have h1 : fwdDiffZ4 3 (lineAvg r 0 (prim r 1 (axisPart Y 1))) x =
      lineAvg r 0 (fwdDiffZ4 3 (prim r 1 (axisPart Y 1))) x :=
    fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 0) _ x
  have h2 : fwdDiffZ4 3 (lineAvg r 0 (lineAvg r 1 (prim r 2 (axisPart Y 2)))) x =
      lineAvg r 0 (lineAvg r 1 (fwdDiffZ4 3 (prim r 2 (axisPart Y 2)))) x := by
    rw [fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 0)]
    exact lineAvg_congr fun c _ ↦ fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 1) _ _
  have h3 : fwdDiffZ4 3
      (lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (prim r 3 (axisPart Y 3))))) x =
      lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (axisPart Y 3))) x := by
    rw [fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 0)]
    refine lineAvg_congr fun c _ ↦ ?_
    rw [fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 1)]
    refine lineAvg_congr fun b _ ↦ ?_
    rw [fwdDiff_lineAvg_ne (by decide : (3 : Fin 4) ≠ 2)]
    exact lineAvg_congr fun a _ ↦ fwdDiff_prim_same (axisPart Y 3) (by
      rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
      exact hx3)
  rw [fwdDiff_cone, h1, h2, h3]

/-! ## The potential of the curl of a link function -/

theorem pot1_curl (Y : Pot) (hx0 : -(r : ℤ) ≤ x 0) :
    pot1 r (fieldStrengthZ4 Y) x =
      Y x 1 - lineAvg r 0 (axisPart Y 1) x - fwdDiffZ4 1 (prim r 0 (axisPart Y 0)) x :=
  prim_curl (by decide : (1 : Fin 4) ≠ 0) Y hx0

theorem pot2_curl (Y : Pot) (hx0 : -(r : ℤ) ≤ x 0) (hx1 : -(r : ℤ) ≤ x 1) :
    pot2 r (fieldStrengthZ4 Y) x =
      Y x 2 - fwdDiffZ4 2 (prim r 0 (axisPart Y 0)) x -
        lineAvg r 0 (fwdDiffZ4 2 (prim r 1 (axisPart Y 1))) x -
          lineAvg r 0 (lineAvg r 1 (axisPart Y 2)) x := by
  have h1 : prim r 0 (fieldStrengthZ4 Y 0 2) x =
      Y x 2 - lineAvg r 0 (axisPart Y 2) x - fwdDiffZ4 2 (prim r 0 (axisPart Y 0)) x :=
    prim_curl (by decide : (2 : Fin 4) ≠ 0) Y hx0
  have h2 : lineAvg r 0 (prim r 1 (fieldStrengthZ4 Y 1 2)) x =
      lineAvg r 0 (axisPart Y 2) x - lineAvg r 0 (lineAvg r 1 (axisPart Y 2)) x -
        lineAvg r 0 (fwdDiffZ4 2 (prim r 1 (axisPart Y 1))) x := by
    rw [← lineAvg_sub3]
    exact lineAvg_congr fun a _ ↦ prim_curl (by decide : (2 : Fin 4) ≠ 1) Y (by
      rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      exact hx1)
  unfold pot2
  rw [h1, h2]
  ring

theorem pot3_curl (Y : Pot) (hx0 : -(r : ℤ) ≤ x 0) (hx1 : -(r : ℤ) ≤ x 1)
    (hx2 : -(r : ℤ) ≤ x 2) :
    pot3 r (fieldStrengthZ4 Y) x =
      Y x 3 - fwdDiffZ4 3 (prim r 0 (axisPart Y 0)) x -
        lineAvg r 0 (fwdDiffZ4 3 (prim r 1 (axisPart Y 1))) x -
          lineAvg r 0 (lineAvg r 1 (fwdDiffZ4 3 (prim r 2 (axisPart Y 2)))) x -
            lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (axisPart Y 3))) x := by
  have h1 : prim r 0 (fieldStrengthZ4 Y 0 3) x =
      Y x 3 - lineAvg r 0 (axisPart Y 3) x - fwdDiffZ4 3 (prim r 0 (axisPart Y 0)) x :=
    prim_curl (by decide : (3 : Fin 4) ≠ 0) Y hx0
  have h2 : lineAvg r 0 (prim r 1 (fieldStrengthZ4 Y 1 3)) x =
      lineAvg r 0 (axisPart Y 3) x - lineAvg r 0 (lineAvg r 1 (axisPart Y 3)) x -
        lineAvg r 0 (fwdDiffZ4 3 (prim r 1 (axisPart Y 1))) x := by
    rw [← lineAvg_sub3]
    exact lineAvg_congr fun a _ ↦ prim_curl (by decide : (3 : Fin 4) ≠ 1) Y (by
      rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      exact hx1)
  have h3 : lineAvg r 0 (lineAvg r 1 (prim r 2 (fieldStrengthZ4 Y 2 3))) x =
      lineAvg r 0 (lineAvg r 1 (axisPart Y 3)) x -
        lineAvg r 0 (lineAvg r 1 (lineAvg r 2 (axisPart Y 3))) x -
          lineAvg r 0 (lineAvg r 1 (fwdDiffZ4 3 (prim r 2 (axisPart Y 2)))) x := by
    have e1 : lineAvg r 0 (lineAvg r 1 (prim r 2 (fieldStrengthZ4 Y 2 3))) x =
        lineAvg r 0 (lineAvg r 1 (fun y ↦ axisPart Y 3 y - lineAvg r 2 (axisPart Y 3) y -
          fwdDiffZ4 3 (prim r 2 (axisPart Y 2)) y)) x :=
      lineAvg_congr fun c _ ↦ lineAvg_congr fun b _ ↦
        prim_curl (by decide : (3 : Fin 4) ≠ 2) Y (by
          rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
          exact hx2)
    rw [e1, lineAvg_sub3_fun, lineAvg_sub3]
  unfold pot3
  rw [h1, h2, h3]
  ring

/-! ## The homotopy on a cube -/

/-- **THE HOMOTOPY ON A CUBE.** Every link function of `ℤ⁴` is, at the sites with every
coordinate at least `-r`, the potential of its own curl on the box of the radius `r` plus the
gradient of the function `cone r Y`. No hypothesis is made on the curl. -/
theorem link_eq_pot_add_grad (Y : Pot) (hx : ∀ i : Fin 4, -(r : ℤ) ≤ x i) (j : Fin 4) :
    Y x j = pot r (fieldStrengthZ4 Y) x j + fwdDiffZ4 j (cone r Y) x := by
  have key : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases key j with rfl | rfl | rfl | rfl
  · change Y x 0 = 0 + fwdDiffZ4 0 (cone r Y) x
    rw [fwdDiff_cone_zero Y (hx 0), zero_add]
  · change Y x 1 = pot1 r (fieldStrengthZ4 Y) x + fwdDiffZ4 1 (cone r Y) x
    rw [pot1_curl Y (hx 0), fwdDiff_cone_one Y (hx 1)]
    ring
  · change Y x 2 = pot2 r (fieldStrengthZ4 Y) x + fwdDiffZ4 2 (cone r Y) x
    rw [pot2_curl Y (hx 0) (hx 1), fwdDiff_cone_two Y (hx 2)]
    ring
  · change Y x 3 = pot3 r (fieldStrengthZ4 Y) x + fwdDiffZ4 3 (cone r Y) x
    rw [pot3_curl Y (hx 0) (hx 1) (hx 2), fwdDiff_cone_three Y (hx 3)]
    ring

/-! ## Summation by parts on a box -/

variable {t : ℕ}

/-- The sum over the box of a link function that vanishes beyond a smaller radius against a
function of the site one step on is the sum of the link function one step back against the
function. -/
theorem sum_mul_shift_eq (htr : t < r) {h : Pot} (hs : Supported t h) (φ : SiteZ4 → ℝ)
    (j : Fin 4) :
    ∑ x ∈ boxZ4 r, h x j * φ (shiftZ4 x j) = ∑ y ∈ boxZ4 r, h (unshiftZ4 y j) j * φ y := by
  refine Finset.sum_bij_ne_zero (fun a _ _ ↦ shiftZ4 a j) ?_ ?_ ?_ ?_
  · intro a _ ha
    have h1 : h a j ≠ 0 := fun h0 ↦ ha (by
      change h a j * φ (shiftZ4 a j) = 0
      rw [h0, zero_mul])
    have h2 : infNormZ4 a ≤ t := by
      by_contra hc
      exact h1 (hs a (by omega) j)
    have h3 := (infNormZ4_shift_le a j).1
    have h4 : infNormZ4 (shiftZ4 a j) ≤ r := by omega
    exact (mem_boxZ4_iff r (shiftZ4 a j)).mpr h4
  · intro a₁ _ _ a₂ _ _ he
    have h1 : unshiftZ4 (shiftZ4 a₁ j) j = unshiftZ4 (shiftZ4 a₂ j) j :=
      congrArg (fun z ↦ unshiftZ4 z j) he
    rwa [unshiftZ4_shiftZ4, unshiftZ4_shiftZ4] at h1
  · intro b _ hne
    have h1 : h (unshiftZ4 b j) j ≠ 0 := fun h0 ↦ hne (by
      change h (unshiftZ4 b j) j * φ b = 0
      rw [h0, zero_mul])
    have h2 : infNormZ4 (unshiftZ4 b j) ≤ t := by
      by_contra hc
      exact h1 (hs _ (by omega) j)
    have h4 : infNormZ4 (unshiftZ4 b j) ≤ r := by omega
    have h5 : h (unshiftZ4 b j) j * φ (shiftZ4 (unshiftZ4 b j) j) ≠ 0 := by
      rw [shiftZ4_unshiftZ4]
      exact hne
    exact ⟨unshiftZ4 b j, (mem_boxZ4_iff r (unshiftZ4 b j)).mpr h4, h5, shiftZ4_unshiftZ4 b j⟩
  · intro a _ _
    rw [unshiftZ4_shiftZ4]

/-- **SUMMATION BY PARTS ON A BOX.** For a link function that vanishes at the sites beyond the
radius `t < r`: its pairing over the box of the radius `r` with the gradient of a function of
the sites is minus the pairing of its divergence with the function. -/
theorem sum_mul_fwdDiff_eq (htr : t < r) {h : Pot} (hs : Supported t h) (φ : SiteZ4 → ℝ) :
    ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * fwdDiffZ4 j φ x =
      -∑ x ∈ boxZ4 r, φ x * ∑ j : Fin 4, bwdDiffZ4 j (axisPart h j) x := by
  have h1 : ∀ j : Fin 4, ∑ x ∈ boxZ4 r, h x j * fwdDiffZ4 j φ x =
      -∑ x ∈ boxZ4 r, φ x * bwdDiffZ4 j (axisPart h j) x := by
    intro j
    have e := sum_mul_shift_eq htr hs φ j
    have e2 : ∑ x ∈ boxZ4 r, h x j * fwdDiffZ4 j φ x =
        ∑ x ∈ boxZ4 r, h x j * φ (shiftZ4 x j) - ∑ x ∈ boxZ4 r, h x j * φ x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold fwdDiffZ4
      ring
    rw [e2, e, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold bwdDiffZ4 axisPart
    ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_neg_distrib, neg_inj,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]

/-- A current with no divergence, carried within a smaller radius, does not pair with a
gradient. -/
theorem sum_mul_fwdDiff_eq_zero (htr : t < r) {h : Pot} (hs : Supported t h)
    (hdiv : ∀ x, ∑ j : Fin 4, bwdDiffZ4 j (axisPart h j) x = 0) (φ : SiteZ4 → ℝ) :
    ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * fwdDiffZ4 j φ x = 0 := by
  rw [sum_mul_fwdDiff_eq htr hs φ, neg_eq_zero]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [hdiv x, mul_zero]

/-! ## The pairing of a current with no divergence -/

/-- A current with no divergence, carried within the radius `t < r`, pairs with a link function
as it pairs with the potential of the curl of the function. -/
theorem pair_eq_pair_pot (htr : t < r) {h : Pot} (hs : Supported t h)
    (hdiv : ∀ x, ∑ j : Fin 4, bwdDiffZ4 j (axisPart h j) x = 0) (Y : Pot) :
    ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * Y x j =
      ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * pot r (fieldStrengthZ4 Y) x j := by
  have h0 := sum_mul_fwdDiff_eq_zero htr hs hdiv (cone r Y)
  have h1 : ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * Y x j =
      ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * pot r (fieldStrengthZ4 Y) x j +
        ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * fwdDiffZ4 j (cone r Y) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlow : ∀ i : Fin 4, -(r : ℤ) ≤ x i := fun i ↦
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) i)).1
    rw [← mul_add, ← link_eq_pot_add_grad Y hlow j]
  rw [h1, h0, add_zero]

/-- **THE PAIRING OF A CURRENT WITH NO DIVERGENCE IS BOUNDED BY THE CURL.** For a link function
`h` that vanishes at the sites beyond the radius `t < r` and has no divergence, and every link
function `Y`: the square of the pairing of `h` with `Y` is at most `12 (2 r + 1)²` times the sum
of the squares of `h` times the sum over the faces based in the box of the radius `r` of the
squares of the curl of `Y`. -/
theorem sq_pair_le (htr : t < r) {h : Pot} (hs : Supported t h)
    (hdiv : ∀ x, ∑ j : Fin 4, bwdDiffZ4 j (axisPart h j) x = 0) (Y : Pot) :
    (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * Y x j) ^ 2 ≤
      12 * spanLength r ^ 2 * (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j ^ 2) *
        ∑ x ∈ boxZ4 r, ∑ p : Plane, fieldStrengthZ4 Y p.1.1 p.1.2 x ^ 2 := by
  rw [pair_eq_pair_pot htr hs hdiv Y]
  have h1 : (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * pot r (fieldStrengthZ4 Y) x j) ^ 2 ≤
      (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j ^ 2) *
        ∑ x ∈ boxZ4 r, ∑ j : Fin 4, pot r (fieldStrengthZ4 Y) x j ^ 2 := by
    have e := Finset.sum_mul_sq_le_sq_mul_sq (boxZ4 r ×ˢ (Finset.univ : Finset (Fin 4)))
      (fun z : SiteZ4 × Fin 4 ↦ h z.1 z.2) (fun z ↦ pot r (fieldStrengthZ4 Y) z.1 z.2)
    simp only [Finset.sum_product] at e
    exact e
  have h2 := sum_sq_pot_le r (fieldStrengthZ4 Y)
  have h0 : 0 ≤ ∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j * pot r (fieldStrengthZ4 Y) x j) ^ 2
      ≤ (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j ^ 2) *
          ∑ x ∈ boxZ4 r, ∑ j : Fin 4, pot r (fieldStrengthZ4 Y) x j ^ 2 := h1
    _ ≤ (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j ^ 2) *
          (12 * spanLength r ^ 2 *
            ∑ x ∈ boxZ4 r, ∑ p : Plane, fieldStrengthZ4 Y p.1.1 p.1.2 x ^ 2) :=
        mul_le_mul_of_nonneg_left h2 h0
    _ = 12 * spanLength r ^ 2 * (∑ x ∈ boxZ4 r, ∑ j : Fin 4, h x j ^ 2) *
          ∑ x ∈ boxZ4 r, ∑ p : Plane, fieldStrengthZ4 Y p.1.1 p.1.2 x ^ 2 := by ring

end

end Aperanton.CubeHomotopyAndCurrentsWithNoDivergence4D
