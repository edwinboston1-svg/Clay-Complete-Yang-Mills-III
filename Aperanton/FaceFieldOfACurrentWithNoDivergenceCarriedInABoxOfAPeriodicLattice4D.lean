/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EveryLinkFunctionOnACubeIsThePotentialOfItsCurlPlusAGradientAndCurrentsWithNoDivergence4D
import Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D
import Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D

/-!
# The face field of a current with no divergence carried in a box of a periodic lattice

Namespace `Aperanton.FaceFieldOfACurrentCarriedInABox4D`.

## What it binds

The periodic lattice of the side `M` with its sites `TSite M`, its faces `TFace M`, the classes
`red M` of the sites of `ℤ⁴` (`red_shift`, `red_unshift`, `red_inj`) and the curl `curlLin M`
with `curlLin_apply`, of root 2342; `sq_pair_le` of root 2598 (the pairing of a current with no
divergence of `ℤ⁴` is bounded by the curl on a cube); `Pot`, `Supported` of
root 1749; `spanLength r = 2 r + 1` of root 1829; `exists_normal_solution` of root 2499 (the
normal equation of a linear map of fields over finite index sets).

## What it proves

1. `readAt M c Y`, `cutAt M c t h`, `Carried c t h`: a link function of the periodic lattice
   read on `ℤ⁴` from a site `c`; a link function cut to the box of the radius `t` about `c`; a
   link function that vanishes at every site that is not `c + red x` with `infNormZ4 x ≤ t`.
   `fieldStrength_readAt` (the curl of the reading is the curl on the periodic lattice),
   `red_add_inj`, `cutAt_eq`, `cutAt_supported`, `div_cutAt` (a carried link function with no
   divergence has a cut with no divergence), `sum_box_eq`, `sum_cutAt_mul_readAt`,
   `sum_cutAt_sq`.
2. `sq_pair_le_curl`: THE PAIRING OF A CURRENT WITH NO DIVERGENCE IS BOUNDED BY THE CURL ON THE
   BOX. For `h` carried in the box of the radius `t` about `c`, with no divergence, `t < r` and
   `2 r + 2 < M`, and every link function `Y` of the periodic lattice:

       (∑ τ, ∑ j, h τ j * Y τ j)² ≤ 12 (2 r + 1)² · (∑ τ, ∑ j, h τ j²) ·
         ∑ x ∈ boxZ4 r, ∑ p, (curlLin M Y (c + red M x, p))².

3. `pairLink`, `boxCurl`, `sum_boxFaces`, `sum_inner_pairLink`, `sum_inner_boxCurl`,
   `le_of_sq_le_mul` and `exists_face_field`: THE FACE FIELD. Under the same hypotheses there
   is a field `β` of the faces of the box of the radius `r` with

       ∑ τ, ∑ j, h τ j * A τ j = ∑ x ∈ boxZ4 r, ∑ p, β x p * curlLin M A (c + red M x, p)

   at EVERY link function `A`, and `∑ x ∈ boxZ4 r, ∑ p, β x p² ≤ 12 (2 r + 1)² · ∑ τ, ∑ j, h τ j²`.

## From which hypotheses

The current vanishes off the box of the radius `t` about `c`; its divergence
`∑ j, (h τ j - h (τ - e_j) j)` is zero at every site; `t < r` and `2 r + 2 < M`.

## The constants at the values the hypotheses force

The constant `12 (2 r + 1)²` is that of root 2346. For the current of one face (`t = 1`,
`r = 2`, `∑ h² = 4`) the face field that is one at the face has the sum of squares `1`; the bound
reads `1200`. The constant grows as the square of the side of the box.

## The controls

A current with a divergence (`h` one link): no field of the faces pairs with every curl as `h`
pairs with the link function, since `h` pairs with a gradient; the hypothesis is used. On a
lattice of a side at most `2 r + 2` the box of the radius `r + 1` meets its own images and the
classes of two of its sites coincide; `red_inj` is used at that radius.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4), which the two-point
clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every
level: the pull of a current through `J` levels has no divergence, is carried in a box of the
radius of the order `2^J` and has the squared norm of the order `4^(-J)` (root 2588); statement 3
writes its pairing with every link field as the pairing of a field of the faces of that box with
the curl, with the sum of squares of the order one, so that the pairing of the curls of two
potentials is a sum of entries of the projection on the curls (root 2603).

## The row

Root 2346 gives a closed family on a cube of `ℤ⁴` a potential with its norm; root 2598 turns it
into the bound of the pairing of a current with no divergence by the curl, on `ℤ⁴`; root 2342
holds the periodic lattice with the classes of the sites. A search of the statement index of
2026-12-22 23:22 (356,371 statements) by the conclusion (`curlLin`: three statements, all of
root 2342, each read) finds no statement that writes a link function with no divergence as the
pairing of a field of the faces with the curl.

## The proofs

Statement 2: the cut of `h` and the reading of `Y` are link functions of `ℤ⁴`; the cut vanishes
beyond the radius `t` and has no divergence (the sites within `t + 2` of the centre have
different classes); the sums over the box are the sums over the periodic lattice; `sq_pair_le`.
Statement 3: the normal equation of the linear map `A ↦ (curlLin M A (c + red M x, p))` over the
faces of the box has a solution `u` for `h`, because by statement 2 `h` pairs to zero with every
link function whose curl vanishes on the box; `β` is the curl of `u` on the box; its sum of
squares is the pairing of `h` with `u`, bounded by statement 2.
-/

namespace Aperanton.FaceFieldOfACurrentCarriedInABox4D

open scoped RealInnerProductSpace
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (spanLength)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (Pot Supported)
open Aperanton.CubeHomotopyAndCurrentsWithNoDivergence4D (axisPart sq_pair_le)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (exists_normal_solution)
open Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D

set_option autoImplicit false
noncomputable section

variable {M : ℕ}

/-! ## A link function of the periodic lattice read on `ℤ⁴` -/

/-- The link function of `ℤ⁴` that reads a link function of the periodic lattice from the site
`c`. -/
def readAt (M : ℕ) (c : TSite M) (Y : TSite M → Fin 4 → ℝ) : Pot :=
  fun x j ↦ Y (c + red M x) j

/-- The link function of `ℤ⁴` that carries a link function of the periodic lattice on the box of
the radius `t` about the site `c`, and vanishes beyond it. -/
def cutAt (M : ℕ) (c : TSite M) (t : ℕ) (h : TSite M → Fin 4 → ℝ) : Pot :=
  fun x j ↦ if infNormZ4 x ≤ t then h (c + red M x) j else 0

/-- A link function of the periodic lattice is carried in the box of the radius `t` about the
site `c`: it vanishes at every site that is not the class of a site of that box. -/
def Carried (c : TSite M) (t : ℕ) (h : TSite M → Fin 4 → ℝ) : Prop :=
  ∀ τ : TSite M, (∀ x : SiteZ4, infNormZ4 x ≤ t → c + red M x ≠ τ) → ∀ j : Fin 4, h τ j = 0

theorem cutAt_supported (c : TSite M) (t : ℕ) (h : TSite M → Fin 4 → ℝ) :
    Supported t (cutAt M c t h) :=
  fun _ hy _ ↦ ite_eq_right (by omega)

/-- The curl of the reading on `ℤ⁴` is the curl on the periodic lattice. -/
theorem fieldStrength_readAt (c : TSite M) (Y : TSite M → Fin 4 → ℝ) (p : Plane) (x : SiteZ4) :
    fieldStrengthZ4 (readAt M c Y) p.1.1 p.1.2 x = curlLin M Y (c + red M x, p) := by
  rw [curlLin_apply]
  simp only [fieldStrengthZ4, fwdDiffZ4, readAt, red_shift, add_assoc]

/-- Two sites of `ℤ⁴` whose sup norms add up to less than the side have different classes
about a site, unless they are equal. -/
theorem red_add_inj {c : TSite M} {x z : SiteZ4} (hxz : infNormZ4 x + infNormZ4 z < M)
    (h : c + red M x = c + red M z) : x = z := by
  refine red_inj hxz (add_left_cancel h) fun i ↦ ?_
  have h1 : (x i).natAbs ≤ infNormZ4 x :=
    Finset.le_sup (f := fun k : Fin 4 ↦ (x k).natAbs) (Finset.mem_univ i)
  have h2 : (z i).natAbs ≤ infNormZ4 z :=
    Finset.le_sup (f := fun k : Fin 4 ↦ (z k).natAbs) (Finset.mem_univ i)
  omega

/-- At a site of `ℤ⁴` whose sup norm plus `t` is below the side, the cut of a carried link
function is the link function at the class of the site. -/
theorem cutAt_eq {c : TSite M} {t : ℕ} {h : TSite M → Fin 4 → ℝ} (hc : Carried c t h)
    {z : SiteZ4} (hz : t + infNormZ4 z < M) (j : Fin 4) :
    cutAt M c t h z j = h (c + red M z) j := by
  unfold cutAt
  by_cases hzt : infNormZ4 z ≤ t
  · exact ite_eq_left hzt
  · rw [ite_eq_right hzt]
    refine (hc (c + red M z) (fun x hx he ↦ ?_) j).symm
    have h1 : x = z := red_add_inj (by omega) he
    rw [h1] at hx
    exact hzt hx

/-- **A CARRIED LINK FUNCTION WITH NO DIVERGENCE HAS A CUT WITH NO DIVERGENCE.** -/
theorem div_cutAt {c : TSite M} {t : ℕ} {h : TSite M → Fin 4 → ℝ} (hc : Carried c t h)
    (hM : 2 * t + 3 < M)
    (hdiv : ∀ τ : TSite M, ∑ j : Fin 4, (h τ j - h (τ - Pi.single j 1) j) = 0) (x : SiteZ4) :
    ∑ j : Fin 4, bwdDiffZ4 j (axisPart (cutAt M c t h) j) x = 0 := by
  by_cases hx : infNormZ4 x ≤ t + 1
  · refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (hdiv (c + red M x))
    have h3 := (infNormZ4_shift_le x j).2
    have hz1 : t + infNormZ4 x < M := by omega
    have hz2 : t + infNormZ4 (unshiftZ4 x j) < M := by omega
    change cutAt M c t h x j - cutAt M c t h (unshiftZ4 x j) j = _
    rw [cutAt_eq hc hz1 j, cutAt_eq hc hz2 j, red_unshift, add_sub_assoc]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h3 := (infNormZ4_shift_le (unshiftZ4 x j) j).1
    rw [shiftZ4_unshiftZ4] at h3
    have hx1 : ¬ infNormZ4 x ≤ t := by omega
    have hx2 : ¬ infNormZ4 (unshiftZ4 x j) ≤ t := by omega
    change cutAt M c t h x j - cutAt M c t h (unshiftZ4 x j) j = 0
    unfold cutAt
    rw [ite_eq_right hx1, ite_eq_right hx2, sub_zero]

/-! ## The sums over the box and over the periodic lattice -/

/-- A sum over the box of the radius `r` of a function of the class about `c` is the sum over the
periodic lattice, for a function that vanishes off the classes of the box. -/
theorem sum_box_eq [NeZero M] {c : TSite M} {r : ℕ} (hM : 2 * r < M) (g : TSite M → ℝ)
    (hg : ∀ τ : TSite M, (∀ x : SiteZ4, infNormZ4 x ≤ r → c + red M x ≠ τ) → g τ = 0) :
    ∑ x ∈ boxZ4 r, g (c + red M x) = ∑ τ : TSite M, g τ := by
  classical
  have hinj : Set.InjOn (fun x : SiteZ4 ↦ c + red M x) (boxZ4 r : Set SiteZ4) := by
    intro x hx z hz he
    have h1 : infNormZ4 x ≤ r := (mem_boxZ4_iff _ _).mp hx
    have h2 : infNormZ4 z ≤ r := (mem_boxZ4_iff _ _).mp hz
    exact red_add_inj (by omega) he
  have hzero : ∀ τ ∈ (Finset.univ : Finset (TSite M)),
      τ ∉ (boxZ4 r).image (fun x : SiteZ4 ↦ c + red M x) → g τ = 0 := by
    intro τ _ hτ
    refine hg τ fun x hx he ↦ hτ ?_
    exact Finset.mem_image.mpr ⟨x, (mem_boxZ4_iff _ _).mpr hx, he⟩
  have hs := Finset.sum_subset (f := g)
    (Finset.subset_univ ((boxZ4 r).image fun x : SiteZ4 ↦ c + red M x)) hzero
  rw [← hs, Finset.sum_image hinj]

/-- The pairing over the box of the cut of a carried link function with the reading of a link
function is their pairing on the periodic lattice. -/
theorem sum_cutAt_mul_readAt [NeZero M] {c : TSite M} {t r : ℕ} (htr : t ≤ r) (hM : 2 * r < M)
    {h : TSite M → Fin 4 → ℝ} (hc : Carried c t h) (Y : TSite M → Fin 4 → ℝ) :
    ∑ x ∈ boxZ4 r, ∑ j : Fin 4, cutAt M c t h x j * readAt M c Y x j =
      ∑ τ : TSite M, ∑ j : Fin 4, h τ j * Y τ j := by
  have h1 : ∀ x ∈ boxZ4 r, ∑ j : Fin 4, cutAt M c t h x j * readAt M c Y x j =
      ∑ j : Fin 4, h (c + red M x) j * Y (c + red M x) j := by
    intro x hx
    have hx' : infNormZ4 x ≤ r := (mem_boxZ4_iff _ _).mp hx
    have hz : t + infNormZ4 x < M := by omega
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cutAt_eq hc hz j]
    rfl
  rw [Finset.sum_congr rfl h1]
  refine sum_box_eq hM (fun τ ↦ ∑ j : Fin 4, h τ j * Y τ j) fun τ hτ ↦ ?_
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : h τ j = 0 := hc τ (fun x hx ↦ hτ x (hx.trans htr)) j
  rw [h0, zero_mul]

/-- The sum over the box of the squares of the cut is the sum over the periodic lattice of the
squares of the link function. -/
theorem sum_cutAt_sq [NeZero M] {c : TSite M} {t r : ℕ} (htr : t ≤ r) (hM : 2 * r < M)
    {h : TSite M → Fin 4 → ℝ} (hc : Carried c t h) :
    ∑ x ∈ boxZ4 r, ∑ j : Fin 4, cutAt M c t h x j ^ 2 =
      ∑ τ : TSite M, ∑ j : Fin 4, h τ j ^ 2 := by
  have h1 := sum_cutAt_mul_readAt htr hM hc h
  have h2 : ∀ x ∈ boxZ4 r, ∑ j : Fin 4, cutAt M c t h x j ^ 2 =
      ∑ j : Fin 4, cutAt M c t h x j * readAt M c h x j := by
    intro x _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold cutAt readAt
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl h2, h1]
  exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (h τ j)).symm

/-! ## The pairing of a current with no divergence is bounded by the curl on the box -/

/-- **THE PAIRING OF A CURRENT WITH NO DIVERGENCE IS BOUNDED BY THE CURL ON THE BOX.** For a link
function `h` of the periodic lattice of the side `M` carried in the box of the radius `t` about
`c`, with no divergence, `t < r` and `2 r + 2 < M`, and every link function `Y`. -/
theorem sq_pair_le_curl [NeZero M] {c : TSite M} {t r : ℕ} (htr : t < r) (hM : 2 * r + 2 < M)
    {h : TSite M → Fin 4 → ℝ} (hc : Carried c t h)
    (hdiv : ∀ τ : TSite M, ∑ j : Fin 4, (h τ j - h (τ - Pi.single j 1) j) = 0)
    (Y : TSite M → Fin 4 → ℝ) :
    (∑ τ : TSite M, ∑ j : Fin 4, h τ j * Y τ j) ^ 2 ≤
      12 * spanLength r ^ 2 * (∑ τ : TSite M, ∑ j : Fin 4, h τ j ^ 2) *
        ∑ x ∈ boxZ4 r, ∑ p : Plane, curlLin M Y (c + red M x, p) ^ 2 := by
  have hM3 : 2 * t + 3 < M := by omega
  have hM2 : 2 * r < M := by omega
  have h1 := sq_pair_le htr (cutAt_supported c t h) (div_cutAt hc hM3 hdiv) (readAt M c Y)
  rw [sum_cutAt_mul_readAt htr.le hM2 hc Y, sum_cutAt_sq htr.le hM2 hc] at h1
  have h2 : ∑ x ∈ boxZ4 r, ∑ p : Plane, fieldStrengthZ4 (readAt M c Y) p.1.1 p.1.2 x ^ 2 =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, curlLin M Y (c + red M x, p) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [fieldStrength_readAt]
  rw [h2] at h1
  exact h1

/-! ## The face field -/

theorem inner_real (a b : ℝ) : ⟪a, b⟫ = a * b := by
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- A nonnegative number whose square is at most `K` times itself is at most `K`. -/
theorem le_of_sq_le_mul {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) (h : S ^ 2 ≤ K * S) : S ≤ K := by
  by_cases hz : S = 0
  · rw [hz]
    exact hK
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hz)
    have h' : S * S ≤ K * S := by
      rw [← sq]
      exact h
    exact le_of_mul_le_mul_right h' hpos

/-- A link function of the periodic lattice as a function of the links. -/
def pairLink (h : TSite M → Fin 4 → ℝ) : TSite M × Fin 4 → ℝ := fun i ↦ h i.1 i.2

/-- The curl on the faces of the box of the radius `r` about `c`, as a linear map of the link
functions of the periodic lattice. -/
def boxCurl (M : ℕ) (c : TSite M) (r : ℕ) :
    (TSite M × Fin 4 → ℝ) →ₗ[ℝ] ({x : SiteZ4 // x ∈ boxZ4 r} × Plane → ℝ) where
  toFun := fun A k ↦ curlLin M (fun τ j ↦ A (τ, j)) (c + red M k.1.1, k.2)
  map_add' := fun A B ↦ by
    funext k
    change curlLin M (fun τ j ↦ A (τ, j) + B (τ, j)) (c + red M k.1.1, k.2) =
      curlLin M (fun τ j ↦ A (τ, j)) (c + red M k.1.1, k.2) +
        curlLin M (fun τ j ↦ B (τ, j)) (c + red M k.1.1, k.2)
    simp only [curlLin_apply]
    ring
  map_smul' := fun a A ↦ by
    funext k
    change curlLin M (fun τ j ↦ a * A (τ, j)) (c + red M k.1.1, k.2) =
      a * curlLin M (fun τ j ↦ A (τ, j)) (c + red M k.1.1, k.2)
    simp only [curlLin_apply]
    ring

theorem boxCurl_apply (c : TSite M) (r : ℕ) (A : TSite M × Fin 4 → ℝ)
    (k : {x : SiteZ4 // x ∈ boxZ4 r} × Plane) :
    boxCurl M c r A k = curlLin M (fun τ j ↦ A (τ, j)) (c + red M k.1.1, k.2) := rfl

/-- The sum over the faces of the box, as a type, of a function of the site and the plane. -/
theorem sum_boxFaces (r : ℕ) (F : SiteZ4 → Plane → ℝ) :
    ∑ k : {x : SiteZ4 // x ∈ boxZ4 r} × Plane, F k.1.1 k.2 =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, F x p := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort (boxZ4 r) fun x ↦ ∑ p : Plane, F x p

/-- The pairing of two link functions as a sum over the links. -/
theorem sum_inner_pairLink [NeZero M] (h : TSite M → Fin 4 → ℝ) (Y : TSite M × Fin 4 → ℝ) :
    ∑ i, ⟪pairLink h i, Y i⟫ = ∑ τ : TSite M, ∑ j : Fin 4, h τ j * Y (τ, j) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ inner_real _ _

/-- The pairing of the curls of two link functions on the faces of the box. -/
theorem sum_inner_boxCurl (c : TSite M) (r : ℕ) (U Y : TSite M × Fin 4 → ℝ) :
    ∑ k, ⟪boxCurl M c r U k, boxCurl M c r Y k⟫ =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, curlLin M (fun τ j ↦ U (τ, j)) (c + red M x, p) *
        curlLin M (fun τ j ↦ Y (τ, j)) (c + red M x, p) := by
  rw [← sum_boxFaces r fun x p ↦ curlLin M (fun τ j ↦ U (τ, j)) (c + red M x, p) *
    curlLin M (fun τ j ↦ Y (τ, j)) (c + red M x, p)]
  exact Finset.sum_congr rfl fun k _ ↦ inner_real _ _

/-- **THE FACE FIELD OF A CURRENT WITH NO DIVERGENCE CARRIED IN A BOX.** For a link function `h`
of the periodic lattice of the side `M` carried in the box of the radius `t` about `c`, with no
divergence, `t < r` and `2 r + 2 < M`: there is a field `β` of the faces of the box of the radius
`r` about `c` whose pairing with the curl of every link function `A` is the pairing of `h` with
`A`, and whose sum of squares is at most `12 (2 r + 1)²` times that of `h`. -/
theorem exists_face_field [NeZero M] {c : TSite M} {t r : ℕ} (htr : t < r) (hM : 2 * r + 2 < M)
    {h : TSite M → Fin 4 → ℝ} (hc : Carried c t h)
    (hdiv : ∀ τ : TSite M, ∑ j : Fin 4, (h τ j - h (τ - Pi.single j 1) j) = 0) :
    ∃ β : SiteZ4 → Plane → ℝ,
      (∀ A : TSite M → Fin 4 → ℝ, ∑ τ : TSite M, ∑ j : Fin 4, h τ j * A τ j =
        ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * curlLin M A (c + red M x, p)) ∧
      ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p ^ 2 ≤
        12 * spanLength r ^ 2 * ∑ τ : TSite M, ∑ j : Fin 4, h τ j ^ 2 := by
  have hK : 0 ≤ 12 * spanLength r ^ 2 * ∑ τ : TSite M, ∑ j : Fin 4, h τ j ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbound : ∀ Y : TSite M × Fin 4 → ℝ, (∑ i, ⟪pairLink h i, Y i⟫) ^ 2 ≤
      12 * spanLength r ^ 2 * (∑ τ : TSite M, ∑ j : Fin 4, h τ j ^ 2) *
        ∑ k, ⟪boxCurl M c r Y k, boxCurl M c r Y k⟫ := by
    intro Y
    have e := sq_pair_le_curl htr hM hc hdiv (fun τ j ↦ Y (τ, j))
    rw [sum_inner_pairLink h Y, sum_inner_boxCurl c r Y Y]
    refine e.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ sq _
  have hh : ∀ Y : TSite M × Fin 4 → ℝ, boxCurl M c r Y = 0 →
      ∑ i, ⟪pairLink h i, Y i⟫ = 0 := by
    intro Y hY
    have e := hbound Y
    have e1 : ∑ k, ⟪boxCurl M c r Y k, boxCurl M c r Y k⟫ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hY, Pi.zero_apply, inner_zero_left]
    rw [e1, mul_zero] at e
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm e (sq_nonneg _))
  obtain ⟨u, hsol⟩ := exists_normal_solution (boxCurl M c r) (pairLink h) hh
  refine ⟨fun x p ↦ curlLin M (fun τ j ↦ u (τ, j)) (c + red M x, p), fun A ↦ ?_, ?_⟩
  · have e := hsol (fun i ↦ A i.1 i.2)
    rw [sum_inner_pairLink, sum_inner_boxCurl] at e
    exact e
  · have e1 : ∑ i, ⟪pairLink h i, u i⟫ =
        ∑ x ∈ boxZ4 r, ∑ p : Plane, curlLin M (fun τ j ↦ u (τ, j)) (c + red M x, p) ^ 2 := by
      rw [hsol u, sum_inner_boxCurl c r u u]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ (sq _).symm
    have e3 : ∑ x ∈ boxZ4 r, ∑ p : Plane, curlLin M (fun τ j ↦ u (τ, j)) (c + red M x, p) *
        curlLin M (fun τ j ↦ u (τ, j)) (c + red M x, p) =
        ∑ x ∈ boxZ4 r, ∑ p : Plane, curlLin M (fun τ j ↦ u (τ, j)) (c + red M x, p) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ (sq _).symm
    have e2 := hbound u
    rw [sum_inner_boxCurl c r u u, e1, e3] at e2
    have hS0 : 0 ≤ ∑ x ∈ boxZ4 r, ∑ p : Plane,
        curlLin M (fun τ j ↦ u (τ, j)) (c + red M x, p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact le_of_sq_le_mul hS0 hK e2

end

end Aperanton.FaceFieldOfACurrentCarriedInABox4D
