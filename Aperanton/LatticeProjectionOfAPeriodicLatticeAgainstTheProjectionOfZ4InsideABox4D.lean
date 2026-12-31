/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D

/-!
# The lattice projection of a periodic lattice against the projection of `ℤ⁴` inside a box

Namespace `Aperanton.PeriodicProjectionAgainstTheProjectionOfZ4InABox4D`.

## What it binds

The curls of the periodic lattice of the side `M` (`curlLin`, `allCurls`), the curls of the
links of a box (`innerPot`, `innerCurls`), the matrix of a projection (`projMat`), the classes
of the sites (`red`, `red_shift`, `red_unshift`, `red_inj`), and the bounds `value_le`,
`harmonicPart_diag_le` of root 2342; the two-forms of `ℤ⁴` with `basis`, `globalProj`,
`boxProj`, `harmonic`, `insideSpace` of root 1747; the potentials `Pot` with `Supported`,
`Represents`, `from_span`, `curl`, `curl_mem`, `val_curl`, `curl_eq` of root 1749; `faces`,
`face_mem`, `inside_in`, `dot_sum` of root 1751; `kernel_upper` of root 1759.

## What it proves

1. `harmonicPart_entry_le`: EVERY ENTRY OF THE HARMONIC PART INSIDE THE BOX. For faces at the
   bases `x`, `y` with `infNormZ4 x, infNormZ4 y ≤ r`, `r + 2 d + 1 ≤ t` and `4 d < M`:
   `d⁴ · |(projMat (allCurls M) - projMat (innerCurls M t)) (red x, q) (red y, l)| ≤ 64`
   (root 2342 has the diagonal).
2. `roll`, `unroll`, `roll_red`, `roll_unroll`, `curlLin_roll`, `curlLin_innerPot_eq_zero`,
   `inner_curlLin_roll`: a link function of the box of `ℤ⁴` of the radius `t`, carried to the
   periodic lattice of a side `M > 2 t + 2`, has there the curl it has on `ℤ⁴` at every face
   with its base in the box of the radius `t + 1`, the curl zero at every other face, and the
   pairing of two such curls is the pairing on `ℤ⁴`.
3. `innerProj_entry`: THE PROJECTION ON THE CURLS OF THE LINKS OF THE BOX IS THE SAME ON THE
   PERIODIC LATTICE AND ON `ℤ⁴`: for faces at the bases `x`, `y` in the box of the radius
   `t + 1` and `M > 2 t + 2`,
   `projMat (innerCurls M t) (red x, q) (red y, l) = boxProj t (basis (y, l)) (x, q)`.
4. `periodic_entry_sub_global_le`: THE LATTICE PROJECTION OF THE PERIODIC LATTICE AGAINST THAT OF
   `ℤ⁴`. For `1 ≤ d`, `r + 8 d + 1 < t`, `2 t + 2 < M` and faces at the bases `x`, `y` with
   `infNormZ4 x, infNormZ4 y ≤ r`:

       d⁴ · |projMat (allCurls M) (red x, q) (red y, l) - globalProj (basis (y, l)) (x, q)| ≤ 128.

## From which hypotheses

None beyond the inequalities between `r`, `d`, `t` and `M`.

## The constants at the values the hypotheses force

With `r` fixed and `M` large the largest admitted `d` is about `M / 16` (take `t` just below
`M / 2`), so the two projections differ at the faces within `r` of a site by at most about
`128 · 16⁴ / M⁴ = 8.4 · 10⁶ / M⁴`: the fourth power of the inverse side, with no power of `r`.
The constants `64` are those of roots 1759 and 2342.

## The controls

On a periodic lattice of a side at most `2 t + 2` the box of the radius `t + 1` meets its own
images and `red_inj` fails: two sites of the box have one class, and the carried link function
is not the function of the box. At two faces half the side apart the entry of the periodic
lattice holds the entry of `ℤ⁴` and that of the nearest image, of the same size: the hypothesis
`r + 8 d + 1 < t < M / 2` keeps the two faces within `r` of ONE site.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection of `ℤ⁴` at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4), which the two-point
clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every
level: the forms of the levels live on periodic lattices, the limits of the entries (roots 2344,
2350) on `ℤ⁴`, and statement 4 passes from the one to the other at the cost of the fourth power
of the inverse side.

## The row

Root 2342 bounds the DIAGONAL of the harmonic part of the periodic lattice inside a box
(`harmonicPart_diag_le`) and root 1759 every entry of the harmonic part of `ℤ⁴`
(`kernel_upper`); both compare with the projection on the curls of the links of a box, each on
its own lattice. A search of the statement index of 2026-12-22 23:22 (356,371 statements) by
the conclusion (`projMat`, `allCurls`, `innerCurls`: 22 statements, 15 of them in the library,
each read) finds no statement that relates an entry of the projection of the periodic lattice
to an entry of `globalProj`; a search of the files of the library on 2026-12-25 finds two
modules that name `allCurls` or `innerCurls` (roots 2342 and 2353), and
neither names `globalProj`, `boxProj` or `insideSpace`.

## The proofs

Statement 1: the proof of `harmonicPart_diag_le` with the value read at a second face: the
harmonic part of a unit form has the square of its norm on the diagonal, at most `64 / d⁴`, and
`value_le` bounds its value at a face by `8 / d²` times its norm. Statement 3: the projection of
the unit form of a face on the curls of the box of `ℤ⁴` is the curl of a link function `A` of
the box (`from_span`, `curl_eq`); the curl of the carried function lies in `innerCurls`, and the
unit form of the class of the face less that curl is orthogonal to the curl of every carried
function because the pairings are those of `ℤ⁴`; so it is the projection
(`Submodule.eq_starProjection_of_mem_of_inner_eq_zero`). Statement 4: the entry of the periodic
lattice less the entry of `ℤ⁴` is the entry of the harmonic part of the periodic lattice less
the entry of the harmonic part of `ℤ⁴`, by statement 3.
-/

namespace Aperanton.PeriodicProjectionAgainstTheProjectionOfZ4InABox4D

open WithLp
open scoped RealInnerProductSpace
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
  (Pot Supported Represents from_span curl curl_mem val_curl curl_eq)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D (faces face_mem inside_in dot_sum)
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D (kernel_upper)
open Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D

set_option autoImplicit false
noncomputable section

variable {M t : ℕ}

/-! ## Every entry of the harmonic part inside the box -/

/-- **EVERY ENTRY OF THE HARMONIC PART INSIDE THE BOX.** Between two faces whose bases lie within
`r` of the centre, `r + 2 d + 1 ≤ t`, on a periodic lattice of a side above `4 d`, the entry of
the projection on all curls less the projection on the curls of the links of the box is at most
`64 / d ^ 4` in size. -/
theorem harmonicPart_entry_le [NeZero M] {d r : ℕ} (hd : 1 ≤ d) (hr : r + 2 * d + 1 ≤ t)
    (hM : 4 * d < M) {x y : SiteZ4} (hx : infNormZ4 x ≤ r) (hy : infNormZ4 y ≤ r)
    (q l : Plane) :
    (d : ℝ) ^ 4 *
      |(projMat (allCurls M) - projMat (innerCurls M t)) (red M x, q) (red M y, l)| ≤ 64 := by
  classical
  set e : EuclideanSpace ℝ (TFace M) := EuclideanSpace.single (red M y, l) 1 with he
  set G := (allCurls M).starProjection e - (innerCurls M t).starProjection e with hG
  have h1 : (projMat (allCurls M) - projMat (innerCurls M t)) (red M x, q) (red M y, l) =
      G (red M x, q) := by
    rw [Matrix.sub_apply, projMat_apply, projMat_apply]
    rfl
  have h1' : (projMat (allCurls M) - projMat (innerCurls M t)) (red M y, l) (red M y, l) =
      G (red M y, l) := by
    rw [Matrix.sub_apply, projMat_apply, projMat_apply]
    rfl
  have hG1 : G ∈ allCurls M := Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ e)
    (innerCurls_le t (Submodule.starProjection_apply_mem _ e))
  have hG2 : ∀ H ∈ innerCurls M t, ⟪H, G⟫ = 0 := by
    intro H hH
    have h2 := Submodule.starProjection_inner_eq_zero (K := allCurls M) e H (innerCurls_le t hH)
    have h3 := Submodule.starProjection_inner_eq_zero (K := innerCurls M t) e H hH
    rw [real_inner_comm, hG]
    rw [inner_sub_left] at h2 h3 ⊢
    linarith
  have h2 : G (red M y, l) = ‖G‖ ^ 2 := by
    have h3 : ⟪e, G⟫ = G (red M y, l) := by
      rw [he, EuclideanSpace.inner_single_left]
      simp
    have h4 := Submodule.starProjection_inner_eq_zero (K := allCurls M) e G hG1
    have h5 : ⟪(innerCurls M t).starProjection e, G⟫ = 0 :=
      hG2 _ (Submodule.starProjection_apply_mem _ e)
    have h6 : ⟪G, G⟫ = ⟪(allCurls M).starProjection e, G⟫ -
        ⟪(innerCurls M t).starProjection e, G⟫ := by
      conv_lhs => rw [hG]
      rw [inner_sub_left]
    rw [inner_sub_left] at h4
    rw [← h3, ← real_inner_self_eq_norm_sq]
    linarith
  have hdiag := (harmonicPart_diag_le (t := t) hd hr hM hy l).2
  rw [h1', h2] at hdiag
  have hval := value_le hd hr hM hG1 hG2 hx q
  rw [h1]
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
  have hG0 : ‖G‖ ^ 2 * (d : ℝ) ^ 4 ≤ 64 := by
    rw [le_div_iff₀ hd0] at hdiag
    exact hdiag
  have hsq : ((d : ℝ) ^ 4 * |G (red M x, q)|) ^ 2 ≤ 64 ^ 2 := by
    have e1 : ((d : ℝ) ^ 4 * |G (red M x, q)|) ^ 2 =
        (d : ℝ) ^ 4 * ((d : ℝ) ^ 4 * G (red M x, q) ^ 2) := by
      rw [mul_pow, sq_abs]
      ring
    have h7 := mul_le_mul_of_nonneg_left hval hd0.le
    have h8 : (d : ℝ) ^ 4 * (64 * ‖G‖ ^ 2) = 64 * (‖G‖ ^ 2 * (d : ℝ) ^ 4) := by ring
    rw [h8] at h7
    have h9 := mul_le_mul_of_nonneg_left hG0 (by norm_num : (0 : ℝ) ≤ 64)
    have h10 : (64 : ℝ) ^ 2 = 64 * 64 := by norm_num
    rw [e1, h10]
    exact h7.trans h9
  exact le_of_sq_le_sq hsq (by norm_num)

/-! ## A link function of the box carried to the periodic lattice -/

/-- The class of a face of `ℤ⁴` on the periodic lattice. -/
def redFace (M : ℕ) (p : Face) : TFace M := (red M p.1, p.2)

/-- The faces of a box of a radius below half the side have different classes. -/
theorem redFace_injOn {s : ℕ} (hs : 2 * s < M) :
    Set.InjOn (redFace M) (faces s : Set Face) := by
  rintro ⟨x, q⟩ hp ⟨x', q'⟩ hp' h
  have h1 : infNormZ4 x ≤ s := face_mem.mp hp
  have h2 : infNormZ4 x' ≤ s := face_mem.mp hp'
  have hr : red M x = red M x' := congrArg Prod.fst h
  have hq : q = q' := congrArg Prod.snd h
  have hx : x = x' := red_inj hs hr fun i => by
    have h3 : (x i).natAbs ≤ infNormZ4 x :=
      Finset.le_sup (f := fun k : Fin 4 ↦ (x k).natAbs) (Finset.mem_univ i)
    have h4 : (x' i).natAbs ≤ infNormZ4 x' :=
      Finset.le_sup (f := fun k : Fin 4 ↦ (x' k).natAbs) (Finset.mem_univ i)
    omega
  rw [hx, hq]

open Classical in
/-- The link function of the periodic lattice that carries a link function of the box of the
radius `t` of `ℤ⁴`. -/
def roll (M t : ℕ) (A : Pot) : TSite M → Fin 4 → ℝ :=
  fun τ j => ∑ y ∈ boxZ4 t, if red M y = τ then A y j else 0

theorem roll_mem (M t : ℕ) (A : Pot) : roll M t A ∈ innerPot M t := fun τ hτ j => by
  unfold roll
  exact Finset.sum_eq_zero fun y hy => ite_eq_right (hτ y ((mem_boxZ4_iff _ _).mp hy))

/-- At the class of a site within `t + 2` of the centre the carried function is the function. -/
theorem roll_red (hM : 2 * t + 2 < M) {A : Pot} (hA : Supported t A) {z : SiteZ4}
    (hz : infNormZ4 z ≤ t + 2) (j : Fin 4) : roll M t A (red M z) j = A z j := by
  have hinj : ∀ y ∈ boxZ4 t, red M y = red M z → y = z := by
    intro y hy h
    have hy' := (mem_boxZ4_iff _ _).mp hy
    refine red_inj hM h fun i => ?_
    have h1 : (y i).natAbs ≤ infNormZ4 y :=
      Finset.le_sup (f := fun k : Fin 4 ↦ (y k).natAbs) (Finset.mem_univ i)
    have h2 : (z i).natAbs ≤ infNormZ4 z :=
      Finset.le_sup (f := fun k : Fin 4 ↦ (z k).natAbs) (Finset.mem_univ i)
    omega
  unfold roll
  by_cases hzt : infNormZ4 z ≤ t
  · rw [Finset.sum_eq_single z]
    · exact ite_eq_left rfl
    · intro y hy hne
      exact ite_eq_right fun h => hne (hinj y hy h)
    · intro h
      exact absurd ((mem_boxZ4_iff _ _).mpr hzt) h
  · rw [hA z (by omega) j]
    refine Finset.sum_eq_zero fun y hy => ?_
    refine ite_eq_right fun h => ?_
    have h1 := hinj y hy h
    rw [h1] at hy
    exact hzt ((mem_boxZ4_iff _ _).mp hy)

/-- **THE CURL OF A CARRIED FUNCTION.** At the class of a face with its base within `t + 1` of the
centre the curl of the carried function, on the periodic lattice, is the curl of the function
on `ℤ⁴`. -/
theorem curlLin_roll (hM : 2 * t + 2 < M) {A : Pot} (hA : Supported t A) {y : SiteZ4}
    (hy : infNormZ4 y ≤ t + 1) (q : Plane) :
    curlLin M (roll M t A) (red M y, q) = fieldStrengthZ4 A q.1.1 q.1.2 y := by
  have h1 := (infNormZ4_shift_le y q.1.1).1
  have h2 := (infNormZ4_shift_le y q.1.2).1
  rw [curlLin_apply]
  simp only [fieldStrengthZ4, fwdDiffZ4]
  rw [← red_shift, ← red_shift,
    roll_red hM hA (z := shiftZ4 y q.1.1) (by omega) q.1.2,
    roll_red hM hA (z := y) (by omega) q.1.2,
    roll_red hM hA (z := shiftZ4 y q.1.2) (by omega) q.1.1,
    roll_red hM hA (z := y) (by omega) q.1.1]

/-- The curl of a link function of the links of the box is zero at every face whose base is the
class of no site within `t + 1` of the centre. -/
theorem curlLin_innerPot_eq_zero {B : TSite M → Fin 4 → ℝ} (hB : B ∈ innerPot M t)
    {τ : TFace M} (hτ : ∀ y : SiteZ4, infNormZ4 y ≤ t + 1 → red M y ≠ τ.1) :
    curlLin M B τ = 0 := by
  have h0 : ∀ j, B τ.1 j = 0 := hB τ.1 fun y hy => hτ y (by omega)
  have h1 : ∀ i j : Fin 4, B (τ.1 + Pi.single i 1) j = 0 := by
    intro i j
    refine hB _ (fun y hy h => ?_) j
    have h2 := red_unshift M y i
    rw [h, add_sub_cancel_right] at h2
    have h3 := (infNormZ4_shift_le y i).2
    exact hτ (unshiftZ4 y i) (by omega) h2
  rw [curlLin_apply]
  simp only [h0, h1, sub_self]

/-- A link function of the links of the box, read on the box of `ℤ⁴`. -/
def unroll (M t : ℕ) (B : TSite M → Fin 4 → ℝ) : Pot :=
  fun y j => if infNormZ4 y ≤ t then B (red M y) j else 0

theorem unroll_supported (M t : ℕ) (B : TSite M → Fin 4 → ℝ) : Supported t (unroll M t B) :=
  fun y hy j => ite_eq_right (by omega)

theorem roll_unroll (hM : 2 * t + 2 < M) {B : TSite M → Fin 4 → ℝ} (hB : B ∈ innerPot M t) :
    roll M t (unroll M t B) = B := by
  funext τ j
  by_cases h : ∃ y : SiteZ4, infNormZ4 y ≤ t ∧ red M y = τ
  · obtain ⟨y, hy, rfl⟩ := h
    rw [roll_red hM (unroll_supported M t B) (z := y) (by omega) j]
    exact ite_eq_left hy
  · have h' : ∀ y : SiteZ4, infNormZ4 y ≤ t → red M y ≠ τ := fun y hy he => h ⟨y, hy, he⟩
    rw [hB τ h' j]
    exact roll_mem M t (unroll M t B) τ h' j

/-- **THE PAIRING OF TWO CARRIED CURLS IS THE PAIRING ON `ℤ⁴`.** -/
theorem inner_curlLin_roll [NeZero M] (hM : 2 * t + 2 < M) {A B : Pot} (hA : Supported t A)
    (hB : Supported t B) :
    ⟪curlLin M (roll M t A), curlLin M (roll M t B)⟫ = ⟪curl t A, curl t B⟫ := by
  classical
  have hinj : Set.InjOn (redFace M) (faces (t + 1) : Set Face) := redFace_injOn (by omega)
  rw [dot_sum (inside_in (curl_mem t A)) (curl t B)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hzero : ∀ τ ∈ (Finset.univ : Finset (TFace M)),
      τ ∉ (faces (t + 1)).image (redFace M) →
        (curlLin M (roll M t B)).ofLp τ * (curlLin M (roll M t A)).ofLp τ = 0 := by
    intro τ _ hτ
    have h0 : (curlLin M (roll M t A)).ofLp τ = 0 := by
      refine curlLin_innerPot_eq_zero (roll_mem M t A) fun y hy h => hτ ?_
      exact Finset.mem_image.mpr ⟨(y, τ.2), face_mem.mpr hy, Prod.ext h rfl⟩
    rw [h0, mul_zero]
  have hs := Finset.sum_subset
    (f := fun τ : TFace M => (curlLin M (roll M t B)).ofLp τ * (curlLin M (roll M t A)).ofLp τ)
    (Finset.subset_univ ((faces (t + 1)).image (redFace M))) hzero
  rw [← hs, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨y, q⟩ := p
  have hy : infNormZ4 y ≤ t + 1 := face_mem.mp hp
  have e1 : (curlLin M (roll M t A)).ofLp (redFace M (y, q)) =
      fieldStrengthZ4 A q.1.1 q.1.2 y := curlLin_roll hM hA hy q
  have e2 : (curlLin M (roll M t B)).ofLp (redFace M (y, q)) =
      fieldStrengthZ4 B q.1.1 q.1.2 y := curlLin_roll hM hB hy q
  rw [e1, e2, ← val_plane (curl t A) q y, ← val_plane (curl t B) q y, val_curl hA, val_curl hB]
  exact mul_comm _ _

/-! ## The projection on the curls of the links of the box -/

/-- **THE PROJECTION ON THE CURLS OF THE LINKS OF THE BOX IS THE SAME ON THE PERIODIC LATTICE AND
ON `ℤ⁴`.** For two faces with their bases within `t + 1` of the centre, on a periodic lattice of
a side above `2 t + 2`. -/
theorem innerProj_entry [NeZero M] (hM : 2 * t + 2 < M) {x y : SiteZ4}
    (hx : infNormZ4 x ≤ t + 1) (hy : infNormZ4 y ≤ t + 1) (q l : Plane) :
    projMat (innerCurls M t) (red M x, q) (red M y, l) = boxProj t (basis (y, l)) (x, q) := by
  obtain ⟨A, hA, hRep⟩ := from_span (box_mem t (basis (y, l)))
  have hF0 : curl t A = boxProj t (basis (y, l)) := curl_eq hA hRep
  have hsingle : ∀ v : EuclideanSpace ℝ (TFace M),
      ⟪EuclideanSpace.single (red M y, l) (1 : ℝ), v⟫ = v (red M y, l) := by
    intro v
    rw [EuclideanSpace.inner_single_left]
    simp
  have key : (innerCurls M t).starProjection (EuclideanSpace.single (red M y, l) (1 : ℝ)) =
      curlLin M (roll M t A) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ⟨roll M t A, roll_mem M t A, rfl⟩ ?_
    rintro _ ⟨B, hB, rfl⟩
    have hB' := roll_unroll hM hB
    have hU := unroll_supported M t B
    rw [← hB', inner_sub_left, hsingle, inner_curlLin_roll hM hA hU, hF0,
      box_eq (curl_mem t (unroll M t B)) (basis (y, l)), basis_dot,
      curlLin_roll hM hU hy l, ← val_plane (curl t (unroll M t B)) l y, val_curl hU, sub_self]
  rw [projMat_apply, key, curlLin_roll hM hA hx q, ← hF0, ← val_plane (curl t A) q x,
    val_curl hA]

/-! ## The projection of the periodic lattice against the projection of `ℤ⁴` -/

/-- **THE LATTICE PROJECTION OF A PERIODIC LATTICE AGAINST THAT OF `ℤ⁴`, INSIDE A BOX.** For
`1 ≤ d`, `r + 8 d + 1 < t` and a side `M > 2 t + 2`: between two faces whose bases lie within
`r` of a site, the entry of the projection on the curls of the periodic lattice differs from
the entry of the lattice projection of `ℤ⁴` by at most `128 / d ^ 4`. -/
theorem periodic_entry_sub_global_le [NeZero M] {d r : ℕ} (hd : 1 ≤ d)
    (hr : r + 8 * d + 1 < t) (hM : 2 * t + 2 < M) {x y : SiteZ4} (hx : infNormZ4 x ≤ r)
    (hy : infNormZ4 y ≤ r) (q l : Plane) :
    (d : ℝ) ^ 4 *
      |projMat (allCurls M) (red M x, q) (red M y, l) - globalProj (basis (y, l)) (x, q)| ≤
        128 := by
  have hA := harmonicPart_entry_le (M := M) (t := t) hd (by omega : r + 2 * d + 1 ≤ t)
    (by omega : 4 * d < M) hx hy q l
  have hB := kernel_upper (t := t) hd (x := y) (by omega : infNormZ4 y + 8 * d + 1 < t)
    (y := x) (by omega : infNormZ4 x + 8 * d + 1 < t) l q
  have hI : projMat (innerCurls M t) (red M x, q) (red M y, l) =
      boxProj t (basis (y, l)) (x, q) :=
    innerProj_entry hM (by omega) (by omega) q l
  have hh : harmonic t (basis (y, l)) (x, q) =
      globalProj (basis (y, l)) (x, q) - boxProj t (basis (y, l)) (x, q) := rfl
  rw [Matrix.sub_apply] at hA
  rw [hh] at hB
  have e : projMat (allCurls M) (red M x, q) (red M y, l) - globalProj (basis (y, l)) (x, q) =
      (projMat (allCurls M) (red M x, q) (red M y, l) -
          projMat (innerCurls M t) (red M x, q) (red M y, l)) -
        (globalProj (basis (y, l)) (x, q) - boxProj t (basis (y, l)) (x, q)) := by
    rw [hI]
    ring
  rw [e]
  have hd0 : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
  have h1 := mul_le_mul_of_nonneg_left
    (abs_sub (projMat (allCurls M) (red M x, q) (red M y, l) -
        projMat (innerCurls M t) (red M x, q) (red M y, l))
      (globalProj (basis (y, l)) (x, q) - boxProj t (basis (y, l)) (x, q))) hd0
  rw [mul_add] at h1
  linarith

end

end Aperanton.PeriodicProjectionAgainstTheProjectionOfZ4InABox4D
