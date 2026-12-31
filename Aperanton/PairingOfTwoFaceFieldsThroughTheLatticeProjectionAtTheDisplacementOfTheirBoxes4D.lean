/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDifferencesOfTheGreenFunctionOfZ4AndTheStepsOfTheEntriesOfTheLatticeProjection4D
import Aperanton.LatticeProjectionOfAPeriodicLatticeAgainstTheProjectionOfZ4InsideABox4D

/-!
# The pairing of two face fields through the lattice projection at the displacement of their boxes

Namespace `Aperanton.PairingOfTwoFaceFieldsThroughTheLatticeProjection4D`.

## What it binds

The lattice projection `globalProj` of `ℤ⁴` with `basis` (root 1747); its entry `entry x q p`
between two faces of two cubes at the displacement `x`, with `plane_entry` (root 1788); the
faces `planeTile` of the planes (root 1753); `globalProj_basis_apply` (root 2334), `wcand_plane`
and `dd_comp_sub` (root 2350); the steps of the entries, `exists_entry_step_bound` (root 2594);
the periodic lattice of the side `M` with `curlLin`, `allCurls`, `projMat`, `translate`,
`translate_curl`, `translate_symm` (root 2342); `periodic_entry_sub_global_le` of root 2595
(the entry of the projection of the periodic lattice and the entry of `ℤ⁴` differ by at most
`128 / d⁴`); the triangle inequality `norm_add` of the sup norm of `ℤ⁴` (root 1736).

## What it proves

1. `globalProj_basis_eq_entry`: the entry of the lattice projection of `ℤ⁴` between the face of
   the plane `a` at the site `y` and the face of the plane `b` at the site `x` is
   `entry (x - y) (planeTile a) (planeTile b)`. The entries between faces of planes depend on
   the difference of the two sites and are entries of root 1788, whose steps root 2594 bounds.
2. `oneNorm`, `abs_sub_le_of_steps`: a function of the sites whose steps are at most `K` beyond
   the sup norm `L` changes by at most `K` times the sum of the absolute values of the
   coordinates of a displacement that stays beyond `L`.
3. `projMat_allCurls_add`: the entries of the projection on the curls of the periodic lattice
   are unchanged by a translation of both faces.
4. `inner_curl_eq_sum_projMat`: THE PAIRING OF THE CURLS OF TWO LINK FUNCTIONS THROUGH THE
   PROJECTION. If the curl of `u` pairs with every curl as a field `β` of the faces of the box
   of the radius `r` about `c`, and the curl of `u'` as a field `β'` of the faces of the box
   about `c'`, then `⟪curl u', curl u⟫` is the sum over the faces of the two boxes of
   `β' · β ·` the entry of the projection on the curls between the two faces.
5. `exists_pairing_bound`: THE PAIRING AGAINST THE ENTRY OF `ℤ⁴` AT THE DISPLACEMENT OF THE
   CENTRES. There is `C ≥ 0` such that, with `c = c' + red M D`, `N = infNormZ4 D`,
   `66 + 8 r ≤ N`, `N + r ≤ R`, `R + 8 d + 1 < t`, `2 t + 2 < M` and `1 ≤ d`:

       |⟪curl u', curl u⟫ -
           ∑ p', ∑ p, (∑ x', β' x' p') (∑ x, β x p) entry D (planeTile p') (planeTile p)|
         ≤ (128 / d⁴ + C · 8 r / (N - 8 r)⁵) · (∑ |β'|) (∑ |β|).

## From which hypotheses

Statements 1 to 3: none. Statements 4 and 5: the two identities of the face fields at every
link function, and in statement 5 the inequalities between `r`, `N`, `R`, `d`, `t` and `M`.

## The constants at the values the hypotheses force

The constant of statement 5 is the constant of the steps of the entries of root 2594 (about
`1.8 · 10¹²` times the constant of the second differences of the Green function, which has no
value in the library). For two fields of the total flux `Φ`, `Φ'` in boxes of the radius `r` at
the distance `N` the main term is of the order `Φ Φ' / N⁴`; the first error is `128 / d⁴` times
the product of the sums of the absolute values, with `d` below `M / 16` less an eighth of
`N + r`, and the second is `C · 8 r / (N - 8 r)⁵` times the same product: a factor of the order
`r / N` below the fourth power of the inverse distance.

## The controls

At `r = 0` and fields at one face each, statement 5 reads the bound of root 2595 at the two
faces. For two faces half the side apart the hypothesis `2 t + 2 < M` with `N + r ≤ R < t`
fails: there the entry of the periodic lattice holds the entry of the nearest image.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4), which the two-point
clause and the four-point conjunct of `CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every
level: at a separation that covariance is the pairing of the curls of the two finest potentials
(root 2503), the pulled currents have face fields in boxes of the radius of the order `2^J`, and
statement 5 gives the pairing as the fluxes of the two fields times the entry of `ℤ⁴` at the
displacement `2^J D` of the centres.

## The row

Root 2342 holds the projection on the curls of the periodic lattice with its translations; root
2595 compares one entry of it with the entry of `ℤ⁴`; root 2594 bounds the steps of the entries
between two faces of two cubes. A search of the statement index of 2026-12-22 23:22
(356,371 statements) by the conclusion (`projMat`, `allCurls`: 22 statements, 15 of them in the
library, each read) finds no statement on a sum of entries of the projection against two fields
of the faces. A search by the conclusion `globalProj (basis …)` (16 statements of the library,
each read) finds `plane_entry` (root 1788) and `proj_faces` (root 2416: the entry between two
faces of two displaced cubes is the entry at the difference of the displacements); statement 1
is that law for the faces of the planes.

## The proofs

Statement 1: `plane_entry` and the four second differences of `wcand_plane`, moved by
`dd_comp_sub`. Statement 2: induction on the sum of the absolute values of the coordinates, one
unit step at a time. Statement 3: the translate of the projection of the unit form of a face is
the projection of the unit form of the translated face
(`Submodule.eq_starProjection_of_mem_of_inner_eq_zero`, `translate_curl`). Statement 4: the
value of the curl of `u` at a face is its pairing with the projection of the unit form of the
face, which is a curl. Statement 5: statements 3 and 4, the bound of one entry, and statement 2
for the displacement between two faces of the two boxes.
-/

namespace Aperanton.PairingOfTwoFaceFieldsThroughTheLatticeProjection4D

open WithLp
open scoped RealInnerProductSpace
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
  (globalProj_basis_apply)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry plane_entry)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D (dd_comp_sub wcand_plane)
open Aperanton.ThirdDifferencesOfTheGreenFunction4D
  (exists_entry_step_bound infNormZ4_le_add_of_add infNormZ4_le_iff)
open Aperanton.PeriodicProjectionAgainstTheProjectionOfZ4InABox4D (periodic_entry_sub_global_le)
open Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D

set_option autoImplicit false
noncomputable section

/-! ## The entries of the lattice projection of `ℤ⁴` between two faces of two planes -/

/-- The entry of the lattice projection of `ℤ⁴` between the face of the plane `a` at the site `y`
and the face of the plane `b` at the site `x` is the entry between the two faces of the planes
at the difference of the two sites. -/
theorem globalProj_basis_eq_entry (y x : SiteZ4) (a b : Plane) :
    globalProj (basis (y, a)) (x, b) = entry (x - y) (planeTile a) (planeTile b) := by
  rw [plane_entry, globalProj_basis_apply, globalProj_basis_apply, wcand_plane, wcand_plane]
  simp only [dd_comp_sub, sub_zero]

/-! ## The change of a function along a displacement, from its steps -/

/-- The sum of the absolute values of the coordinates of a site. -/
def oneNorm (δ : SiteZ4) : ℕ := ∑ i : Fin 4, (δ i).natAbs

theorem natAbs_le_oneNorm (δ : SiteZ4) (i : Fin 4) : (δ i).natAbs ≤ oneNorm δ :=
  Finset.single_le_sum (f := fun k : Fin 4 ↦ (δ k).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

theorem infNormZ4_le_oneNorm (δ : SiteZ4) : infNormZ4 δ ≤ oneNorm δ := by
  rw [infNormZ4_le_iff]
  exact fun μ ↦ natAbs_le_oneNorm δ μ

/-- The sum of the absolute values of the coordinates of a difference of two sites of a box. -/
theorem oneNorm_sub_le {r : ℕ} {x x' : SiteZ4} (hx : infNormZ4 x ≤ r) (hx' : infNormZ4 x' ≤ r) :
    oneNorm (x - x') ≤ 8 * r := by
  have h : ∀ i : Fin 4, ((x - x') i).natAbs ≤ 2 * r := by
    intro i
    have h1 : (x i).natAbs ≤ infNormZ4 x := (infNormZ4_le_iff x _).mp le_rfl i
    have h2 : (x' i).natAbs ≤ infNormZ4 x' := (infNormZ4_le_iff x' _).mp le_rfl i
    change (x i - x' i).natAbs ≤ _
    omega
  unfold oneNorm
  rw [Fin.sum_univ_four]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

/-- The sum of the absolute values after one step back along a positive coordinate. -/
theorem oneNorm_unshift {δ : SiteZ4} {i : Fin 4} (hi : 0 < δ i) :
    oneNorm δ = oneNorm (unshiftZ4 δ i) + 1 := by
  have hterm : ∀ ρ : Fin 4, (δ ρ).natAbs =
      (unshiftZ4 δ i ρ).natAbs + (if ρ = i then 1 else 0) := by
    intro ρ
    by_cases hρ : ρ = i
    · have e : unshiftZ4 δ i ρ = δ ρ - 1 := by
        unfold unshiftZ4
        rw [ite_eq_left hρ]
      rw [e, ite_eq_left hρ, hρ]
      omega
    · have e : unshiftZ4 δ i ρ = δ ρ := by
        unfold unshiftZ4
        rw [ite_eq_right hρ, sub_zero]
      rw [e, ite_eq_right hρ, add_zero]
  unfold oneNorm
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ, Finset.sum_add_distrib]
  simp

/-- The sum of the absolute values after one step on along a negative coordinate. -/
theorem oneNorm_shift {δ : SiteZ4} {i : Fin 4} (hi : δ i < 0) :
    oneNorm δ = oneNorm (shiftZ4 δ i) + 1 := by
  have hterm : ∀ ρ : Fin 4, (δ ρ).natAbs =
      (shiftZ4 δ i ρ).natAbs + (if ρ = i then 1 else 0) := by
    intro ρ
    by_cases hρ : ρ = i
    · have e : shiftZ4 δ i ρ = δ ρ + 1 := by
        unfold shiftZ4
        rw [ite_eq_left hρ]
      rw [e, ite_eq_left hρ, hρ]
      omega
    · have e : shiftZ4 δ i ρ = δ ρ := by
        unfold shiftZ4
        rw [ite_eq_right hρ, add_zero]
      rw [e, ite_eq_right hρ, add_zero]
  unfold oneNorm
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ, Finset.sum_add_distrib]
  simp

theorem add_unshift_eq (z δ : SiteZ4) (i : Fin 4) :
    z + δ = shiftZ4 (z + unshiftZ4 δ i) i := by
  funext ρ
  simp only [shiftZ4, unshiftZ4, Pi.add_apply]
  ring

theorem add_shift_eq (z δ : SiteZ4) (i : Fin 4) :
    z + shiftZ4 δ i = shiftZ4 (z + δ) i := by
  funext ρ
  simp only [shiftZ4, Pi.add_apply]
  ring

/-- **THE CHANGE OF A FUNCTION ALONG A DISPLACEMENT, FROM ITS STEPS.** If every unit step of `f`
from a site of the sup norm at least `L` changes it by at most `K`, then along a displacement
`δ` from a site `z` with `L + oneNorm δ ≤ infNormZ4 z` it changes by at most `K · oneNorm δ`. -/
theorem abs_sub_le_of_steps {f : SiteZ4 → ℝ} {K : ℝ} {L : ℕ}
    (hstep : ∀ (z : SiteZ4) (i : Fin 4), L ≤ infNormZ4 z → |f (shiftZ4 z i) - f z| ≤ K) :
    ∀ (n : ℕ) (δ z : SiteZ4), oneNorm δ = n → L + n ≤ infNormZ4 z →
      |f (z + δ) - f z| ≤ K * n := by
  intro n
  induction n with
  | zero =>
    intro δ z hδ _
    have h0 : δ = 0 := by
      funext i
      have h1 := natAbs_le_oneNorm δ i
      rw [hδ] at h1
      exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp h1)
    rw [h0, add_zero, sub_self, abs_zero, Nat.cast_zero, mul_zero]
  | succ n ih =>
    intro δ z hδ hz
    have hex : ∃ i : Fin 4, δ i ≠ 0 := by
      by_contra hcon
      have hall : ∀ i : Fin 4, δ i = 0 := fun i ↦ by
        by_contra h
        exact hcon ⟨i, h⟩
      have h0 : oneNorm δ = 0 := by
        unfold oneNorm
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, Int.natAbs_zero]
      omega
    obtain ⟨i, hi⟩ := hex
    have hK : (K * ((n + 1 : ℕ) : ℝ)) = K + K * n := by
      push_cast
      ring
    rw [hK]
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · -- a negative coordinate: one step on
      have h1 := oneNorm_shift hneg
      have h2 : oneNorm (shiftZ4 δ i) = n := by omega
      have h3 := ih (shiftZ4 δ i) z h2 (by omega)
      have h4 := infNormZ4_le_add_of_add z δ
      have h5 := infNormZ4_le_oneNorm δ
      have h6 := hstep (z + δ) i (by omega)
      rw [← add_shift_eq] at h6
      have h7 := abs_sub_le (f (z + δ)) (f (z + shiftZ4 δ i)) (f z)
      rw [abs_sub_comm (f (z + δ)) (f (z + shiftZ4 δ i))] at h7
      linarith
    · -- a positive coordinate: one step back
      have h1 := oneNorm_unshift hpos
      have h2 : oneNorm (unshiftZ4 δ i) = n := by omega
      have h3 := ih (unshiftZ4 δ i) z h2 (by omega)
      have h4 := infNormZ4_le_add_of_add z (unshiftZ4 δ i)
      have h5 := infNormZ4_le_oneNorm (unshiftZ4 δ i)
      have h6 := hstep (z + unshiftZ4 δ i) i (by omega)
      rw [← add_unshift_eq] at h6
      have h7 := abs_sub_le (f (z + δ)) (f (z + unshiftZ4 δ i)) (f z)
      linarith

/-! ## The translations of the projection on the curls of the periodic lattice -/

variable {M : ℕ}

/-! The translation of the faces of the periodic lattice of root 2342, by its full name: the
word `translate` alone is also a name of the root namespace. -/
local notation "faceTranslate" =>
  Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D.translate

theorem translate_neg_apply (c : TSite M) (f : TFace M) :
    faceTranslate (-c) ((f.1 + c, f.2) : TFace M) = f := by
  rw [← translate_symm]
  exact (faceTranslate c).symm_apply_apply f

/-- The projection of the unit form of a translated face is the translate of the projection of
the unit form of the face. -/
theorem starProjection_single_add [NeZero M] (c : TSite M) (g : TFace M) :
    (allCurls M).starProjection (EuclideanSpace.single ((g.1 + c, g.2) : TFace M) (1 : ℝ)) =
      (toLp 2 (((allCurls M).starProjection (EuclideanSpace.single g (1 : ℝ))).ofLp ∘
        faceTranslate (-c)) : EuclideanSpace ℝ (TFace M)) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (translate_curl (-c) _ (Submodule.starProjection_apply_mem _ _)) ?_
  intro w hw
  have hw' := translate_curl c w hw
  have h0 := Submodule.starProjection_inner_eq_zero (K := allCurls M)
    (EuclideanSpace.single g (1 : ℝ)) _ hw'
  rw [inner_sub_left] at h0 ⊢
  have e1 : ⟪EuclideanSpace.single ((g.1 + c, g.2) : TFace M) (1 : ℝ), w⟫ =
      ⟪EuclideanSpace.single g (1 : ℝ),
        (toLp 2 (w.ofLp ∘ faceTranslate c) : EuclideanSpace ℝ (TFace M))⟫ := by
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    rfl
  have e2 : ⟪(toLp 2 (((allCurls M).starProjection (EuclideanSpace.single g (1 : ℝ))).ofLp ∘
      faceTranslate (-c)) : EuclideanSpace ℝ (TFace M)), w⟫ =
      ⟪(allCurls M).starProjection (EuclideanSpace.single g (1 : ℝ)),
        (toLp 2 (w.ofLp ∘ faceTranslate c) : EuclideanSpace ℝ (TFace M))⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine (Equiv.sum_comp (faceTranslate c) _).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    change ⟪((allCurls M).starProjection (EuclideanSpace.single g (1 : ℝ))).ofLp
        (faceTranslate (-c) ((k.1 + c, k.2) : TFace M)), w.ofLp (faceTranslate c k)⟫ =
      ⟪((allCurls M).starProjection (EuclideanSpace.single g (1 : ℝ))).ofLp k,
        w.ofLp (faceTranslate c k)⟫
    rw [translate_neg_apply]
  rw [e1, e2]
  exact h0

/-- **THE ENTRIES OF THE PROJECTION ON THE CURLS ARE UNCHANGED BY A TRANSLATION OF BOTH FACES.** -/
theorem projMat_allCurls_add [NeZero M] (c τ τ' : TSite M) (q l : Plane) :
    projMat (allCurls M) (τ + c, q) (τ' + c, l) = projMat (allCurls M) (τ, q) (τ', l) := by
  rw [projMat_apply, projMat_apply]
  have h := starProjection_single_add c ((τ', l) : TFace M)
  have h2 : (allCurls M).starProjection
      (EuclideanSpace.single ((τ' + c, l) : TFace M) (1 : ℝ)) (τ + c, q) =
      ((allCurls M).starProjection (EuclideanSpace.single ((τ', l) : TFace M) (1 : ℝ))).ofLp
        (faceTranslate (-c) (((τ, q) : TFace M).1 + c, ((τ, q) : TFace M).2)) :=
    congrFun (congrArg WithLp.ofLp h) (τ + c, q)
  rw [h2, translate_neg_apply]

/-! ## The pairing of the curls of two link functions through the projection -/

/-- **THE PAIRING OF THE CURLS OF TWO LINK FUNCTIONS THROUGH THE PROJECTION ON THE CURLS.** -/
theorem inner_curl_eq_sum_projMat [NeZero M] {c c' : TSite M} {r : ℕ}
    {u u' : TSite M → Fin 4 → ℝ} {β β' : SiteZ4 → Plane → ℝ}
    (hβ : ∀ A : TSite M → Fin 4 → ℝ, ⟪curlLin M u, curlLin M A⟫ =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * curlLin M A (c + red M x, p))
    (hβ' : ∀ A : TSite M → Fin 4 → ℝ, ⟪curlLin M u', curlLin M A⟫ =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, β' x p * curlLin M A (c' + red M x, p)) :
    ⟪curlLin M u', curlLin M u⟫ =
      ∑ x' ∈ boxZ4 r, ∑ p' : Plane, β' x' p' *
        ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p *
          projMat (allCurls M) (c + red M x, p) (c' + red M x', p') := by
  rw [hβ' u]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
  congr 1
  obtain ⟨w, hw⟩ := Submodule.starProjection_apply_mem (allCurls M)
    (EuclideanSpace.single ((c' + red M x', p') : TFace M) (1 : ℝ))
  have h1 : curlLin M u (c' + red M x', p') = ⟪curlLin M u, curlLin M w⟫ := by
    have h2 := Submodule.starProjection_inner_eq_zero (K := allCurls M)
      (EuclideanSpace.single ((c' + red M x', p') : TFace M) (1 : ℝ)) (curlLin M u)
      (LinearMap.mem_range_self _ u)
    rw [inner_sub_left, EuclideanSpace.inner_single_left, ← hw] at h2
    simp only [map_one, one_mul] at h2
    rw [real_inner_comm]
    linarith
  rw [h1, hβ w]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hw, projMat_apply]

/-! ## The pairing against the entry of `ℤ⁴` at the displacement of the centres -/

/-- A double sum against two families of coefficients changes by at most the bound of the
change of its entries times the two sums of the absolute values. -/
theorem abs_double_sum_sub_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ)
    (b : κ → ℝ) (P G : ι → κ → ℝ) {E : ℝ}
    (hE : ∀ i ∈ s, ∀ k ∈ t, |P i k - G i k| ≤ E) :
    |∑ i ∈ s, a i * ∑ k ∈ t, b k * P i k - ∑ i ∈ s, a i * ∑ k ∈ t, b k * G i k| ≤
      E * ((∑ i ∈ s, |a i|) * ∑ k ∈ t, |b k|) := by
  have h1 : ∑ i ∈ s, a i * ∑ k ∈ t, b k * P i k - ∑ i ∈ s, a i * ∑ k ∈ t, b k * G i k =
      ∑ i ∈ s, a i * ∑ k ∈ t, b k * (P i k - G i k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1]
  have h2 : ∀ i ∈ s, |a i * ∑ k ∈ t, b k * (P i k - G i k)| ≤
      |a i| * (E * ∑ k ∈ t, |b k|) := by
    intro i hi
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∑ k ∈ t, b k * (P i k - G i k)|
        ≤ ∑ k ∈ t, |b k * (P i k - G i k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ t, |b k| * E := Finset.sum_le_sum fun k hk ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hE i hi k hk) (abs_nonneg _)
      _ = E * ∑ k ∈ t, |b k| := by rw [← Finset.sum_mul, mul_comm]
  calc |∑ i ∈ s, a i * ∑ k ∈ t, b k * (P i k - G i k)|
      ≤ ∑ i ∈ s, |a i * ∑ k ∈ t, b k * (P i k - G i k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |a i| * (E * ∑ k ∈ t, |b k|) := Finset.sum_le_sum h2
    _ = E * ((∑ i ∈ s, |a i|) * ∑ k ∈ t, |b k|) := by
        rw [← Finset.sum_mul]
        ring

/-- One entry of the projection on the curls of the periodic lattice between two faces of two
boxes, against the entry of `ℤ⁴` at the displacement of the two faces. -/
theorem abs_projMat_sub_entry_le [NeZero M] (c' : TSite M) (D : SiteZ4) {d r R t : ℕ}
    (hd : 1 ≤ d) (hR : infNormZ4 D + r ≤ R) (hr : R + 8 * d + 1 < t) (hM : 2 * t + 2 < M)
    {x x' : SiteZ4} (hx : infNormZ4 x ≤ r) (hx' : infNormZ4 x' ≤ r) (p p' : Plane) :
    |projMat (allCurls M) (c' + red M D + red M x, p) (c' + red M x', p') -
      entry (D + (x - x')) (planeTile p') (planeTile p)| ≤ 128 / (d : ℝ) ^ 4 := by
  have h1 := Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.norm_add D x
  have h2 := periodic_entry_sub_global_le (M := M) (t := t) hd hr hM
    (x := D + x) (y := x') (by omega) (by omega) p p'
  have e1 : c' + red M D + red M x = red M (D + x) + c' := by
    rw [red_add]
    abel
  have e2 : c' + red M x' = red M x' + c' := add_comm _ _
  have e4 : entry (D + (x - x')) (planeTile p') (planeTile p) =
      globalProj (basis (x', p')) (D + x, p) := by
    rw [globalProj_basis_eq_entry, add_sub_assoc]
  rw [e1, e2, projMat_allCurls_add, e4]
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 4 := pow_pos (by exact_mod_cast hd) 4
  rw [le_div_iff₀ hd0, mul_comm]
  exact h2

/-- **THE PAIRING OF THE CURLS OF TWO LINK FUNCTIONS AGAINST THE ENTRY OF `ℤ⁴` AT THE
DISPLACEMENT OF THE CENTRES OF THEIR FACE FIELDS.** -/
theorem exists_pairing_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (c' : TSite M) (D : SiteZ4) (d r R t : ℕ),
      1 ≤ d → 66 + 8 * r ≤ infNormZ4 D → infNormZ4 D + r ≤ R → R + 8 * d + 1 < t →
      2 * t + 2 < M →
      ∀ (u u' : TSite M → Fin 4 → ℝ) (β β' : SiteZ4 → Plane → ℝ),
        (∀ A : TSite M → Fin 4 → ℝ, ⟪curlLin M u, curlLin M A⟫ =
          ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * curlLin M A (c' + red M D + red M x, p)) →
        (∀ A : TSite M → Fin 4 → ℝ, ⟪curlLin M u', curlLin M A⟫ =
          ∑ x ∈ boxZ4 r, ∑ p : Plane, β' x p * curlLin M A (c' + red M x, p)) →
        |⟪curlLin M u', curlLin M u⟫ -
            ∑ p' : Plane, ∑ p : Plane, (∑ x' ∈ boxZ4 r, β' x' p') * (∑ x ∈ boxZ4 r, β x p) *
              entry D (planeTile p') (planeTile p)| ≤
          (128 / (d : ℝ) ^ 4 + C * (8 * r) / ((infNormZ4 D : ℝ) - 8 * r) ^ 5) *
            ((∑ x' ∈ boxZ4 r, ∑ p' : Plane, |β' x' p'|) *
              ∑ x ∈ boxZ4 r, ∑ p : Plane, |β x p|) := by
  obtain ⟨C, hC0, hC⟩ := exists_entry_step_bound
  refine ⟨C, hC0, ?_⟩
  intro M _ c' D d r R t hd hN hR hr hM u u' β β' hβ hβ'
  -- the sizes
  set L : ℕ := infNormZ4 D - 8 * r with hL
  have hL66 : 66 ≤ L := by omega
  have hLr : ((L : ℕ) : ℝ) = (infNormZ4 D : ℝ) - 8 * r := by
    rw [hL, Nat.cast_sub (show 8 * r ≤ infNormZ4 D by omega)]
    norm_num
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 5 := pow_pos hL0 5
  -- every entry against the entry of `ℤ⁴` at the displacement of the centres
  have hentry : ∀ x' ∈ boxZ4 r, ∀ p' : Plane, ∀ x ∈ boxZ4 r, ∀ p : Plane,
      |projMat (allCurls M) (c' + red M D + red M x, p) (c' + red M x', p') -
        entry D (planeTile p') (planeTile p)| ≤
          128 / (d : ℝ) ^ 4 + C * (8 * r) / ((infNormZ4 D : ℝ) - 8 * r) ^ 5 := by
    intro x' hx' p' x hx p
    have hxr : infNormZ4 x ≤ r := (mem_boxZ4_iff _ _).mp hx
    have hxr' : infNormZ4 x' ≤ r := (mem_boxZ4_iff _ _).mp hx'
    have h1 := abs_projMat_sub_entry_le c' D hd hR hr hM hxr hxr' p p'
    have hstep : ∀ (z : SiteZ4) (i : Fin 4), L ≤ infNormZ4 z →
        |entry (shiftZ4 z i) (planeTile p') (planeTile p) -
          entry z (planeTile p') (planeTile p)| ≤ C / (L : ℝ) ^ 5 := by
      intro z i hz
      have h2 := hC (planeTile p') (planeTile p) z i (by omega)
      have h3 : (L : ℝ) ^ 5 ≤ (infNormZ4 z : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hz) 5
      rw [le_div_iff₀ hLpos]
      have h4 := mul_le_mul_of_nonneg_right h3
        (abs_nonneg (entry (shiftZ4 z i) (planeTile p') (planeTile p) -
          entry z (planeTile p') (planeTile p)))
      linarith
    have h5 := oneNorm_sub_le hxr hxr'
    have h6 : |entry (D + (x - x')) (planeTile p') (planeTile p) -
        entry D (planeTile p') (planeTile p)| ≤ C / (L : ℝ) ^ 5 * (oneNorm (x - x') : ℝ) :=
      abs_sub_le_of_steps (f := fun z ↦ entry z (planeTile p') (planeTile p)) hstep
        (oneNorm (x - x')) (x - x') D rfl (by omega)
    rw [div_mul_eq_mul_div] at h6
    have h8 : (oneNorm (x - x') : ℝ) ≤ 8 * r := by exact_mod_cast h5
    have h7 : C * (oneNorm (x - x') : ℝ) / (L : ℝ) ^ 5 ≤ C * (8 * r) / (L : ℝ) ^ 5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hC0) hLpos.le
    rw [← hLr]
    have h11 := abs_sub_le (projMat (allCurls M) (c' + red M D + red M x, p)
      (c' + red M x', p')) (entry (D + (x - x')) (planeTile p') (planeTile p))
      (entry D (planeTile p') (planeTile p))
    linarith
  -- the pairing as a sum over the faces of the two boxes
  have hP := inner_curl_eq_sum_projMat (c := c' + red M D) (c' := c') hβ hβ'
  -- the main term in the same shape
  have hmain : ∑ p' : Plane, ∑ p : Plane, (∑ x' ∈ boxZ4 r, β' x' p') * (∑ x ∈ boxZ4 r, β x p) *
      entry D (planeTile p') (planeTile p) =
      ∑ x' ∈ boxZ4 r, ∑ p' : Plane, β' x' p' *
        ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * entry D (planeTile p') (planeTile p) := by
    have hin : ∀ p' : Plane,
        ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * entry D (planeTile p') (planeTile p) =
          ∑ p : Plane, (∑ x ∈ boxZ4 r, β x p) * entry D (planeTile p') (planeTile p) := by
      intro p'
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [← Finset.sum_mul, hin p', Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _
  rw [hP, hmain]
  -- both sides as sums over the faces of the boxes as pairs
  have e1 : ∀ F : SiteZ4 → Plane → ℝ, ∑ x ∈ boxZ4 r, ∑ p : Plane, F x p =
      ∑ z ∈ boxZ4 r ×ˢ (Finset.univ : Finset Plane), F z.1 z.2 := fun F ↦
    (Finset.sum_product' (boxZ4 r) Finset.univ F).symm
  have hbound := abs_double_sum_sub_le (boxZ4 r ×ˢ (Finset.univ : Finset Plane))
    (boxZ4 r ×ˢ (Finset.univ : Finset Plane)) (fun z ↦ β' z.1 z.2) (fun z ↦ β z.1 z.2)
    (fun z' z ↦ projMat (allCurls M) (c' + red M D + red M z.1, z.2) (c' + red M z'.1, z'.2))
    (fun z' z ↦ entry D (planeTile z'.2) (planeTile z.2))
    (E := 128 / (d : ℝ) ^ 4 + C * (8 * r) / ((infNormZ4 D : ℝ) - 8 * r) ^ 5)
    (fun z' hz' z hz ↦ hentry z'.1 (Finset.mem_product.mp hz').1 z'.2 z.1
      (Finset.mem_product.mp hz).1 z.2)
  simp only [e1]
  exact hbound

end

end Aperanton.PairingOfTwoFaceFieldsThroughTheLatticeProjection4D
