/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
import Aperanton.LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D

/-!
# The three cycles of four cubes on the main diagonal are positive for every weight of the planes

Namespace `Aperanton.ThreeCyclesOfFourCubesOnTheMainDiagonalArePositiveForEveryWeightOfThePlanes4D`.

## What it binds

The entries of the lattice projection on the curls of `ℤ⁴` between two faces at a displacement
(`entry`, root 1788) with their limit at a large displacement (`pim`, `tendsto_entry`, root 2350);
the face of a plane at the origin (`planeTile`, root 1753); the three cycles through four indices
(`threeCycles`, the module MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D) and
the change of the main terms of the pair and of the four when the numbers change
(`abs_pair_term_sub_le`, `abs_four_term_sub_le`, the module
LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D).

## What it holds

1. THE LIMIT KERNEL ON THE MAIN DIAGONAL (`diagSite`, `sg`, `pim_diagSite`): at the displacement
   `t (1, 1, 1, 1)` the limit kernel of root 2350 on the six planes is the matrix `sg / (2 π²)`, for
   every `t ≠ 0`; ONE ORTHONORMAL BASIS OF THE PLANES DIAGONALISES IT (`fr`, `dv`, `lam`,
   `sum_dv_mul`, `sum_sg_dv`): the exterior square of an orthogonal matrix whose first row is the
   direction of the diagonal, with the values `-2` on the three rows that hold this direction and
   `2` on the three others.
2. THE ENTRIES IN THIS BASIS (`rotEntry`, `sum_dv_sg`, `tendsto_entry_diagSite`,
   `tendsto_rotEntry`): `t⁴` times the entry of two rows goes to `lam r / (32 π²)` for equal rows
   and to zero for different rows; at four sites `N t a (1, 1, 1, 1)` all entries are within any
   `ε` of the numbers `lineNum t a b · lam r / (32 π²)` from one `N₀` on (`lineNum`,
   `exists_line_window`).
3. FOUR CLUSTERS WHOSE NUMBERS ARE DIAGONAL IN A COMMON BASIS (`diagNum`, `cycleSum`, `cluster`,
   `threeCycles_diagNum`, `sum_four_diagNum`, `sum_pair_diagNum`): the weighted sum of the three
   cycles is the sum of the three cycles of the four clusters times THE SUM OF THE FOURTH POWERS
   `∑ (m θ h θ)⁴`, the pair is a sum of squares; and the same up to an error for numbers that are
   nearly diagonal (`abs_four_clusters_sub_le`, `abs_two_clusters_sub_le`).
4. THE FLOOR (`diagHeight`, `exists_diagonal_floor`): for four different integers `t a` and a
   finite set of colours there are positive numbers `c₄`, `c₂`, `ε₀` and an `N₀` such that for
   every `N ≥ N₀`, for all numbers between the rows of the four sites within `ε₀ / N⁴` of the
   entries, and FOR ALL REAL WEIGHTS `μ` OF THE SIX ROWS, OF EITHER SIGN, the weighted sum of the
   three cycles is at least `c₄ (∑ μ²)² / N¹⁶` and the pair of every two sites at most
   `c₂ ∑ μ² / N⁸`.
5. THE TWO CURVATURE INVARIANTS (`twoWeights`, `sum_two_invariants`, `sum_twoWeights_sq`,
   `exists_diagonal_floor_two`): `x` times the curl form plus `y` times the second invariant, the
   sum over the directions of the products of the row sums of two curls (`anisoPair`, root 2777),
   is diagonal in the basis of 1 with the weights `x + 4 y` and `x`; so THE FOUR IS AT LEAST
   `c₄ (x² + y²)² / N¹⁶` FOR ALL REAL `x` AND `y`.

## From which hypotheses

Four different integers, a finite nonempty set of colours, `N` from `N₀` on, numbers near the
entries of the projection between different sites. Nothing is asked of the numbers between two rows
of one site, nor of the weights.

## The constants at the values the hypotheses force

With `q` colours, `w = (16 π²)⁻²`, about `4.0 · 10⁻⁵`, and `S = cycleSum (lineNum t)`: `c₄` is
`(4 / 3) S q w²` and `c₂ = 2 q w + 24 q²`. For the places `0, 1, 2, 3` the three cycles are
`1 / 81`, `1 / 256` and `1 / 20736`, so `S = 338 / 20736`, and `c₄` is about `3.5 · 10⁻¹¹ q`; `ε₀`
is about `2.5 · 10⁻¹⁵ / q³`. AGAINST WHAT `ε₀` HAS TO CARRY: the numbers of a flow against the
entries of the projection, whose error goes to zero with the number of the block steps and with the
sharpness; both are chosen after `N`, so after `ε₀`.

## The controls

`μ = 0`: both sides are zero. One row alone, of the value `-2` or `2`: the three cycles read a
fourth power, positive for both signs. All six weights equal: the action of a cube; root 2416 has
this case on a lattice axis, with the value `393216` for each of the three sums of the numerators.
`t` with two equal places: the hypothesis fails, and the number of the pair of these places is zero.

## The row

Root 2416 has the kernel of four cubes at the sites `0, t, 2 t, 3 t` of a lattice axis for the equal
weights of the six planes. On an axis the limit kernel is diagonal in the planes themselves, where
the second curvature invariant is not; the direction of the main diagonal is kept by every
permutation of the four axes, and there the kernel and both invariants are diagonal in one basis.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube field, and the law of a pair
(`TwoPointAxisLaw`, the same root): the numbers of the flow of a level between the curls at four
sites are near the entries of the projection, and the quadratic part of an observable of the class
of a level is its two marginal numbers (root 2782) up to a part that contracts. By 5 the four is
at least a number times the square of the pair, whatever the signs of the two numbers.

## The names it supplies

`diagSite`; `diagSite_injective`; `normSq_diagSite`; `sg`; `pim_diagSite`; `forall_plane`; `fr`;
`dv`; `lam`; `lam_sq`; `fr_values`; `sum_dv_mul`; `sum_sg_dv`; `rotEntry`; `sum_dv_sg`;
`tendsto_entry_diagSite`; `tendsto_rotEntry`; `lineNum`; `lineNum_self`; `lineNum_pos`;
`lineNum_nonneg`; `lineNum_le_one`; `exists_line_window`; `diagNum`; `cycleSum`; `cluster`;
`sum_cluster`; `threeCycles_diagNum`; `sum_four_diagNum`; `sum_pair_diagNum`;
`abs_four_clusters_sub_le`; `abs_two_clusters_sub_le`; `diagHeight`; `diagHeight_sq`;
`abs_diagHeight_le`; `cycleSum_lineNum_pos`; `sum_rows_sq`; `sum_rows_four_ge`;
`sum_rows_abs_sq_le`; `exists_diagonal_floor`; `twoWeights`; `sum_two_invariants`;
`sum_twoWeights_sq`; `exists_diagonal_floor_two`.

## The domain of the statement

Every four different integers, every finite nonempty set of colours, every `N ≥ N₀`, all real
weights.
-/

set_option autoImplicit false

namespace Aperanton.ThreeCyclesOfFourCubesOnTheMainDiagonalArePositiveForEveryWeightOfThePlanes4D

open Filter
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry pairKernel)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D (threeCycles)
open Aperanton.LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D
  (abs_four_term_sub_le abs_pair_term_sub_le)
open scoped Real Topology

noncomputable section

/-! ## Section 1. The limit kernel on the main diagonal -/

/-- The site `(t, t, t, t)` of the main diagonal. -/
def diagSite (t : ℤ) : SiteZ4 := fun _ ↦ t

theorem diagSite_injective : Function.Injective diagSite := fun _ _ h ↦ congrFun h 0

theorem normSq_diagSite (t : ℤ) : normSq (diagSite t) = 4 * (t : ℝ) ^ 2 := by
  unfold normSq diagSite
  rw [Fin.sum_univ_four]
  ring

/-- **(1) `sg`.** The matrix of the limit kernel on the six planes at the main diagonal, up to a
    number: zero between a plane and itself and between two planes without a common direction, a
    sign between two planes with one common direction. -/
def sg (a b : Plane) : ℝ :=
  kr a.1.2 b.1.1 * (1 - kr b.1.2 a.1.1) - kr a.1.1 b.1.1 * (1 - kr b.1.2 a.1.2) -
    kr a.1.2 b.1.2 * (1 - kr b.1.1 a.1.1) + kr a.1.1 b.1.2 * (1 - kr b.1.1 a.1.2)

/-- **(1) `pim_diagSite`.** THE LIMIT KERNEL ON THE MAIN DIAGONAL is `sg / (2 π²)`. -/
theorem pim_diagSite (a b : Plane) {t : ℤ} (ht : t ≠ 0) :
    pim a b (diagSite t) = sg a b / (2 * π ^ 2) := by
  have ht' : (t : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ht
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ i j, tt i j (diagSite t) = 8 * (t : ℝ) ^ 2 * (1 - kr i j) := fun i j ↦ by
    unfold tt
    rw [normSq_diagSite]
    change 8 * (t : ℝ) * (t : ℝ) - 2 * kr i j * (4 * (t : ℝ) ^ 2) = _
    ring
  have h1 : 4 * π ^ 2 * (4 * (t : ℝ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 hπ))
      (mul_ne_zero four_ne_zero (pow_ne_zero 2 ht'))
  have h2 : 2 * π ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hπ)
  unfold pim pnum sg
  simp only [e]
  rw [normSq_diagSite, div_eq_div_iff h1 h2]
  ring

/-- A statement on every plane from the six planes. -/
theorem forall_plane {Q : Plane → Prop} (h1 : Q p01) (h2 : Q p02) (h3 : Q p03) (h4 : Q p12)
    (h5 : Q p13) (h6 : Q p23) (r : Plane) : Q r := by
  have h := Finset.mem_univ r
  rw [univ_plane] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- An orthogonal matrix of four rows, `± 1 / 2` in every place, the first row the main
    diagonal. -/
def fr (k : Fin 4) (i : Fin 4) : ℝ :=
  if k = 0 ∨ i = 0 ∨ k = i then 1 / 2 else -(1 / 2)

/-- **(1) `dv`.** THE BASIS OF THE PLANES AT THE MAIN DIAGONAL: the exterior square of the
    orthogonal matrix `fr`, its rows named by the planes themselves. -/
def dv (r a : Plane) : ℝ :=
  fr r.1.1 a.1.1 * fr r.1.2 a.1.2 - fr r.1.1 a.1.2 * fr r.1.2 a.1.1

/-- The eigenvalues: `-2` for the rows that hold the diagonal, `2` for the others. -/
def lam (r : Plane) : ℝ := if r.1.1 = 0 then -2 else 2

theorem lam_sq (r : Plane) : lam r ^ 2 = 4 := by
  unfold lam
  split_ifs <;> norm_num

/-- The values of the matrix `fr`. -/
theorem fr_values :
    (∀ i, fr 0 i = 1 / 2) ∧ (∀ k, fr k 0 = 1 / 2) ∧ fr 1 1 = 1 / 2 ∧ fr 1 2 = -(1 / 2) ∧
      fr 1 3 = -(1 / 2) ∧ fr 2 1 = -(1 / 2) ∧ fr 2 2 = 1 / 2 ∧ fr 2 3 = -(1 / 2) ∧
      fr 3 1 = -(1 / 2) ∧ fr 3 2 = -(1 / 2) ∧ fr 3 3 = 1 / 2 := by
  have pos : ∀ k i : Fin 4, (k = 0 ∨ i = 0 ∨ k = i) → fr k i = 1 / 2 := fun k i h ↦ ite_eq_left h
  have neg : ∀ k i : Fin 4, ¬(k = 0 ∨ i = 0 ∨ k = i) → fr k i = -(1 / 2) := fun k i h ↦
    ite_eq_right h
  exact ⟨fun i ↦ pos _ _ (Or.inl rfl), fun k ↦ pos _ _ (Or.inr (Or.inl rfl)),
    pos _ _ (by decide), neg _ _ (by decide), neg _ _ (by decide), neg _ _ (by decide),
    pos _ _ (by decide), neg _ _ (by decide), neg _ _ (by decide), neg _ _ (by decide),
    pos _ _ (by decide)⟩

/-- **(1) `sum_dv_mul`.** The basis is orthonormal. -/
theorem sum_dv_mul (r s : Plane) : ∑ a : Plane, dv r a * dv s a = if r = s then 1 else 0 := by
  obtain ⟨f0, g0, f11, f12, f13, f21, f22, f23, f31, f32, f33⟩ := fr_values
  rw [sum_plane]
  revert s
  revert r
  refine forall_plane ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_plane ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
      | (rw [ite_eq_left rfl]
         simp only [dv, p01, p02, p03, p12, p13, p23, f0, g0, f11, f12, f13, f21, f22, f23, f31,
           f32, f33]
         norm_num)
      | (rw [ite_eq_right (by decide)]
         simp only [dv, p01, p02, p03, p12, p13, p23, f0, g0, f11, f12, f13, f21, f22, f23, f31,
           f32, f33]
         norm_num)

/-- **(1) `sum_sg_dv`.** The rows of the basis are eigenvectors of the matrix `sg`. -/
theorem sum_sg_dv (a s : Plane) : ∑ b : Plane, sg a b * dv s b = lam s * dv s a := by
  obtain ⟨f0, g0, f11, f12, f13, f21, f22, f23, f31, f32, f33⟩ := fr_values
  have l0 : ∀ r : Plane, r.1.1 = 0 → lam r = -2 := fun r h ↦ ite_eq_left h
  have l1 : ∀ r : Plane, r.1.1 ≠ 0 → lam r = 2 := fun r h ↦ ite_eq_right h
  have l01 := l0 p01 rfl
  have l02 := l0 p02 rfl
  have l03 := l0 p03 rfl
  have l12 := l1 p12 (by decide)
  have l13 := l1 p13 (by decide)
  have l23 := l1 p23 (by decide)
  rw [sum_plane]
  revert s
  revert a
  refine forall_plane ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_plane ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [l01, l02, l03, l12, l13, l23]
     simp only [sg, dv, p01, p02, p03, p12, p13, p23, f0, g0, f11, f12, f13, f21, f22, f23, f31,
       f32, f33, kr_self, kr_01, kr_02, kr_03, kr_10, kr_12, kr_13, kr_20, kr_21, kr_23, kr_30,
       kr_31, kr_32]
     norm_num)

/-! ## Section 2. The entries of the lattice projection along the diagonal in this basis -/

/-- **(2) `rotEntry`.** The entries of the lattice projection at a displacement, in the basis of
    the main diagonal. -/
def rotEntry (x : SiteZ4) (r s : Plane) : ℝ :=
  ∑ a : Plane, dv r a * ∑ b : Plane, dv s b * entry x (planeTile a) (planeTile b)

theorem sum_dv_sg (r s : Plane) :
    ∑ a : Plane, dv r a * ∑ b : Plane, dv s b * sg a b = if r = s then lam s else 0 := by
  have h : ∀ a : Plane, ∑ b : Plane, dv s b * sg a b = lam s * dv s a := fun a ↦ by
    rw [← sum_sg_dv]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have e : ∑ a : Plane, dv r a * (lam s * dv s a) = lam s * ∑ a : Plane, dv r a * dv s a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h' : ∑ a : Plane, dv r a * ∑ b : Plane, dv s b * sg a b =
      ∑ a : Plane, dv r a * (lam s * dv s a) := Finset.sum_congr rfl fun a _ ↦ by rw [h a]
  rw [h', e, sum_dv_mul, mul_ite, mul_one, mul_zero]

theorem tendsto_entry_diagSite (a b : Plane) :
    Tendsto (fun t : ℤ ↦ (t : ℝ) ^ 4 * entry (diagSite t) (planeTile a) (planeTile b)) cofinite
      (𝓝 (sg a b / (32 * π ^ 2))) := by
  have h := (tendsto_entry (planeTile a) (planeTile b)).comp
    diagSite_injective.tendsto_cofinite
  have h1 := (h.const_mul (1 / 16 : ℝ)).add_const (sg a b / (32 * π ^ 2))
  rw [mul_zero, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with t ht
  change 1 / 16 * (normSq (diagSite t) ^ 2 * entry (diagSite t) (planeTile a) (planeTile b) -
    pim a b (diagSite t)) + sg a b / (32 * π ^ 2) = _
  rw [pim_diagSite a b ht, normSq_diagSite]
  ring

/-- **(2) `tendsto_rotEntry`.** ALONG THE MAIN DIAGONAL THE ENTRIES ARE DIAGONAL IN THE BASIS: `t⁴`
    times the entry of the rows `r`, `s` goes to `lam r / (32 π²)` for `r = s` and to zero
    otherwise. -/
theorem tendsto_rotEntry (r s : Plane) :
    Tendsto (fun t : ℤ ↦ (t : ℝ) ^ 4 * rotEntry (diagSite t) r s) cofinite
      (𝓝 ((if r = s then lam s else 0) / (32 * π ^ 2))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset Plane) fun a _ ↦
    (tendsto_finsetSum (Finset.univ : Finset Plane) fun b _ ↦
      (tendsto_entry_diagSite a b).const_mul (dv s b)).const_mul (dv r a)
  have e : ∑ a : Plane, dv r a * ∑ b : Plane, dv s b * (sg a b / (32 * π ^ 2)) =
      (if r = s then lam s else 0) / (32 * π ^ 2) := by
    rw [← sum_dv_sg, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_div_assoc, Finset.sum_div]
    exact congrArg (dv r a * ·) (Finset.sum_congr rfl fun b _ ↦ (mul_div_assoc _ _ _).symm)
  rw [e] at h
  refine h.congr fun t ↦ ?_
  unfold rotEntry
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have k : ∑ b : Plane, dv s b * ((t : ℝ) ^ 4 * entry (diagSite t) (planeTile a) (planeTile b)) =
      (t : ℝ) ^ 4 * ∑ b : Plane, dv s b * entry (diagSite t) (planeTile a) (planeTile b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [k]
  ring

/-- **(2) `lineNum`.** The number of a pair of places on the line: the inverse of the fourth power
    of their difference, zero for equal places. -/
def lineNum (t : Fin 4 → ℤ) (a b : Fin 4) : ℝ := (((t a - t b : ℤ) : ℝ) ^ 4)⁻¹

theorem lineNum_self (t : Fin 4 → ℤ) (a : Fin 4) : lineNum t a a = 0 := by
  unfold lineNum
  rw [sub_self, Int.cast_zero, zero_pow four_ne_zero, inv_zero]

theorem lineNum_pos {t : Fin 4 → ℤ} (ht : Function.Injective t) {a b : Fin 4} (hab : a ≠ b) :
    0 < lineNum t a b := by
  have h : ((t a - t b : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hab (ht h))
  unfold lineNum
  positivity

theorem lineNum_nonneg (t : Fin 4 → ℤ) (a b : Fin 4) : 0 ≤ lineNum t a b := by
  unfold lineNum
  positivity

theorem lineNum_le_one (t : Fin 4 → ℤ) (a b : Fin 4) : lineNum t a b ≤ 1 := by
  unfold lineNum
  by_cases h : t a - t b = 0
  · rw [h, Int.cast_zero, zero_pow four_ne_zero, inv_zero]
    exact zero_le_one
  · refine inv_le_one_of_one_le₀ ?_
    have h1 : (1 : ℝ) ≤ |((t a - t b : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    have h2 : ((t a - t b : ℤ) : ℝ) ^ 4 = |((t a - t b : ℤ) : ℝ)| ^ 4 :=
      (Even.pow_abs (by decide) _).symm
    rw [h2]
    exact one_le_pow₀ h1

/-- **(2) `exists_line_window`.** FOUR PLACES ON THE MAIN DIAGONAL, SCALED: for every `ε > 0`
    there is `N₀` such that for every `N ≥ N₀` the entries between two of the four sites, times
    `N⁴`, are within `ε` of the diagonal numbers. -/
theorem exists_line_window {t : Fin 4 → ℤ} (ht : Function.Injective t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ a b : Fin 4, a ≠ b → ∀ r s : Plane,
      |(N : ℝ) ^ 4 * rotEntry (diagSite ((N : ℤ) * (t a - t b))) r s -
        (if r = s then lineNum t a b * (lam s / (32 * π ^ 2)) else 0)| ≤ ε := by
  have key : ∀ᶠ N : ℕ in atTop, ∀ a b : Fin 4, ∀ r s : Plane, a ≠ b →
      |(N : ℝ) ^ 4 * rotEntry (diagSite ((N : ℤ) * (t a - t b))) r s -
        (if r = s then lineNum t a b * (lam s / (32 * π ^ 2)) else 0)| ≤ ε := by
    refine eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ eventually_all.mpr fun r ↦
      eventually_all.mpr fun s ↦ ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun N h ↦ absurd hab h
    have hd : t a - t b ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (ht h)
    have hinj : Function.Injective fun N : ℕ ↦ (N : ℤ) * (t a - t b) := fun N N' h ↦
      Nat.cast_injective (R := ℤ) (mul_right_cancel₀ hd h)
    have h1 := (tendsto_rotEntry r s).comp hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h1
    have h2 := h1.const_mul (lineNum t a b)
    have h3 := h2.eventually_mem (Metric.closedBall_mem_nhds _ hε)
    filter_upwards [h3] with N hN _
    rw [Metric.mem_closedBall, Real.dist_eq] at hN
    have hd' : ((t a - t b : ℤ) : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Int.cast_ne_zero.mpr hd)
    have e1 : lineNum t a b * ((((N : ℤ) * (t a - t b) : ℤ) : ℝ) ^ 4 *
        rotEntry (diagSite ((N : ℤ) * (t a - t b))) r s) =
        (N : ℝ) ^ 4 * rotEntry (diagSite ((N : ℤ) * (t a - t b))) r s := by
      have e : (((N : ℤ) * (t a - t b) : ℤ) : ℝ) ^ 4 =
          ((t a - t b : ℤ) : ℝ) ^ 4 * (N : ℝ) ^ 4 := by
        rw [Int.cast_mul, mul_pow, mul_comm, Int.cast_natCast]
      unfold lineNum
      rw [e, mul_assoc, inv_mul_cancel_left₀ hd']
    have e2 : lineNum t a b * ((if r = s then lam s else 0) / (32 * π ^ 2)) =
        if r = s then lineNum t a b * (lam s / (32 * π ^ 2)) else 0 := by
      split_ifs
      · rfl
      · rw [zero_div, mul_zero]
    rw [← e1, ← e2]
    exact hN
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp key
  exact ⟨max 1 N₀, le_max_left _ _, fun N hN a b hab r s ↦
    hN₀ N ((le_max_right _ _).trans hN) a b r s hab⟩

/-! ## Section 3. Four clusters whose numbers are diagonal in a common basis -/

section Clusters

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- **(3) `diagNum`.** Numbers that are diagonal in a common basis `Θ`: the number of the pair of
    clusters times that of the basis row. -/
def diagNum (X : Fin 4 → Fin 4 → ℝ) (h : Θ → ℝ) (i j : Fin 4 × Θ) : ℝ :=
  if i.2 = j.2 then X i.1 j.1 * h i.2 else 0

/-- **(3) `cycleSum`.** The three cycles of the numbers of the pairs of four clusters. -/
def cycleSum (X : Fin 4 → Fin 4 → ℝ) : ℝ :=
  X 0 1 * X 1 2 * X 2 3 * X 0 3 + X 0 1 * X 1 3 * X 2 3 * X 0 2 + X 0 2 * X 1 2 * X 1 3 * X 0 3

/-- The rows of one cluster. -/
def cluster (Θ : Type*) [Fintype Θ] (a : Fin 4) : Finset (Fin 4 × Θ) := {a} ×ˢ Finset.univ

omit [DecidableEq Θ] in
theorem sum_cluster (a : Fin 4) (f : Fin 4 × Θ → ℝ) :
    ∑ i ∈ cluster Θ a, f i = ∑ θ : Θ, f (a, θ) := by
  unfold cluster
  rw [Finset.sum_product, Finset.sum_singleton]

omit [Fintype Θ] in
theorem threeCycles_diagNum (X : Fin 4 → Fin 4 → ℝ) (h : Θ → ℝ) (a b c d : Θ) :
    threeCycles (diagNum X h) (0, a) (1, b) (2, c) (3, d) =
      if b = a ∧ c = a ∧ d = a then cycleSum X * h a ^ 4 else 0 := by
  unfold threeCycles diagNum
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2
      by_cases h3 : a = d
      · subst h3
        simp only [and_self, ↓reduceIte]
        unfold cycleSum
        ring
      · simp only [h3, Ne.symm h3, ↓reduceIte, and_false, mul_zero, zero_mul, add_zero]
    · simp only [h2, Ne.symm h2, ↓reduceIte, false_and, and_false, mul_zero, zero_mul, add_zero]
  · by_cases h2 : a = c
    · subst h2
      simp only [h1, Ne.symm h1, ↓reduceIte, false_and, mul_zero, zero_mul, add_zero]
    · simp only [h1, h2, Ne.symm h1, ↓reduceIte, false_and, zero_mul, add_zero]

/-- **(3) `sum_four_diagNum`.** THE FOUR FOR DIAGONAL NUMBERS: the three cycles of the clusters
    times the sum of the fourth powers. -/
theorem sum_four_diagNum (X : Fin 4 → Fin 4 → ℝ) (h m : Θ → ℝ) :
    ∑ a : Θ, m a * ∑ b : Θ, m b * ∑ c : Θ, m c * ∑ d : Θ, m d *
        (16 * threeCycles (diagNum X h) (0, a) (1, b) (2, c) (3, d)) =
      16 * cycleSum X * ∑ a : Θ, (m a * h a) ^ 4 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have T0 : ∀ b c d : Θ, ¬(b = a ∧ c = a ∧ d = a) →
      threeCycles (diagNum X h) (0, a) (1, b) (2, c) (3, d) = 0 := fun b c d hn ↦ by
    rw [threeCycles_diagNum, ite_eq_right hn]
  have T1 : threeCycles (diagNum X h) (0, a) (1, a) (2, a) (3, a) = cycleSum X * h a ^ 4 := by
    rw [threeCycles_diagNum, ite_eq_left ⟨rfl, rfl, rfl⟩]
  have S1 : ∑ d : Θ, m d * (16 * threeCycles (diagNum X h) (0, a) (1, a) (2, a) (3, d)) =
      m a * (16 * (cycleSum X * h a ^ 4)) := by
    rw [Finset.sum_eq_single a]
    · rw [T1]
    · intro d _ hda
      rw [T0 a a d fun k ↦ hda k.2.2, mul_zero, mul_zero]
    · intro k
      exact absurd (Finset.mem_univ a) k
  have S2 : ∑ c : Θ, m c * ∑ d : Θ, m d *
      (16 * threeCycles (diagNum X h) (0, a) (1, a) (2, c) (3, d)) =
        m a * (m a * (16 * (cycleSum X * h a ^ 4))) := by
    rw [Finset.sum_eq_single a]
    · rw [S1]
    · intro c _ hca
      rw [Finset.sum_eq_zero, mul_zero]
      intro d _
      rw [T0 a c d fun k ↦ hca k.2.1, mul_zero, mul_zero]
    · intro k
      exact absurd (Finset.mem_univ a) k
  have S3 : ∑ b : Θ, m b * ∑ c : Θ, m c * ∑ d : Θ, m d *
      (16 * threeCycles (diagNum X h) (0, a) (1, b) (2, c) (3, d)) =
        m a * (m a * (m a * (16 * (cycleSum X * h a ^ 4)))) := by
    rw [Finset.sum_eq_single a]
    · rw [S2]
    · intro b _ hba
      rw [Finset.sum_eq_zero, mul_zero]
      intro c _
      rw [Finset.sum_eq_zero, mul_zero]
      intro d _
      rw [T0 b c d fun k ↦ hba k.1, mul_zero, mul_zero]
    · intro k
      exact absurd (Finset.mem_univ a) k
  rw [S3]
  ring

/-- **(3) `sum_pair_diagNum`.** The pair for diagonal numbers. -/
theorem sum_pair_diagNum (X : Fin 4 → Fin 4 → ℝ) (h m : Θ → ℝ) (a b : Fin 4) :
    ∑ θ : Θ, m θ * ∑ φ : Θ, m φ * (2 * diagNum X h (a, θ) (b, φ) ^ 2) =
      2 * X a b ^ 2 * ∑ θ : Θ, (m θ * h θ) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.sum_eq_single θ]
  · unfold diagNum
    rw [ite_eq_left rfl]
    ring
  · intro φ _ hφ
    unfold diagNum
    rw [ite_eq_right (Ne.symm hφ)]
    ring
  · intro k
    exact absurd (Finset.mem_univ θ) k

/-- **(3) `abs_four_clusters_sub_le`.** FOUR CLUSTERS WHOSE NUMBERS ARE NEARLY DIAGONAL: the main
    term of the fourth cumulant is the three cycles of the clusters times the sum of the fourth
    powers. -/
theorem abs_four_clusters_sub_le {X : Fin 4 → Fin 4 → ℝ} {h m : Θ → ℝ}
    {γ : Fin 4 × Θ → Fin 4 × Θ → ℝ} {G₀ ε : ℝ} (hX : ∀ a, X a a = 0) (hG : 0 ≤ G₀)
    (hε : 0 ≤ ε) (hb : ∀ i j, |diagNum X h i j| + ε ≤ G₀)
    (hγ : ∀ i j, i.1 ≠ j.1 → |γ i j - diagNum X h i j| ≤ ε) :
    |∑ i ∈ cluster Θ 0, m i.2 * ∑ j ∈ cluster Θ 1, m j.2 * ∑ k ∈ cluster Θ 2, m k.2 *
          ∑ l ∈ cluster Θ 3, m l.2 * (16 * threeCycles γ i j k l) -
        16 * cycleSum X * ∑ θ : Θ, (m θ * h θ) ^ 4| ≤
      (∑ θ : Θ, |m θ|) * ((∑ θ : Θ, |m θ|) * ((∑ θ : Θ, |m θ|) * ((∑ θ : Θ, |m θ|) *
        (192 * G₀ ^ 3 * ε)))) := by
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Fin 4 × Θ → Fin 4 × Θ → ℝ,
    γ' = fun i j ↦ if i.1 = j.1 then 0 else γ i j := ⟨_, rfl⟩
  have d0 : ∀ i j : Fin 4 × Θ, i.1 = j.1 → diagNum X h i j = 0 := fun i j hij ↦ by
    unfold diagNum
    rw [hij, hX, zero_mul, ite_self]
  have h1 : ∀ i j, |γ' i j - diagNum X h i j| ≤ ε := fun i j ↦ by
    rw [hγ']
    by_cases hij : i.1 = j.1
    · simp only [hij, ↓reduceIte]
      rw [d0 i j hij, sub_zero, abs_zero]
      exact hε
    · simp only [hij, ↓reduceIte]
      exact hγ i j hij
  have h2 : ∀ i j, |diagNum X h i j| ≤ G₀ := fun i j ↦ by linarith [hb i j]
  have h3 : ∀ i j, |γ' i j| ≤ G₀ := fun i j ↦ by
    have k1 := abs_add_le (diagNum X h i j) (γ' i j - diagNum X h i j)
    rw [add_sub_cancel] at k1
    linarith [hb i j, h1 i j]
  have hw : ∀ a : Fin 4, ∑ i ∈ cluster Θ a, |m i.2| ≤ ∑ θ : Θ, |m θ| :=
    fun a ↦ (sum_cluster a fun i ↦ |m i.2|).le
  have e1 : ∑ i ∈ cluster Θ 0, m i.2 * ∑ j ∈ cluster Θ 1, m j.2 * ∑ k ∈ cluster Θ 2, m k.2 *
      ∑ l ∈ cluster Θ 3, m l.2 * (16 * threeCycles γ i j k l) =
        ∑ i ∈ cluster Θ 0, m i.2 * ∑ j ∈ cluster Θ 1, m j.2 * ∑ k ∈ cluster Θ 2, m k.2 *
          ∑ l ∈ cluster Θ 3, m l.2 * (16 * threeCycles γ' i j k l) := by
    simp only [sum_cluster]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (m a * ·) (Finset.sum_congr rfl fun b _ ↦
      congrArg (m b * ·) (Finset.sum_congr rfl fun c _ ↦ congrArg (m c * ·)
        (Finset.sum_congr rfl fun d _ ↦ congrArg (fun x ↦ m d * (16 * x)) ?_)))
    have q : ∀ (x y : Fin 4) (θ φ : Θ), x ≠ y → γ' (x, θ) (y, φ) = γ (x, θ) (y, φ) :=
      fun x y θ φ hxy ↦ by
        rw [hγ']
        exact ite_eq_right hxy
    unfold threeCycles
    rw [q 0 1 a b (by decide), q 1 2 b c (by decide), q 2 3 c d (by decide),
      q 0 3 a d (by decide), q 1 3 b d (by decide), q 0 2 a c (by decide)]
  have e2 : ∑ i ∈ cluster Θ 0, m i.2 * ∑ j ∈ cluster Θ 1, m j.2 * ∑ k ∈ cluster Θ 2, m k.2 *
      ∑ l ∈ cluster Θ 3, m l.2 * (16 * threeCycles (diagNum X h) i j k l) =
        16 * cycleSum X * ∑ θ : Θ, (m θ * h θ) ^ 4 := by
    simp only [sum_cluster]
    exact sum_four_diagNum X h m
  rw [e1, ← e2]
  exact abs_four_term_sub_le (hw 0) (hw 1) (hw 2) (hw 3) hG hε h3 h2 h1

/-- **(3) `abs_two_clusters_sub_le`.** Two clusters whose numbers are nearly diagonal. -/
theorem abs_two_clusters_sub_le {X : Fin 4 → Fin 4 → ℝ} {h m : Θ → ℝ}
    {γ : Fin 4 × Θ → Fin 4 × Θ → ℝ} {G₀ ε : ℝ} (hX : ∀ a, X a a = 0) (hG : 0 ≤ G₀)
    (hε : 0 ≤ ε) (hb : ∀ i j, |diagNum X h i j| + ε ≤ G₀)
    (hγ : ∀ i j, i.1 ≠ j.1 → |γ i j - diagNum X h i j| ≤ ε) {a b : Fin 4} (hab : a ≠ b) :
    |∑ i ∈ cluster Θ a, m i.2 * ∑ j ∈ cluster Θ b, m j.2 * (2 * γ i j ^ 2) -
        2 * X a b ^ 2 * ∑ θ : Θ, (m θ * h θ) ^ 2| ≤
      (∑ θ : Θ, |m θ|) * ((∑ θ : Θ, |m θ|) * (4 * G₀ * ε)) := by
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Fin 4 × Θ → Fin 4 × Θ → ℝ,
    γ' = fun i j ↦ if i.1 = j.1 then 0 else γ i j := ⟨_, rfl⟩
  have d0 : ∀ i j : Fin 4 × Θ, i.1 = j.1 → diagNum X h i j = 0 := fun i j hij ↦ by
    unfold diagNum
    rw [hij, hX, zero_mul, ite_self]
  have h1 : ∀ i j, |γ' i j - diagNum X h i j| ≤ ε := fun i j ↦ by
    rw [hγ']
    by_cases hij : i.1 = j.1
    · simp only [hij, ↓reduceIte]
      rw [d0 i j hij, sub_zero, abs_zero]
      exact hε
    · simp only [hij, ↓reduceIte]
      exact hγ i j hij
  have h2 : ∀ i j, |diagNum X h i j| ≤ G₀ := fun i j ↦ by linarith [hb i j]
  have h3 : ∀ i j, |γ' i j| ≤ G₀ := fun i j ↦ by
    have k1 := abs_add_le (diagNum X h i j) (γ' i j - diagNum X h i j)
    rw [add_sub_cancel] at k1
    linarith [hb i j, h1 i j]
  have hw : ∀ a : Fin 4, ∑ i ∈ cluster Θ a, |m i.2| ≤ ∑ θ : Θ, |m θ| :=
    fun a ↦ (sum_cluster a fun i ↦ |m i.2|).le
  have e1 : ∑ i ∈ cluster Θ a, m i.2 * ∑ j ∈ cluster Θ b, m j.2 * (2 * γ i j ^ 2) =
      ∑ i ∈ cluster Θ a, m i.2 * ∑ j ∈ cluster Θ b, m j.2 * (2 * γ' i j ^ 2) := by
    simp only [sum_cluster]
    refine Finset.sum_congr rfl fun θ _ ↦ congrArg (m θ * ·) (Finset.sum_congr rfl fun φ _ ↦
      congrArg (fun x ↦ m φ * (2 * x ^ 2)) ?_)
    rw [hγ']
    exact (ite_eq_right hab).symm
  have e2 : ∑ i ∈ cluster Θ a, m i.2 * ∑ j ∈ cluster Θ b, m j.2 * (2 * diagNum X h i j ^ 2) =
      2 * X a b ^ 2 * ∑ θ : Θ, (m θ * h θ) ^ 2 := by
    simp only [sum_cluster]
    exact sum_pair_diagNum X h m a b
  rw [e1, ← e2]
  exact abs_pair_term_sub_le (hw a) (hw b) hG hε h3 h2 h1

end Clusters

/-! ## Section 4. Four cubes on the main diagonal -/

section Diagonal

variable {Col : Type*} [Fintype Col] [DecidableEq Col]

/-- **(4) `diagHeight`.** The number of a row of the basis at the unit distance. -/
def diagHeight (θ : Plane × Col) : ℝ := lam θ.1 / (32 * π ^ 2)

omit [Fintype Col] [DecidableEq Col] in
theorem diagHeight_sq (θ : Plane × Col) : diagHeight θ ^ 2 = ((16 * π ^ 2) ^ 2)⁻¹ := by
  unfold diagHeight
  rw [div_pow, lam_sq]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h1 : (32 * π ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ))
  have h2 : (16 * π ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ))
  rw [div_eq_iff h1, eq_comm, inv_mul_eq_iff_eq_mul₀ h2]
  ring

omit [Fintype Col] [DecidableEq Col] in
theorem abs_diagHeight_le (θ : Plane × Col) : |diagHeight θ| ≤ 1 / 2 := by
  have h1 := diagHeight_sq θ
  have h2 : (4 : ℝ) ≤ (16 * π ^ 2) ^ 2 := by
    have h3 : 1 ≤ π ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h5 := pow_le_pow_left₀ (by norm_num) (by linarith : (16 : ℝ) ≤ 16 * π ^ 2) 2
    linarith
  have h4 : ((16 * π ^ 2) ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  rw [h1]
  refine h4.trans (le_of_eq ?_)
  norm_num

/-- The three cycles of four different places are positive. -/
theorem cycleSum_lineNum_pos {t : Fin 4 → ℤ} (ht : Function.Injective t) :
    0 < cycleSum (lineNum t) := by
  have p : ∀ a b : Fin 4, a ≠ b → 0 < lineNum t a b := fun a b h ↦ lineNum_pos ht h
  have h01 := p 0 1 (by decide)
  have h02 := p 0 2 (by decide)
  have h03 := p 0 3 (by decide)
  have h12 := p 1 2 (by decide)
  have h13 := p 1 3 (by decide)
  have h23 := p 2 3 (by decide)
  unfold cycleSum
  positivity

omit [DecidableEq Col] in
theorem sum_rows_sq (μ : Plane → ℝ) :
    ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 2 =
      (Fintype.card Col : ℝ) * ((16 * π ^ 2) ^ 2)⁻¹ * ∑ r : Plane, μ r ^ 2 := by
  have h : ∀ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 2 =
      ((16 * π ^ 2) ^ 2)⁻¹ * μ θ.1 ^ 2 := fun θ ↦ by
    rw [mul_pow, diagHeight_sq]
    ring
  rw [Finset.sum_congr rfl fun θ _ ↦ h θ, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq Col] in
theorem sum_rows_four_ge (μ : Plane → ℝ) :
    (Fintype.card Col : ℝ) * (((16 * π ^ 2) ^ 2)⁻¹ ^ 2 / 6) * (∑ r : Plane, μ r ^ 2) ^ 2 ≤
      ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 4 := by
  have h : ∀ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 4 =
      ((16 * π ^ 2) ^ 2)⁻¹ ^ 2 * (μ θ.1 ^ 2) ^ 2 := fun θ ↦ by
    have e : (μ θ.1 * diagHeight θ) ^ 4 = (diagHeight θ ^ 2) ^ 2 * (μ θ.1 ^ 2) ^ 2 := by ring
    rw [e, diagHeight_sq]
  have h6 : (Finset.univ : Finset Plane).card = 6 := by decide
  have k := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Plane)) (f := fun r ↦ μ r ^ 2)
  rw [h6] at k
  rw [Finset.sum_congr rfl fun θ _ ↦ h θ, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hq : 0 ≤ (Fintype.card Col : ℝ) * ((16 * π ^ 2) ^ 2)⁻¹ ^ 2 := by positivity
  have k2 := mul_le_mul_of_nonneg_left k hq
  push_cast at k2
  linarith

omit [DecidableEq Col] in
theorem sum_rows_abs_sq_le (μ : Plane → ℝ) :
    (∑ θ : Plane × Col, |μ θ.1|) ^ 2 ≤
      (Fintype.card Col : ℝ) ^ 2 * 6 * ∑ r : Plane, μ r ^ 2 := by
  have h6 : (Finset.univ : Finset Plane).card = 6 := by decide
  have k := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Plane)) (f := fun r ↦ |μ r|)
  rw [h6] at k
  simp only [sq_abs] at k
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_pow]
  have k2 := mul_le_mul_of_nonneg_left k (sq_nonneg (Fintype.card Col : ℝ))
  push_cast at k2
  linarith

variable [Nonempty Col]

/-- **(4) `exists_diagonal_floor`.** FOUR CUBES ON THE MAIN DIAGONAL HAVE A POSITIVE FOURTH
    CUMULANT IN UNITS OF THE SQUARE OF THEIR PAIR, WHATEVER THE NUMBERS OF THE SIX PLANES. For
    four different integers `t a` and a finite set of colours there are positive numbers `c₄`,
    `c₂`, `ε₀` and an `N₀` such that for every `N ≥ N₀`, for all numbers `g` between the rows of
    the four sites `N t a (1, 1, 1, 1)` that are within `ε₀ / N⁴` of the entries of the lattice
    projection in the basis of the diagonal, and for all weights `μ` of the six rows: `c₄ (∑ r, μ
    r²)² ≤ N¹⁶ · 16 ∑ μ μ μ μ (the three cycles of g)` and `N⁸ · 2 ∑ μ μ g² ≤ c₂ ∑ r, μ r²` for
    every pair of the sites. -/
theorem exists_diagonal_floor {t : Fin 4 → ℤ} (ht : Function.Injective t) :
    ∃ c₄ c₂ ε₀ : ℝ, 0 < c₄ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ g : Fin 4 × (Plane × Col) → Fin 4 × (Plane × Col) → ℝ,
        (∀ i j, i.1 ≠ j.1 → |(N : ℝ) ^ 4 * g i j - (N : ℝ) ^ 4 * (if i.2.2 = j.2.2 then
          rotEntry (diagSite ((N : ℤ) * (t i.1 - t j.1))) i.2.1 j.2.1 else 0)| ≤ ε₀) →
        ∀ μ : Plane → ℝ,
          c₄ * (∑ r : Plane, μ r ^ 2) ^ 2 ≤ (N : ℝ) ^ 16 *
            ∑ i ∈ cluster (Plane × Col) 0, μ i.2.1 * ∑ j ∈ cluster (Plane × Col) 1, μ j.2.1 *
              ∑ k ∈ cluster (Plane × Col) 2, μ k.2.1 * ∑ l ∈ cluster (Plane × Col) 3, μ l.2.1 *
                (16 * threeCycles g i j k l) ∧
          ∀ a b : Fin 4, a ≠ b → (N : ℝ) ^ 8 * ∑ i ∈ cluster (Plane × Col) a, μ i.2.1 *
            ∑ j ∈ cluster (Plane × Col) b, μ j.2.1 * (2 * g i j ^ 2) ≤
              c₂ * ∑ r : Plane, μ r ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Fintype.card Col : ℝ) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact_mod_cast Fintype.card_pos (α := Col)
  have hq0 : 0 < q := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((16 * π ^ 2) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    have := Real.pi_pos
    positivity
  have hX := cycleSum_lineNum_pos ht
  obtain ⟨S, hS⟩ : ∃ S, S = cycleSum (lineNum t) := ⟨_, rfl⟩
  rw [← hS] at hX
  -- the main number and the size of the error it can bear
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * S * (q * (w ^ 2 / 6)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨D, hD⟩ : ∃ D, D = (q ^ 2 * 6) ^ 2 * 192 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 2) (c / (2 * D)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]
    exact min_le_left _ _
  have hεD : D * ε ≤ c / 2 := by
    have h1 : ε ≤ c / (2 * D) := by
      rw [hε]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨N₀, hN₀, hwin⟩ := exists_line_window ht (half_pos hε0)
  refine ⟨c / 2, 2 * (q * w) + q ^ 2 * 6 * 4, ε / 2, half_pos hc0, by positivity,
    half_pos hε0, N₀, hN₀, fun N hN g hg μ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin 4 × (Plane × Col) → Fin 4 × (Plane × Col) → ℝ,
    γ = fun i j ↦ (N : ℝ) ^ 4 * g i j := ⟨_, rfl⟩
  have near : ∀ i j : Fin 4 × (Plane × Col), i.1 ≠ j.1 →
      |γ i j - diagNum (lineNum t) diagHeight i j| ≤ ε := fun i j hij ↦ by
    have k1 := hg i j hij
    have k2 := hwin N hN i.1 j.1 hij i.2.1 j.2.1
    have e : (N : ℝ) ^ 4 * (if i.2.2 = j.2.2 then
        rotEntry (diagSite ((N : ℤ) * (t i.1 - t j.1))) i.2.1 j.2.1 else 0) -
          diagNum (lineNum t) diagHeight i j = if i.2.2 = j.2.2 then
        (N : ℝ) ^ 4 * rotEntry (diagSite ((N : ℤ) * (t i.1 - t j.1))) i.2.1 j.2.1 -
          (if i.2.1 = j.2.1 then lineNum t i.1 j.1 * (lam j.2.1 / (32 * π ^ 2)) else 0)
        else 0 := by
      unfold diagNum diagHeight
      by_cases h1 : i.2.2 = j.2.2
      · by_cases h2 : i.2.1 = j.2.1
        · rw [ite_eq_left h1, ite_eq_left (Prod.ext h2 h1), ite_eq_left h1, ite_eq_left h2, h2]
        · rw [ite_eq_left h1, ite_eq_right fun h ↦ h2 (congrArg Prod.fst h), ite_eq_left h1,
            ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 (congrArg Prod.snd h), ite_eq_right h1,
          mul_zero, sub_zero]
    have k3 : |(N : ℝ) ^ 4 * (if i.2.2 = j.2.2 then
        rotEntry (diagSite ((N : ℤ) * (t i.1 - t j.1))) i.2.1 j.2.1 else 0) -
          diagNum (lineNum t) diagHeight i j| ≤ ε / 2 := by
      rw [e]
      by_cases h1 : i.2.2 = j.2.2
      · rw [ite_eq_left h1]
        exact k2
      · rw [ite_eq_right h1, abs_zero]
        exact (half_pos hε0).le
    rw [hγ]
    refine (abs_sub_le _ _ _).trans ((add_le_add k1 k3).trans (le_of_eq (add_halves ε)))
  have hb : ∀ i j : Fin 4 × (Plane × Col), |diagNum (lineNum t) diagHeight i j| + ε ≤ 1 :=
    fun i j ↦ by
      have k : |diagNum (lineNum t) diagHeight i j| ≤ 1 / 2 := by
        unfold diagNum
        split_ifs
        · rw [abs_mul, abs_of_nonneg (lineNum_nonneg t _ _)]
          have k1 := mul_le_mul (lineNum_le_one t i.1 j.1) (abs_diagHeight_le i.2) (abs_nonneg _)
            zero_le_one
          linarith
        · rw [abs_zero]
          norm_num
      linarith
  have hM : 0 ≤ ∑ r : Plane, μ r ^ 2 := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  obtain ⟨M, hMe⟩ : ∃ M, M = ∑ r : Plane, μ r ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ θ : Plane × Col, |μ θ.1| := ⟨_, rfl⟩
  have hTM : T ^ 2 ≤ q ^ 2 * 6 * M := by
    rw [hT, hq, hMe]
    exact sum_rows_abs_sq_le μ
  rw [← hMe] at hM ⊢
  constructor
  · have k1 : |∑ i ∈ cluster (Plane × Col) 0, μ i.2.1 * ∑ j ∈ cluster (Plane × Col) 1, μ j.2.1 *
        ∑ k ∈ cluster (Plane × Col) 2, μ k.2.1 * ∑ l ∈ cluster (Plane × Col) 3, μ l.2.1 *
          (16 * threeCycles γ i j k l) -
        16 * cycleSum (lineNum t) * ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 4| ≤
        (∑ θ : Plane × Col, |μ θ.1|) * ((∑ θ : Plane × Col, |μ θ.1|) *
          ((∑ θ : Plane × Col, |μ θ.1|) * ((∑ θ : Plane × Col, |μ θ.1|) *
            (192 * 1 ^ 3 * ε)))) :=
      abs_four_clusters_sub_le (m := fun θ : Plane × Col ↦ μ θ.1) (lineNum_self t)
        zero_le_one hε0.le hb near
    have k2 := sum_rows_four_ge (Col := Col) μ
    rw [← hq, ← hw, ← hMe] at k2
    rw [← hT, ← hS] at k1
    have e1 : (N : ℝ) ^ 16 *
        ∑ i ∈ cluster (Plane × Col) 0, μ i.2.1 * ∑ j ∈ cluster (Plane × Col) 1, μ j.2.1 *
          ∑ k ∈ cluster (Plane × Col) 2, μ k.2.1 * ∑ l ∈ cluster (Plane × Col) 3, μ l.2.1 *
            (16 * threeCycles g i j k l) =
        ∑ i ∈ cluster (Plane × Col) 0, μ i.2.1 * ∑ j ∈ cluster (Plane × Col) 1, μ j.2.1 *
          ∑ k ∈ cluster (Plane × Col) 2, μ k.2.1 * ∑ l ∈ cluster (Plane × Col) 3, μ l.2.1 *
            (16 * threeCycles γ i j k l) := by
      have h4 : ∀ i j k l, threeCycles γ i j k l = (N : ℝ) ^ 16 * threeCycles g i j k l :=
        fun i j k l ↦ by
          have h9 : ∀ x y, γ x y = (N : ℝ) ^ 4 * g x y := fun x y ↦ by rw [hγ]
          unfold threeCycles
          simp only [h9]
          ring
      simp only [h4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [e1]
    have k3 : T * (T * (T * (T * (192 * 1 ^ 3 * ε)))) ≤ c / 2 * M ^ 2 := by
      have e : T * (T * (T * (T * (192 * 1 ^ 3 * ε)))) = (T ^ 2) ^ 2 * (192 * ε) := by ring
      have h5 := pow_le_pow_left₀ (sq_nonneg T) hTM 2
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 192 * ε)
      have h7 : (q ^ 2 * 6 * M) ^ 2 * (192 * ε) = D * ε * M ^ 2 := by
        rw [hD]
        ring
      rw [e]
      refine h6.trans ?_
      rw [h7]
      exact mul_le_mul_of_nonneg_right hεD (sq_nonneg M)
    have k4 : c * M ^ 2 ≤ 16 * S * ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 4 := by
      have h8 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 16 * S)
      refine le_trans (le_of_eq ?_) h8
      rw [hc]
      ring
    have k5 := (abs_le.mp k1).1
    linarith
  · intro a b hab
    have k1 : |∑ i ∈ cluster (Plane × Col) a, μ i.2.1 * ∑ j ∈ cluster (Plane × Col) b, μ j.2.1 *
          (2 * γ i j ^ 2) -
        2 * lineNum t a b ^ 2 * ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 2| ≤
        (∑ θ : Plane × Col, |μ θ.1|) * ((∑ θ : Plane × Col, |μ θ.1|) * (4 * 1 * ε)) :=
      abs_two_clusters_sub_le (m := fun θ : Plane × Col ↦ μ θ.1) (lineNum_self t)
        zero_le_one hε0.le hb near hab
    have k2 := sum_rows_sq (Col := Col) μ
    rw [← hq, ← hw, ← hMe] at k2
    rw [← hT, k2] at k1
    have e1 : (N : ℝ) ^ 8 * ∑ i ∈ cluster (Plane × Col) a, μ i.2.1 *
        ∑ j ∈ cluster (Plane × Col) b, μ j.2.1 * (2 * g i j ^ 2) =
          ∑ i ∈ cluster (Plane × Col) a, μ i.2.1 * ∑ j ∈ cluster (Plane × Col) b, μ j.2.1 *
            (2 * γ i j ^ 2) := by
      rw [hγ]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e1]
    have hl1 : lineNum t a b ^ 2 ≤ 1 := pow_le_one₀ (lineNum_nonneg t a b) (lineNum_le_one t a b)
    have k3 : 2 * lineNum t a b ^ 2 * (q * w * M) ≤ 2 * (q * w) * M := by
      have h1 : 0 ≤ q * w * M := by positivity
      have h2 := mul_le_mul_of_nonneg_right hl1 h1
      linarith
    have k4 : T * (T * (4 * 1 * ε)) ≤ q ^ 2 * 6 * 4 * M := by
      have e : T * (T * (4 * 1 * ε)) = T ^ 2 * (4 * ε) := by ring
      have h1 := mul_le_mul hTM (by linarith : 4 * ε ≤ 4) (by positivity) (by positivity)
      rw [e]
      linarith
    have k5 := (abs_le.mp k1).2
    linarith

end Diagonal

/-! ## Section 5. The two curvature invariants of the four axes in this basis -/

/-- **(5) `twoWeights`.** The weights of the six rows for `x` times the curl form plus `y` times
    the second curvature invariant. -/
def twoWeights (x y : ℝ) (r : Plane) : ℝ := if r.1.1 = 0 then x + 4 * y else x

/-- **(5) `sum_two_invariants`.** THE TWO CURVATURE INVARIANTS ARE DIAGONAL IN THE BASIS OF THE
    MAIN DIAGONAL: for two curls at a site the sum over the planes of the products and the sum
    over the directions of the products of the row sums are read in the coordinates of the basis
    with the weights `twoWeights`. -/
theorem sum_two_invariants {F G : Fin 4 → Fin 4 → ℝ} (hF : ∀ i j, F j i = -F i j)
    (hG : ∀ i j, G j i = -G i j) (x y : ℝ) :
    x * ∑ a : Plane, F a.1.1 a.1.2 * G a.1.1 a.1.2 + y * ∑ c, (∑ a, F c a) * ∑ b, G c b =
      ∑ r : Plane, twoWeights x y r * ((∑ a : Plane, dv r a * F a.1.1 a.1.2) *
        ∑ a : Plane, dv r a * G a.1.1 a.1.2) := by
  obtain ⟨f0, g0, f11, f12, f13, f21, f22, f23, f31, f32, f33⟩ := fr_values
  have w0 : ∀ r : Plane, r.1.1 = 0 → twoWeights x y r = x + 4 * y := fun r h ↦ ite_eq_left h
  have w1 : ∀ r : Plane, r.1.1 ≠ 0 → twoWeights x y r = x := fun r h ↦ ite_eq_right h
  have d : ∀ {K : Fin 4 → Fin 4 → ℝ}, (∀ i j, K j i = -K i j) → ∀ i, K i i = 0 := fun h i ↦ by
    linarith [h i i]
  simp only [sum_plane, Fin.sum_univ_four]
  rw [w0 p01 rfl, w0 p02 rfl, w0 p03 rfl, w1 p12 (by decide), w1 p13 (by decide),
    w1 p23 (by decide)]
  simp only [dv, p01, p02, p03, p12, p13, p23, f0, g0, f11, f12, f13, f21, f22, f23, f31, f32,
    f33]
  rw [d hF 0, d hF 1, d hF 2, d hF 3, d hG 0, d hG 1, d hG 2, d hG 3, hF 0 1, hF 0 2, hF 0 3,
    hF 1 2, hF 1 3, hF 2 3, hG 0 1, hG 0 2, hG 0 3, hG 1 2, hG 1 3, hG 2 3]
  ring

/-- The squares of the six weights against the two numbers. -/
theorem sum_twoWeights_sq (x y : ℝ) :
    2 * (x ^ 2 + y ^ 2) ≤ ∑ r : Plane, twoWeights x y r ^ 2 ∧
      ∑ r : Plane, twoWeights x y r ^ 2 ≤ 52 * (x ^ 2 + y ^ 2) := by
  have w0 : ∀ r : Plane, r.1.1 = 0 → twoWeights x y r = x + 4 * y := fun r h ↦ ite_eq_left h
  have w1 : ∀ r : Plane, r.1.1 ≠ 0 → twoWeights x y r = x := fun r h ↦ ite_eq_right h
  rw [sum_plane, w0 p01 rfl, w0 p02 rfl, w0 p03 rfl, w1 p12 (by decide), w1 p13 (by decide),
    w1 p23 (by decide)]
  constructor
  · nlinarith [sq_nonneg (2 * x + 6 * y), sq_nonneg y]
  · nlinarith [sq_nonneg (6 * x - 2 * y), sq_nonneg x]

/-- **(5) `exists_diagonal_floor_two`.** THE FLOOR IN THE TWO MARGINAL NUMBERS. As
    `exists_diagonal_floor`, for the weights of `x` times the curl form plus `y` times the second
    curvature invariant: the four is at least `c₄ (x² + y²)²` and every pair at most
    `c₂ (x² + y²)`, for all real `x` and `y` of either sign. -/
theorem exists_diagonal_floor_two {Col : Type*} [Fintype Col] [DecidableEq Col] [Nonempty Col]
    {t : Fin 4 → ℤ} (ht : Function.Injective t) :
    ∃ c₄ c₂ ε₀ : ℝ, 0 < c₄ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ g : Fin 4 × (Plane × Col) → Fin 4 × (Plane × Col) → ℝ,
        (∀ i j, i.1 ≠ j.1 → |(N : ℝ) ^ 4 * g i j - (N : ℝ) ^ 4 * (if i.2.2 = j.2.2 then
          rotEntry (diagSite ((N : ℤ) * (t i.1 - t j.1))) i.2.1 j.2.1 else 0)| ≤ ε₀) →
        ∀ x y : ℝ,
          c₄ * (x ^ 2 + y ^ 2) ^ 2 ≤ (N : ℝ) ^ 16 *
            ∑ i ∈ cluster (Plane × Col) 0, twoWeights x y i.2.1 *
              ∑ j ∈ cluster (Plane × Col) 1, twoWeights x y j.2.1 *
                ∑ k ∈ cluster (Plane × Col) 2, twoWeights x y k.2.1 *
                  ∑ l ∈ cluster (Plane × Col) 3, twoWeights x y l.2.1 *
                    (16 * threeCycles g i j k l) ∧
          ∀ a b : Fin 4, a ≠ b → (N : ℝ) ^ 8 *
            ∑ i ∈ cluster (Plane × Col) a, twoWeights x y i.2.1 *
              ∑ j ∈ cluster (Plane × Col) b, twoWeights x y j.2.1 * (2 * g i j ^ 2) ≤
                c₂ * (x ^ 2 + y ^ 2) := by
  obtain ⟨c₄, c₂, ε₀, h4, h2, hε, N₀, hN₀, h⟩ := exists_diagonal_floor (Col := Col) ht
  refine ⟨4 * c₄, 52 * c₂, ε₀, by positivity, by positivity, hε, N₀, hN₀,
    fun N hN g hg x y ↦ ?_⟩
  obtain ⟨k4, k2⟩ := h N hN g hg (twoWeights x y)
  obtain ⟨lo, hi⟩ := sum_twoWeights_sq x y
  refine ⟨le_trans ?_ k4, fun a b hab ↦ (k2 a b hab).trans ?_⟩
  · have h0 : 0 ≤ 2 * (x ^ 2 + y ^ 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 lo 2) h4.le
    refine le_trans (le_of_eq ?_) h1
    ring
  · have h1 := mul_le_mul_of_nonneg_left hi h2.le
    refine h1.trans (le_of_eq ?_)
    ring

end

end Aperanton.ThreeCyclesOfFourCubesOnTheMainDiagonalArePositiveForEveryWeightOfThePlanes4D
