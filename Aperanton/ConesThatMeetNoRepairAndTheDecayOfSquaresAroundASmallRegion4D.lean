/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D

/-!
# Cones that meet no repair, and the decay of the squares around a small region

Namespace `Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D`.

## What it binds

From root 2904
(`TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D`): `cells_le`,
one site of the coarsest level against the energy of its cone; `chainSteps_of_framed`,
`sum_cones_le`, `offOne_squareHol_double`, `quarter_mem_cone`, `level`, `squares`, `level_sq`,
`FramedAverage`, `cone`, `wide`, `cornerAt`; the two inequalities between the distance of two sites
and of their blocks.

## What it holds

1. THE SUM OF A FUNCTION OVER THE SITES OF A SQUARE: `discSum`, by halving (`discSum_nonneg`,
   `sum_along`); over all squares of the side `2 ^ k` it adds up to `4 ^ k` times the sum of the
   function (`sum_discSum`), and its squares to at most `16 ^ k` times the sum of the squares
   (`sum_discSum_sq_le`).
2. THE SQUARES AROUND A SMALL REGION DECAY WITH THEIR SIDE (`offOne_squareHol_le_discSum`,
   `level_sq_le`): if in the cone of `P` at one level the plaquettes of a set `S` of sites add up to
   at most `Λ` and the squares of those off `S` to at most `E`, then the mean square of the products
   round the squares of the side `2 ^ k`, in the unit of their area, is at most

       4 ‖1‖ Λ / 4 ^ k + E .

   A region of a fixed size is so forgotten after a number of steps, whatever stands in it.
3. THE CONES AGAINST THE IMAGES OF A POINT: for points `c j` that are the blocks of `c (j + 1)`
   (`corner_dist`, `cone_dist`): if `P` is at the distance `d` from `c j`, its cone at the level
   `j + k` keeps the distance `2 ^ k (d - 7) + 6` from `c (j + k)` and lies within `2 ^ k (d + 7)`.
4. ONE SITE, AND A SET OF SITES, WHOSE CONES MEET NO REPAIR: the drawn fields `W j`, the repaired
   fields `X j`, `W j` near the average of `X (j + 1)`. `Calm`: in the cone of the site, up to the
   level `j + t`, nothing is repaired and the noise of the steps is at most `n`. THE NOISE is the
   distance of `W j` from the average, beyond the square of the spread of the paths
   (`excess_sq_le`): the average of elements of the group is not in the group, and its distance from
   the group is of the second order in the plaquettes. Then the energy of
   the site (`cellEnergyAt`, `cellEnergyAt_nonneg`) is at most `C₁` times the energy of the repaired
   field `t` levels finer in the cone plus the sum of the squares of `n` in it (`calm_le`), and for
   a set of such sites the sum is at most `13 ^ 4 C₁` times the energy in all the cones plus the sum
   of the squares of `n` over all links of the levels between (`calm_sum_le`), `C₁ = 2 ^ 66 (1 +
   ‖1‖²)` free of `t`.

## From which hypotheses

A unitary representation of the group in a normed algebra, boxes with doubled sides, averages over
paths with one frame at every site whose paths are near the two links (`FramedAverage.Near`). The
fields are any fields; no measure enters.

## The names that this module holds

`discSum`; `discSum_nonneg`; `sum_along`; `sum_discSum`; `sum_discSum_sq_le`;
`offOne_squareHol_le_discSum`; `level_sq_le`; `corner_dist`; `cone_dist`; `excess_sq_le`; `Calm`;
`cellEnergyAt`; `cellEnergyAt_nonneg`; `calm_le`; `calm_sum_le`.

## The domain of the statement

Every number of levels, every chain of boxes with doubled sides, every site.

## The proof

(2) A product round a square is at most the sum of the plaquettes in it. Write it as `s ≤ a + b`,
`a` from `S` and `b` from the rest. With `s ≤ 2 ‖1‖` one has `s² ≤ 4 ‖1‖ a + b²`; the first is
summed as it is, the second by its squares. (3) The distance of two blocks is at most half of the
distance of the sites, up to one half, and at least half of it, up to one half. (4) The chain whose
coarsest field is `W j` and whose finer fields are the repaired ones is one of root 2904.

## The constants at the values the hypotheses force

For SU(2) with `‖1‖² = 2` the number `C₁` is about `2.2 * 10 ^ 20` and `13 ^ 4 C₁` about `6.3 * 10 ^
24`. AGAINST THE QUANTITY THEY ARE DIVIDED BY: they multiply the energy off the region and the
noise, which the statement they work towards asks to be below a fixed multiple of the square of the
threshold.

## The controls

`S` empty: the bound of root 2904 for the squares of every side. `S` the whole cone and the unit
field: both sides are zero. The forged claim leaves the region out and asks the energy off it alone:
it is false for a field that is rough in the region.

## The row

`level_le` of root 2904 pays the squares of every side by all plaquettes of the cone with the number
one; a small region with rough plaquettes then counts at every side. Here it counts with the factor
`4 ^ (-k)`.

## The field it works towards

Statement H of the recursion for the chance of a rough place of a level at every outside
(`ANSWERS_AND_ROUTE.md`, "Statement H from root 2904 and the repair"), which the one-step theorem
(root 2900) reads as `hσ`, for the second premise of the end theorem of SU(2) (root 2769).
-/

set_option autoImplicit false

namespace Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D

noncomputable section

/-! ## Section 1. The sum of a function over the sites of a square -/

section Disc

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **(1) `discSum`.** The sum of a function over the `2 ^ k` by `2 ^ k` sites of a square with the
    corner `y`, by halving. -/
def discSum (μ ν : Fin 4) (u : Site4D N → ℝ) : ℕ → Site4D N → ℝ
  | 0, y => u y
  | k + 1, y => discSum μ ν u k y + discSum μ ν u k (along y μ (2 ^ k)) +
      discSum μ ν u k (along y ν (2 ^ k)) +
        discSum μ ν u k (along (along y μ (2 ^ k)) ν (2 ^ k))

omit [∀ μ, NeZero (N μ)] in
theorem discSum_nonneg (μ ν : Fin 4) {u : Site4D N → ℝ} (hu : ∀ z, 0 ≤ u z) :
    ∀ (k : ℕ) (y : Site4D N), 0 ≤ discSum μ ν u k y
  | 0, y => hu y
  | k + 1, y => by
    change 0 ≤ discSum μ ν u k y + discSum μ ν u k (along y μ (2 ^ k)) +
      discSum μ ν u k (along y ν (2 ^ k)) +
        discSum μ ν u k (along (along y μ (2 ^ k)) ν (2 ^ k))
    have h := discSum_nonneg μ ν hu k
    exact add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (h _)

/-- A sum over all sites does not see a shift. -/
theorem sum_along (g : Site4D N → ℝ) (μ : Fin 4) (n : ℕ) :
    ∑ y, g (along y μ n) = ∑ y, g y :=
  (Finite.injective_iff_bijective.1 (along_injective (N := N) μ n)).sum_comp g

/-- **(1) `sum_discSum`.** Every site lies in `4 ^ k` squares. -/
theorem sum_discSum (μ ν : Fin 4) (u : Site4D N → ℝ) :
    ∀ k : ℕ, ∑ y, discSum μ ν u k y = 4 ^ k * ∑ z, u z
  | 0 => by
    rw [pow_zero, one_mul]
    rfl
  | k + 1 => by
    have h := sum_discSum μ ν u k
    have h1 := sum_along (discSum μ ν u k) μ (2 ^ k)
    have h2 := sum_along (discSum μ ν u k) ν (2 ^ k)
    have h3 := sum_along (fun y ↦ discSum μ ν u k (along y ν (2 ^ k))) μ (2 ^ k)
    change ∑ y, (discSum μ ν u k y + discSum μ ν u k (along y μ (2 ^ k)) +
      discSum μ ν u k (along y ν (2 ^ k)) +
        discSum μ ν u k (along (along y μ (2 ^ k)) ν (2 ^ k))) = _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h3, h2, h,
      pow_succ]
    ring

/-- **(1) `sum_discSum_sq_le`.** The sum of the squares grows by at most `16` in a doubling. -/
theorem sum_discSum_sq_le (μ ν : Fin 4) (u : Site4D N → ℝ) :
    ∀ k : ℕ, ∑ y, discSum μ ν u k y ^ 2 ≤ 16 ^ k * ∑ z, u z ^ 2
  | 0 => by
    rw [pow_zero, one_mul]
    exact le_rfl
  | k + 1 => by
    have h := sum_discSum_sq_le μ ν u k
    have h1 := sum_along (fun y ↦ discSum μ ν u k y ^ 2) μ (2 ^ k)
    have h2 := sum_along (fun y ↦ discSum μ ν u k y ^ 2) ν (2 ^ k)
    have h3 := sum_along (fun y ↦ discSum μ ν u k (along y ν (2 ^ k)) ^ 2) μ (2 ^ k)
    have a : ∀ y : Site4D N, discSum μ ν u (k + 1) y ^ 2 ≤
        4 * (discSum μ ν u k y ^ 2 + discSum μ ν u k (along y μ (2 ^ k)) ^ 2 +
          discSum μ ν u k (along y ν (2 ^ k)) ^ 2 +
            discSum μ ν u k (along (along y μ (2 ^ k)) ν (2 ^ k)) ^ 2) := fun y ↦
      four_sq_le _ _ _ _
    have b := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Site4D N))) ↦ a y
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, h1, h3, h2] at b
    rw [pow_succ]
    linarith

end Disc

/-! ## Section 2. The squares of a field whose plaquettes are small off a small region -/

section Squares

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [NormedRing M] [StarRing M] [NormedStarGroup M] {ρ : G →* M}

/-- A square of a cone is at most the sum of any majorant of the plaquettes of the cone over its
    sites. -/
theorem offOne_squareHol_le_discSum (hρ : UnitaryHom ρ) (W : (j : ℕ) → Link4D (N j) → G)
    (P : Site4D (N 0)) (j : ℕ) (μ ν : Fin 4) {u : Site4D (N j) → ℝ}
    (hu : ∀ z ∈ cone N P j 0, cell ρ (W j) z μ ν ≤ u z) :
    ∀ (k : ℕ), ∀ y ∈ cone N P j k,
      offOne ρ (squareHol (W j) y μ ν (2 ^ k)) ≤ discSum μ ν u k y
  | 0, y, hy => by
    rw [pow_zero]
    exact hu y hy
  | k + 1, y, hy => by
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [e]
    have h := offOne_squareHol_double hρ (W j) y μ ν (2 ^ k)
    have q1 := quarter_mem_cone hy μ ν
    have q2 := quarter_mem_cone hy ν μ
    have h1 := offOne_squareHol_le_discSum hρ W P j μ ν hu k y q1.1
    have h2 := offOne_squareHol_le_discSum hρ W P j μ ν hu k _ q1.2.1
    have h3 := offOne_squareHol_le_discSum hρ W P j μ ν hu k _ q2.2.1
    have h4 := offOne_squareHol_le_discSum hρ W P j μ ν hu k _ q1.2.2
    change _ ≤ discSum μ ν u k y + discSum μ ν u k (along y μ (2 ^ k)) +
      discSum μ ν u k (along y ν (2 ^ k)) +
        discSum μ ν u k (along (along y μ (2 ^ k)) ν (2 ^ k))
    linarith

/-- **(2) `level_sq_le`.** THE SQUARES AROUND A SMALL REGION DECAY WITH THEIR SIDE. In the cone of
    `P` at one level let the plaquettes of a set `S` of sites add up to at most `Λ`, and the squares
    of those off `S` to at most `E`. Then the mean square of the products round the squares of the
    side `2 ^ k`, in the unit of their area, is at most `4 ‖1‖ Λ / 4 ^ k + E`. -/
theorem level_sq_le (hρ : UnitaryHom ρ) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0))
    (j k : ℕ) (μ ν : Fin 4) {S : Finset (Site4D (N j))} {Λ E : ℝ}
    (hS : ∑ z ∈ S, cell ρ (W j) z μ ν ≤ Λ)
    (hE : ∑ z ∈ (cone N P j 0).filter (fun z ↦ z ∉ S), cell ρ (W j) z μ ν ^ 2 ≤ E) :
    level N ρ W P j k μ ν ^ 2 ≤ 4 * ‖(1 : M)‖ * Λ * (1 / 4) ^ k + E := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Site4D (N j) → ℝ,
      a = fun z ↦ if z ∈ S then cell ρ (W j) z μ ν else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Site4D (N j) → ℝ,
      b = fun z ↦ if z ∈ (cone N P j 0).filter (fun z ↦ z ∉ S) then cell ρ (W j) z μ ν
        else 0 := ⟨_, rfl⟩
  have ha0 : ∀ z, 0 ≤ a z := fun z ↦ by
    rw [ha]
    dsimp only
    split_ifs
    · exact cell_nonneg _ _ _ _ _
    · exact le_rfl
  have hb0 : ∀ z, 0 ≤ b z := fun z ↦ by
    rw [hb]
    dsimp only
    split_ifs
    · exact cell_nonneg _ _ _ _ _
    · exact le_rfl
  have hu : ∀ z ∈ cone N P j 0, cell ρ (W j) z μ ν ≤ a z + b z := fun z hz ↦ by
    by_cases h : z ∈ S
    · have k1 : a z = cell ρ (W j) z μ ν := by
        rw [ha]
        exact ite_eq_left h
      have k2 := hb0 z
      linarith
    · have k1 : b z = cell ρ (W j) z μ ν := by
        rw [hb]
        exact ite_eq_left (Finset.mem_filter.2 ⟨hz, h⟩)
      have k2 := ha0 z
      linarith
  have hadd : ∀ (k : ℕ) (y : Site4D (N j)),
      discSum μ ν (fun z ↦ a z + b z) k y = discSum μ ν a k y + discSum μ ν b k y := by
    intro k
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro y
      change discSum μ ν (fun z ↦ a z + b z) k y +
        discSum μ ν (fun z ↦ a z + b z) k (along y μ (2 ^ k)) +
          discSum μ ν (fun z ↦ a z + b z) k (along y ν (2 ^ k)) +
            discSum μ ν (fun z ↦ a z + b z) k (along (along y μ (2 ^ k)) ν (2 ^ k)) =
        (discSum μ ν a k y + discSum μ ν a k (along y μ (2 ^ k)) +
          discSum μ ν a k (along y ν (2 ^ k)) +
            discSum μ ν a k (along (along y μ (2 ^ k)) ν (2 ^ k))) +
        (discSum μ ν b k y + discSum μ ν b k (along y μ (2 ^ k)) +
          discSum μ ν b k (along y ν (2 ^ k)) +
            discSum μ ν b k (along (along y μ (2 ^ k)) ν (2 ^ k)))
      rw [ih, ih, ih, ih]
      ring
  have hone := norm_nonneg (1 : M)
  have h1 : ∀ y ∈ cone N P j k, offOne ρ (squareHol (W j) y μ ν (2 ^ k)) ^ 2 ≤
      4 * ‖(1 : M)‖ * discSum μ ν a k y + discSum μ ν b k y ^ 2 := fun y hy ↦ by
    have k1 := offOne_squareHol_le_discSum hρ W P j μ ν hu k y hy
    rw [hadd] at k1
    have k2 := offOne_le hρ (squareHol (W j) y μ ν (2 ^ k))
    have k3 := offOne_nonneg ρ (squareHol (W j) y μ ν (2 ^ k))
    have k4 := discSum_nonneg μ ν ha0 k y
    have k5 := mul_le_mul_of_nonneg_left k1 k3
    have k6 := mul_le_mul_of_nonneg_right k2 k4
    nlinarith [sq_nonneg (offOne ρ (squareHol (W j) y μ ν (2 ^ k)) - discSum μ ν b k y)]
  have h2 : squares N ρ W P j k μ ν ≤
      4 * ‖(1 : M)‖ * (4 ^ k * ∑ z, a z) + 16 ^ k * ∑ z, b z ^ 2 := by
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦
      add_nonneg (mul_nonneg (mul_nonneg zero_le_four hone) (discSum_nonneg μ ν ha0 k y))
        (sq_nonneg _)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_discSum]
    have k := sum_discSum_sq_le μ ν b k
    linarith
  have h3 : ∑ z, a z ≤ Λ := by
    refine le_trans (le_of_eq ?_) hS
    simp only [ha]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h4 : ∑ z, b z ^ 2 ≤ E := by
    refine le_trans (le_of_eq ?_) hE
    have e : ∀ z, b z ^ 2 = if z ∈ (cone N P j 0).filter (fun z ↦ z ∉ S) then
        cell ρ (W j) z μ ν ^ 2 else 0 := fun z ↦ by
      rw [hb]
      dsimp only
      split_ifs
      · rfl
      · exact zero_pow two_ne_zero
    simp only [e]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [level_sq]
  have p1 : (0 : ℝ) ≤ (1 / 16) ^ k := by positivity
  have p2 : (1 / 16 : ℝ) ^ k * 4 ^ k = (1 / 4) ^ k := by
    rw [← mul_pow]
    norm_num
  have p3 : (1 / 16 : ℝ) ^ k * 16 ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have p4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have p5 : (0 : ℝ) ≤ 16 ^ k := by positivity
  have h5 : squares N ρ W P j k μ ν ≤ 4 * ‖(1 : M)‖ * (4 ^ k * Λ) + 16 ^ k * E := by
    have q1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 p4)
      (mul_nonneg zero_le_four hone)
    have q2 := mul_le_mul_of_nonneg_left h4 p5
    linarith
  refine (mul_le_mul_of_nonneg_left h5 p1).trans (le_of_eq ?_)
  calc (1 / 16 : ℝ) ^ k * (4 * ‖(1 : M)‖ * (4 ^ k * Λ) + 16 ^ k * E)
      = 4 * ‖(1 : M)‖ * Λ * ((1 / 16) ^ k * 4 ^ k) + (1 / 16) ^ k * 16 ^ k * E := by ring
    _ = 4 * ‖(1 : M)‖ * Λ * (1 / 4) ^ k + E := by rw [p2, p3, one_mul]

end Squares

/-! ## Section 3. The cones against the images of a point -/

section Geometry

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

/-- **(3) `corner_dist`.** A site of the level `j` and a point `c j`, the image of points of the
    finer levels: in `k` levels their distance is multiplied by `2 ^ k` up to `2 ^ k`. -/
theorem corner_dist (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {c : (j : ℕ) → Site4D (N j)}
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j) (j : ℕ) (P : Site4D (N j)) :
    ∀ k : ℕ, siteInfDist (cornerAt (fun k ↦ N (j + k)) P k) (c (j + k)) + 1 ≤
        2 ^ k * (siteInfDist P (c j) + 1) ∧
      2 ^ k * siteInfDist P (c j) + 1 ≤
        siteInfDist (cornerAt (fun k ↦ N (j + k)) P k) (c (j + k)) + 2 ^ k := by
  intro k
  induction k with
  | zero =>
    change siteInfDist P (c j) + 1 ≤ 2 ^ 0 * (siteInfDist P (c j) + 1) ∧
      2 ^ 0 * siteInfDist P (c j) + 1 ≤ siteInfDist P (c j) + 2 ^ 0
    rw [pow_zero, one_mul, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have k1 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN (j + k))
      (dblSite4D (Nf := N (j + k + 1)) (cornerAt (fun k ↦ N (j + k)) P k)) (c (j + k + 1))
    have k2 := siteInfDist_fineBlock4D_le_half_add_one (hN (j + k))
      (dblSite4D (Nf := N (j + k + 1)) (cornerAt (fun k ↦ N (j + k)) P k)) (c (j + k + 1))
    rw [fineBlock4D_dblSite4D, hc (j + k)] at k1 k2
    change siteInfDist (dblSite4D (Nf := N (j + k + 1)) (cornerAt (fun k ↦ N (j + k)) P k))
        (c (j + k + 1)) + 1 ≤ 2 ^ (k + 1) * (siteInfDist P (c j) + 1) ∧
      2 ^ (k + 1) * siteInfDist P (c j) + 1 ≤
        siteInfDist (dblSite4D (Nf := N (j + k + 1)) (cornerAt (fun k ↦ N (j + k)) P k))
          (c (j + k + 1)) + 2 ^ (k + 1)
    have e1 : 2 ^ (k + 1) * (siteInfDist P (c j) + 1) =
        2 * (2 ^ k * (siteInfDist P (c j) + 1)) := by ring
    have e2 : 2 ^ (k + 1) * siteInfDist P (c j) = 2 * (2 ^ k * siteInfDist P (c j)) := by ring
    rw [e1, e2, pow_succ]
    omega

/-- **(3) `cone_dist`.** A site of the cone of `P` stays at the distance `2 ^ k (d - 7)` from the
    point `c (j + k)`, and within `2 ^ k (d + 7)` of it, `d` the distance of `P` from `c j`. -/
theorem cone_dist (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {c : (j : ℕ) → Site4D (N j)}
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j) (j : ℕ) (P : Site4D (N j)) (k : ℕ)
    {y : Site4D (N (j + k))}
    (hy : siteInfDist y (cornerAt (fun k ↦ N (j + k)) P k) + 5 ≤ 6 * 2 ^ k) :
    siteInfDist y (c (j + k)) + 6 ≤ 2 ^ k * (siteInfDist P (c j) + 7) ∧
      2 ^ k * siteInfDist P (c j) + 6 ≤ siteInfDist y (c (j + k)) + 7 * 2 ^ k := by
  obtain ⟨h1, h2⟩ := corner_dist hN hc j P k
  have t1 := siteInfDist_triangle y (cornerAt (fun k ↦ N (j + k)) P k) (c (j + k))
  have t2 := siteInfDist_triangle (cornerAt (fun k ↦ N (j + k)) P k) y (c (j + k))
  rw [siteInfDist_symm (cornerAt (fun k ↦ N (j + k)) P k) y] at t2
  have e1 : 2 ^ k * (siteInfDist P (c j) + 7) = 2 ^ k * (siteInfDist P (c j) + 1) + 6 * 2 ^ k := by
    ring
  rw [e1]
  constructor
  · omega
  · omega

end Geometry

/-! ## Section 4. One site, and a set of sites, whose cones meet no repair -/

/-- A number that is at most `n + s` is beyond `s` by a number whose square is at most `n ^ 2`. -/
theorem excess_sq_le {x s n : ℝ} (h : x ≤ n + s) : max 0 (x - s) ^ 2 ≤ n ^ 2 := by
  rcases le_total (x - s) 0 with h0 | h0
  · rw [max_eq_left h0, zero_pow two_ne_zero]
    exact sq_nonneg n
  · rw [max_eq_right h0]
    exact pow_le_pow_left₀ h0 (by linarith) 2

section Calm

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)] {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M] [StarModule ℝ M]
  {ρ : G →* M}

/-- **(4) `Calm`.** THE CONE OF A SITE MEETS NO REPAIR UP TO THE LEVEL `j + t`, and the noise of the
    steps is at most `n` in it, beyond the square of the spread of the paths: the average itself is
    not in the group, and its distance from the group is of the second order in the plaquettes. `W`
    are the drawn fields, `X` the repaired ones; the field `W i` is drawn near the average of
    `X (i + 1)`. -/
def Calm (A : (j : ℕ) → FramedAverage G (N j) (N (j + 1))) (ρ : G →* M)
    (W X : (j : ℕ) → Link4D (N j) → G) (n : (j : ℕ) → Link4D (N j) → ℝ) (j t : ℕ)
    (P : Site4D (N j)) : Prop :=
  ∀ k < t, ∀ e : Link4D (N (j + k)),
    siteInfDist e.1 (cornerAt (fun k ↦ N (j + k)) P k) + 5 ≤ 6 * 2 ^ k →
      (k ≠ 0 → X (j + k) e = W (j + k) e) ∧
        ‖ρ (W (j + k) e) - (A (j + k)).mean ρ (X (j + k + 1)) e‖ ≤
          n (j + k) e + spread ρ (X (j + k + 1)) e ^ 2

/-- The sum of the squares of the plaquettes at a site, over the ordered pairs of axes. -/
def cellEnergyAt {N₀ : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D N₀ → G) (z : Site4D N₀) : ℝ :=
  ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ U z κ κ' ^ 2

omit [TopologicalSpace G] [NormedAlgebra ℝ M] [StarRing M] [NormedStarGroup M]
  [StarModule ℝ M] in
theorem cellEnergyAt_nonneg {N₀ : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D N₀ → G) (z : Site4D N₀) :
    0 ≤ cellEnergyAt ρ U z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **(4) `calm_le`.** ONE SITE WHOSE CONE MEETS NO REPAIR: its plaquettes are paid by the repaired
    field `t` levels finer in the cone, and by the noise of the steps in it. -/
theorem calm_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {A : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hA : ∀ j, (A j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ} {j t : ℕ} (ht : t ≠ 0)
    {P : Site4D (N j)} (h : Calm A ρ W X n j t P) :
    cellEnergyAt ρ (W j) P ≤ 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) *
      (∑ z ∈ cone (fun k ↦ N (j + k)) P t 0, cellEnergyAt ρ (X (j + t)) z +
        ∑ k ∈ Finset.range t, linkSum (wide (fun k ↦ N (j + k)) P k)
          fun e ↦ n (j + k) e ^ 2) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : (k : ℕ) → Link4D (N (j + k)) → G,
      Z = fun k ↦ if k = 0 then W (j + k) else X (j + k) := ⟨_, rfl⟩
  have Z0 : Z 0 = W j := by
    rw [hZ]
    rfl
  have Zs : ∀ k, k ≠ 0 → Z k = X (j + k) := fun k hk ↦ by
    rw [hZ]
    exact ite_eq_right hk
  have hN' : ∀ k μ, N (j + (k + 1)) μ = 2 * N (j + k) μ := fun k ↦ hN (j + k)
  have hs : ChainSteps (N := fun k ↦ N (j + k)) ρ Z
      (fun k e ↦ max 0 (‖ρ (Z k e) - (A (j + k)).mean ρ (Z (k + 1)) e‖ -
        spread ρ (Z (k + 1)) e ^ 2)) (fun k ↦ spread ρ (Z (k + 1))) t :=
    chainSteps_of_framed (N := fun k ↦ N (j + k)) hN' hρ (fun k ↦ A (j + k))
      (fun k ↦ hA (j + k)) fun _ _ _ ↦ sub_le_iff_le_add.1 (le_max_right _ _)
  have h1 := cells_le (N := fun k ↦ N (j + k)) hN' hρ hs P
  have e1 : ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (Z 0) P κ κ' ^ 2 = cellEnergyAt ρ (W j) P := by
    rw [Z0]
    rfl
  have e2 : plaqs (fun k ↦ N (j + k)) ρ Z P t =
      ∑ z ∈ cone (fun k ↦ N (j + k)) P t 0, cellEnergyAt ρ (X (j + t)) z := by
    unfold plaqs
    rw [Zs t ht]
    rfl
  have h2 : ∀ k ∈ Finset.range t, noise (fun k ↦ N (j + k))
      (fun k e ↦ max 0 (‖ρ (Z k e) - (A (j + k)).mean ρ (Z (k + 1)) e‖ -
        spread ρ (Z (k + 1)) e ^ 2)) P k ≤
        linkSum (wide (fun k ↦ N (j + k)) P k) fun e ↦ n (j + k) e ^ 2 := fun k hk ↦ by
    unfold noise linkSum
    refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun κ _ ↦ ?_
    have hw := (Finset.mem_filter.1 hx).2
    obtain ⟨q1, q2⟩ := h k (Finset.mem_range.1 hk) (x, κ) hw
    change max 0 (‖ρ (Z k (x, κ)) - (A (j + k)).mean ρ (Z (k + 1)) (x, κ)‖ -
      spread ρ (Z (k + 1)) (x, κ) ^ 2) ^ 2 ≤ n (j + k) (x, κ) ^ 2
    have q3 : Z k (x, κ) = W (j + k) (x, κ) := by
      by_cases k0 : k = 0
      · subst k0
        rw [Z0]
        rfl
      · rw [Zs k k0]
        exact q1 k0
    rw [q3, Zs (k + 1) (Nat.succ_ne_zero k)]
    exact excess_sq_le q2
  have hc : (0 : ℝ) ≤ 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) := by positivity
  refine (e1.symm.le.trans h1).trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact add_le_add e2.le (Finset.sum_le_sum h2)

/-- **(4) `calm_sum_le`.** A SET OF SITES WHOSE CONES MEET NO REPAIR: the sum of their energies is
    at most `13 ^ 4` times the number of one site times the energy of the repaired field `t` levels
    finer in all the cones, plus the noise of all links of the levels between. -/
theorem calm_sum_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {A : (j : ℕ) → FramedAverage G (N j) (N (j + 1))} (hA : ∀ j, (A j).Near ρ)
    {W X : (j : ℕ) → Link4D (N j) → G} {n : (j : ℕ) → Link4D (N j) → ℝ} {j t : ℕ} (ht : t ≠ 0)
    {S : Finset (Site4D (N j))} (h : ∀ P ∈ S, Calm A ρ W X n j t P)
    {S' : Finset (Site4D (N (j + t)))}
    (hS : ∀ P ∈ S, ∀ z ∈ cone (fun k ↦ N (j + k)) P t 0, z ∈ S') :
    ∑ P ∈ S, cellEnergyAt ρ (W j) P ≤ 13 ^ 4 * (2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2)) *
      (∑ z ∈ S', cellEnergyAt ρ (X (j + t)) z +
        ∑ k ∈ Finset.range t, ∑ e : Link4D (N (j + k)), n (j + k) e ^ 2) := by
  classical
  have hN' : ∀ k μ, N (j + (k + 1)) μ = 2 * N (j + k) μ := fun k ↦ hN (j + k)
  have hc : (0 : ℝ) ≤ 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) := by positivity
  have h1 := Finset.sum_le_sum fun P (hP : P ∈ S) ↦ calm_le hN hρ hA ht (h P hP)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (t := Finset.range t)] at h1
  obtain ⟨E, hE⟩ : ∃ E : Site4D (N (j + t)) → ℝ, E = cellEnergyAt ρ (X (j + t)) := ⟨_, rfl⟩
  have hE0 : ∀ z, 0 ≤ E z := fun z ↦ by
    rw [hE]
    exact cellEnergyAt_nonneg _ _ _
  rw [← hE] at h1 ⊢
  have hcut : ∀ z, 0 ≤ if z ∈ S' then E z else 0 := fun z ↦ by
    split_ifs
    · exact hE0 z
    · exact le_rfl
  have h2 : ∑ P ∈ S, ∑ z ∈ cone (fun k ↦ N (j + k)) P t 0, E z ≤ 13 ^ 4 * ∑ z ∈ S', E z := by
    have k1 : ∑ P, ∑ z ∈ (if P ∈ S then cone (fun k ↦ N (j + k)) P t 0 else ∅),
        (if z ∈ S' then E z else 0) ≤ 13 ^ 4 * ∑ z, if z ∈ S' then E z else 0 :=
      sum_cones_le (N := fun k ↦ N (j + k)) hN' t
        (X := fun P ↦ if P ∈ S then cone (fun k ↦ N (j + k)) P t 0 else ∅)
        (fun P z hz ↦ by
          by_cases hP : P ∈ S
          · rw [ite_eq_left hP] at hz
            have k := (Finset.mem_filter.1 hz).2
            rw [pow_zero] at k
            omega
          · rw [ite_eq_right hP] at hz
            exact absurd hz (Finset.notMem_empty z)) hcut
    have k2 : ∑ z, (if z ∈ S' then E z else 0) = ∑ z ∈ S', E z := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [k2] at k1
    refine le_trans ?_ k1
    refine (Finset.sum_le_sum (g := fun P ↦ ∑ z ∈ (if P ∈ S then
      cone (fun k ↦ N (j + k)) P t 0 else ∅), if z ∈ S' then E z else 0) fun P hP ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ ↦
          Finset.sum_nonneg fun z _ ↦ hcut z)
    change _ ≤ ∑ z ∈ (if P ∈ S then cone (fun k ↦ N (j + k)) P t 0 else ∅),
      if z ∈ S' then E z else 0
    rw [ite_eq_left hP]
    exact Finset.sum_le_sum fun z hz ↦ (ite_eq_left (hS P hP z hz)).symm.le
  have h3 : ∀ k ∈ Finset.range t, ∑ P ∈ S, linkSum (wide (fun k ↦ N (j + k)) P k)
      (fun e ↦ n (j + k) e ^ 2) ≤ 13 ^ 4 * ∑ e : Link4D (N (j + k)), n (j + k) e ^ 2 :=
    fun k _ ↦ by
      have k1 := sum_cones_le (N := fun k ↦ N (j + k)) hN' k
        (X := fun P ↦ wide (fun k ↦ N (j + k)) P k)
        (g := fun z ↦ ∑ κ : Fin 4, n (j + k) (z, κ) ^ 2)
        (fun P z hz ↦ by
          have k := (Finset.mem_filter.1 hz).2
          omega)
        fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Fintype.sum_prod_type]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun P _ _ ↦ linkSum_nonneg _ fun _ ↦ sq_nonneg _) k1
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum] at h4
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h4) hc).trans (le_of_eq ?_))
  ring

end Calm

end

end Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D
