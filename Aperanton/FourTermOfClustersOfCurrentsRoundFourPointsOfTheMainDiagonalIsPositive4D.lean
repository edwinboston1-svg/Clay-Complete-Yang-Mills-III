/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThreeCyclesOfFourCubesOnTheMainDiagonalArePositiveForEveryWeightOfThePlanes4D

/-!
# The four-term of clusters of currents round four points of the main diagonal is positive

Namespace `Aperanton.FourTermOfClustersOfCurrentsRoundFourPointsOfTheMainDiagonalIsPositive4D`.

## What it binds

The basis of the six planes at the main diagonal, the entries of the lattice projection in it and
their window at four scaled places (`dv`, `lam`, `rotEntry`, `lineNum`, `exists_line_window`,
`diagHeight`, `sum_rows_four_ge`, `cycleSum`, the module
ThreeCyclesOfFourCubesOnTheMainDiagonalArePositiveForEveryWeightOfThePlanes4D); the three cycles
through four indices (`threeCycles`, the module
MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D) and their change
(`abs_threeCycles_sub_le`, the module
LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D).

## What it holds

1. CURRENTS READ THROUGH THEIR ROWS (`rowPair`, `RowForm`, `RowForm.sum_mul`,
   `RowForm.sum_rowPair`, `RowForm.sum_self`): every current has a row of coordinates, the number
   of two currents is the product of their rows with weights, and a cluster of currents with
   weights `α` has the matrix `∑ i, α i v_i v_iᵀ`. The sum over a cluster between two currents
   multiplies the weights and the matrix; so EACH OF THE THREE CYCLES THROUGH FOUR CLUSTERS IS THE
   SUM OVER THE ROWS OF THE PRODUCTS OF THE FOUR MATRICES with the fourth power of the weights
   (`sum_cycle_one`, `sum_cycle_two`, `sum_cycle_three`, `clusterCycles`, `sum_clusterCycles`).
2. THE CHANGE OF THE TERMS (`abs_pair_mem_sub_le`, `abs_four_mem_sub_le`), for numbers between
   different clusters near such products, and the pair from above by the two masses at any
   positions (`pair_le_of_numbers`).
3. THE FLOOR (`RowCluster`, `rowEntry`, `abs_rowEntry_sub_le`, `exists_cluster_floor`): for four
   different integers `t a` and two bounds `C`, `V` there are positive numbers `c₄`, `c₂`, `ε₀`
   and an `N₀` such that for every `N ≥ N₀`, for ALL FINITE CLUSTERS OF CURRENTS whose matrices
   are `w a` times one diagonal matrix `μ` on the six planes, of either sign, with masses at most
   `C w a s`, `s² = ∑ μ²`, and all numbers within `ε₀ / N⁴` of the entries of the lattice
   projection between their rows, the four-term is at least `c₄ w₀ w₁ w₂ w₃ s⁴ / N¹⁶` and every
   pair at most `c₂ w_a w_b s² / N⁸`.

## From which hypotheses

Four different integers, a finite nonempty set of colours, finite clusters of currents with the
matrix `w a μ`, the mass `C w a s` and rows of a size at most `V`, numbers near the entries
between different clusters. Nothing is asked of the numbers inside one cluster; the currents of a
cluster may lie at any places as long as their numbers with the other clusters are within the
window.

## The constants at the values the hypotheses force

With `q` colours, `w = (16 π²)⁻²` and `S` the three cycles of the four places: `c₄` is `(4 / 3) S
q w²`, the constant of four single sites; the window `ε₀` is a quarter of the smaller of `1` and
`c₄ / (C⁴ 192 (V² + 1)³ + 1)`, and `c₂ = 2 C² (V² + 1)² + 1`. AGAINST WHAT IT CARRIES: `C` is the
ratio of the mass of an observable's quadratic part to its two marginal numbers, a number of the
class of a level, chosen before `N`; a current at the distance `D` from its centre changes the
numbers by the order `D / N` of their size, so the window takes clusters of the radius `ε₀ N` over
a number.

## The controls

One current for each row at the centre, with the weights `μ`: the statement of the module above
for single sites. `μ = 0`: the mass is zero, all weights vanish, and both sides are zero. Two
currents with the same row and the weights `1` and `-1`: the matrix is zero while the mass is not,
so the mass is a hypothesis of its own; there `s = 0` excludes them.

## The row

The module above has one site for each of the four cubes. Root 2416 has four cubes of the action
on a lattice axis, twenty-four faces for each cube, by an enumeration of the faces; here the
currents of a cluster are any, and they enter through their matrix alone.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718): the
quadratic part of an observable of a level is a form in the curls round its block, with a
zero-momentum matrix that the permutations of the axes make diagonal in the basis of the diagonal,
with its two marginal numbers; the numbers between two blocks are the entries of the inverse of
the form of a chain. The upper bound of the pair in the same letters turns the law of the
two-point function (`TwoPointAxisLaw`, the same root) into a lower bound of the size `s`, and the
four-term into a number times the square of the pair.

## The names it supplies

`rowPair`; `rowPair_comm`; `abs_rowPair_le`; `RowForm`; `RowForm.sum_mul`; `RowForm.sum_rowPair`;
`RowForm.sum_self`; `sum_cycle_one`; `sum_cycle_two`; `sum_cycle_three`; `clusterCycles`;
`sum_clusterCycles`; `abs_pair_mem_sub_le`; `abs_four_mem_sub_le`; `pair_le_of_numbers`;
`RowCluster`; `rowEntry`; `abs_rowEntry_sub_le`; `exists_cluster_floor`.

## The domain of the statement

Every four different integers, every finite nonempty set of colours, all finite clusters, all real
weights of the six planes, every `N ≥ N₀`.
-/

set_option autoImplicit false

namespace Aperanton.FourTermOfClustersOfCurrentsRoundFourPointsOfTheMainDiagonalIsPositive4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.MomentsAndCumulantsOfAWeightWithALinearEquationOfMotionUpToErrors4D (threeCycles)
open Aperanton.LawOfThePairAndTheFourFromDerivativesAtANearlyCriticalPointAndItsModel4D
  (abs_threeCycles_sub_le)
open Aperanton.ThreeCyclesOfFourCubesOnTheMainDiagonalArePositiveForEveryWeightOfThePlanes4D
open scoped Real

noncomputable section

/-! ## Section 1. Currents read through their rows -/

section Rows

variable {I Θ : Type*} [Fintype Θ]

/-- **(1) `rowPair`.** The product of the rows of two currents with the weights `c`. -/
def rowPair (c : Θ → ℝ) (v : I → Θ → ℝ) (i j : I) : ℝ := ∑ θ, c θ * (v i θ * v j θ)

theorem rowPair_comm (c : Θ → ℝ) (v : I → Θ → ℝ) (i j : I) : rowPair c v i j = rowPair c v j i :=
  Finset.sum_congr rfl fun θ _ ↦ by rw [mul_comm (v i θ)]

theorem abs_rowPair_le {c : Θ → ℝ} {v : I → Θ → ℝ} {K V : ℝ} (hK : 0 ≤ K) (hc : ∀ θ, |c θ| ≤ K)
    {i j : I} (hi : ∑ θ, |v i θ| ≤ V) (hj : ∑ θ, |v j θ| ≤ V) :
    |rowPair c v i j| ≤ K * (V * V) := by
  have hV : 0 ≤ V := (Finset.sum_nonneg fun θ _ ↦ abs_nonneg (v i θ)).trans hi
  have h1 : ∀ θ, |v j θ| ≤ V := fun θ ↦
    (Finset.single_le_sum (f := fun θ ↦ |v j θ|) (fun θ _ ↦ abs_nonneg _)
      (Finset.mem_univ θ)).trans hj
  calc |rowPair c v i j| ≤ ∑ θ, |c θ * (v i θ * v j θ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ θ, K * (|v i θ| * V) := Finset.sum_le_sum fun θ _ ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hc θ) (mul_le_mul_of_nonneg_left (h1 θ) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
    _ = K * ((∑ θ, |v i θ|) * V) := by rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ K * (V * V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hV) hK

variable [DecidableEq Θ]

/-- **(1) `RowForm`.** THE MATRIX OF A CLUSTER: the weighted sum over the currents of a cluster of
    the products of two coordinates of their rows is the diagonal matrix `m`. -/
def RowForm (u : Finset I) (α : I → ℝ) (v : I → Θ → ℝ) (m : Θ → ℝ) : Prop :=
  ∀ θ φ, ∑ i ∈ u, α i * (v i θ * v i φ) = if θ = φ then m θ else 0

variable {u u₀ u₁ u₂ u₃ : Finset I} {α α₀ α₁ α₂ α₃ : I → ℝ} {v : I → Θ → ℝ}
  {m m₀ m₁ m₂ m₃ : Θ → ℝ}

theorem RowForm.sum_mul (h : RowForm u α v m) (p q : Θ → ℝ) :
    ∑ i ∈ u, α i * ((∑ θ, p θ * v i θ) * ∑ φ, q φ * v i φ) = ∑ θ, m θ * (p θ * q θ) := by
  have e : ∑ i ∈ u, α i * ((∑ θ, p θ * v i θ) * ∑ φ, q φ * v i φ) =
      ∑ i ∈ u, ∑ θ, ∑ φ, p θ * q φ * (α i * (v i θ * v i φ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ _ ↦ by ring
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.sum_comm]
  have e2 : ∀ φ, ∑ i ∈ u, p θ * q φ * (α i * (v i θ * v i φ)) =
      if θ = φ then p θ * q φ * m θ else 0 := fun φ ↦ by
    rw [← Finset.mul_sum, h θ φ, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl fun φ _ ↦ e2 φ, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ θ)]
  ring

/-- **(1) `RowForm.sum_rowPair`.** The sum over a cluster between two currents: the weights of the
    two products and the matrix of the cluster multiply. -/
theorem RowForm.sum_rowPair (h : RowForm u α v m) (c d : Θ → ℝ) (i k : I) :
    ∑ j ∈ u, α j * (rowPair c v i j * rowPair d v j k) =
      rowPair (fun θ ↦ c θ * m θ * d θ) v i k := by
  have e : ∑ j ∈ u, α j * (rowPair c v i j * rowPair d v j k) =
      ∑ j ∈ u, α j * ((∑ θ, (c θ * v i θ) * v j θ) * ∑ φ, (d φ * v k φ) * v j φ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e1 : rowPair c v i j = ∑ θ, (c θ * v i θ) * v j θ :=
      Finset.sum_congr rfl fun θ _ ↦ by ring
    have e2 : rowPair d v j k = ∑ φ, (d φ * v k φ) * v j φ :=
      Finset.sum_congr rfl fun φ _ ↦ by ring
    rw [e1, e2]
  rw [e, h.sum_mul]
  exact Finset.sum_congr rfl fun θ _ ↦ by ring

theorem RowForm.sum_self (h : RowForm u α v m) (c : Θ → ℝ) :
    ∑ i ∈ u, α i * rowPair c v i i = ∑ θ, c θ * m θ := by
  have e : ∑ i ∈ u, α i * rowPair c v i i = ∑ i ∈ u, ∑ θ, c θ * (α i * (v i θ * v i θ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold rowPair
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ ↦ by ring
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.mul_sum, h θ θ, ite_eq_left rfl]

/-- The first cycle through four clusters. -/
theorem sum_cycle_one (h₀ : RowForm u₀ α₀ v m₀) (h₁ : RowForm u₁ α₁ v m₁)
    (h₂ : RowForm u₂ α₂ v m₂) (h₃ : RowForm u₃ α₃ v m₃) (c : Θ → ℝ) :
    ∑ i ∈ u₀, α₀ i * ∑ j ∈ u₁, α₁ j * ∑ k ∈ u₂, α₂ k * ∑ l ∈ u₃, α₃ l *
        (rowPair c v i j * rowPair c v j k * rowPair c v k l * rowPair c v i l) =
      ∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ) := by
  have s3 : ∀ i j k, ∑ l ∈ u₃, α₃ l *
      (rowPair c v i j * rowPair c v j k * rowPair c v k l * rowPair c v i l) =
        rowPair c v i j * (rowPair c v j k * rowPair (fun θ ↦ c θ * m₃ θ * c θ) v k i) :=
    fun i j k ↦ by
      rw [← h₃.sum_rowPair c c k i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [rowPair_comm c v l i]
      ring
  have s2 : ∀ i j, ∑ k ∈ u₂, α₂ k *
      (rowPair c v i j * (rowPair c v j k * rowPair (fun θ ↦ c θ * m₃ θ * c θ) v k i)) =
        rowPair c v i j * rowPair (fun θ ↦ c θ * m₂ θ * (c θ * m₃ θ * c θ)) v j i := fun i j ↦ by
    rw [← h₂.sum_rowPair c (fun θ ↦ c θ * m₃ θ * c θ) j i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [s3, s2]
  simp only [h₁.sum_rowPair]
  rw [h₀.sum_self]
  exact Finset.sum_congr rfl fun θ _ ↦ by ring

/-- The second cycle through four clusters. -/
theorem sum_cycle_two (h₀ : RowForm u₀ α₀ v m₀) (h₁ : RowForm u₁ α₁ v m₁)
    (h₂ : RowForm u₂ α₂ v m₂) (h₃ : RowForm u₃ α₃ v m₃) (c : Θ → ℝ) :
    ∑ i ∈ u₀, α₀ i * ∑ j ∈ u₁, α₁ j * ∑ k ∈ u₂, α₂ k * ∑ l ∈ u₃, α₃ l *
        (rowPair c v i j * rowPair c v j l * rowPair c v k l * rowPair c v i k) =
      ∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ) := by
  have s3 : ∀ i j k, ∑ l ∈ u₃, α₃ l *
      (rowPair c v i j * rowPair c v j l * rowPair c v k l * rowPair c v i k) =
        rowPair c v i j * (rowPair c v i k * rowPair (fun θ ↦ c θ * m₃ θ * c θ) v k j) :=
    fun i j k ↦ by
      rw [← h₃.sum_rowPair c c k j, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [rowPair_comm c v l j]
      ring
  have s2 : ∀ i j, ∑ k ∈ u₂, α₂ k *
      (rowPair c v i j * (rowPair c v i k * rowPair (fun θ ↦ c θ * m₃ θ * c θ) v k j)) =
        rowPair c v i j * rowPair (fun θ ↦ c θ * m₂ θ * (c θ * m₃ θ * c θ)) v j i := fun i j ↦ by
    rw [rowPair_comm _ v j i, ← h₂.sum_rowPair c (fun θ ↦ c θ * m₃ θ * c θ) i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [s3, s2]
  simp only [h₁.sum_rowPair]
  rw [h₀.sum_self]
  exact Finset.sum_congr rfl fun θ _ ↦ by ring

/-- The third cycle through four clusters. -/
theorem sum_cycle_three (h₀ : RowForm u₀ α₀ v m₀) (h₁ : RowForm u₁ α₁ v m₁)
    (h₂ : RowForm u₂ α₂ v m₂) (h₃ : RowForm u₃ α₃ v m₃) (c : Θ → ℝ) :
    ∑ i ∈ u₀, α₀ i * ∑ j ∈ u₁, α₁ j * ∑ k ∈ u₂, α₂ k * ∑ l ∈ u₃, α₃ l *
        (rowPair c v i k * rowPair c v j k * rowPair c v j l * rowPair c v i l) =
      ∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ) := by
  have s3 : ∀ i j k, ∑ l ∈ u₃, α₃ l *
      (rowPair c v i k * rowPair c v j k * rowPair c v j l * rowPair c v i l) =
        rowPair (fun θ ↦ c θ * m₃ θ * c θ) v j i * (rowPair c v i k * rowPair c v k j) :=
    fun i j k ↦ by
      rw [← h₃.sum_rowPair c c j i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [rowPair_comm c v l i, rowPair_comm c v k j]
      ring
  have s2 : ∀ i j, ∑ k ∈ u₂, α₂ k *
      (rowPair (fun θ ↦ c θ * m₃ θ * c θ) v j i * (rowPair c v i k * rowPair c v k j)) =
        rowPair (fun θ ↦ c θ * m₂ θ * c θ) v i j * rowPair (fun θ ↦ c θ * m₃ θ * c θ) v j i :=
    fun i j ↦ by
      rw [← h₂.sum_rowPair c c i j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [s3, s2]
  simp only [h₁.sum_rowPair]
  rw [h₀.sum_self]
  exact Finset.sum_congr rfl fun θ _ ↦ by ring

/-- **(1) `clusterCycles`.** The three cycles when the number of two currents is a number of their
    two clusters times a number of the currents. -/
def clusterCycles (X : Fin 4 → Fin 4 → ℝ) (A : I → I → ℝ) (i j k l : I) : ℝ :=
  (X 0 1 * A i j) * (X 1 2 * A j k) * (X 2 3 * A k l) * (X 0 3 * A i l) +
    (X 0 1 * A i j) * (X 1 3 * A j l) * (X 2 3 * A k l) * (X 0 2 * A i k) +
    (X 0 2 * A i k) * (X 1 2 * A j k) * (X 1 3 * A j l) * (X 0 3 * A i l)

/-- **(1) `sum_clusterCycles`.** THE FOUR OF FOUR CLUSTERS OF CURRENTS IS THE FOUR OF THEIR ROWS:
    the weighted sum of the three cycles over the currents of the four clusters is the sum of the
    three cycles of the clusters times the sum over the rows of the products of the four
    matrices. -/
theorem sum_clusterCycles (X : Fin 4 → Fin 4 → ℝ) (h₀ : RowForm u₀ α₀ v m₀)
    (h₁ : RowForm u₁ α₁ v m₁) (h₂ : RowForm u₂ α₂ v m₂) (h₃ : RowForm u₃ α₃ v m₃) (c : Θ → ℝ) :
    ∑ i ∈ u₀, α₀ i * ∑ j ∈ u₁, α₁ j * ∑ k ∈ u₂, α₂ k * ∑ l ∈ u₃, α₃ l *
        (16 * clusterCycles X (rowPair c v) i j k l) =
      16 * cycleSum X * ∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ) := by
  have c1 := sum_cycle_one h₀ h₁ h₂ h₃ c
  have c2 := sum_cycle_two h₀ h₁ h₂ h₃ c
  have c3 := sum_cycle_three h₀ h₁ h₂ h₃ c
  have e : 16 * cycleSum X * ∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ) =
      16 * (X 0 1 * X 1 2 * X 2 3 * X 0 3) * (∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ)) +
        16 * (X 0 1 * X 1 3 * X 2 3 * X 0 2) * (∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ)) +
        16 * (X 0 2 * X 1 2 * X 1 3 * X 0 3) *
          ∑ θ, c θ ^ 4 * (m₀ θ * m₁ θ * m₂ θ * m₃ θ) := by
    unfold cycleSum
    ring
  rw [e]
  nth_rewrite 1 [← c1]
  nth_rewrite 1 [← c2]
  nth_rewrite 1 [← c3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  unfold clusterCycles
  ring

end Rows

/-! ## Section 2. The change of the terms on four clusters -/

section Change

variable {I : Type*}

/-- A weighted sum over the pairs of two clusters when its terms change. -/
theorem abs_pair_mem_sub_le {u₁ u₂ : Finset I} {α₁ α₂ : I → ℝ} {x y : I → I → ℝ}
    {B₁ B₂ e : ℝ} (h₁ : ∑ i ∈ u₁, |α₁ i| ≤ B₁) (h₂ : ∑ i ∈ u₂, |α₂ i| ≤ B₂) (he : 0 ≤ e)
    (h : ∀ i ∈ u₁, ∀ j ∈ u₂, |x i j - y i j| ≤ e) :
    |∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * x i j - ∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * y i j| ≤
      B₁ * (B₂ * e) := by
  have hB : 0 ≤ B₂ := (Finset.sum_nonneg fun i _ ↦ abs_nonneg (α₂ i)).trans h₂
  have k : ∀ i ∈ u₁, |∑ j ∈ u₂, α₂ j * x i j - ∑ j ∈ u₂, α₂ j * y i j| ≤ B₂ * e :=
    fun i hi ↦ by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans
        ((Finset.sum_mul u₂ (fun j ↦ |α₂ j|) e).symm.le.trans
          (mul_le_mul_of_nonneg_right h₂ he)))
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h i hi j hj) (abs_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans
    ((Finset.sum_mul u₁ (fun i ↦ |α₁ i|) (B₂ * e)).symm.le.trans
      (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hB he))))
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (k i hi) (abs_nonneg _)

/-- **(2) `abs_four_mem_sub_le`.** The main term of the four on four clusters when the numbers
    between different clusters are near products of a number of the clusters and a number of the
    currents. -/
theorem abs_four_mem_sub_le {u : Fin 4 → Finset I} {α : Fin 4 → I → ℝ} {B : Fin 4 → ℝ}
    (hB : ∀ a, ∑ i ∈ u a, |α a i| ≤ B a) {g A : I → I → ℝ} {X : Fin 4 → Fin 4 → ℝ} {G₀ ε : ℝ}
    (hG : 0 ≤ G₀) (hε : 0 ≤ ε)
    (hA : ∀ a b, a ≠ b → ∀ i ∈ u a, ∀ j ∈ u b, |X a b * A i j| + ε ≤ G₀)
    (hg : ∀ a b, a ≠ b → ∀ i ∈ u a, ∀ j ∈ u b, |g i j - X a b * A i j| ≤ ε) :
    |∑ i ∈ u 0, α 0 i * ∑ j ∈ u 1, α 1 j * ∑ k ∈ u 2, α 2 k * ∑ l ∈ u 3, α 3 l *
          (16 * threeCycles g i j k l) -
        ∑ i ∈ u 0, α 0 i * ∑ j ∈ u 1, α 1 j * ∑ k ∈ u 2, α 2 k * ∑ l ∈ u 3, α 3 l *
          (16 * clusterCycles X A i j k l)| ≤
      B 0 * (B 1 * (B 2 * (B 3 * (192 * G₀ ^ 3 * ε)))) := by
  have key : ∀ i ∈ u 0, ∀ j ∈ u 1, ∀ k ∈ u 2, ∀ l ∈ u 3,
      |16 * threeCycles g i j k l - 16 * clusterCycles X A i j k l| ≤ 192 * G₀ ^ 3 * ε := by
    intro i hi j hj k hk l hl
    have hs : ∀ a, ![i, j, k, l] a ∈ u a := fun a ↦ match a with
      | 0 => hi
      | 1 => hj
      | 2 => hk
      | 3 => hl
    have b2 : ∀ a b : Fin 4,
        |if a = b then 0 else X a b * A (![i, j, k, l] a) (![i, j, k, l] b)| ≤ G₀ := fun a b ↦ by
      by_cases hab : a = b
      · rw [ite_eq_left hab, abs_zero]
        exact hG
      · rw [ite_eq_right hab]
        linarith [hA a b hab _ (hs a) _ (hs b)]
    have b3 : ∀ a b : Fin 4, |(if a = b then 0 else g (![i, j, k, l] a) (![i, j, k, l] b)) -
        (if a = b then 0 else X a b * A (![i, j, k, l] a) (![i, j, k, l] b))| ≤ ε := fun a b ↦ by
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab, sub_zero, abs_zero]
        exact hε
      · rw [ite_eq_right hab, ite_eq_right hab]
        exact hg a b hab _ (hs a) _ (hs b)
    have b1 : ∀ a b : Fin 4,
        |if a = b then 0 else g (![i, j, k, l] a) (![i, j, k, l] b)| ≤ G₀ := fun a b ↦ by
      by_cases hab : a = b
      · rw [ite_eq_left hab, abs_zero]
        exact hG
      · have h3 := hg a b hab _ (hs a) _ (hs b)
        have h2 := hA a b hab _ (hs a) _ (hs b)
        have h1 := abs_add_le (X a b * A (![i, j, k, l] a) (![i, j, k, l] b))
          (g (![i, j, k, l] a) (![i, j, k, l] b) -
            X a b * A (![i, j, k, l] a) (![i, j, k, l] b))
        rw [add_sub_cancel] at h1
        rw [ite_eq_right hab]
        linarith
    exact abs_threeCycles_sub_le b1 b2 b3 0 1 2 3
  have hB0 : ∀ a, 0 ≤ B a := fun a ↦
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (α a i)).trans (hB a)
  have h192 : 0 ≤ 192 * G₀ ^ 3 * ε := by positivity
  refine abs_pair_mem_sub_le (hB 0) (hB 1)
    (mul_nonneg (hB0 2) (mul_nonneg (hB0 3) h192)) fun i hi j hj ↦ ?_
  exact abs_pair_mem_sub_le (hB 2) (hB 3) h192 fun k hk l hl ↦ key i hi j hj k hk l hl

/-- **(2) `pair_le_of_numbers`.** THE PAIR FROM ABOVE BY THE MASSES OF TWO CLUSTERS, at any
    positions: numbers of a size at most `G₀`. -/
theorem pair_le_of_numbers {u₁ u₂ : Finset I} {α₁ α₂ : I → ℝ} {B₁ B₂ G₀ : ℝ}
    (h₁ : ∑ i ∈ u₁, |α₁ i| ≤ B₁) (h₂ : ∑ i ∈ u₂, |α₂ i| ≤ B₂) {g : I → I → ℝ}
    (hg : ∀ i ∈ u₁, ∀ j ∈ u₂, |g i j| ≤ G₀) :
    |∑ i ∈ u₁, α₁ i * ∑ j ∈ u₂, α₂ j * (2 * g i j ^ 2)| ≤ B₁ * (B₂ * (2 * G₀ ^ 2)) := by
  have h := abs_pair_mem_sub_le (x := fun i j ↦ 2 * g i j ^ 2) (y := fun _ _ ↦ 0) h₁ h₂
    (by positivity : 0 ≤ 2 * G₀ ^ 2) fun i hi j hj ↦ by
      rw [sub_zero, abs_of_nonneg (by positivity)]
      have h1 : g i j ^ 2 ≤ G₀ ^ 2 := sq_le_sq' (abs_le.mp (hg i hi j hj)).1
        (abs_le.mp (hg i hi j hj)).2
      linarith
  simpa only [mul_zero, Finset.sum_const_zero, sub_zero] using h

end Change

/-! ## Section 3. The floor for clusters of currents round four points of the main diagonal -/

section Floor

variable {Col : Type*} [Fintype Col] [DecidableEq Col]

/-- **(3) `RowCluster`.** A CLUSTER OF CURRENTS ROUND A POINT, its rows on the six planes of the
    basis of the main diagonal and the colours: the matrix of the cluster is `w` times the weights
    `μ` of the planes, the mass of its weights is at most `C w s`, `s` the size of `μ`, and every
    row has a sum of absolute values of at most `V`. -/
structure RowCluster {I : Type*} (u : Finset I) (α : I → ℝ) (v : I → Plane × Col → ℝ)
    (μ : Plane → ℝ) (w s C V : ℝ) : Prop where
  weight : 0 ≤ w
  matrix : RowForm u α v fun θ ↦ w * μ θ.1
  mass : ∑ i ∈ u, |α i| ≤ C * w * s
  row : ∀ i ∈ u, ∑ θ, |v i θ| ≤ V

/-- The entries of the lattice projection between two rows of currents at a displacement. -/
def rowEntry {I : Type*} (v : I → Plane × Col → ℝ) (x : SiteZ4) (i j : I) : ℝ :=
  ∑ θ : Plane × Col, ∑ φ : Plane × Col,
    v i θ * v j φ * if θ.2 = φ.2 then rotEntry x θ.1 φ.1 else 0

/-- **(3) `abs_rowEntry_sub_le`.** Between two rows the entries at four scaled places of the
    diagonal are near the diagonal numbers. -/
theorem abs_rowEntry_sub_le {I : Type*} {v : I → Plane × Col → ℝ} {t : Fin 4 → ℤ} {V ε : ℝ}
    {N : ℕ} {a b : Fin 4} (hε : 0 ≤ ε) (h : ∀ r s : Plane,
      |(N : ℝ) ^ 4 * rotEntry (diagSite ((N : ℤ) * (t a - t b))) r s -
        (if r = s then lineNum t a b * (lam s / (32 * π ^ 2)) else 0)| ≤ ε) {i j : I}
    (hi : ∑ θ, |v i θ| ≤ V) (hj : ∑ θ, |v j θ| ≤ V) :
    |(N : ℝ) ^ 4 * rowEntry v (diagSite ((N : ℤ) * (t a - t b))) i j -
      lineNum t a b * rowPair diagHeight v i j| ≤ V * V * ε := by
  have hV : 0 ≤ V := (Finset.sum_nonneg fun θ _ ↦ abs_nonneg (v i θ)).trans hi
  have e1 : lineNum t a b * rowPair diagHeight v i j = ∑ θ : Plane × Col, ∑ φ : Plane × Col,
      v i θ * v j φ * if θ = φ then lineNum t a b * diagHeight φ else 0 := by
    unfold rowPair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_eq_single θ]
    · rw [ite_eq_left rfl]
      ring
    · intro φ _ hφ
      rw [ite_eq_right (Ne.symm hφ), mul_zero]
    · intro k
      exact absurd (Finset.mem_univ θ) k
  have e2 : (N : ℝ) ^ 4 * rowEntry v (diagSite ((N : ℤ) * (t a - t b))) i j =
      ∑ θ : Plane × Col, ∑ φ : Plane × Col, v i θ * v j φ * ((N : ℝ) ^ 4 *
        if θ.2 = φ.2 then rotEntry (diagSite ((N : ℤ) * (t a - t b))) θ.1 φ.1 else 0) := by
    unfold rowEntry
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ _ ↦ by ring
  have near : ∀ θ φ : Plane × Col, |(N : ℝ) ^ 4 * (if θ.2 = φ.2 then
      rotEntry (diagSite ((N : ℤ) * (t a - t b))) θ.1 φ.1 else 0) -
        if θ = φ then lineNum t a b * diagHeight φ else 0| ≤ ε := fun θ φ ↦ by
    by_cases h1 : θ.2 = φ.2
    · by_cases h2 : θ.1 = φ.1
      · have k := h θ.1 φ.1
        rw [ite_eq_left h2] at k
        rw [ite_eq_left h1, ite_eq_left (Prod.ext h2 h1)]
        exact k
      · have k := h θ.1 φ.1
        rw [ite_eq_right h2] at k
        rw [ite_eq_left h1, ite_eq_right fun h3 ↦ h2 (congrArg Prod.fst h3)]
        exact k
    · rw [ite_eq_right h1, ite_eq_right fun h3 ↦ h1 (congrArg Prod.snd h3), mul_zero, sub_zero,
        abs_zero]
      exact hε
  rw [e1, e2, ← Finset.sum_sub_distrib]
  have k1 : ∀ θ : Plane × Col, |∑ φ : Plane × Col, v i θ * v j φ * ((N : ℝ) ^ 4 *
      if θ.2 = φ.2 then rotEntry (diagSite ((N : ℤ) * (t a - t b))) θ.1 φ.1 else 0) -
        ∑ φ : Plane × Col, v i θ * v j φ *
          if θ = φ then lineNum t a b * diagHeight φ else 0| ≤ |v i θ| * (V * ε) := fun θ ↦ by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ φ : Plane × Col, |v i θ| * (|v j φ| * ε) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (near θ φ) (abs_nonneg _)) (abs_nonneg _)
      _ = |v i θ| * ((∑ φ : Plane × Col, |v j φ|) * ε) := by
          rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ |v i θ| * (V * ε) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hj hε) (abs_nonneg _)
  calc _ ≤ ∑ θ : Plane × Col, |v i θ| * (V * ε) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ ↦ k1 θ)
    _ = (∑ θ : Plane × Col, |v i θ|) * (V * ε) := (Finset.sum_mul _ _ _).symm
    _ ≤ V * (V * ε) := mul_le_mul_of_nonneg_right hi (mul_nonneg hV hε)
    _ = V * V * ε := (mul_assoc V V ε).symm

variable [Nonempty Col]

/-- **(3) `exists_cluster_floor`.** FOUR CLUSTERS OF CURRENTS ROUND FOUR POINTS OF THE MAIN
    DIAGONAL HAVE A POSITIVE FOUR IN UNITS OF THE SQUARE OF THEIR SIZE. For four different
    integers `t a` and bounds `C`, `V` there are positive numbers `c₄`, `c₂`, `ε₀` and an `N₀`
    such that for every `N ≥ N₀`: for all currents in four clusters with the matrices `w a · μ`,
    `μ` any real weights of the six planes, and all numbers `g` within `ε₀ / N⁴` of the entries of
    the lattice projection between the rows at the displacements `N (t a - t b)` of the diagonal,
    `c₄ w₀ w₁ w₂ w₃ s⁴ ≤ N¹⁶ · 16 ∑ α α α α (the three cycles of g)`, `N⁸ |2 ∑ α α g²| ≤ c₂ w_a
    w_b s²` for every pair of the clusters, `s² = ∑ r, μ r²`. -/
theorem exists_cluster_floor {t : Fin 4 → ℤ} (ht : Function.Injective t) (C V : ℝ) :
    ∃ c₄ c₂ ε₀ : ℝ, 0 < c₄ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {I : Type} {u : Fin 4 → Finset I} {α : Fin 4 → I → ℝ} {v : I → Plane × Col → ℝ}
        {μ : Plane → ℝ} {w : Fin 4 → ℝ} {s : ℝ} {g : I → I → ℝ},
        ∑ r, μ r ^ 2 = s ^ 2 → (∀ a, RowCluster (u a) (α a) v μ (w a) s C V) →
        (∀ a b, a ≠ b → ∀ i ∈ u a, ∀ j ∈ u b, |(N : ℝ) ^ 4 * g i j -
          (N : ℝ) ^ 4 * rowEntry v (diagSite ((N : ℤ) * (t a - t b))) i j| ≤ ε₀) →
        c₄ * (w 0 * w 1 * w 2 * w 3) * s ^ 4 ≤ (N : ℝ) ^ 16 *
            ∑ i ∈ u 0, α 0 i * ∑ j ∈ u 1, α 1 j * ∑ k ∈ u 2, α 2 k * ∑ l ∈ u 3, α 3 l *
              (16 * threeCycles g i j k l) ∧
          ∀ a b, a ≠ b → (N : ℝ) ^ 8 *
            |∑ i ∈ u a, α a i * ∑ j ∈ u b, α b j * (2 * g i j ^ 2)| ≤
              c₂ * (w a * w b) * s ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Fintype.card Col : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact_mod_cast Fintype.card_pos (α := Col)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((16 * π ^ 2) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    have := Real.pi_pos
    positivity
  have hX := cycleSum_lineNum_pos ht
  obtain ⟨S, hS⟩ : ∃ S, S = cycleSum (lineNum t) := ⟨_, rfl⟩
  rw [← hS] at hX
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * S * (q * (κ ^ 2 / 6)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = V * V + 1 := ⟨_, rfl⟩
  have hVV : 0 ≤ V * V := mul_self_nonneg V
  have hG1 : 1 ≤ G₀ := by
    rw [hG₀]
    linarith
  have hG0 : 0 ≤ G₀ := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = C ^ 4 * (192 * G₀ ^ 3) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 2) (c / (2 * (D + 1))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]
    exact min_le_left _ _
  have hεD : D * ε ≤ c / 2 := by
    have h1 : ε ≤ c / (2 * (D + 1)) := by
      rw [hε]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨N₀, hN₀, hwin⟩ := exists_line_window ht (div_pos hε0 (by positivity : 0 < 2 * G₀))
  refine ⟨c / 2, 2 * C ^ 2 * G₀ ^ 2 + 1, ε / 2, half_pos hc0, by positivity, half_pos hε0, N₀,
    hN₀, ?_⟩
  intro N hN I u α v μ w s g hs hcl hg
  have hw : ∀ a, 0 ≤ w a := fun a ↦ (hcl a).weight
  -- the scaled numbers against the diagonal numbers
  have near : ∀ a b, a ≠ b → ∀ i ∈ u a, ∀ j ∈ u b,
      |(N : ℝ) ^ 4 * g i j - lineNum t a b * rowPair diagHeight v i j| ≤ ε := by
    intro a b hab i hi j hj
    have k1 := hg a b hab i hi j hj
    have k2 := abs_rowEntry_sub_le (v := v) (div_pos hε0 (by positivity : 0 < 2 * G₀)).le
      (fun r s ↦ hwin N hN a b hab r s) ((hcl a).row i hi) ((hcl b).row j hj)
    have k3 : V * V * (ε / (2 * G₀)) ≤ ε / 2 := by
      have hG' : G₀ ≠ 0 := by linarith
      have e : V * V * (ε / (2 * G₀)) = V * V / G₀ * (ε / 2) := by
        field_simp
      rw [e]
      have h1 : V * V / G₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc V * V / G₀ * (ε / 2) ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = ε / 2 := one_mul _
    exact (abs_sub_le _ _ _).trans ((add_le_add k1 (k2.trans k3)).trans (le_of_eq (add_halves ε)))
  have size : ∀ a b, a ≠ b → ∀ i ∈ u a, ∀ j ∈ u b,
      |lineNum t a b * rowPair diagHeight v i j| + ε ≤ G₀ := by
    intro a b _ i hi j hj
    have k1 := abs_rowPair_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_diagHeight_le (Col := Col))
      ((hcl a).row i hi) ((hcl b).row j hj)
    rw [abs_mul, abs_of_nonneg (lineNum_nonneg t a b)]
    have k2 := mul_le_mul (lineNum_le_one t a b) k1 (abs_nonneg _) zero_le_one
    rw [hG₀]
    linarith
  constructor
  · have k1 := abs_four_mem_sub_le (g := fun i j ↦ (N : ℝ) ^ 4 * g i j)
      (fun a ↦ (hcl a).mass) hG0 hε0.le size near
    rw [sum_clusterCycles (lineNum t) (hcl 0).matrix (hcl 1).matrix (hcl 2).matrix (hcl 3).matrix
      diagHeight, ← hS] at k1
    have e1 : ∑ i ∈ u 0, α 0 i * ∑ j ∈ u 1, α 1 j * ∑ k ∈ u 2, α 2 k * ∑ l ∈ u 3, α 3 l *
        (16 * threeCycles (fun i j ↦ (N : ℝ) ^ 4 * g i j) i j k l) = (N : ℝ) ^ 16 *
          ∑ i ∈ u 0, α 0 i * ∑ j ∈ u 1, α 1 j * ∑ k ∈ u 2, α 2 k * ∑ l ∈ u 3, α 3 l *
            (16 * threeCycles g i j k l) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      unfold threeCycles
      ring
    rw [e1] at k1
    obtain ⟨p, hp⟩ : ∃ p, p = w 0 * w 1 * w 2 * w 3 := ⟨_, rfl⟩
    have hp0 : 0 ≤ p := by
      rw [hp]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw 0) (hw 1)) (hw 2)) (hw 3)
    rw [← hp]
    have e2 : ∑ θ : Plane × Col, diagHeight θ ^ 4 *
        (w 0 * μ θ.1 * (w 1 * μ θ.1) * (w 2 * μ θ.1) * (w 3 * μ θ.1)) =
          p * ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 4 := by
      rw [Finset.mul_sum, hp]
      exact Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [e2] at k1
    have k2 := sum_rows_four_ge (Col := Col) μ
    rw [← hq, ← hκ, hs] at k2
    have k3 : C * w 0 * s * (C * w 1 * s * (C * w 2 * s * (C * w 3 * s * (192 * G₀ ^ 3 * ε)))) ≤
        c / 2 * p * s ^ 4 := by
      have e : C * w 0 * s * (C * w 1 * s * (C * w 2 * s * (C * w 3 * s *
          (192 * G₀ ^ 3 * ε)))) = D * ε * (p * s ^ 4) := by
        rw [hD, hp]
        ring
      have h1 : 0 ≤ p * s ^ 4 := mul_nonneg hp0 (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hεD h1
      rw [e]
      linarith
    have k4 : c * p * s ^ 4 ≤
        16 * S * (p * ∑ θ : Plane × Col, (μ θ.1 * diagHeight θ) ^ 4) := by
      have h8 := mul_le_mul_of_nonneg_left k2 (mul_nonneg (by positivity : 0 ≤ 16 * S) hp0)
      refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq ?_))
      · rw [hc]
        ring
      · ring
    have k5 := (abs_le.mp k1).1
    linarith
  · intro a b hab
    have k1 := pair_le_of_numbers (hcl a).mass (hcl b).mass
      (g := fun i j ↦ (N : ℝ) ^ 4 * g i j) (G₀ := G₀) fun i hi j hj ↦ by
        have h3 := near a b hab i hi j hj
        have h2 := size a b hab i hi j hj
        have h1 := abs_add_le (lineNum t a b * rowPair diagHeight v i j)
          ((N : ℝ) ^ 4 * g i j - lineNum t a b * rowPair diagHeight v i j)
        rw [add_sub_cancel] at h1
        change |(N : ℝ) ^ 4 * g i j| ≤ G₀
        linarith
    have e1 : ∑ i ∈ u a, α a i * ∑ j ∈ u b, α b j * (2 * ((N : ℝ) ^ 4 * g i j) ^ 2) =
        (N : ℝ) ^ 8 * ∑ i ∈ u a, α a i * ∑ j ∈ u b, α b j * (2 * g i j ^ 2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 8)] at k1
    have hs2 : 0 ≤ w a * w b * s ^ 2 := mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg s)
    refine k1.trans ?_
    have e2 : C * w a * s * (C * w b * s * (2 * G₀ ^ 2)) =
        2 * C ^ 2 * G₀ ^ 2 * (w a * w b * s ^ 2) := by ring
    rw [e2]
    linarith

end Floor

end

end Aperanton.FourTermOfClustersOfCurrentsRoundFourPointsOfTheMainDiagonalIsPositive4D
