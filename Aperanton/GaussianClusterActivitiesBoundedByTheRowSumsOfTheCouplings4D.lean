/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D

/-!
# The activities of the clusters of a Gaussian weight, summed over the clusters grown from one
# cluster, are bounded by the row sums of the couplings between the blocks

Namespace `Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D`.

Root 1402 gives the activities of the clusters of a Gaussian weight as iterated integrals
(`act`, `polymerAct`) and the partition function as a sum over the partitions. This module
bounds the sum of the absolute values of those activities over all the clusters grown from one
cluster, with a weight `x ^ (number of joined blocks)`, by a quantity that holds no count of
the blocks.

## The setting
The coordinates `I` are divided into blocks by `blk : I → V`; `bsq blk a v` is the sum of the
squares of the coordinates of the block `a`. A function `F` is bounded on the cluster `X` with
the exponents `m` and the constant `β` (`BlockDom blk X m β F`) when
`|F v| ≤ β ∏ a ∈ X, (1 + bsq blk a v) ^ (m a)`. The factor of the block `b` has the bound
`|g b v| ≤ Bg b (1 + bsq blk b v) ^ (kg b)`. The constant of a block with the exponent `n` is
`blockC blk c a n = n! (4/c)ⁿ e^{c/4} ∏ over the coordinates of a of √(2/c)`.

## The statements
* `abs_stopVal_le_of_blockDom`: the value at which the expansion stops at the cluster `X` is at
  most `β ∏ a ∈ X, blockC blk c a (m a)`. The integral of the bound is a product of integrals
  over the single coordinates (`integral_exp_neg_diag`, `gauss_ratio_eq`).
* `blockDom_pairFactor`: the factor of a link from the coordinate `u` of the cluster to the
  coordinate `w` of the new block `b` is bounded on `insert b X` with the exponent of the block
  of `u` raised by `1` and the exponent `kg b + 1` at `b`.
* `superR blk c μ X m τ = ∏ a ∈ X, blockC blk c a (m a) ((1 - μ τ_a)⁻¹) ^ (m a + 1)`, and
  `sum_mul_linkInt`: the derivative of `superR` along the scale, integrated over `[0, 1]`.
* `sum_pow_card_mul_abs_act_le`: let the entries of `K` from the cluster `X` to the other
  blocks be at most `τ (blk u) J u w` and the entries between two different other blocks at
  most `J u w`, let `∑ u in the block a, ∑ w, J u w linkWt (blk w) ≤ D` for every block `a`,
  and let `x (4/c) D ≤ μ < 1`. Then for every set `W` of at most `n` blocks disjoint from `X`
  `∑ Y ⊆ W, x ^ |Y| |act n X F K Y| ≤ |stopVal X F K| + β (x (4/c) D / μ)
    (superR X m τ - ∏ a ∈ X, blockC blk c a (m a))`.
* `sum_pow_card_mul_abs_act_root_le`, `sum_pow_card_mul_abs_polymerAct_le`: for the cluster of
  one block `b₀` and the matrix `H`, with `J` the absolute values of the entries of `H` between
  different blocks: the sum over the sets `Y ⊆ W` of `x ^ |Y|` times the absolute value of the
  activity of `{b₀} ∪ Y` is at most
  `|partFn {b₀}| + Bg b₀ (x (4/c) D / μ) blockC b₀ (kg b₀) ((1 - μ)^{-(kg b₀ + 1)} - 1)`.
-/

set_option autoImplicit false

namespace Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D

open MeasureTheory Filter Topology
open scoped BigOperators
open Aperanton.BalabanMultiscaleDescent4D (quadFormMat)
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D

noncomputable section

/-! ## Section 1. The square norms of the blocks -/

section BlockNorms

variable {I : Type*} [Fintype I] {V : Type*} [DecidableEq V]

/-- The sum of the squares of the coordinates of the block `a`. -/
def bsq (blk : I → V) (a : V) (v : I → ℝ) : ℝ := ∑ i ∈ coords blk {a}, (v i) ^ 2

/-- The square norm of a block is nonnegative. -/
theorem bsq_nonneg (blk : I → V) (a : V) (v : I → ℝ) : 0 ≤ bsq blk a v := by
  unfold bsq
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- A coordinate belongs to the block `a` when its block is `a`. -/
theorem mem_coords_singleton {blk : I → V} {a : V} {i : I} :
    i ∈ coords blk {a} ↔ blk i = a := by
  rw [mem_coords, Finset.mem_singleton]

/-- The square of a coordinate is at most the square norm of its block. -/
theorem sq_le_bsq (blk : I → V) (v : I → ℝ) (u : I) : (v u) ^ 2 ≤ bsq blk (blk u) v := by
  unfold bsq
  exact Finset.single_le_sum (f := fun i ↦ (v i) ^ 2) (fun i _ ↦ sq_nonneg (v i))
    (mem_coords_singleton.mpr rfl)

/-- A coordinate is at most `1` plus the square norm of its block. -/
theorem abs_coord_le (blk : I → V) (v : I → ℝ) (u : I) : |v u| ≤ 1 + bsq blk (blk u) v := by
  have h1 : |v u| ≤ 1 + (v u) ^ 2 := by
    nlinarith [sq_abs (v u), sq_nonneg (|v u| - 1), abs_nonneg (v u)]
  have h2 := sq_le_bsq blk v u
  linarith

/-- A sum over the coordinates of the blocks of `X`, block by block. -/
theorem sum_coords_eq_sum_blocks (blk : I → V) (X : Finset V) (h : I → ℝ) :
    ∑ u ∈ coords blk X, h u = ∑ a ∈ X, ∑ u ∈ coords blk {a}, h u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := X)
    (fun u hu ↦ mem_coords.mp hu) h]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  rw [Finset.mem_filter, mem_coords, mem_coords, Finset.mem_singleton]
  exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨hh ▸ ha, hh⟩⟩

/-- A product over the coordinates of the blocks of `X`, block by block. -/
theorem prod_coords_eq_prod_blocks (blk : I → V) (X : Finset V) (h : I → ℝ) :
    ∏ u ∈ coords blk X, h u = ∏ a ∈ X, ∏ u ∈ coords blk {a}, h u := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := blk) (t := X)
    (fun u hu ↦ mem_coords.mp hu) h]
  refine Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext u
  rw [Finset.mem_filter, mem_coords, mem_coords, Finset.mem_singleton]
  exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨hh ▸ ha, hh⟩⟩

/-- The square norm of the coordinates of the blocks of `X` is the sum of the square norms of
    the blocks. -/
theorem sum_sq_coords (blk : I → V) (X : Finset V) (v : I → ℝ) :
    ∑ i ∈ coords blk X, (v i) ^ 2 = ∑ a ∈ X, bsq blk a v :=
  sum_coords_eq_sum_blocks blk X fun i ↦ (v i) ^ 2

/-! ## Section 2. Functions bounded by powers of the square norms of the blocks -/

/-- `F` is at most `β` times the product, over the blocks `a` of `X`, of the powers
    `(1 + ‖v_a‖²) ^ (m a)`. -/
def BlockDom (blk : I → V) (X : Finset V) (m : V → ℕ) (β : ℝ) (F : (I → ℝ) → ℝ) : Prop :=
  ∀ v : I → ℝ, |F v| ≤ β * ∏ a ∈ X, (1 + bsq blk a v) ^ (m a)

/-- The constant of the bound of a factor of a block is nonnegative. -/
theorem factorBound_nonneg (blk : I → V) {g : V → (I → ℝ) → ℝ} {Bg : V → ℝ} {kg : V → ℕ}
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) (b : V) : 0 ≤ Bg b :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hBg b 0))
    (pow_pos (by linarith [bsq_nonneg blk b 0]) _)

/-- The exponents after a link from the block `a` of the cluster to the new block `b`, whose
    factor has the exponent `k`. -/
def linkExp (m : V → ℕ) (a b : V) (k : ℕ) : V → ℕ :=
  Function.update (Function.update m a (m a + 1)) b (k + 1)

/-- The exponent of the new block after a link. -/
theorem linkExp_new (m : V → ℕ) (a b : V) (k : ℕ) : linkExp m a b k b = k + 1 := by
  unfold linkExp
  rw [Function.update_self]

/-- The exponent of the block that the link leaves. -/
theorem linkExp_old {m : V → ℕ} {a b : V} (hab : a ≠ b) (k : ℕ) :
    linkExp m a b k a = m a + 1 := by
  unfold linkExp
  rw [Function.update_of_ne hab, Function.update_self]

/-- The exponent of another block is not changed by a link. -/
theorem linkExp_other {m : V → ℕ} {a b y : V} (hya : y ≠ a) (hyb : y ≠ b) (k : ℕ) :
    linkExp m a b k y = m y := by
  unfold linkExp
  rw [Function.update_of_ne hyb, Function.update_of_ne hya]

/-- A product over the cluster with the new block, with the exponents after the link. -/
theorem prod_insert_linkExp (φ : V → ℕ → ℝ) {X : Finset V} {a b : V} (ha : a ∈ X)
    (hb : b ∉ X) (m : V → ℕ) (k : ℕ) :
    ∏ y ∈ insert b X, φ y (linkExp m a b k y) =
      φ b (k + 1) * (φ a (m a + 1) * ∏ y ∈ X.erase a, φ y (m y)) := by
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  have e : ∏ y ∈ X.erase a, φ y (linkExp m a b k y) = ∏ y ∈ X.erase a, φ y (m y) :=
    Finset.prod_congr rfl fun y hy ↦ by
      have hyb : y ≠ b := fun h ↦ hb (h ▸ Finset.mem_of_mem_erase hy)
      rw [linkExp_other (Finset.ne_of_mem_erase hy) hyb k]
  rw [Finset.prod_insert hb, linkExp_new,
    ← Finset.mul_prod_erase X (fun y ↦ φ y (linkExp m a b k y)) ha, linkExp_old hab, e]

/-- **The factor of a link is bounded by the powers of the square norms of the blocks, with
    the exponents after the link.** -/
theorem blockDom_pairFactor (blk : I → V) {g : V → (I → ℝ) → ℝ} {X : Finset V}
    {F : (I → ℝ) → ℝ} {m : V → ℕ} {β Bb : ℝ} {k : ℕ} {b : V} {u w : I} (hβ : 0 ≤ β)
    (hF : BlockDom blk X m β F) (hu : blk u ∈ X) (hw : blk w = b) (hb : b ∉ X)
    (hg : ∀ v, |g b v| ≤ Bb * (1 + bsq blk b v) ^ k) :
    BlockDom blk (insert b X) (linkExp m (blk u) b k) (β * Bb) (pairFactor F g b u w) := by
  intro v
  have hP : ∀ a, 0 ≤ 1 + bsq blk a v := fun a ↦ by linarith [bsq_nonneg blk a v]
  have hrest : 0 ≤ ∏ a ∈ X.erase (blk u), (1 + bsq blk a v) ^ (m a) :=
    Finset.prod_nonneg fun a _ ↦ pow_nonneg (hP a) _
  have h1 : |F v| ≤ β * ((1 + bsq blk (blk u) v) ^ (m (blk u)) *
      ∏ a ∈ X.erase (blk u), (1 + bsq blk a v) ^ (m a)) := by
    rw [Finset.mul_prod_erase X (fun a ↦ (1 + bsq blk a v) ^ (m a)) hu]
    exact hF v
  have h2 : |v u| ≤ 1 + bsq blk (blk u) v := abs_coord_le blk v u
  have h3 : |v w| ≤ 1 + bsq blk b v := by
    have h := abs_coord_le blk v w
    rwa [hw] at h
  have hA : 0 ≤ β * ((1 + bsq blk (blk u) v) ^ (m (blk u)) *
      ∏ a ∈ X.erase (blk u), (1 + bsq blk a v) ^ (m a)) :=
    mul_nonneg hβ (mul_nonneg (pow_nonneg (hP _) _) hrest)
  have hB : |v u| * |v w| ≤ (1 + bsq blk (blk u) v) * (1 + bsq blk b v) :=
    mul_le_mul h2 h3 (abs_nonneg _) (hP _)
  rw [prod_insert_linkExp (fun a n ↦ (1 + bsq blk a v) ^ n) hu hb m k]
  change |F v * (v u * v w) * g b v| ≤ _
  rw [abs_mul, abs_mul, abs_mul]
  calc |F v| * (|v u| * |v w|) * |g b v|
      ≤ β * ((1 + bsq blk (blk u) v) ^ (m (blk u)) *
          ∏ a ∈ X.erase (blk u), (1 + bsq blk a v) ^ (m a)) *
          ((1 + bsq blk (blk u) v) * (1 + bsq blk b v)) * (Bb * (1 + bsq blk b v) ^ k) :=
        mul_le_mul (mul_le_mul h1 hB (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA) (hg v)
          (abs_nonneg _) (mul_nonneg hA (mul_nonneg (hP _) (hP _)))
    _ = β * Bb * ((1 + bsq blk b v) ^ (k + 1) * ((1 + bsq blk (blk u) v) ^ (m (blk u) + 1) *
          ∏ a ∈ X.erase (blk u), (1 + bsq blk a v) ^ (m a))) := by ring

/-- The powers of the square norms of the blocks against half of the decay of the weight. -/
theorem prod_pow_mul_exp_le (blk : I → V) (X : Finset V) (m : V → ℕ) {c : ℝ} (hc : 0 < c)
    (v : I → ℝ) :
    (∏ a ∈ X, (1 + bsq blk a v) ^ (m a)) * Real.exp (-(c / 2) * ∑ a ∈ X, bsq blk a v) ≤
      (∏ a ∈ X, polyGaussConst c (m a)) * Real.exp (-(c / 4) * ∑ a ∈ X, bsq blk a v) := by
  rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ ↦ mul_nonneg
    (pow_nonneg (by linarith [bsq_nonneg blk a v]) _) (Real.exp_pos _).le) fun a _ ↦ ?_
  exact one_add_pow_mul_exp_neg_le hc (bsq_nonneg blk a v) (m a)

/-! ## Section 3. The constants of the blocks and the bound of the sum of the activities -/

/-- The constant of a block with the exponent `n`: `n! (4/c)ⁿ e^{c/4}` times `√(2/c)` to the
    number of the coordinates of the block. -/
def blockC (blk : I → V) (c : ℝ) (a : V) (n : ℕ) : ℝ :=
  polyGaussConst c n * ∏ _u ∈ coords blk {a}, Real.sqrt (2 / c)

/-- The constant of a block is positive. -/
theorem blockC_pos (blk : I → V) {c : ℝ} (hc : 0 < c) (a : V) (n : ℕ) :
    0 < blockC blk c a n := by
  unfold blockC polyGaussConst
  have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h2 : (0 : ℝ) < ∏ _u ∈ coords blk {a}, Real.sqrt (2 / c) :=
    Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (mul_pos (mul_pos h1 (pow_pos (by positivity) n)) (Real.exp_pos _)) h2

/-- The constant of a block with the next exponent. -/
theorem blockC_succ (blk : I → V) (c : ℝ) (a : V) (n : ℕ) :
    blockC blk c a (n + 1) = (4 / c) * ((n : ℝ) + 1) * blockC blk c a n := by
  unfold blockC polyGaussConst
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- The bound of the sum of the activities of the clusters grown from `X`: the product, over
    the blocks `a` of `X`, of the constant of `a` times `(1 - μ τ_a)⁻¹` to the power
    `m a + 1`. -/
def superR (blk : I → V) (c μ : ℝ) (X : Finset V) (m : V → ℕ) (τ : V → ℝ) : ℝ :=
  ∏ a ∈ X, blockC blk c a (m a) * ((1 - μ * τ a)⁻¹) ^ (m a + 1)

/-- `1 - μ s` is positive for `0 ≤ μ < 1` and `s ≤ 1`. -/
theorem oneSubMul_pos {μ s : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hs1 : s ≤ 1) :
    0 < 1 - μ * s := by
  have h : μ * s ≤ μ * 1 := mul_le_mul_of_nonneg_left hs1 hμ0
  linarith

/-- A product of a number at most `1` and a number in `[0, 1]` is at most `1`. -/
theorem mul_le_one_of_unit {p q : ℝ} (hp : p ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 1) : p * q ≤ 1 :=
  (mul_le_mul_of_nonneg_right hp hq0).trans (by rw [one_mul]; exact hq)

/-- `(1 - μ s)⁻¹` is at least `1` for `0 ≤ μ < 1` and `0 ≤ s ≤ 1`. -/
theorem one_le_inv_oneSubMul {μ s : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : 1 ≤ (1 - μ * s)⁻¹ := by
  have h : 0 ≤ μ * s := mul_nonneg hμ0 hs0
  exact (one_le_inv₀ (oneSubMul_pos hμ0 hμ1 hs1)).mpr (by linarith)

/-- The bound at the scales `0` is the product of the constants of the blocks. -/
theorem superR_zero (blk : I → V) (c μ : ℝ) (X : Finset V) (m : V → ℕ) :
    superR blk c μ X m (fun _ ↦ 0) = ∏ a ∈ X, blockC blk c a (m a) := by
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  change blockC blk c a (m a) * ((1 - μ * 0)⁻¹) ^ (m a + 1) = blockC blk c a (m a)
  rw [mul_zero, sub_zero, inv_one, one_pow, mul_one]

/-- The bound is nonnegative. -/
theorem superR_nonneg (blk : I → V) {c μ : ℝ} (hc : 0 < c) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (X : Finset V) (m : V → ℕ) {τ : V → ℝ} (hτ1 : ∀ a, τ a ≤ 1) :
    0 ≤ superR blk c μ X m τ := by
  unfold superR
  exact Finset.prod_nonneg fun a _ ↦ mul_nonneg (blockC_pos blk hc a (m a)).le
    (pow_nonneg (inv_nonneg.mpr (oneSubMul_pos hμ0 hμ1 (hτ1 a)).le) _)

/-- The product of the constants of the blocks is at most the bound. -/
theorem superR_zero_le (blk : I → V) {c μ : ℝ} (hc : 0 < c) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (X : Finset V) (m : V → ℕ) {τ : V → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1) :
    ∏ a ∈ X, blockC blk c a (m a) ≤ superR blk c μ X m τ := by
  unfold superR
  refine Finset.prod_le_prod₀ (fun a _ ↦ (blockC_pos blk hc a (m a)).le) fun a _ ↦ ?_
  exact le_mul_of_one_le_right (blockC_pos blk hc a (m a)).le
    (one_le_pow₀ (one_le_inv_oneSubMul hμ0 hμ1 (hτ0 a) (hτ1 a)))

/-- **The bound after a link.** The cluster `X` with the scales `s τ` is joined to the new
    block `b` by a link that leaves the block `a`: the bound of the new cluster, with the scale
    `1` at `b`, is the bound of `X` times `(4/c) (m a + 1) (1 - μ s τ_a)⁻¹` and the constant of
    `b`. -/
theorem superR_insert_link (blk : I → V) (c μ : ℝ) {X : Finset V} {a b : V} (ha : a ∈ X)
    (hb : b ∉ X) (m : V → ℕ) (k : ℕ) (s : ℝ) (τ : V → ℝ) :
    superR blk c μ (insert b X) (linkExp m a b k) (fun y ↦ if y = b then 1 else s * τ y) =
      blockC blk c b (k + 1) * ((1 - μ)⁻¹) ^ (k + 2) *
        ((4 / c) * ((m a : ℝ) + 1) * (1 - μ * (s * τ a))⁻¹ *
          superR blk c μ X m (fun y ↦ s * τ y)) := by
  have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
  have e : ∏ y ∈ X.erase a, blockC blk c y (m y) *
        ((1 - μ * (if y = b then 1 else s * τ y))⁻¹) ^ (m y + 1) =
      ∏ y ∈ X.erase a, blockC blk c y (m y) * ((1 - μ * (s * τ y))⁻¹) ^ (m y + 1) :=
    Finset.prod_congr rfl fun y hy ↦ by
      have hyb : y ≠ b := fun h ↦ hb (h ▸ Finset.mem_of_mem_erase hy)
      rw [ite_eq_right hyb]
  change ∏ y ∈ insert b X, blockC blk c y (linkExp m a b k y) *
      ((1 - μ * (if y = b then 1 else s * τ y))⁻¹) ^ (linkExp m a b k y + 1) =
    blockC blk c b (k + 1) * ((1 - μ)⁻¹) ^ (k + 2) *
      ((4 / c) * ((m a : ℝ) + 1) * (1 - μ * (s * τ a))⁻¹ *
        ∏ y ∈ X, blockC blk c y (m y) * ((1 - μ * (s * τ y))⁻¹) ^ (m y + 1))
  rw [prod_insert_linkExp
    (fun y n ↦ blockC blk c y n * ((1 - μ * (if y = b then 1 else s * τ y))⁻¹) ^ (n + 1))
    ha hb m k, ite_eq_left rfl, ite_eq_right hab, mul_one, e, blockC_succ blk c a (m a),
    ← Finset.mul_prod_erase X
      (fun y ↦ blockC blk c y (m y) * ((1 - μ * (s * τ y))⁻¹) ^ (m y + 1)) ha]
  ring

/-- The derivative of a power of `(1 - μ s τ)⁻¹` in `s`. -/
theorem hasDerivAt_invOneSub_pow (μ τ : ℝ) (n : ℕ) {t : ℝ} (ht : 1 - μ * (t * τ) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ((1 - μ * (s * τ))⁻¹) ^ (n + 1))
      (((n : ℝ) + 1) * (μ * τ) * (1 - μ * (t * τ))⁻¹ * ((1 - μ * (t * τ))⁻¹) ^ (n + 1))
      t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - μ * (s * τ)) (-(μ * (1 * τ))) t :=
    (((hasDerivAt_id' t).mul_const τ).const_mul μ).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ ↦ ((1 - μ * (s * τ))⁻¹) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * ((1 - μ * (t * τ))⁻¹) ^ (n + 1 - 1) *
        (-(-(μ * (1 * τ))) / (1 - μ * (t * τ)) ^ 2)) t := (h1.inv ht).pow (n + 1)
  refine h2.congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, ← inv_pow]
  ring

/-- **The derivative of the bound along the scale.** -/
theorem superR_hasDerivAt (blk : I → V) (c μ : ℝ) (X : Finset V) (m : V → ℕ) (τ : V → ℝ)
    {t : ℝ} (ht : ∀ a ∈ X, 1 - μ * (t * τ a) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ superR blk c μ X m (fun a ↦ s * τ a))
      (∑ a ∈ X, μ * τ a * (((m a : ℝ) + 1) * (1 - μ * (t * τ a))⁻¹ *
        superR blk c μ X m (fun y ↦ t * τ y))) t := by
  have hf : ∀ a ∈ X, HasDerivAt
      (fun s : ℝ ↦ blockC blk c a (m a) * ((1 - μ * (s * τ a))⁻¹) ^ (m a + 1))
      (blockC blk c a (m a) * (((m a : ℝ) + 1) * (μ * τ a) * (1 - μ * (t * τ a))⁻¹ *
        ((1 - μ * (t * τ a))⁻¹) ^ (m a + 1))) t := fun a ha ↦
    (hasDerivAt_invOneSub_pow μ (τ a) (m a) (ht a ha)).const_mul _
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have e : superR blk c μ X m (fun y ↦ t * τ y) =
      (∏ j ∈ X.erase a, blockC blk c j (m j) * ((1 - μ * (t * τ j))⁻¹) ^ (m j + 1)) *
        (blockC blk c a (m a) * ((1 - μ * (t * τ a))⁻¹) ^ (m a + 1)) :=
    (Finset.prod_erase_mul X
      (fun j ↦ blockC blk c j (m j) * ((1 - μ * (t * τ j))⁻¹) ^ (m j + 1)) ha).symm
  rw [e, smul_eq_mul]
  ring

/-- The bound at the scales `clamp01 t τ` is continuous in `t`. -/
theorem continuous_superR_clamp (blk : I → V) (c : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (X : Finset V) (m : V → ℕ) {τ : V → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1) :
    Continuous fun t : ℝ ↦ superR blk c μ X m (fun a ↦ clamp01 t * τ a) := by
  change Continuous fun t : ℝ ↦
    ∏ a ∈ X, blockC blk c a (m a) * ((1 - μ * (clamp01 t * τ a))⁻¹) ^ (m a + 1)
  refine continuous_finsetProd _ fun a _ ↦ continuous_const.mul (Continuous.pow ?_ _)
  refine Continuous.inv₀ (f := fun t : ℝ ↦ 1 - μ * (clamp01 t * τ a)) ?_ fun t ↦ ?_
  · exact continuous_const.sub (continuous_const.mul (continuous_clamp01.mul continuous_const))
  · exact (oneSubMul_pos hμ0 hμ1 (mul_le_one_of_unit (clamp01_le_one t) (hτ0 a) (hτ1 a))).ne'

/-- The term of the links that leave the block `a` is continuous in the scale. -/
theorem continuous_linkIntegrand (blk : I → V) (c : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (X : Finset V) (m : V → ℕ) {τ : V → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1)
    (a : V) :
    Continuous fun t : ℝ ↦ ((m a : ℝ) + 1) * (1 - μ * (clamp01 t * τ a))⁻¹ *
      superR blk c μ X m (fun y ↦ clamp01 t * τ y) := by
  refine (continuous_const.mul ?_).mul (continuous_superR_clamp blk c hμ0 hμ1 X m hτ0 hτ1)
  refine Continuous.inv₀ (f := fun t : ℝ ↦ 1 - μ * (clamp01 t * τ a)) ?_ fun t ↦ ?_
  · exact continuous_const.sub (continuous_const.mul (continuous_clamp01.mul continuous_const))
  · exact (oneSubMul_pos hμ0 hμ1 (mul_le_one_of_unit (clamp01_le_one t) (hτ0 a) (hτ1 a))).ne'

/-- The integral over the scale of the term of the links that leave the block `a`. -/
def linkInt (blk : I → V) (c μ : ℝ) (X : Finset V) (m : V → ℕ) (τ : V → ℝ) (a : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((m a : ℝ) + 1) * (1 - μ * (clamp01 t * τ a))⁻¹ *
    superR blk c μ X m (fun y ↦ clamp01 t * τ y)

/-- The integral of the term of the links that leave a block is nonnegative. -/
theorem linkInt_nonneg (blk : I → V) {c μ : ℝ} (hc : 0 < c) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (X : Finset V) (m : V → ℕ) {τ : V → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1)
    (a : V) : 0 ≤ linkInt blk c μ X m τ a := by
  unfold linkInt
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  have h1 : ∀ y, clamp01 t * τ y ≤ 1 := fun y ↦
    mul_le_one_of_unit (clamp01_le_one t) (hτ0 y) (hτ1 y)
  exact mul_nonneg (mul_nonneg (by positivity)
    (inv_nonneg.mpr (oneSubMul_pos hμ0 hμ1 (h1 a)).le)) (superR_nonneg blk hc hμ0 hμ1 X m h1)

/-- **The integral over the scale of the derivative of the bound.** -/
theorem superR_ftc (blk : I → V) (c : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (X : Finset V)
    (m : V → ℕ) {τ : V → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1) :
    ∫ t in (0 : ℝ)..1, ∑ a ∈ X, μ * τ a * (((m a : ℝ) + 1) *
        (1 - μ * (clamp01 t * τ a))⁻¹ * superR blk c μ X m (fun y ↦ clamp01 t * τ y)) =
      superR blk c μ X m τ - superR blk c μ X m (fun _ ↦ 0) := by
  have hcont : Continuous fun t : ℝ ↦ ∑ a ∈ X, μ * τ a * (((m a : ℝ) + 1) *
      (1 - μ * (clamp01 t * τ a))⁻¹ * superR blk c μ X m (fun y ↦ clamp01 t * τ y)) :=
    continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_linkIntegrand blk c hμ0 hμ1 X m hτ0 hτ1 a)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ superR blk c μ X m (fun a ↦ s * τ a))
        (∑ a ∈ X, μ * τ a * (((m a : ℝ) + 1) * (1 - μ * (clamp01 t * τ a))⁻¹ *
          superR blk c μ X m (fun y ↦ clamp01 t * τ y))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [clamp01_of_mem ht.1 ht.2]
    exact superR_hasDerivAt blk c μ X m τ fun a _ ↦
      (oneSubMul_pos hμ0 hμ1 (mul_le_one_of_unit ht.2 (hτ0 a) (hτ1 a))).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (μ := volume) hcont 0 1)
  simp only [one_mul, zero_mul] at h
  exact h

/-- **The sum over the blocks of the integrals of the terms of the links is the increase of
    the bound from the scales `0` to the scales `τ`.** -/
theorem sum_mul_linkInt (blk : I → V) (c : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (X : Finset V) (m : V → ℕ) {τ : V → ℝ} (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1) :
    ∑ a ∈ X, μ * τ a * linkInt blk c μ X m τ a =
      superR blk c μ X m τ - superR blk c μ X m (fun _ ↦ 0) := by
  have hci : ∀ a : V, Continuous fun t : ℝ ↦ μ * τ a * (((m a : ℝ) + 1) *
      (1 - μ * (clamp01 t * τ a))⁻¹ * superR blk c μ X m (fun y ↦ clamp01 t * τ y)) :=
    fun a ↦ continuous_const.mul (continuous_linkIntegrand blk c hμ0 hμ1 X m hτ0 hτ1 a)
  rw [← superR_ftc blk c hμ0 hμ1 X m hτ0 hτ1, intervalIntegral.integral_finsetSum fun a _ ↦
    Continuous.intervalIntegrable (μ := volume) (hci a) 0 1]
  exact Finset.sum_congr rfl fun a _ ↦ (intervalIntegral.integral_const_mul (μ * τ a) _).symm

/-- The weight of a new block in the row sums of the couplings. -/
def linkWt (blk : I → V) (c μ : ℝ) (Bg : V → ℝ) (kg : V → ℕ) (b : V) : ℝ :=
  Bg b * (blockC blk c b (kg b + 1) * ((1 - μ)⁻¹) ^ (kg b + 2))

/-- The weight of a new block is nonnegative. -/
theorem linkWt_nonneg (blk : I → V) {c μ : ℝ} (hc : 0 < c) (hμ1 : μ < 1)
    {g : V → (I → ℝ) → ℝ} {Bg : V → ℝ} {kg : V → ℕ}
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) (b : V) :
    0 ≤ linkWt blk c μ Bg kg b := by
  unfold linkWt
  exact mul_nonneg (factorBound_nonneg blk hBg b) (mul_nonneg (blockC_pos blk hc b _).le
    (pow_nonneg (inv_nonneg.mpr (by linarith)) _))

/-- **The integral over the scale of a function bounded by the bound after a link.** -/
theorem link_integral_le (blk : I → V) (c : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {X : Finset V} {a b : V} (ha : a ∈ X) (hb : b ∉ X) (m : V → ℕ) (k : ℕ) {τ : V → ℝ}
    (hτ0 : ∀ y, 0 ≤ τ y) (hτ1 : ∀ y, τ y ≤ 1) {G : ℝ → ℝ} (hG : Continuous G) {β' : ℝ}
    (hle : ∀ t : ℝ, G t ≤ β' * superR blk c μ (insert b X) (linkExp m a b k)
      (fun y ↦ if y = b then 1 else clamp01 t * τ y)) :
    ∫ t in (0 : ℝ)..1, G t ≤
      β' * (blockC blk c b (k + 1) * ((1 - μ)⁻¹) ^ (k + 2) *
        ((4 / c) * linkInt blk c μ X m τ a)) := by
  have hpt : ∀ t : ℝ, G t ≤ β' * (blockC blk c b (k + 1) * ((1 - μ)⁻¹) ^ (k + 2) *
      ((4 / c) * (((m a : ℝ) + 1) * (1 - μ * (clamp01 t * τ a))⁻¹ *
        superR blk c μ X m (fun y ↦ clamp01 t * τ y)))) := fun t ↦
    (hle t).trans (le_of_eq (by
      rw [superR_insert_link blk c μ ha hb m k (clamp01 t) τ]
      ring))
  have hcont : Continuous fun t : ℝ ↦ β' * (blockC blk c b (k + 1) * ((1 - μ)⁻¹) ^ (k + 2) *
      ((4 / c) * (((m a : ℝ) + 1) * (1 - μ * (clamp01 t * τ a))⁻¹ *
        superR blk c μ X m (fun y ↦ clamp01 t * τ y)))) :=
    continuous_const.mul (continuous_const.mul (continuous_const.mul
      (continuous_linkIntegrand blk c hμ0 hμ1 X m hτ0 hτ1 a)))
  refine (intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (μ := volume) hG 0 1)
    (Continuous.intervalIntegrable (μ := volume) hcont 0 1) fun t _ ↦ hpt t).trans
    (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

/-- The bound with the increase is at most the bound, once the value at which the expansion
    stops is at most `β` times the product of the constants of the blocks. -/
theorem sharp_le_weak (blk : I → V) {c μ x D : ℝ} (hc : 0 < c) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hsmall : x * (4 / c) * D ≤ μ) (X : Finset V) (m : V → ℕ) {τ : V → ℝ}
    (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1) {β s : ℝ} (hβ : 0 ≤ β)
    (hs : s ≤ β * ∏ a ∈ X, blockC blk c a (m a)) :
    s + β * (x * (4 / c) * D / μ) *
        (superR blk c μ X m τ - superR blk c μ X m fun _ ↦ 0) ≤
      β * superR blk c μ X m τ := by
  have h1 : ∏ a ∈ X, blockC blk c a (m a) ≤ superR blk c μ X m τ :=
    superR_zero_le blk hc hμ0.le hμ1 X m hτ0 hτ1
  have hr : x * (4 / c) * D / μ ≤ 1 := (div_le_one hμ0).mpr hsmall
  rw [superR_zero blk c μ X m]
  have h2 : β * (x * (4 / c) * D / μ) *
      (superR blk c μ X m τ - ∏ a ∈ X, blockC blk c a (m a)) ≤
      β * (superR blk c μ X m τ - ∏ a ∈ X, blockC blk c a (m a)) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hβ hr) (sub_nonneg.mpr h1)
  linarith

/-- The absolute values of the entries of `H` between two different blocks. -/
def offBlock (blk : I → V) (H : Matrix I I ℝ) : Matrix I I ℝ :=
  fun u w ↦ if blk u = blk w then 0 else |H u w|

end BlockNorms

/-! ## Section 4. Integrals of products of functions of the single coordinates -/

section GaussProducts

variable {I : Type*} [Fintype I]

/-- The integral of a product of functions `exp (-(b i) (v i)²)` of the single coordinates. -/
theorem integral_exp_neg_diag (b : I → ℝ) :
    ∫ v : I → ℝ, ∏ i, Real.exp (-(b i) * (v i) ^ 2) = ∏ i, Real.sqrt (Real.pi / b i) :=
  (MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (i : I) (y : ℝ) ↦ Real.exp (-(b i) * y ^ 2))).trans
    (Finset.prod_congr rfl fun i _ ↦ integral_gaussian (b i))

/-- A product of functions `exp (-(b i) (v i)²)` of the single coordinates is integrable. -/
theorem integrable_exp_neg_diag {b : I → ℝ} (hb : ∀ i, 0 < b i) :
    Integrable fun v : I → ℝ ↦ ∏ i, Real.exp (-(b i) * (v i) ^ 2) :=
  MeasureTheory.Integrable.fintype_prod
    (f := fun (i : I) (y : ℝ) ↦ Real.exp (-(b i) * y ^ 2))
    (μ := fun _ ↦ (volume : Measure ℝ)) fun i ↦ integrable_exp_neg_mul_sq (hb i)

end GaussProducts

section Weights

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The square norm of a vector that is `v` on `U` and `0` outside. -/
theorem sum_sq_maskTo (U : Finset I) (v : I → ℝ) :
    ∑ i, (maskTo U v i) ^ 2 = ∑ i ∈ U, (v i) ^ 2 := by
  have h1 : ∑ i ∈ U, (maskTo U v i) ^ 2 = ∑ i, (maskTo U v i) ^ 2 :=
    Finset.sum_subset (Finset.subset_univ U) fun i _ hi ↦ by
      rw [maskTo_out U v hi]
      norm_num
  rw [← h1]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [maskTo_in U v hi]

/-- A product of functions of the single coordinates, with the rate `a` on `U` and the rate `b`
    outside. -/
theorem prod_exp_neg_diag_eq (U : Finset I) (a b : ℝ) (v : I → ℝ) :
    ∏ i, Real.exp (-(if i ∈ U then a else b) * (v i) ^ 2) =
      Real.exp (-a * ∑ i ∈ U, (v i) ^ 2) * Real.exp (-b * ∑ i ∈ Uᶜ, (v i) ^ 2) := by
  have h1 : ∑ i, -(if i ∈ U then a else b) * (v i) ^ 2 =
      -a * ∑ i ∈ U, (v i) ^ 2 + -b * ∑ i ∈ Uᶜ, (v i) ^ 2 := by
    rw [← Finset.sum_add_sum_compl U, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_compl.mp hi)]
  rw [← Real.exp_sum, h1, Real.exp_add]

/-- The normalisation is a product over the coordinates. -/
theorem gaussNorm_eq_prod : gaussNorm I = ∏ _i : I, Real.sqrt (Real.pi / (1 / 2)) := by
  have h : gaussNorm I = ∫ v : I → ℝ, ∏ i, Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2) := by
    unfold gaussNorm
    simp only [quadFormMat_one, Finset.mul_sum, Real.exp_sum]
  rw [h]
  exact integral_exp_neg_diag fun _ ↦ (1 / 2 : ℝ)

/-- **The integral of the weight with the rate `c/4` on `U` and the rate `1/2` outside,
    divided by the normalisation, is `√(2/c)` to the number of the coordinates of `U`.** -/
theorem gauss_ratio_eq {c : ℝ} (hc : 0 < c) (U : Finset I) :
    (∫ v : I → ℝ, ∏ i, Real.exp (-(if i ∈ U then c / 4 else 1 / 2) * (v i) ^ 2)) /
        gaussNorm I = ∏ _i ∈ U, Real.sqrt (2 / c) := by
  have hfac : ∀ i : I, Real.sqrt (Real.pi / (if i ∈ U then c / 4 else (1 / 2 : ℝ))) /
      Real.sqrt (Real.pi / (1 / 2)) = if i ∈ U then Real.sqrt (2 / c) else 1 := by
    intro i
    have h2 : (0 : ℝ) < Real.sqrt (Real.pi / (1 / 2)) := Real.sqrt_pos.mpr (by positivity)
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi, ite_eq_left hi,
        ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.pi / (c / 4))]
      congr 1
      rw [div_eq_iff (by positivity : Real.pi / (1 / 2) ≠ 0),
        div_eq_iff (by positivity : c / 4 ≠ 0)]
      have e2 : 2 / c * (Real.pi / (1 / 2)) * (c / 4) = Real.pi * (c / c) := by ring
      rw [e2, div_self hc.ne', mul_one]
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact div_self h2.ne'
  calc (∫ v : I → ℝ, ∏ i, Real.exp (-(if i ∈ U then c / 4 else 1 / 2) * (v i) ^ 2)) /
        gaussNorm I
      = (∏ i, Real.sqrt (Real.pi / (if i ∈ U then c / 4 else (1 / 2 : ℝ)))) /
          ∏ _i : I, Real.sqrt (Real.pi / (1 / 2)) := by
        rw [integral_exp_neg_diag fun i ↦ if i ∈ U then c / 4 else (1 / 2 : ℝ),
          gaussNorm_eq_prod]
    _ = ∏ i, (if i ∈ U then Real.sqrt (2 / c) else 1) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ hfac i
    _ = ∏ _i ∈ U, Real.sqrt (2 / c) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]

end Weights

/-! ## Section 5. The value at which the expansion stops -/

section Activities

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [DecidableEq V]

/-- The integrand of the value at which the expansion stops, against the product of the
    functions of the single coordinates. -/
theorem blockDom_mul_weight_le (blk : I → V) (X : Finset V) {F : (I → ℝ) → ℝ} {m : V → ℕ}
    {β c Λ : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (hF : BlockDom blk X m β F) {K : Matrix I I ℝ}
    (hK : Adm c Λ K) (v : I → ℝ) :
    |F v * Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v)| ≤
      β * (∏ a ∈ X, polyGaussConst c (m a)) *
        ∏ i, Real.exp (-(if i ∈ coords blk X then c / 4 else 1 / 2) * (v i) ^ 2) := by
  have hq : c * (∑ i ∈ coords blk X, (v i) ^ 2) + ∑ i ∈ (coords blk X)ᶜ, (v i) ^ 2 ≤
      quadFormMat (pinchId (coords blk X) K) v := by
    rw [quadFormMat_pinchId, quadFormMat_one, sum_sq_maskTo]
    have h1 := hK.coer (maskTo (coords blk X) v)
    rw [sum_sq_maskTo] at h1
    linarith
  have hP : 0 ≤ ∏ a ∈ X, (1 + bsq blk a v) ^ (m a) :=
    Finset.prod_nonneg fun a _ ↦ pow_nonneg (by linarith [bsq_nonneg blk a v]) _
  have hE : Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v) ≤
      Real.exp (-(c / 2) * ∑ i ∈ coords blk X, (v i) ^ 2) *
        Real.exp (-(1 / 2) * ∑ i ∈ (coords blk X)ᶜ, (v i) ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 := prod_pow_mul_exp_le blk X m hc v
  rw [← sum_sq_coords blk X v] at h3
  rw [abs_mul, abs_of_pos (Real.exp_pos _), prod_exp_neg_diag_eq]
  calc |F v| * Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v)
      ≤ β * (∏ a ∈ X, (1 + bsq blk a v) ^ (m a)) *
          (Real.exp (-(c / 2) * ∑ i ∈ coords blk X, (v i) ^ 2) *
            Real.exp (-(1 / 2) * ∑ i ∈ (coords blk X)ᶜ, (v i) ^ 2)) :=
        mul_le_mul (hF v) hE (Real.exp_pos _).le (mul_nonneg hβ hP)
    _ = β * ((∏ a ∈ X, (1 + bsq blk a v) ^ (m a)) *
          Real.exp (-(c / 2) * ∑ i ∈ coords blk X, (v i) ^ 2)) *
            Real.exp (-(1 / 2) * ∑ i ∈ (coords blk X)ᶜ, (v i) ^ 2) := by ring
    _ ≤ β * ((∏ a ∈ X, polyGaussConst c (m a)) *
          Real.exp (-(c / 4) * ∑ i ∈ coords blk X, (v i) ^ 2)) *
            Real.exp (-(1 / 2) * ∑ i ∈ (coords blk X)ᶜ, (v i) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hβ) (Real.exp_pos _).le
    _ = β * (∏ a ∈ X, polyGaussConst c (m a)) *
          (Real.exp (-(c / 4) * ∑ i ∈ coords blk X, (v i) ^ 2) *
            Real.exp (-(1 / 2) * ∑ i ∈ (coords blk X)ᶜ, (v i) ^ 2)) := by ring

/-- **THE VALUE AT WHICH THE EXPANSION STOPS IS AT MOST `β` TIMES THE PRODUCT OF THE CONSTANTS
    OF THE BLOCKS OF THE CLUSTER.** For `F` with `|F v| ≤ β ∏ a ∈ X, (1 + ‖v_a‖²) ^ (m a)` and
    an admitted matrix `K`. -/
theorem abs_stopVal_le_of_blockDom (blk : I → V) (X : Finset V) {F : (I → ℝ) → ℝ}
    {m : V → ℕ} {β c Λ : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (hF : BlockDom blk X m β F)
    {K : Matrix I I ℝ} (hK : Adm c Λ K) :
    |stopVal blk X F K| ≤ β * ∏ a ∈ X, blockC blk c a (m a) := by
  have hN : 0 < gaussNorm I := gaussNorm_pos
  have hw : ∀ i : I, 0 < (if i ∈ coords blk X then c / 4 else (1 / 2 : ℝ)) := fun i ↦ by
    split_ifs
    · positivity
    · norm_num
  have hint := integrable_exp_neg_diag hw
  have h1 : |∫ v : I → ℝ, F v *
      Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v)| ≤
      ∫ v : I → ℝ, β * (∏ a ∈ X, polyGaussConst c (m a)) *
        ∏ i, Real.exp (-(if i ∈ coords blk X then c / 4 else 1 / 2) * (v i) ^ 2) := by
    have h := MeasureTheory.norm_integral_le_of_norm_le
      (f := fun v : I → ℝ ↦ F v *
        Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v))
      (hint.const_mul (β * ∏ a ∈ X, polyGaussConst c (m a)))
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs]
        exact blockDom_mul_weight_le blk X hc hβ hF hK v)
    rwa [Real.norm_eq_abs] at h
  have hratio : (∫ v : I → ℝ, ∏ i,
      Real.exp (-(if i ∈ coords blk X then c / 4 else 1 / 2) * (v i) ^ 2)) =
      (∏ _i ∈ coords blk X, Real.sqrt (2 / c)) * gaussNorm I :=
    (div_eq_iff hN.ne').mp (gauss_ratio_eq hc (coords blk X))
  have hprod : ∏ a ∈ X, blockC blk c a (m a) =
      (∏ a ∈ X, polyGaussConst c (m a)) * ∏ _i ∈ coords blk X, Real.sqrt (2 / c) := by
    unfold blockC
    rw [Finset.prod_mul_distrib, prod_coords_eq_prod_blocks blk X fun _ ↦ Real.sqrt (2 / c)]
  rw [integral_const_mul, hratio] at h1
  unfold stopVal
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, hprod]
  calc |∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v)|
      ≤ β * (∏ a ∈ X, polyGaussConst c (m a)) *
          ((∏ _i ∈ coords blk X, Real.sqrt (2 / c)) * gaussNorm I) := h1
    _ = β * ((∏ a ∈ X, polyGaussConst c (m a)) * ∏ _i ∈ coords blk X, Real.sqrt (2 / c)) *
          gaussNorm I := by ring

/-! ## Section 6. The entries of the matrix along the expansion -/

/-- **The entries of the matrix after the scaling**: between the cluster with the new block and
    the other blocks, and between two different other blocks. -/
theorem scaleCross_bounds (blk : I → V) {X : Finset V} {b : V} (hb : b ∉ X)
    {K J : Matrix I I ℝ} {τ : V → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hK2 : ∀ u w, blk u ∈ X → blk w ∉ X → |K u w| ≤ τ (blk u) * J u w)
    (hK3 : ∀ u w, blk u ∉ X → blk w ∉ X → blk u ≠ blk w → |K u w| ≤ J u w) :
    (∀ u w, blk u ∈ insert b X → blk w ∉ insert b X →
        |scaleCross (coords blk X) s K u w| ≤
          (if blk u = b then 1 else s * τ (blk u)) * J u w) ∧
      ∀ u w, blk u ∉ insert b X → blk w ∉ insert b X → blk u ≠ blk w →
        |scaleCross (coords blk X) s K u w| ≤ J u w := by
  refine ⟨fun u w hu hw ↦ ?_, fun u w hu hw hne ↦ ?_⟩
  · have hwX : blk w ∉ X := fun h ↦ hw (Finset.mem_insert_of_mem h)
    have hwb : blk w ≠ b := fun h ↦ hw (by
      rw [h]
      exact Finset.mem_insert_self b X)
    rcases Finset.mem_insert.mp hu with hub | huX
    · have huX : blk u ∉ X := fun h ↦ hb (hub ▸ h)
      have hiff : u ∈ coords blk X ↔ w ∈ coords blk X :=
        ⟨fun h ↦ absurd (mem_coords.mp h) huX, fun h ↦ absurd (mem_coords.mp h) hwX⟩
      rw [ite_eq_left hub, one_mul, scaleCross_same _ _ _ hiff]
      exact hK3 u w huX hwX fun h ↦ hwb (h.symm.trans hub)
    · have hne : blk u ≠ b := fun h ↦ hb (h ▸ huX)
      have hnot : ¬(u ∈ coords blk X ↔ w ∈ coords blk X) := fun h ↦
        hwX (mem_coords.mp (h.mp (mem_coords.mpr huX)))
      rw [ite_eq_right hne, scaleCross_cross _ _ _ hnot, abs_mul, abs_of_nonneg hs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK2 u w huX hwX) hs
  · have huX : blk u ∉ X := fun h ↦ hu (Finset.mem_insert_of_mem h)
    have hwX : blk w ∉ X := fun h ↦ hw (Finset.mem_insert_of_mem h)
    have hiff : u ∈ coords blk X ↔ w ∈ coords blk X :=
      ⟨fun h ↦ absurd (mem_coords.mp h) huX, fun h ↦ absurd (mem_coords.mp h) hwX⟩
    rw [scaleCross_same _ _ _ hiff]
    exact hK3 u w huX hwX hne

/-! ## Section 7. The first level of the recursion, summed over the sets of blocks -/

/-- **THE FIRST LEVEL OF THE RECURSION, SUMMED OVER THE SETS OF BLOCKS.** The sum over the
    subsets `Y` of `W` of `x ^ |Y|` times the absolute value of the activity of `X` joined to
    `Y` is at most the value at which the expansion stops, plus the sum over the links from a
    coordinate `u` of `X` to a coordinate `w` of a block `b` of `W` of `|K u w|` times `x`
    times the integral over the scale of the same sum for the cluster `insert b X` and the set
    `W` without `b`. -/
theorem sum_abs_act_succ_le (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (X W : Finset V) {F : (I → ℝ) → ℝ} (hF : PolyGrowth F) {K : Matrix I I ℝ}
    (hK : Adm c Λ K) :
    ∑ Y ∈ W.powerset, x ^ Y.card * |act blk g (n + 1) X F K Y| ≤
      |stopVal blk X F K| + ∑ b ∈ W, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        |K u w| * (x * ∫ t in (0 : ℝ)..1, ∑ Y' ∈ (W.erase b).powerset, x ^ Y'.card *
          |act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) Y'|) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V → Finset V → ℝ, ∀ b Y', ψ b Y' =
      x ^ (Y'.card + 1) * ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        |K u w| * ∫ t in (0 : ℝ)..1, |act blk g n (insert b X) (pairFactor F g b u w)
          (scaleCross (coords blk X) (clamp01 t) K) Y'| := ⟨_, fun _ _ ↦ rfl⟩
  have key : ∀ Y ∈ W.powerset, x ^ Y.card * |act blk g (n + 1) X F K Y| ≤
      (if Y = ∅ then |stopVal blk X F K| else 0) + ∑ b ∈ Y, ψ b (Y.erase b) := by
    intro Y _
    by_cases hY0 : Y = ∅
    · subst hY0
      rw [ite_eq_left rfl, Finset.card_empty, pow_zero, one_mul, act_succ_empty, Finset.sum_empty]
      exact (add_zero _).ge
    · rw [ite_eq_right hY0, zero_add, act_succ_of_ne hY0]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (pow_nonneg hx _)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [hψ, Finset.card_erase_add_one hb]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (abs_nonneg _)
  have hδ : ∑ Y ∈ W.powerset, (if Y = ∅ then |stopVal blk X F K| else 0) =
      |stopVal blk X F K| :=
    (Finset.sum_eq_single_of_mem (∅ : Finset V) (Finset.empty_mem_powerset W)
      fun Y _ hY ↦ ite_eq_right hY).trans (ite_eq_left rfl)
  have hfirst : ∑ Y ∈ W.powerset, x ^ Y.card * |act blk g (n + 1) X F K Y| ≤
      |stopVal blk X F K| + ∑ b ∈ W, ∑ Y' ∈ (W.erase b).powerset, ψ b Y' := by
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_add_distrib, hδ]
    exact (add_le_add_iff_left _).mpr (sum_erase_powerset_eq W ψ).ge
  refine hfirst.trans ((add_le_add_iff_left _).mpr (Finset.sum_le_sum fun b _ ↦ le_of_eq ?_))
  have e1 : ∑ Y' ∈ (W.erase b).powerset, ψ b Y' =
      ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, |K u w| *
        ∑ Y' ∈ (W.erase b).powerset, (∫ t in (0 : ℝ)..1,
          |act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) Y'|) * x ^ (Y'.card + 1) := by
    refine Eq.trans ?_ (triple_sum_reorder (coords blk X) (coords blk {b})
      (W.erase b).powerset (fun u w ↦ |K u w|)
      (fun u w Y' ↦ ∫ t in (0 : ℝ)..1, |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'|)
      (fun Y' ↦ x ^ (Y'.card + 1))).symm
    refine Finset.sum_congr rfl fun Y' _ ↦ ?_
    rw [hψ]
    exact mul_comm _ _
  rw [e1]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  have hcontB : ∀ Y' : Finset V, Continuous fun t : ℝ ↦ x ^ Y'.card *
      |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'| := fun Y' ↦
    continuous_const.mul ((act_bound_and_continuous blk g hg hc hc1 hΛ n (insert b X)
      (pairFactor F g b u w) Y' (polyGrowth_pairFactor hF (hg.poly b) u w)).2
      (fun t ↦ scaleCross (coords blk X) (clamp01 t) K)
      (continuous_scaleCross_path _ continuous_const continuous_clamp01)
      (fun t ↦ adm_scaleCross hK _ (clamp01_nonneg t) (clamp01_le_one t))).abs
  rw [intervalIntegral.integral_finsetSum fun Y' _ ↦
    Continuous.intervalIntegrable (μ := volume) (hcontB Y') 0 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y' _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-! ## Section 8. The bound of the sum of the activities, by induction on the depth -/

/-- The bound of the sum of the activities at the depth `n`: for every cluster `X`, every set
    `W` of at most `n` blocks disjoint from `X`, every measurable `F` of polynomial growth
    bounded on `X` with the exponents `m` and the constant `β`, every admitted matrix `K` whose
    entries from `X` to the other blocks are at most `τ (blk u) J u w` and whose entries
    between two different other blocks are at most `J u w`. -/
def ActBound (blk : I → V) (g : V → (I → ℝ) → ℝ) (c Λ : ℝ) (J : Matrix I I ℝ)
    (μ x D : ℝ) (n : ℕ) : Prop :=
  ∀ (X W : Finset V) (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) (m : V → ℕ) (τ : V → ℝ)
    (β : ℝ), Disjoint X W → W.card ≤ n → PolyGrowth F → Adm c Λ K → 0 ≤ β →
    BlockDom blk X m β F → (∀ a, 0 ≤ τ a) → (∀ a, τ a ≤ 1) →
    (∀ u w, blk u ∈ X → blk w ∉ X → |K u w| ≤ τ (blk u) * J u w) →
    (∀ u w, blk u ∉ X → blk w ∉ X → blk u ≠ blk w → |K u w| ≤ J u w) →
    ∑ Y ∈ W.powerset, x ^ Y.card * |act blk g n X F K Y| ≤
      |stopVal blk X F K| + β * (x * (4 / c) * D / μ) *
        (superR blk c μ X m τ - superR blk c μ X m fun _ ↦ 0)

/-- **The term of one link**, from the bound at the depth `n`. -/
theorem actBound_link (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (Bg : V → ℝ) (kg : V → ℕ)
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) (J : Matrix I I ℝ)
    (hJ : ∀ u w, 0 ≤ J u w) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 ≤ x)
    (hsmall : x * (4 / c) * D ≤ μ) {n : ℕ} (ih : ActBound blk g c Λ J μ x D n)
    {X W : Finset V} {F : (I → ℝ) → ℝ} {K : Matrix I I ℝ} {m : V → ℕ} {τ : V → ℝ} {β : ℝ}
    (hXW : Disjoint X W) (hW : W.card ≤ n + 1) (hF : PolyGrowth F) (hK : Adm c Λ K)
    (hβ : 0 ≤ β) (hdom : BlockDom blk X m β F) (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1)
    (hK2 : ∀ u w, blk u ∈ X → blk w ∉ X → |K u w| ≤ τ (blk u) * J u w)
    (hK3 : ∀ u w, blk u ∉ X → blk w ∉ X → blk u ≠ blk w → |K u w| ≤ J u w)
    {b : V} (hb : b ∈ W) {u w : I} (hu : u ∈ coords blk X) (hw : w ∈ coords blk {b}) :
    |K u w| * (x * ∫ t in (0 : ℝ)..1, ∑ Y' ∈ (W.erase b).powerset, x ^ Y'.card *
      |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'|) ≤
      τ (blk u) * J u w * (x * (β * (linkWt blk c μ Bg kg b *
        ((4 / c) * linkInt blk c μ X m τ (blk u))))) := by
  have hbX : b ∉ X := fun h ↦ Finset.disjoint_left.mp hXW h hb
  have huX : blk u ∈ X := mem_coords.mp hu
  have hwb : blk w = b := mem_coords_singleton.mp hw
  have hwX : blk w ∉ X := fun h ↦ hbX (hwb ▸ h)
  have hPF : PolyGrowth (pairFactor F g b u w) := polyGrowth_pairFactor hF (hg.poly b) u w
  have hβ' : 0 ≤ β * Bg b := mul_nonneg hβ (factorBound_nonneg blk hBg b)
  have hdom' : BlockDom blk (insert b X) (linkExp m (blk u) b (kg b)) (β * Bg b)
      (pairFactor F g b u w) := blockDom_pairFactor blk hβ hdom huX hwb hbX (hBg b)
  have hcontA : ∀ Y' : Finset V, Continuous fun t : ℝ ↦ x ^ Y'.card *
      |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'| := fun Y' ↦
    continuous_const.mul ((act_bound_and_continuous blk g hg hc hc1 hΛ n (insert b X)
      (pairFactor F g b u w) Y' hPF).2
      (fun t ↦ scaleCross (coords blk X) (clamp01 t) K)
      (continuous_scaleCross_path _ continuous_const continuous_clamp01)
      (fun t ↦ adm_scaleCross hK _ (clamp01_nonneg t) (clamp01_le_one t))).abs
  have hchild : ∀ t : ℝ, ∑ Y' ∈ (W.erase b).powerset, x ^ Y'.card *
      |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'| ≤
      β * Bg b * superR blk c μ (insert b X) (linkExp m (blk u) b (kg b))
        (fun y ↦ if y = b then 1 else clamp01 t * τ y) := by
    intro t
    have hadm : Adm c Λ (scaleCross (coords blk X) (clamp01 t) K) :=
      adm_scaleCross hK _ (clamp01_nonneg t) (clamp01_le_one t)
    have hτ0' : ∀ y, 0 ≤ (if y = b then (1 : ℝ) else clamp01 t * τ y) := fun y ↦ by
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg (clamp01_nonneg t) (hτ0 y)
    have hτ1' : ∀ y, (if y = b then (1 : ℝ) else clamp01 t * τ y) ≤ 1 := fun y ↦ by
      split_ifs
      · exact le_refl 1
      · exact mul_le_one_of_unit (clamp01_le_one t) (hτ0 y) (hτ1 y)
    obtain ⟨h2', h3'⟩ := scaleCross_bounds blk hbX (clamp01_nonneg t) hK2 hK3
    have hcard : (W.erase b).card ≤ n := by
      rw [Finset.card_erase_of_mem hb]
      omega
    have hsharp := ih (insert b X) (W.erase b) (pairFactor F g b u w)
      (scaleCross (coords blk X) (clamp01 t) K) (linkExp m (blk u) b (kg b))
      (fun y ↦ if y = b then 1 else clamp01 t * τ y) (β * Bg b)
      (Finset.disjoint_insert_left.mpr
        ⟨Finset.notMem_erase b W, hXW.mono_right (Finset.erase_subset b W)⟩)
      hcard hPF hadm hβ' hdom' hτ0' hτ1' h2' h3'
    exact hsharp.trans (sharp_le_weak blk hc hμ0 hμ1 hsmall (insert b X)
      (linkExp m (blk u) b (kg b)) hτ0' hτ1' hβ'
      (abs_stopVal_le_of_blockDom blk (insert b X) hc hβ' hdom' hadm))
  have hint := link_integral_le blk c hμ0.le hμ1 huX hbX m (kg b) hτ0 hτ1
    (continuous_finsetSum (W.erase b).powerset fun Y' _ ↦ hcontA Y') hchild
  have hint0 : 0 ≤ ∫ t in (0 : ℝ)..1, ∑ Y' ∈ (W.erase b).powerset, x ^ Y'.card *
      |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'| :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      Finset.sum_nonneg fun Y' _ ↦ mul_nonneg (pow_nonneg hx _) (abs_nonneg _)
  have hint' : (∫ t in (0 : ℝ)..1, ∑ Y' ∈ (W.erase b).powerset, x ^ Y'.card *
      |act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'|) ≤
      β * (linkWt blk c μ Bg kg b * ((4 / c) * linkInt blk c μ X m τ (blk u))) := by
    refine hint.trans (le_of_eq ?_)
    unfold linkWt
    ring
  exact mul_le_mul (hK2 u w huX hwX) (mul_le_mul_of_nonneg_left hint' hx)
    (mul_nonneg hx hint0) (mul_nonneg (hτ0 _) (hJ u w))

/-- The bound of the sum of the activities at the depth `0`. -/
theorem actBound_zero (blk : I → V) (g : V → (I → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) (Λ : ℝ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    (J : Matrix I I ℝ) (hJ : ∀ u w, 0 ≤ J u w) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w, J u w * linkWt blk c μ Bg kg (blk w) ≤ D) :
    ActBound blk g c Λ J μ x D 0 := by
  intro X W F K m τ β _ hW _ _ hβ _ hτ0 hτ1 _ _
  have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hW)
  subst hW0
  rw [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
    act_zero]
  have h1 := superR_zero_le blk hc hμ0.le hμ1 X m hτ0 hτ1
  rw [← superR_zero blk c μ X m] at h1
  have h2 : 0 ≤ β * (x * (4 / c) * D / μ) *
      (superR blk c μ X m τ - superR blk c μ X m fun _ ↦ 0) := by
    rcases X.eq_empty_or_nonempty with hX | ⟨a, _⟩
    · subst hX
      have e : superR blk c μ ∅ m τ - superR blk c μ ∅ m (fun _ ↦ 0) = 0 := by
        unfold superR
        rw [Finset.prod_empty, Finset.prod_empty, sub_self]
      exact le_of_eq (by rw [e, mul_zero])
    · have hD : 0 ≤ D := (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
        mul_nonneg (hJ u w) (linkWt_nonneg blk hc hμ1 hBg (blk w))).trans (hrow a)
      exact mul_nonneg (mul_nonneg hβ (div_nonneg
        (mul_nonneg (mul_nonneg hx (by positivity)) hD) hμ0.le)) (sub_nonneg.mpr h1)
  linarith

/-- The bound of the sum of the activities at the depth `n + 1`, from the depth `n`. -/
theorem actBound_succ (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (Bg : V → ℝ) (kg : V → ℕ)
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) (J : Matrix I I ℝ)
    (hJ : ∀ u w, 0 ≤ J u w) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w, J u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) {n : ℕ} (ih : ActBound blk g c Λ J μ x D n) :
    ActBound blk g c Λ J μ x D (n + 1) := by
  intro X W F K m τ β hXW hW hF hK hβ hdom hτ0 hτ1 hK2 hK3
  have hft := sum_mul_linkInt blk c hμ0.le hμ1 X m hτ0 hτ1
  have hpre : ∀ a : V, 0 ≤ x * β * (4 / c) * (τ a * linkInt blk c μ X m τ a) := fun a ↦
    mul_nonneg (mul_nonneg (mul_nonneg hx hβ) (by positivity))
      (mul_nonneg (hτ0 a) (linkInt_nonneg blk hc hμ0.le hμ1 X m hτ0 hτ1 a))
  have hrowle : ∀ u : I, ∑ b ∈ W, ∑ w ∈ coords blk {b}, J u w * linkWt blk c μ Bg kg b ≤
      ∑ w, J u w * linkWt blk c μ Bg kg (blk w) := by
    intro u
    have e : ∑ b ∈ W, ∑ w ∈ coords blk {b}, J u w * linkWt blk c μ Bg kg b =
        ∑ w ∈ coords blk W, J u w * linkWt blk c μ Bg kg (blk w) := by
      rw [sum_coords_eq_sum_blocks blk W fun w ↦ J u w * linkWt blk c μ Bg kg (blk w)]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun w hw ↦ ?_
      rw [mem_coords_singleton.mp hw]
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun w _ _ ↦ mul_nonneg (hJ u w) (linkWt_nonneg blk hc hμ1 hBg (blk w))
  refine (sum_abs_act_succ_le blk g hg hc hc1 hΛ hx n X W hF hK).trans
    ((add_le_add_iff_left _).mpr ?_)
  calc ∑ b ∈ W, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        |K u w| * (x * ∫ t in (0 : ℝ)..1, ∑ Y' ∈ (W.erase b).powerset, x ^ Y'.card *
          |act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) Y'|)
      ≤ ∑ b ∈ W, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
          τ (blk u) * J u w * (x * (β * (linkWt blk c μ Bg kg b *
            ((4 / c) * linkInt blk c μ X m τ (blk u))))) :=
        Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun u hu ↦
          Finset.sum_le_sum fun w hw ↦ actBound_link blk g hg hc hc1 hΛ Bg kg hBg J hJ hμ0
            hμ1 hx hsmall ih hXW hW hF hK hβ hdom hτ0 hτ1 hK2 hK3 hb hu hw
    _ = ∑ u ∈ coords blk X, x * β * (4 / c) * (τ (blk u) * linkInt blk c μ X m τ (blk u)) *
          ∑ b ∈ W, ∑ w ∈ coords blk {b}, J u w * linkWt blk c μ Bg kg b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
    _ ≤ ∑ u ∈ coords blk X, x * β * (4 / c) * (τ (blk u) * linkInt blk c μ X m τ (blk u)) *
          ∑ w, J u w * linkWt blk c μ Bg kg (blk w) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hrowle u) (hpre (blk u))
    _ = ∑ a ∈ X, x * β * (4 / c) * (τ a * linkInt blk c μ X m τ a) *
          ∑ u ∈ coords blk {a}, ∑ w, J u w * linkWt blk c μ Bg kg (blk w) := by
        rw [sum_coords_eq_sum_blocks blk X]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [mem_coords_singleton.mp hu]
    _ ≤ ∑ a ∈ X, x * β * (4 / c) * (τ a * linkInt blk c μ X m τ a) * D :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hrow a) (hpre a)
    _ = β * (x * (4 / c) * D / μ) *
          (superR blk c μ X m τ - superR blk c μ X m fun _ ↦ 0) := by
        rw [← hft, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hμ' : μ / μ = 1 := div_self hμ0.ne'
        calc x * β * (4 / c) * (τ a * linkInt blk c μ X m τ a) * D
            = x * β * (4 / c) * (τ a * linkInt blk c μ X m τ a) * D * (μ / μ) := by
              rw [hμ', mul_one]
          _ = β * (x * (4 / c) * D / μ) * (μ * τ a * linkInt blk c μ X m τ a) := by ring

/-- The bound of the sum of the activities at every depth. -/
theorem actBound_all (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (Bg : V → ℝ) (kg : V → ℕ)
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) (J : Matrix I I ℝ)
    (hJ : ∀ u w, 0 ≤ J u w) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w, J u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) : ∀ n : ℕ, ActBound blk g c Λ J μ x D n := by
  intro n
  induction n with
  | zero => exact actBound_zero blk g hc Λ Bg kg hBg J hJ hμ0 hμ1 hx hrow
  | succ n ih =>
    exact actBound_succ blk g hg hc hc1 hΛ Bg kg hBg J hJ hμ0 hμ1 hx hrow hsmall ih

/-- **THE SUM OF THE ACTIVITIES OF THE CLUSTERS GROWN FROM ONE CLUSTER.** Let the factors of
    the blocks satisfy `|g b v| ≤ Bg b (1 + ‖v_b‖²) ^ (kg b)`, let `J` have nonnegative
    entries, let `0 < μ < 1`, `x ≥ 0`, let the row sums satisfy
    `∑ u in the block a, ∑ w, J u w linkWt (blk w) ≤ D` for every block `a`, and let
    `x (4/c) D ≤ μ`. Let `X` be a cluster and `W` a set of at most `n` blocks disjoint from
    `X`; let `F` be measurable, of polynomial growth, with
    `|F v| ≤ β ∏ a ∈ X, (1 + ‖v_a‖²) ^ (m a)`; let `K` be an admitted matrix whose entries from
    a coordinate `u` of `X` to a coordinate `w` outside `X` are at most `τ (blk u) J u w`,
    `0 ≤ τ ≤ 1`, and whose entries between two different blocks outside `X` are at most
    `J u w`. Then the sum over the subsets `Y` of `W` of `x ^ |Y|` times the absolute value of
    the activity of `X` joined to `Y` is at most the value at which the expansion stops plus
    `β (x (4/c) D / μ)` times the increase of the bound from the scales `0` to the scales
    `τ`. No count of the blocks is in the bound. -/
theorem sum_pow_card_mul_abs_act_le (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    (J : Matrix I I ℝ) (hJ : ∀ u w, 0 ≤ J u w) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w, J u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) (n : ℕ) {X W : Finset V} {F : (I → ℝ) → ℝ}
    {K : Matrix I I ℝ} {m : V → ℕ} {τ : V → ℝ} {β : ℝ} (hXW : Disjoint X W)
    (hW : W.card ≤ n) (hF : PolyGrowth F) (hK : Adm c Λ K) (hβ : 0 ≤ β)
    (hdom : BlockDom blk X m β F) (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1)
    (hK2 : ∀ u w, blk u ∈ X → blk w ∉ X → |K u w| ≤ τ (blk u) * J u w)
    (hK3 : ∀ u w, blk u ∉ X → blk w ∉ X → blk u ≠ blk w → |K u w| ≤ J u w) :
    ∑ Y ∈ W.powerset, x ^ Y.card * |act blk g n X F K Y| ≤
      |stopVal blk X F K| + β * (x * (4 / c) * D / μ) *
        (superR blk c μ X m τ - superR blk c μ X m fun _ ↦ 0) :=
  actBound_all blk g hg hc hc1 hΛ Bg kg hBg J hJ hμ0 hμ1 hx hrow hsmall n X W F K m τ β hXW
    hW hF hK hβ hdom hτ0 hτ1 hK2 hK3

/-- **The same sum is at most `β` times the bound of the cluster.** -/
theorem sum_pow_card_mul_abs_act_le_superR (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    (J : Matrix I I ℝ) (hJ : ∀ u w, 0 ≤ J u w) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w, J u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) (n : ℕ) {X W : Finset V} {F : (I → ℝ) → ℝ}
    {K : Matrix I I ℝ} {m : V → ℕ} {τ : V → ℝ} {β : ℝ} (hXW : Disjoint X W)
    (hW : W.card ≤ n) (hF : PolyGrowth F) (hK : Adm c Λ K) (hβ : 0 ≤ β)
    (hdom : BlockDom blk X m β F) (hτ0 : ∀ a, 0 ≤ τ a) (hτ1 : ∀ a, τ a ≤ 1)
    (hK2 : ∀ u w, blk u ∈ X → blk w ∉ X → |K u w| ≤ τ (blk u) * J u w)
    (hK3 : ∀ u w, blk u ∉ X → blk w ∉ X → blk u ≠ blk w → |K u w| ≤ J u w) :
    ∑ Y ∈ W.powerset, x ^ Y.card * |act blk g n X F K Y| ≤ β * superR blk c μ X m τ :=
  (sum_pow_card_mul_abs_act_le blk g hg hc hc1 hΛ Bg kg hBg J hJ hμ0 hμ1 hx hrow hsmall n
    hXW hW hF hK hβ hdom hτ0 hτ1 hK2 hK3).trans
    (sharp_le_weak blk hc hμ0 hμ1 hsmall X m hτ0 hτ1 hβ
      (abs_stopVal_le_of_blockDom blk X hc hβ hdom hK))

/-! ## Section 9. The clusters grown from one block -/

/-- **THE SUM OF THE ACTIVITIES OF THE CLUSTERS GROWN FROM ONE BLOCK.** For an admitted matrix
    `H`, with the row sums of the absolute values of its entries between different blocks at
    most `D` and `x (4/c) D ≤ μ < 1`: the sum, over the sets `Y` of blocks of `W`, of `x ^ |Y|`
    times the absolute value of the activity of the block `b₀` joined to `Y` is at most the
    absolute value of the partition function of `b₀` plus
    `Bg b₀ (x (4/c) D / μ) blockC b₀ (kg b₀) ((1 - μ)^{-(kg b₀ + 1)} - 1)`. -/
theorem sum_pow_card_mul_abs_act_root_le (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    {H : Matrix I I ℝ} (hH : Adm c Λ H) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) (b₀ : V) {W : Finset V} (hb₀ : b₀ ∉ W) {n : ℕ}
    (hn : W.card ≤ n) :
    ∑ Y ∈ W.powerset, x ^ Y.card * |act blk g n {b₀} (g b₀) H Y| ≤
      |partFn blk g H {b₀}| + Bg b₀ * (x * (4 / c) * D / μ) *
        (blockC blk c b₀ (kg b₀) * (((1 - μ)⁻¹) ^ (kg b₀ + 1) - 1)) := by
  have hJ : ∀ u w, 0 ≤ offBlock blk H u w := fun u w ↦ by
    unfold offBlock
    split_ifs
    · exact le_refl 0
    · exact abs_nonneg _
  have hoff : ∀ u w, blk u ≠ blk w → offBlock blk H u w = |H u w| := fun u w h ↦ ite_eq_right h
  have hK2 : ∀ u w, blk u ∈ ({b₀} : Finset V) → blk w ∉ ({b₀} : Finset V) →
      |H u w| ≤ (fun _ : V ↦ (1 : ℝ)) (blk u) * offBlock blk H u w := fun u w hu hw ↦ by
    have hne : blk u ≠ blk w := fun h ↦ hw (h ▸ hu)
    rw [hoff u w hne]
    exact (one_mul _).ge
  have hK3 : ∀ u w, blk u ∉ ({b₀} : Finset V) → blk w ∉ ({b₀} : Finset V) →
      blk u ≠ blk w → |H u w| ≤ offBlock blk H u w := fun u w _ _ hne ↦
    (hoff u w hne).ge
  have hdom : BlockDom blk {b₀} kg (Bg b₀) (g b₀) := fun v ↦ by
    rw [Finset.prod_singleton]
    exact hBg b₀ v
  have h := sum_pow_card_mul_abs_act_le blk g hg hc hc1 hΛ Bg kg hBg (offBlock blk H) hJ hμ0
    hμ1 hx hrow hsmall n (τ := fun _ ↦ (1 : ℝ)) (Finset.disjoint_singleton_left.mpr hb₀) hn
    (hg.poly b₀) hH (factorBound_nonneg blk hBg b₀) hdom (fun _ ↦ zero_le_one)
    (fun _ ↦ le_refl 1) hK2 hK3
  have e1 : stopVal blk {b₀} (g b₀) H = partFn blk g H {b₀} := by
    unfold stopVal partFn
    simp only [Finset.prod_singleton]
  have e2 : superR blk c μ {b₀} kg (fun _ ↦ 1) - superR blk c μ {b₀} kg (fun _ ↦ 0) =
      blockC blk c b₀ (kg b₀) * (((1 - μ)⁻¹) ^ (kg b₀ + 1) - 1) := by
    rw [superR_zero]
    change (∏ a ∈ ({b₀} : Finset V), blockC blk c a (kg a) *
      ((1 - μ * 1)⁻¹) ^ (kg a + 1)) - ∏ a ∈ ({b₀} : Finset V), blockC blk c a (kg a) = _
    rw [Finset.prod_singleton, Finset.prod_singleton, mul_one]
    ring
  rw [e1, e2] at h
  exact h

end Activities

section LeastBlock

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V] [Fintype V]

/-- The activity of a cluster with the least block `b₀`, as the activity grown from `b₀` with
    the matrix `H`. -/
theorem polymerAct_insert_eq (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) {b₀ : V}
    {Y : Finset V} (hY : ∀ y ∈ Y, b₀ < y) :
    polymerAct blk g H (insert b₀ Y) = act blk g (Fintype.card V) {b₀} (g b₀) H Y := by
  have hne : (insert b₀ Y).Nonempty := Finset.insert_nonempty b₀ Y
  have hmin : (insert b₀ Y).min' hne = b₀ :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self b₀ Y))
      (Finset.le_min' _ _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with h | h
        · exact h.ge
        · exact (hY y h).le)
  have hb₀ : b₀ ∉ Y := fun h ↦ lt_irrefl b₀ (hY b₀ h)
  have hsub : ∀ z, z ∈ ({b₀} : Finset V) ∪ Y → z ∈ insert b₀ Y := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))
    · exact Finset.mem_insert_of_mem h
  unfold polymerAct
  rw [dite_eq_left hne, hmin, Finset.erase_insert hb₀]
  exact act_congr_matrix blk g _ _ _ _ _ _ fun i j hi hj ↦
    pinchId_in _ H (mem_coords.mpr (hsub _ hi)) (mem_coords.mpr (hsub _ hj))

/-- **THE SUM OF THE ACTIVITIES OF THE CLUSTERS WITH A GIVEN LEAST BLOCK.** With the hypotheses
    of `sum_pow_card_mul_abs_act_root_le`, for a set `W` of blocks greater than `b₀`: the sum,
    over the subsets `Y` of `W`, of `x ^ |Y|` times the absolute value of the activity
    `polymerAct` of the cluster `{b₀} ∪ Y` is at most the absolute value of the partition
    function of `b₀` plus `Bg b₀ (x (4/c) D / μ) blockC b₀ (kg b₀) ((1 - μ)^{-(kg b₀ + 1)} - 1)`.
    The bound holds no count of the blocks. -/
theorem sum_pow_card_mul_abs_polymerAct_le (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    {H : Matrix I I ℝ} (hH : Adm c Λ H) {μ x D : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 ≤ x)
    (hrow : ∀ a : V, ∑ u ∈ coords blk {a}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : x * (4 / c) * D ≤ μ) (b₀ : V) {W : Finset V} (hW : ∀ y ∈ W, b₀ < y) :
    ∑ Y ∈ W.powerset, x ^ Y.card * |polymerAct blk g H (insert b₀ Y)| ≤
      |partFn blk g H {b₀}| + Bg b₀ * (x * (4 / c) * D / μ) *
        (blockC blk c b₀ (kg b₀) * (((1 - μ)⁻¹) ^ (kg b₀ + 1) - 1)) := by
  have e : ∀ Y ∈ W.powerset, x ^ Y.card * |polymerAct blk g H (insert b₀ Y)| =
      x ^ Y.card * |act blk g (Fintype.card V) {b₀} (g b₀) H Y| := fun Y hY ↦ by
    rw [polymerAct_insert_eq blk g H fun y hy ↦ hW y (Finset.mem_powerset.mp hY hy)]
  rw [Finset.sum_congr rfl e]
  exact sum_pow_card_mul_abs_act_root_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hx hrow
    hsmall b₀ (fun h ↦ lt_irrefl b₀ (hW b₀ h)) (Finset.card_le_univ W)

end LeastBlock

end

end Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D
