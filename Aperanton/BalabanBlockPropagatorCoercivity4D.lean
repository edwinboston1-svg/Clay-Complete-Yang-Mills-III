/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The cube inequality, and the flat form with a block average on blocks of sixteen sites

Namespace `Aperanton.BalabanBlockPropagatorCoercivity4D`. The module is proved from Mathlib
alone.

## What it proves
* `BBC1` (`hypercube_poincare_exact`, `hypercube_poincare_matrix`). On the cube `Q_n` of the
  `2 ^ n` corners `Fin n → Bool`, with `cubeMean` the average over the corners, `cubeVar` the
  sum of the squared deviations from the average and `cubeEnergy` the sum over the edges of
  the squared differences: `2 * cubeVar n φ ≤ cubeEnergy n φ` for every real function `φ` on
  the corners. For a function `Φ` on the corners with values in the complex `d × d` matrices
  and a real `γ`:
  `min 2 γ * ∑ ε, ‖Φ ε‖² ≤ ∑ edges, ‖Φ ε' - Φ ε‖² + (γ / 2 ^ n) * ‖∑ ε, Φ ε‖²`.
* `BBC2` (`flat_balaban_block_coercivity_and_ceiling`). On a periodic box of four dimensions
  with even sides `2 * N μ`, cut into blocks of `2⁴` sites (`blockSiteEquiv`), for a field `X`
  of complex `d × d` matrices on the links and `γ ≥ 0`, with
  `flatFeynmanForm X = ∑ μ α x, ‖X (x + e_α, μ) - X (x, μ)‖²` and
  `blockAvgPenalty γ X = (γ / 16) * ∑ y μ, ‖∑ ε, X (2 y + ε, μ)‖²`:
  `min 2 γ * ‖X‖² ≤ flatFeynmanForm X + blockAvgPenalty γ X ≤ (16 + γ) * ‖X‖²`.
  The two constants do not depend on the sides of the box; at `γ = 2` they are `2` and `18`.
* `BBC3` (`inv_lorentzBlockDiag_of_lorentzBlockDiag`,
  `trace_inv_lorentzBlockDiag_mul_offDiag_eq_zero`). For a map `sector` from the indices of a
  real square matrix to a set of labels: if an invertible `K` has `K i j = 0` whenever
  `sector i ≠ sector j`, so has `K⁻¹`; and then `Tr (K⁻¹ * W) = 0` for every `W` with
  `W i j = 0` whenever `sector i = sector j`.
* `BBC4` (`curved_balaban_block_loewner_sandwich`, `trace_inv_sq_lower_of_ceiling`). If
  `c₀ * ‖v‖² ≤ vᵀ K v` with `c₀ > 0` and `|vᵀ ΔH v| ≤ η₀ * ‖v‖²` with `0 ≤ η₀ < c₀`, then with
  `α = 1 - η₀ / c₀` and `κ = 1 + η₀ / c₀`: `0 < α ≤ 1 ≤ κ` and
  `α * vᵀ K v ≤ vᵀ (K + ΔH) v ≤ κ * vᵀ K v` for every `v`. For a real symmetric `K` with
  `c₀ * ‖v‖² ≤ vᵀ K v ≤ Λ₀ * ‖v‖²` and a real symmetric `P`:
  `(∑ i j, (P i j)²) / Λ₀² ≤ Tr ((K⁻¹ * P) * (K⁻¹ * P))`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.BalabanBlockPropagatorCoercivity4D
open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Section 1 (`BBC1`). The variance and the edge energy on the cube -/

section HypercubePoincare

/-- The `n`-dimensional Boolean hypercube `Q_n = Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Average of `φ : Cube n → ℝ` over the `2ⁿ` vertices of `Q_n`. -/
def cubeMean (n : ℕ) (φ : Cube n → ℝ) : ℝ := (∑ ε : Cube n, φ ε) / (2 : ℝ) ^ n

/-- Total variance `∑ ε, (φ ε - mean φ)²` on `Q_n`. -/
def cubeVar (n : ℕ) (φ : Cube n → ℝ) : ℝ := ∑ ε : Cube n, (φ ε - cubeMean n φ) ^ 2

/-- Internal Neumann Dirichlet energy on `Q_n`: sum of `(φ(ε ⊕ e_μ) - φ(ε))²` over all undirected edges (`ε μ = false`). -/
def cubeEnergy (n : ℕ) (φ : Cube n → ℝ) : ℝ := ∑ μ : Fin n, ∑ ε ∈ (Finset.univ : Finset (Cube n)).filter (fun ε ↦ ε μ = false), (φ (Function.update ε μ true) - φ ε) ^ 2

/-- Splitting equivalence `Bool × Cube n ≃ Cube (n + 1)` via `Fin.cons`. -/
def cubeSplitEquiv (n : ℕ) : Bool × Cube n ≃ Cube (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun ε := (ε 0, Fin.tail ε)
  left_inv p := by
    rcases p with ⟨b, u⟩
    simp
  right_inv ε := Fin.cons_self_tail ε
lemma card_cube (n : ℕ) : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Cube, Fintype.card_bool, Fintype.card_fin]
lemma sum_cube_sub_mean (n : ℕ) (φ : Cube n → ℝ) : ∑ ε : Cube n, (φ ε - cubeMean n φ) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
  unfold cubeMean
  have h2 : (2 : ℝ) ^ n ≠ 0
  positivity
  rw [mul_div_cancel₀ _ h2, sub_self]
lemma sum_cube_sq_sub_const (n : ℕ) (φ : Cube n → ℝ) (c : ℝ) : ∑ ε : Cube n, (φ ε - c) ^ 2 = cubeVar n φ + (2 : ℝ) ^ n * (cubeMean n φ - c) ^ 2 := by
  have hexp : ∀ ε : Cube n, (φ ε - c) ^ 2 = (φ ε - cubeMean n φ) ^ 2 + 2 * (cubeMean n φ - c) * (φ ε - cubeMean n φ) + (cubeMean n φ - c) ^ 2
  intro ε
  ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cube_sub_mean, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
  rfl
lemma sum_cube_succ {n : ℕ} (f : Cube (n + 1) → ℝ) : ∑ ε : Cube (n + 1), f ε = (∑ u : Cube n, f (Fin.cons false u)) + (∑ u : Cube n, f (Fin.cons true u)) := by
  rw [← Equiv.sum_comp (cubeSplitEquiv n) f, Fintype.sum_prod_type]
  simp [cubeSplitEquiv, add_comm]
lemma update_cons_zero {n : ℕ} (b b' : Bool) (u : Cube n) : Function.update (Fin.cons b u : Cube (n + 1)) 0 b' = Fin.cons b' u := by
  funext i
  refine Fin.cases ?_ ?_ i
  simp
  intro j
  simp [Fin.succ_ne_zero]
lemma update_cons_succ {n : ℕ} (b : Bool) (u : Cube n) (j : Fin n) (b' : Bool) : Function.update (Fin.cons b u : Cube (n + 1)) j.succ b' = Fin.cons b (Function.update u j b') := by
  funext i
  refine Fin.cases ?_ ?_ i
  simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  intro k
  by_cases h : k = j
  subst h
  simp
  have hne : k.succ ≠ j.succ := fun heq ↦ h (Fin.succ_injective _ heq)
  simp [h, hne]
lemma cubeEnergy_succ (n : ℕ) (φ : Cube (n + 1) → ℝ) : let φ₀ : Cube n → ℝ := fun u ↦ φ (Fin.cons false u); let φ₁ : Cube n → ℝ := fun u ↦ φ (Fin.cons true u); cubeEnergy (n + 1) φ = (∑ u : Cube n, (φ₁ u - φ₀ u) ^ 2) + cubeEnergy n φ₀ + cubeEnergy n φ₁ := by
  intro φ₀ φ₁
  unfold cubeEnergy
  rw [Fin.sum_univ_succ]
  have h0 : (∑ ε ∈ (Finset.univ : Finset (Cube (n + 1))).filter (fun ε ↦ ε 0 = false), (φ (Function.update ε 0 true) - φ ε) ^ 2) = ∑ u : Cube n, (φ₁ u - φ₀ u) ^ 2
  refine Finset.sum_bij (fun ε _ ↦ Fin.tail ε) ?_ ?_ ?_ ?_
  intro _ _
  exact Finset.mem_univ _
  intro ε₁ h₁ ε₂ h₂ htail
  have h10 : ε₁ 0 = false := (Finset.mem_filter.mp h₁).2
  have h20 : ε₂ 0 = false := (Finset.mem_filter.mp h₂).2
  rw [← Fin.cons_self_tail ε₁, ← Fin.cons_self_tail ε₂, h10, h20, htail]
  intro u _
  refine ⟨Fin.cons false u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  intro ε hε
  have hε0 : ε 0 = false := (Finset.mem_filter.mp hε).2
  have hcons : ε = Fin.cons false (Fin.tail ε)
  rw [← hε0]
  exact (Fin.cons_self_tail ε).symm
  conv_lhs => rw [hcons, update_cons_zero]
  have hsucc : ∀ j : Fin n, (∑ ε ∈ (Finset.univ : Finset (Cube (n + 1))).filter (fun ε ↦ ε j.succ = false), (φ (Function.update ε j.succ true) - φ ε) ^ 2) = (∑ u ∈ (Finset.univ : Finset (Cube n)).filter (fun u ↦ u j = false), (φ₀ (Function.update u j true) - φ₀ u) ^ 2) + (∑ u ∈ (Finset.univ : Finset (Cube n)).filter (fun u ↦ u j = false), (φ₁ (Function.update u j true) - φ₁ u) ^ 2)
  intro j
  rw [Finset.sum_filter, sum_cube_succ, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [φ₀]
  rw [update_cons_succ]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [φ₁]
  rw [update_cons_succ]
  simp_rw [h0, hsucc, Finset.sum_add_distrib]
  ring

/-- **`BBC1a` (`hypercube_poincare_exact`).** On the cube `Q_n = Fin n → Bool`, for every real function `φ` on its corners: `2 * ∑ ε, (φ ε - cubeMean n φ)² ≤ cubeEnergy n φ`. -/
theorem hypercube_poincare_exact (n : ℕ) (φ : Cube n → ℝ) : 2 * cubeVar n φ ≤ cubeEnergy n φ := by
  induction' n with n ih
  unfold cubeVar cubeMean cubeEnergy
  have huniv : (Finset.univ : Finset (Cube 0)) = {Fin.elim0}
  ext ε
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  funext i
  exact Fin.elim0 i
  rw [huniv]
  simp
  let φ₀ : Cube n → ℝ := fun u ↦ φ (Fin.cons false u)
  let φ₁ : Cube n → ℝ := fun u ↦ φ (Fin.cons true u)
  set μ₀ : ℝ := cubeMean n φ₀
  set μ₁ : ℝ := cubeMean n φ₁
  have hmean : cubeMean (n + 1) φ = (μ₀ + μ₁) / 2
  unfold cubeMean
  rw [sum_cube_succ, pow_succ]
  dsimp [μ₀, μ₁, cubeMean, φ₀, φ₁]
  have h2 : (2 : ℝ) ^ n ≠ 0
  positivity
  field_simp [h2]
  ring
  have hvar : cubeVar (n + 1) φ = cubeVar n φ₀ + cubeVar n φ₁ + ((2 : ℝ) ^ n / 2) * (μ₁ - μ₀) ^ 2
  rw [cubeVar]
  rw [sum_cube_succ, hmean]
  change (∑ u : Cube n, (φ₀ u - (μ₀ + μ₁) / 2) ^ 2) + (∑ u : Cube n, (φ₁ u - (μ₀ + μ₁) / 2) ^ 2) = _
  rw [sum_cube_sq_sub_const, sum_cube_sq_sub_const]
  dsimp [μ₀, μ₁]
  ring
  have hcross : (2 : ℝ) ^ n * (μ₁ - μ₀) ^ 2 ≤ ∑ u : Cube n, (φ₁ u - φ₀ u) ^ 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) (fun _ ↦ (1 : ℝ)) (fun u ↦ φ₁ u - φ₀ u)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_cube] at hCS
  have hsum_diff : ∑ u : Cube n, (φ₁ u - φ₀ u) = (2 : ℝ) ^ n * (μ₁ - μ₀)
  rw [Finset.sum_sub_distrib]
  dsimp [μ₀, μ₁, cubeMean]
  have h2 : (2 : ℝ) ^ n ≠ 0
  positivity
  field_simp [h2]
  rw [hsum_diff, mul_pow] at hCS
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n
  positivity
  nlinarith
  rw [cubeEnergy_succ, hvar]
  linarith [ih φ₀, ih φ₁, hcross]

/-- Squared Frobenius norm on `d × d` complex matrices. -/
def frobNormSqC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ i : Fin d, ∑ j : Fin d, ((A i j).re ^ 2 + (A i j).im ^ 2)
lemma frobNormSqC_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormSqC A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- **`BBC1b` (`hypercube_poincare_matrix`).** For a function `Φ` on the corners of `Q_n` with values in the complex `d × d` matrices and a real `γ`: `min 2 γ * ∑ ε, ‖Φ ε‖² ≤ ∑ edges, ‖Φ ε' - Φ ε‖² + (γ / 2 ^ n) * ‖∑ ε, Φ ε‖²`. -/
theorem hypercube_poincare_matrix {d : ℕ} (n : ℕ) (Φ : Cube n → Matrix (Fin d) (Fin d) ℂ) {γ : ℝ} (_hγ : 0 ≤ γ) : min 2 γ * (∑ ε : Cube n, frobNormSqC (Φ ε)) ≤ (∑ μ : Fin n, ∑ ε ∈ (Finset.univ : Finset (Cube n)).filter (fun ε ↦ ε μ = false), frobNormSqC (Φ (Function.update ε μ true) - Φ ε)) + (γ / (2 : ℝ) ^ n) * frobNormSqC (∑ ε : Cube n, Φ ε) := by
  have h1d : ∀ (φ : Cube n → ℝ), min 2 γ * (∑ ε : Cube n, (φ ε) ^ 2) ≤ cubeEnergy n φ + (γ / (2 : ℝ) ^ n) * (∑ ε : Cube n, φ ε) ^ 2
  intro φ
  have hsplit : ∑ ε : Cube n, (φ ε) ^ 2 = cubeVar n φ + (2 : ℝ) ^ n * (cubeMean n φ) ^ 2
  have h := sum_cube_sq_sub_const n φ 0
  simpa using h
  have hpen : (γ / (2 : ℝ) ^ n) * (∑ ε : Cube n, φ ε) ^ 2 = γ * ((2 : ℝ) ^ n * (cubeMean n φ) ^ 2)
  unfold cubeMean
  have h2 : (2 : ℝ) ^ n ≠ 0
  positivity
  rw [div_pow]
  field_simp [h2]
  rw [hsplit, hpen]
  have hm1 : min 2 γ * cubeVar n φ ≤ 2 * cubeVar n φ := mul_le_mul_of_nonneg_right (min_le_left 2 γ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm2 : min 2 γ * ((2 : ℝ) ^ n * (cubeMean n φ) ^ 2) ≤ γ * ((2 : ℝ) ^ n * (cubeMean n φ) ^ 2) := mul_le_mul_of_nonneg_right (min_le_right 2 γ) (by positivity)
  linarith [hypercube_poincare_exact n φ]
  have hsum_L : ∑ ε : Cube n, frobNormSqC (Φ ε) = ∑ i : Fin d, ∑ j : Fin d, ((∑ ε : Cube n, (Φ ε i j).re ^ 2) + (∑ ε : Cube n, (Φ ε i j).im ^ 2))
  unfold frobNormSqC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
  have hsum_E : (∑ μ : Fin n, ∑ ε ∈ (Finset.univ : Finset (Cube n)).filter (fun ε ↦ ε μ = false), frobNormSqC (Φ (Function.update ε μ true) - Φ ε)) = ∑ i : Fin d, ∑ j : Fin d, (cubeEnergy n (fun ε ↦ (Φ ε i j).re) + cubeEnergy n (fun ε ↦ (Φ ε i j).im))
  unfold frobNormSqC cubeEnergy
  have h1 : ∀ μ : Fin n, (∑ ε ∈ (Finset.univ : Finset (Cube n)).filter (fun ε ↦ ε μ = false), ∑ i : Fin d, ∑ j : Fin d, (((Φ (Function.update ε μ true) - Φ ε) i j).re ^ 2 + ((Φ (Function.update ε μ true) - Φ ε) i j).im ^ 2)) = ∑ i : Fin d, ∑ j : Fin d, ((∑ ε ∈ (Finset.univ : Finset (Cube n)).filter (fun ε ↦ ε μ = false), ((Φ (Function.update ε μ true) i j).re - (Φ ε i j).re) ^ 2) + (∑ ε ∈ (Finset.univ : Finset (Cube n)).filter (fun ε ↦ ε μ = false), ((Φ (Function.update ε μ true) i j).im - (Φ ε i j).im) ^ 2))
  intro μ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
  have hsum_P : frobNormSqC (∑ ε : Cube n, Φ ε) = ∑ i : Fin d, ∑ j : Fin d, ((∑ ε : Cube n, (Φ ε i j).re) ^ 2 + (∑ ε : Cube n, (Φ ε i j).im) ^ 2)
  unfold frobNormSqC
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  rw [hsum_L, hsum_E, hsum_P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  linarith [h1d (fun ε ↦ (Φ ε i j).re), h1d (fun ε ↦ (Φ ε i j).im)]
end HypercubePoincare

/-! ## Section 2 (`BBC2`). The flat form with a block average on blocks of `2⁴` sites -/

section FourDimBalabanBlock

/-- 4D periodic lattice sites of side `N : Fin 4 → ℕ`. -/
abbrev Torus4D (N : Fin 4 → ℕ) := ∀ μ : Fin 4, ZMod (N μ)

/-- 4D periodic lattice links. -/
abbrev LinkTorus4D (N : Fin 4 → ℕ) := Torus4D N × Fin 4

/-- Forward step `x ↦ x + e_α` on `Torus4D N`. -/
def stepTorus {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Torus4D N) (α : Fin 4) : Torus4D N := Function.update x α (x α + 1)

/-- 1D block-coordinate map `ZMod m × Bool ≃ ZMod (2 * m)`. -/
def blockCoord1D {m : ℕ} [NeZero m] : ZMod m × Bool ≃ ZMod (2 * m) where
  toFun p := ((2 * p.1.val + if p.2 then 1 else 0 : ℕ) : ZMod (2 * m))
  invFun x := (((x.val / 2 : ℕ) : ZMod m), decide (x.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨y, b⟩
    have hm : 0 < m := NeZero.pos m
    have hy : y.val < m := ZMod.val_lt y
    have hb : (if b then 1 else 0 : ℕ) ≤ 1 := by cases b <;> simp
    have hlt : 2 * y.val + (if b then 1 else 0) < 2 * m := by omega
    have : NeZero (2 * m) := ⟨by omega⟩
    have hval : (((2 * y.val + if b then 1 else 0 : ℕ) : ZMod (2 * m))).val = 2 * y.val + if b then 1 else 0 := ZMod.val_natCast_of_lt hlt
    ext
    simp only [hval]
    have hdiv : (2 * y.val + if b then 1 else 0) / 2 = y.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
    simp only [hval]
    cases b <;> simp [Nat.add_mod, Nat.mul_mod_right]
  right_inv x := by
    have hm : 0 < m := NeZero.pos m
    have : NeZero (2 * m) := ⟨by omega⟩
    have hx : x.val < 2 * m := ZMod.val_lt x
    have hdiv_lt : x.val / 2 < m
    omega
    have hval : (((x.val / 2 : ℕ) : ZMod m)).val = x.val / 2 := ZMod.val_natCast_of_lt hdiv_lt
    simp only [hval]
    have hrecon : 2 * (x.val / 2) + (if decide (x.val % 2 = 1) then 1 else 0) = x.val
    by_cases h : x.val % 2 = 1 <;> simp [h] <;> omega
    rw [hrecon, ZMod.natCast_zmod_val]

/-- 4D `2⁴`-block bijection `Torus4D N × Cube 4 ≃ Torus4D (fun μ ↦ 2 * N μ)`. -/
def blockSiteEquiv {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] : Torus4D N × Cube 4 ≃ Torus4D (fun μ ↦ 2 * N μ) where
  toFun p μ := blockCoord1D (p.1 μ, p.2 μ)
  invFun x := (fun μ ↦ (blockCoord1D.symm (x μ)).1, fun μ ↦ (blockCoord1D.symm (x μ)).2)
  left_inv p := by
    rcases p with ⟨y, ε⟩
    ext μ <;> simp
  right_inv x := by
    funext μ
    simp

/-- Stepping forward along an internal `2⁴`-block edge (`ε α = false`) matches `Function.update ε α true`. -/
lemma stepTorus_blockSite_false {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (y : Torus4D N) (ε : Cube 4) (α : Fin 4) (hε : ε α = false) : stepTorus (blockSiteEquiv (y, ε)) α = blockSiteEquiv (y, Function.update ε α true) := by
  funext β
  by_cases h : β = α
  subst h
  simp only [stepTorus, blockSiteEquiv, Equiv.coe_fn_mk, Function.update_self, hε, blockCoord1D, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast
  rfl
  simp [stepTorus, blockSiteEquiv, h]

/-- The flat form `∑ μ, ∑ α, ∑ x, ‖X (x + e_α, μ) - X (x, μ)‖²` of a field on the links: the sum of `flat_feynman_gauge_eq_four_scalar_laplacians` of root 1346, with the norm written in real and imaginary parts. -/
def flatFeynmanForm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (X : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ μ : Fin 4, ∑ α : Fin 4, ∑ x : Torus4D N, frobNormSqC (X (stepTorus x α, μ) - X (x, μ))

/-- The block-average form of strength `γ`: `(γ / 16) * ∑ y, ∑ μ, ‖∑ ε ∈ Q_4, X (2 y + ε, μ)‖²`, the sum over the blocks `y` of `2⁴` sites. -/
def blockAvgPenalty {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (γ : ℝ) (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) : ℝ := (γ / 16 : ℝ) * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))

/-- Total `L²` Frobenius norm squared `‖X‖₂² = ∑ e, ‖X e‖_F²` on the fine torus. -/
def linkL2NormSq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (X : LinkTorus4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ e : LinkTorus4D N, frobNormSqC (X e)

/-- **`BBC2` (`flat_balaban_block_coercivity_and_ceiling`).** On every periodic box of four dimensions with even sides `2 * N μ`, for every `γ ≥ 0` and every field `X` of matrices on the links: `min 2 γ * ‖X‖² ≤ flatFeynmanForm X + blockAvgPenalty γ X ≤ (16 + γ) * ‖X‖²`. The two constants do not depend on the sides of the box. -/
theorem flat_balaban_block_coercivity_and_ceiling {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) : letI : ∀ μ, NeZero (2 * N μ) := fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩; min 2 γ * linkL2NormSq X ≤ flatFeynmanForm X + blockAvgPenalty γ X ∧ flatFeynmanForm X + blockAvgPenalty γ X ≤ (16 + γ) * linkL2NormSq X := by
  let : ∀ μ, NeZero (2 * N μ) := fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩
  have hL2 : linkL2NormSq X = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ ε : Cube 4, frobNormSqC (X (blockSiteEquiv (y, ε), μ))
  unfold linkL2NormSq
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv (N := N)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  have hlow : min 2 γ * linkL2NormSq X ≤ flatFeynmanForm X + blockAvgPenalty γ X
  have hfeyn_ge : ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false), frobNormSqC (X (blockSiteEquiv (y, Function.update ε α true), μ) - X (blockSiteEquiv (y, ε), μ)) ≤ flatFeynmanForm X
  unfold flatFeynmanForm
  have hre : ∀ μ α : Fin 4, ∑ x : Torus4D (fun ν ↦ 2 * N ν), frobNormSqC (X (stepTorus x α, μ) - X (x, μ)) = ∑ y : Torus4D N, ∑ ε : Cube 4, frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ) - X (blockSiteEquiv (y, ε), μ))
  intro μ α
  rw [← Equiv.sum_comp (blockSiteEquiv (N := N)), Fintype.sum_prod_type]
  simp_rw [hre]
  have hswap : (∑ μ : Fin 4, ∑ α : Fin 4, ∑ y : Torus4D N, ∑ ε : Cube 4, frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ) - X (blockSiteEquiv (y, ε), μ))) = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ε : Cube 4, frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ) - X (blockSiteEquiv (y, ε), μ))
  rw [Finset.sum_comm]
  have h1 : ∀ α : Fin 4, (∑ μ : Fin 4, ∑ y : Torus4D N, ∑ ε : Cube 4, frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ) - X (blockSiteEquiv (y, ε), μ))) = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ ε : Cube 4, frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ) - X (blockSiteEquiv (y, ε), μ)) := fun α ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
  have hsub : (∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false), frobNormSqC (X (blockSiteEquiv (y, Function.update ε α true), μ) - X (blockSiteEquiv (y, ε), μ))) = ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false), frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ) - X (blockSiteEquiv (y, ε), μ))
  refine Finset.sum_congr rfl fun ε hε ↦ ?_
  rw [stepTorus_blockSite_false y ε α (Finset.mem_filter.mp hε).2]
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ frobNormSqC_nonneg _
  have hpen_eq : blockAvgPenalty γ X = ∑ y : Torus4D N, ∑ μ : Fin 4, (γ / (2 : ℝ) ^ 4) * frobNormSqC (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
  unfold blockAvgPenalty
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  norm_num
  rw [hL2, hpen_eq, Finset.mul_sum]
  have hblock : ∀ y : Torus4D N, min 2 γ * (∑ μ : Fin 4, ∑ ε : Cube 4, frobNormSqC (X (blockSiteEquiv (y, ε), μ))) ≤ (∑ μ : Fin 4, ∑ α : Fin 4, ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false), frobNormSqC (X (blockSiteEquiv (y, Function.update ε α true), μ) - X (blockSiteEquiv (y, ε), μ))) + (∑ μ : Fin 4, (γ / (2 : ℝ) ^ 4) * frobNormSqC (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)))
  intro y
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ ↦ hypercube_poincare_matrix 4 (fun ε ↦ X (blockSiteEquiv (y, ε), μ)) hγ
  have hsum_blk := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hblock y
  rw [Finset.sum_add_distrib] at hsum_blk
  linarith
  have hup_feyn : flatFeynmanForm X ≤ 16 * linkL2NormSq X
  have hsub_sq : ∀ A B : Matrix (Fin d) (Fin d) ℂ, frobNormSqC (A - B) ≤ 2 * (frobNormSqC A + frobNormSqC B)
  intro A B
  unfold frobNormSqC
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg ((A i j).re + (B i j).re), sq_nonneg ((A i j).im + (B i j).im)]
  have hstep_sum : ∀ μ α : Fin 4, ∑ x : Torus4D (fun ν ↦ 2 * N ν), frobNormSqC (X (stepTorus x α, μ)) = ∑ x : Torus4D (fun ν ↦ 2 * N ν), frobNormSqC (X (x, μ))
  intro μ α
  let e : Torus4D (fun ν ↦ 2 * N ν) ≃ Torus4D (fun ν ↦ 2 * N ν) :=
    { toFun := fun x ↦ stepTorus x α
      invFun := fun x ↦ Function.update x α (x α - 1)
      left_inv := fun x ↦ by funext β; by_cases h : β = α <;> simp [stepTorus, h]
      right_inv := fun x ↦ by funext β; by_cases h : β = α <;> simp [stepTorus, h] }
  exact Equiv.sum_comp e (fun x ↦ frobNormSqC (X (x, μ)))
  have hdir : ∀ μ α : Fin 4, ∑ x : Torus4D (fun ν ↦ 2 * N ν), frobNormSqC (X (stepTorus x α, μ) - X (x, μ)) ≤ 4 * ∑ x : Torus4D (fun ν ↦ 2 * N ν), frobNormSqC (X (x, μ))
  intro μ α
  refine (calc ∑ x, frobNormSqC (X (stepTorus x α, μ) - X (x, μ)) ≤ ∑ x, 2 * (frobNormSqC (X (stepTorus x α, μ)) + frobNormSqC (X (x, μ))) := Finset.sum_le_sum fun x _ ↦ hsub_sq _ _
      _ = 2 * ((∑ x, frobNormSqC (X (stepTorus x α, μ))) + ∑ x, frobNormSqC (X (x, μ))) := ?_
      _ = 4 * ∑ x, frobNormSqC (X (x, μ)) := ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hstep_sum μ α]
  ring
  unfold flatFeynmanForm linkL2NormSq
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x μ ↦ frobNormSqC (X (x, μ)))]
  refine (calc ∑ μ : Fin 4, ∑ α : Fin 4, ∑ x, frobNormSqC (X (stepTorus x α, μ) - X (x, μ)) ≤ ∑ μ : Fin 4, ∑ _α : Fin 4, 4 * ∑ x, frobNormSqC (X (x, μ)) := Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun α _ ↦ hdir μ α
      _ = 16 * ∑ μ : Fin 4, ∑ x, frobNormSqC (X (x, μ)) := ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring
  have hup_pen : blockAvgPenalty γ X ≤ γ * linkL2NormSq X
  have hcs_mat : ∀ Φ : Cube 4 → Matrix (Fin d) (Fin d) ℂ, frobNormSqC (∑ ε : Cube 4, Φ ε) ≤ 16 * ∑ ε : Cube 4, frobNormSqC (Φ ε)
  intro Φ
  unfold frobNormSqC
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun ε i ↦ ∑ j : Fin d, ((Φ ε i j).re ^ 2 + (Φ ε i j).im ^ 2)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun ε j ↦ (Φ ε i j).re ^ 2 + (Φ ε i j).im ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  have hre := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube 4)) (fun _ ↦ (1 : ℝ)) (fun ε ↦ (Φ ε i j).re)
  have him := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube 4)) (fun _ ↦ (1 : ℝ)) (fun ε ↦ (Φ ε i j).im)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_cube] at hre him
  rw [Finset.sum_add_distrib]
  norm_num at hre him ⊢
  linarith
  unfold blockAvgPenalty
  rw [hL2]
  refine (calc (γ / 16 : ℝ) * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)) ≤ (γ / 16 : ℝ) * ∑ y : Torus4D N, ∑ μ : Fin 4, 16 * ∑ ε : Cube 4, frobNormSqC (X (blockSiteEquiv (y, ε), μ)) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun μ _ ↦ hcs_mat _) (by positivity)
      _ = γ * ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ ε : Cube 4, frobNormSqC (X (blockSiteEquiv (y, ε), μ)) := ?_)
  simp_rw [← Finset.mul_sum]
  ring
  exact ⟨hlow, by linarith⟩
end FourDimBalabanBlock

/-! ## Section 3 (`BBC3`). The inverse of a matrix that keeps the sectors keeps the sectors -/

section LorentzBlockDiagonalInverse

/-- **`BBC3a` (`inv_lorentzBlockDiag_of_lorentzBlockDiag`).** If an invertible matrix `K` has `K i j = 0` whenever `sector i ≠ sector j`, then `K⁻¹ i j = 0` whenever `sector i ≠ sector j`. -/
theorem inv_lorentzBlockDiag_of_lorentzBlockDiag {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (sector : ι → α) {K : Matrix ι ι ℝ} (hdet : K.det ≠ 0) (hK : ∀ i j : ι, sector i ≠ sector j → K i j = 0) : ∀ i j : ι, sector i ≠ sector j → K⁻¹ i j = 0 := by
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hdet
  have hKL : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hunit
  have hKR : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hunit
  intro i j hij
  let P : Matrix ι ι ℝ := Matrix.diagonal fun k ↦ if sector k = sector i then (1 : ℝ) else 0
  have hPK : P * K = K * P
  ext a b
  simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : sector a = sector i <;> by_cases hb : sector b = sector i
  simp [ha, hb]
  have hab : sector a ≠ sector b := fun h ↦ hb (h.symm.trans ha)
  simp [ha, hb, hK a b hab]
  have hab : sector a ≠ sector b := fun h ↦ ha (h.trans hb)
  simp [ha, hb, hK a b hab]
  simp [ha, hb]
  have hPinv : P * K⁻¹ = K⁻¹ * P
  refine (calc P * K⁻¹ = (K⁻¹ * K) * P * K⁻¹ := ?_
      _ = K⁻¹ * (K * P) * K⁻¹ := ?_
      _ = K⁻¹ * (P * K) * K⁻¹ := ?_
      _ = K⁻¹ * P * (K * K⁻¹) := ?_
      _ = K⁻¹ * P := ?_)
  rw [hKL, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← hPK]
  simp only [Matrix.mul_assoc]
  rw [hKR, Matrix.mul_one]
  have hij_eq := congrFun (congrFun hPinv i) j
  simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal, ↓reduceIte, one_mul, hij.symm, mul_zero] at hij_eq
  exact hij_eq

/-- **`BBC3b` (`trace_inv_lorentzBlockDiag_mul_offDiag_eq_zero`).** If an invertible `K` has `K i j = 0` whenever `sector i ≠ sector j`, and `W i j = 0` whenever `sector i = sector j`, then `Tr (K⁻¹ * W) = 0`. -/
theorem trace_inv_lorentzBlockDiag_mul_offDiag_eq_zero {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (sector : ι → α) {K W : Matrix ι ι ℝ} (hdet : K.det ≠ 0) (hK : ∀ i j : ι, sector i ≠ sector j → K i j = 0) (hW : ∀ i j : ι, sector i = sector j → W i j = 0) : Matrix.trace (K⁻¹ * W) = 0 := by
  have hKinv := inv_lorentzBlockDiag_of_lorentzBlockDiag sector hdet hK
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h : sector i = sector j
  rw [hW j i h.symm, mul_zero]
  rw [hKinv i j h, zero_mul]
end LorentzBlockDiagonalInverse

/-! ## Section 4 (`BBC4`). A perturbation below the floor, and the trace of the squared resolvent -/

section CurvedLoewnerFromBlockCoercivity

/-- **`BBC4a` (`curved_balaban_block_loewner_sandwich`).** If `c₀ * ‖v‖² ≤ vᵀ K v` with `c₀ > 0` and `|vᵀ ΔH v| ≤ η₀ * ‖v‖²` with `0 ≤ η₀ < c₀`, then with `α = 1 - η₀ / c₀` and `κ = 1 + η₀ / c₀`: `0 < α ≤ 1 ≤ κ` and `α * vᵀ K v ≤ vᵀ (K + ΔH) v ≤ κ * vᵀ K v` for every `v`. -/
theorem curved_balaban_block_loewner_sandwich {I : Type*} [Fintype I] {K ΔH : Matrix I I ℝ} {c₀ η₀ : ℝ} (hc₀ : 0 < c₀) (hη₀_nn : 0 ≤ η₀) (hη₀_lt : η₀ < c₀) (hK_floor : ∀ v : I → ℝ, c₀ * dotProduct v v ≤ dotProduct v (K.mulVec v)) (hΔ_bound : ∀ v : I → ℝ, |dotProduct v (ΔH.mulVec v)| ≤ η₀ * dotProduct v v) : let α : ℝ := 1 - η₀ / c₀; let κ : ℝ := 1 + η₀ / c₀; 0 < α ∧ α ≤ 1 ∧ 1 ≤ κ ∧ (∀ v : I → ℝ, α * dotProduct v (K.mulVec v) ≤ dotProduct v ((K + ΔH).mulVec v)) ∧ (∀ v : I → ℝ, dotProduct v ((K + ΔH).mulVec v) ≤ κ * dotProduct v (K.mulVec v)) := by
  intro α κ
  have hrat_nn : 0 ≤ η₀ / c₀ := div_nonneg hη₀_nn hc₀.le
  have hrat_lt : η₀ / c₀ < 1 := (div_lt_one hc₀).mpr hη₀_lt
  refine ⟨by dsimp [α]; linarith, by dsimp [α]; linarith, by dsimp [κ]; linarith, ?_, ?_⟩
  intro v
  have hnorm : dotProduct v v ≤ dotProduct v (K.mulVec v) / c₀ := (le_div_iff₀ hc₀).mpr (by linarith [hK_floor v])
  have hΔ : |dotProduct v (ΔH.mulVec v)| ≤ (η₀ / c₀) * dotProduct v (K.mulVec v)
  refine (calc |dotProduct v (ΔH.mulVec v)| ≤ η₀ * dotProduct v v := hΔ_bound v
      _ ≤ η₀ * (dotProduct v (K.mulVec v) / c₀) := mul_le_mul_of_nonneg_left hnorm hη₀_nn
      _ = (η₀ / c₀) * dotProduct v (K.mulVec v) := ?_)
  ring
  rw [Matrix.add_mulVec, dotProduct_add]
  have hlo := (abs_le.mp hΔ).1
  dsimp [α]
  linarith
  intro v
  have hnorm : dotProduct v v ≤ dotProduct v (K.mulVec v) / c₀ := (le_div_iff₀ hc₀).mpr (by linarith [hK_floor v])
  have hΔ : |dotProduct v (ΔH.mulVec v)| ≤ (η₀ / c₀) * dotProduct v (K.mulVec v)
  refine (calc |dotProduct v (ΔH.mulVec v)| ≤ η₀ * dotProduct v v := hΔ_bound v
      _ ≤ η₀ * (dotProduct v (K.mulVec v) / c₀) := mul_le_mul_of_nonneg_left hnorm hη₀_nn
      _ = (η₀ / c₀) * dotProduct v (K.mulVec v) := ?_)
  ring
  rw [Matrix.add_mulVec, dotProduct_add]
  have hhi := (abs_le.mp hΔ).2
  dsimp [κ]
  linarith

/-- **`BBC4b` (`trace_inv_sq_lower_of_ceiling`).** For a real symmetric `K` with `c₀ * ‖v‖² ≤ vᵀ K v ≤ Λ₀ * ‖v‖²`, `0 < c₀`, `0 < Λ₀`, and a real symmetric `P`: `(∑ i j, (P i j)²) / Λ₀² ≤ Tr ((K⁻¹ * P) * (K⁻¹ * P))`. -/
theorem trace_inv_sq_lower_of_ceiling {I : Type*} [Fintype I] [DecidableEq I] {K P : Matrix I I ℝ} (hK : K.IsSymm) (hP : P.IsSymm) {c₀ Λ₀ : ℝ} (hc₀ : 0 < c₀) (hΛ₀ : 0 < Λ₀) (hK_lo : ∀ v : I → ℝ, c₀ * dotProduct v v ≤ dotProduct v (K.mulVec v)) (hK_hi : ∀ v : I → ℝ, dotProduct v (K.mulVec v) ≤ Λ₀ * dotProduct v v) : (∑ i : I, ∑ j : I, (P i j) ^ 2) / Λ₀ ^ 2 ≤ Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) := by
  have hH : K.IsHermitian := hK
  let U : Matrix I I ℝ := (hH.eigenvectorUnitary : Matrix I I ℝ)
  let lam : I → ℝ := hH.eigenvalues
  have hUtU : Uᵀ * U = 1
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : K = U * Matrix.diagonal lam * Uᵀ
  simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.spectral_theorem
  have hlam_bounds : ∀ i : I, c₀ ≤ lam i ∧ lam i ≤ Λ₀
  intro i
  let ei : I → ℝ := Pi.single i 1
  let v : I → ℝ := U.mulVec ei
  have hv_norm : dotProduct v v = 1
  dsimp [v]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec, dotProduct_single, mul_one]
  simp [ei]
  have hquad : dotProduct v (K.mulVec v) = lam i
  rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hUv : Uᵀ.mulVec v = ei
  dsimp [v]
  rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
  change dotProduct (Uᵀ.mulVec v) ((Matrix.diagonal lam).mulVec (Uᵀ.mulVec v)) = lam i
  rw [hUv]
  simp only [ei]
  rw [single_dotProduct, one_mul, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one]
  have h1 := hK_lo v
  have h2 := hK_hi v
  rw [hv_norm, mul_one, hquad] at h1 h2
  exact ⟨h1, h2⟩
  have hKinv : K⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ
  have hmul : K * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) = 1
  rw [hspec]
  refine (calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) = U * (Matrix.diagonal lam * ((Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹))) * Uᵀ := ?_
      _ = 1 := ?_)
  simp only [Matrix.mul_assoc]
  rw [hUtU, Matrix.one_mul]
  have hd : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1
  ext i j
  simp only [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  subst hij
  simp [mul_inv_cancel₀ (lt_of_lt_of_le hc₀ (hlam_bounds i).1).ne']
  simp [hij]
  rw [hd, Matrix.mul_one, hUUt]
  exact Matrix.inv_eq_right_inv hmul
  let Q : Matrix I I ℝ := Uᵀ * P * U
  have hQ_symm : Qᵀ = Q
  dsimp [Q]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
  have htr_eq : Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) = ∑ i : I, ∑ j : I, (lam i)⁻¹ * (lam j)⁻¹ * (Q i j) ^ 2
  have hsim : Matrix.trace ((K⁻¹ * P) * (K⁻¹ * P)) = Matrix.trace ((Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q) * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q))
  rw [hKinv]
  refine (calc Matrix.trace (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ * P * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ * P)) = Matrix.trace (U * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * P * U) * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * P)))) := ?_
      _ = Matrix.trace ((Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * P * U) * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * P))) * U) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q) * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q)) := ?_)
  simp only [Matrix.mul_assoc]
  dsimp [Q]
  simp only [Matrix.mul_assoc]
  rw [hsim, Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  have hsym_ij : Q j i = Q i j
  have h := congrFun (congrFun hQ_symm i) j
  simpa using h
  rw [hsym_ij]
  ring
  have hQ_norm : ∑ i : I, ∑ j : I, (Q i j) ^ 2 = ∑ i : I, ∑ j : I, (P i j) ^ 2
  have hL : ∑ i : I, ∑ j : I, (Q i j) ^ 2 = Matrix.trace (Q * Q)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrFun (congrFun hQ_symm i) j
  simp only [Matrix.transpose_apply] at h
  rw [h, sq]
  have hR : ∑ i : I, ∑ j : I, (P i j) ^ 2 = Matrix.trace (P * P)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrFun (congrFun hP.eq i) j
  simp only [Matrix.transpose_apply] at h
  rw [h, sq]
  rw [hL, hR]
  dsimp [Q]
  refine (calc Matrix.trace (Uᵀ * P * U * (Uᵀ * P * U)) = Matrix.trace (Uᵀ * (P * ((U * Uᵀ) * P) * U)) := ?_
      _ = Matrix.trace ((P * P) * (U * Uᵀ)) := ?_
      _ = Matrix.trace (P * P) := ?_)
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm, hUUt, Matrix.one_mul, Matrix.mul_assoc (P * P) U Uᵀ, hUUt]
  rw [hUUt, Matrix.mul_one]
  rw [htr_eq, ← hQ_norm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hi_pos : 0 < lam i := lt_of_lt_of_le hc₀ (hlam_bounds i).1
  have hj_pos : 0 < lam j := lt_of_lt_of_le hc₀ (hlam_bounds j).1
  have h1 : Λ₀⁻¹ ≤ (lam i)⁻¹ := inv_anti₀ hi_pos (hlam_bounds i).2
  have h2 : Λ₀⁻¹ ≤ (lam j)⁻¹ := inv_anti₀ hj_pos (hlam_bounds j).2
  have hprod : (Λ₀ ^ 2)⁻¹ ≤ (lam i)⁻¹ * (lam j)⁻¹
  rw [← inv_pow, sq]
  exact mul_le_mul h1 h2 (inv_nonneg.mpr hΛ₀.le) (inv_nonneg.mpr hi_pos.le)
  refine (calc (Q i j) ^ 2 * (Λ₀ ^ 2)⁻¹ ≤ (Q i j) ^ 2 * ((lam i)⁻¹ * (lam j)⁻¹) := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = (lam i)⁻¹ * (lam j)⁻¹ * (Q i j) ^ 2 := ?_)
  ring
end CurvedLoewnerFromBlockCoercivity
end
end Aperanton.BalabanBlockPropagatorCoercivity4D
