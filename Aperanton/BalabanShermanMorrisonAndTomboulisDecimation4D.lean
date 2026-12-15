/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# The sixteen modes of a block, the lattice symbol against `|k|²`, and a flow of the coupling

Namespace `Aperanton.BalabanShermanMorrisonAndTomboulisDecimation4D`. The module is proved from
Mathlib alone.

## What it proves
* `BSM1` (`blockVec4D_normSq_sum_eq_one`, `sherman_morrison_diag_rankOne_inv`,
  `lapSymbol4D_at_zero`, `blockSymbol_at_zero_decouples`). Over a coarse momentum `p` the
  sixteen fine momenta are `p + π σ`, `σ ∈ {0, 1}⁴`. With
  `blockVec4D p σ = ∏ α, (1 + e ^ (i (p_α + π σ_α))) / 2`: `∑ σ, ‖blockVec4D p σ‖² = 1` for
  every `p`. For `d i > 0`, `γ ≥ 0` and every complex vector `u`, the matrix
  `shermanMorrisonInv d γ u = diag (1/d) - (γ / (1 + γ ∑ k, ‖u k‖² / d k)) (u/d) (u/d)*` is a
  two-sided inverse of `diagPlusRankOne d γ u = diag d + γ u u*`. With
  `lapSymbol4D k = ∑ α, 4 sin² (k_α / 2)`: at `p = 0` the vector is `1` at `σ = 0` and `0` at
  the fifteen other `σ`, the symbol is `0` at `σ = 0` and at least `4` at the others, and
  `∑ σ ≠ 0, (lapSymbol4D (π σ))⁻² = 865 / 2304`.
* `BSM2` (`cos_taylor_quad_sandwich`, `four_sin_sq_half_error`, `four_sin_sq_half_ge_on_pi`,
  `lattice_laplacian_vs_continuum_inv_sq_error`, `lattice_spacing_O_a_sq_convergence`). For
  every real `θ`: `0 ≤ cos θ - (1 - θ²/2) ≤ θ⁴/24` and `0 ≤ θ² - 4 sin² (θ/2) ≤ θ⁴/12`; for
  `|θ| ≤ π`: `(4/π²) θ² ≤ 4 sin² (θ/2)`. For `k ≠ 0` with every `|k_α| ≤ π` and `|k|² = ∑ k_α²`:
  `0 ≤ (lapSymbol4D k)⁻² - |k|⁻⁴ ≤ (π⁴/96) / |k|²`. For `a > 0`, `p ≠ 0` and every
  `|a p_α| ≤ π`: `0 ≤ a⁴ / (lapSymbol4D (a p))² - |p|⁻⁴ ≤ (π⁴/96) a² / |p|²`.
* `BSM3` (`log_theta_div_sin_ge_sq_div_six`, `mkFlow_4D_u1_fixed`,
  `mkFlow_4D_su2_reaches_strong_coupling`, `mkFlow_5D_su2_fixed_point_dichotomy`,
  `bond_moving_holder_upper_bound`). For `0 < θ < π`: `θ²/6 ≤ log (θ / sin θ)`. For the map
  `mkFlowStep D b κ β = b ^ (D - 4) β - 2 κ (b ^ (D - 2) - 1)`: at `D = 4`, `κ = 0` every `β`
  is fixed; at `D = 4`, `κ = 1/6`, `b > 1` the `n`-th iterate of `β₀` is `β₀ - n (b² - 1)/3`,
  and some iterate is below any given number; at `D = 5`, `κ = 1/6`, `b > 1` the point
  `β⋆ = (b² + b + 1)/3` is fixed, the `n`-th iterate of `β₀` is `β⋆ + bⁿ (β₀ - β⋆)`, and the
  iterates tend to `+∞` for `β₀ > β⋆` and to `-∞` for `β₀ < β⋆`. For nonnegative weights `μ`
  on a finite set and `m ≥ 1` nonnegative functions `f_j`:
  `∑ ω, μ ω ∏ j, f_j ω ≤ ∏ j, (∑ ω, μ ω (f_j ω) ^ m) ^ (1/m)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.BalabanShermanMorrisonAndTomboulisDecimation4D
open Filter Set Topology Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Section 1 (`BSM1`). The sixteen modes over a coarse momentum, and the inverse of a diagonal matrix plus a rank-one matrix -/

section ShermanMorrisonFiber

/-- The `n`-dimensional Boolean hypercube `Q_n = Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Momentum shift `0` or `π` for a Boolean fiber coordinate. -/
def shiftBit (b : Bool) : ℝ := if b then Real.pi else 0

/-- Fine momentum `p + π σ` in the 16-mode fiber over coarse momentum `p : Fin 4 → ℝ`. -/
def fiberMom (p : Fin 4 → ℝ) (σ : Cube 4) (α : Fin 4) : ℝ := p α + shiftBit (σ α)

/-- 4D scalar lattice Laplacian Fourier symbol `Δ̂(k) = ∑_{α=0}^3 4 sin²(k_α / 2)`. -/
def lapSymbol4D (k : Fin 4 → ℝ) : ℝ := ∑ α : Fin 4, 4 * (Real.sin (k α / 2)) ^ 2

/-- 1D block-averaging Fourier factor `(1 + exp(i θ)) / 2`. -/
def blockVec1D (θ : ℝ) : ℂ := (1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2

/-- 4D `2⁴`-block averaging unit vector `u_σ(p) = ∏_{α=0}^3 blockVec1D (p_α + π σ_α)` on `Q_4`. -/
def blockVec4D (p : Fin 4 → ℝ) (σ : Cube 4) : ℂ := ∏ α : Fin 4, blockVec1D (fiberMom p σ α)
lemma norm_sq_blockVec1D (θ : ℝ) : ‖blockVec1D θ‖ ^ 2 = (1 + Real.cos θ) / 2 := by
  unfold blockVec1D
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 + Complex.exp ((θ : ℂ) * Complex.I)).re = 1 + Real.cos θ
  simp [Complex.exp_ofReal_mul_I_re]
  have him : (1 + Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ
  simp [Complex.exp_ofReal_mul_I_im]
  have h2 : ‖(2 : ℂ)‖ ^ 2 = 4
  norm_num
  rw [hre, him, h2]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith
lemma norm_sq_blockVec1D_add_pi (θ : ℝ) : ‖blockVec1D θ‖ ^ 2 + ‖blockVec1D (θ + Real.pi)‖ ^ 2 = 1 := by
  rw [norm_sq_blockVec1D, norm_sq_blockVec1D, Real.cos_add_pi]
  ring

/-- **`BSM1a` (`blockVec4D_normSq_sum_eq_one`).** For every coarse momentum `p : Fin 4 → ℝ`: `∑ σ ∈ Q_4, ‖blockVec4D p σ‖² = 1`. -/
theorem blockVec4D_normSq_sum_eq_one (p : Fin 4 → ℝ) : ∑ σ : Cube 4, ‖blockVec4D p σ‖ ^ 2 = 1 := by
  have hprod : ∀ σ : Cube 4, ‖blockVec4D p σ‖ ^ 2 = ∏ α : Fin 4, ‖blockVec1D (fiberMom p σ α)‖ ^ 2
  intro σ
  unfold blockVec4D
  rw [norm_prod, Finset.prod_pow]
  simp_rw [hprod]
  have hps := (Fintype.prod_sum (fun (α : Fin 4) (b : Bool) ↦ ‖blockVec1D (p α + shiftBit b)‖ ^ 2)).symm
  change ∑ σ : Fin 4 → Bool, ∏ α : Fin 4, ‖blockVec1D (p α + shiftBit (σ α))‖ ^ 2 = 1
  rw [hps]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [shiftBit, ↓reduceIte, Bool.false_eq_true, add_zero]
  linarith [norm_sq_blockVec1D_add_pi (p α)]

/-- Diagonal plus rank-1 fiber symbol `K = diag(d) + γ u u*` on any finite fiber `ι`. -/
def diagPlusRankOne {ι : Type*} [DecidableEq ι] (d : ι → ℝ) (γ : ℝ) (u : ι → ℂ) : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ)) + (γ : ℂ) • Matrix.of (fun i j ↦ u i * star (u j))

/-- Closed-form Sherman–Morrison inverse of `diag(d) + γ u u*`. -/
def shermanMorrisonInv {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (γ : ℝ) (u : ι → ℂ) : Matrix ι ι ℂ := let denom : ℝ := 1 + γ * ∑ k : ι, ‖u k‖ ^ 2 / d k; Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) - ((γ / denom : ℝ) : ℂ) • Matrix.of (fun i j ↦ (u i / (d i : ℂ)) * (star (u j) / (d j : ℂ)))

/-- **`BSM1b` (`sherman_morrison_diag_rankOne_inv`).** For `d i > 0`, `γ ≥ 0` and every vector `u : ι → ℂ`, `shermanMorrisonInv d γ u` is a two-sided inverse of `diagPlusRankOne d γ u`. -/
theorem sherman_morrison_diag_rankOne_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) {γ : ℝ} (hγ : 0 ≤ γ) (u : ι → ℂ) : diagPlusRankOne d γ u * shermanMorrisonInv d γ u = 1 ∧ shermanMorrisonInv d γ u * diagPlusRankOne d γ u = 1 := by
  set S : ℝ := ∑ k : ι, ‖u k‖ ^ 2 / d k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hd k).le
  set denom : ℝ := 1 + γ * S
  have hdenom_pos : 0 < denom
  dsimp [denom]
  nlinarith
  have hdenom_c_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  have hd_c_ne : ∀ i : ι, (d i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hd i).ne'
  have hS_complex : (∑ k : ι, star (u k) * (u k / (d k : ℂ))) = (S : ℂ)
  simp only [S]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : star (u k) * u k = ((‖u k‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [mul_div_assoc', hmul, Complex.ofReal_div]
  have hright : diagPlusRankOne d γ u * shermanMorrisonInv d γ u = 1
  ext i j
  change ((Matrix.diagonal (fun i ↦ (d i : ℂ)) + (γ : ℂ) • Matrix.of (fun i j ↦ u i * star (u j))) * (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) - ((γ / denom : ℝ) : ℂ) • Matrix.of (fun i j ↦ (u i / (d i : ℂ)) * (star (u j) / (d j : ℂ))))) i j = (1 : Matrix ι ι ℂ) i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  have hsplit : ∑ k : ι, ((if i = k then (d i : ℂ) else 0) + (γ : ℂ) * (u i * star (u k))) * ((if k = j then ((d k)⁻¹ : ℂ) else 0) - ((γ / denom : ℝ) : ℂ) * ((u k / (d k : ℂ)) * (star (u j) / (d j : ℂ)))) = (∑ k : ι, (if i = k then (d i : ℂ) else 0) * (if k = j then ((d k)⁻¹ : ℂ) else 0)) - (∑ k : ι, (if i = k then (d i : ℂ) else 0) * (((γ / denom : ℝ) : ℂ) * ((u k / (d k : ℂ)) * (star (u j) / (d j : ℂ))))) + (∑ k : ι, ((γ : ℂ) * (u i * star (u k))) * (if k = j then ((d k)⁻¹ : ℂ) else 0)) - (∑ k : ι, ((γ : ℂ) * (u i * star (u k))) * (((γ / denom : ℝ) : ℂ) * ((u k / (d k : ℂ)) * (star (u j) / (d j : ℂ)))))
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring
  rw [hsplit]
  have ht1 : (∑ k : ι, (if i = k then (d i : ℂ) else 0) * (if k = j then ((d k)⁻¹ : ℂ) else 0)) = if i = j then 1 else 0
  rw [Finset.sum_eq_single i]
  by_cases hij : i = j
  subst hij
  simp [mul_inv_cancel₀ (hd_c_ne i)]
  simp [hij]
  intro k _ hki
  simp [hki.symm]
  intro hi
  exact absurd (Finset.mem_univ i) hi
  have ht2 : (∑ k : ι, (if i = k then (d i : ℂ) else 0) * (((γ / denom : ℝ) : ℂ) * ((u k / (d k : ℂ)) * (star (u j) / (d j : ℂ))))) = ((γ / denom : ℝ) : ℂ) * (u i * (star (u j) / (d j : ℂ)))
  rw [Finset.sum_eq_single i]
  simp only [↓reduceIte]
  field_simp [hd_c_ne i, hd_c_ne j]
  intro k _ hki
  simp [hki.symm]
  intro hi
  exact absurd (Finset.mem_univ i) hi
  have ht3 : (∑ k : ι, ((γ : ℂ) * (u i * star (u k))) * (if k = j then ((d k)⁻¹ : ℂ) else 0)) = (γ : ℂ) * (u i * (star (u j) / (d j : ℂ)))
  rw [Finset.sum_eq_single j]
  simp only [↓reduceIte, div_eq_mul_inv]
  ring
  intro k _ hkj
  simp [hkj]
  intro hj
  exact absurd (Finset.mem_univ j) hj
  have ht4 : (∑ k : ι, ((γ : ℂ) * (u i * star (u k))) * (((γ / denom : ℝ) : ℂ) * ((u k / (d k : ℂ)) * (star (u j) / (d j : ℂ))))) = ((γ : ℂ) * ((γ / denom : ℝ) : ℂ) * (S : ℂ)) * (u i * (star (u j) / (d j : ℂ)))
  have hfactor : ∀ k : ι, ((γ : ℂ) * (u i * star (u k))) * (((γ / denom : ℝ) : ℂ) * ((u k / (d k : ℂ)) * (star (u j) / (d j : ℂ)))) = ((γ : ℂ) * ((γ / denom : ℝ) : ℂ) * (u i * (star (u j) / (d j : ℂ)))) * (star (u k) * (u k / (d k : ℂ)))
  intro k
  ring
  simp_rw [hfactor, ← Finset.mul_sum, hS_complex]
  ring
  rw [ht1, ht2, ht3, ht4]
  have hcoeff : -((γ / denom : ℝ) : ℂ) + (γ : ℂ) - (γ : ℂ) * ((γ / denom : ℝ) : ℂ) * (S : ℂ) = 0
  rw [Complex.ofReal_div]
  have hd_eq : (denom : ℂ) = 1 + (γ : ℂ) * (S : ℂ) := by simp [denom]
  field_simp [hdenom_c_ne]
  rw [hd_eq]
  ring
  refine (calc (if i = j then (1 : ℂ) else 0) - ((γ / denom : ℝ) : ℂ) * (u i * (star (u j) / (d j : ℂ))) + (γ : ℂ) * (u i * (star (u j) / (d j : ℂ))) - (γ : ℂ) * ((γ / denom : ℝ) : ℂ) * (S : ℂ) * (u i * (star (u j) / (d j : ℂ))) = (if i = j then (1 : ℂ) else 0) + (-((γ / denom : ℝ) : ℂ) + (γ : ℂ) - (γ : ℂ) * ((γ / denom : ℝ) : ℂ) * (S : ℂ)) * (u i * (star (u j) / (d j : ℂ))) := ?_
      _ = if i = j then 1 else 0 := ?_)
  ring
  rw [hcoeff, zero_mul, add_zero]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩

/-- At `p = 0` the symbol at `π σ` is `4` times the number of coordinates of `σ` that are `true`. -/
lemma lapSymbol4D_at_zero (σ : Cube 4) : lapSymbol4D (fiberMom 0 σ) = 4 * ((Finset.univ.filter (fun α : Fin 4 ↦ σ α = true)).card : ℝ) := by
  unfold lapSymbol4D fiberMom shiftBit
  simp only [Pi.zero_apply]
  have hterm : ∀ α : Fin 4, 4 * (Real.sin ((0 + if σ α = true then Real.pi else 0) / 2)) ^ 2 = if σ α = true then (4 : ℝ) else 0
  intro α
  cases h : σ α <;> simp [Real.sin_pi_div_two]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **`BSM1c` (`blockSymbol_at_zero_decouples`).** At the coarse momentum `p = 0`: `blockVec4D 0 σ` is `1` at `σ = 0` and `0` at the fifteen other `σ`; `lapSymbol4D (π σ)` is `0` at `σ = 0` and at least `4` at the others; and `∑ σ ≠ 0, (lapSymbol4D (π σ))⁻² = 865 / 2304`. -/
theorem blockSymbol_at_zero_decouples : let zeroCube : Cube 4 := fun _ ↦ false; blockVec4D 0 zeroCube = 1 ∧ lapSymbol4D (fiberMom 0 zeroCube) = 0 ∧ (∀ σ : Cube 4, σ ≠ zeroCube → blockVec4D 0 σ = 0 ∧ 4 ≤ lapSymbol4D (fiberMom 0 σ)) ∧ ∑ σ ∈ (Finset.univ : Finset (Cube 4)).erase zeroCube, (lapSymbol4D (fiberMom 0 σ))⁻¹ ^ 2 = (865 / 2304 : ℝ) := by
  intro zeroCube
  have h1d0 : blockVec1D 0 = 1
  unfold blockVec1D
  norm_num
  have h1dpi' : blockVec1D Real.pi = 0
  unfold blockVec1D
  have h : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  rw [h]
  norm_num
  have hu0 : blockVec4D 0 zeroCube = 1
  unfold blockVec4D fiberMom shiftBit zeroCube
  simp [h1d0]
  have hlap0 : lapSymbol4D (fiberMom 0 zeroCube) = 0
  rw [lapSymbol4D_at_zero]
  simp [zeroCube]
  have hfast : ∀ σ : Cube 4, σ ≠ zeroCube → blockVec4D 0 σ = 0 ∧ 4 ≤ lapSymbol4D (fiberMom 0 σ)
  intro σ hσ
  have hex : ∃ α : Fin 4, σ α = true
  by_contra hall
  push Not at hall
  apply hσ
  funext α
  cases h : σ α
  rfl
  exact absurd h (hall α)
  rcases hex with ⟨α₀, hα₀⟩
  constructor
  unfold blockVec4D
  refine Finset.prod_eq_zero (Finset.mem_univ α₀) ?_
  simp [fiberMom, shiftBit, hα₀, h1dpi']
  rw [lapSymbol4D_at_zero]
  have hcard : 1 ≤ (Finset.univ.filter (fun α : Fin 4 ↦ σ α = true)).card := Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ α₀, hα₀⟩⟩
  have hcard_r : (1 : ℝ) ≤ ((Finset.univ.filter (fun α : Fin 4 ↦ σ α = true)).card : ℝ)
  exact_mod_cast hcard
  linarith
  have hsum_fast : ∑ σ ∈ (Finset.univ : Finset (Cube 4)).erase zeroCube, (lapSymbol4D (fiberMom 0 σ))⁻¹ ^ 2 = (865 / 2304 : ℝ)
  have hval : ∀ σ : Cube 4, (lapSymbol4D (fiberMom 0 σ))⁻¹ ^ 2 = ((4 * (((if σ 0 then 1 else 0) + (if σ 1 then 1 else 0) + (if σ 2 then 1 else 0) + (if σ 3 then 1 else 0) : ℕ) : ℝ))⁻¹) ^ 2
  intro σ
  rw [lapSymbol4D_at_zero]
  congr 3
  have hcard : (Finset.univ.filter (fun α : Fin 4 ↦ σ α = true)).card = (if σ 0 then 1 else 0) + (if σ 1 then 1 else 0) + (if σ 2 then 1 else 0) + (if σ 3 then 1 else 0)
  rw [Finset.card_filter, Fin.sum_univ_four]
  exact_mod_cast hcard
  have hadd0 : ∑ σ ∈ (Finset.univ : Finset (Cube 4)).erase zeroCube, (lapSymbol4D (fiberMom 0 σ))⁻¹ ^ 2 = ∑ σ : Cube 4, (lapSymbol4D (fiberMom 0 σ))⁻¹ ^ 2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zeroCube), hlap0]
  simp
  rw [hadd0]
  simp_rw [hval]
  let e4 : Bool × Bool × Bool × Bool ≃ Cube 4 :=
    { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ ![b0, b1, b2, b3]
      invFun := fun σ ↦ (σ 0, σ 1, σ 2, σ 3)
      left_inv := fun ⟨b0, b1, b2, b3⟩ ↦ rfl
      right_inv := fun σ ↦ by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e4]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e4, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  norm_num
  exact ⟨hu0, hlap0, hfast, hsum_fast⟩
end ShermanMorrisonFiber

/-! ## Section 2 (`BSM2`). The lattice symbol against `|k|²` -/

section LatticeVsContinuumPropagator

/-- For every real `θ`: `0 ≤ cos θ - (1 - θ²/2) ≤ θ⁴/24`. -/
lemma cos_taylor_quad_sandwich (θ : ℝ) : 0 ≤ Real.cos θ - (1 - θ ^ 2 / 2) ∧ Real.cos θ - (1 - θ ^ 2 / 2) ≤ θ ^ 4 / 24 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) ∧ Real.cos t - (1 - t ^ 2 / 2) ≤ t ^ 4 / 24
  intro t ht
  have hg1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u
  intro u hu
  have hm : MonotoneOn (fun s : ℝ ↦ s - Real.sin s) (Set.Icc 0 u)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (continuous_id.sub Real.continuous_sin).continuousOn ((differentiable_id.sub Real.differentiable_sin).differentiableOn) fun s _ ↦ ?_
  have hd : HasDerivAt (fun x : ℝ ↦ x - Real.sin x) (1 - Real.cos s) s := (hasDerivAt_id' s).sub (Real.hasDerivAt_sin s)
  rw [hd.deriv]
  linarith [Real.cos_le_one s]
  simpa using hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hg2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u ^ 2 / 2)
  intro u hu
  let f : ℝ → ℝ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2)
  have hd : ∀ s, HasDerivAt f (s - Real.sin s) s
  intro s
  have h1 := (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))
  refine h1.congr_deriv ?_
  ring
  have hm : MonotoneOn f (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by rw [(hd s).deriv]; exact hg1 s (interior_subset hs).1)
  simpa [f] using hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hg3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - (u - Real.sin u)
  intro u hu
  let f : ℝ → ℝ := fun s ↦ s ^ 3 / 6 - (s - Real.sin s)
  have hd : ∀ s, HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s
  intro s
  have h1 := ((hasDerivAt_pow 3 s).div_const 6).sub ((hasDerivAt_id' s).sub (Real.hasDerivAt_sin s))
  refine h1.congr_deriv ?_
  ring
  have hm : MonotoneOn f (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by rw [(hd s).deriv]; exact hg2 s (interior_subset hs).1)
  simpa [f] using hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hg4 : 0 ≤ t ^ 4 / 24 - (Real.cos t - (1 - t ^ 2 / 2))
  let f : ℝ → ℝ := fun s ↦ s ^ 4 / 24 - (Real.cos s - (1 - s ^ 2 / 2))
  have hd : ∀ s, HasDerivAt f (s ^ 3 / 6 - (s - Real.sin s)) s
  intro s
  have h1 := ((hasDerivAt_pow 4 s).div_const 24).sub ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)))
  refine h1.congr_deriv ?_
  ring
  have hm : MonotoneOn f (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by rw [(hd s).deriv]; exact hg3 s (interior_subset hs).1)
  simpa [f] using hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  exact ⟨hg2 t ht, by linarith⟩
  rcases le_or_gt 0 θ with h | h
  exact hnonneg θ h
  have h' := hnonneg (-θ) (by linarith)
  have h2 : (-θ) ^ 2 = θ ^ 2 := by ring
  have h4 : (-θ) ^ 4 = θ ^ 4 := by ring
  rw [Real.cos_neg, h2, h4] at h'
  exact h'

/-- **`BSM2a` (`four_sin_sq_half_error`).** For every real `θ`: `0 ≤ θ² - 4 sin² (θ/2) ≤ θ⁴/12`. -/
theorem four_sin_sq_half_error (θ : ℝ) : 0 ≤ θ ^ 2 - 4 * (Real.sin (θ / 2)) ^ 2 ∧ θ ^ 2 - 4 * (Real.sin (θ / 2)) ^ 2 ≤ θ ^ 4 / 12 := by
  have hid : 4 * (Real.sin (θ / 2)) ^ 2 = 2 * (1 - Real.cos θ)
  have h1 := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  linarith
  rw [hid]
  obtain ⟨hlo, hhi⟩ := cos_taylor_quad_sandwich θ
  constructor <;> linarith
lemma four_sin_sq_half_ge_on_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) : (4 / Real.pi ^ 2) * θ ^ 2 ≤ 4 * (Real.sin (θ / 2)) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : |θ / 2| ≤ Real.pi / 2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith
  have hsin_ge : (2 / Real.pi) * |θ / 2| ≤ Real.sin |θ / 2|
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  set t : ℝ := |θ / 2| / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hhalf
  have hconc2 := hconc.2
  have hineq := @hconc2 0 ⟨le_rfl, hpi.le⟩ (Real.pi / 2) ⟨by positivity, by linarith⟩ (1 - t) t (by linarith) ht0 (by ring)
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 2) = |θ / 2|
  simp only [smul_eq_mul, mul_zero, zero_add]
  dsimp [t]
  field_simp [hpi.ne']
  rw [hcomb, Real.sin_zero, Real.sin_pi_div_two] at hineq
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hineq
  have ht_eq : t = (2 / Real.pi) * |θ / 2| := by
    simp only [t]
    rw [div_div_eq_mul_div]
    ring
  linarith
  have hsq_abs : (Real.sin (θ / 2)) ^ 2 = (Real.sin |θ / 2|) ^ 2
  rcases le_or_gt 0 (θ / 2) with h | h
  rw [abs_of_nonneg h]
  rw [abs_of_neg h, Real.sin_neg, neg_sq]
  rw [hsq_abs]
  have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hsimp : 4 * ((2 / Real.pi) * |θ / 2|) ^ 2 = (4 / Real.pi ^ 2) * θ ^ 2
  rw [mul_pow, sq_abs, div_pow, div_pow]
  ring
  linarith

/-- **`BSM2b` (`lattice_laplacian_vs_continuum_inv_sq_error`).** For `k ≠ 0` with every `|k α| ≤ π` and `k2 = ∑ α, (k α)²`: `0 < k2`, `0 < lapSymbol4D k`, and `0 ≤ (lapSymbol4D k)⁻² - k2⁻² ≤ (π⁴ / 96) / k2`. -/
theorem lattice_laplacian_vs_continuum_inv_sq_error {k : Fin 4 → ℝ} (hk_ne : k ≠ 0) (hk_bz : ∀ α : Fin 4, |k α| ≤ Real.pi) : let k2 : ℝ := ∑ α : Fin 4, (k α) ^ 2; 0 < k2 ∧ 0 < lapSymbol4D k ∧ 0 ≤ (lapSymbol4D k)⁻¹ ^ 2 - k2⁻¹ ^ 2 ∧ (lapSymbol4D k)⁻¹ ^ 2 - k2⁻¹ ^ 2 ≤ (Real.pi ^ 4 / 96) / k2 := by
  intro k2
  have hk2_pos : 0 < k2
  have hex : ∃ α : Fin 4, k α ≠ 0
  by_contra h
  push Not at h
  exact hk_ne (funext h)
  rcases hex with ⟨α₀, hα₀⟩
  exact Finset.sum_pos' (fun α _ ↦ sq_nonneg (k α)) ⟨α₀, Finset.mem_univ α₀, sq_pos_of_ne_zero hα₀⟩
  have hB_le_A : lapSymbol4D k ≤ k2
  unfold lapSymbol4D
  dsimp [k2]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  linarith [(four_sin_sq_half_error (k α)).1]
  have hB_ge_A : (4 / Real.pi ^ 2) * k2 ≤ lapSymbol4D k
  unfold lapSymbol4D
  dsimp [k2]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ ↦ four_sin_sq_half_ge_on_pi (hk_bz α)
  have hB_pos : 0 < lapSymbol4D k := lt_of_lt_of_le (by positivity) hB_ge_A
  have hdiff_le : k2 - lapSymbol4D k ≤ k2 ^ 2 / 12
  have h1 : k2 - lapSymbol4D k = ∑ α : Fin 4, ((k α) ^ 2 - 4 * (Real.sin (k α / 2)) ^ 2)
  unfold lapSymbol4D
  dsimp [k2]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ α : Fin 4, ((k α) ^ 2 - 4 * (Real.sin (k α / 2)) ^ 2) ≤ (∑ α : Fin 4, (k α) ^ 4) / 12
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun α _ ↦ (four_sin_sq_half_error (k α)).2
  have h3 : ∑ α : Fin 4, (k α) ^ 4 ≤ k2 ^ 2
  have hsq : ∀ α : Fin 4, (k α) ^ 4 = ((k α) ^ 2) ^ 2
  intro α
  ring
  simp_rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ ↦ sq_nonneg (k α)
  rw [h1]
  linarith
  have hinv_nn : 0 ≤ (lapSymbol4D k)⁻¹ ^ 2 - k2⁻¹ ^ 2
  have h1 : k2⁻¹ ≤ (lapSymbol4D k)⁻¹ := inv_anti₀ hB_pos hB_le_A
  have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hk2_pos.le) h1 2
  linarith
  have hinv_le : (lapSymbol4D k)⁻¹ ^ 2 - k2⁻¹ ^ 2 ≤ (Real.pi ^ 4 / 96) / k2
  have halg : (lapSymbol4D k)⁻¹ ^ 2 - k2⁻¹ ^ 2 = (k2 - lapSymbol4D k) * (k2 + lapSymbol4D k) / (k2 ^ 2 * (lapSymbol4D k) ^ 2)
  · field_simp [hB_pos.ne', hk2_pos.ne']
    ring
  rw [halg]
  have hnum : (k2 - lapSymbol4D k) * (k2 + lapSymbol4D k) ≤ (1 / 6 : ℝ) * k2 ^ 3
  have h1 : 0 ≤ k2 - lapSymbol4D k
  linarith
  have h2 : k2 + lapSymbol4D k ≤ 2 * k2
  linarith
  refine (calc (k2 - lapSymbol4D k) * (k2 + lapSymbol4D k) ≤ (k2 ^ 2 / 12) * (2 * k2) := mul_le_mul hdiff_le h2 (by linarith) (by positivity)
      _ = (1 / 6 : ℝ) * k2 ^ 3 := ?_)
  ring
  have hden : (16 / Real.pi ^ 4) * k2 ^ 4 ≤ k2 ^ 2 * (lapSymbol4D k) ^ 2
  have hsq : ((4 / Real.pi ^ 2) * k2) ^ 2 ≤ (lapSymbol4D k) ^ 2 := pow_le_pow_left₀ (by positivity) hB_ge_A 2
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg k2)
  have hsimp : k2 ^ 2 * ((4 / Real.pi ^ 2) * k2) ^ 2 = (16 / Real.pi ^ 4) * k2 ^ 4
  rw [mul_pow, div_pow]
  ring
  linarith
  have hden_pos : 0 < (16 / Real.pi ^ 4) * k2 ^ 4
  positivity
  refine (calc (k2 - lapSymbol4D k) * (k2 + lapSymbol4D k) / (k2 ^ 2 * (lapSymbol4D k) ^ 2) ≤ ((1 / 6 : ℝ) * k2 ^ 3) / (k2 ^ 2 * (lapSymbol4D k) ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ((1 / 6 : ℝ) * k2 ^ 3) / ((16 / Real.pi ^ 4) * k2 ^ 4) := div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (Real.pi ^ 4 / 96) / k2 := ?_)
  · field_simp [Real.pi_ne_zero, hk2_pos.ne']
    ring
  exact ⟨hk2_pos, hB_pos, hinv_nn, hinv_le⟩

/-- **`BSM2c` (`lattice_spacing_O_a_sq_convergence`).** For a spacing `a > 0` and a momentum `p ≠ 0` with every `|a * p α| ≤ π`, and `p2 = ∑ α, (p α)²`: `0 ≤ a⁴ / (lapSymbol4D (a p))² - p2⁻² ≤ (π⁴ / 96) * (a² / p2)`. -/
theorem lattice_spacing_O_a_sq_convergence {a : ℝ} (ha : 0 < a) {p : Fin 4 → ℝ} (hp_ne : p ≠ 0) (hp_bz : ∀ α : Fin 4, |a * p α| ≤ Real.pi) : let p2 : ℝ := ∑ α : Fin 4, (p α) ^ 2; 0 ≤ a ^ 4 / (lapSymbol4D (fun α ↦ a * p α)) ^ 2 - p2⁻¹ ^ 2 ∧ a ^ 4 / (lapSymbol4D (fun α ↦ a * p α)) ^ 2 - p2⁻¹ ^ 2 ≤ (Real.pi ^ 4 / 96) * (a ^ 2 / p2) := by
  intro p2
  have hap_ne : (fun α ↦ a * p α) ≠ 0
  intro h0
  apply hp_ne
  funext α
  have h := congrFun h0 α
  exact (mul_eq_zero.mp h).resolve_left ha.ne'
  obtain ⟨hk2_pos, hB_pos, hnn, hhi⟩ := lattice_laplacian_vs_continuum_inv_sq_error hap_ne hp_bz
  have hk2_eq : ∑ α : Fin 4, (a * p α) ^ 2 = a ^ 2 * p2
  dsimp [p2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring
  rw [hk2_eq] at hnn hhi hk2_pos
  have hp2_pos : 0 < p2 := pos_of_mul_pos_right hk2_pos (sq_nonneg a)
  have hscale : a ^ 4 * ((lapSymbol4D (fun α ↦ a * p α))⁻¹ ^ 2 - (a ^ 2 * p2)⁻¹ ^ 2) = a ^ 4 / (lapSymbol4D (fun α ↦ a * p α)) ^ 2 - p2⁻¹ ^ 2
  field_simp [ha.ne', hp2_pos.ne', hB_pos.ne']
  rw [← hscale]
  refine ⟨mul_nonneg (pow_nonneg ha.le 4) hnn, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hhi (pow_nonneg ha.le 4)
  have h2 : a ^ 4 * (Real.pi ^ 4 / 96 / (a ^ 2 * p2)) = (Real.pi ^ 4 / 96) * (a ^ 2 / p2)
  field_simp [ha.ne', hp2_pos.ne']
  linarith
end LatticeVsContinuumPropagator

/-! ## Section 3 (`BSM3`). A bound on `log (θ / sin θ)`, the iterates of a flow of the coupling, and a product bound -/

section S3CurvatureDecimationAndHolder

/-- **`BSM3a` (`log_theta_div_sin_ge_sq_div_six`).** For `0 < θ < π`: `θ² / 6 ≤ log (θ / sin θ)`. -/
theorem log_theta_div_sin_ge_sq_div_six {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) : θ ^ 2 / 6 ≤ Real.log (θ / Real.sin θ) := by
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Real.sin t - t * Real.cos t
  intro t ht
  let M : ℝ → ℝ := fun s ↦ Real.sin s - s * Real.cos s
  have hMd : ∀ s, HasDerivAt M (s * Real.sin s) s
  intro s
  have h1 := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))
  refine h1.congr_deriv ?_
  ring
  have hmono : MonotoneOn M (Set.Icc 0 t)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun s _ ↦ (hMd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hMd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [(hMd s).deriv]
  exact mul_nonneg (interior_subset hs).1 (Real.sin_nonneg_of_nonneg_of_le_pi (interior_subset hs).1 ((interior_subset hs).2.trans ht.2))
  simpa [M] using hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
  have hN : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ 3 * Real.sin t - 3 * t * Real.cos t - t ^ 2 * Real.sin t
  intro t ht
  let N : ℝ → ℝ := fun s ↦ 3 * Real.sin s - 3 * s * Real.cos s - s ^ 2 * Real.sin s
  have hNd : ∀ s, HasDerivAt N (s * (Real.sin s - s * Real.cos s)) s
  intro s
  have h1 := ((Real.hasDerivAt_sin s).const_mul 3).sub (((hasDerivAt_id' s).const_mul 3).mul (Real.hasDerivAt_cos s))
  have h2 := (hasDerivAt_pow 2 s).mul (Real.hasDerivAt_sin s)
  refine (h1.sub h2).congr_deriv ?_
  ring
  have hmono : MonotoneOn N (Set.Icc 0 t)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun s _ ↦ (hNd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hNd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [(hNd s).deriv]
  exact mul_nonneg (interior_subset hs).1 (hM s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩)
  simpa [N] using hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
  let h : ℝ → ℝ := fun t ↦ Real.log (t / Real.sin t) - t ^ 2 / 6
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt h ((3 * Real.sin t - 3 * t * Real.cos t - t ^ 2 * Real.sin t) / (3 * t * Real.sin t)) t
  intro t ht
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hlog_eq : ∀ᶠ s in 𝓝 t, h s = Real.log s - Real.log (Real.sin s) - s ^ 2 / 6
  filter_upwards [(isOpen_Ioo.mem_nhds ht)] with s hs
  have hs_sin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  dsimp [h]
  rw [Real.log_div hs.1.ne' hs_sin.ne']
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log s - Real.log (Real.sin s) - s ^ 2 / 6) (t⁻¹ - Real.cos t / Real.sin t - t / 3) t
  have ha := Real.hasDerivAt_log ht.1.ne'
  have hb := (Real.hasDerivAt_log hsin_pos.ne').comp t (Real.hasDerivAt_sin t)
  have hc := (hasDerivAt_pow 2 t).div_const 6
  refine ((ha.sub hb).sub hc).congr_deriv ?_
  · field_simp [hsin_pos.ne']
    ring
  refine (hd1.congr_of_eventuallyEq hlog_eq).congr_deriv ?_
  field_simp [ht.1.ne', hsin_pos.ne']
  have hmono : MonotoneOn h (Set.Ioo 0 Real.pi)
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 Real.pi) (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have ht : t ∈ Set.Ioo (0 : ℝ) Real.pi := interior_subset ht
  rw [(hderiv t ht).deriv]
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  exact div_nonneg (hN t ⟨ht.1.le, ht.2.le⟩) (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) hsin_pos.le)
  have hsin_div_tend : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (nhds 1)
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0))
  rw [Real.cos_zero] at hd
  have hd' := hd.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) ↦ hx.ne'))
  refine hd'.congr fun t ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]
  have ht_div_sin_tend : Tendsto (fun t : ℝ ↦ t / Real.sin t) (𝓝[>] 0) (nhds 1)
  have hinv := hsin_div_tend.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr fun t ↦ ?_
  rw [inv_div]
  have hh_tend : Tendsto h (𝓝[>] 0) (nhds 0)
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp ht_div_sin_tend
  rw [Real.log_one] at hlog
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 6) (𝓝[>] 0) (nhds 0)
  have h1 : Continuous (fun t : ℝ ↦ t ^ 2 / 6) := (continuous_pow 2).div_const 6
  have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 / 6) (𝓝[>] (0 : ℝ)) (nhds ((0 : ℝ) ^ 2 / 6)) := (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa using h2
  simpa [h] using hlog.sub hsq
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t ≤ h θ
  filter_upwards [Ioo_mem_nhdsGT hθ0] with t ht
  exact hmono ⟨ht.1, ht.2.trans hθπ⟩ ⟨hθ0, hθπ⟩ ht.2.le
  have h0_le : 0 ≤ h θ := le_of_tendsto hh_tend hev
  dsimp [h] at h0_le
  linarith

/-- The map `β ↦ b ^ (D - 4) * β - 2 * κ * (b ^ (D - 2) - 1)` of a coupling, with a dimension `D`, a scale factor `b` and a constant `κ`. -/
def mkFlowStep (D : ℕ) (b κ β : ℝ) : ℝ := b ^ (D - 4) * β - 2 * κ * (b ^ (D - 2) - 1)

/-- **`BSM3c` (`mkFlow_4D_u1_fixed`).** At `D = 4` and `κ = 0` every `β` is a fixed point of the map: all its iterates are `β`. -/
theorem mkFlow_4D_u1_fixed (b β : ℝ) (n : ℕ) : (mkFlowStep 4 b 0)^[n] β = β := by
  induction' n with n ih
  simp
  rw [Function.iterate_succ_apply', ih]
  simp [mkFlowStep]

/-- **`BSM3d` (`mkFlow_4D_su2_reaches_strong_coupling`).** At `D = 4`, `κ = 1/6` and `b > 1` the `n`-th iterate of `β₀` is `β₀ - n * ((b² - 1) / 3)`, and for every `β_low` some iterate is at most `β_low`. -/
theorem mkFlow_4D_su2_reaches_strong_coupling {b : ℝ} (hb : 1 < b) (β₀ β_low : ℝ) : (∀ n : ℕ, (mkFlowStep 4 b (1 / 6))^[n] β₀ = β₀ - (n : ℝ) * ((b ^ 2 - 1) / 3)) ∧ ∃ n : ℕ, (mkFlowStep 4 b (1 / 6))^[n] β₀ ≤ β_low := by
  have hstep : ∀ β : ℝ, mkFlowStep 4 b (1 / 6) β = β - (b ^ 2 - 1) / 3 := by
    intro β
    have e1 : (4 - 4 : ℕ) = 0 := rfl
    have e2 : (4 - 2 : ℕ) = 2 := rfl
    rw [mkFlowStep, e1, e2, pow_zero, one_mul]
    ring
  have hiter : ∀ n : ℕ, (mkFlowStep 4 b (1 / 6))^[n] β₀ = β₀ - (n : ℝ) * ((b ^ 2 - 1) / 3)
  intro n
  induction' n with n ih
  simp
  rw [Function.iterate_succ_apply', ih, hstep]
  push_cast
  ring
  refine ⟨hiter, ?_⟩
  have hdrop : 0 < (b ^ 2 - 1) / 3
  nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((β₀ - β_low) / ((b ^ 2 - 1) / 3))
  refine ⟨n, ?_⟩
  rw [hiter n]
  have h1 := (div_lt_iff₀ hdrop).mp hn
  linarith

/-- **`BSM3e` (`mkFlow_5D_su2_fixed_point_dichotomy`).** At `D = 5`, `κ = 1/6` and `b > 1` the point `β⋆ = (b² + b + 1) / 3` is fixed, the `n`-th iterate of `β₀` is `β⋆ + bⁿ * (β₀ - β⋆)`, and the iterates tend to `+∞` for `β₀ > β⋆` and to `-∞` for `β₀ < β⋆`. -/
theorem mkFlow_5D_su2_fixed_point_dichotomy {b : ℝ} (hb : 1 < b) (β₀ : ℝ) : let β_star : ℝ := (b ^ 2 + b + 1) / 3; mkFlowStep 5 b (1 / 6) β_star = β_star ∧ (∀ n : ℕ, (mkFlowStep 5 b (1 / 6))^[n] β₀ = β_star + b ^ n * (β₀ - β_star)) ∧ (β_star < β₀ → Tendsto (fun n : ℕ ↦ (mkFlowStep 5 b (1 / 6))^[n] β₀) atTop atTop) ∧ (β₀ < β_star → Tendsto (fun n : ℕ ↦ (mkFlowStep 5 b (1 / 6))^[n] β₀) atTop atBot) := by
  intro β_star
  have hstep : ∀ β : ℝ, mkFlowStep 5 b (1 / 6) β = b * β - (b ^ 3 - 1) / 3 := by
    intro β
    have e1 : (5 - 4 : ℕ) = 1 := rfl
    have e2 : (5 - 2 : ℕ) = 3 := rfl
    rw [mkFlowStep, e1, e2, pow_one]
    ring
  have hfix : mkFlowStep 5 b (1 / 6) β_star = β_star
  rw [hstep]
  dsimp [β_star]
  ring
  have hiter : ∀ n : ℕ, (mkFlowStep 5 b (1 / 6))^[n] β₀ = β_star + b ^ n * (β₀ - β_star)
  intro n
  induction' n with n ih
  simp
  rw [Function.iterate_succ_apply', ih, hstep]
  dsimp [β_star]
  rw [pow_succ]
  ring
  refine ⟨hfix, hiter, ?_, ?_⟩
  intro hgt
  simp_rw [hiter]
  have h1 := (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const (sub_pos.mpr hgt)
  exact Filter.tendsto_atTop_add_const_left _ β_star h1
  intro hlt
  simp_rw [hiter]
  have h1 := (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const_of_neg (sub_neg.mpr hlt)
  exact Filter.tendsto_atBot_add_const_left _ β_star h1

/-- **`BSM3b` (`bond_moving_holder_upper_bound`).** For nonnegative weights `μ` on a finite set and `m ≥ 1` nonnegative functions `f j`: `∑ ω, μ ω * ∏ j, f j ω ≤ ∏ j, (∑ ω, μ ω * (f j ω) ^ m) ^ (1 / m)`. -/
theorem bond_moving_holder_upper_bound {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 1 ≤ m) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Fin m → Ω → ℝ} (hf : ∀ j ω, 0 ≤ f j ω) : ∑ ω : Ω, μ ω * ∏ j : Fin m, f j ω ≤ ∏ j : Fin m, (∑ ω : Ω, μ ω * (f j ω) ^ m) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let A : Fin m → ℝ := fun j ↦ (∑ ω : Ω, μ ω * (f j ω) ^ m) ^ ((1 : ℝ) / (m : ℝ))
  have hA_nn : ∀ j, 0 ≤ A j := fun j ↦ Real.rpow_nonneg (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hμ ω) (pow_nonneg (hf j ω) m)) _
  by_cases hzero : ∃ j₀ : Fin m, ∑ ω : Ω, μ ω * (f j₀ ω) ^ m = 0
  rcases hzero with ⟨j₀, hj₀⟩
  have hprod0 : ∀ ω : Ω, μ ω * ∏ j : Fin m, f j ω = 0
  intro ω
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_nonneg (hμ x) (pow_nonneg (hf j₀ x) m))).mp hj₀ ω (Finset.mem_univ ω)
  rcases mul_eq_zero.mp hterm with hμ0 | hf0
  rw [hμ0, zero_mul]
  have hfj0 : f j₀ ω = 0 := (pow_eq_zero_iff (Nat.one_le_iff_ne_zero.mp hm)).mp hf0
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hfj0, mul_zero]
  simp_rw [hprod0, Finset.sum_const_zero]
  exact Finset.prod_nonneg fun j _ ↦ hA_nn j
  push Not at hzero
  have hsum_pos : ∀ j : Fin m, 0 < ∑ ω : Ω, μ ω * (f j ω) ^ m := fun j ↦ lt_of_le_of_ne (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hμ ω) (pow_nonneg (hf j ω) m)) (Ne.symm (hzero j))
  have hA_pos : ∀ j : Fin m, 0 < A j := fun j ↦ Real.rpow_pos_of_pos (hsum_pos j) _
  have hAm : ∀ j : Fin m, (A j) ^ m = ∑ ω : Ω, μ ω * (f j ω) ^ m
  intro j
  dsimp [A]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hsum_pos j).le]
  have h1 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hm_pos.ne'
  rw [h1, Real.rpow_one]
  have hpt : ∀ ω : Ω, ∏ j : Fin m, (f j ω / A j) ≤ (1 / (m : ℝ)) * ∑ j : Fin m, (f j ω / A j) ^ m
  intro ω
  have hw : ∑ _j : Fin m, ((1 : ℝ) / (m : ℝ)) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hm_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ) / (m : ℝ)) (fun j ↦ (f j ω / A j) ^ m) (fun _ _ ↦ by positivity) hw (fun j _ ↦ pow_nonneg (div_nonneg (hf j ω) (hA_pos j).le) m)
  have hL : ∏ j : Fin m, ((f j ω / A j) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = ∏ j : Fin m, (f j ω / A j)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hf j ω) (hA_pos j).le), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rw [hL, ← Finset.mul_sum] at hamgm
  exact hamgm
  have hnorm : ∑ ω : Ω, μ ω * ∏ j : Fin m, (f j ω / A j) ≤ 1
  refine (calc ∑ ω : Ω, μ ω * ∏ j : Fin m, (f j ω / A j) ≤ ∑ ω : Ω, μ ω * ((1 / (m : ℝ)) * ∑ j : Fin m, (f j ω / A j) ^ m) := Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω) (hμ ω)
      _ = (1 / (m : ℝ)) * ∑ j : Fin m, (∑ ω : Ω, μ ω * (f j ω) ^ m) / (A j) ^ m := ?_
      _ = (1 / (m : ℝ)) * ∑ _j : Fin m, (1 : ℝ) := ?_
      _ = 1 := ?_)
  simp_rw [← mul_assoc, mul_comm _ (1 / (m : ℝ)), mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [div_pow]
  ring
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hAm j, div_self (hsum_pos j).ne']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div_mul_cancel hm_pos.ne']
  have hprod_pos : 0 < ∏ j : Fin m, A j := Finset.prod_pos fun j _ ↦ hA_pos j
  have hdiv : (∑ ω : Ω, μ ω * ∏ j : Fin m, f j ω) / (∏ j : Fin m, A j) = ∑ ω : Ω, μ ω * ∏ j : Fin m, (f j ω / A j)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.prod_div_distrib, mul_div_assoc]
  rw [← hdiv] at hnorm
  exact (div_le_one hprod_pos).mp hnorm
end S3CurvatureDecimationAndHolder
end
end Aperanton.BalabanShermanMorrisonAndTomboulisDecimation4D
