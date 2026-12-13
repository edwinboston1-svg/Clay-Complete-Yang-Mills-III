/-
  Aperanton.BlockRescalingOfTheWilsonSymbolHalvesTheSpacing4D
  One block rescaling of the momentum kernel halves the lattice spacing of the Wilson symbol:
  after j rungs its direction-dependent term is divided by 4^j and its sixth-order remainder by
  16^j, and the rotation-invariant square of the momentum is the limit.
-/
import Aperanton.BlockRescalingOfTheMomentumKernelByDegree4D
import Aperanton.SymanzikImprovedPropagator4D

set_option linter.style.header false

/-!
# The block rescaling of the Wilson symbol

Root 1097: the block rescaling `K ↦ 4 K (k / 2)` multiplies a term of degree `n` by `2 ^ (2 − n)`.
The library's `latLaplacian4 a p = ∑ μ, (4 / a²) sin² (a p μ / 2)` is the scalar symbol of the
quadratic part of Wilson's action at the lattice spacing `a`, with the decomposition
`‖p‖² − (a²/24) ‖p‖⁴ − (a²/12) Q₄ p` up to `(a⁴/360) ∑ p μ ^ 6`
(`latLaplacian4_harmonic_decomposition`).

* `rescale_latLaplacian4`: `rescale (latLaplacian4 a) = latLaplacian4 (a / 2)`.
* `rescale_iterate_latLaplacian4`: `rescale^[j] (latLaplacian4 a) = latLaplacian4 (a / 2 ^ j)`.
* `wilsonSymbol_after_rungs`: after `j` rungs the symbol is
  `‖p‖² − (a²/24) 4^{−j} ‖p‖⁴ − (a²/12) 4^{−j} Q₄ p` up to `(a⁴/360) 16^{−j} ∑ p μ ^ 6`, from below
  and from above.
* `wilsonSymbol_anisotropy_after_rungs`: for every orthogonal `R`,
  `|rescale^[j] (latLaplacian4 a) (R p) − rescale^[j] (latLaplacian4 a) p| ≤ (a²/12) 4^{−j} ‖p‖⁴`.
* `wilsonSymbol_tendsto_normSq4`: `rescale^[j] (latLaplacian4 a) p → ‖p‖²` as `j → ∞`.

The direction-dependent term of Wilson's quadratic form is `−(a²/12) Q₄`, of degree four, and each
rung divides it by four: the rate `(a/r)²` with its constant, on Wilson's own symbol.
-/

namespace Aperanton.BlockRescalingOfTheWilsonSymbolHalvesTheSpacing4D

open Filter Topology
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SymanzikImprovedPropagator4D
open Aperanton.BlockRescalingOfTheMomentumKernelByDegree4D

/-- **One block rescaling halves the lattice spacing of the Wilson symbol.** -/
theorem rescale_latLaplacian4 (a : ℝ) : rescale (latLaplacian4 a) = latLaplacian4 (a / 2) := by
  funext p
  unfold rescale latLaplacian4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have e : a * ((1 / 2 : ℝ) • p) μ / 2 = a / 2 * p μ / 2 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : 4 / (a / 2) ^ 2 = 4 * (4 / a ^ 2) := by
    rw [show (a / 2) ^ 2 = a ^ 2 / 4 by ring, div_div_eq_mul_div, mul_div_assoc]
  rw [e, e2, mul_assoc]

/-- `j` block rescalings divide the lattice spacing by `2 ^ j` -/
theorem rescale_iterate_latLaplacian4 (a : ℝ) (j : ℕ) :
    rescale^[j] (latLaplacian4 a) = latLaplacian4 (a / 2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, rescale_latLaplacian4, div_div, ← pow_succ]

theorem spacing_sq (a : ℝ) (j : ℕ) : (a / 2 ^ j) ^ 2 = a ^ 2 * (1 / 4) ^ j := by
  have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [div_pow, h4, one_div_pow, mul_one_div]

theorem spacing_pow_four (a : ℝ) (j : ℕ) : (a / 2 ^ j) ^ 4 = a ^ 4 * (1 / 16) ^ j := by
  have h16 : ((2 : ℝ) ^ j) ^ 4 = 16 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [div_pow, h16, one_div_pow, mul_one_div]

/-- **The Wilson symbol after `j` rungs.** -/
theorem wilsonSymbol_after_rungs {a : ℝ} (ha : a ≠ 0) (j : ℕ) (p : Euclid4) :
    0 ≤ rescale^[j] (latLaplacian4 a) p -
        (normSq4 p - (a ^ 2 / 24) * (1 / 4) ^ j * (normSq4 p) ^ 2 -
          (a ^ 2 / 12) * (1 / 4) ^ j * quarticHarmonic4 p) ∧
      rescale^[j] (latLaplacian4 a) p -
        (normSq4 p - (a ^ 2 / 24) * (1 / 4) ^ j * (normSq4 p) ^ 2 -
          (a ^ 2 / 12) * (1 / 4) ^ j * quarticHarmonic4 p) ≤
        (a ^ 4 / 360) * (1 / 16) ^ j * ∑ μ : Fin 4, (p μ) ^ 6 := by
  obtain ⟨h1, h2⟩ := latLaplacian4_harmonic_decomposition
    (div_ne_zero ha (pow_ne_zero j two_ne_zero)) p
  rw [spacing_sq] at h1 h2
  rw [spacing_pow_four] at h2
  rw [rescale_iterate_latLaplacian4]
  constructor <;> linarith

/-- **The direction dependence of the Wilson symbol after `j` rungs.** -/
theorem wilsonSymbol_anisotropy_after_rungs {a : ℝ} (ha : a ≠ 0) (j : ℕ)
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.transpose * R = 1) (p : Euclid4) :
    |rescale^[j] (latLaplacian4 a) (R.mulVec p) - rescale^[j] (latLaplacian4 a) p| ≤
      (a ^ 2 / 12) * (1 / 4) ^ j * (normSq4 p) ^ 2 := by
  have h := latLaplacian4_o4_anisotropy_bound
    (div_ne_zero ha (pow_ne_zero j two_ne_zero)) hR p
  rw [spacing_sq] at h
  rw [rescale_iterate_latLaplacian4]
  linarith

/-- **The square of the momentum is the limit of the rescaled Wilson symbol.** -/
theorem wilsonSymbol_tendsto_normSq4 {a : ℝ} (ha : a ≠ 0) (p : Euclid4) :
    Tendsto (fun j : ℕ => rescale^[j] (latLaplacian4 a) p) atTop (𝓝 (normSq4 p)) := by
  have hlim : Tendsto (fun j : ℕ => a ^ 2 / 12 * (normSq4 p) ^ 2 * (1 / 4 : ℝ) ^ j) atTop
      (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (a ^ 2 / 12 * (normSq4 p) ^ 2)
    rwa [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _)
    (fun j => ?_) hlim)
  have h := (latLaplacian4_continuum_defect
    (div_ne_zero ha (pow_ne_zero j two_ne_zero)) p).2.2
  rw [spacing_sq] at h
  rw [Real.norm_eq_abs, rescale_iterate_latLaplacian4]
  linarith

end Aperanton.BlockRescalingOfTheWilsonSymbolHalvesTheSpacing4D
