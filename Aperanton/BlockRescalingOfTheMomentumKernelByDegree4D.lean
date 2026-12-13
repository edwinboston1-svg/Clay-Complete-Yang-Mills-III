/-
  Aperanton.BlockRescalingOfTheMomentumKernelByDegree4D
  One block step rescales the momentum kernel of the action: a term of degree n is multiplied by
  2^(2 - n). A mass term grows, the quadratic term is fixed, and the quartic term, where the
  anisotropy first lives, shrinks by one quarter per rung.
-/
import Aperanton.LatticeSymmetriesLeaveNoAnisotropyBelowDegreeFour4D

set_option linter.style.header false

/-!
# The block rescaling of the momentum kernel, degree by degree

A block step doubles the lattice spacing. In lattice units a momentum `k` of the coarse lattice is
the momentum `k / 2` of the fine one, and the field is normalized so that the term `c |k|²` of the
kernel keeps its coefficient: the rescaled kernel is `rescale K k = 4 * K ((1/2) • k)`.

* `rescale_homogeneous`: for `K` homogeneous of degree `n`, `rescale K = 2 ^ (2 - n) • K`. A term
  of degree `n` in the momenta has dimension `d = n + 2`, so the factor is `2 ^ (4 - d)`.
* `rescale_const`: a constant (a mass term, dimension 2) is multiplied by `4`.
* `rescale_normSq4`: the term `c |k|²` (dimension 4) is fixed.
* `rescale_iterate_quadratic_add_quartic`: after `j` steps a kernel `c |k|² + Q k` with `Q`
  homogeneous of degree four is `c |k|² + (1/4) ^ j * Q k`.
* `anisotropy_after_rungs`: for every orthogonal matrix `R`, the anisotropy
  `K (R k) - K k` of the kernel after `j` steps is `(1/4) ^ j` times that of the quartic term.
* `spin4Harmonic4D_smul`: the quartic harmonic of the lattice is homogeneous of degree four, so it
  is such a term.

With root 1090 (no rotation-breaking term below degree four) this is the factor `(a / r) ^ 2` of
the anisotropy at the distance `r = 2 ^ j a`.
-/

namespace Aperanton.BlockRescalingOfTheMomentumKernelByDegree4D

open Matrix Finset
open Aperanton.O4Restoration

/-- the block rescaling of a momentum kernel -/
noncomputable def rescale (K : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ :=
  fun k => 4 * K ((1 / 2 : ℝ) • k)

/-- **The factor of a term of degree `n`.** For `K` homogeneous of degree `n`,
`rescale K k = 2 ^ (2 - n) * K k`. -/
theorem rescale_homogeneous {K : (Fin 4 → ℝ) → ℝ} {n : ℕ}
    (hK : ∀ (t : ℝ) (k : Fin 4 → ℝ), K (t • k) = t ^ n * K k) (k : Fin 4 → ℝ) :
    rescale K k = (2 : ℝ) ^ ((2 : ℤ) - n) * K k := by
  unfold rescale
  rw [hK, zpow_sub₀ (two_ne_zero), zpow_natCast]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have e : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [one_div, inv_pow, one_div]
  rw [e]
  field_simp
  ring

/-- a mass term is relevant: a constant is multiplied by `4` -/
theorem rescale_const (a : ℝ) (k : Fin 4 → ℝ) : rescale (fun _ => a) k = 4 * a := rfl

/-- the squared norm scales with degree two -/
theorem normSq4_smul (t : ℝ) (k : Fin 4 → ℝ) : normSq4 (t • k) = t ^ 2 * normSq4 k := by
  simp only [normSq4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun μ _ => by ring)

/-- the marginal term: `c |k|²` is fixed by the rescaling -/
theorem rescale_normSq4 (c : ℝ) (k : Fin 4 → ℝ) :
    rescale (fun k => c * normSq4 k) k = c * normSq4 k := by
  change 4 * (c * normSq4 ((1 / 2 : ℝ) • k)) = c * normSq4 k
  rw [normSq4_smul]
  ring

/-- **The kernel after `j` steps.** For `Q` homogeneous of degree four,
`rescale^[j] (c |k|² + Q) = c |k|² + (1/4) ^ j * Q`. -/
theorem rescale_iterate_quadratic_add_quartic {Q : (Fin 4 → ℝ) → ℝ}
    (hQ : ∀ (t : ℝ) (k : Fin 4 → ℝ), Q (t • k) = t ^ 4 * Q k) (c : ℝ) (j : ℕ) (k : Fin 4 → ℝ) :
    rescale^[j] (fun k => c * normSq4 k + Q k) k = c * normSq4 k + (1 / 4 : ℝ) ^ j * Q k := by
  induction j generalizing k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change 4 * rescale^[i] (fun k => c * normSq4 k + Q k) ((1 / 2 : ℝ) • k) = _
    rw [ih, normSq4_smul, hQ]
    ring

/-- **The anisotropy after `j` rungs.** For every orthogonal matrix `R`, the kernel after `j` steps
differs between `R k` and `k` by `(1/4) ^ j` times the difference of the quartic term. -/
theorem anisotropy_after_rungs {Q : (Fin 4 → ℝ) → ℝ}
    (hQ : ∀ (t : ℝ) (k : Fin 4 → ℝ), Q (t • k) = t ^ 4 * Q k) (c : ℝ) (j : ℕ)
    (R : Matrix.orthogonalGroup (Fin 4) ℝ) (k : Fin 4 → ℝ) :
    rescale^[j] (fun k => c * normSq4 k + Q k) (Matrix.mulVec R.1 k) -
        rescale^[j] (fun k => c * normSq4 k + Q k) k =
      (1 / 4 : ℝ) ^ j * (Q (Matrix.mulVec R.1 k) - Q k) := by
  rw [rescale_iterate_quadratic_add_quartic hQ, rescale_iterate_quadratic_add_quartic hQ,
    normSq4_orthogonal_mulVec]
  ring

/-- the quartic harmonic of the lattice is homogeneous of degree four -/
theorem spin4Harmonic4D_smul (t : ℝ) (k : Fin 4 → ℝ) :
    spin4Harmonic4D (t • k) = t ^ 4 * spin4Harmonic4D k := by
  unfold spin4Harmonic4D
  rw [normSq4_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

end Aperanton.BlockRescalingOfTheMomentumKernelByDegree4D
