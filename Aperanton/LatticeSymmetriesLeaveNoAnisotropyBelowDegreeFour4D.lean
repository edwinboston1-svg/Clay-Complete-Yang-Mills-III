/-
  Aperanton.LatticeSymmetriesLeaveNoAnisotropyBelowDegreeFour4D
  The 384 symmetries of the hypercubic lattice leave no rotation-breaking term below degree four:
  a cubic Taylor polynomial invariant under them is a constant plus a multiple of the squared
  norm, and is therefore invariant under every rotation.
-/
import Aperanton.O4EuclideanRestoration

set_option linter.style.header false

/-!
# The lattice symmetries leave no anisotropy below degree four

Let `P x = a + ∑ l μ x μ + ∑ M μ ν x μ x ν + ∑ t μ ν ρ x μ x ν x ρ` be a polynomial of degree at
most three on `ℝ⁴`, invariant under the 384 signed permutations of the axes
(`HyperoctahedralPerm4`, acting by `actHyperoctahedral4`).

* `actHyperoctahedral4_inversion`: the central inversion `x ↦ -x` is one of the 384.
* `linPart_eq_zero`, `cubPart_eq_zero`: the linear and the cubic part vanish identically. The
  inversion changes the sign of both, and the scaling `x ↦ 2 x` separates them.
* `quadPart_eq_mul_normSq4`: the quadratic part is `M 0 0 * normSq4 x`. The reflections of single
  axes remove the mixed terms and the transpositions equate the diagonal ones.
* `taylor3_eq_of_hyperoctahedral_invariant`: `P x = a + M 0 0 * normSq4 x`.
* `taylor3_orthogonal_invariant`: `P (R x) = P x` for every orthogonal matrix `R`.
* `quartic_anisotropy_at_degree_four`: the bound is sharp. The quartic `spin4Harmonic4D` is
  invariant under the 384 and takes two values on the unit sphere.

In a field theory on the hypercubic lattice a term of the action of degree `k` in the momenta has
dimension `4 + (k - 2)`. Degree four is dimension six: a rotation-breaking term first appears
there, two powers of the lattice spacing below the leading term, so the anisotropy of a
correlation at distance `r` falls like `(a / r) ^ 2`.
-/

namespace Aperanton.LatticeSymmetriesLeaveNoAnisotropyBelowDegreeFour4D

open Matrix Finset
open Aperanton.O4Restoration

/-- the linear part of a Taylor polynomial -/
def linPart (l : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ μ, l μ * x μ

/-- the quadratic part of a Taylor polynomial -/
def quadPart (M : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, M μ ν * x μ * x ν

/-- the cubic part of a Taylor polynomial -/
def cubPart (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ ρ, t μ ν ρ * x μ * x ν * x ρ

/-- a polynomial of degree at most three on `ℝ⁴` -/
def taylor3 (a : ℝ) (l : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (t : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) : ℝ := a + linPart l x + quadPart M x + cubPart t x

/-- the central inversion is one of the 384 lattice symmetries -/
theorem actHyperoctahedral4_inversion (x : Fin 4 → ℝ) :
    actHyperoctahedral4 ((1 : Equiv.Perm (Fin 4)), fun _ => true) x = -x := by
  funext μ
  simp [actHyperoctahedral4]

theorem linPart_neg (l : Fin 4 → ℝ) (x : Fin 4 → ℝ) : linPart l (-x) = -linPart l x := by
  simp [linPart, Finset.sum_neg_distrib]

theorem quadPart_neg (M : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : quadPart M (-x) = quadPart M x := by
  simp [quadPart]

theorem cubPart_neg (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    cubPart t (-x) = -cubPart t x := by
  simp [cubPart, Finset.sum_neg_distrib]

theorem linPart_two (l : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    linPart l ((2 : ℝ) • x) = 2 * linPart l x := by
  simp only [linPart, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun μ _ => by ring)

theorem cubPart_two (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    cubPart t ((2 : ℝ) • x) = 8 * cubPart t x := by
  simp only [cubPart, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ =>
    Finset.sum_congr rfl (fun ρ _ => by ring)))

section invariant

variable {a : ℝ} {l : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ} {t : Fin 4 → Fin 4 → Fin 4 → ℝ}

/-- the odd parts cancel: the inversion gives `linPart l x + cubPart t x = 0` -/
theorem linPart_add_cubPart_eq_zero
    (hinv : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      taylor3 a l M t (actHyperoctahedral4 g x) = taylor3 a l M t x) (x : Fin 4 → ℝ) :
    linPart l x + cubPart t x = 0 := by
  have h := hinv ((1 : Equiv.Perm (Fin 4)), fun _ => true) x
  rw [actHyperoctahedral4_inversion] at h
  unfold taylor3 at h
  rw [linPart_neg, quadPart_neg, cubPart_neg] at h
  linarith

/-- **No cubic term.** The cubic part of an invariant polynomial vanishes. -/
theorem cubPart_eq_zero
    (hinv : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      taylor3 a l M t (actHyperoctahedral4 g x) = taylor3 a l M t x) (x : Fin 4 → ℝ) :
    cubPart t x = 0 := by
  have h1 := linPart_add_cubPart_eq_zero hinv x
  have h2 := linPart_add_cubPart_eq_zero hinv ((2 : ℝ) • x)
  rw [linPart_two, cubPart_two] at h2
  linarith

/-- **No linear term.** The linear part of an invariant polynomial vanishes. -/
theorem linPart_eq_zero
    (hinv : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      taylor3 a l M t (actHyperoctahedral4 g x) = taylor3 a l M t x) (x : Fin 4 → ℝ) :
    linPart l x = 0 := by
  have h1 := linPart_add_cubPart_eq_zero hinv x
  have h2 := cubPart_eq_zero hinv x
  linarith

/-- the quadratic part of an invariant polynomial is itself invariant -/
theorem quadPart_invariant
    (hinv : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      taylor3 a l M t (actHyperoctahedral4 g x) = taylor3 a l M t x)
    (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ) :
    quadPart M (actHyperoctahedral4 g x) = quadPart M x := by
  have h := hinv g x
  unfold taylor3 at h
  rw [linPart_eq_zero hinv, cubPart_eq_zero hinv, linPart_eq_zero hinv, cubPart_eq_zero hinv] at h
  linarith

end invariant

/-- **The quadratic part is a multiple of the squared norm.** A quadratic form invariant under the
384 lattice symmetries is `M 0 0 * normSq4`. -/
theorem quadPart_eq_mul_normSq4 (M : Fin 4 → Fin 4 → ℝ)
    (hQ : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      quadPart M (actHyperoctahedral4 g x) = quadPart M x) (x : Fin 4 → ℝ) :
    quadPart M x = M 0 0 * normSq4 x := by
  have d1 : M 1 1 = M 0 0 := by
    have h := hQ (Equiv.swap 0 1, fun _ => false) (fun ρ => if ρ = 0 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four, Equiv.swap_apply_def] at h
    linarith
  have d2 : M 2 2 = M 0 0 := by
    have h := hQ (Equiv.swap 0 2, fun _ => false) (fun ρ => if ρ = 0 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four, Equiv.swap_apply_def] at h
    linarith
  have d3 : M 3 3 = M 0 0 := by
    have h := hQ (Equiv.swap 0 3, fun _ => false) (fun ρ => if ρ = 0 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four, Equiv.swap_apply_def] at h
    linarith
  have s01 : M 0 1 + M 1 0 = 0 := by
    have h := hQ ((1 : Equiv.Perm (Fin 4)), fun ρ => decide (ρ = 1))
      (fun ρ => if ρ = 0 then 1 else if ρ = 1 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four] at h
    linarith
  have s02 : M 0 2 + M 2 0 = 0 := by
    have h := hQ ((1 : Equiv.Perm (Fin 4)), fun ρ => decide (ρ = 2))
      (fun ρ => if ρ = 0 then 1 else if ρ = 2 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four] at h
    linarith
  have s03 : M 0 3 + M 3 0 = 0 := by
    have h := hQ ((1 : Equiv.Perm (Fin 4)), fun ρ => decide (ρ = 3))
      (fun ρ => if ρ = 0 then 1 else if ρ = 3 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four] at h
    linarith
  have s12 : M 1 2 + M 2 1 = 0 := by
    have h := hQ ((1 : Equiv.Perm (Fin 4)), fun ρ => decide (ρ = 2))
      (fun ρ => if ρ = 1 then 1 else if ρ = 2 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four] at h
    linarith
  have s13 : M 1 3 + M 3 1 = 0 := by
    have h := hQ ((1 : Equiv.Perm (Fin 4)), fun ρ => decide (ρ = 3))
      (fun ρ => if ρ = 1 then 1 else if ρ = 3 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four] at h
    linarith
  have s23 : M 2 3 + M 3 2 = 0 := by
    have h := hQ ((1 : Equiv.Perm (Fin 4)), fun ρ => decide (ρ = 3))
      (fun ρ => if ρ = 2 then 1 else if ρ = 3 then 1 else 0)
    simp [quadPart, actHyperoctahedral4, Fin.sum_univ_four] at h
    linarith
  simp only [quadPart, normSq4, Fin.sum_univ_four]
  linear_combination (x 1) ^ 2 * d1 + (x 2) ^ 2 * d2 + (x 3) ^ 2 * d3 + x 0 * x 1 * s01 +
    x 0 * x 2 * s02 + x 0 * x 3 * s03 + x 1 * x 2 * s12 + x 1 * x 3 * s13 + x 2 * x 3 * s23

/-- **No anisotropy below degree four.** A polynomial of degree at most three invariant under the
384 lattice symmetries is a constant plus a multiple of the squared norm. -/
theorem taylor3_eq_of_hyperoctahedral_invariant {a : ℝ} {l : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    {t : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hinv : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      taylor3 a l M t (actHyperoctahedral4 g x) = taylor3 a l M t x) (x : Fin 4 → ℝ) :
    taylor3 a l M t x = a + M 0 0 * normSq4 x := by
  unfold taylor3
  rw [linPart_eq_zero hinv, cubPart_eq_zero hinv,
    quadPart_eq_mul_normSq4 M (quadPart_invariant hinv) x]
  ring

/-- **Rotation invariance below degree four.** A polynomial of degree at most three invariant under
the 384 lattice symmetries is invariant under every orthogonal matrix. -/
theorem taylor3_orthogonal_invariant {a : ℝ} {l : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    {t : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hinv : ∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      taylor3 a l M t (actHyperoctahedral4 g x) = taylor3 a l M t x)
    (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    taylor3 a l M t (Matrix.mulVec R.1 x) = taylor3 a l M t x := by
  rw [taylor3_eq_of_hyperoctahedral_invariant hinv, taylor3_eq_of_hyperoctahedral_invariant hinv,
    normSq4_orthogonal_mulVec]

/-- **Degree four is the first anisotropic degree.** The quartic `spin4Harmonic4D` is invariant
under the 384 lattice symmetries and takes the two values `1/2` and `-1/4` at two points of the
unit sphere, so it is not a function of the squared norm. -/
theorem quartic_anisotropy_at_degree_four :
    (∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      spin4Harmonic4D (actHyperoctahedral4 g x) = spin4Harmonic4D x) ∧
    ∃ x y : Fin 4 → ℝ, normSq4 x = normSq4 y ∧ spin4Harmonic4D x ≠ spin4Harmonic4D y := by
  obtain ⟨-, hinv, -, h1, h2, h3, h4⟩ := hyperoctahedral4_invariance_and_harmonic_anisotropy
  refine ⟨hinv, _, _, h1.trans h2.symm, ?_⟩
  rw [h3, h4]
  norm_num

end Aperanton.LatticeSymmetriesLeaveNoAnisotropyBelowDegreeFour4D
