/-
  Aperanton.ConvergenceOnADenseSetWithOneSeminormBoundIsConvergenceEverywhere
  A sequence of linear functionals that converges on a set dense for one seminorm, and is bounded
  by that seminorm with one constant, converges at every vector; the limit is linear and has the
  same bound.
-/
import Mathlib

set_option linter.style.header false
set_option autoImplicit false

/-!
# Convergence on a dense set with one seminorm bound is convergence everywhere

## What it proves
* `CDS1` (`exists_tendsto_of_seminorm_bound_of_dense`): FROM linear functionals `T n` on a real
  vector space with `|T n x| ≤ C p x` for one seminorm `p` and one constant `C`, a set `S` that
  is dense for `p`, and convergence of `T n y` at every `y` of `S`: `T n x` converges at every
  `x`.
* `CDS2` (`limit_bound_of_seminorm_bound`): a limit of `T n x` is at most `C p x` in absolute
  value.
* `CDS3` (`eq_of_seminorm_bound_of_dense`): two linear functionals, each bounded by the seminorm
  with a constant, that agree on a set dense for the seminorm agree at every vector: a limit on
  a dense set has at most one extension with a bound.

## Its use
The passage of a limit of lattice correlations from a class of test functions to a larger one
asks exactly these two inputs: the density of the class for a seminorm, and one bound of the
lattice correlations by that seminorm along the whole sequence.

## From which hypotheses
The ones each statement names. No object of the lattice theory enters.
-/

namespace Aperanton.ConvergenceOnADenseSet

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **`CDS1`.** Convergence on a set dense for one seminorm, with one bound by that seminorm, is
convergence everywhere. -/
theorem exists_tendsto_of_seminorm_bound_of_dense (p : Seminorm ℝ E) (T : ℕ → E →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ n x, |T n x| ≤ C * p x) (S : Set E)
    (hS : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, p (x - y) < ε)
    (hconv : ∀ y ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ T n y) atTop (𝓝 l)) (x : E) :
    ∃ l : ℝ, Tendsto (fun n ↦ T n x) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨y, hyS, hy⟩ := hS x (ε / (3 * (C + 1))) (by positivity)
  obtain ⟨l, hl⟩ := hconv y hyS
  have hcau := hl.cauchySeq
  rw [Metric.cauchySeq_iff] at hcau
  obtain ⟨N, hN⟩ := hcau (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmn := hN m hm n hn
  rw [Real.dist_eq] at hmn ⊢
  have hbound : ∀ k, |T k x - T k y| ≤ ε / 3 := by
    intro k
    have h1 : T k x - T k y = T k (x - y) := by rw [map_sub]
    rw [h1]
    calc |T k (x - y)| ≤ C * p (x - y) := hT k (x - y)
      _ ≤ C * (ε / (3 * (C + 1))) := mul_le_mul_of_nonneg_left hy.le hC
      _ ≤ ε / 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hm' := hbound m
  have hn' := hbound n
  have habs : |T m x - T n x| ≤ |T m x - T m y| + |T m y - T n y| + |T n y - T n x| := by
    have h2 : T m x - T n x = (T m x - T m y) + (T m y - T n y) + (T n y - T n x) := by ring
    rw [h2]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hn'' : |T n y - T n x| ≤ ε / 3 := by
    rw [abs_sub_comm]
    exact hn'
  linarith

/-- **`CDS2`.** A limit of the functionals at a vector keeps the bound. -/
theorem limit_bound_of_seminorm_bound (p : Seminorm ℝ E) (T : ℕ → E →ₗ[ℝ] ℝ)
    {C : ℝ} (hT : ∀ n x, |T n x| ≤ C * p x) {x : E} {l : ℝ}
    (hl : Tendsto (fun n ↦ T n x) atTop (𝓝 l)) : |l| ≤ C * p x :=
  le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hl)
    (Eventually.of_forall fun n ↦ hT n x)

/-- **`CDS3`.** Two linear functionals bounded by one seminorm that agree on a set dense for it
agree at every vector. -/
theorem eq_of_seminorm_bound_of_dense (p : Seminorm ℝ E) (T T' : E →ₗ[ℝ] ℝ) {C C' : ℝ}
    (hT : ∀ x, |T x| ≤ C * p x) (hT' : ∀ x, |T' x| ≤ C' * p x) (S : Set E)
    (hS : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, p (x - y) < ε)
    (h : ∀ y ∈ S, T y = T' y) (x : E) : T x = T' x := by
  by_contra hne
  have hpos : 0 < |T x - T' x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hCC : 0 < |C| + |C'| + 1 := by positivity
  obtain ⟨y, hyS, hy⟩ := hS x (|T x - T' x| / (|C| + |C'| + 1)) (div_pos hpos hCC)
  have hpy : 0 ≤ p (x - y) := apply_nonneg p _
  have h1 : T x - T' x = T (x - y) - T' (x - y) := by
    rw [map_sub, map_sub, h y hyS]
    ring
  have h2 : |T (x - y)| ≤ |C| * p (x - y) :=
    (hT (x - y)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpy)
  have h3 : |T' (x - y)| ≤ |C'| * p (x - y) :=
    (hT' (x - y)).trans (mul_le_mul_of_nonneg_right (le_abs_self C') hpy)
  have h4 : |T x - T' x| ≤ (|C| + |C'|) * p (x - y) := by
    rw [h1]
    calc |T (x - y) - T' (x - y)| ≤ |T (x - y)| + |T' (x - y)| := abs_sub _ _
      _ ≤ (|C| + |C'|) * p (x - y) := by linarith
  have h5 : (|C| + |C'|) * p (x - y) ≤
      (|C| + |C'|) * (|T x - T' x| / (|C| + |C'| + 1)) :=
    mul_le_mul_of_nonneg_left hy.le (by positivity)
  have h6 : (|C| + |C'|) * (|T x - T' x| / (|C| + |C'| + 1)) < |T x - T' x| := by
    rw [← mul_div_assoc, div_lt_iff₀ hCC]
    nlinarith [hpos, abs_nonneg C, abs_nonneg C']
  linarith

end Aperanton.ConvergenceOnADenseSet
