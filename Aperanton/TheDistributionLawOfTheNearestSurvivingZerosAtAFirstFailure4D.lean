/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The distribution law of the nearest surviving zeros

`wilson_poles` of `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D`
writes `2 Z_half' / Z_half - Z_full' / Z_full` on a disc about a real coupling `c` as a
holomorphic function plus `∑ mₐ / (z - a)` over the surviving zeros `a` of the side `L`, with
`mₐ` twice the order of vanishing of the half box at `a` less that of the full box, and
`wilson_logDeriv` identifies the left side at real couplings with the slope of the comparison of
the side `L`. This module reads the surviving zeros from the Taylor coefficients of that slope at
`c`: every coefficient through all the surviving zeros of a disc, and the coefficients of high
order through the surviving zeros nearest to `c`.

For a real coupling `c` and a side `L`, `slopeCoeff C L c n` is the Taylor coefficient of order
`n` at `c` of the slope of the comparison `b ↦ swapDefect4D G C.wilsonPlaq b L`,
`reading C L c ρ n = ρ ^ (n + 1) * slopeCoeff C L c n`, `surplus C L a` is the integer `mₐ`, and
`direction c ρ a = ρ / (a - c)`.

* `slope_coefficients`: on the disc of radius `r ≤ c` about `c`, with `s` the surviving zeros of
  the side `L` in the disc, `slopeCoeff C L c n = E n - ∑ a ∈ s, mₐ / (a - c) ^ (n + 1)` with
  `‖E n‖ r' ^ n` bounded for every `r' < r`; and at every real `t` shorter than `r` and than
  every `‖a - c‖` the slope at `c + t` is the sum of `slopeCoeff C L c n * t ^ n`.
* `NearestLaw C L c ρ S`: `ρ > 0`; `S` is the nonempty finite set of the surviving zeros at the
  distance `ρ` from `c`, and no surviving zero is nearer (`mem_iff`, `none_inside`); no point of
  `S` is real and `S` is closed under conjugation (`not_real`, `conj_mem`); the slope of the
  comparison is the sum of its Taylor series at `c` on `(c - ρ, c + ρ)` (`series`); and
  * `nearest`: `reading n + ∑ a ∈ S, mₐ Re (direction a ^ (n + 1))` tends to `0`;
  * `jump`: the means over `n < N` of `reading n ^ 2` tend to `∑ a ∈ S, mₐ ^ 2`;
  * `correlation`: for every `h`, the means over `n < N` of `reading (n + h) * reading n` tend
    to `∑ a ∈ S, mₐ ^ 2 Re (direction a ^ h)`;
  * `two_le`: `2 ≤ ∑ a ∈ S, mₐ ^ 2`.
* `nearest_law`: if the disc of radius `r ≤ c` about `c` holds a surviving zero of the side `L`,
  then `NearestLaw C L c ρ S` holds with one `ρ < r` and one `S`.
* `transform_real`: under `NearestLaw C L c ρ S` the sum `∑ a ∈ S, mₐ ^ 2 direction a ^ h` is a
  real number, so the limit in `correlation` is that sum.
* `nearest_law_at_first_failure`: at a first coupling `x` with no cold box, for every `ε > 0`
  and every large side `L`, `NearestLaw C L x ρ S` holds with one `ρ < ε` and one `S`.
* `radius_ge`: under the law `π / (192 d L ^ 4) ≤ ρ`.
* `slopeCoeff_eq_response`: at a positive coupling `slopeCoeff C L c n` is the difference of
  the cumulants of order `n + 1` of the action, twice that of the half box less that of the
  full box, over `n !`.
* `bounded_coefficients_of_no_survivor`, `no_survivor_of_bounded_coefficients`: with no
  surviving zero in the disc of radius `r ≤ c` about `c` the coefficients times `r' ^ n` are
  bounded for every `r' < r`; if the coefficients times `r ^ n` are bounded from some order
  on, the disc holds no surviving zero.
* `every_coupling_of_bounded_coefficients`: if every coupling `x > 0` has an `ε` in `(0, x]`
  such that at infinitely many sides the coefficients at `x` times `ε ^ n` are bounded in `n`,
  then every coupling has a cold box.
* `part_conj`, `surplus_conj`, `survives_conj`: the partition function of a box at the conjugate
  coupling is the conjugate of its value; the integer `mₐ` and the property of surviving are the
  same at a coupling and at its conjugate. `im_ne_of_survives`: no surviving zero is real.

The statements with no lattice in them, under `Pure`:

* `tendsto_cesaro_correlation`, `tendsto_cesaro_correlation_real`: a sequence that differs by a
  sequence tending to zero from `∑ b i * lam i ^ n`, the `lam i` distinct and of modulus one,
  has the means of `x (n + h) * conj (x n)` tending to `∑ ‖b i‖ ^ 2 * lam i ^ h`.
* `hasSum_of_poles`, `tendsto_nearest_poles`: the expansion at `c` of a holomorphic function on
  a disc plus `∑ m a / (z - a)`, and the behaviour of its coefficients at the poles nearest to
  `c`.
* `coeff_eq_of_hasSum`, `real_coeff_of_hasSum`: the coefficients of a power series are the
  Taylor coefficients of its sum; for a real function whose derivative is such a sum with
  complex coefficients, the coefficients are real.
* `analyticOrderAt_conj`, `analyticOrderNatAt_conj`: an entire function that commutes with
  conjugation vanishes to the same order at a point and at its conjugate.
-/

namespace Aperanton.NearestZeros

noncomputable section

section Pure

open Filter Finset Topology
open scoped ComplexConjugate

/-! ### Means of power sums on the unit circle -/

/-- The means of the powers of a number of modulus one other than `1` tend to zero. -/
theorem tendsto_cesaro_pow_ne {μ : ℂ} (hμ : ‖μ‖ = 1) (h : μ ≠ 1) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, μ ^ n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ ↦ (2 / ‖μ - 1‖) / (N : ℝ)) (fun N ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    geom_sum_eq h, norm_div, div_eq_mul_inv (2 / ‖μ - 1‖), mul_comm ((N : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  calc ‖μ ^ N - 1‖ ≤ ‖μ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hμ, one_pow, norm_one]; norm_num

/-- The means of the powers of `1` tend to `1`. -/
theorem tendsto_cesaro_pow_one :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, (1 : ℂ) ^ n) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℂ)) (f := (atTop : Filter ℕ))).cesaro_smul
  simpa only [one_pow] using h1

/-- The means of a finite combination of powers of numbers of modulus one: only the powers of
    `1` are left. -/
theorem tendsto_cesaro_sum_pow {κ : Type*} (t : Finset κ) (c μ δ : κ → ℂ)
    (hμ : ∀ k ∈ t, ‖μ k‖ = 1) (h1 : ∀ k ∈ t, μ k = 1 → δ k = 1)
    (h0 : ∀ k ∈ t, μ k ≠ 1 → δ k = 0) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, ∑ k ∈ t, c k * μ k ^ n) atTop
      (𝓝 (∑ k ∈ t, c k * δ k)) := by
  have he : (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, ∑ k ∈ t, c k * μ k ^ n) =
      fun N : ℕ ↦ ∑ k ∈ t, c k * (((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, μ k ^ n) := by
    funext N
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_smul_comm]
  rw [he]
  refine tendsto_finsetSum _ fun k hk ↦ Tendsto.const_mul (c k) ?_
  by_cases hk1 : μ k = 1
  · rw [h1 k hk hk1, hk1]
    exact tendsto_cesaro_pow_one
  · rw [h0 k hk hk1]
    exact tendsto_cesaro_pow_ne (hμ k hk) hk1

/-- The correlation of a power sum. A sequence `x` that differs by a sequence tending to zero
    from `∑ b i * lam i ^ n`, the `lam i` distinct and of modulus one: the means of
    `x (n + h) * conj (x n)` tend to `∑ ‖b i‖ ^ 2 * lam i ^ h`. -/
theorem tendsto_cesaro_correlation {ι : Type*} (s : Finset ι) (lam b : ι → ℂ)
    (hlam : ∀ i ∈ s, ‖lam i‖ = 1) (hinj : Set.InjOn lam s)
    (x : ℕ → ℂ) (hx : Tendsto (fun n ↦ x n - ∑ i ∈ s, b i * lam i ^ n) atTop (𝓝 0)) (h : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, x (n + h) * conj (x n)) atTop
      (𝓝 (∑ i ∈ s, ((‖b i‖ ^ 2 : ℝ) : ℂ) * lam i ^ h)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℂ, p = fun n ↦ ∑ i ∈ s, b i * lam i ^ n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℂ, e = fun n ↦ x n - p n := ⟨_, rfl⟩
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [he, hp]
    exact hx
  have hxe : ∀ n, x n = p n + e n := fun n ↦ by
    rw [he]
    ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, ‖p n‖ ≤ B := by
    refine ⟨∑ i ∈ s, ‖b i‖, fun n ↦ ?_⟩
    rw [hp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul, norm_pow, hlam i hi, one_pow, mul_one]
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℂ, r = fun n ↦
      p (n + h) * conj (e n) + e (n + h) * conj (p n) + e (n + h) * conj (e n) := ⟨_, rfl⟩
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have he' : Tendsto (fun n ↦ e (n + h)) atTop (𝓝 0) := he0.comp (tendsto_add_atTop_nat h)
    have a1 := he0.norm
    have a2 := he'.norm
    rw [norm_zero] at a1 a2
    have h1 : Tendsto (fun n ↦ B * ‖e n‖ + ‖e (n + h)‖ * B + ‖e (n + h)‖ * ‖e n‖) atTop
        (𝓝 0) := by
      have h2 := ((a1.const_mul B).add (a2.mul_const B)).add (a2.mul a1)
      simp only [mul_zero, zero_mul, add_zero] at h2
      exact h2
    refine squeeze_zero_norm (fun n ↦ ?_) h1
    have n1 : ‖p (n + h) * conj (e n)‖ ≤ B * ‖e n‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    have n2 : ‖e (n + h) * conj (p n)‖ ≤ ‖e (n + h)‖ * B := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    have n3 : ‖e (n + h) * conj (e n)‖ ≤ ‖e (n + h)‖ * ‖e n‖ := by
      rw [norm_mul, Complex.norm_conj]
    simp only [hr]
    exact norm_add₃_le.trans (add_le_add (add_le_add n1 n2) n3)
  have hq : ∀ n, p (n + h) * conj (p n) = ∑ k ∈ s ×ˢ s,
      (b k.1 * conj (b k.2) * lam k.1 ^ h) * (lam k.1 * conj (lam k.2)) ^ n := by
    intro n
    simp only [hp, map_sum, map_mul, map_pow]
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hone : ∀ j ∈ s, lam j * conj (lam j) = 1 := fun j hj ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam j hj]
    norm_num
  obtain ⟨dl, hdl⟩ : ∃ dl : ι × ι → ℂ, dl = fun k ↦
      if lam k.1 * conj (lam k.2) = 1 then (1 : ℂ) else 0 := ⟨_, rfl⟩
  have hlim := tendsto_cesaro_sum_pow (s ×ˢ s)
    (fun k : ι × ι ↦ b k.1 * conj (b k.2) * lam k.1 ^ h)
    (fun k : ι × ι ↦ lam k.1 * conj (lam k.2)) dl
    (fun k hk ↦ by
      rw [Finset.mem_product] at hk
      rw [norm_mul, Complex.norm_conj, hlam _ hk.1, hlam _ hk.2, mul_one])
    (fun k _ hk1 ↦ by rw [hdl]; exact ite_eq_left hk1)
    (fun k _ hk1 ↦ by rw [hdl]; exact ite_eq_right hk1)
  have hval : ∑ k ∈ s ×ˢ s, (b k.1 * conj (b k.2) * lam k.1 ^ h) * dl k =
      ∑ i ∈ s, ((‖b i‖ ^ 2 : ℝ) : ℂ) * lam i ^ h := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [hdl]
      rw [ite_eq_left (hone i hi), mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro j hj hji
      have hne : lam i * conj (lam j) ≠ 1 := by
        intro h1
        have hc : conj (lam j) ≠ 0 := by
          intro h0
          have h2 := hone j hj
          rw [h0, mul_zero] at h2
          exact zero_ne_one h2
        exact hji (hinj hj hi (mul_right_cancel₀ hc (h1.trans (hone j hj).symm)).symm)
      simp only [hdl]
      rw [ite_eq_right hne, mul_zero]
    · intro hi'
      exact absurd hi hi'
  have hsplit : (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, x (n + h) * conj (x n)) =
      fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, ∑ k ∈ s ×ˢ s,
        (b k.1 * conj (b k.2) * lam k.1 ^ h) * (lam k.1 * conj (lam k.2)) ^ n
        + ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N, r n := by
    funext N
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hq n, hxe (n + h), hxe n, map_add]
    simp only [hr]
    ring
  have hfin := hlim.add hr0.cesaro_smul
  rw [add_zero, hval] at hfin
  rw [hsplit]
  exact hfin

/-- The correlation of a power sum, for a real sequence. -/
theorem tendsto_cesaro_correlation_real {ι : Type*} (s : Finset ι) (lam b : ι → ℂ)
    (hlam : ∀ i ∈ s, ‖lam i‖ = 1) (hinj : Set.InjOn lam s) (y : ℕ → ℝ)
    (hy : Tendsto (fun n ↦ (y n : ℂ) - ∑ i ∈ s, b i * lam i ^ n) atTop (𝓝 0)) (h : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, y (n + h) * y n) atTop
      (𝓝 (∑ i ∈ s, ‖b i‖ ^ 2 * (lam i ^ h).re)) := by
  have h1 := tendsto_cesaro_correlation s lam b hlam hinj (fun n ↦ (y n : ℂ)) hy h
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have e1 : (∑ i ∈ s, ((‖b i‖ ^ 2 : ℝ) : ℂ) * lam i ^ h).re =
      ∑ i ∈ s, ‖b i‖ ^ 2 * (lam i ^ h).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.re_ofReal_mul _ _
  rw [e1] at h2
  have e2 : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, y (n + h) * y n) =
      Complex.re ∘ fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ range N,
        (y (n + h) : ℂ) * conj (y n : ℂ) := by
    funext N
    have e3 : (∑ n ∈ range N, (y (n + h) : ℂ) * conj (y n : ℂ)) =
        ((∑ n ∈ range N, y (n + h) * y n : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.conj_ofReal, Complex.ofReal_mul]
    rw [Function.comp_apply, e3, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e2]
  exact h2

/-! ### The Taylor coefficients of a function with finitely many poles -/

/-- `g` holomorphic on the disc of radius `r` about `c`, plus `∑ m a / (z - a)` over finitely
    many points `a`: there are coefficients `E n`, with `‖E n‖ r' ^ n` bounded for every
    `r' < r`, such that at every `w` shorter than `r` and than every `‖a - c‖` the function at
    `c + w` is the sum of `(E n - ∑ m a / (a - c) ^ (n + 1)) w ^ n`. -/
theorem hasSum_of_poles {g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball c r)) (s : Finset ℂ) (m : ℂ → ℂ) :
    ∃ E : ℕ → ℂ, (∀ r' : ℝ, 0 < r' → r' < r → ∃ K : ℝ, ∀ n, ‖E n‖ * r' ^ n ≤ K) ∧
      ∀ w : ℂ, ‖w‖ < r → (∀ a ∈ s, ‖w‖ < ‖a - c‖) →
        HasSum (fun n ↦ (E n - ∑ a ∈ s, m a / (a - c) ^ (n + 1)) * w ^ n)
          (g (c + w) + ∑ a ∈ s, m a / (c + w - a)) := by
  refine ⟨fun n ↦ ((n.factorial : ℂ))⁻¹ * iteratedDeriv n g c, ?_, ?_⟩
  · intro r' hr' hr'r
    have hz : c + (r' : ℂ) ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr']
      exact hr'r
    have hs := (Complex.hasSum_taylorSeries_on_ball hg hz).summable.tendsto_atTop_zero
    obtain ⟨K, hK⟩ := hs.norm.bddAbove_range
    refine ⟨K, fun n ↦ ?_⟩
    have h2 : ‖((n.factorial : ℂ))⁻¹ • (c + (r' : ℂ) - c) ^ n • iteratedDeriv n g c‖ ≤ K :=
      hK (Set.mem_range_self n)
    have e1 : ‖((n.factorial : ℂ))⁻¹ • (c + (r' : ℂ) - c) ^ n • iteratedDeriv n g c‖ =
        ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n g c‖ * r' ^ n := by
      rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
      ring
    rw [e1] at h2
    exact h2
  · intro w hw hws
    have hz : c + w ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw
    have h1 := Complex.hasSum_taylorSeries_on_ball hg hz
    have e1 : (fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹ • (c + w - c) ^ n • iteratedDeriv n g c) =
        fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹ * iteratedDeriv n g c * w ^ n := by
      funext n
      rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1] at h1
    have h2 : ∀ a ∈ s, HasSum (fun n : ℕ ↦ -(m a / (a - c) ^ (n + 1)) * w ^ n)
        (m a / (c + w - a)) := by
      intro a ha
      have hac : a - c ≠ 0 := by
        intro h0
        have h3 := hws a ha
        rw [h0, norm_zero] at h3
        exact absurd h3 (not_lt.mpr (norm_nonneg w))
      have hlt : ‖w / (a - c)‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hac)]
        exact hws a ha
      have hne' : a - c - w ≠ 0 := by
        intro h0
        have h3 : w = a - c := by linear_combination -h0
        have h4 := hws a ha
        rw [h3] at h4
        exact lt_irrefl _ h4
      have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_left (-(m a / (a - c)))
      have e2 : (fun n : ℕ ↦ -(m a / (a - c)) * (w / (a - c)) ^ n) =
          fun n : ℕ ↦ -(m a / (a - c) ^ (n + 1)) * w ^ n := by
        funext n
        rw [div_pow, pow_succ]
        field_simp
      have e3 : -(m a / (a - c)) * (1 - w / (a - c))⁻¹ = m a / (c + w - a) := by
        have h5 : (1 - w / (a - c)) = (a - c - w) / (a - c) := by field_simp
        have h6 : c + w - a = -(a - c - w) := by ring
        rw [h5, inv_div, h6, div_neg]
        field_simp
      rw [e2, e3] at hgeo
      exact hgeo
    have h3 := h1.add (hasSum_sum h2)
    have e4 : (fun n : ℕ ↦ (((n.factorial : ℂ))⁻¹ * iteratedDeriv n g c -
        ∑ a ∈ s, m a / (a - c) ^ (n + 1)) * w ^ n) =
        fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹ * iteratedDeriv n g c * w ^ n +
          ∑ a ∈ s, -(m a / (a - c) ^ (n + 1)) * w ^ n := by
      funext n
      rw [sub_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [e4]
    exact h3

/-- The coefficients at the nearest poles. For `E` with `‖E n‖ q ^ n` bounded at one `q > ρ`,
    `ρ` at most every `‖a - c‖`, `a` in `s`, and `S` the points of `s` at the distance `ρ` from
    `c`: with `T n = E n - ∑ a ∈ s, m a / (a - c) ^ (n + 1)`,
    `ρ ^ (n + 1) T n + ∑ a ∈ S, m a (ρ / (a - c)) ^ (n + 1)` tends to zero. -/
theorem tendsto_nearest_poles {E : ℕ → ℂ} {c : ℂ} {ρ q K : ℝ} (hρ : 0 < ρ) (hρq : ρ < q)
    (hK : ∀ n, ‖E n‖ * q ^ n ≤ K) (s : Finset ℂ) (m : ℂ → ℂ) (hmin : ∀ a ∈ s, ρ ≤ ‖a - c‖)
    (S : Finset ℂ) (hS : ∀ a, a ∈ S ↔ a ∈ s ∧ ‖a - c‖ = ρ) :
    Tendsto (fun n ↦ (ρ : ℂ) ^ (n + 1) * (E n - ∑ a ∈ s, m a / (a - c) ^ (n + 1)) +
      ∑ a ∈ S, m a * ((ρ : ℂ) / (a - c)) ^ (n + 1)) atTop (𝓝 0) := by
  classical
  obtain ⟨far, hfar⟩ : ∃ far : Finset ℂ, far = s.filter fun a ↦ ¬ ‖a - c‖ = ρ := ⟨_, rfl⟩
  have hSeq : S = s.filter fun a ↦ ‖a - c‖ = ρ := by
    ext a
    rw [Finset.mem_filter, hS]
  have hq0 : 0 < q := hρ.trans hρq
  have hlt : ρ / q < 1 := (div_lt_one hq0).mpr hρq
  have hnn : 0 ≤ ρ / q := (div_pos hρ hq0).le
  have h1 : Tendsto (fun n ↦ (ρ : ℂ) ^ (n + 1) * E n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ ρ * K * (ρ / q) ^ n) (fun n ↦ ?_) ?_
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      have e0 : (ρ / q) ^ n * q ^ n = ρ ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_pos hq0 n).ne']
      calc ρ ^ (n + 1) * ‖E n‖ = ρ * ‖E n‖ * ρ ^ n := by ring
        _ = ρ * ‖E n‖ * ((ρ / q) ^ n * q ^ n) := by rw [e0]
        _ = ρ * (ρ / q) ^ n * (‖E n‖ * q ^ n) := by ring
        _ ≤ ρ * (ρ / q) ^ n * K :=
          mul_le_mul_of_nonneg_left (hK n) (mul_nonneg hρ.le (pow_nonneg hnn n))
        _ = ρ * K * (ρ / q) ^ n := by ring
    · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).const_mul (ρ * K)
      rwa [mul_zero] at h
  have h2 : Tendsto (fun n ↦ ∑ a ∈ far, m a * ((ρ : ℂ) / (a - c)) ^ (n + 1)) atTop
      (𝓝 0) := by
    have h3 : ∀ a ∈ far, Tendsto (fun n : ℕ ↦ m a * ((ρ : ℂ) / (a - c)) ^ (n + 1)) atTop
        (𝓝 0) := by
      intro a ha
      rw [hfar, Finset.mem_filter] at ha
      have hlt' : ρ < ‖a - c‖ := lt_of_le_of_ne (hmin a ha.1) (Ne.symm ha.2)
      have hn : ‖(ρ : ℂ) / (a - c)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
          div_lt_one (hρ.trans hlt')]
        exact hlt'
      have h4 := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).comp
        (tendsto_add_atTop_nat 1)).const_mul (m a)
      rwa [mul_zero] at h4
    have h5 := tendsto_finsetSum far h3
    rwa [Finset.sum_const_zero] at h5
  have h6 := h1.sub h2
  rw [sub_zero] at h6
  have efun : (fun n : ℕ ↦ (ρ : ℂ) ^ (n + 1) * (E n - ∑ a ∈ s, m a / (a - c) ^ (n + 1)) +
      ∑ a ∈ S, m a * ((ρ : ℂ) / (a - c)) ^ (n + 1)) =
      fun n : ℕ ↦ (ρ : ℂ) ^ (n + 1) * E n -
        ∑ a ∈ far, m a * ((ρ : ℂ) / (a - c)) ^ (n + 1) := by
    funext n
    have e1 : (ρ : ℂ) ^ (n + 1) * ∑ a ∈ s, m a / (a - c) ^ (n + 1) =
        ∑ a ∈ s, m a * ((ρ : ℂ) / (a - c)) ^ (n + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [div_pow]
      ring
    have e2 := Finset.sum_filter_add_sum_filter_not s (fun a ↦ ‖a - c‖ = ρ)
      (fun a ↦ m a * ((ρ : ℂ) / (a - c)) ^ (n + 1))
    rw [← hSeq, ← hfar] at e2
    rw [mul_sub, e1, ← e2]
    ring
  rw [efun]
  exact h6

/-! ### The coefficients of a power series -/

/-- The coefficients of a power series are the Taylor coefficients of its sum. -/
theorem coeff_eq_of_hasSum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {f : 𝕜 → 𝕜} {c : 𝕜} {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → 𝕜)
    (h : ∀ w : 𝕜, ‖w‖ < ρ → HasSum (fun n ↦ A n * w ^ n) (f (c + w))) (n : ℕ) :
    A n = iteratedDeriv n f c / (n.factorial : 𝕜) := by
  obtain ⟨w₀, hw0, hw1⟩ := NormedField.exists_norm_lt 𝕜 hρ
  have hball : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 A) c
      ((‖w₀‖₊ : NNReal) : ENNReal) := by
    refine ⟨?_, ?_, ?_⟩
    · refine (FormalMultilinearSeries.ofScalars 𝕜 A).le_radius_of_tendsto (l := 0) ?_
      have h1 := (h w₀ hw1).summable.tendsto_atTop_zero.norm
      rw [norm_zero] at h1
      have e : (fun k : ℕ ↦ ‖FormalMultilinearSeries.ofScalars 𝕜 A k‖ *
          ((‖w₀‖₊ : NNReal) : ℝ) ^ k) = fun k : ℕ ↦ ‖A k * w₀ ^ k‖ := by
        funext k
        rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, coe_nnnorm]
      rw [e]
      exact h1
    · exact ENNReal.coe_pos.mpr (nnnorm_pos.mpr (norm_pos_iff.mp hw0))
    · intro y hy
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_lt_coe] at hy
      have h2 : ((‖y‖₊ : NNReal) : ℝ) < ((‖w₀‖₊ : NNReal) : ℝ) := NNReal.coe_lt_coe.mpr hy
      rw [coe_nnnorm, coe_nnnorm] at h2
      have h3 := h y (h2.trans hw1)
      have e : (fun k : ℕ ↦ FormalMultilinearSeries.ofScalars 𝕜 A k fun _ ↦ y) =
          fun k : ℕ ↦ A k * y ^ k := by
        funext k
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      rw [e]
      exact h3
  have hat : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars 𝕜 A) c := ⟨_, hball⟩
  have han : AnalyticAt 𝕜 f c := ⟨_, hat⟩
  have heq := hat.eq_formalMultilinearSeries han.hasFPowerSeriesAt
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective 𝕜 𝕜 heq) n

/-- A real function whose derivative at the real points near `c` is the sum of a power series
    with complex coefficients: the coefficients are real, and they are the Taylor coefficients at
    `c` of the derivative. -/
theorem real_coeff_of_hasSum {A : ℝ → ℝ} {c ρ : ℝ} (hρ : 0 < ρ) (T : ℕ → ℂ)
    (h : ∀ t : ℝ, |t| < ρ → HasSum (fun n ↦ T n * (t : ℂ) ^ n) ((deriv A (c + t) : ℝ) : ℂ))
    (n : ℕ) : T n = ((iteratedDeriv (n + 1) A c / (n.factorial : ℝ) : ℝ) : ℂ) := by
  have hre : ∀ t : ℝ, ‖t‖ < ρ → HasSum (fun n ↦ (T n).re * t ^ n) (deriv A (c + t)) := by
    intro t ht
    rw [Real.norm_eq_abs] at ht
    have h1 := ((Complex.hasSum_iff _ _).mp (h t ht)).1
    rw [Complex.ofReal_re] at h1
    have e : (fun n : ℕ ↦ (T n * (t : ℂ) ^ n).re) = fun n : ℕ ↦ (T n).re * t ^ n := by
      funext n
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    rw [e] at h1
    exact h1
  have him : ∀ t : ℝ, ‖t‖ < ρ → HasSum (fun n ↦ (T n).im * t ^ n) (0 : ℝ) := by
    intro t ht
    rw [Real.norm_eq_abs] at ht
    have h1 := ((Complex.hasSum_iff _ _).mp (h t ht)).2
    rw [Complex.ofReal_im] at h1
    have e : (fun n : ℕ ↦ (T n * (t : ℂ) ^ n).im) = fun n : ℕ ↦ (T n).im * t ^ n := by
      funext n
      rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
    rw [e] at h1
    exact h1
  have h1 := coeff_eq_of_hasSum hρ (fun n ↦ (T n).re) hre n
  have h2 := coeff_eq_of_hasSum (f := fun _ : ℝ ↦ (0 : ℝ)) (c := c) hρ
    (fun n ↦ (T n).im) him n
  have h3 := coeff_eq_of_hasSum (f := fun _ : ℝ ↦ (0 : ℝ)) (c := c) hρ (fun _ ↦ (0 : ℝ))
    (fun t _ ↦ by simp only [zero_mul]; exact hasSum_zero) n
  rw [iteratedDeriv_succ']
  exact Complex.ext (by rw [Complex.ofReal_re]; exact h1)
    (by rw [Complex.ofReal_im]; exact h2.trans h3.symm)

/-! ### The order of a zero under conjugation -/

/-- An entire function that commutes with conjugation has the same order of vanishing at a
    point and at its conjugate. -/
theorem analyticOrderAt_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, f (conj z) = conj (f z)) (a : ℂ) :
    analyticOrderAt f (conj a) = analyticOrderAt f a := by
  have hf' : ∀ z, f z = conj (f (conj z)) := fun z ↦ by rw [hsym, Complex.conj_conj]
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (conj a)) (𝓝 a) := by
    have h1 := Complex.continuous_conj.tendsto (conj a)
    rwa [Complex.conj_conj] at h1
  have key : ∀ n : ℕ∞, analyticOrderAt f a = n → analyticOrderAt f (conj a) = n := by
    intro n hn
    induction n using ENat.recTopCoe with
    | top =>
      rw [analyticOrderAt_eq_top] at hn ⊢
      filter_upwards [hc.eventually hn] with z hz
      rw [hf' z, hz, map_zero]
    | coe n =>
      rw [(hf.analyticAt a).analyticOrderAt_eq_natCast] at hn
      rw [(hf.analyticAt (conj a)).analyticOrderAt_eq_natCast]
      obtain ⟨g, hg, hga, hfg⟩ := hn
      refine ⟨fun z ↦ conj (g (conj z)), ?_, ?_, ?_⟩
      · rw [Complex.analyticAt_iff_eventually_differentiableAt]
        filter_upwards [hc.eventually hg.eventually_analyticAt] with z hz
        have h1 := hz.differentiableAt.conj_conj
        rw [Complex.conj_conj] at h1
        exact h1
      · change conj (g (conj (conj a))) ≠ 0
        rw [Complex.conj_conj]
        exact (map_ne_zero _).mpr hga
      · filter_upwards [hc.eventually hfg] with z hz
        change f z = (z - conj a) ^ n • conj (g (conj z))
        rw [hf' z, hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]
  exact key _ rfl

/-- The same for the order as a natural number. -/
theorem analyticOrderNatAt_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, f (conj z) = conj (f z)) (a : ℂ) :
    analyticOrderNatAt f (conj a) = analyticOrderNatAt f a := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_conj hf hsym]

end Pure

section Lattice

open Filter Topology Metric MeasureTheory
open scoped ComplexConjugate
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.ComplexCouplingStripTwoConstants4D Aperanton.SurvivingZeros
open Aperanton.EveryOrderOnColdSets
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-! ### The two boxes under conjugation -/

omit [T2Space G] [SecondCountableTopology G] in
/-- The partition function of a box at the conjugate coupling is the conjugate of its value. -/
theorem part_conj (C : CompactNonAbelianGaugeCarrier G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (z : ℂ) : part C N (conj z) = conj (part C N z) := by
  unfold part wilsonPartition4DComplex
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- The surviving order of the side `L` at the coupling `a`: twice the order of vanishing of the
    partition function of the half box less the order of vanishing of that of the full box. -/
def surplus (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (a : ℂ) : ℤ :=
  2 * (analyticOrderNatAt (part C (boxHalf4D L)) a : ℤ) -
    (analyticOrderNatAt (part C (boxFull4D L)) a : ℤ)

omit [T2Space G] [SecondCountableTopology G] in
/-- A coupling survives exactly when its surviving order is not zero. -/
theorem survives_iff (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (a : ℂ) :
    survives C L a ↔ surplus C L a ≠ 0 := by
  unfold survives cancelsAt surplus
  rw [sub_ne_zero]
  exact_mod_cast Iff.rfl

/-- The surviving order is the same at a coupling and at its conjugate. -/
theorem surplus_conj (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (a : ℂ) :
    surplus C L (conj a) = surplus C L a := by
  unfold surplus
  rw [analyticOrderNatAt_conj (part_diff C _) (part_conj C _),
    analyticOrderNatAt_conj (part_diff C _) (part_conj C _)]

/-- A coupling survives exactly when its conjugate does. -/
theorem survives_conj (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (a : ℂ) :
    survives C L (conj a) ↔ survives C L a := by
  rw [survives_iff, survives_iff, surplus_conj]

omit [T2Space G] [SecondCountableTopology G] in
/-- A surviving coupling is a zero of one of the two boxes. -/
theorem zero_of_survives (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {a : ℂ}
    (h : survives C L a) : part C (boxHalf4D L) a = 0 ∨ part C (boxFull4D L) a = 0 := by
  by_contra hn
  rw [not_or] at hn
  unfold survives at h
  apply h
  unfold cancelsAt analyticOrderNatAt
  rw [analyticOrderAt_eq_zero.mpr (.inr hn.1), analyticOrderAt_eq_zero.mpr (.inr hn.2)]
  simp

/-- No surviving coupling is real. -/
theorem im_ne_of_survives (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {a : ℂ}
    (h : survives C L a) : a.im ≠ 0 := by
  intro h0
  have ha : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
  rcases zero_of_survives C L h with h1 | h1
  · rw [ha] at h1
    exact part_real C _ _ h1
  · rw [ha] at h1
    exact part_real C _ _ h1

/-! ### Every coefficient of the slope -/

/-- The Taylor coefficient of order `n` at the real coupling `c` of the slope of the comparison
    of the side `L`. -/
def slopeCoeff (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv (n + 1) (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) c / (n.factorial : ℝ)

/-- Every coefficient of the slope. On the disc of radius `r ≤ c` about the real coupling `c`,
    with `s` the finite set of the surviving zeros of the side `L` in the disc: there is a
    sequence `E`, with `‖E n‖ r' ^ n` bounded for every `r' < r`, such that the Taylor
    coefficient of order `n` at `c` of the slope of the comparison is
    `E n - ∑ a ∈ s, mₐ / (a - c) ^ (n + 1)`, and at every real `t` shorter than `r` and than
    every `‖a - c‖` the slope at `c + t` is the sum of its Taylor series at `c`. -/
theorem slope_coefficients (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L]
    {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c) :
    ∃ (s : Finset ℂ) (E : ℕ → ℂ),
      (∀ z, z ∈ s ↔ z ∈ ball (c : ℂ) r ∧ survives C L z) ∧
      (∀ r' : ℝ, 0 < r' → r' < r → ∃ K : ℝ, ∀ n, ‖E n‖ * r' ^ n ≤ K) ∧
      (∀ n : ℕ, ((slopeCoeff C L c n : ℝ) : ℂ) =
        E n - ∑ a ∈ s, ((surplus C L a : ℝ) : ℂ) / (a - (c : ℂ)) ^ (n + 1)) ∧
      ∀ t : ℝ, |t| < r → (∀ a ∈ s, |t| < ‖a - (c : ℂ)‖) →
        HasSum (fun n : ℕ ↦ slopeCoeff C L c n * t ^ n)
          (deriv (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) (c + t)) := by
  classical
  obtain ⟨s, g, hs, hsz, hg, hD⟩ := wilson_poles C c hr L
  have hwdef : ∀ a : ℂ, 2 * (analyticOrderNatAt (part C (boxHalf4D L)) a : ℂ) -
      (analyticOrderNatAt (part C (boxFull4D L)) a : ℂ) = ((surplus C L a : ℝ) : ℂ) := by
    intro a
    rw [surplus]
    push_cast
    ring
  obtain ⟨E, hE, hsum⟩ := hasSum_of_poles hg s fun a ↦ ((surplus C L a : ℝ) : ℂ)
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℂ, T = fun n ↦
      E n - ∑ a ∈ s, ((surplus C L a : ℝ) : ℂ) / (a - (c : ℂ)) ^ (n + 1) := ⟨_, rfl⟩
  have hslope : ∀ t : ℝ, |t| < r → (∀ a ∈ s, |t| < ‖a - (c : ℂ)‖) →
      HasSum (fun n ↦ T n * (t : ℂ) ^ n)
        ((deriv (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) (c + t) : ℝ) : ℂ) := by
    intro t ht hta
    have hnorm : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hsum (t : ℂ) (by rw [hnorm]; exact ht) (fun a ha ↦ by rw [hnorm]; exact hta a ha)
    have hpos : 0 < c + t := by linarith [(abs_lt.mp ht).1]
    have hmem : ((c + t : ℝ) : ℂ) ∈ ball (c : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left]
      exact ht
    have h2 := hD _ hmem (part_real C _ _) (part_real C _ _)
    rw [wilson_logDeriv C L (c + t) hpos] at h2
    have e : g ((c : ℂ) + (t : ℂ)) +
        ∑ a ∈ s, ((surplus C L a : ℝ) : ℂ) / ((c : ℂ) + (t : ℂ) - a) =
        ((deriv (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) (c + t) : ℝ) : ℂ) := by
      rw [h2, Complex.ofReal_add]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hwdef a]
    rw [e] at h1
    rw [hTdef]
    exact h1
  obtain ⟨ρ₀, hρ₀, hρ₀r, hρ₀s⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r ∧
      ∀ a ∈ s, ρ₀ ≤ ‖a - (c : ℂ)‖ := by
    rcases s.eq_empty_or_nonempty with h0 | h0
    · refine ⟨r, hr, le_rfl, fun a ha ↦ ?_⟩
      rw [h0] at ha
      simp at ha
    · obtain ⟨a₀, ha₀, hmin⟩ := s.exists_min_image (fun a ↦ ‖a - (c : ℂ)‖) h0
      refine ⟨‖a₀ - (c : ℂ)‖, ?_, ?_, hmin⟩
      · refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦ ?_)
        rcases hsz a₀ ha₀ with h2 | h2
        · rw [h1] at h2
          exact part_real C _ c h2
        · rw [h1] at h2
          exact part_real C _ c h2
      · rw [← dist_eq_norm]
        exact (mem_ball.mp ((hs a₀).mp ha₀).1).le
  have hTeq : ∀ n : ℕ, T n = ((slopeCoeff C L c n : ℝ) : ℂ) := fun n ↦
    real_coeff_of_hasSum hρ₀ T (fun t ht ↦ hslope t (ht.trans_le hρ₀r)
      fun a ha ↦ ht.trans_le (hρ₀s a ha)) n
  refine ⟨s, E, hs, hE, fun n ↦ ?_, fun t ht hta ↦ ?_⟩
  · rw [← hTeq n, hTdef]
  · have h1 := ((Complex.hasSum_iff _ _).mp (hslope t ht hta)).1
    rw [Complex.ofReal_re] at h1
    have e : (fun n : ℕ ↦ (T n * (t : ℂ) ^ n).re) =
        fun n : ℕ ↦ slopeCoeff C L c n * t ^ n := by
      funext n
      rw [hTeq n, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [e] at h1
    exact h1

/-! ### The law -/

/-- The reading of order `n` at the real coupling `c` with the radius `ρ`: `ρ ^ (n + 1)` times
    the Taylor coefficient of order `n` at `c` of the slope of the comparison of the side `L`. -/
def reading (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) (c ρ : ℝ) (n : ℕ) : ℝ :=
  ρ ^ (n + 1) * slopeCoeff C L c n

/-- The direction of the coupling `a` seen from the real coupling `c` at the radius `ρ`. -/
def direction (c ρ : ℝ) (a : ℂ) : ℂ := (ρ : ℂ) / (a - (c : ℂ))

/-- The distribution law of the nearest surviving zeros of the side `L` at the real coupling
    `c`, with the radius `ρ` and the set `S` of the surviving zeros at the distance `ρ`. -/
structure NearestLaw (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] (c ρ : ℝ)
    (S : Finset ℂ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- There is a surviving zero at the distance `ρ`. -/
  nonempty : S.Nonempty
  /-- `S` is the set of the surviving zeros at the distance `ρ` from `c`. -/
  mem_iff : ∀ a : ℂ, a ∈ S ↔ survives C L a ∧ dist a (c : ℂ) = ρ
  /-- No surviving zero is nearer to `c` than `ρ`. -/
  none_inside : ∀ a : ℂ, dist a (c : ℂ) < ρ → ¬ survives C L a
  /-- No point of `S` is real. -/
  not_real : ∀ a ∈ S, a.im ≠ 0
  /-- `S` is closed under conjugation. -/
  conj_mem : ∀ a ∈ S, conj a ∈ S
  /-- On `(c - ρ, c + ρ)` the slope of the comparison is the sum of its Taylor series at `c`. -/
  series : ∀ t : ℝ, |t| < ρ → HasSum (fun n : ℕ ↦ slopeCoeff C L c n * t ^ n)
    (deriv (fun b : ℝ ↦ swapDefect4D G C.wilsonPlaq b L) (c + t))
  /-- The readings follow the nearest surviving zeros. -/
  nearest : Tendsto (fun n : ℕ ↦ reading C L c ρ n +
    ∑ a ∈ S, (surplus C L a : ℝ) * (direction c ρ a ^ (n + 1)).re) atTop (𝓝 0)
  /-- The mean square of the readings. -/
  jump : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, reading C L c ρ n ^ 2) atTop
    (𝓝 (∑ a ∈ S, (surplus C L a : ℝ) ^ 2))
  /-- The correlations of the readings. -/
  correlation : ∀ h : ℕ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    reading C L c ρ (n + h) * reading C L c ρ n) atTop
    (𝓝 (∑ a ∈ S, (surplus C L a : ℝ) ^ 2 * (direction c ρ a ^ h).re))
  /-- The mean square of the readings is at least `2`. -/
  two_le : 2 ≤ ∑ a ∈ S, (surplus C L a : ℝ) ^ 2

/-- The distribution law at a real coupling. If the disc of radius `r ≤ c` about the real
    coupling `c` holds a surviving zero of the side `L`, then with `ρ < r` the least distance from
    `c` to a surviving zero and `S` the surviving zeros at that distance, `NearestLaw C L c ρ S`
    holds. -/
theorem nearest_law (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {c r : ℝ}
    (hr : 0 < r) (hrc : r ≤ c) (hne : ∃ z : ℂ, z ∈ ball (c : ℂ) r ∧ survives C L z) :
    ∃ (ρ : ℝ) (S : Finset ℂ), ρ < r ∧ NearestLaw C L c ρ S := by
  classical
  obtain ⟨s, E, hs, hE, hform, hser⟩ := slope_coefficients C L hr hrc
  have hsne : s.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (hs z).mpr hz⟩
  obtain ⟨a₀, ha₀, hmin⟩ := s.exists_min_image (fun a ↦ ‖a - (c : ℂ)‖) hsne
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ‖a₀ - (c : ℂ)‖ := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ ?_)
    have h1 := im_ne_of_survives C L ((hs a₀).mp ha₀).2
    rw [h0, Complex.ofReal_im] at h1
    exact h1 rfl
  have hρr : ρ < r := by
    rw [hρdef, ← dist_eq_norm]
    exact mem_ball.mp ((hs a₀).mp ha₀).1
  have hmin' : ∀ a ∈ s, ρ ≤ ‖a - (c : ℂ)‖ := fun a ha ↦ by
    rw [hρdef]
    exact hmin a ha
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℂ, S = s.filter fun a ↦ ‖a - (c : ℂ)‖ = ρ := ⟨_, rfl⟩
  have hSs : ∀ a : ℂ, a ∈ S ↔ a ∈ s ∧ ‖a - (c : ℂ)‖ = ρ := fun a ↦ by
    rw [hSdef, Finset.mem_filter]
  have hSmem : ∀ a : ℂ, a ∈ S ↔ survives C L a ∧ dist a (c : ℂ) = ρ := by
    intro a
    rw [hSs, hs, dist_eq_norm]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h1⟩, h2⟩
      rw [mem_ball, dist_eq_norm, h2]
      exact hρr
  have hSne : S.Nonempty := ⟨a₀, (hSs a₀).mpr ⟨ha₀, hρdef.symm⟩⟩
  have hnone : ∀ a : ℂ, dist a (c : ℂ) < ρ → ¬ survives C L a := by
    intro a ha hsv
    have hmem : a ∈ s := (hs a).mpr ⟨mem_ball.mpr (ha.trans hρr), hsv⟩
    have h1 := hmin' a hmem
    rw [← dist_eq_norm] at h1
    exact absurd ha (not_lt.mpr h1)
  have hnr : ∀ a ∈ S, a.im ≠ 0 := fun a ha ↦ im_ne_of_survives C L ((hSmem a).mp ha).1
  have hconj : ∀ a ∈ S, conj a ∈ S := by
    intro a ha
    obtain ⟨h1, h2⟩ := (hSmem a).mp ha
    refine (hSmem _).mpr ⟨(survives_conj C L a).mpr h1, ?_⟩
    rw [dist_eq_norm, ← h2, dist_eq_norm, ← Complex.norm_conj (a - (c : ℂ)), map_sub,
      Complex.conj_ofReal]
  -- the weights and the coefficients
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun a ↦ ((surplus C L a : ℝ) : ℂ) := ⟨_, rfl⟩
  have hwa : ∀ a : ℂ, w a = ((surplus C L a : ℝ) : ℂ) := fun a ↦ by rw [hw]
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℂ, T = fun n ↦
      E n - ∑ a ∈ s, w a / (a - (c : ℂ)) ^ (n + 1) := ⟨_, rfl⟩
  have hT : ∀ n : ℕ, T n = ((slopeCoeff C L c n : ℝ) : ℂ) := fun n ↦ by
    rw [hTdef, hw]
    exact (hform n).symm
  obtain ⟨K, hK⟩ := hE ((ρ + r) / 2) (by linarith) (by linarith)
  have hasy : Tendsto (fun n ↦ (ρ : ℂ) ^ (n + 1) * T n +
      ∑ a ∈ S, w a * ((ρ : ℂ) / (a - (c : ℂ))) ^ (n + 1)) atTop (𝓝 0) := by
    rw [hTdef]
    exact tendsto_nearest_poles hρ (show ρ < (ρ + r) / 2 by linarith) hK s w hmin' S hSs
  have hread : ∀ n : ℕ, ((reading C L c ρ n : ℝ) : ℂ) = (ρ : ℂ) ^ (n + 1) * T n := by
    intro n
    rw [hT n, reading, Complex.ofReal_mul, Complex.ofReal_pow]
  -- the directions
  have hdir : ∀ a ∈ S, ‖direction c ρ a‖ = 1 := by
    intro a ha
    unfold direction
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, ((hSs a).mp ha).2,
      div_self hρ.ne']
  have hinj : Set.InjOn (direction c ρ) (S : Set ℂ) := by
    intro a ha a' ha' h
    have h1 : a - (c : ℂ) ≠ 0 := by
      intro h0
      have h2 := ((hSs a).mp (Finset.mem_coe.mp ha)).2
      rw [h0, norm_zero] at h2
      exact hρ.ne h2
    have h1' : a' - (c : ℂ) ≠ 0 := by
      intro h0
      have h2 := ((hSs a').mp (Finset.mem_coe.mp ha')).2
      rw [h0, norm_zero] at h2
      exact hρ.ne h2
    unfold direction at h
    rw [div_eq_div_iff h1 h1'] at h
    have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') h
    exact (sub_left_inj.mp h3).symm
  -- the readings follow the nearest zeros
  have hnear : Tendsto (fun n : ℕ ↦ reading C L c ρ n +
      ∑ a ∈ S, (surplus C L a : ℝ) * (direction c ρ a ^ (n + 1)).re) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_re.tendsto _).comp hasy
    rw [Complex.zero_re] at h1
    have e : (fun n : ℕ ↦ reading C L c ρ n +
        ∑ a ∈ S, (surplus C L a : ℝ) * (direction c ρ a ^ (n + 1)).re) =
        Complex.re ∘ fun n : ℕ ↦ (ρ : ℂ) ^ (n + 1) * T n +
          ∑ a ∈ S, w a * ((ρ : ℂ) / (a - (c : ℂ))) ^ (n + 1) := by
      funext n
      rw [Function.comp_apply, ← hread n, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      unfold direction
      rw [hwa a, Complex.re_ofReal_mul]
    rw [e]
    exact h1
  have hy : Tendsto (fun n : ℕ ↦ ((reading C L c ρ n : ℝ) : ℂ) -
      ∑ a ∈ S, (-(w a) * direction c ρ a) * direction c ρ a ^ n) atTop (𝓝 0) := by
    have e : (fun n : ℕ ↦ ((reading C L c ρ n : ℝ) : ℂ) -
        ∑ a ∈ S, (-(w a) * direction c ρ a) * direction c ρ a ^ n) =
        fun n : ℕ ↦ (ρ : ℂ) ^ (n + 1) * T n +
          ∑ a ∈ S, w a * ((ρ : ℂ) / (a - (c : ℂ))) ^ (n + 1) := by
      funext n
      rw [hread n, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      unfold direction
      rw [pow_succ]
      ring
    rw [e]
    exact hasy
  have hcorr : ∀ h : ℕ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      reading C L c ρ (n + h) * reading C L c ρ n) atTop
      (𝓝 (∑ a ∈ S, (surplus C L a : ℝ) ^ 2 * (direction c ρ a ^ h).re)) := by
    intro h
    have h1 := tendsto_cesaro_correlation_real S (direction c ρ)
      (fun a ↦ -(w a) * direction c ρ a) hdir hinj (reading C L c ρ) hy h
    have e : ∑ a ∈ S, ‖-(w a) * direction c ρ a‖ ^ 2 * (direction c ρ a ^ h).re =
        ∑ a ∈ S, (surplus C L a : ℝ) ^ 2 * (direction c ρ a ^ h).re := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [norm_mul, norm_neg, hdir a ha, mul_one, hwa a, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    rw [e] at h1
    exact h1
  have hjump : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      reading C L c ρ n ^ 2) atTop (𝓝 (∑ a ∈ S, (surplus C L a : ℝ) ^ 2)) := by
    have h0 := hcorr 0
    have e1 : ∑ a ∈ S, (surplus C L a : ℝ) ^ 2 * (direction c ρ a ^ 0).re =
        ∑ a ∈ S, (surplus C L a : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [pow_zero, Complex.one_re, mul_one]
    have e2 : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        reading C L c ρ (n + 0) * reading C L c ρ n) =
        fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, reading C L c ρ n ^ 2 := by
      funext N
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by rw [add_zero, sq]
    rw [e1, e2] at h0
    exact h0
  have htwo : 2 ≤ ∑ a ∈ S, (surplus C L a : ℝ) ^ 2 := by
    obtain ⟨a, ha⟩ := hSne
    have hca : conj a ∈ S := hconj a ha
    have hne' : a ≠ conj a := fun h ↦ hnr a ha (Complex.conj_eq_iff_im.mp h.symm)
    have hm : surplus C L a ≠ 0 := (survives_iff C L a).mp ((hSmem a).mp ha).1
    have h1 : (1 : ℝ) ≤ (surplus C L a : ℝ) ^ 2 := by
      rw [one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs hm
    have hsub : ({a, conj a} : Finset ℂ) ⊆ S := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hca
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a ↦ (surplus C L a : ℝ) ^ 2)
      hsub (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_pair hne', surplus_conj] at h2
    linarith
  exact ⟨ρ, S, hρr,
    { radius_pos := hρ
      nonempty := hSne
      mem_iff := hSmem
      none_inside := hnone
      not_real := hnr
      conj_mem := hconj
      series := fun t ht ↦ hser t (ht.trans hρr) fun a ha ↦ ht.trans_le (hmin' a ha)
      nearest := hnear
      jump := hjump
      correlation := hcorr
      two_le := htwo }⟩

/-- Under the law the transform `∑ a ∈ S, mₐ ^ 2 direction a ^ h` of the weights `mₐ ^ 2` at the
    directions of the points of `S` is a real number. -/
theorem transform_real (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {c ρ : ℝ}
    {S : Finset ℂ} (hl : NearestLaw C L c ρ S) (h : ℕ) :
    (∑ a ∈ S, ((surplus C L a : ℝ) : ℂ) ^ 2 * direction c ρ a ^ h).im = 0 := by
  rw [← Complex.conj_eq_iff_im, map_sum]
  refine Finset.sum_nbij' (fun a ↦ conj a) (fun a ↦ conj a) hl.conj_mem hl.conj_mem
    (fun a _ ↦ Complex.conj_conj a) (fun a _ ↦ Complex.conj_conj a) fun a _ ↦ ?_
  rw [map_mul, map_pow, map_pow, Complex.conj_ofReal, surplus_conj]
  unfold direction
  rw [map_div₀, Complex.conj_ofReal, map_sub, Complex.conj_ofReal]

/-- The distribution law at a first failure. At a first coupling `x` with no cold box, for every
    `ε > 0` and every large side `L`, the law of the nearest surviving zeros holds at `x` with a
    radius below `ε`. -/
theorem nearest_law_at_first_failure (C : CompactNonAbelianGaugeCarrier G d) {x : ℝ}
    (hx : 0 < x) (hs : ∀ b : ℝ, b < x → b ∈ coldSet C) (hh : x ∉ coldSet C) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∃ (ρ : ℝ) (S : Finset ℂ),
      ρ < ε ∧ NearestLaw C L x ρ S := by
  obtain ⟨κ, hκ, hev⟩ := survivors_at_first_failure C hx hs hh (lt_min he hx)
  filter_upwards [hev] with L hL
  intro _inst
  obtain ⟨s, g, hs', -⟩ := wilson_poles C x (lt_min he hx) L
  have hcard : 0 < s.card := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [survivorCount_eq_card C hs', h0, Nat.cast_zero, zero_mul] at hL
      exact absurd hL (not_lt.mpr (mul_nonneg hκ.le (Nat.cast_nonneg L)))
    · exact h0
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  obtain ⟨ρ, S, hρ, hlaw⟩ := nearest_law C L (lt_min he hx) (min_le_right ε x)
    ⟨z, (hs' z).mp hz⟩
  exact ⟨ρ, S, hρ.trans_le (min_le_left ε x), hlaw⟩

/-! ### The radius, the coefficients as cumulants, and the test by the coefficients -/

/-- Under the law the radius is at least `π / (192 d L ^ 4)`: the two boxes of the side `L` have
    no zero that near to a real coupling. -/
theorem radius_ge (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L] {c ρ : ℝ}
    {S : Finset ℂ} (hl : NearestLaw C L c ρ S) :
    Real.pi / (192 * (d : ℝ) * (L : ℝ) ^ 4) ≤ ρ := by
  by_contra hn
  rw [not_le] at hn
  obtain ⟨a, ha⟩ := hl.nonempty
  obtain ⟨hsv, hda⟩ := (hl.mem_iff a).mp ha
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by have := C.two_le_dim; omega)
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hK : 0 < 96 * (d : ℝ) * (L : ℝ) ^ 4 := mul_pos (mul_pos (by norm_num) hd) (pow_pos hL 4)
  have hK2 : 0 < 192 * (d : ℝ) * (L : ℝ) ^ 4 :=
    mul_pos (mul_pos (by norm_num) hd) (pow_pos hL 4)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (ρ + Real.pi / (192 * (d : ℝ) * (L : ℝ) ^ 4)) / 2 :=
    ⟨_, rfl⟩
  have hρR : ρ < R := by rw [hRdef]; linarith
  have hR : R * (96 * (d : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2 := by
    have h1 : R < Real.pi / (192 * (d : ℝ) * (L : ℝ) ^ 4) := by rw [hRdef]; linarith
    have h2 := mul_lt_mul_of_pos_right h1 hK
    have e : Real.pi / (192 * (d : ℝ) * (L : ℝ) ^ 4) * (96 * (d : ℝ) * (L : ℝ) ^ 4) =
        Real.pi / 2 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hK2.ne' (by norm_num)]
      ring
    rw [e] at h2
    exact h2
  have hmem : a ∈ ball (c : ℂ) R := mem_ball.mpr (by rw [hda]; exact hρR)
  obtain ⟨h1, h2⟩ := re_wilsonPartition4DComplex_pos_of_mem_ball C.continuous_wilsonPlaq
    (abs_charPlaq_le_dim G C.rep) c L hR hmem
  rcases zero_of_survives C L hsv with h0 | h0
  · unfold part at h0
    rw [h0, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  · unfold part at h0
    rw [h0, Complex.zero_re] at h2
    exact lt_irrefl _ h2

/-- At a positive coupling the coefficient of order `n` of the slope is the difference of the
    cumulants of order `n + 1` of the action, twice that of the half box less that of the full
    box, over `n !`. -/
theorem slopeCoeff_eq_response (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ) [NeZero L]
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    slopeCoeff C L c n = (2 * actionResponse C (boxHalf4D L) c (n + 1) -
      actionResponse C (boxFull4D L) c (n + 1)) / (n.factorial : ℝ) := by
  unfold slopeCoeff
  rw [response_eq C hc (n + 1)]

/-- With no surviving zero in the disc of radius `r ≤ c` about `c`, the coefficients of the
    slope times `r' ^ n` are bounded, for every `r' < r`. -/
theorem bounded_coefficients_of_no_survivor (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    [NeZero L] {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c)
    (h : ∀ z : ℂ, z ∈ ball (c : ℂ) r → ¬ survives C L z) {r' : ℝ} (hr' : 0 < r')
    (hr'r : r' < r) : ∃ K : ℝ, ∀ n : ℕ, |slopeCoeff C L c n| * r' ^ n ≤ K := by
  obtain ⟨s, E, hs, hE, hform, -⟩ := slope_coefficients C L hr hrc
  have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun ⟨z, hz⟩ ↦
    h z ((hs z).mp hz).1 ((hs z).mp hz).2
  obtain ⟨K, hK⟩ := hE r' hr' hr'r
  refine ⟨K, fun n ↦ ?_⟩
  have h1 := hform n
  rw [hs0, Finset.sum_empty, sub_zero] at h1
  have h2 : |slopeCoeff C L c n| = ‖E n‖ := by
    rw [← h1, Complex.norm_real, Real.norm_eq_abs]
  rw [h2]
  exact hK n

/-- The test by the coefficients. If the coefficients of the slope at `c` times `r ^ n` are
    bounded from some order on, `r ≤ c`, then the disc of radius `r` about `c` holds no surviving
    zero of the side `L`. -/
theorem no_survivor_of_bounded_coefficients (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    [NeZero L] {c r K : ℝ} (hr : 0 < r) (hrc : r ≤ c)
    (h : ∀ᶠ n : ℕ in atTop, |slopeCoeff C L c n| * r ^ n ≤ K) (z : ℂ)
    (hz : z ∈ ball (c : ℂ) r) : ¬ survives C L z := by
  intro hsv
  obtain ⟨ρ, S, hρr, hl⟩ := nearest_law C L hr hrc ⟨z, hz, hsv⟩
  have hρ := hl.radius_pos
  have hq : ρ / r < 1 := (div_lt_one hr).mpr hρr
  have hq0 : 0 ≤ ρ / r := (div_pos hρ hr).le
  have h0 : Tendsto (fun n ↦ reading C L c ρ n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ ↦ ρ * K * (ρ / r) ^ n) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul (ρ * K)
      rwa [mul_zero] at h1
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ ρ * K * (ρ / r) ^ n) ?_ hb
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, reading, abs_mul, abs_of_pos (pow_pos hρ (n + 1))]
    have e0 : (ρ / r) ^ n * r ^ n = ρ ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hr n).ne']
    calc ρ ^ (n + 1) * |slopeCoeff C L c n| = ρ * |slopeCoeff C L c n| * ρ ^ n := by ring
      _ = ρ * |slopeCoeff C L c n| * ((ρ / r) ^ n * r ^ n) := by rw [e0]
      _ = ρ * (ρ / r) ^ n * (|slopeCoeff C L c n| * r ^ n) := by ring
      _ ≤ ρ * (ρ / r) ^ n * K :=
        mul_le_mul_of_nonneg_left hn (mul_nonneg hρ.le (pow_nonneg hq0 n))
      _ = ρ * K * (ρ / r) ^ n := by ring
  have h1 : Tendsto (fun n ↦ reading C L c ρ n ^ 2) atTop (𝓝 0) := by
    have h2 := h0.pow 2
    rwa [zero_pow two_ne_zero] at h2
  have h3 := tendsto_nhds_unique hl.jump h1.cesaro
  linarith [hl.two_le]

/-- Bounded coefficients at every coupling give a cold box at every coupling. If every coupling
    `x > 0` has an `ε` in `(0, x]` such that at infinitely many sides `L` the coefficients at `x`
    of the slope of the comparison of the side `L` times `ε ^ n` are bounded in `n`, then every
    coupling has a cold box. -/
theorem every_coupling_of_bounded_coefficients (C : CompactNonAbelianGaugeCarrier G d)
    (h : ∀ x : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧ ∃ᶠ L : ℕ in atTop, ∃ K : ℝ,
      ∀ᶠ n : ℕ in atTop, |slopeCoeff C L x n| * ε ^ n ≤ K) (b : ℝ) : b ∈ coldSet C := by
  refine every_coupling_of_sparse_survivors C (fun x hx ↦ ?_) b
  obtain ⟨ε, he, hex, hf⟩ := h x hx
  refine ⟨ε, he, fun η hη ↦ ?_⟩
  refine (hf.and_eventually (eventually_ge_atTop 1)).mono fun L hL ↦ ?_
  obtain ⟨⟨K, hcoef⟩, hL1⟩ := hL
  have : NeZero L := ⟨by omega⟩
  have hzero : survivorCount C L (ball (x : ℂ) ε) = 0 := by
    obtain ⟨s, g, hs, -⟩ := wilson_poles C x he L
    rw [survivorCount_eq_card C hs]
    by_contra hne
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact no_survivor_of_bounded_coefficients C L he hex hcoef z ((hs z).mp hz).1
      ((hs z).mp hz).2
  rw [hzero, Nat.cast_zero, zero_mul]
  exact mul_nonneg hη.le (Nat.cast_nonneg L)

end Lattice

end
end Aperanton.NearestZeros
