/-
  Aperanton/LagLogConvexity.lean -- IN THE EIGENFRAME THE REFLECTED CORRELATION OF ONE BLOCK IS A
  LOG-CONVEX FUNCTION OF THE LAG, EXACTLY, AND A LAG COSTS A POWER.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 49 (staked before this module, commit 855aada704); it is 48.1 of that page.
  Seat iii-6f, 2026-11-18.

  `cv x P g g' s n` of `WeightedGramBlocks` is the connected reflected correlation of a block in
  the eigenframe.  For a block of width `W`, `s = g + g' + W` and `n = g + g' + 2 W`.
    LL1 `cv_eq_centred`: it is the sum of the squares of the CENTRED block against the two gaps,
        over the trace: `Σ (P i j - m [i = j] x_i^W)² x_i^g x_j^g' / Σ x^n`.
    LL2 `cv_nonneg_of_width`: it is nonnegative.
    LL3 `cv_sq_le`: `cv (g+1) (g'+1) ² ≤ cv g (g'+2) · cv (g+2) g'`, with no added term
        (TB1 of `TwoBlockVarianceBound` on the centred block and its transpose).
    LL4 `pow_le_of_sq_le`: a nonnegative sequence with `c(k+1)² ≤ c(k) c(k+2)` has
        `c(k₀+1)^(i+1) ≤ c(k₀)^i · c(k₀+i+1)`.
    LL5 `cv_lag_pow`: `cv (k₀+1) (r+i) ^(i+1) ≤ cv k₀ (r+i+1) ^i · cv (k₀+i+1) r`.
  So a floor of the correlation at one lag and its ceiling at the lag before give a floor at every
  later lag.  The kernel's `core_variance` is the bound from above across a lag, with an added term
  for the way round; this is the bound from below, and it has none.

  WHAT THIS IS NOT.  A statement about a lattice: that a Wilson expectation of a slab is such a
  `cv` in the limit of the truncation is the rest of (T).  A floor at any lag: 48.2 of the page is
  not in the kernel, and the statement of 48.3 is open.  (V) is not proved.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.TwoBlockVarianceBound

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Matrix

namespace Aperanton.LagLogConvexity

open Aperanton.WeightedGramBlocks Aperanton.TwoBlockVarianceBound

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **THE CENTRED BLOCK** of width `W`: the block minus its mean on the diagonal. -/
def centredBlock (x : I → ℝ) (P : Matrix I I ℝ) (W s n : ℕ) : Matrix I I ℝ :=
  fun i j ↦ P i j - if i = j then (∑ k, P k k * x k ^ s) / (∑ k, x k ^ n) * x i ^ W else 0

/-- The sum of the squares of a block against two gaps. -/
def lagSum (x : I → ℝ) (Q : Matrix I I ℝ) (a b : ℕ) : ℝ :=
  ∑ i, ∑ j, Q i j ^ 2 * (x i ^ a * x j ^ b)

omit [DecidableEq I] in
lemma lagSum_nonneg {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (Q : Matrix I I ℝ) (a b : ℕ) :
    0 ≤ lagSum x Q a b :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hx0 i) a) (pow_nonneg (hx0 j) b))

/-- **LL1.** The reflected correlation of a block of width `W` is the correlation of the centred
block. -/
theorem cv_eq_centred (x : I → ℝ) (P : Matrix I I ℝ) {g g' W s n : ℕ}
    (hD : ∑ i, x i ^ n ≠ 0) (hs : s = g + g' + W) (hn : n = g + g' + 2 * W) :
    cv x P g g' s n = lagSum x (centredBlock x P W s n) g g' / ∑ i, x i ^ n := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ∑ k, x k ^ n := ⟨_, rfl⟩
  have hD' : D ≠ 0 := by rw [hDdef]; exact hD
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ k, P k k * x k ^ s) / D := ⟨_, rfl⟩
  have hmD : ∑ k, P k k * x k ^ s = m * D := by
    rw [hm]
    field_simp
  have hpt : ∀ i j : I, (P i j - if i = j then m * x i ^ W else 0) ^ 2 * (x i ^ g * x j ^ g') =
      P i j * x i ^ g * (P i j * x j ^ g') - (if i = j then 2 * m * (P i i * x i ^ s) else 0) +
        (if i = j then m ^ 2 * x i ^ n else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      rw [hs, hn]
      ring
    · simp only [h, ↓reduceIte]
      ring
  have e1 : ∑ i, 2 * m * (P i i * x i ^ s) = 2 * m * (m * D) := by
    rw [← Finset.mul_sum, hmD]
  have e2 : ∑ i, m ^ 2 * x i ^ n = m ^ 2 * D := by
    rw [← Finset.mul_sum, hDdef]
  have key : lagSum x (centredBlock x P W s n) g g' =
      (∑ j, ∑ i, P i j * x i ^ g * (P i j * x j ^ g')) - m ^ 2 * D := by
    unfold lagSum centredBlock
    rw [← hDdef, ← hm]
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [e1, e2, Finset.sum_comm]
    ring
  unfold cv
  rw [key, ← hDdef, ← hm]
  field_simp

omit [DecidableEq I] in
/-- **LL2.** The reflected correlation of a block of width `W` is nonnegative. -/
theorem cv_nonneg_of_width {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (P : Matrix I I ℝ)
    {g g' W s n : ℕ} (hD : 0 < ∑ i, x i ^ n) (hs : s = g + g' + W) (hn : n = g + g' + 2 * W) :
    0 ≤ cv x P g g' s n := by
  classical
  rw [cv_eq_centred x P hD.ne' hs hn]
  exact div_nonneg (lagSum_nonneg hx0 _ _ _) hD.le

omit [DecidableEq I] in
/-- The sum against two gaps is log-convex in the lag (TB1 on the block and its transpose). -/
theorem lagSum_sq_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (Q : Matrix I I ℝ) (g g' : ℕ) :
    lagSum x Q (g + 1) (g' + 1) ^ 2 ≤ lagSum x Q g (g' + 2) * lagSum x Q (g + 2) g' := by
  have e : ∀ a b : ℕ, lagSum x Q a b =
      ∑ p : I × I, Q p.1 p.2 ^ 2 * (x p.2 ^ b * x p.1 ^ a) := by
    intro a b
    unfold lagSum
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    show Q i j ^ 2 * (x i ^ a * x j ^ b) = Q i j ^ 2 * (x j ^ b * x i ^ a)
    ring
  have h := sq_sum_pairs_le hx0 Q Qᵀ (Finset.univ : Finset (I × I)) (g := g' + 1) (g' := g + 1)
    (g₁ := g' + 2) (g₂ := g') (g'₁ := g) (g'₂ := g + 2) (by ring) (by ring)
  have e1 : (∑ p : I × I, Q p.1 p.2 * x p.2 ^ (g' + 1) * (Qᵀ p.2 p.1 * x p.1 ^ (g + 1))) =
      lagSum x Q (g + 1) (g' + 1) := by
    rw [e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply]
    ring
  have e2 : (∑ p : I × I, Qᵀ p.2 p.1 ^ 2 * (x p.2 ^ g' * x p.1 ^ (g + 2))) =
      lagSum x Q (g + 2) g' := by
    rw [e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply]
  rw [e1, e2, ← e] at h
  exact h

omit [DecidableEq I] in
/-- **LL3.** The reflected correlation of a block is log-convex in the lag, with no added term. -/
theorem cv_sq_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (P : Matrix I I ℝ) {g g' W s n : ℕ}
    (hD : 0 < ∑ i, x i ^ n) (hs : s = g + g' + 2 + W) (hn : n = g + g' + 2 + 2 * W) :
    cv x P (g + 1) (g' + 1) s n ^ 2 ≤ cv x P g (g' + 2) s n * cv x P (g + 2) g' s n := by
  classical
  rw [cv_eq_centred x P hD.ne' (g := g + 1) (g' := g' + 1) (W := W) (by omega) (by omega),
    cv_eq_centred x P hD.ne' (g := g) (g' := g' + 2) (W := W) (by omega) (by omega),
    cv_eq_centred x P hD.ne' (g := g + 2) (g' := g') (W := W) (by omega) (by omega)]
  have h := lagSum_sq_le hx0 (centredBlock x P W s n) g g'
  rw [div_pow, div_mul_div_comm, sq (∑ i, x i ^ n)]
  exact div_le_div_of_nonneg_right h (mul_nonneg hD.le hD.le)

/-- **LL4 (A LAG COSTS A POWER).** A nonnegative sequence with `c(k+1)² ≤ c(k) c(k+2)` up to `L`
has `c(k₀+1)^(i+1) ≤ c(k₀)^i · c(k₀+i+1)`. -/
theorem pow_le_of_sq_le {c : ℕ → ℝ} {L : ℕ} (h0 : ∀ k, k ≤ L → 0 ≤ c k)
    (hc : ∀ k, k + 2 ≤ L → c (k + 1) ^ 2 ≤ c k * c (k + 2)) :
    ∀ (i k₀ : ℕ), k₀ + i + 1 ≤ L → c (k₀ + 1) ^ (i + 1) ≤ c k₀ ^ i * c (k₀ + i + 1) := by
  intro i
  induction i with
  | zero =>
    intro k₀ _
    simp
  | succ i ih =>
    intro k₀ hk
    have h1 := ih (k₀ + 1) (by omega)
    have h2 := hc k₀ (by omega)
    have ea : k₀ + 1 + i + 1 = k₀ + (i + 1) + 1 := by omega
    have eb : k₀ + 1 + 1 = k₀ + 2 := by omega
    rw [ea, eb] at h1
    rcases (h0 (k₀ + 1) (by omega)).eq_or_lt with hz | hpos
    · rw [← hz, zero_pow (by omega)]
      exact mul_nonneg (pow_nonneg (h0 k₀ (by omega)) _) (h0 _ (by omega))
    · have h3 : (c (k₀ + 1) ^ 2) ^ (i + 1) ≤ (c k₀ * c (k₀ + 2)) ^ (i + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) h2 _
      have h4 : c (k₀ + 1) ^ i * c (k₀ + 1) ^ (i + 1 + 1) ≤
          c (k₀ + 1) ^ i * (c k₀ ^ (i + 1) * c (k₀ + (i + 1) + 1)) := by
        calc c (k₀ + 1) ^ i * c (k₀ + 1) ^ (i + 1 + 1) = (c (k₀ + 1) ^ 2) ^ (i + 1) := by ring
          _ ≤ (c k₀ * c (k₀ + 2)) ^ (i + 1) := h3
          _ = c k₀ ^ (i + 1) * c (k₀ + 2) ^ (i + 1) := mul_pow _ _ _
          _ ≤ c k₀ ^ (i + 1) * (c (k₀ + 1) ^ i * c (k₀ + (i + 1) + 1)) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (h0 k₀ (by omega)) _)
          _ = c (k₀ + 1) ^ i * (c k₀ ^ (i + 1) * c (k₀ + (i + 1) + 1)) := by ring
      exact le_of_mul_le_mul_left h4 (pow_pos hpos i)

omit [DecidableEq I] in
/-- **LL5.** A floor of the reflected correlation at the lag `k₀ + 1` and its ceiling at the lag
`k₀` give a floor at the lag `k₀ + i + 1`. -/
theorem cv_lag_pow {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (P : Matrix I I ℝ) {W s n : ℕ}
    (hD : 0 < ∑ i, x i ^ n) (k₀ r i : ℕ) (hs : s = k₀ + r + i + 1 + W)
    (hn : n = k₀ + r + i + 1 + 2 * W) :
    cv x P (k₀ + 1) (r + i) s n ^ (i + 1) ≤
      cv x P k₀ (r + i + 1) s n ^ i * cv x P (k₀ + i + 1) r s n := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = k₀ + r + i + 1 := ⟨_, rfl⟩
  have h0 : ∀ k, k ≤ L → 0 ≤ cv x P k (L - k) s n := fun k hk ↦
    cv_nonneg_of_width hx0 P hD (W := W) (by omega) (by omega)
  have hc : ∀ k, k + 2 ≤ L →
      cv x P (k + 1) (L - (k + 1)) s n ^ 2 ≤
        cv x P k (L - k) s n * cv x P (k + 2) (L - (k + 2)) s n := by
    intro k hk
    have e1 : L - (k + 1) = L - (k + 2) + 1 := by omega
    have e2 : L - k = L - (k + 2) + 2 := by omega
    rw [e1, e2]
    exact cv_sq_le hx0 P hD (W := W) (by omega) (by omega)
  have h := pow_le_of_sq_le (c := fun k ↦ cv x P k (L - k) s n) h0 hc i k₀ (by omega)
  have a1 : L - (k₀ + 1) = r + i := by omega
  have a2 : L - k₀ = r + i + 1 := by omega
  have a3 : L - (k₀ + i + 1) = r := by omega
  simp only [a1, a2, a3] at h
  exact h

end

end Aperanton.LagLogConvexity
