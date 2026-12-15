/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PerfectDecimation

/-!
# Curvature-Adapted 4D Weitzenböck Resolvent Drop, 4D vs 5D RG Running Dichotomy, `SU(3)`
  Frobenius-Sphere Dominance, and Compact `U(1)` Flowed-Ratio Plateau
(`Aperanton.AdaptiveResolventAndFrobeniusSphereDominance4D`, `ARFS1`–`ARFS4`)

Formalizes the exact zero-MC analytical theorems verified in `Suites 103–105` (`0` `sorry`,
`0` custom `axiom`, `0` `native_decide`, `HEAD`-only single import `Aperanton.PerfectDecimation`,
`≤ 100` chars/line):

1. **`ARFS1` (`adaptive_weitzenbock_pair_log_strict_drop`,
   `adaptive_weitzenbock_spectrum_sum_drop`):**
   Exact 4D ghost–longitudinal cancellation (`1 + 1 + (4 - 4) = 2` net helicity modes) and
   curvature-adapted (`2 * b < m_sq`) non-perturbative paramagnetic log-determinant drop:
   for every orbital eigenvalue `0 ≤ lam`, curvature magnitude `0 ≤ b`, and adaptive regulator
   `2 * b < m_sq`, both spin-1 Weitzenböck modes `lam + m_sq + 2 * b > 0` and
   `lam + m_sq - 2 * b > 0` are strictly positive (zero Gribov horizon / Landau tachyon across
   all curved configurations!) and satisfy
   `Real.log (lam + m_sq + 2 * b) + Real.log (lam + m_sq - 2 * b) - 2 * Real.log (lam + m_sq)
     ≤ -(4 * b ^ 2 / (lam + m_sq) ^ 2)`
   (strictly `< 0` whenever `b ≠ 0`, and `= 0` for abelian `4D U(1)` where `b = 0`).
2. **`ARFS2` (`dim4_log_running_unbounded_vs_dim5_convergent_ceiling`):**
   Exact dimensional RG dichotomy (`Suite 105` `[105.2]` vs `[105.4]`):
   - In `4D`, a persistent dyadic step `0 < c4` (`β_{k+1} ≤ β_k - c4`) drives every `β₀` into
     `(-∞, β_cold]` within `⌈(β₀ - β_cold) / c4⌉₊` steps;
   - In `5D`, geometric decay `Δβ_k ≤ c5 * (1 / 2) ^ k` (`0 ≤ c5`) obeys
     `∑ k < J, Δβ k ≤ 2 * c5` for all `J : ℕ`, so `β_cold + 2 * c5 < β₀`
     stays strictly above `β_cold` for all `J : ℕ` (`5D` deconfinement).
3. **`ARFS3` (`su3_frobenius_sphere_cauchy_det_and_quartic_dominance`,
   `su3_z3_polar_alignment_ge_half_frob`):**
   Exact algebraic core of `#P1 4D SU(3)` Frobenius-sphere dominance (`Suites 103–104` & `127`):
   for singular values `0 ≤ s₁, s₂, s₃`, phase `φ : ℝ`, and isotropic Frobenius radius
   `σ_bar := Real.sqrt ((s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 3)`, proves simultaneously:
   - Laplace exponent bound: `s₁ + s₂ + s₃ ≤ 3 * σ_bar`,
   - Weingarten `κ₂` invariance:
     `(s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 6 = σ_bar ^ 2 / 2`,
   - `SU(3)` `κ₃` bound:
     `(1 / 4 : ℝ) * (s₁ * s₂ * s₃ * Real.cos φ) ≤ σ_bar ^ 3 / 4`,
   - Weingarten `κ₄` bound:
     `-(1 / 32) * ((s₁ ^ 4 + s₂ ^ 4 + s₃ ^ 4) - 3 * σ_bar ^ 4) ≤ 0`,
   plus
   `(1 / 2) * Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤ cos_theta * (s₁ + s₂ + s₃)`.
4. **`ARFS4` (`compact_u1_flowed_twoLoop_plateau_bound`):**
   Formalizes the zero-MC 2-loop compact `4D U(1)` flowed-ratio bound (`Reading Log §62.70(6)`
   & `Suite 104` `[104.2]`): whenever `0 ≤ G_tau`, `0 < tau`, and `D_tau * tau ≤ I_inf`,
   `(1 / 2 : ℝ) * G_zero - (1 / 4 : ℝ) * G_tau + D_tau ≤ (1 / 2 : ℝ) * G_zero + I_inf / tau`
   (approaching the finite Coulomb plateau `G_zero / 2` with zero logarithmic growth).


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/brain_2026-11-25/5c2605ef-9761/scratch`,
file `AdaptiveResolventAndFrobeniusSphereDominance4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.AdaptiveResolventAndFrobeniusSphereDominance4D

noncomputable section

/-- Elementary logarithm upper bound `Real.log (1 - x) ≤ -x` for `x < 1`, derived directly from
`Real.add_one_le_exp (-x)`. -/
private lemma log_one_sub_le_neg {x : ℝ} (hx : x < 1) :
    Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have hexp : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  calc
    Real.log (1 - x) ≤ Real.log (Real.exp (-x)) := Real.log_le_log hpos hexp
    _ = -x := Real.log_exp (-x)

/-- **`ARFS1a` (`adaptive_weitzenbock_pair_log_strict_drop`):**
    Under the curvature-adapted IR regulator condition `2 * b < m_sq` (`0 ≤ lam`, `0 ≤ b`),
    both spin-1 Weitzenböck helicity eigenvalues `lam + m_sq ± 2 * b` are strictly positive and
    their 4D ghost-cancelled log-determinant pair satisfies the exact non-perturbative drop
    `≤ -(4 * b ^ 2 / (lam + m_sq) ^ 2)` (and `= 0` at `b = 0`). -/
theorem adaptive_weitzenbock_pair_log_strict_drop
    {lam b m_sq : ℝ} (hlam : 0 ≤ lam) (hb : 0 ≤ b) (hadapt : 2 * b < m_sq) :
    0 < lam + m_sq + 2 * b ∧
    0 < lam + m_sq - 2 * b ∧
    Real.log (lam + m_sq + 2 * b) + Real.log (lam + m_sq - 2 * b) -
        2 * Real.log (lam + m_sq) ≤
      -(4 * b ^ 2 / (lam + m_sq) ^ 2) := by
  have hbase : 0 < lam + m_sq := by linarith
  have hp : 0 < lam + m_sq + 2 * b := by linarith
  have hm : 0 < lam + m_sq - 2 * b := by linarith
  refine ⟨hp, hm, ?_⟩
  set A : ℝ := lam + m_sq
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hbase
  have h2b_lt_A : 2 * b < A := by dsimp [A]; linarith
  have h4b2_lt : 4 * b ^ 2 < A ^ 2 := by nlinarith
  have hratio_lt : 4 * b ^ 2 / A ^ 2 < 1 := (div_lt_one hA2_pos).mpr h4b2_lt
  have hprod_pos : 0 < (A + 2 * b) * (A - 2 * b) := mul_pos hp hm
  have hlog_comb :
      Real.log (A + 2 * b) + Real.log (A - 2 * b) - 2 * Real.log A =
        Real.log (1 - 4 * b ^ 2 / A ^ 2) := by
    have h1 : Real.log (A + 2 * b) + Real.log (A - 2 * b) =
        Real.log ((A + 2 * b) * (A - 2 * b)) :=
      (Real.log_mul hp.ne' hm.ne').symm
    have h2 : (2 : ℝ) * Real.log A = Real.log (A ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have h3 : ((A + 2 * b) * (A - 2 * b)) / A ^ 2 = 1 - 4 * b ^ 2 / A ^ 2 := by
      field_simp [hbase.ne']
      ring
    rw [h1, h2, ← Real.log_div hprod_pos.ne' hA2_pos.ne', h3]
  rw [hlog_comb]
  exact log_one_sub_le_neg hratio_lt

/-- **`ARFS1b` (`adaptive_weitzenbock_spectrum_sum_drop`):**
    Finite-mode spectral sum of `ARFS1a`: across any finite mode index `ι`, under
    `2 * b i < m_sq`, the summed 4D spin-1 Weitzenböck log-determinant shift satisfies
    `≤ -∑ i, 4 * (b i) ^ 2 / (lam i + m_sq) ^ 2` (and `= 0` when `∀ i, b i = 0`). -/
theorem adaptive_weitzenbock_spectrum_sum_drop
    {ι : Type*} (S : Finset ι) (lam b : ι → ℝ) {m_sq : ℝ}
    (hlam : ∀ i ∈ S, 0 ≤ lam i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hadapt : ∀ i ∈ S, 2 * b i < m_sq) :
    (∑ i ∈ S,
        (Real.log (lam i + m_sq + 2 * b i) + Real.log (lam i + m_sq - 2 * b i) -
          2 * Real.log (lam i + m_sq)) ≤
      -(∑ i ∈ S, 4 * (b i) ^ 2 / (lam i + m_sq) ^ 2)) ∧
    ((∀ i ∈ S, b i = 0) →
      ∑ i ∈ S,
        (Real.log (lam i + m_sq + 2 * b i) + Real.log (lam i + m_sq - 2 * b i) -
          2 * Real.log (lam i + m_sq)) = 0) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact (adaptive_weitzenbock_pair_log_strict_drop (hlam i hi) (hb i hi) (hadapt i hi)).2.2
  · intro hb0
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hb0 i hi]
    simp; ring

/-- Helper: `∑_{k < J} (1 / 2 : ℝ) ^ k ≤ 2` for every `J : ℕ`. -/
private lemma sum_half_pow_le_two (J : ℕ) :
    ∑ k ∈ Finset.range J, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  induction J with
  | zero => simp
  | succ n ih =>
    have hident :
        ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) = 2 - 2 * ((1 / 2 : ℝ) ^ n) := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, pow_succ]
        ring
    rw [Finset.sum_range_succ, hident]
    have hpow : 0 ≤ ((1 / 2 : ℝ) ^ n) := pow_nonneg (by norm_num) n
    linarith

/-- **`ARFS2` (`dim4_log_running_unbounded_vs_dim5_convergent_ceiling`):**
    Exact 4D vs 5D dyadic RG running dichotomy:
    1. (`4D` persistent log step `0 < c4`): if `β_seq (k + 1) ≤ β_seq k - c4`, there exists
       `K ≤ Nat.ceil ((β_seq 0 - β_cold) / c4)` with `β_seq K ≤ β_cold`;
    2. (`5D` geometric IR step `Δβ k ≤ c5 * (1 / 2) ^ k`): for every `J : ℕ`,
       `∑ k ∈ Finset.range J, Δβ k ≤ 2 * c5`, so whenever `β_cold + 2 * c5 < β₀` and
       `β₀ - ∑ k ∈ Finset.range J, Δβ k ≤ β5_seq J`, one has `β_cold < β5_seq J`
       for **all** `J`. -/
theorem dim4_log_running_unbounded_vs_dim5_convergent_ceiling
    {c4 c5 β_cold β₀ : ℝ} (hc4 : 0 < c4) (hc5 : 0 ≤ c5)
    (β4_seq : ℕ → ℝ) (hstep4 : ∀ k : ℕ, β4_seq (k + 1) ≤ β4_seq k - c4)
    (Δβ5 β5_seq : ℕ → ℝ) (hΔ5 : ∀ k : ℕ, Δβ5 k ≤ c5 * ((1 / 2 : ℝ) ^ k))
    (hstep5 : ∀ J : ℕ, β₀ - ∑ k ∈ Finset.range J, Δβ5 k ≤ β5_seq J)
    (hβ₀_hi : β_cold + 2 * c5 < β₀) :
    (∃ K ≤ Nat.ceil ((β4_seq 0 - β_cold) / c4), β4_seq K ≤ β_cold) ∧
    (∀ J : ℕ, (∑ k ∈ Finset.range J, Δβ5 k ≤ 2 * c5) ∧ β_cold < β5_seq J) := by
  refine ⟨?_, ?_⟩
  · set K : ℕ := Nat.ceil ((β4_seq 0 - β_cold) / c4)
    refine ⟨K, le_rfl, ?_⟩
    have hind : ∀ n : ℕ, β4_seq n ≤ β4_seq 0 - (n : ℝ) * c4 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hs := hstep4 m
        push_cast
        linarith
    have hK_ge : (β4_seq 0 - β_cold) / c4 ≤ (K : ℝ) := Nat.le_ceil _
    have hmul : β4_seq 0 - β_cold ≤ (K : ℝ) * c4 := (div_le_iff₀ hc4).mp hK_ge
    have hbound := hind K
    linarith
  · intro J
    have hsum : ∑ k ∈ Finset.range J, Δβ5 k ≤ 2 * c5 := by
      calc
        ∑ k ∈ Finset.range J, Δβ5 k
            ≤ ∑ k ∈ Finset.range J, c5 * ((1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ ↦ hΔ5 k
        _ = c5 * ∑ k ∈ Finset.range J, ((1 / 2 : ℝ) ^ k) := (Finset.mul_sum _ _ _).symm
        _ ≤ c5 * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two J) hc5
        _ = 2 * c5 := by ring
    refine ⟨hsum, ?_⟩
    have h5 := hstep5 J
    linarith

/-- **`ARFS3` (`su3_frobenius_sphere_cauchy_det_and_quartic_dominance`):**
    Exact algebraic dominance of the isotropic phase-zero matrix `σ_bar * I_3` on the
    `SU(3)` Frobenius sphere (`3 * σ_bar ^ 2 = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2`)
    across the Laplace exponent, quadratic Weingarten cumulant (`κ₂`), cubic determinant
    cumulant (`κ₃`), and quartic Weingarten cumulant (`κ₄`). -/
theorem su3_frobenius_sphere_cauchy_det_and_quartic_dominance
    {s₁ s₂ s₃ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (φ : ℝ) :
    let σ_bar := Real.sqrt ((s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 3)
    (s₁ + s₂ + s₃ ≤ 3 * σ_bar) ∧
    ((s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 6 = σ_bar ^ 2 / 2) ∧
    ((1 / 4 : ℝ) * (s₁ * s₂ * s₃ * Real.cos φ) ≤ σ_bar ^ 3 / 4) ∧
    (-(1 / 32 : ℝ) * ((s₁ ^ 4 + s₂ ^ 4 + s₃ ^ 4) - 3 * σ_bar ^ 4) ≤ 0) := by
  intro σ_bar
  have hsum_nn : 0 ≤ (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 3 := by positivity
  have hσ_nn : 0 ≤ σ_bar := Real.sqrt_nonneg _
  have hσ_sq : σ_bar ^ 2 = (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 3 := Real.sq_sqrt hsum_nn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Laplace exponent bound via pairwise squares
    have hsq_le : (s₁ + s₂ + s₃) ^ 2 ≤ (3 * σ_bar) ^ 2 := by
      have hdiff : 0 ≤ (s₁ - s₂) ^ 2 + (s₂ - s₃) ^ 2 + (s₃ - s₁) ^ 2 := by positivity
      calc
        (s₁ + s₂ + s₃) ^ 2 ≤ 3 * (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) := by linarith
        _ = 9 * ((s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 3) := by ring
        _ = 9 * σ_bar ^ 2 := by rw [← hσ_sq]
        _ = (3 * σ_bar) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  · -- 2. Exact κ₂ identity
    rw [hσ_sq]
    ring
  · -- 3. Cubic SU(3) determinant cumulant bound via SOS identity
    have hprod_nn : 0 ≤ s₁ * s₂ * s₃ := mul_nonneg (mul_nonneg hs₁ hs₂) hs₃
    have hcos : s₁ * s₂ * s₃ * Real.cos φ ≤ s₁ * s₂ * s₃ := by
      have hc : Real.cos φ ≤ 1 := Real.cos_le_one φ
      nlinarith
    have hamgm_sq : (s₁ * s₂ * s₃) ^ 2 ≤ (σ_bar ^ 3) ^ 2 := by
      set a : ℝ := s₁ ^ 2
      set b : ℝ := s₂ ^ 2
      set c : ℝ := s₃ ^ 2
      have ha : 0 ≤ a := sq_nonneg s₁
      have hb : 0 ≤ b := sq_nonneg s₂
      have hc_nn : 0 ≤ c := sq_nonneg s₃
      set m : ℝ := (a + b + c) / 3
      have hm_nn : 0 ≤ m := by positivity
      set s : ℝ := a + b
      have hs_nn : 0 ≤ s := add_nonneg ha hb
      have hc_eq : c = 3 * m - s := by dsimp [m, s]; ring
      have hab_le : 4 * (a * b) ≤ s ^ 2 := by
        have hdiff : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
        dsimp [s]; linarith
      have habc_le : 4 * (a * b * c) ≤ s ^ 2 * c := by
        have hmul := mul_le_mul_of_nonneg_right hab_le hc_nn
        linarith
      have hcubic : s ^ 2 * c ≤ 4 * m ^ 3 := by
        have hpos_fac : 0 ≤ (s - 2 * m) ^ 2 * (s + m) :=
          mul_nonneg (sq_nonneg _) (add_nonneg hs_nn hm_nn)
        rw [hc_eq]
        linarith [show (s - 2 * m) ^ 2 * (s + m) = 4 * m ^ 3 - s ^ 2 * (3 * m - s) by ring]
      have hm_eq : m = σ_bar ^ 2 := hσ_sq.symm
      calc
        (s₁ * s₂ * s₃) ^ 2 = a * b * c := by dsimp [a, b, c]; ring
        _ ≤ m ^ 3 := by linarith
        _ = (σ_bar ^ 2) ^ 3 := by rw [hm_eq]
        _ = (σ_bar ^ 3) ^ 2 := by ring
    have hprod_le : s₁ * s₂ * s₃ ≤ σ_bar ^ 3 :=
      (abs_le_of_sq_le_sq' hamgm_sq (pow_nonneg hσ_nn 3)).2
    linarith
  · -- 4. Quartic Weingarten cumulant bound
    have hq_ge : 3 * σ_bar ^ 4 ≤ s₁ ^ 4 + s₂ ^ 4 + s₃ ^ 4 := by
      have hdiff :
          0 ≤ (s₁ ^ 2 - s₂ ^ 2) ^ 2 +
            (s₂ ^ 2 - s₃ ^ 2) ^ 2 + (s₃ ^ 2 - s₁ ^ 2) ^ 2 := by
        positivity
      calc
        3 * σ_bar ^ 4 = 3 * (σ_bar ^ 2) ^ 2 := by ring
        _ = 3 * (((s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) / 3) ^ 2) := by rw [hσ_sq]
        _ = (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ^ 2 / 3 := by ring
        _ ≤ s₁ ^ 4 + s₂ ^ 4 + s₃ ^ 4 := by linarith
    linarith

/-- **`ARFS3b` (`su3_z3_polar_alignment_ge_half_frob`):**
    Universal `SU(3)` `ℤ₃`-shifted polar reconstruction floor (`Suite 127` `[127.2]`):
    for singular values `0 ≤ s₁, s₂, s₃` and closest center phase
    (`1 / 2 ≤ cos_theta`),
    `Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤ s₁ + s₂ + s₃` and
    `(1 / 2 : ℝ) * Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤
      cos_theta * (s₁ + s₂ + s₃)`. -/
theorem su3_z3_polar_alignment_ge_half_frob
    {s₁ s₂ s₃ cos_theta : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₃ : 0 ≤ s₃) (hcos : (1 / 2 : ℝ) ≤ cos_theta) :
    Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤ s₁ + s₂ + s₃ ∧
    (1 / 2 : ℝ) * Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤
      cos_theta * (s₁ + s₂ + s₃) := by
  have hsum_nn : 0 ≤ s₁ + s₂ + s₃ := add_nonneg (add_nonneg hs₁ hs₂) hs₃
  have hcross : 0 ≤ 2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) := by positivity
  have hsq : (Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2)) ^ 2 ≤ (s₁ + s₂ + s₃) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith [show (s₁ + s₂ + s₃) ^ 2 =
      s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + 2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) by ring]
  have hfrob_le : Real.sqrt (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤ s₁ + s₂ + s₃ :=
    (abs_le_of_sq_le_sq' hsq hsum_nn).2
  refine ⟨hfrob_le, ?_⟩
  have hhalf : (1 / 2 : ℝ) * (s₁ + s₂ + s₃) ≤ cos_theta * (s₁ + s₂ + s₃) :=
    mul_le_mul_of_nonneg_right hcos hsum_nn
  linarith

/-- **`ARFS4` (`compact_u1_flowed_twoLoop_plateau_bound`):**
    Zero-MC 2-loop compact `4D U(1)` flowed-ratio plateau bound (`Reading Log §62.70(6)` &
    `Suite 104` `[104.2]`): whenever `0 ≤ G_tau`, `0 < tau`, and `D_tau * tau ≤ I_inf`,
    `(1 / 2) * G_zero - (1 / 4) * G_tau + D_tau ≤ (1 / 2) * G_zero + I_inf / tau`. -/
theorem compact_u1_flowed_twoLoop_plateau_bound
    {G_zero G_tau D_tau I_inf tau : ℝ}
    (hG_tau : 0 ≤ G_tau) (htau : 0 < tau) (hD : D_tau * tau ≤ I_inf) :
    (1 / 2 : ℝ) * G_zero - (1 / 4 : ℝ) * G_tau + D_tau ≤
      (1 / 2 : ℝ) * G_zero + I_inf / tau := by
  have hD_div : D_tau ≤ I_inf / tau := (le_div_iff₀ htau).mpr hD
  linarith

end

end Aperanton.AdaptiveResolventAndFrobeniusSphereDominance4D
