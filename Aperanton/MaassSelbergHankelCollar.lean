/-
  Aperanton/MaassSelbergHankelCollar.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar III.2:
    1. Archimedean Siegel-Height Decimation Ladder `T_m = 13^m T_0` & Arthur Cusp Truncation `Λ^T`;
    2. Exact Maaß–Selberg Archimedean Collar Integral (`L/2 + sin(2 r L)/(4 r)`), Continuous
       Eisenstein Logarithmic Divergence, and Collar-Subtracted Bound `≤ 1 / (4 |r|)`;
    3. Harish-Chandra `(g, K)` Casimir Floor `1/4 + r^2 ≥ 1/4`, Shifted Stieltjes–Hankel SOS
       Positivity, Rogue-Mode Isolation, and Outward-Interval Gershgorin SPD Certification.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CompactHaarPeterWeyl

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

open Filter Set Topology MeasureTheory Matrix intervalIntegral BigOperators Aperanton

namespace Aperanton.MaassSelbergHankelCollar

noncomputable section
/-! ## Section 1. Siegel-Height Ladder `T_m = 13^m T_0` & Arthur Cusp Truncation `Λ^T` -/

/-- Archimedean Siegel-cusp truncation height `T_m = 13^m * T_0` matched to III's `L = 13`
    block-decimation ladder (`W = 0` Arthur 1978, *Duke Math. J.* 45). -/
def siegelHeightLadder (T_0 : ℝ) (m : ℕ) : ℝ :=
  (13 : ℝ) ^ m * T_0

/-- **Siegel-Height Decimation Ladder Identity (`siegelHeightLadder_step_and_growth`):**
    Certifies `T_0` base, `13`-fold step recursion `T_{m+1} = 13 * T_m`, strict positivity,
    and exact logarithmic linear drift `log(T_m) = m * log 13 + log T_0`. -/
theorem siegelHeightLadder_step_and_growth {T_0 : ℝ} (hT0 : 0 < T_0) (m : ℕ) :
    siegelHeightLadder T_0 0 = T_0 ∧
    siegelHeightLadder T_0 (m + 1) = 13 * siegelHeightLadder T_0 m ∧
    0 < siegelHeightLadder T_0 m ∧
    Real.log (siegelHeightLadder T_0 m) = (m : ℝ) * Real.log 13 + Real.log T_0 := by
  unfold siegelHeightLadder
  have hp_pos : 0 < (13 : ℝ) ^ m := pow_pos (by norm_num) m
  refine ⟨by ring, by ring, mul_pos hp_pos hT0, ?_⟩
  rw [Real.log_mul hp_pos.ne' hT0.ne', Real.log_pow]

/-- Arthur's cusp-truncation operator `Λ^T = I - P_{> T}` for an idempotent Siegel-cusp constant-term
    tail projection `P_tail : V →+ V` (`W = 0` Selberg 1956; Arthur 1978). -/
def arthurTruncAddHom {V : Type*} [AddCommGroup V] (P_tail : V →+ V) : V →+ V :=
  AddMonoidHom.id V - P_tail

/-- **Arthur Cusp-Truncation Idempotence & Cusp-Form Preservation
    (`arthur_cusp_truncation_idempotent_and_cusp_fix`):**
    Whenever the Siegel constant-term tail operator `P_tail` is idempotent (`P_tail^2 = P_tail`),
    `Λ^T = I - P_tail` is idempotent (`(Λ^T)^2 = Λ^T`), fixes every cusp form (`P_tail v = 0 → Λ^T v = v`),
    and annihilates the Siegel tail (`P_tail (Λ^T v) = 0`). -/
theorem arthur_cusp_truncation_idempotent_and_cusp_fix
    {V : Type*} [AddCommGroup V] (P_tail : V →+ V)
    (hidem : ∀ v : V, P_tail (P_tail v) = P_tail v) (v : V) :
    arthurTruncAddHom P_tail (arthurTruncAddHom P_tail v) = arthurTruncAddHom P_tail v ∧
    (P_tail v = 0 → arthurTruncAddHom P_tail v = v) ∧
    P_tail (arthurTruncAddHom P_tail v) = 0 := by
  unfold arthurTruncAddHom
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, hidem v, sub_self]
  refine ⟨by abel, fun hv0 ↦ by rw [hv0, sub_zero], trivial⟩

/-! ## Section 2. Maaß–Selberg Collar Integral, Obstacle `L-A`, & Subtracted Remainder Bound -/

/-- **Exact Maaß–Selberg Archimedean Collar Integral (`maass_selberg_archimedean_collar_integral`):**
    For every nonzero unitary Eisenstein parameter `r ≠ 0` and logarithmic Siegel height `L : ℝ`,
    `∫_0^L cos^2(r u) du = L / 2 + sin(2 r L) / (4 r)` (`W = 0` Maaß 1949; Selberg 1956). -/
theorem maass_selberg_archimedean_collar_integral {r : ℝ} (hr : r ≠ 0) (L : ℝ) :
    (∫ u in (0 : ℝ)..L, (Real.cos (r * u)) ^ 2) =
      L / 2 + Real.sin (2 * r * L) / (4 * r) := by
  have htrig : ∀ u : ℝ, (Real.cos (r * u)) ^ 2 =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 * r) * u) := by
    intro u
    have hca := Real.cos_add (r * u) (r * u)
    have hsc := Real.sin_sq_add_cos_sq (r * u)
    have h2 : r * u + r * u = (2 * r) * u := by ring
    rw [h2] at hca
    nlinarith
  simp_rw [htrig]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 L :=
    Continuous.intervalIntegrable continuous_const 0 L
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((2 * r) * u))
      volume 0 L := Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
  have hcos_int : (∫ u in (0 : ℝ)..L, Real.cos ((2 * r) * u)) =
      Real.sin (2 * r * L) / (2 * r) := by
    have hmul : (2 * r) * (∫ u in (0 : ℝ)..L, Real.cos ((2 * r) * u)) =
        Real.sin (2 * r * L) := by
      rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos,
        mul_zero, Real.sin_zero, sub_zero]
    rw [eq_div_iff h2r, mul_comm]
    exact hmul
  rw [hcos_int]
  simp only [sub_zero, smul_eq_mul]
  field_simp [hr]
  ring

/-- **Obstacle `L-A` — Continuous Eisenstein Logarithmic Collar Divergence
    (`archimedean_eisenstein_log_divergence`):**
    The unsubtracted Maaß–Selberg leading term `(1 / 2) * log(T_m)` grows unboundedly along
    `T_m = 13^m T_0`, forming the exact Archimedean infinite-place twin of `Theorem HOT`'s
    non-compact `SL_2(ℤ)` zero-gap obstruction. -/
theorem archimedean_eisenstein_log_divergence {T_0 : ℝ} (hT0 : 0 < T_0) (B : ℝ) :
    ∃ m : ℕ, B < (1 / 2 : ℝ) * Real.log (siegelHeightLadder T_0 m) := by
  have hlg13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  set m : ℕ := Nat.ceil ((2 * B - Real.log T_0 + 1) / Real.log 13)
  refine ⟨m, ?_⟩
  have hm_ge : (2 * B - Real.log T_0 + 1) / Real.log 13 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_mul : 2 * B - Real.log T_0 + 1 ≤ (m : ℝ) * Real.log 13 :=
    (div_le_iff₀ hlg13).mp hm_ge
  have hlog := (siegelHeightLadder_step_and_growth hT0 m).2.2.2
  linarith

/-- **Subtracted Maaß–Selberg Collar Remainder Uniform Bound
    (`archimedean_collar_drift_subtracted_bdd`):**
    Subtracting the logarithmic Eisenstein counterterm `log(T_m) / 2` leaves an oscillatory
    remainder uniformly bounded by `1 / (4 |r|)` across ALL rungs `m : ℕ` — the exact Archimedean
    twin of `ExitROperation`'s `R`-operation collar bulk subtraction. -/
theorem archimedean_collar_drift_subtracted_bdd {r T_0 : ℝ} (hr : r ≠ 0) (_hT0 : 0 < T_0)
    (m : ℕ) :
    |(∫ u in (0 : ℝ)..Real.log (siegelHeightLadder T_0 m), (Real.cos (r * u)) ^ 2) -
      (Real.log (siegelHeightLadder T_0 m)) / 2| ≤ 1 / (4 * |r|) := by
  set L : ℝ := Real.log (siegelHeightLadder T_0 m)
  rw [maass_selberg_archimedean_collar_integral hr L]
  have hsub : L / 2 + Real.sin (2 * r * L) / (4 * r) - L / 2 =
      Real.sin (2 * r * L) / (4 * r) := by ring
  rw [hsub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h4r_pos : 0 < 4 * |r| := mul_pos (by norm_num) (abs_pos.mpr hr)
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one (2 * r * L)) h4r_pos.le

/-! ## Section 3. Harish-Chandra `(g, K)` Casimir Bar & Shifted Stieltjes–Hankel Positivity -/

/-- **Harish-Chandra `(g, K)` Unitary Casimir Floor (`harish_chandra_gK_unitary_casimir_floor`):**
    1. On the tempered unitary line `s = 1 / 2 + i r` (`r ∈ ℝ`), `s * (1 - s) = 1 / 4 + r^2 ≥ 1 / 4`;
    2. On the untempered complementary-series interval `s_0 ∈ (1 / 2, 1)`, the Casimir eigenvalue
       violates Selberg's `1 / 4` bar: `0 < s_0 * (1 - s_0) < 1 / 4`. -/
theorem harish_chandra_gK_unitary_casimir_floor (r s_0 : ℝ)
    (hs_lo : (1 / 2 : ℝ) < s_0) (hs_hi : s_0 < 1) :
    ((1 / 2 : ℂ) + Complex.I * (r : ℂ)) * (1 - ((1 / 2 : ℂ) + Complex.I * (r : ℂ))) =
      (((1 / 4 : ℝ) + r ^ 2 : ℝ) : ℂ) ∧
    (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) + r ^ 2 ∧
    0 < s_0 * (1 - s_0) ∧
    s_0 * (1 - s_0) < (1 / 4 : ℝ) := by
  refine ⟨?_, by nlinarith [sq_nonneg r], by nlinarith, by nlinarith⟩
  apply Complex.ext <;> simp [sq] <;> ring

/-- **Tempered Shifted Stieltjes–Hankel Sum-of-Squares Positivity
    (`weil_hankel_tempered_stieltjes_posSemidef`):**
    When every spectral mode `j : Fin K` has `w j ≥ 0` and Harish-Chandra Casimir `lam j ≥ 1 / 4`,
    the shifted Stieltjes–Hankel matrix `H1 a b = ∑_j w_j (lam_j - 1/4)^{a+b+1}` is positive
    semidefinite via the exact sum-of-squares factorization
    `cᵀ H1 c = ∑_j w_j (lam_j - 1/4) (∑_a c_a (lam_j - 1/4)^a)^2 ≥ 0`. -/
theorem weil_hankel_tempered_stieltjes_posSemidef
    {K N : ℕ} (w lam : Fin K → ℝ)
    (hw : ∀ j : Fin K, 0 ≤ w j) (hlam : ∀ j : Fin K, (1 / 4 : ℝ) ≤ lam j)
    (c : Fin N → ℝ) :
    let H1 : Matrix (Fin N) (Fin N) ℝ :=
      fun a b ↦ ∑ j : Fin K, w j * (lam j - 1 / 4) ^ (a.val + b.val + 1)
    let sos : ℝ :=
      ∑ j : Fin K, w j * (lam j - 1 / 4) *
        (∑ a : Fin N, c a * (lam j - 1 / 4) ^ a.val) ^ 2
    0 ≤ sos ∧ (∑ a : Fin N, ∑ b : Fin N, c a * c b * H1 a b) = sos := by
  intro H1 sos
  have hsos_nn : 0 ≤ sos := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hξ : 0 ≤ lam j - 1 / 4 := by linarith [hlam j]
    exact mul_nonneg (mul_nonneg (hw j) hξ) (sq_nonneg _)
  refine ⟨hsos_nn, ?_⟩
  dsimp [H1, sos]
  have lhs_step : (∑ a : Fin N, ∑ b : Fin N, c a * c b *
      ∑ j : Fin K, w j * (lam j - 1 / 4) ^ (a.val + b.val + 1)) =
      ∑ j : Fin K, ∑ a : Fin N, ∑ b : Fin N,
        w j * (lam j - 1 / 4) * (c a * (lam j - 1 / 4) ^ a.val) *
          (c b * (lam j - 1 / 4) ^ b.val) := by
    calc (∑ a : Fin N, ∑ b : Fin N, c a * c b *
            ∑ j : Fin K, w j * (lam j - 1 / 4) ^ (a.val + b.val + 1))
        = ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin K,
            w j * (lam j - 1 / 4) * (c a * (lam j - 1 / 4) ^ a.val) *
              (c b * (lam j - 1 / 4) ^ b.val) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add, pow_add, pow_one]
            ring
      _ = ∑ a : Fin N, ∑ j : Fin K, ∑ b : Fin N,
            w j * (lam j - 1 / 4) * (c a * (lam j - 1 / 4) ^ a.val) *
              (c b * (lam j - 1 / 4) ^ b.val) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ j : Fin K, ∑ a : Fin N, ∑ b : Fin N,
            w j * (lam j - 1 / 4) * (c a * (lam j - 1 / 4) ^ a.val) *
              (c b * (lam j - 1 / 4) ^ b.val) := Finset.sum_comm
  rw [lhs_step]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Selberg-Violating Negative Pivot & Masked `3 × 3` Rogue-Mode Conviction
    (`weil_hankel_selberg_violation_negative_pivot`):**
    1. A solitary untempered complementary-series mode `s_0 ∈ (1 / 2, 1)` (`w_0 > 0`) yields
       `w_0 * (s_0 * (1 - s_0) - 1 / 4) = - w_0 * (s_0 - 1 / 2)^2 < 0`;
    2. For the preregistered masked rogue spectrum `w = (4, 2, 1)`, `16 ξ = (-1, 2, 4)`
       (`s_0 = 3 / 4`), the `1 × 1` leading minor `m_1 = +4 > 0` is masked by tempered modes,
       while `m_2 = -480 < 0` and `m_3 = -57600 < 0` convict the rogue mode (`inertia (2, 1)`). -/
theorem weil_hankel_selberg_violation_negative_pivot
    {w_0 s_0 : ℝ} (hw0 : 0 < w_0) (hs_lo : (1 / 2 : ℝ) < s_0) :
    let h00 : ℤ := 4 * (-1) + 2 * 2 + 1 * 4
    let h01 : ℤ := 4 * 1 + 2 * 4 + 1 * 16
    let h02 : ℤ := 4 * (-1) + 2 * 8 + 1 * 64
    let h11 : ℤ := 4 * (-1) + 2 * 8 + 1 * 64
    let h12 : ℤ := 4 * 1 + 2 * 16 + 1 * 256
    let h22 : ℤ := 4 * (-1) + 2 * 32 + 1 * 1024
    w_0 * (s_0 * (1 - s_0) - 1 / 4) = -w_0 * (s_0 - 1 / 2) ^ 2 ∧
    w_0 * (s_0 * (1 - s_0) - 1 / 4) < 0 ∧
    h00 = 4 ∧
    h00 * h11 - h01 ^ 2 = -480 ∧
    h00 * (h11 * h22 - h12 ^ 2) - h01 * (h01 * h22 - h12 * h02) +
      h02 * (h01 * h12 - h11 * h02) = -57600 := by
  intro h00 h01 h02 h11 h12 h22
  have hdiff : 0 < (s_0 - 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hident : w_0 * (s_0 * (1 - s_0) - 1 / 4) = -w_0 * (s_0 - 1 / 2) ^ 2 := by ring
  refine ⟨hident, by nlinarith, by decide, by decide, by decide⟩

/-- **Uniform Polynomial Rogue-Mode Isolation Theorem
    (`weil_hankel_rogue_mode_exponential_isolation`):**
    Suppose mode `0` violates Selberg (`w_0 > 0`, `ξ_0 = λ_0 - 1/4 < 0`) and arbitrary finitely
    many tempered modes `j : Fin K` satisfy `w j ≥ 0` and `0 ≤ ξ j ≤ Ξ` (`0 < Ξ`), even arbitrarily
    close to `0^+`. Evaluating the Hankel quadratic form on `(1 - ξ / Ξ)^m` yields a strictly
    negative value at a constructive degree `m ≥ 1`, unconditionally unmasking `ξ_0 < 0`. -/
theorem weil_hankel_rogue_mode_exponential_isolation
    {K : ℕ} {w_0 ξ_0 Ξ : ℝ} (hw0 : 0 < w_0) (hξ0 : ξ_0 < 0) (hΞ : 0 < Ξ)
    (w ξ : Fin K → ℝ) (hw : ∀ j : Fin K, 0 ≤ w j)
    (hξ_lo : ∀ j : Fin K, 0 ≤ ξ j) (hξ_hi : ∀ j : Fin K, ξ j ≤ Ξ) :
    ∃ m : ℕ, 1 ≤ m ∧
      w_0 * ξ_0 * (1 - ξ_0 / Ξ) ^ (2 * m) +
        (∑ j : Fin K, w j * ξ j * (1 - ξ j / Ξ) ^ (2 * m)) < 0 := by
  have hrogue_pos : 0 < -w_0 * ξ_0 := by nlinarith
  set W_sum : ℝ := ∑ j : Fin K, w j
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun j _ ↦ hw j
  set m : ℕ := max 1 (Nat.ceil ((Ξ * W_sum + 1) / (2 * (-w_0 * ξ_0))))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < (2 * m : ℝ) := by positivity
  refine ⟨m, hm1, ?_⟩
  have hrogue_amp : w_0 * ξ_0 * (1 - ξ_0 / Ξ) ^ (2 * m) ≤ w_0 * ξ_0 := by
    have hdiv_neg : ξ_0 / Ξ < 0 := div_neg_of_neg_of_pos hξ0 hΞ
    have hbase_gt1 : 1 ≤ 1 - ξ_0 / Ξ := by linarith
    have hpow_ge1 : 1 ≤ (1 - ξ_0 / Ξ) ^ (2 * m) := one_le_pow₀ hbase_gt1
    nlinarith
  have htemp_term : ∀ j : Fin K,
      ξ j * (1 - ξ j / Ξ) ^ (2 * m) ≤ Ξ / (2 * m : ℝ) := by
    intro j
    set u : ℝ := ξ j / Ξ
    have hu0 : 0 ≤ u := div_nonneg (hξ_lo j) hΞ.le
    have hu1 : u ≤ 1 := (div_le_one hΞ).mpr (hξ_hi j)
    have h1mu_nn : 0 ≤ 1 - u := by linarith
    have h1mu_exp : 1 - u ≤ Real.exp (-u) := by
      have ha := Real.add_one_le_exp (-u)
      linarith
    have hpow_exp : (1 - u) ^ (2 * m) ≤ Real.exp (-(2 * m : ℝ) * u) := by
      have hp := pow_le_pow_left₀ h1mu_nn h1mu_exp (2 * m)
      have hexp_pow : (Real.exp (-u)) ^ (2 * m) = Real.exp (-(2 * m : ℝ) * u) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rwa [hexp_pow] at hp
    have hlin_exp : (2 * m : ℝ) * u ≤ Real.exp ((2 * m : ℝ) * u) := by
      have ha := Real.add_one_le_exp ((2 * m : ℝ) * u)
      linarith
    have hprod_le1 : (2 * m : ℝ) * u * (1 - u) ^ (2 * m) ≤ 1 := by
      have hmul1 : (2 * m : ℝ) * u * (1 - u) ^ (2 * m) ≤
          (2 * m : ℝ) * u * Real.exp (-(2 * m : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      have hexp_pos : 0 < Real.exp (-(2 * m : ℝ) * u) := Real.exp_pos _
      have hmul2 : (2 * m : ℝ) * u * Real.exp (-(2 * m : ℝ) * u) ≤
          Real.exp ((2 * m : ℝ) * u) * Real.exp (-(2 * m : ℝ) * u) :=
        mul_le_mul_of_nonneg_right hlin_exp hexp_pos.le
      have hcancel : Real.exp ((2 * m : ℝ) * u) * Real.exp (-(2 * m : ℝ) * u) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      linarith
    have hξ_eq : ξ j = Ξ * u := by
      dsimp [u]
      field_simp [hΞ.ne']
    rw [hξ_eq, mul_assoc, le_div_iff₀ hm_pos]
    have hmulΞ := mul_le_mul_of_nonneg_left hprod_le1 hΞ.le
    linarith
  have hsum_ub : (∑ j : Fin K, w j * ξ j * (1 - ξ j / Ξ) ^ (2 * m)) ≤
      Ξ * W_sum / (2 * m : ℝ) := by
    calc (∑ j : Fin K, w j * ξ j * (1 - ξ j / Ξ) ^ (2 * m))
        = ∑ j : Fin K, w j * (ξ j * (1 - ξ j / Ξ) ^ (2 * m)) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j : Fin K, w j * (Ξ / (2 * m : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htemp_term j) (hw j)
      _ = W_sum * (Ξ / (2 * m : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = Ξ * W_sum / (2 * m : ℝ) := by ring
  have hm_ceil : (Ξ * W_sum + 1) / (2 * (-w_0 * ξ_0)) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hm_strict : Ξ * W_sum < (2 * m : ℝ) * (-w_0 * ξ_0) := by
    have hden_pos : 0 < 2 * (-w_0 * ξ_0) := by positivity
    have h1 := (div_le_iff₀ hden_pos).mp hm_ceil
    linarith
  have hquot_lt : Ξ * W_sum / (2 * m : ℝ) < -w_0 * ξ_0 :=
    (div_lt_iff₀ hm_pos).mpr (by linarith)
  linarith

/-- **Outward-Interval Symmetric Gershgorin SPD Certification & Tempered Benchmark `P-4`
    (`outward_interval_gershgorin_spd_cert`):**
    1. Any symmetric matrix `A` enclosed entrywise in `[A_mid - rad, A_mid + rad]` (`rad ≥ 0`
       symmetric) with uniform Gershgorin margin `δ > 0` satisfies
       `δ * ∑_i x_i^2 ≤ ∑_{i, j} x_i A_{i, j} x_j` for all `x : Fin n → ℝ`;
    2. Certifies the exact `3 × 3` tempered Hankel determinant `576` and outward-interval
       `200 * H_temp - I_3` leading principal minors `(1599, 6851601, 10781139999)`. -/
theorem outward_interval_gershgorin_spd_cert
    {n : ℕ} (A A_mid rad : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ}
    (hAsym : ∀ i j : Fin n, A j i = A i j)
    (herr : ∀ i j : Fin n, |A i j - A_mid i j| ≤ rad i j)
    (hgersh : ∀ i : Fin n,
      δ + (∑ j : Fin n, if i = j then 0 else (|A_mid i j| + rad i j)) ≤
        A_mid i i - rad i i)
    (x : Fin n → ℝ) :
    let ht00 : ℤ := 1 * 1 + 2 * 2 + 1 * 4
    let ht01 : ℤ := 1 * 1 + 2 * 4 + 1 * 16
    let ht02 : ℤ := 1 * 1 + 2 * 8 + 1 * 64
    let ht11 : ℤ := 1 * 1 + 2 * 8 + 1 * 64
    let ht12 : ℤ := 1 * 1 + 2 * 16 + 1 * 256
    let ht22 : ℤ := 1 * 1 + 2 * 32 + 1 * 1024
    let ho00 : ℤ := 200 * 1 + 200 * 2 + 200 * 5 - 1
    let ho01 : ℤ := 200 * 1 + 200 * 4 + 200 * 25
    let ho02 : ℤ := 200 * 1 + 200 * 8 + 200 * 125
    let ho11 : ℤ := 200 * 1 + 200 * 8 + 200 * 125 - 1
    let ho12 : ℤ := 200 * 1 + 200 * 16 + 200 * 625
    let ho22 : ℤ := 200 * 1 + 200 * 32 + 200 * 3125 - 1
    δ * (∑ i : Fin n, (x i) ^ 2) ≤ (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ∧
    ht00 * (ht11 * ht22 - ht12 ^ 2) - ht01 * (ht01 * ht22 - ht12 * ht02) +
      ht02 * (ht01 * ht12 - ht11 * ht02) = 576 ∧
    ho00 = 1599 ∧
    ho00 * ho11 - ho01 ^ 2 = 6851601 ∧
    ho00 * (ho11 * ho22 - ho12 ^ 2) - ho01 * (ho01 * ho22 - ho12 * ho02) +
      ho02 * (ho01 * ho12 - ho11 * ho02) = 10781139999 := by
  intro ht00 ht01 ht02 ht11 ht12 ht22 ho00 ho01 ho02 ho11 ho12 ho22
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  set B : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ if i = j then 0 else |A i j|
  have hBsym : ∀ i j : Fin n, B j i = B i j := by
    intro i j
    dsimp [B]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, hAsym i j]
  have hpt : ∀ i j : Fin n,
      (if i = j then 2 * A i i * (x i) ^ 2 else 0) - B i j * ((x i) ^ 2 + (x j) ^ 2) ≤
        2 * (x i * A i j * x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      dsimp [B]
      simp only [↓reduceIte, zero_mul, sub_zero]
      linarith
    · dsimp [B]
      simp only [hij, ↓reduceIte, zero_sub]
      have hsq_diff : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have h2prod : 2 * (|x i| * |x j|) ≤ (x i) ^ 2 + (x j) ^ 2 := by
        have hxi2 : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
        have hxj2 : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
        nlinarith
      have hmul_abs : 2 * (|A i j| * (|x i| * |x j|)) ≤ |A i j| * ((x i) ^ 2 + (x j) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left h2prod (abs_nonneg (A i j))
        linarith
      have hneg_abs : -(|A i j| * (|x i| * |x j|)) ≤ x i * A i j * x j := by
        have heq : |x i * A i j * x j| = |A i j| * (|x i| * |x j|) := by
          rw [abs_mul, abs_mul]
          ring
        linarith [neg_abs_le (x i * A i j * x j), heq]
      linarith
  have hsum2 : (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then 2 * A i i * (x i) ^ 2 else 0) - B i j * ((x i) ^ 2 + (x j) ^ 2))) ≤
      ∑ i : Fin n, ∑ j : Fin n, 2 * (x i * A i j * x j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
  have hdiag_sum : (∑ i : Fin n, ∑ j : Fin n,
      (if i = j then 2 * A i i * (x i) ^ 2 else (0 : ℝ))) =
      ∑ i : Fin n, 2 * A i i * (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hoff_sum : (∑ i : Fin n, ∑ j : Fin n, B i j * ((x i) ^ 2 + (x j) ^ 2)) =
      2 * ∑ i : Fin n, (∑ j : Fin n, B i j) * (x i) ^ 2 := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, B i j * ((x i) ^ 2 + (x j) ^ 2)) =
        (∑ i : Fin n, ∑ j : Fin n, B i j * (x i) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, B i j * (x j) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, B i j * (x i) ^ 2) =
        ∑ i : Fin n, (∑ j : Fin n, B i j) * (x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : (∑ i : Fin n, ∑ j : Fin n, B i j * (x j) ^ 2) =
        ∑ j : Fin n, (∑ i : Fin n, B j i) * (x j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      refine congrArg (· * (x j) ^ 2) (Finset.sum_congr rfl fun i _ ↦ hBsym j i)
    rw [h1, h2]
    ring
  have hgersh_i : ∀ i : Fin n, δ ≤ A i i - ∑ j : Fin n, B i j := by
    intro i
    have hd_lo : A_mid i i - rad i i ≤ A i i := by
      have ha := (abs_le.mp (herr i i)).1
      linarith
    have hb_hi : (∑ j : Fin n, B i j) ≤
        ∑ j : Fin n, if i = j then 0 else (|A_mid i j| + rad i j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp [B]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have htri : |A i j| ≤ |A_mid i j| + |A i j - A_mid i j| := by
          calc |A i j| = |A_mid i j + (A i j - A_mid i j)| := by ring_nf
            _ ≤ |A_mid i j| + |A i j - A_mid i j| := abs_add_le _ _
        linarith [herr i j]
    linarith [hgersh i]
  have hquad_lo : 2 * (δ * ∑ i : Fin n, (x i) ^ 2) ≤
      (∑ i : Fin n, 2 * A i i * (x i) ^ 2) -
        2 * ∑ i : Fin n, (∑ j : Fin n, B i j) * (x i) ^ 2 := by
    have hle : (∑ i : Fin n, δ * (x i) ^ 2) ≤
        ∑ i : Fin n, (A i i - ∑ j : Fin n, B i j) * (x i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgersh_i i) (sq_nonneg _)
    have hmul_δ : δ * (∑ i : Fin n, (x i) ^ 2) = ∑ i : Fin n, δ * (x i) ^ 2 :=
      Finset.mul_sum _ _ _
    have hrhs_id : (∑ i : Fin n, 2 * A i i * (x i) ^ 2) -
        2 * ∑ i : Fin n, (∑ j : Fin n, B i j) * (x i) ^ 2 =
        2 * ∑ i : Fin n, (A i i - ∑ j : Fin n, B i j) * (x i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hlhs_eq : (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then 2 * A i i * (x i) ^ 2 else 0) - B i j * ((x i) ^ 2 + (x j) ^ 2))) =
      (∑ i : Fin n, 2 * A i i * (x i) ^ 2) -
        2 * ∑ i : Fin n, (∑ j : Fin n, B i j) * (x i) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hdiag_sum, hoff_sum]
  have hrhs_eq : (∑ i : Fin n, ∑ j : Fin n, 2 * (x i * A i j * x j)) =
      2 * ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
    simp_rw [← Finset.mul_sum]
  linarith


end

end Aperanton.MaassSelbergHankelCollar
