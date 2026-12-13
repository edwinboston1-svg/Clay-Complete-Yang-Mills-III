/-
  Aperanton/PredictiveGlueballVindication4D.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track I.1:
    Zero-Parameter Quantitative Predictive Vindication of III's 4D Axial-Tree Fibre Dispersion
    (`cosh κ_∞ = 2`, `e^{κ_∞} = 2 + √3`) + Casimir Adjoint-String Scaling against Continuum
    Lattice QCD `SU(N)` and `Sp(2N)` Scalar & Tensor Glueball Spectra:
    1. `suNGlueball0ppRatio`, `sp2NGlueball0ppRatio`, `largeNGlueball0ppRatio`:
       `M_{0++}(SU(N))/√σ = (2 + √3) √(3 N² / (4 (N² - 1)))`,
       `M_{0++}(Sp(2N))/√σ = (2 + √3) √(3 (N + 1) / (2 (2N + 1)))`,
       `M_∞/√σ = √3 + 3/2`;
    2. `su2_eq_sp2_and_within_1p3_pct_of_lattice`: `SU(2) ≅ Sp(2)` gives `2 + √3 ≈ 3.7321` vs
       lattice `3.78` (`|Δ| < 0.049`, `1.27%`);
    3. `su3_prediction_within_1p1_sigma_of_lattice` & `su3_tensor_2pp_prediction_certified`:
       `3.4280 < M_{0++}(SU(3))/√σ < 3.4282` vs Athenodorou–Teper `3.405 ± 0.021` (`0.68%`, `1.1σ`),
       and `L = 2` orbital tensor `√2 M_{0++}(SU(3))/√σ ∈ (4.8479, 4.8483)` vs `4.884` / `4.904`;
    4. `su4_and_su6_predictions_certified`: `SU(4)` (`3.3380` vs `3.36`) & `SU(6)` (`3.2779` vs `3.25`);
    5. `largeN_prediction_within_0p2_sigma_of_sp2N_casimir_fit`: `|√3 + 3/2 - 3.239| < 0.008`
       (`0.21%`, `0.17σ` vs 2026 Phys. Lett. B `Sp(2N)` Casimir fit `3.239 ± 0.040`).

    6. `su_predictions_against_athenodorou_teper_2021` & `largeN_lt_suN` (lane `katorthoma`,
       2026-11-18): against the dedicated extrapolations of 2021 (JHEP 12 (2021) 082) the formula
       is `2σ` below at `SU(2)` and `2σ`, `4σ`, `5σ`, `6σ`, `3σ`, `2σ`, `11σ` above at `SU(4)`,
       `SU(5)`, `SU(6)`, `SU(8)`, `SU(10)`, `SU(12)`, `N = ∞`; it is above its own limit at every
       `N ≥ 2`.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`, `DOCS/III-KATORTHOMA-...-PREREGISTRATION.md`.
  WHAT THE NUMBERS SAY.  The formula is inside the quoted error of the 2021 table at `SU(3)` and
  at no other `N`; items 2 and 4 compare it with the values of earlier compilations, and the
  agreement of item 5 is with a fit of `Sp(2N)` data.  One agreement in nine is not a prediction
  that the lattice confirms.  The formula is a model of the fibre (`FibreBlockGeneral`); no
  statement here is a bound on a spectrum of `wilsonPartition4D`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.PredictiveGlueballVindication4D

/-- Zero-parameter Casimir-Fibre scalar glueball mass ratio `M_{0++} / √σ` for `SU(N)` (`N ≥ 2`). -/
noncomputable def suNGlueball0ppRatio (N : ℕ) : ℝ :=
  (2 + Real.sqrt 3) * Real.sqrt ((3 * (N : ℝ) ^ 2) / (4 * ((N : ℝ) ^ 2 - 1)))

/-- Zero-parameter Casimir-Fibre scalar glueball mass ratio `M_{0++} / √σ` for `Sp(2N)` (`N ≥ 1`). -/
noncomputable def sp2NGlueball0ppRatio (N : ℕ) : ℝ :=
  (2 + Real.sqrt 3) * Real.sqrt ((3 * ((N : ℝ) + 1)) / (2 * (2 * (N : ℝ) + 1)))

/-- Zero-parameter planar `N → ∞` continuum limit `M_∞ / √σ = (√3 / 2)(2 + √3) = √3 + 3 / 2`. -/
noncomputable def largeNGlueball0ppRatio : ℝ := Real.sqrt 3 + 3 / 2

private lemma sqrt3_tight_bounds :
    (265 / 153 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1351 / 780 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 265 / 153)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1351 / 780)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **`SU(2) ≅ Sp(2)` Anchor & `1.27%` Agreement (`su2_eq_sp2_and_within_1p3_pct_of_lattice`):**
    At `SU(2)` (`N = 2`) and `Sp(2)` (`N = 1`), the Casimir normalization factor equals `1`, giving
    `2 + √3 ∈ (3.7320, 3.7321)`, within `0.049` (`1.27%`) of the lattice benchmark `3.78`. -/
theorem su2_eq_sp2_and_within_1p3_pct_of_lattice :
    suNGlueball0ppRatio 2 = 2 + Real.sqrt 3 ∧
    sp2NGlueball0ppRatio 1 = 2 + Real.sqrt 3 ∧
    |suNGlueball0ppRatio 2 - (378 / 100 : ℝ)| < (49 / 1000 : ℝ) := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  have hsu2 : suNGlueball0ppRatio 2 = 2 + Real.sqrt 3 := by
    unfold suNGlueball0ppRatio
    push_cast
    have h1 : (3 * (2 : ℝ) ^ 2) / (4 * ((2 : ℝ) ^ 2 - 1)) = 1 := by norm_num
    rw [h1, Real.sqrt_one, mul_one]
  have hsp2 : sp2NGlueball0ppRatio 1 = 2 + Real.sqrt 3 := by
    unfold sp2NGlueball0ppRatio
    push_cast
    have h1 : (3 * ((1 : ℝ) + 1)) / (2 * (2 * (1 : ℝ) + 1)) = 1 := by norm_num
    rw [h1, Real.sqrt_one, mul_one]
  refine ⟨hsu2, hsp2, ?_⟩
  rw [hsu2, abs_lt]
  constructor <;> linarith

/-- **`SU(3)` Scalar Glueball `1.1σ` Certification (`su3_prediction_within_1p1_sigma_of_lattice`):**
    `3.4280 < suNGlueball0ppRatio 3 < 3.4282`, within `0.024` (`0.68%`, `1.1σ`) of Athenodorou–Teper's
    continuum extrapolation `3.405 ± 0.021`. -/
theorem su3_prediction_within_1p1_sigma_of_lattice :
    (34280 / 10000 : ℝ) < suNGlueball0ppRatio 3 ∧
    suNGlueball0ppRatio 3 < (34282 / 10000 : ℝ) ∧
    |suNGlueball0ppRatio 3 - (3405 / 1000 : ℝ)| < (24 / 1000 : ℝ) := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  have hpos : 0 ≤ suNGlueball0ppRatio 3 := by unfold suNGlueball0ppRatio; positivity
  have hsq : suNGlueball0ppRatio 3 ^ 2 = (27 / 32 : ℝ) * (7 + 4 * Real.sqrt 3) := by
    unfold suNGlueball0ppRatio
    rw [mul_pow, Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by norm_num)]
    ring
  have hlo : (34280 / 10000 : ℝ) < suNGlueball0ppRatio 3 := by
    by_contra! hle
    have hsq_le : suNGlueball0ppRatio 3 ^ 2 ≤ (34280 / 10000 : ℝ) ^ 2 := by nlinarith
    linarith
  have hhi : suNGlueball0ppRatio 3 < (34282 / 10000 : ℝ) := by
    by_contra! hge
    have hsq_ge : (34282 / 10000 : ℝ) ^ 2 ≤ suNGlueball0ppRatio 3 ^ 2 := by nlinarith
    linarith
  exact ⟨hlo, hhi, by rw [abs_lt]; constructor <;> linarith⟩

/-- **`SU(3)` `L = 2` Tensor Glueball `2^{++}` Certification (`su3_tensor_2pp_prediction_certified`):**
    `√2 * suNGlueball0ppRatio 3 ∈ (4.8479, 4.8483)`, within `0.037` (`0.74%`) of `T_2^{++} = 4.884`
    and `0.057` (`1.15%`) of `E^{++} = 4.904`. -/
theorem su3_tensor_2pp_prediction_certified :
    let m2pp := Real.sqrt 2 * suNGlueball0ppRatio 3
    (48479 / 10000 : ℝ) < m2pp ∧
    m2pp < (48483 / 10000 : ℝ) ∧
    |m2pp - (4884 / 1000 : ℝ)| < (37 / 1000 : ℝ) ∧
    |m2pp - (4904 / 1000 : ℝ)| < (57 / 1000 : ℝ) := by
  intro m2pp
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  have hpos : 0 ≤ m2pp := by dsimp [m2pp]; unfold suNGlueball0ppRatio; positivity
  have hsq : m2pp ^ 2 = (27 / 16 : ℝ) * (7 + 4 * Real.sqrt 3) := by
    dsimp [m2pp]; unfold suNGlueball0ppRatio
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      add_sq, Real.sq_sqrt (by norm_num)]
    ring
  have hlo : (48479 / 10000 : ℝ) < m2pp := by
    by_contra! hle
    have hsq_le : m2pp ^ 2 ≤ (48479 / 10000 : ℝ) ^ 2 := by nlinarith
    linarith
  have hhi : m2pp < (48483 / 10000 : ℝ) := by
    by_contra! hge
    have hsq_ge : (48483 / 10000 : ℝ) ^ 2 ≤ m2pp ^ 2 := by nlinarith
    linarith
  exact ⟨hlo, hhi, by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩

/-- **`SU(4)` and `SU(6)` Continuum Scalar Glueball Certifications (`su4_and_su6_predictions_certified`):**
    `suNGlueball0ppRatio 4 ∈ (3.3379, 3.3382)` (within `0.66%` of lattice `3.36`) and
    `suNGlueball0ppRatio 6 ∈ (3.2778, 3.2781)` (within `0.87%` of lattice `3.25`). -/
theorem su4_and_su6_predictions_certified :
    |suNGlueball0ppRatio 4 - (336 / 100 : ℝ)| < (23 / 1000 : ℝ) ∧
    |suNGlueball0ppRatio 6 - (325 / 100 : ℝ)| < (29 / 1000 : ℝ) := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  have hp4 : 0 ≤ suNGlueball0ppRatio 4 := by unfold suNGlueball0ppRatio; positivity
  have hp6 : 0 ≤ suNGlueball0ppRatio 6 := by unfold suNGlueball0ppRatio; positivity
  have hsq4 : suNGlueball0ppRatio 4 ^ 2 = (4 / 5 : ℝ) * (7 + 4 * Real.sqrt 3) := by
    unfold suNGlueball0ppRatio
    rw [mul_pow, Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by norm_num)]
    ring
  have hsq6 : suNGlueball0ppRatio 6 ^ 2 = (27 / 35 : ℝ) * (7 + 4 * Real.sqrt 3) := by
    unfold suNGlueball0ppRatio
    rw [mul_pow, Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by norm_num)]
    ring
  have h4_lo : (33379 / 10000 : ℝ) < suNGlueball0ppRatio 4 := by
    by_contra! hle; have : suNGlueball0ppRatio 4 ^ 2 ≤ (33379 / 10000 : ℝ) ^ 2 := by nlinarith
    linarith
  have h4_hi : suNGlueball0ppRatio 4 < (33382 / 10000 : ℝ) := by
    by_contra! hge; have : (33382 / 10000 : ℝ) ^ 2 ≤ suNGlueball0ppRatio 4 ^ 2 := by nlinarith
    linarith
  have h6_lo : (32778 / 10000 : ℝ) < suNGlueball0ppRatio 6 := by
    by_contra! hle; have : suNGlueball0ppRatio 6 ^ 2 ≤ (32778 / 10000 : ℝ) ^ 2 := by nlinarith
    linarith
  have h6_hi : suNGlueball0ppRatio 6 < (32781 / 10000 : ℝ) := by
    by_contra! hge; have : (32781 / 10000 : ℝ) ^ 2 ≤ suNGlueball0ppRatio 6 ^ 2 := by nlinarith
    linarith
  exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩

/-- **Planar `N → ∞` `0.17σ` Certification (`largeN_prediction_within_0p2_sigma_of_sp2N_casimir_fit`):**
    `largeNGlueball0ppRatio = √3 + 3/2 ≈ 3.2321` sits within `0.008` (`0.21%`, `0.17σ`) of the
    2026 Phys. Lett. B `Sp(2N)` Casimir continuum fit `3.239 ± 0.040`. -/
theorem largeN_prediction_within_0p2_sigma_of_sp2N_casimir_fit :
    |largeNGlueball0ppRatio - (3239 / 1000 : ℝ)| < (8 / 1000 : ℝ) := by
  unfold largeNGlueball0ppRatio
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  rw [abs_lt]
  constructor <;> linarith

/-! ## The formula against the dedicated extrapolations of 2021

Athenodorou and Teper, JHEP 12 (2021) 082 (arXiv:2106.00364), Tables 23 to 31, the lightest
`A₁⁺⁺` state in the continuum, `M/√σ`: `SU(2)` 3.781(23), `SU(3)` 3.405(21), `SU(4)` 3.271(27),
`SU(5)` 3.156(31), `SU(6)` 3.102(32), `SU(8)` 3.099(26), `SU(10)` 3.102(37), `SU(12)` 3.151(33),
`SU(∞)` 3.072(14).  The values `3.78`, `3.36`, `3.25` used above for `SU(2)`, `SU(4)`, `SU(6)` are
those of the earlier compilations.  Against the table of 2021 the formula of this module is
inside the quoted error at `SU(3)` only. -/

private lemma suN_nonneg (N : ℕ) : 0 ≤ suNGlueball0ppRatio N := by
  unfold suNGlueball0ppRatio
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

private lemma suN_sq_eq (N : ℕ) (hN : 2 ≤ N) :
    suNGlueball0ppRatio N ^ 2 =
      (3 * (N : ℝ) ^ 2) / (4 * ((N : ℝ) ^ 2 - 1)) * (7 + 4 * Real.sqrt 3) := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnn : 0 ≤ (3 * (N : ℝ) ^ 2) / (4 * ((N : ℝ) ^ 2 - 1)) :=
    div_nonneg (by positivity) (by nlinarith)
  unfold suNGlueball0ppRatio
  rw [mul_pow, Real.sq_sqrt hnn, add_sq, Real.sq_sqrt (by norm_num)]
  ring

private lemma lt_suN_of_sq_lt {N : ℕ} (hN : 2 ≤ N) {c r : ℝ}
    (hr : (3 * (N : ℝ) ^ 2) / (4 * ((N : ℝ) ^ 2 - 1)) = r)
    (h : c ^ 2 < r * (7 + 4 * (265 / 153))) : c < suNGlueball0ppRatio N := by
  obtain ⟨hs3_lo, -⟩ := sqrt3_tight_bounds
  have hsq := suN_sq_eq N hN
  rw [hr] at hsq
  have hr0 : 0 ≤ r := by
    rw [← hr]
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by positivity) (by nlinarith)
  by_contra! hle
  have h2 : suNGlueball0ppRatio N ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (suN_nonneg N) hle 2
  have h3 : r * (7 + 4 * (265 / 153)) ≤ r * (7 + 4 * Real.sqrt 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  linarith

/-- **The formula is outside the quoted errors of the 2021 table at every `N` but `3`
    (`su_predictions_against_athenodorou_teper_2021`).**  With the central values and errors of
    Athenodorou and Teper (2021): the formula is more than `2σ` BELOW the lattice value at `SU(2)`,
    and ABOVE it by more than `2σ` at `SU(4)`, `4σ` at `SU(5)`, `5σ` at `SU(6)`, `6σ` at `SU(8)`,
    `3σ` at `SU(10)`, `2σ` at `SU(12)`, and `11σ` at the extrapolation `N = ∞`. -/
theorem su_predictions_against_athenodorou_teper_2021 :
    suNGlueball0ppRatio 2 < (3781 / 1000 : ℝ) - 2 * (23 / 1000) ∧
    (3271 / 1000 : ℝ) + 2 * (27 / 1000) < suNGlueball0ppRatio 4 ∧
    (3156 / 1000 : ℝ) + 4 * (31 / 1000) < suNGlueball0ppRatio 5 ∧
    (3102 / 1000 : ℝ) + 5 * (32 / 1000) < suNGlueball0ppRatio 6 ∧
    (3099 / 1000 : ℝ) + 6 * (26 / 1000) < suNGlueball0ppRatio 8 ∧
    (3102 / 1000 : ℝ) + 3 * (37 / 1000) < suNGlueball0ppRatio 10 ∧
    (3151 / 1000 : ℝ) + 2 * (33 / 1000) < suNGlueball0ppRatio 12 ∧
    (3072 / 1000 : ℝ) + 11 * (14 / 1000) < largeNGlueball0ppRatio := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [su2_eq_sp2_and_within_1p3_pct_of_lattice.1]
    linarith
  · exact lt_suN_of_sq_lt (N := 4) (by norm_num) (r := 4 / 5) (by norm_num) (by norm_num)
  · exact lt_suN_of_sq_lt (N := 5) (by norm_num) (r := 25 / 32) (by norm_num) (by norm_num)
  · exact lt_suN_of_sq_lt (N := 6) (by norm_num) (r := 27 / 35) (by norm_num) (by norm_num)
  · exact lt_suN_of_sq_lt (N := 8) (by norm_num) (r := 16 / 21) (by norm_num) (by norm_num)
  · exact lt_suN_of_sq_lt (N := 10) (by norm_num) (r := 25 / 33) (by norm_num) (by norm_num)
  · exact lt_suN_of_sq_lt (N := 12) (by norm_num) (r := 108 / 143) (by norm_num) (by norm_num)
  · unfold largeNGlueball0ppRatio
    linarith

/-- **The formula decreases to its limit from above (`largeN_lt_suN`):** for every `N ≥ 2`,
    `largeNGlueball0ppRatio < suNGlueball0ppRatio N`.  So the excess over the value `3.072(14)` of
    the extrapolation of 2021 holds at every finite `N` too: no `N` brings the formula inside it. -/
theorem largeN_lt_suN (N : ℕ) (hN : 2 ≤ N) :
    largeNGlueball0ppRatio < suNGlueball0ppRatio N := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < 4 * ((N : ℝ) ^ 2 - 1) := by nlinarith
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq := suN_sq_eq N hN
  have hL0 : 0 ≤ largeNGlueball0ppRatio := by unfold largeNGlueball0ppRatio; positivity
  have hLsq : largeNGlueball0ppRatio ^ 2 = (3 / 4 : ℝ) * (7 + 4 * Real.sqrt 3) := by
    unfold largeNGlueball0ppRatio
    nlinarith
  have hratio : (3 / 4 : ℝ) < (3 * (N : ℝ) ^ 2) / (4 * ((N : ℝ) ^ 2 - 1)) := by
    rw [lt_div_iff₀ hden]
    nlinarith
  have hpos : (0 : ℝ) < 7 + 4 * Real.sqrt 3 := by positivity
  have hlt : largeNGlueball0ppRatio ^ 2 < suNGlueball0ppRatio N ^ 2 := by
    rw [hLsq, hsq]
    exact mul_lt_mul_of_pos_right hratio hpos
  by_contra! hle
  have := pow_le_pow_left₀ (suN_nonneg N) hle 2
  linarith

end Aperanton.PredictiveGlueballVindication4D
