/-
  Aperanton/MeasureWeightedWindow.lean — ΔΙΑΠΕΡΑΣΙΣ (`diaperasis`), Pillar II:
    Zero-Sorry Lean 4 Mechanization of:
      1. Exact Kernel Law of Total Covariance & Law of Total Variance on Datum × Fiber Spaces
         (`fibCov_eq_centered`, `total_covariance_kernel_decomposition`,
          `total_variance_kernel_decomposition`, `total_variance_datum_lower_bound`);
      2. `W4` Measure-Weighted Frustrated Covariance Contraction vs Fixed-Datum Obstruction
         (`measure_weighted_frustrated_contraction`, `unfrustrated_aligned_no_contraction`);
      3. Super-Exponential Quadratic Basin Attraction Below `1 / 68` Into Remedy `R_2`
         (`quadratic_doubling_iterated_bound`, `quadratic_basin_reaches_remedy_R2`,
          `above_bar_9_680_reaches_remedy_R2`, `perturbed_quadratic_step_into_R2`).

  Serves: `DOCS/III-DIAPERASIS-THE-CENTRELESS-CROSSOVER-PREREGISTRATION.md`,
          `STDLIB/scripts/diaperasis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ExitROperation
import Aperanton.SparseExcursionOscillation

set_option linter.style.header false
set_option linter.flexible false

/-!
# Measure-Weighted Coarse-Window Total Covariance and Above-Bar Quadratic Basin Attraction

Mechanizes Pillar II of `DOCS/III-DIAPERASIS-THE-CENTRELESS-CROSSOVER-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Finset
open scoped ENNReal

namespace Aperanton

noncomputable section

/-! ## Section 1. Kernel Law of Total Covariance & Law of Total Variance -/

section KernelTotalCovariance

variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U]

/-- Conditional fiber expectation `E[f | η] = ∫_U t(η, u) f(u) dμ(u)` under kernel `t`. -/
def fibExp (μ : Measure U) (t : H → U → ℝ) (f : U → ℝ) (η : H) : ℝ :=
  ∫ u : U, t η u * f u ∂μ

/-- Joint expectation `E_tot[f] = ∫_H E[f | η] dν(η)` weighted by the datum measure `ν`. -/
def totExp (ν : Measure H) (μ : Measure U) (t : H → U → ℝ) (f : U → ℝ) : ℝ :=
  ∫ η : H, fibExp μ t f η ∂ν

/-- Conditional fiber covariance `Cov(f, g | η) = E[f g | η] - E[f | η] E[g | η]`. -/
def fibCov (μ : Measure U) (t : H → U → ℝ) (f g : U → ℝ) (η : H) : ℝ :=
  fibExp μ t (fun u ↦ f u * g u) η - fibExp μ t f η * fibExp μ t g η

/-- Datum-space covariance `Cov_ν(M_f, M_g)` of two datum functions `M_f, M_g : H → ℝ`. -/
def datCov (ν : Measure H) (M_f M_g : H → ℝ) : ℝ :=
  (∫ η : H, M_f η * M_g η ∂ν) - (∫ η : H, M_f η ∂ν) * (∫ η : H, M_g η ∂ν)

/-- Joint measure-weighted covariance `Cov_tot(f, g) = E_tot[f g] - E_tot[f] E_tot[g]`. -/
def totCov (ν : Measure H) (μ : Measure U) (t : H → U → ℝ) (f g : U → ℝ) : ℝ :=
  totExp ν μ t (fun u ↦ f u * g u) - totExp ν μ t f * totExp ν μ t g

omit [MeasurableSpace H] in
/-- **Centered Fiber Covariance Identity (`fibCov_eq_centered`):**
    Under fiber normalization `∫_U t(η, u) dμ(u) = 1`, `fibCov` equals centered integral
    `∫_U t(η, u) (f(u) - E[f|η]) (g(u) - E[g|η]) dμ(u)`. -/
theorem fibCov_eq_centered (μ : Measure U) (t : H → U → ℝ) (f g : U → ℝ) (η : H)
    (ht_norm : ∫ u : U, t η u ∂μ = 1)
    (ht_int : Integrable (t η) μ)
    (hf_int : Integrable (fun u : U ↦ t η u * f u) μ)
    (hg_int : Integrable (fun u : U ↦ t η u * g u) μ)
    (hfg_int : Integrable (fun u : U ↦ t η u * (f u * g u)) μ) :
    (∫ u : U,
        t η u * ((f u - fibExp μ t f η) * (g u - fibExp μ t g η)) ∂μ) =
      fibCov μ t f g η := by
  set mf : ℝ := fibExp μ t f η
  set mg : ℝ := fibExp μ t g η
  have hexp : ∀ u : U,
      t η u * ((f u - mf) * (g u - mg)) =
        (t η u * (f u * g u) - (t η u * f u) * mg) -
          ((t η u * g u) * mf - t η u * (mf * mg)) := by
    intro u
    ring
  simp_rw [hexp]
  have h1 : Integrable (fun u : U ↦ t η u * (f u * g u) - (t η u * f u) * mg) μ :=
    hfg_int.sub (hf_int.mul_const mg)
  have h2 : Integrable (fun u : U ↦ (t η u * g u) * mf - t η u * (mf * mg)) μ :=
    (hg_int.mul_const mf).sub (ht_int.mul_const (mf * mg))
  rw [integral_sub h1 h2, integral_sub hfg_int (hf_int.mul_const mg),
    integral_sub (hg_int.mul_const mf) (ht_int.mul_const (mf * mg)),
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_mul_const, ht_norm]
  unfold fibCov
  change fibExp μ t (fun u ↦ f u * g u) η - mf * mg - (mg * mf - 1 * (mf * mg)) =
    fibExp μ t (fun u ↦ f u * g u) η - mf * mg
  ring

/-- **Exact Kernel Law of Total Covariance (`total_covariance_kernel_decomposition`):**
    `Cov_tot(f, g) = ∫_H Cov(f, g | η) dν(η) + Cov_ν(E[f | ·], E[g | ·])`. -/
theorem total_covariance_kernel_decomposition (ν : Measure H) (μ : Measure U)
    (t : H → U → ℝ) (f g : U → ℝ)
    (hfg_prod : Integrable (fun η : H ↦ fibExp μ t (fun u ↦ f u * g u) η) ν)
    (hfg_dat : Integrable (fun η : H ↦ fibExp μ t f η * fibExp μ t g η) ν) :
    totCov ν μ t f g =
      (∫ η : H, fibCov μ t f g η ∂ν) +
        datCov ν (fibExp μ t f) (fibExp μ t g) := by
  unfold totCov totExp fibCov datCov
  rw [integral_sub hfg_prod hfg_dat]
  ring

/-- **Exact Kernel Law of Total Variance (`total_variance_kernel_decomposition`):**
    `Var_tot(f) = ∫_H Var(f | η) dν(η) + Var_ν(E[f | ·])`. -/
theorem total_variance_kernel_decomposition (ν : Measure H) (μ : Measure U)
    (t : H → U → ℝ) (f : U → ℝ)
    (hff_prod : Integrable (fun η : H ↦ fibExp μ t (fun u ↦ f u * f u) η) ν)
    (hff_dat : Integrable (fun η : H ↦ fibExp μ t f η * fibExp μ t f η) ν) :
    totCov ν μ t f f =
      (∫ η : H, fibCov μ t f f η ∂ν) +
        datCov ν (fibExp μ t f) (fibExp μ t f) :=
  total_covariance_kernel_decomposition ν μ t f f hff_prod hff_dat

/-- **Datum Variance Lower Bound (`total_variance_datum_lower_bound`):**
    When `t ≥ 0` is normalized on every fiber, conditional fiber variance is non-negative,
    so `Var_ν(E[f | ·]) ≤ Var_tot(f)`. -/
theorem total_variance_datum_lower_bound (ν : Measure H) (μ : Measure U)
    (t : H → U → ℝ) (f : U → ℝ)
    (ht_nn : ∀ η u, 0 ≤ t η u)
    (ht_norm : ∀ η : H, ∫ u : U, t η u ∂μ = 1)
    (ht_int : ∀ η : H, Integrable (t η) μ)
    (hf_int : ∀ η : H, Integrable (fun u : U ↦ t η u * f u) μ)
    (hff_int : ∀ η : H, Integrable (fun u : U ↦ t η u * (f u * f u)) μ)
    (hff_prod : Integrable (fun η : H ↦ fibExp μ t (fun u ↦ f u * f u) η) ν)
    (hff_dat : Integrable (fun η : H ↦ fibExp μ t f η * fibExp μ t f η) ν) :
    datCov ν (fibExp μ t f) (fibExp μ t f) ≤ totCov ν μ t f f := by
  rw [total_variance_kernel_decomposition ν μ t f hff_prod hff_dat]
  have hfib_nn : ∀ η : H, 0 ≤ fibCov μ t f f η := by
    intro η
    rw [← fibCov_eq_centered μ t f f η (ht_norm η) (ht_int η)
      (hf_int η) (hf_int η) (hff_int η)]
    refine integral_nonneg fun u ↦ ?_
    exact mul_nonneg (ht_nn η u) (mul_self_nonneg (f u - fibExp μ t f η))
  have hint_nn : 0 ≤ ∫ η : H, fibCov μ t f f η ∂ν :=
    integral_nonneg hfib_nn
  linarith

end KernelTotalCovariance

/-! ## Section 2. `W4` Measure-Weighted Frustrated Contraction vs Fixed-Datum Obstruction -/

section FrustratedContraction

variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U]

/-- **`W4` Measure-Weighted Frustrated Covariance Contraction
    (`measure_weighted_frustrated_contraction`):**
    Even when an atypical aligned datum event `B_align` has worst-case fiber correlation `1`
    (`|Cov(f, g | η)| ≤ V` on `B_align`, defeating fixed-datum supremum bounds), if
    `(ν B_align).toReal ≤ ε_align < 1`, `|Cov(f, g | η)| ≤ ρ_frust V` on `B_alignᶜ`, and
    `|Cov_ν(E[f|·], E[g|·])| ≤ θ_dat V`, then the measure-weighted covariance obeys
    `|Cov_tot(f, g)| ≤ ((1 - ε_align) ρ_frust + ε_align + θ_dat) V`, which is strictly `< V`
    whenever `θ_dat < (1 - ε_align) (1 - ρ_frust)` and `V > 0`. -/
theorem measure_weighted_frustrated_contraction (ν : Measure H) [IsProbabilityMeasure ν]
    (μ : Measure U) (t : H → U → ℝ) (f g : U → ℝ) (B_align : Set H)
    {V ε_align ρ_frust θ_dat : ℝ}
    (hB : MeasurableSet B_align)
    (hV : 0 ≤ V)
    (_hε0 : 0 ≤ ε_align) (_hε1 : ε_align ≤ 1)
    (_hρ0 : 0 ≤ ρ_frust) (hρ1 : ρ_frust ≤ 1)
    (hfg_prod : Integrable (fun η : H ↦ fibExp μ t (fun u ↦ f u * g u) η) ν)
    (hfg_dat : Integrable (fun η : H ↦ fibExp μ t f η * fibExp μ t g η) ν)
    (hmass_align : (ν B_align).toReal ≤ ε_align)
    (hcov_align : ∀ η ∈ B_align, |fibCov μ t f g η| ≤ V)
    (hcov_frust : ∀ η ∈ B_alignᶜ, |fibCov μ t f g η| ≤ ρ_frust * V)
    (hcov_dat : |datCov ν (fibExp μ t f) (fibExp μ t g)| ≤ θ_dat * V) :
    |totCov ν μ t f g| ≤ ((1 - ε_align) * ρ_frust + ε_align + θ_dat) * V ∧
    (0 < V → θ_dat < (1 - ε_align) * (1 - ρ_frust) → |totCov ν μ t f g| < V) := by
  have hfib_int : Integrable (fun η : H ↦ fibCov μ t f g η) ν := hfg_prod.sub hfg_dat
  have habs_int : Integrable (fun η : H ↦ |fibCov μ t f g η|) ν := hfib_int.abs
  have hsplit : (∫ η : H, |fibCov μ t f g η| ∂ν) =
      (∫ η in B_align, |fibCov μ t f g η| ∂ν) +
        (∫ η in B_alignᶜ, |fibCov μ t f g η| ∂ν) :=
    (MeasureTheory.integral_add_compl hB habs_int).symm
  have hb_align : (∫ η in B_align, |fibCov μ t f g η| ∂ν) ≤ (ν B_align).toReal * V := by
    have hle : ∀ᵐ η ∂(ν.restrict B_align), |fibCov μ t f g η| ≤ V :=
      (ae_restrict_iff' hB).mpr (Filter.Eventually.of_forall hcov_align)
    calc (∫ η in B_align, |fibCov μ t f g η| ∂ν)
        ≤ ∫ _η in B_align, V ∂ν :=
          integral_mono_ae habs_int.integrableOn (integrable_const V) hle
      _ = (ν B_align).toReal * V := by
          simp [Measure.real]
  have hb_frust : (∫ η in B_alignᶜ, |fibCov μ t f g η| ∂ν) ≤
      (ν B_alignᶜ).toReal * (ρ_frust * V) := by
    have hle : ∀ᵐ η ∂(ν.restrict B_alignᶜ), |fibCov μ t f g η| ≤ ρ_frust * V :=
      (ae_restrict_iff' hB.compl).mpr (Filter.Eventually.of_forall hcov_frust)
    calc (∫ η in B_alignᶜ, |fibCov μ t f g η| ∂ν)
        ≤ ∫ _η in B_alignᶜ, (ρ_frust * V) ∂ν :=
          integral_mono_ae habs_int.integrableOn (integrable_const (ρ_frust * V)) hle
      _ = (ν B_alignᶜ).toReal * (ρ_frust * V) := by
          simp [Measure.real]
  have hprob_compl : (ν B_align).toReal + (ν B_alignᶜ).toReal = 1 := by
    have hsum_enn : ν B_align + ν B_alignᶜ = 1 := by
      rw [measure_add_measure_compl hB, measure_univ]
    have hne1 : ν B_align ≠ ⊤ := measure_ne_top ν B_align
    have hne2 : ν B_alignᶜ ≠ ⊤ := measure_ne_top ν B_alignᶜ
    rw [← ENNReal.toReal_add hne1 hne2, hsum_enn, ENNReal.toReal_one]
  set p : ℝ := (ν B_align).toReal
  have hcompl_eq : (ν B_alignᶜ).toReal = 1 - p := by linarith
  have hmono_p : p * V + (1 - p) * (ρ_frust * V) ≤
      ((1 - ε_align) * ρ_frust + ε_align) * V := by
    have hdiff : ((1 - ε_align) * ρ_frust + ε_align) * V -
        (p * V + (1 - p) * (ρ_frust * V)) = (ε_align - p) * (1 - ρ_frust) * V := by
      ring
    have hnn : 0 ≤ (ε_align - p) * (1 - ρ_frust) * V :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hV
    linarith
  have hfib_abs : |∫ η : H, fibCov μ t f g η ∂ν| ≤
      ((1 - ε_align) * ρ_frust + ε_align) * V := by
    calc |∫ η : H, fibCov μ t f g η ∂ν|
        ≤ ∫ η : H, |fibCov μ t f g η| ∂ν := abs_integral_le_integral_abs
      _ = (∫ η in B_align, |fibCov μ t f g η| ∂ν) +
            (∫ η in B_alignᶜ, |fibCov μ t f g η| ∂ν) := hsplit
      _ ≤ p * V + (1 - p) * (ρ_frust * V) := by
            rw [← hcompl_eq]
            exact add_le_add hb_align hb_frust
      _ ≤ ((1 - ε_align) * ρ_frust + ε_align) * V := hmono_p
  have hmain : |totCov ν μ t f g| ≤ ((1 - ε_align) * ρ_frust + ε_align + θ_dat) * V := by
    rw [total_covariance_kernel_decomposition ν μ t f g hfg_prod hfg_dat]
    calc |(∫ η : H, fibCov μ t f g η ∂ν) + datCov ν (fibExp μ t f) (fibExp μ t g)|
        ≤ |∫ η : H, fibCov μ t f g η ∂ν| + |datCov ν (fibExp μ t f) (fibExp μ t g)| :=
          abs_add_le _ _
      _ ≤ ((1 - ε_align) * ρ_frust + ε_align) * V + θ_dat * V :=
          add_le_add hfib_abs hcov_dat
      _ = ((1 - ε_align) * ρ_frust + ε_align + θ_dat) * V := by ring
  refine ⟨hmain, fun hV_pos hθ_lt ↦ ?_⟩
  have hcoef_lt1 : (1 - ε_align) * ρ_frust + ε_align + θ_dat < 1 := by linarith
  have hstrict : ((1 - ε_align) * ρ_frust + ε_align + θ_dat) * V < 1 * V :=
    mul_lt_mul_of_pos_right hcoef_lt1 hV_pos
  linarith

/-- **Unfrustrated Aligned Non-Contraction (`unfrustrated_aligned_no_contraction`):**
    When datum mass is concentrated on an aligned sector (`ν = dirac η₀`),
    `totCov` equals `fibCov μ t f g η₀` identically with zero contraction. -/
theorem unfrustrated_aligned_no_contraction [MeasurableSingletonClass H]
    (η₀ : H) (μ : Measure U) (t : H → U → ℝ) (f g : U → ℝ) :
    totCov (Measure.dirac η₀) μ t f g = fibCov μ t f g η₀ := by
  unfold totCov totExp fibCov
  rw [integral_dirac, integral_dirac, integral_dirac]

end FrustratedContraction

/-! ## Section 3. Super-Exponential Quadratic Basin Below `1 / 68` Into Remedy `R_2` -/

/-- **Iterated Quadratic Doubling Bound (`quadratic_doubling_iterated_bound`):**
    Under `A_{r+1} ≤ 68 A_r^2` (`A_r ≥ 0`), `68 A_r ≤ (68 A_0)^{2^r}` for all `r : ℕ`. -/
theorem quadratic_doubling_iterated_bound (A : ℕ → ℝ)
    (hA_nn : ∀ r : ℕ, 0 ≤ A r)
    (hdbl : ∀ r : ℕ, A (r + 1) ≤ 68 * (A r) ^ 2) :
    ∀ r : ℕ, 68 * A r ≤ (68 * A 0) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have h1 : 68 * A (r + 1) ≤ (68 * A r) ^ 2 := by
      have hs := hdbl r
      nlinarith
    have h2 : (68 * A r) ^ 2 ≤ ((68 * A 0) ^ (2 ^ r)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (hA_nn r)) ih 2
    have h3 : ((68 * A 0) ^ (2 ^ r)) ^ 2 = (68 * A 0) ^ (2 ^ (r + 1)) := by
      rw [← pow_mul, pow_succ]
    exact le_trans h1 (h3 ▸ h2)

/-- **Full Quadratic Basin Attraction Into Remedy `R_2` (`quadratic_basin_reaches_remedy_R2`):**
    EVERY base crossover swap defect `A_0 < 1 / 68` (including values strictly above `1 / 80`!)
    reaches `A_{r_*} ≤ 4913 / 640000` (entering Two-Doubling Remedy `R_2` room
    `3087 / 640000`) in finitely many doublings. -/
theorem quadratic_basin_reaches_remedy_R2 (A : ℕ → ℝ)
    (hA_nn : ∀ r : ℕ, 0 ≤ A r)
    (hA0_lt : A 0 < (1 : ℝ) / 68)
    (hdbl : ∀ r : ℕ, A (r + 1) ≤ 68 * (A r) ^ 2) :
    ∃ r_star : ℕ, A r_star ≤ (4913 : ℝ) / 640000 := by
  by_cases hA0_pos : 0 < A 0
  · set q : ℝ := 68 * A 0
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith
    have htend : Tendsto (fun r : ℕ ↦ q ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
    have htarget_pos : (0 : ℝ) < 68 * ((4913 : ℝ) / 640000) := by norm_num
    obtain ⟨r_star, hr_star⟩ :=
      ((tendsto_order.mp htend).2 _ htarget_pos).exists
    refine ⟨r_star, ?_⟩
    have hit := quadratic_doubling_iterated_bound A hA_nn hdbl r_star
    have hr_le_pow : r_star ≤ 2 ^ r_star :=
      Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
    have hpow_le : q ^ (2 ^ r_star) ≤ q ^ r_star :=
      pow_le_pow_of_le_one hq_nn hq_lt1.le hr_le_pow
    have h68_le : 68 * A r_star ≤ 68 * ((4913 : ℝ) / 640000) :=
      le_trans hit (le_trans hpow_le hr_star.le)
    linarith
  · have hA0_zero : A 0 = 0 := le_antisymm (not_lt.mp hA0_pos) (hA_nn 0)
    exact ⟨0, by linarith⟩

/-- **Exact Above-Bar Trajectory Certificate (`above_bar_9_680_reaches_remedy_R2`):**
    Starting at `A_0 = 9 / 680` (strictly ABOVE `1 / 80`), `r_* = 3` doublings drive `A_3`
    strictly inside `4913 / 640000` with remaining decimation room `> 3087 / 640000 = R_2`. -/
theorem above_bar_9_680_reaches_remedy_R2 (A : ℕ → ℝ)
    (hA_nn : ∀ r : ℕ, 0 ≤ A r)
    (hA0 : A 0 ≤ (9 : ℝ) / 680)
    (hdbl : ∀ r : ℕ, A (r + 1) ≤ 68 * (A r) ^ 2) :
    ((1 : ℝ) / 80 < (9 : ℝ) / 680) ∧
    A 1 ≤ (81 : ℝ) / 6800 ∧
    A 2 ≤ (6561 : ℝ) / 680000 ∧
    A 3 ≤ (43046721 : ℝ) / 6800000000 ∧
    A 3 ≤ (4913 : ℝ) / 640000 ∧
    ((3087 : ℝ) / 640000 < (1 : ℝ) / 80 - (43046721 : ℝ) / 6800000000) := by
  have h1 : A 1 ≤ (81 : ℝ) / 6800 := by
    have hs := hdbl 0
    have hsq : (A 0) ^ 2 ≤ ((9 : ℝ) / 680) ^ 2 :=
      pow_le_pow_left₀ (hA_nn 0) hA0 2
    linarith
  have h2 : A 2 ≤ (6561 : ℝ) / 680000 := by
    have hs := hdbl 1
    have hsq : (A 1) ^ 2 ≤ ((81 : ℝ) / 6800) ^ 2 :=
      pow_le_pow_left₀ (hA_nn 1) h1 2
    linarith
  have h3 : A 3 ≤ (43046721 : ℝ) / 6800000000 := by
    have hs := hdbl 2
    have hsq : (A 2) ^ 2 ≤ ((6561 : ℝ) / 680000) ^ 2 :=
      pow_le_pow_left₀ (hA_nn 2) h2 2
    linarith
  refine ⟨by norm_num, h1, h2, h3, by linarith, by norm_num⟩

/-- **Perturbed Finite-Window Quadratic Attraction (`perturbed_quadratic_step_into_R2`):**
    Under perturbed doubling `A_{r+1} ≤ 68 A_r^2 + δ_win` with `δ_win ≤ 1 / 10000`
    and `A_0 ≤ 1 / 80`, three steps give `A_3 ≤ 69 / 10000 ≤ 4913 / 640000`. -/
theorem perturbed_quadratic_step_into_R2 (A : ℕ → ℝ) {δ_win : ℝ}
    (hA_nn : ∀ r : ℕ, 0 ≤ A r)
    (hA0 : A 0 ≤ (1 : ℝ) / 80)
    (hδ : δ_win ≤ (1 : ℝ) / 10000)
    (hdbl : ∀ r : ℕ, A (r + 1) ≤ 68 * (A r) ^ 2 + δ_win) :
    A 3 ≤ (4913 : ℝ) / 640000 := by
  have h1 : A 1 ≤ (93 : ℝ) / 8000 := by
    have hs := hdbl 0
    have hsq : (A 0) ^ 2 ≤ ((1 : ℝ) / 80) ^ 2 :=
      pow_le_pow_left₀ (hA_nn 0) hA0 2
    linarith
  have h2 : A 2 ≤ (1 : ℝ) / 100 := by
    have hs := hdbl 1
    have hsq : (A 1) ^ 2 ≤ ((93 : ℝ) / 8000) ^ 2 :=
      pow_le_pow_left₀ (hA_nn 1) h1 2
    linarith
  have h3 : A 3 ≤ (69 : ℝ) / 10000 := by
    have hs := hdbl 2
    have hsq : (A 2) ^ 2 ≤ ((1 : ℝ) / 100) ^ 2 :=
      pow_le_pow_left₀ (hA_nn 2) h2 2
    linarith
  linarith

#print axioms fibCov_eq_centered
#print axioms total_covariance_kernel_decomposition
#print axioms total_variance_kernel_decomposition
#print axioms total_variance_datum_lower_bound
#print axioms measure_weighted_frustrated_contraction
#print axioms unfrustrated_aligned_no_contraction
#print axioms quadratic_doubling_iterated_bound
#print axioms quadratic_basin_reaches_remedy_R2
#print axioms above_bar_9_680_reaches_remedy_R2
#print axioms perturbed_quadratic_step_into_R2

end

end Aperanton
