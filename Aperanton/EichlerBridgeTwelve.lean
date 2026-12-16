/-
  Aperanton/EichlerBridgeTwelve.lean

  THE ANALYTIC BRIDGE AT WEIGHT 12 (NODE N4 OF POPA–ZAGIER): POSITIVITY OF `Δ(it)`, NON-VANISHING OF `L(Δ, σ)`,
  THE `q`-SERIES EICHLER INTEGRAL OF `Δ`, BOL'S IDENTITY AT EVERY ORDER, AND THE PERIOD POLYNOMIAL EXPANSION AT `i∞`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 21.2, items EB1 to EB4, staked at 190584fb7c before this file existed.  Seat agy-r2, 2026-11-16.

  WHAT THIS FILE PROVES.
    EB1  `delta_imag_eq_ofReal`, `deltaReal_pos`, `deltaReal_lower_on_Icc`: `Δ(it) = deltaReal t > 0` for `t > 0`;
         `lambdaDelta_real_im_zero_and_re_pos`: for all `σ : ℝ`, `(LambdaDelta σ).im = 0` and `0 < (LambdaDelta σ).re`;
         `LDelta_real_ne_zero`, `LDelta_nine_ten_eleven_ne_zero`, `LDelta_gt_seven_im_zero`: for `σ > 0`, `LDelta σ ≠ 0`,
         and for `σ > 7`, `(LDelta σ).im = 0`.
    EB2  `eichlerG`: the `q`-series `∑_{n ≥ 1} tau n · n⁻¹¹ · exp(2πi n z)` on `{Im z > 0}`; `eichlerG_differentiableOn`,
         `eichlerG_periodic`, `deriv11_eichlerG : deriv^[11] eichlerG z = (2πi)¹¹ · Δ(z)`, and `eichlerG_hecke_inf`:
         `eichlerG (p z) + p¹⁰ ∑_{b < p} eichlerG ((z + b) / p) = tau p * eichlerG z` at every prime `p`.
    EB3  `bol_identity_uhp` at every `m : ℕ`; `deriv11_eichlerPeriod_delta`: `deriv^[11] (eichlerPeriod10 eichlerG) = 0`
         on `{Im z > 0}`; `exists_unique_pVec`: `eichlerPeriod10 eichlerG z = ∑_{j=0}^{10} pVec j · z^{10 - j}` on `{Im z > 0}`,
         with `pVec` satisfying both period relations on `{Im z > 0}`.
    EB4  `pVec_top_three` & `pVec_basis_expansion`: via `|e⁻ˣ - (1 - x + x²/2)| ≤ x³/6` and `tau_summable` at `s = 8 > 7`,
         `pVec = -LDelta 11 • e0C + (2 * π² * LDelta 9) • e1C + ((π * I / 2) * LDelta 10) • e2C`, and the coordinate
         matrix of `(e0C, pVec, conjPVec)` against `(e0C, e1C, e2C)` has determinant `-2 * π³ * I * LDelta 9 * LDelta 10 ≠ 0`.

  Textbook mathematics (Bol 1949, Eichler 1957, Shimura 1959, Manin 1973, Zagier 1991), W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.DeltaLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.EichlerBridgeTwelve

open Complex Finset Filter MeasureTheory Set Topology UpperHalfPlane ModularForm
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen Aperanton.DeltaLaw

/-! ### EB1: Positivity of `Δ(it)` on `(0, ∞)` and non-vanishing of `Λ(Δ, σ)` and `L(Δ, σ)` -/

/-- Weierstrass product lower bound: for `u_i ∈ [0, 1]`, `1 - ∑ u_i ≤ ∏ (1 - u_i)`. -/
theorem weierstrass_prod_lower_bound (s : Finset ℕ) (u : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha1 : u a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, u i ≤ 1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - u i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs1 i hi)
    by_cases hpos : 0 ≤ 1 - ∑ i ∈ s, u i
    · have hmul : (1 - u a) * (1 - ∑ i ∈ s, u i) ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
        mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr ha1)
      nlinarith [h0 a (Finset.mem_insert_self a s), Finset.sum_nonneg hs0]
    · have hneg : 1 - (u a + ∑ i ∈ s, u i) ≤ 0 := by
        linarith [h0 a (Finset.mem_insert_self a s)]
      exact hneg.trans (mul_nonneg (sub_nonneg.mpr ha1) hprod_nonneg)

/-- `n`-th Euler factor `(1 - exp(-2π(n+1)t))²⁴` of `Δ(it)`. -/
noncomputable def deltaFactor (t : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t)) ^ 24

/-- Real value `Δ(it)` for `t > 0`. -/
noncomputable def deltaReal (t : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * t) * ∏' n : ℕ, deltaFactor t n

private theorem hasProd_one_sub_exp (t : ℝ) (ht : 0 < t) :
    Multipliable (fun n : ℕ ↦ 1 - Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t)) := by
  set r : ℝ := Real.exp (-2 * Real.pi * t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have heq : (fun n : ℕ ↦ 1 - Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t)) =
      fun n : ℕ ↦ 1 + (-(r ^ (n + 1))) := by
    funext n
    have hexp : -2 * Real.pi * ((n : ℝ) + 1) * t = ((n + 1 : ℕ) : ℝ) * (-2 * Real.pi * t) := by
      push_cast; ring
    rw [hexp, Real.exp_nat_mul]
    ring
  rw [heq]
  apply multipliable_one_add_of_summable
  have hsum : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)
  exact hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hr0 _)]

private theorem hasProd_deltaFactor (t : ℝ) (ht : 0 < t) :
    HasProd (deltaFactor t) (∏' n : ℕ, deltaFactor t n) := by
  have hp := (hasProd_one_sub_exp t ht).hasProd.pow 24
  have heq : (fun n : ℕ ↦ (1 - Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t)) ^ 24) = deltaFactor t := rfl
  rw [heq] at hp
  rwa [← hp.tprod_eq] at hp

/-- **EB1.** At every `t > 0`, `Δ(it) = (deltaReal t : ℂ)`. -/
theorem delta_imag_eq_ofReal (t : ℝ) (ht : 0 < t) :
    ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * t)) = (deltaReal t : ℂ) := by
  set z : ℍ := UpperHalfPlane.ofComplex (Complex.I * t)
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  have hz : (z : ℂ) = Complex.I * (t : ℂ) :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him)
  rw [ModularForm.discriminant_eq_q_prod z, hz]
  have hq : Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) = (Real.exp (-2 * Real.pi * t) : ℂ) := by
    unfold Function.Periodic.qParam
    rw [Complex.ofReal_one, div_one, Complex.ofReal_exp]
    congr 1
    push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ))
      _ = (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * (t : ℂ)) := by ring
      _ = -1 * (2 * (Real.pi : ℂ) * (t : ℂ)) := by rw [Complex.I_mul_I]
      _ = -2 * (Real.pi : ℂ) * (t : ℂ) := by ring
  have hfac : ∀ n : ℕ, (1 - ModularForm.eta_q n (Complex.I * (t : ℂ))) ^ 24 = ((deltaFactor t n : ℝ) : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp]
    unfold deltaFactor
    push_cast
    congr 2
    congr 1
    calc 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * (Complex.I * (t : ℂ))
      _ = (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (t : ℂ)) := by ring
      _ = -1 * (2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (t : ℂ)) := by rw [Complex.I_mul_I]
      _ = -2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (t : ℂ) := by ring
  have hmap := (hasProd_deltaFactor t ht).map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
  have hprod_eq : (∏' n : ℕ, (1 - ModularForm.eta_q n (Complex.I * (t : ℂ))) ^ 24) =
      ((∏' n : ℕ, deltaFactor t n : ℝ) : ℂ) := by
    simp_rw [hfac]
    exact hmap.tprod_eq
  rw [hq, hprod_eq]
  unfold deltaReal
  push_cast
  rfl

/-- **EB1.** `0 < deltaReal t` for every `t > 0`. -/
theorem deltaReal_pos (t : ℝ) (ht : 0 < t) : 0 < deltaReal t := by
  have hp := hasProd_deltaFactor t ht
  have hprod_nonneg : 0 ≤ ∏' n : ℕ, deltaFactor t n := by
    refine ge_of_tendsto' hp fun s ↦ Finset.prod_nonneg fun i _ ↦ ?_
    unfold deltaFactor
    have h24 : (24 : ℕ) = 12 * 2 := rfl
    rw [h24, pow_mul]
    exact sq_nonneg _
  have hnonneg : 0 ≤ deltaReal t := mul_nonneg (Real.exp_pos _).le hprod_nonneg
  have hne : deltaReal t ≠ 0 := by
    intro h0
    have hz_ne := ModularForm.discriminant_ne_zero (UpperHalfPlane.ofComplex (Complex.I * t))
    rw [delta_imag_eq_ofReal t ht, h0, Complex.ofReal_zero] at hz_ne
    exact hz_ne rfl
  exact lt_of_le_of_ne hnonneg hne.symm

/-- **EB1.** Uniform lower bound `exp(-4π) * (1/2)²⁴ ≤ deltaReal t` on `[1, 2]`. -/
theorem deltaReal_lower_on_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    Real.exp (-4 * Real.pi) * (1 / 2 : ℝ) ^ 24 ≤ deltaReal t := by
  have ht : 0 < t := by linarith
  set r : ℝ := Real.exp (-2 * Real.pi * t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 1 / 7 := by
    have h6 : 6 < 2 * Real.pi * t := by nlinarith [Real.pi_gt_three]
    have h7 : (7 : ℝ) ≤ Real.exp (2 * Real.pi * t) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * t)]
    have hinv : r = (Real.exp (2 * Real.pi * t))⁻¹ := by
      dsimp [r]
      rw [← Real.exp_neg]
      congr 1; ring
    rw [hinv]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 7) h7
  have hr1 : r < 1 := by linarith
  have hgeom : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)
  have htsum : (∑' n : ℕ, r ^ (n + 1)) ≤ 1 / 2 := by
    have h1 : (∑' n : ℕ, r ^ (n + 1)) = r * ∑' n : ℕ, r ^ n := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [h1, tsum_geometric_of_lt_one hr0 hr1]
    have hden : 0 < 1 - r := by linarith
    rw [div_eq_mul_inv]
    have hmul : r * (1 - r)⁻¹ ≤ (1 / 7) * (6 / 7)⁻¹ := by
      refine mul_le_mul hr_le ?_ (inv_nonneg.mpr hden.le) (by norm_num)
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hprod_ge : (1 / 2 : ℝ) ^ 24 ≤ ∏' n : ℕ, deltaFactor t n := by
    refine ge_of_tendsto' (hasProd_deltaFactor t ht) fun s ↦ ?_
    have heq_fac : (∏ i ∈ s, deltaFactor t i) = (∏ i ∈ s, (1 - r ^ (i + 1))) ^ 24 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      unfold deltaFactor
      congr 2
      have hexp : -2 * Real.pi * ((i : ℝ) + 1) * t = ((i + 1 : ℕ) : ℝ) * (-2 * Real.pi * t) := by
        push_cast; ring
      rw [hexp, Real.exp_nat_mul]
    rw [heq_fac]
    have hsum_s : (∑ i ∈ s, r ^ (i + 1)) ≤ 1 / 2 :=
      (Summable.sum_le_tsum s (fun i _ ↦ pow_nonneg hr0 _) hgeom).trans htsum
    have hw := weierstrass_prod_lower_bound s (fun i ↦ r ^ (i + 1))
      (fun i _ ↦ pow_nonneg hr0 _) (fun i _ ↦ pow_le_one₀ hr0 hr1.le)
    have hhalf : (1 / 2 : ℝ) ≤ ∏ i ∈ s, (1 - r ^ (i + 1)) := by linarith
    exact pow_le_pow_left₀ (by norm_num) hhalf 24
  have hexp_ge : Real.exp (-4 * Real.pi) ≤ Real.exp (-2 * Real.pi * t) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  unfold deltaReal
  exact mul_le_mul hexp_ge hprod_ge (by positivity) (Real.exp_pos _).le

/-- **EB1.** For every real `σ`, `LambdaDelta σ` is real and strictly positive. -/
theorem lambdaDelta_real_im_zero_and_re_pos (σ : ℝ) :
    (LambdaDelta (σ : ℂ)).im = 0 ∧
    0 < (LambdaDelta (σ : ℂ)).re ∧
    LambdaDelta (σ : ℂ) ≠ 0 := by
  have hstrong := CuspForm.isStrongFEPair (k := 12) (by norm_num) CuspForm.discriminant
  obtain ⟨hconv, hmell⟩ := hstrong.hasMellin (σ : ℂ)
  change IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * t)))
      (Set.Ioi 0) at hconv
  change (∫ t : ℝ in Set.Ioi 0,
      (t : ℂ) ^ ((σ : ℂ) - 1) • ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * t))) =
      LambdaDelta (σ : ℂ) at hmell
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * t)))
      (fun t : ℝ ↦ ((t ^ (σ - 1) * deltaReal t : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    have hsub1 : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [delta_imag_eq_ofReal t ht0, smul_eq_mul, hsub1,
      ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul]
  have hintC : IntegrableOn (fun t : ℝ ↦ ((t ^ (σ - 1) * deltaReal t : ℝ) : ℂ)) (Set.Ioi 0) :=
    hconv.congr_fun hcongr measurableSet_Ioi
  have hmell' : LambdaDelta (σ : ℂ) = ∫ t : ℝ in Set.Ioi 0, ((t ^ (σ - 1) * deltaReal t : ℝ) : ℂ) := by
    rw [← hmell]
    exact setIntegral_congr_fun measurableSet_Ioi hcongr
  have him : (LambdaDelta (σ : ℂ)).im = 0 := by
    rw [hmell']
    change Complex.imCLM (∫ t : ℝ in Set.Ioi 0, ((t ^ (σ - 1) * deltaReal t : ℝ) : ℂ)) = 0
    rw [← Complex.imCLM.integral_comp_comm hintC]
    simp
  have hintR : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * deltaReal t) (Set.Ioi 0) := by
    simpa only [IntegrableOn, Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp hintC
  have hre_eq : (LambdaDelta (σ : ℂ)).re = ∫ t : ℝ in Set.Ioi 0, t ^ (σ - 1) * deltaReal t := by
    rw [hmell']
    change Complex.reCLM (∫ t : ℝ in Set.Ioi 0, ((t ^ (σ - 1) * deltaReal t : ℝ) : ℂ)) = _
    rw [← Complex.reCLM.integral_comp_comm hintC]
    simp
  set c_pow : ℝ := Real.exp (-|σ - 1| * Real.log 2)
  set c_del : ℝ := Real.exp (-4 * Real.pi) * (1 / 2 : ℝ) ^ 24
  have hc_pos : 0 < c_pow * c_del := by positivity
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ ht ↦ zero_lt_one.trans ht.1
  have hmono_set : (∫ t : ℝ in Set.Ioc 1 2, t ^ (σ - 1) * deltaReal t) ≤
      ∫ t : ℝ in Set.Ioi 0, t ^ (σ - 1) * deltaReal t := by
    refine setIntegral_mono_set hintR ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (deltaReal_pos t ht).le
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * deltaReal t) (Set.Ioc 1 2) :=
    hintR.mono_set hsub
  have hconst_Ioc : IntegrableOn (fun _ : ℝ ↦ c_pow * c_del) (Set.Ioc 1 2) :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ c_pow * c_del) volume 1 2).1
  have hpt_le : ∀ t ∈ Set.Ioc (1 : ℝ) 2, c_pow * c_del ≤ t ^ (σ - 1) * deltaReal t := by
    intro t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := by linarith
    have hexp_ge : c_pow ≤ t ^ (σ - 1) := by
      rw [Real.rpow_def_of_pos ht_pos]
      dsimp [c_pow]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.log_nonneg ht1.le, Real.log_le_log ht_pos ht2,
        neg_abs_le (σ - 1), le_abs_self (σ - 1), abs_nonneg (σ - 1)]
    exact mul_le_mul hexp_ge (deltaReal_lower_on_Icc ht1.le ht2) (by positivity) (by positivity)
  have hint_ge : (∫ _t : ℝ in Set.Ioc 1 2, c_pow * c_del) ≤
      ∫ t : ℝ in Set.Ioc 1 2, t ^ (σ - 1) * deltaReal t :=
    setIntegral_mono_on hconst_Ioc hint_Ioc measurableSet_Ioc hpt_le
  have hconst_val : (∫ _t : ℝ in Set.Ioc (1 : ℝ) 2, c_pow * c_del) = c_pow * c_del := by
    simp
    ring
  have hre_pos : 0 < (LambdaDelta (σ : ℂ)).re := by
    rw [hre_eq]
    linarith
  refine ⟨him, hre_pos, ?_⟩
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- **EB1.** `LDelta σ ≠ 0` for every real `σ > 0`. -/
theorem LDelta_real_ne_zero (σ : ℝ) (hσ : 0 < σ) : LDelta (σ : ℂ) ≠ 0 := by
  rw [LDelta_eq_LambdaDelta]
  have hL_ne : LambdaDelta (σ : ℂ) ≠ 0 := (lambdaDelta_real_im_zero_and_re_pos σ).2.2
  have hG_ne : Complex.Gammaℂ (σ : ℂ) ≠ 0 := by
    rw [Complex.Gammaℂ]
    apply mul_ne_zero
    · apply mul_ne_zero two_ne_zero
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      left
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.ofReal_re] using hσ)
  exact mul_ne_zero hL_ne (div_ne_zero two_ne_zero hG_ne)

/-- **EB1.** `LDelta 9 ≠ 0 ∧ LDelta 10 ≠ 0 ∧ LDelta 11 ≠ 0`. -/
theorem LDelta_nine_ten_eleven_ne_zero :
    LDelta 9 ≠ 0 ∧ LDelta 10 ≠ 0 ∧ LDelta 11 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Complex.ofReal_ofNat] using LDelta_real_ne_zero 9 (by norm_num)
  · simpa only [Complex.ofReal_ofNat] using LDelta_real_ne_zero 10 (by norm_num)
  · simpa only [Complex.ofReal_ofNat] using LDelta_real_ne_zero 11 (by norm_num)

/-- **EB1.** On `σ > 7`, `LDelta σ` is real (`(LDelta σ).im = 0`). -/
theorem LDelta_gt_seven_im_zero (σ : ℝ) (hσ : 7 < σ) :
    (LDelta (σ : ℂ)).im = 0 := by
  have hs : 7 < ((σ : ℂ)).re := by simpa only [Complex.ofReal_re] using hσ
  rw [← LSeries_tau_eq_L hs]
  unfold LSeries
  have hsum : Summable (fun n : ℕ ↦ LSeries.term tau (σ : ℂ) n) := tau_summable hs
  change Complex.imCLM (∑' n : ℕ, LSeries.term tau (σ : ℂ) n) = 0
  rw [Complex.imCLM.map_tsum hsum]
  have hzero : (fun n : ℕ ↦ Complex.imCLM (LSeries.term tau (σ : ℂ) n)) = fun _ ↦ (0 : ℝ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', ← tauZ_cast n]
      have hden : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hden, show (tauZ n : ℂ) = ((tauZ n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div]
      simp
  rw [hzero, tsum_zero]

/-! ### EB2: The `q`-series Eichler integral `eichlerG` of `Δ` -/

/-- The open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def UHP : Set ℂ := {z : ℂ | 0 < z.im}

theorem isOpen_UHP : IsOpen UHP :=
  isOpen_lt continuous_const Complex.continuous_im

theorem convex_UHP : Convex ℝ UHP := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change 0 < (a • z₁ + b • z₂).im
  change 0 < z₁.im at hz₁
  change 0 < z₂.im at hz₂
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁) (mul_nonneg hb hz₂.le)

theorem uhp_ne_zero {z : ℂ} (hz : z ∈ UHP) : z ≠ 0 := by
  intro h
  change 0 < z.im at hz
  simp [h] at hz

theorem neg_inv_mem_UHP {z : ℂ} (hz : z ∈ UHP) : -z⁻¹ ∈ UHP := by
  change 0 < (-z⁻¹).im
  change 0 < z.im at hz
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr (uhp_ne_zero hz))

/-- `k`-th derivative `q`-series coefficient of `eichlerG` (`0 ≤ k ≤ 11`). -/
noncomputable def eichlerCoeff (k n : ℕ) : ℂ :=
  if n = 0 then 0 else tau n * ((n : ℂ)⁻¹) ^ (11 - k) * (2 * Real.pi * Complex.I) ^ k

/-- `k`-th `q`-series `∑'_{n ≥ 1} tau(n) n^{-(11 - k)} (2πi)^k exp(2πi n z)`. -/
noncomputable def eichlerSeries (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- **EB2.** The `q`-series Eichler integral `g(z) = ∑_{n ≥ 1} tau(n) n⁻¹¹ qⁿ` of `Δ`. -/
noncomputable def eichlerG : ℂ → ℂ := eichlerSeries 0

private theorem qParam_one_pow (z : ℂ) (n : ℕ) :
    Function.Periodic.qParam 1 z ^ n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

private theorem norm_exp_two_pi_I_mul (n : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem eichlerTerm_norm_le (k n : ℕ) {z : ℂ} {δ : ℝ} (hδz : δ ≤ z.im) :
    ‖eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ ≤
      (2 * Real.pi) ^ k * ‖tau n * Function.Periodic.qParam 1 (Complex.I * (δ : ℂ)) ^ n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eichlerCoeff, tau_zero]
  · unfold eichlerCoeff
    rw [ifNeg hn.ne', norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast,
      norm_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_two, norm_exp_two_pi_I_mul, qParam_one_pow, norm_mul,
      norm_exp_two_pi_I_mul]
    have him : (Complex.I * (δ : ℂ)).im = δ := by simp
    rw [him]
    have hinv_le : ((n : ℝ)⁻¹) ^ (11 - k) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
    have hexp_le : Real.exp (-2 * Real.pi * (n : ℝ) * z.im) ≤ Real.exp (-2 * Real.pi * (n : ℝ) * δ) := by
      have hc : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖tau n‖ * ((n : ℝ)⁻¹) ^ (11 - k) * (2 * Real.pi) ^ k * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
      _ ≤ ‖tau n‖ * 1 * (2 * Real.pi) ^ k * Real.exp (-2 * Real.pi * (n : ℝ) * δ) := by
        gcongr
      _ = (2 * Real.pi) ^ k * (‖tau n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * δ)) := by ring

private theorem summable_delta_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ (2 * Real.pi) ^ k *
      ‖tau n * Function.Periodic.qParam 1 (Complex.I * (δ : ℂ)) ^ n‖) := by
  let τ : ℍ := ⟨Complex.I * (δ : ℂ), by simp [hδ]⟩
  have hs := (hasSum_coeff deltaMF τ).summable.norm
  exact hs.mul_left ((2 * Real.pi) ^ k)

/-- **EB2.** `eichlerSeries k` converges absolutely at every `z ∈ UHP`. -/
theorem hasSum_eichlerSeries (k : ℕ) {z : ℂ} (hz : z ∈ UHP) :
    HasSum (fun n : ℕ ↦ eichlerCoeff k n * Function.Periodic.qParam 1 z ^ n) (eichlerSeries k z) := by
  have hsum : Summable (fun n : ℕ ↦ eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) :=
    Summable.of_norm_bounded (summable_delta_bound k hz) fun n ↦ eichlerTerm_norm_le k n le_rfl
  have heq : (fun n : ℕ ↦ eichlerCoeff k n * Function.Periodic.qParam 1 z ^ n) =
      fun n : ℕ ↦ eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
    funext n
    rw [qParam_one_pow]
  rw [heq]
  exact hsum.hasSum

private theorem hasDerivAt_eichlerTerm (k : ℕ) (hk : k < 11) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun y : ℂ ↦ eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y))
      (eichlerCoeff (k + 1) n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w)) w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [eichlerCoeff, ↓reduceIte, zero_mul]
    exact hasDerivAt_const w 0
  · have hlin : HasDerivAt (fun y : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * y)
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) w := by
      have hid := (hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))
      rw [mul_one] at hid
      exact hid
    have hexp := (Complex.hasDerivAt_exp _).comp w hlin
    have hmul : HasDerivAt (fun y : ℂ ↦ eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y))
        (eichlerCoeff k n * (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w) *
          (2 * Real.pi * Complex.I * (n : ℂ)))) w := hexp.const_mul (eichlerCoeff k n)
    refine hmul.congr_deriv ?_
    unfold eichlerCoeff
    rw [ifNeg hn.ne', ifNeg hn.ne']
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsub : 11 - k = (11 - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    calc tau n * (((n : ℂ)⁻¹) ^ (11 - (k + 1)) * (n : ℂ)⁻¹) * (2 * ↑Real.pi * Complex.I) ^ k *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * w) * (2 * ↑Real.pi * Complex.I * ↑n))
      _ = tau n * ((n : ℂ)⁻¹) ^ (11 - (k + 1)) * ((n : ℂ)⁻¹ * (n : ℂ)) *
          ((2 * ↑Real.pi * Complex.I) ^ k * (2 * ↑Real.pi * Complex.I)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * w) := by ring
      _ = tau n * ((n : ℂ)⁻¹) ^ (11 - (k + 1)) *
          ((2 * ↑Real.pi * Complex.I) ^ k * (2 * ↑Real.pi * Complex.I)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * w) := by
        rw [inv_mul_cancel₀ hn0, mul_one]

private theorem hasDerivAt_eichlerSeries (k : ℕ) (hk : k < 11) {z : ℂ} (hz : z ∈ UHP) :
    HasDerivAt (eichlerSeries k) (eichlerSeries (k + 1) z) z := by
  set δ : ℝ := z.im / 2
  have hδ : 0 < δ := half_pos hz
  let Sδ : Set ℂ := {w : ℂ | δ < w.im}
  have hOpen : IsOpen Sδ := isOpen_lt continuous_const Complex.continuous_im
  have hConv : Convex ℝ Sδ := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change δ < (a • z₁ + b • z₂).im
    change δ < z₁.im at hz₁
    change δ < z₂.im at hz₂
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have hzS : z ∈ Sδ := by
    change z.im / 2 < z.im
    linarith [show (0 : ℝ) < z.im from hz]
  have hg0 : Summable (fun n : ℕ ↦ eichlerCoeff k n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) :=
    (hasSum_eichlerSeries k hz).summable.congr fun n ↦ congrArg (eichlerCoeff k n * ·) (qParam_one_pow z n)
  exact hasDerivAt_tsum_of_isPreconnected (summable_delta_bound (k + 1) hδ) hOpen hConv.isPreconnected
    (fun n y _ ↦ hasDerivAt_eichlerTerm k hk n y)
    (fun n y hy ↦ eichlerTerm_norm_le (k + 1) n (le_of_lt hy))
    hzS hg0 hzS

private theorem eichlerSeries_differentiableOn (k : ℕ) (hk : k ≤ 11) :
    DifferentiableOn ℂ (eichlerSeries k) UHP := by
  by_cases h11 : k < 11
  · intro z hz
    exact (hasDerivAt_eichlerSeries k h11 hz).differentiableAt.differentiableWithinAt
  · have hk11 : k = 11 := by omega
    subst hk11
    have heq : Set.EqOn (eichlerSeries 11)
        (fun z : ℂ ↦ (2 * Real.pi * Complex.I) ^ 11 * ModularForm.discriminant (UpperHalfPlane.ofComplex z)) UHP := by
      intro z hz
      dsimp only
      let τ : ℍ := ⟨z, hz⟩
      have hτ : UpperHalfPlane.ofComplex z = τ := by
        ext; exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)
      rw [hτ]
      have hd := (hasSum_coeff deltaMF τ).mul_left ((2 * (Real.pi : ℂ) * Complex.I) ^ 11)
      have hterm : (fun n : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ 11 *
            (PowerSeries.coeff n (qExpansion 1 deltaMF) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)) =
          fun n : ℕ ↦ eichlerCoeff 11 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · change (2 * (Real.pi : ℂ) * Complex.I) ^ 11 * (tau 0 * _) = _
          simp [eichlerCoeff, tau_zero]
        · unfold eichlerCoeff
          rw [ifNeg hn.ne', Nat.sub_self, pow_zero, mul_one, ← qParam_one_pow]
          change (2 * (Real.pi : ℂ) * Complex.I) ^ 11 * (tau n * Function.Periodic.qParam 1 z ^ n) = _
          ring
      rw [hterm] at hd
      exact hd.tsum_eq
    have hdiff_disc : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.discriminant (UpperHalfPlane.ofComplex z)) UHP :=
      UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
    exact ((hdiff_disc.const_mul _).congr heq)

/-- **EB2.** `eichlerG` is holomorphic on `UHP`. -/
theorem eichlerG_differentiableOn : DifferentiableOn ℂ eichlerG UHP :=
  eichlerSeries_differentiableOn 0 (by omega)

/-- **EB2.** Iterated derivatives of `eichlerG` on `UHP`. -/
theorem deriv_iter_eichlerG :
    ∀ (k : ℕ), k ≤ 11 → ∀ {z : ℂ}, z ∈ UHP → deriv^[k] eichlerG z = eichlerSeries k z
  | 0, _, _, _ => rfl
  | k + 1, hk, z, hz => by
    have heq : Set.EqOn (deriv^[k] eichlerG) (eichlerSeries k) UHP :=
      fun w hw ↦ deriv_iter_eichlerG k (by omega) hw
    rw [Function.iterate_succ_apply',
      (Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hz) heq).deriv_eq]
    exact (hasDerivAt_eichlerSeries k (by omega) hz).deriv

/-- **EB2.** `deriv^[11] eichlerG z = (2πi)¹¹ · Δ(z)` on `UHP`. -/
theorem deriv11_eichlerG {z : ℂ} (hz : z ∈ UHP) :
    deriv^[11] eichlerG z = (2 * Real.pi * Complex.I) ^ 11 * ModularForm.discriminant ⟨z, hz⟩ := by
  rw [deriv_iter_eichlerG 11 le_rfl hz]
  let τ : ℍ := ⟨z, hz⟩
  have hd := (hasSum_coeff deltaMF τ).mul_left ((2 * (Real.pi : ℂ) * Complex.I) ^ 11)
  have hterm : (fun n : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ 11 *
        (PowerSeries.coeff n (qExpansion 1 deltaMF) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)) =
      fun n : ℕ ↦ eichlerCoeff 11 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change (2 * (Real.pi : ℂ) * Complex.I) ^ 11 * (tau 0 * _) = _
      simp [eichlerCoeff, tau_zero]
    · unfold eichlerCoeff
      rw [ifNeg hn.ne', Nat.sub_self, pow_zero, mul_one, ← qParam_one_pow]
      change (2 * (Real.pi : ℂ) * Complex.I) ^ 11 * (tau n * Function.Periodic.qParam 1 z ^ n) = _
      ring
  rw [hterm] at hd
  exact hd.tsum_eq

/-- **EB2.** `eichlerG` is `1`-periodic (`eichlerG (z + 1) = eichlerG z`). -/
theorem eichlerG_periodic (z : ℂ) : eichlerG (z + 1) = eichlerG z := by
  unfold eichlerG eichlerSeries
  congr 1
  funext n
  congr 1
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (z + 1) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z + (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- **EB2.** At every prime `p`, `eichlerG` is a weight-`(-10)` eigenfunction of `T_p^∞` with eigenvalue `tau p`. -/
theorem eichlerG_hecke_inf (p : ℕ) [hp : Fact p.Prime] {z : ℂ} (hz : z ∈ UHP) :
    eichlerG ((p : ℂ) * z) + (p : ℂ) ^ 10 * ∑ b ∈ Finset.range p, eichlerG ((z + (b : ℂ)) / (p : ℂ)) =
      tau p * eichlerG z := by
  let τ : ℍ := ⟨z, hz⟩
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum := hasSum_heckeFun p (-10)
    (f := fun w : ℍ ↦ eichlerG (w : ℂ)) (a := eichlerCoeff 0)
    (fun w ↦ hasSum_eichlerSeries 0 w.2) τ
  have hmul := hsum.mul_left ((p : ℂ) ^ 11)
  have hrhs : (p : ℂ) ^ 11 * heckeFun p (-10) (fun w : ℍ ↦ eichlerG (w : ℂ)) τ =
      eichlerG ((p : ℂ) * z) + (p : ℂ) ^ 10 * ∑ b ∈ Finset.range p, eichlerG ((z + (b : ℂ)) / (p : ℂ)) := by
    rw [heckeFun_apply]
    have hD : ((matD p • τ : ℍ) : ℂ) = (p : ℂ) * z := coe_matD_smul p τ
    have hV : ∀ b ∈ Finset.range p, ((matV p (b : ℤ) • τ : ℍ) : ℂ) = (z + (b : ℂ)) / (p : ℂ) := by
      intro b _
      simpa only [Int.cast_natCast] using coe_matV_smul p (b : ℤ) τ
    rw [hD, Finset.sum_congr rfl fun b hb ↦ by rw [hV b hb]]
    have hp11 : (p : ℂ) ^ 11 * (p : ℂ) ^ ((-10 : ℤ) - 1) = 1 := by
      have hexp : ((-10 : ℤ) - 1) = -11 := by norm_num
      rw [hexp, zpow_neg]
      change (p : ℂ) ^ 11 * ((p : ℂ) ^ 11)⁻¹ = 1
      exact mul_inv_cancel₀ (pow_ne_zero 11 hpc)
    have hp10 : (p : ℂ) ^ 11 * (p : ℂ)⁻¹ = (p : ℂ) ^ 10 := by
      calc (p : ℂ) ^ 11 * (p : ℂ)⁻¹ = (p : ℂ) ^ 10 * ((p : ℂ) * (p : ℂ)⁻¹) := by ring
        _ = (p : ℂ) ^ 10 := by rw [mul_inv_cancel₀ hpc, mul_one]
    calc (p : ℂ) ^ 11 * ((p : ℂ) ^ ((-10 : ℤ) - 1) * eichlerG ((p : ℂ) * z) +
          (p : ℂ)⁻¹ * ∑ x ∈ Finset.range p, eichlerG ((z + (x : ℂ)) / (p : ℂ)))
      _ = ((p : ℂ) ^ 11 * (p : ℂ) ^ ((-10 : ℤ) - 1)) * eichlerG ((p : ℂ) * z) +
          ((p : ℂ) ^ 11 * (p : ℂ)⁻¹) * ∑ x ∈ Finset.range p, eichlerG ((z + (x : ℂ)) / (p : ℂ)) := by ring
      _ = eichlerG ((p : ℂ) * z) + (p : ℂ) ^ 10 * ∑ x ∈ Finset.range p, eichlerG ((z + (x : ℂ)) / (p : ℂ)) := by
        rw [hp11, one_mul, hp10]
  have hlhs : (fun n : ℕ ↦ (p : ℂ) ^ 11 *
        (heckeOp p ((p : ℂ) ^ ((-10 : ℤ) - 1)) 1 (eichlerCoeff 0) n * Function.Periodic.qParam 1 z ^ n)) =
      fun n : ℕ ↦ tau p * (eichlerCoeff 0 n * Function.Periodic.qParam 1 z ^ n) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [heckeOp_one_apply]
      simp [eichlerCoeff]
    · have heig := congrFun (tau_hecke_eigen p) n
      rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul] at heig
      rw [heckeOp_one_apply]
      have hpn : p * n ≠ 0 := Nat.mul_ne_zero hp.out.ne_zero hn.ne'
      unfold eichlerCoeff
      rw [ifNeg hpn, ifNeg hn.ne']
      simp only [Nat.sub_zero, pow_zero, mul_one]
      have hpz : (p : ℂ) ^ ((-10 : ℤ) - 1) = ((p : ℂ)⁻¹) ^ 11 := by
        have hexp : ((-10 : ℤ) - 1) = -11 := by norm_num
        rw [hexp, zpow_neg]
        exact (inv_pow (p : ℂ) 11).symm
      rw [hpz]
      have hp_canc : (p : ℂ) ^ 11 * ((p : ℂ)⁻¹) ^ 11 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hpc, one_pow]
      have hpn_inv : ((↑(p * n) : ℂ)⁻¹) ^ 11 = ((p : ℂ)⁻¹) ^ 11 * ((n : ℂ)⁻¹) ^ 11 := by
        push_cast; rw [mul_inv, mul_pow]
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hn
        have hd' : p ∣ p * m := dvd_mul_right p m
        rw [ifPos hd', Nat.mul_div_cancel_left m hp.out.pos, ifNeg hm0, hpn_inv]
        rw [ifPos hd', Nat.mul_div_cancel_left m hp.out.pos] at heig
        have hpm_inv : ((↑(p * m) : ℂ)⁻¹) ^ 11 = ((p : ℂ)⁻¹) ^ 11 * ((m : ℂ)⁻¹) ^ 11 := by
          push_cast; rw [mul_inv, mul_pow]
        rw [hpm_inv]
        set q := Function.Periodic.qParam 1 z ^ (p * m)
        set t2 := tau (p * (p * m))
        set tm := tau m
        set pi11 := ((p : ℂ)⁻¹) ^ 11
        set mi11 := ((m : ℂ)⁻¹) ^ 11
        calc (p : ℂ) ^ 11 * ((t2 * (pi11 * (pi11 * mi11)) + pi11 * (tm * mi11)) * q)
          _ = ((p : ℂ) ^ 11 * pi11) * (t2 * (pi11 * mi11) + tm * mi11) * q := by ring
          _ = 1 * (t2 * (pi11 * mi11) + tm * mi11) * q := by rw [hp_canc]
          _ = (t2 * (pi11 * mi11) + ((p : ℂ) ^ 11 * pi11) * tm * mi11) * q := by rw [hp_canc]; ring
          _ = (t2 + (p : ℂ) ^ 11 * tm) * (pi11 * mi11) * q := by ring
          _ = (tau p * tau (p * m)) * (pi11 * mi11) * q := by rw [heig]
          _ = tau p * (tau (p * m) * (pi11 * mi11) * q) := by ring
      · rw [ifNeg hd, hpn_inv]
        rw [ifNeg hd, add_zero] at heig
        set q := Function.Periodic.qParam 1 z ^ n
        calc (p : ℂ) ^ 11 * ((tau (p * n) * (((p : ℂ)⁻¹) ^ 11 * ((n : ℂ)⁻¹) ^ 11) + 0) * q)
          _ = ((p : ℂ) ^ 11 * ((p : ℂ)⁻¹) ^ 11) * tau (p * n) * ((n : ℂ)⁻¹) ^ 11 * q := by ring
          _ = tau p * (tau n * ((n : ℂ)⁻¹) ^ 11 * q) := by rw [hp_canc, one_mul, heig]; ring
  rw [hrhs, hlhs] at hmul
  exact hmul.unique ((hasSum_eichlerSeries 0 hz).mul_left (tau p))

/-! ### EB3: Bol's identity at every order and polynomiality of `eichlerPeriod10 eichlerG` -/

/-- Weight-`(-10)` Eichler period function `P(z) = g(z) - z¹⁰ g(-z⁻¹)`. -/
noncomputable def eichlerPeriod10 (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g z - z ^ 10 * g (-z⁻¹)

/-- Period relations of `eichlerPeriod10 g` on `UHP` for any `1`-periodic `g`. -/
theorem eichler_slash_period_relations_of_periodic (g : ℂ → ℂ)
    (hper : ∀ w ∈ UHP, g (w + 1) = g w) {z : ℂ} (hz : z ∈ UHP) :
    let P := eichlerPeriod10 g
    P z + z ^ 10 * P (-z⁻¹) = 0 ∧
    P z + z ^ 10 * P ((z - 1) / z) + (z - 1) ^ 10 * P (-(z - 1)⁻¹) = 0 := by
  intro P
  have hz_ne : z ≠ 0 := uhp_ne_zero hz
  have hz1_uhp : z - 1 ∈ UHP := by
    change 0 < (z - 1).im; change 0 < z.im at hz; simpa using hz
  have hz1_ne : z - 1 ≠ 0 := uhp_ne_zero hz1_uhp
  have h_inv_uhp : -z⁻¹ ∈ UHP := neg_inv_mem_UHP hz
  have hg_sub1 : g (z - 1) = g z := by
    have h := hper (z - 1) hz1_uhp; rw [sub_add_cancel] at h; exact h.symm
  have h_uz : (z - 1) / z = -z⁻¹ + 1 := by field_simp [hz_ne]; ring
  have hg_uz : g ((z - 1) / z) = g (-z⁻¹) := by rw [h_uz]; exact hper (-z⁻¹) h_inv_uhp
  have h_inv_uz_eq : -((z - 1) / z)⁻¹ = -(z - 1)⁻¹ - 1 := by field_simp [hz_ne, hz1_ne]; ring
  have h_sub_inv_uhp : -(z - 1)⁻¹ - 1 ∈ UHP := by
    have h1 : -(z - 1)⁻¹ ∈ UHP := neg_inv_mem_UHP hz1_uhp
    change 0 < (-(z - 1)⁻¹ - 1).im; change 0 < (-(z - 1)⁻¹).im at h1; simpa using h1
  have hg_inv_uz : g (-((z - 1) / z)⁻¹) = g (-(z - 1)⁻¹) := by
    rw [h_inv_uz_eq]
    have h := hper (-(z - 1)⁻¹ - 1) h_sub_inv_uhp; rw [sub_add_cancel] at h; exact h.symm
  constructor
  · dsimp [P, eichlerPeriod10]
    have hinv2 : -(-z⁻¹)⁻¹ = z := by field_simp [hz_ne]
    rw [hinv2]; field_simp [hz_ne]; ring
  · dsimp [P, eichlerPeriod10]
    have hinv_z1 : -(-(z - 1)⁻¹)⁻¹ = z - 1 := by field_simp [hz1_ne]
    rw [hg_uz, hg_inv_uz, hinv_z1, hg_sub1]; field_simp [hz_ne, hz1_ne]; ring

private theorem hasDerivAt_neg_inv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -w⁻¹) ((z ^ 2)⁻¹) z := by
  have h := (hasDerivAt_inv hz).neg
  rwa [neg_neg] at h

private theorem iter_deriv_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f UHP) :
    ∀ k : ℕ, DifferentiableOn ℂ (deriv^[k] f) UHP
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iter_deriv_differentiableOn hf k).deriv isOpen_UHP

private theorem iter_deriv_eqOn_open {s : Set ℂ} (hs : IsOpen s) :
    ∀ (k : ℕ) {f₁ f₂ : ℂ → ℂ}, Set.EqOn f₁ f₂ s → Set.EqOn (deriv^[k] f₁) (deriv^[k] f₂) s
  | 0, _, _, hEq => hEq
  | k + 1, _, _, hEq => by
    have ih := iter_deriv_eqOn_open hs k hEq
    intro w hw
    simp only [Function.iterate_succ_apply']
    exact (Filter.eventuallyEq_of_mem (hs.mem_nhds hw) ih).deriv_eq

private theorem iter_deriv_const_mul (c : ℂ) :
    ∀ (k : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f UHP →
      ∀ w ∈ UHP, deriv^[k] (fun z : ℂ ↦ c * f z) w = c * deriv^[k] f w
  | 0, _, _, _, _ => rfl
  | k + 1, f, hf, w, hw => by
    have heq : Set.EqOn (deriv^[k] (fun z : ℂ ↦ c * f z)) (fun z : ℂ ↦ c * deriv^[k] f z) UHP :=
      fun z hz ↦ iter_deriv_const_mul c k hf z hz
    rw [Function.iterate_succ_apply', (Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hw) heq).deriv_eq]
    have hfw : HasDerivAt (deriv^[k] f) (deriv (deriv^[k] f) w) w :=
      ((iter_deriv_differentiableOn hf k).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    rw [(hfw.const_mul c).deriv, ← Function.iterate_succ_apply' deriv k f]

private theorem iter_deriv_sub :
    ∀ (k : ℕ) {f₁ f₂ : ℂ → ℂ}, DifferentiableOn ℂ f₁ UHP → DifferentiableOn ℂ f₂ UHP →
      ∀ w ∈ UHP, deriv^[k] (fun z : ℂ ↦ f₁ z - f₂ z) w = deriv^[k] f₁ w - deriv^[k] f₂ w
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, f₁, f₂, hf₁, hf₂, w, hw => by
    have heq : Set.EqOn (deriv^[k] (fun z : ℂ ↦ f₁ z - f₂ z))
        (fun z : ℂ ↦ deriv^[k] f₁ z - deriv^[k] f₂ z) UHP :=
      fun z hz ↦ iter_deriv_sub k hf₁ hf₂ z hz
    rw [Function.iterate_succ_apply', (Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hw) heq).deriv_eq]
    have hd₁ : HasDerivAt (deriv^[k] f₁) (deriv (deriv^[k] f₁) w) w :=
      ((iter_deriv_differentiableOn hf₁ k).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    have hd₂ : HasDerivAt (deriv^[k] f₂) (deriv (deriv^[k] f₂) w) w :=
      ((iter_deriv_differentiableOn hf₂ k).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    change deriv (deriv^[k] f₁ - deriv^[k] f₂) w = _
    rw [(hd₁.sub hd₂).deriv, ← Function.iterate_succ_apply' deriv k f₁,
      ← Function.iterate_succ_apply' deriv k f₂]

private theorem iter_deriv_id_mul :
    ∀ (k : ℕ) {g : ℂ → ℂ}, DifferentiableOn ℂ g UHP →
      ∀ w ∈ UHP,
        deriv^[k + 1] (fun z : ℂ ↦ z * g z) w =
          w * deriv^[k + 1] g w + ((k + 1 : ℕ) : ℂ) * deriv^[k] g w
  | 0, g, hg, w, hw => by
    have hgw : HasDerivAt g (deriv g w) w :=
      (hg.differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    change deriv (id * g) w = w * deriv g w + ((0 + 1 : ℕ) : ℂ) * g w
    rw [((hasDerivAt_id w).mul hgw).deriv]
    simp only [id_eq]
    push_cast
    ring
  | k + 1, g, hg, w, hw => by
    have heq : Set.EqOn (deriv^[k + 1] (fun z : ℂ ↦ z * g z))
        (fun z : ℂ ↦ z * deriv^[k + 1] g z + ((k + 1 : ℕ) : ℂ) * deriv^[k] g z) UHP :=
      fun z hz ↦ iter_deriv_id_mul k hg z hz
    rw [Function.iterate_succ_apply' _ (k + 1),
      (Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hw) heq).deriv_eq]
    have hk1 : HasDerivAt (deriv^[k + 1] g) (deriv (deriv^[k + 1] g) w) w :=
      ((iter_deriv_differentiableOn hg (k + 1)).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    have hk0 : HasDerivAt (deriv^[k] g) (deriv (deriv^[k] g) w) w :=
      ((iter_deriv_differentiableOn hg k).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    have hsum := ((hasDerivAt_id w).mul hk1).add (hk0.const_mul ((k + 1 : ℕ) : ℂ))
    change deriv (id * deriv^[k + 1] g + fun y : ℂ ↦ ((k + 1 : ℕ) : ℂ) * deriv^[k] g y) w = _
    rw [hsum.deriv, ← Function.iterate_succ_apply' deriv (k + 1) g,
      ← Function.iterate_succ_apply' deriv k g]
    simp only [id_eq]
    push_cast
    ring

/-- **EB3 (Bol 1949).** `(d/dz)^{m+1} (z^m f(-z⁻¹)) = f^{(m+1)}(-z⁻¹) / z^{m+2}` on `UHP`. -/
theorem bol_identity_uhp :
    ∀ (m : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f UHP →
      ∀ z ∈ UHP,
        deriv^[m + 1] (fun u : ℂ ↦ u ^ m * f (-u⁻¹)) z =
          deriv^[m + 1] f (-z⁻¹) / z ^ (m + 2)
  | 0, f, hf, z, hz => by
    simp only [Function.iterate_one, pow_zero, one_mul, Nat.zero_add]
    have hz_ne : z ≠ 0 := uhp_ne_zero hz
    have hfz : HasDerivAt f (deriv f (-z⁻¹)) (-z⁻¹) :=
      (hf.differentiableAt (isOpen_UHP.mem_nhds (neg_inv_mem_UHP hz))).hasDerivAt
    have hcomp : HasDerivAt (fun u : ℂ ↦ f (-u⁻¹)) (deriv f (-z⁻¹) * (z ^ 2)⁻¹) z :=
      hfz.comp z (hasDerivAt_neg_inv hz_ne)
    rw [hcomp.deriv, div_eq_mul_inv]
  | m + 1, f, hf, z, hz => by
    let G : ℂ → ℂ := fun w ↦ ((m + 1 : ℕ) : ℂ) * f w - w * deriv f w
    have hdf : DifferentiableOn ℂ (deriv f) UHP := hf.deriv isOpen_UHP
    have hG : DifferentiableOn ℂ G UHP := (hf.const_mul _).sub (differentiableOn_id.mul hdf)
    have hfirst : Set.EqOn (deriv (fun u : ℂ ↦ u ^ (m + 1) * f (-u⁻¹)))
        (fun u : ℂ ↦ u ^ m * G (-u⁻¹)) UHP := by
      intro u hu
      have hu_ne : u ≠ 0 := uhp_ne_zero hu
      have hfu : HasDerivAt f (deriv f (-u⁻¹)) (-u⁻¹) :=
        (hf.differentiableAt (isOpen_UHP.mem_nhds (neg_inv_mem_UHP hu))).hasDerivAt
      have hprod := (hasDerivAt_pow (m + 1) u).mul (hfu.comp u (hasDerivAt_neg_inv hu_ne))
      change deriv ((fun x : ℂ ↦ x ^ (m + 1)) * (f ∘ fun w : ℂ ↦ -w⁻¹)) u = u ^ m * G (-u⁻¹)
      rw [hprod.deriv]
      simp only [Nat.add_sub_cancel, Function.comp_apply, G]
      field_simp [hu_ne]
      ring
    rw [Function.iterate_succ_apply deriv (m + 1)]
    have heq_iter := iter_deriv_eqOn_open isOpen_UHP (m + 1) hfirst hz
    change deriv^[m + 1] (deriv (fun u : ℂ ↦ u ^ (m + 1) * f (-u⁻¹))) z = _ at heq_iter ⊢
    rw [heq_iter, bol_identity_uhp m hG z hz]
    have hw : -z⁻¹ ∈ UHP := neg_inv_mem_UHP hz
    have hG_deriv : deriv^[m + 1] G (-z⁻¹) = -((-z⁻¹) * deriv^[m + 2] f (-z⁻¹)) := by
      have hf1 : DifferentiableOn ℂ (fun w : ℂ ↦ ((m + 1 : ℕ) : ℂ) * f w) UHP := hf.const_mul _
      have hf2 : DifferentiableOn ℂ (fun w : ℂ ↦ w * deriv f w) UHP := differentiableOn_id.mul hdf
      change deriv^[m + 1] (fun w : ℂ ↦ ((m + 1 : ℕ) : ℂ) * f w - w * deriv f w) (-z⁻¹) =
        -((-z⁻¹) * deriv^[m + 2] f (-z⁻¹))
      rw [iter_deriv_sub (m + 1) hf1 hf2 (-z⁻¹) hw,
        iter_deriv_const_mul ((m + 1 : ℕ) : ℂ) (m + 1) hf (-z⁻¹) hw,
        iter_deriv_id_mul m hdf (-z⁻¹) hw]
      have hshift1 : deriv^[m + 1] (deriv f) (-z⁻¹) = deriv^[m + 2] f (-z⁻¹) := by
        rw [← Function.iterate_succ_apply deriv (m + 1) f]
      have hshift0 : deriv^[m] (deriv f) (-z⁻¹) = deriv^[m + 1] f (-z⁻¹) := by
        rw [← Function.iterate_succ_apply deriv m f]
      rw [hshift1, hshift0]
      ring
    rw [hG_deriv]
    have hz_ne : z ≠ 0 := uhp_ne_zero hz
    field_simp [hz_ne]
    ring

/-- **EB3.** Weight-12 modularity implies `deriv^[11] (eichlerPeriod10 g) = 0` on `UHP`. -/
theorem eichler_bol_vanishing_of_weight12 {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP)
    (hmod : ∀ z ∈ UHP, deriv^[11] g z = deriv^[11] g (-z⁻¹) / z ^ 12) :
    ∀ z ∈ UHP, deriv^[11] (eichlerPeriod10 g) z = 0 := by
  have hg_inv : DifferentiableOn ℂ (fun u : ℂ ↦ g (-u⁻¹)) UHP := by
    intro u hu
    have hfu : HasDerivAt g (deriv g (-u⁻¹)) (-u⁻¹) :=
      (hg.differentiableAt (isOpen_UHP.mem_nhds (neg_inv_mem_UHP hu))).hasDerivAt
    exact (hfu.comp u (hasDerivAt_neg_inv (uhp_ne_zero hu))).differentiableAt.differentiableWithinAt
  have hterm2 : DifferentiableOn ℂ (fun u : ℂ ↦ u ^ 10 * g (-u⁻¹)) UHP :=
    (differentiable_id.pow 10).differentiableOn.mul hg_inv
  intro z hz
  unfold eichlerPeriod10
  rw [iter_deriv_sub 11 hg hterm2 z hz, bol_identity_uhp 10 hg z hz, hmod z hz, sub_self]

/-- **EB3.** `deriv^[11] (eichlerPeriod10 eichlerG) z = 0` for all `z ∈ UHP`. -/
theorem deriv11_eichlerPeriod_delta :
    ∀ z ∈ UHP, deriv^[11] (eichlerPeriod10 eichlerG) z = 0 := by
  refine eichler_bol_vanishing_of_weight12 eichlerG_differentiableOn fun z hz ↦ ?_
  have him' : 0 < (-z⁻¹).im := neg_inv_mem_UHP hz
  rw [deriv11_eichlerG hz, deriv11_eichlerG him']
  let τ : ℍ := ⟨z, hz⟩
  have hS := congrFun ModularForm.discriminant_S_invariant τ
  rw [ModularForm.SL_slash_apply] at hS
  have hS_smul : ModularGroup.S • τ = ⟨-z⁻¹, him'⟩ := by
    apply UpperHalfPlane.ext
    have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = (-z)⁻¹ :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul τ)
    change ((ModularGroup.S • τ : ℍ) : ℂ) = -z⁻¹
    rw [hcoe, inv_neg]
  have hdenom : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) z = z := by
    simp [UpperHalfPlane.denom]
  rw [hS_smul] at hS
  change ModularForm.discriminant ⟨-z⁻¹, him'⟩ *
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) z ^ (-12 : ℤ) =
    ModularForm.discriminant τ at hS
  rw [hdenom] at hS
  have hz12 : z ^ (-12 : ℤ) = (z ^ 12)⁻¹ := by
    have hexp : (-12 : ℤ) = -(12 : ℕ) := rfl
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hz12] at hS
  rw [← hS]
  ring

private theorem poly_of_iter_deriv_eq_zero :
    ∀ (m : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f UHP →
      (∀ z ∈ UHP, deriv^[m + 1] f z = 0) →
      ∃ c : Fin (m + 1) → ℂ, ∀ z ∈ UHP, f z = ∑ j : Fin (m + 1), c j * z ^ j.val
  | 0, f, hf, hd => by
    have hI : Complex.I ∈ UHP := by change (0 : ℝ) < Complex.I.im; simp
    refine ⟨fun _ ↦ f Complex.I, fun z hz ↦ ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one]
    exact isOpen_UHP.is_const_of_deriv_eq_zero convex_UHP.isPreconnected hf
      (fun w hw ↦ hd w hw) hz hI
  | m + 1, f, hf, hd => by
    have hdf : DifferentiableOn ℂ (deriv f) UHP := hf.deriv isOpen_UHP
    have hd' : ∀ z ∈ UHP, deriv^[m + 1] (deriv f) z = 0 := by
      intro z hz
      have h := hd z hz
      rwa [Function.iterate_succ_apply deriv (m + 1) f] at h
    obtain ⟨c, hc⟩ := poly_of_iter_deriv_eq_zero m hdf hd'
    let Q : ℂ → ℂ := fun z ↦ ∑ k : Fin (m + 1), (c k / ((k.val + 1 : ℕ) : ℂ)) * z ^ (k.val + 1)
    have hQ_deriv : ∀ z : ℂ, HasDerivAt Q (∑ k : Fin (m + 1), c k * z ^ k.val) z := by
      intro z
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hk_ne : ((k.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val)
      have hp : HasDerivAt (fun w : ℂ ↦ (c k / ((k.val + 1 : ℕ) : ℂ)) * w ^ (k.val + 1))
          ((c k / ((k.val + 1 : ℕ) : ℂ)) * (((k.val + 1 : ℕ) : ℂ) * z ^ (k.val + 1 - 1))) z :=
        (hasDerivAt_pow (k.val + 1) z).const_mul (c k / ((k.val + 1 : ℕ) : ℂ))
      refine hp.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [hk_ne]
    have hdiff_sub : DifferentiableOn ℂ (fun z ↦ f z - Q z) UHP :=
      hf.sub (fun z _ ↦ (hQ_deriv z).differentiableAt.differentiableWithinAt)
    have hderiv_sub : Set.EqOn (deriv (fun z ↦ f z - Q z)) 0 UHP := by
      intro z hz
      have hfz : HasDerivAt f (deriv f z) z :=
        (hf.differentiableAt (isOpen_UHP.mem_nhds hz)).hasDerivAt
      change deriv (f - Q) z = 0
      rw [(hfz.sub (hQ_deriv z)).deriv, hc z hz, sub_self]
    have hI : Complex.I ∈ UHP := by change (0 : ℝ) < Complex.I.im; simp
    let c0 : ℂ := f Complex.I - Q Complex.I
    refine ⟨Fin.cons c0 (fun k : Fin (m + 1) ↦ c k / ((k.val + 1 : ℕ) : ℂ)), fun z hz ↦ ?_⟩
    have hconst : f z - Q z = f Complex.I - Q Complex.I :=
      isOpen_UHP.is_const_of_deriv_eq_zero convex_UHP.isPreconnected hdiff_sub hderiv_sub hz hI
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
    change f z = c0 + Q z
    linear_combination hconst

private theorem tendsto_inv_I_mul_atTop :
    Tendsto (fun y : ℝ ↦ (Complex.I * (y : ℂ))⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change y⁻¹ = ‖(Complex.I * (y : ℂ))⁻¹‖
  rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]

/-- **EB3.** Asymptotic polynomial coefficient uniqueness along `z = i y → i∞`. -/
theorem poly_imag_tendsto_zero_imp_coeff_zero :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ),
      Tendsto (fun y : ℝ ↦ ∑ j : Fin (m + 1), c j * (Complex.I * (y : ℂ)) ^ (m - j.val))
        atTop (𝓝 0) →
      ∀ j : Fin (m + 1), c j = 0
  | 0, c, hlim, j => by
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have hconst : (fun y : ℝ ↦ ∑ k : Fin 1, c k * (Complex.I * (y : ℂ)) ^ (0 - k.val)) =
        fun _ : ℝ ↦ c 0 := by
      funext y; simp
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  | m + 1, c, hlim, j => by
    have hinv_pow : Tendsto (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (m + 1)) atTop (𝓝 0) := by
      simpa using tendsto_inv_I_mul_atTop.pow (m + 1)
    have hprod_zero : Tendsto
        (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (m + 1) *
          ∑ k : Fin (m + 2), c k * (Complex.I * (y : ℂ)) ^ (m + 1 - k.val))
        atTop (𝓝 0) := by
      simpa using hinv_pow.mul hlim
    have htail_lim : Tendsto
        (fun y : ℝ ↦ c 0 + ∑ k : Fin (m + 1), c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
        atTop (𝓝 (c 0)) := by
      have hsum_raw : Tendsto
          (fun y : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))),
            c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
          atTop (𝓝 (∑ _k ∈ (Finset.univ : Finset (Fin (m + 1))), (0 : ℂ))) :=
        tendsto_finsetSum Finset.univ fun (k : Fin (m + 1)) _ ↦ by
          have hp : Tendsto (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero k.val)] using tendsto_inv_I_mul_atTop.pow (k.val + 1)
          simpa using (tendsto_const_nhds (x := c k.succ)).mul hp
      have hsum0 : Tendsto
          (fun y : ℝ ↦ ∑ k : Fin (m + 1), c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
          atTop (𝓝 0) := by
        simpa using hsum_raw
      simpa using (tendsto_const_nhds (x := c 0)).add hsum0
    have hev_eq : (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (m + 1) *
          ∑ k : Fin (m + 2), c k * (Complex.I * (y : ℂ)) ^ (m + 1 - k.val)) =ᶠ[atTop]
        fun y : ℝ ↦ c 0 + ∑ k : Fin (m + 1), c k.succ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hy_ne : Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      set z : ℂ := Complex.I * (y : ℂ)
      congr 1
      · simp only [Fin.val_zero, Nat.sub_zero]
        have hz_inv : z⁻¹ ^ (m + 1) * z ^ (m + 1) = 1 := by
          rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero (m + 1) hy_ne)
        calc z⁻¹ ^ (m + 1) * (c 0 * z ^ (m + 1))
          _ = c 0 * (z⁻¹ ^ (m + 1) * z ^ (m + 1)) := by ring
          _ = c 0 := by rw [hz_inv, mul_one]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : m + 1 - k.succ.val + (k.val + 1) = m + 1 := by
          simp only [Fin.val_succ]; omega
        set r : ℕ := m + 1 - k.succ.val
        have hzr : z⁻¹ ^ r * z ^ r = 1 := by
          rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero r hy_ne)
        have hpow_split : z⁻¹ ^ (m + 1) = z⁻¹ ^ r * z⁻¹ ^ (k.val + 1) := by
          rw [← pow_add, hsub]
        calc z⁻¹ ^ (m + 1) * (c k.succ * z ^ r)
          _ = (z⁻¹ ^ r * z⁻¹ ^ (k.val + 1)) * (c k.succ * z ^ r) := by rw [hpow_split]
          _ = c k.succ * z⁻¹ ^ (k.val + 1) * (z⁻¹ ^ r * z ^ r) := by ring
          _ = c k.succ * z⁻¹ ^ (k.val + 1) := by rw [hzr, mul_one]
    have hc0 : c 0 = 0 := tendsto_nhds_unique (htail_lim.congr' hev_eq.symm) hprod_zero
    cases j using Fin.cases with
    | zero => exact hc0
    | succ k =>
      have hrest : Tendsto
          (fun y : ℝ ↦ ∑ r : Fin (m + 1), c r.succ * (Complex.I * (y : ℂ)) ^ (m - r.val))
          atTop (𝓝 0) := by
        refine hlim.congr fun y ↦ ?_
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      exact poly_imag_tendsto_zero_imp_coeff_zero m (fun r ↦ c r.succ) hrest k

/-- Two degree-`≤ 10` polynomials agreeing on `UHP` have identical coefficients. -/
theorem poly10_eq_of_eqOn_UHP (c d : Fin 11 → ℂ)
    (heq : ∀ z ∈ UHP, (∑ j : Fin 11, c j * z ^ (10 - j.val)) = ∑ j : Fin 11, d j * z ^ (10 - j.val)) :
    c = d := by
  have hlim : Tendsto
      (fun y : ℝ ↦ ∑ j : Fin 11, (c j - d j) * (Complex.I * (y : ℂ)) ^ (10 - j.val))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyU : Complex.I * (y : ℂ) ∈ UHP := by
      change 0 < (Complex.I * (y : ℂ)).im; simp [hy]
    change 0 = _
    rw [← sub_eq_zero.mpr (heq _ hyU), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  ext j
  exact sub_eq_zero.mp (poly_imag_tendsto_zero_imp_coeff_zero 10 (fun k ↦ c k - d k) hlim j)

theorem eichlerPeriod_delta_exists_poly :
    ∃ p : Fin 11 → ℂ, ∀ z ∈ UHP,
      eichlerPeriod10 eichlerG z = ∑ j : Fin 11, p j * z ^ (10 - j.val) := by
  have hg_inv : DifferentiableOn ℂ (fun u : ℂ ↦ eichlerG (-u⁻¹)) UHP := by
    intro u hu
    have hfu : HasDerivAt eichlerG (deriv eichlerG (-u⁻¹)) (-u⁻¹) :=
      (eichlerG_differentiableOn.differentiableAt (isOpen_UHP.mem_nhds (neg_inv_mem_UHP hu))).hasDerivAt
    exact (hfu.comp u (hasDerivAt_neg_inv (uhp_ne_zero hu))).differentiableAt.differentiableWithinAt
  have hP_diff : DifferentiableOn ℂ (eichlerPeriod10 eichlerG) UHP :=
    eichlerG_differentiableOn.sub ((differentiable_id.pow 10).differentiableOn.mul hg_inv)
  obtain ⟨c, hc⟩ := poly_of_iter_deriv_eq_zero 10 hP_diff deriv11_eichlerPeriod_delta
  refine ⟨fun j : Fin 11 ↦ c ⟨10 - j.val, by omega⟩, fun z hz ↦ ?_⟩
  rw [hc z hz]
  refine Finset.sum_nbij (fun k : Fin 11 ↦ (⟨10 - k.val, by omega⟩ : Fin 11)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    have hv := congrArg Fin.val hab; dsimp at hv; ext; omega
  · intro b _
    exact ⟨⟨10 - b.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; dsimp; omega⟩
  · intro k _
    dsimp
    have hsub : 10 - (10 - k.val) = k.val := by omega
    congr 1
    · congr 1; ext; exact hsub.symm
    · rw [hsub]

/-- **EB3.** The unique degree-`≤ 10` polynomial coefficient vector of `eichlerPeriod10 eichlerG`. -/
noncomputable def pVec : Fin 11 → ℂ :=
  Classical.choose eichlerPeriod_delta_exists_poly

/-- **EB3.** `eichlerPeriod10 eichlerG z = ∑_{j=0}^{10} pVec j · z^{10 - j}` for all `z ∈ UHP`. -/
theorem pVec_eval_eq {z : ℂ} (hz : z ∈ UHP) :
    eichlerPeriod10 eichlerG z = ∑ j : Fin 11, pVec j * z ^ (10 - j.val) := by
  unfold pVec
  exact Classical.choose_spec eichlerPeriod_delta_exists_poly z hz

/-! ### EB4: Expansion at `i∞` inside `Re s ≥ 8 > 7` and the basis `(e0C, pVec, conjPVec)` of `W₁₀ ⊗ ℂ` -/

/-- Standard rational period basis vectors `e₀, e₁, e₂` of `W₁₀` (`Fin 11 → ℚ`), cast to `ℂ`. -/
def e0Q : Fin 11 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
def e1Q : Fin 11 → ℚ := ![0, 0, 1, 0, -3, 0, 3, 0, -1, 0, 0]
def e2Q : Fin 11 → ℚ := ![0, 4, 0, -25, 0, 42, 0, -25, 0, 4, 0]

def e0C : Fin 11 → ℂ := fun i ↦ (e0Q i : ℂ)
def e1C : Fin 11 → ℂ := fun i ↦ (e1Q i : ℂ)
def e2C : Fin 11 → ℂ := fun i ↦ (e2Q i : ℂ)

/-- Complex conjugate period vector `conjPVec j = conj (pVec j)`. -/
noncomputable def conjPVec : Fin 11 → ℂ :=
  fun j ↦ starRingEnd ℂ (pVec j)

private theorem sum_fin11 (f : Fin 11 → ℂ) :
    (∑ j : Fin 11, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  abel

private theorem abs_exp_neg_sub_quad_le (x : ℝ) (hx : 0 ≤ x) :
    |Real.exp (-x) - (1 - x + x ^ 2 / 2)| ≤ x ^ 3 / 6 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := hx
  -- Step 1: `1 - t ≤ exp(-t)` on `t ≥ 0`
  have h1 : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ Real.exp (-t) - (1 - t) := by
    intro t ht
    have hmono : MonotoneOn (fun u : ℝ ↦ Real.exp (-u) - (1 - u)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · exact ((Real.differentiable_exp.comp differentiable_neg).sub
          (differentiable_const _ |>.sub differentiable_id)).differentiableOn
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ Real.exp (-v) - (1 - v)) (-Real.exp (-u) + 1) u := by
          have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
            have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
            exact h.congr_deriv (by ring)
          have hp : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
            have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
            exact h.congr_deriv (by ring)
          exact (he.sub hp).congr_deriv (by ring)
        rw [hd.deriv]
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < u from hu])
        linarith
    simpa using hmono h0_mem ht ht
  -- Step 2: `exp(-t) ≤ 1 - t + t² / 2` on `t ≥ 0`
  have h2 : ∀ t ∈ Set.Ici (0 : ℝ), Real.exp (-t) - (1 - t + t ^ 2 / 2) ≤ 0 := by
    intro t ht
    have hanti : AntitoneOn (fun u : ℝ ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)) (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · exact ((Real.differentiable_exp.comp differentiable_neg).sub
          (((differentiable_const _).sub differentiable_id).add
            ((differentiable_id.pow 2).div_const 2))).differentiableOn
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ Real.exp (-v) - (1 - v + v ^ 2 / 2))
            (-Real.exp (-u) + (1 - u)) u := by
          have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u :=
            ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
          have hq1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u :=
            ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
          have hq2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u :=
            ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
          exact (he.sub (hq1.add hq2)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [h1 u (le_of_lt hu)]
    simpa using hanti h0_mem ht ht
  -- Step 3: `1 - t + t² / 2 - t³ / 6 ≤ exp(-t)` on `t ≥ 0`
  have h3 : 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
    have hmono3 : MonotoneOn (fun u : ℝ ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · exact ((Real.differentiable_exp.comp differentiable_neg).sub
          ((((differentiable_const _).sub differentiable_id).add
            ((differentiable_id.pow 2).div_const 2)).sub
            ((differentiable_id.pow 3).div_const 6))).differentiableOn
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ Real.exp (-v) - (1 - v + v ^ 2 / 2 - v ^ 3 / 6))
            (-(Real.exp (-u) - (1 - u + u ^ 2 / 2))) u := by
          have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u :=
            ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
          have hq1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u :=
            ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
          have hq2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u :=
            ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
          have hq3 : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 6) (u ^ 2 / 2) u :=
            ((hasDerivAt_pow 3 u).div_const 6).congr_deriv (by ring)
          exact (he.sub ((hq1.add hq2).sub hq3)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [h2 u (le_of_lt hu)]
    simpa using hmono3 h0_mem hx_mem hx
  have h2x := h2 x hx_mem
  rw [abs_le]
  constructor <;> linarith

private theorem hasSum_tau_inv_pow (m : ℕ) (hm : 8 ≤ m) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else tau n * ((n : ℂ)⁻¹) ^ m) (LDelta (m : ℂ)) := by
  have h7 : (7 : ℝ) < ((m : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast (show 7 < m by omega)
  have hl : LSeries tau (m : ℂ) = LDelta (m : ℂ) := LSeries_tau_eq_L h7
  unfold LSeries at hl
  rw [← hl]
  refine (tau_summable h7).hasSum.congr_fun fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ifNeg hn.ne', LSeries.term_of_ne_zero hn.ne', Complex.cpow_natCast, div_eq_mul_inv, inv_pow]

/-- **EB4.** The top three coefficients `(pVec 0, pVec 1, pVec 2)` of `eichlerPeriod10 eichlerG`. -/
theorem pVec_top_three :
    pVec 0 = -LDelta 11 ∧
    pVec 1 = 2 * Real.pi * Complex.I * LDelta 10 ∧
    pVec 2 = 2 * (Real.pi : ℂ) ^ 2 * LDelta 9 := by
  have hs11 := hasSum_tau_inv_pow 11 (by omega)
  have hs10 := hasSum_tau_inv_pow 10 (by omega)
  have hs9 := hasSum_tau_inv_pow 9 (by omega)
  have hs8_norm := (hasSum_tau_inv_pow 8 (by omega)).summable.norm
  set C8 : ℝ := ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else tau n * ((n : ℂ)⁻¹) ^ 8‖
  set C1 : ℝ := ∑' n : ℕ, (2 * Real.pi) ^ 0 * ‖tau n * Function.Periodic.qParam 1 (Complex.I * (1 : ℂ)) ^ n‖
  have hC8_nonneg : 0 ≤ C8 := tsum_nonneg fun _ ↦ norm_nonneg _
  have hC1_nonneg : 0 ≤ C1 := tsum_nonneg fun _ ↦ by positivity
  have hasymp : ∀ y : ℝ, 1 ≤ y →
      ‖eichlerPeriod10 eichlerG (Complex.I * (y : ℂ)) -
        ((-LDelta 11) * (Complex.I * (y : ℂ)) ^ 10 +
          (2 * Real.pi * Complex.I * LDelta 10) * (Complex.I * (y : ℂ)) ^ 9 +
          (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) * (Complex.I * (y : ℂ)) ^ 8)‖ ≤
        C1 + ((2 * Real.pi) ^ 3 / 6 * C8) * y ^ 7 := by
    intro y hy1
    have hy : 0 < y := by linarith
    have hyU : Complex.I * (y : ℂ) ∈ UHP := by change 0 < (Complex.I * (y : ℂ)).im; simp [hy]
    have hinv_eq : -(Complex.I * (y : ℂ))⁻¹ = Complex.I * ((y⁻¹ : ℝ) : ℂ) := by
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      push_cast; field_simp [hy0]; rw [Complex.I_sq]
    have hpow10 : (Complex.I * (y : ℂ)) ^ 10 = -((y : ℂ) ^ 10) := by
      rw [mul_pow, show Complex.I ^ 10 = -1 by norm_num]; ring
    have hpow9 : (2 * (Real.pi : ℂ) * Complex.I * LDelta 10) * (Complex.I * (y : ℂ)) ^ 9 =
        -2 * (Real.pi : ℂ) * LDelta 10 * (y : ℂ) ^ 9 := by
      rw [mul_pow, show Complex.I ^ 9 = Complex.I by norm_num]
      calc (2 * (Real.pi : ℂ) * Complex.I * LDelta 10) * (Complex.I * (y : ℂ) ^ 9)
        _ = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * LDelta 10 * (y : ℂ) ^ 9 := by ring
        _ = -2 * (Real.pi : ℂ) * LDelta 10 * (y : ℂ) ^ 9 := by rw [Complex.I_mul_I]; ring
    have hpow8 : (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) * (Complex.I * (y : ℂ)) ^ 8 =
        2 * (Real.pi : ℂ) ^ 2 * LDelta 9 * (y : ℂ) ^ 8 := by
      rw [mul_pow, show Complex.I ^ 8 = 1 by norm_num]; ring
    have hP_split : eichlerPeriod10 eichlerG (Complex.I * (y : ℂ)) =
        eichlerG (Complex.I * (y : ℂ)) + (y : ℂ) ^ 10 * eichlerG (Complex.I * ((y⁻¹ : ℝ) : ℂ)) := by
      unfold eichlerPeriod10
      rw [hpow10, hinv_eq]; ring
    have hg_le : ‖eichlerG (Complex.I * (y : ℂ))‖ ≤ C1 := by
      have him_ge : (1 : ℝ) ≤ (Complex.I * (y : ℂ)).im := by simp [hy1]
      exact norm_tsum_le_tsum_norm ((summable_delta_bound 0 one_pos).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ eichlerTerm_norm_le 0 n him_ge) |>.trans
        (Summable.tsum_le_tsum (fun n ↦ eichlerTerm_norm_le 0 n him_ge)
          ((summable_delta_bound 0 one_pos).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            fun n ↦ eichlerTerm_norm_le 0 n him_ge) (summable_delta_bound 0 one_pos))
    have hyinv_pos : 0 < y⁻¹ := inv_pos.mpr hy
    have hyinv_U : Complex.I * ((y⁻¹ : ℝ) : ℂ) ∈ UHP := by
      change 0 < (Complex.I * ((y⁻¹ : ℝ) : ℂ)).im; simp [hyinv_pos]
    have hg_inv_sum := hasSum_eichlerSeries 0 hyinv_U
    have hquad_sum : HasSum (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else
          tau n * ((n : ℂ)⁻¹) ^ 11 * ((1 - (2 * Real.pi * (n : ℝ) / y) +
            (2 * Real.pi * (n : ℝ) / y) ^ 2 / 2 : ℝ) : ℂ))
        (LDelta 11 - (2 * (Real.pi : ℂ) / (y : ℂ)) * LDelta 10 +
          (2 * (Real.pi : ℂ) ^ 2 / (y : ℂ) ^ 2) * LDelta 9) := by
      have hcomb := (hs11.sub (hs10.mul_left (2 * (Real.pi : ℂ) / (y : ℂ)))).add
        (hs9.mul_left (2 * (Real.pi : ℂ) ^ 2 / (y : ℂ) ^ 2))
      refine hcomb.congr_fun fun n ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ifNeg hn.ne', ifNeg hn.ne', ifNeg hn.ne', ifNeg hn.ne']
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        push_cast
        have h10 : ((n : ℂ)⁻¹) ^ 10 = (n : ℂ) * ((n : ℂ)⁻¹) ^ 11 := by
          have hadd : (11 : ℕ) = 1 + 10 := rfl
          rw [hadd, pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        have h9 : ((n : ℂ)⁻¹) ^ 9 = (n : ℂ) ^ 2 * ((n : ℂ)⁻¹) ^ 11 := by
          have hadd : (11 : ℕ) = 2 + 9 := rfl
          rw [hadd, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_mul]
        rw [h10, h9]
        ring
    have hdiff_sum := hg_inv_sum.sub hquad_sum
    have hrem_le : ‖eichlerG (Complex.I * ((y⁻¹ : ℝ) : ℂ)) -
        (LDelta 11 - (2 * (Real.pi : ℂ) / (y : ℂ)) * LDelta 10 +
          (2 * (Real.pi : ℂ) ^ 2 / (y : ℂ) ^ 2) * LDelta 9)‖ ≤
        ((2 * Real.pi) ^ 3 / 6 / y ^ 3) * C8 := by
      unfold eichlerG
      rw [← hdiff_sum.tsum_eq]
      have hterm_le : ∀ n : ℕ,
          ‖eichlerCoeff 0 n * Function.Periodic.qParam 1 (Complex.I * ((y⁻¹ : ℝ) : ℂ)) ^ n -
            (if n = 0 then (0 : ℂ) else
              tau n * ((n : ℂ)⁻¹) ^ 11 * ((1 - (2 * Real.pi * (n : ℝ) / y) +
                (2 * Real.pi * (n : ℝ) / y) ^ 2 / 2 : ℝ) : ℂ))‖ ≤
            ((2 * Real.pi) ^ 3 / 6 / y ^ 3) *
              ‖if n = 0 then (0 : ℂ) else tau n * ((n : ℂ)⁻¹) ^ 8‖ := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [eichlerCoeff]
        · unfold eichlerCoeff
          rw [ifNeg hn.ne', ifNeg hn.ne', ifNeg hn.ne']
          simp only [Nat.sub_zero, pow_zero, mul_one]
          have hqp : Function.Periodic.qParam 1 (Complex.I * ((y⁻¹ : ℝ) : ℂ)) ^ n =
              (Real.exp (-2 * Real.pi * (n : ℝ) / y) : ℂ) := by
            rw [qParam_one_pow, Complex.ofReal_exp]
            congr 1; push_cast
            calc 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Complex.I * ((y : ℂ))⁻¹)
              _ = (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)⁻¹) := by ring
              _ = -2 * (Real.pi : ℂ) * (n : ℂ) / (y : ℂ) := by rw [Complex.I_mul_I, div_eq_mul_inv]; ring
          rw [hqp, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hx_nonneg : 0 ≤ 2 * Real.pi * (n : ℝ) / y := by positivity
          have hexp_eq : Real.exp (-2 * Real.pi * (n : ℝ) / y) = Real.exp (-(2 * Real.pi * (n : ℝ) / y)) := by
            congr 1; ring
          rw [hexp_eq]
          have hbd := abs_exp_neg_sub_quad_le (2 * Real.pi * (n : ℝ) / y) hx_nonneg
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          calc ‖tau n * ((n : ℂ)⁻¹) ^ 11‖ *
              |Real.exp (-(2 * Real.pi * (n : ℝ) / y)) -
                (1 - 2 * Real.pi * (n : ℝ) / y + (2 * Real.pi * (n : ℝ) / y) ^ 2 / 2)|
            _ ≤ ‖tau n * ((n : ℂ)⁻¹) ^ 11‖ * ((2 * Real.pi * (n : ℝ) / y) ^ 3 / 6) :=
              mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
            _ = ((2 * Real.pi) ^ 3 / 6 / y ^ 3) * (‖tau n‖ * ((n : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ 3)) := by
              rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]; ring
            _ = ((2 * Real.pi) ^ 3 / 6 / y ^ 3) * ‖tau n * ((n : ℂ)⁻¹) ^ 8‖ := by
              rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              congr 2
              field_simp [hn_pos.ne']
      have hdom := hs8_norm.mul_left ((2 * Real.pi) ^ 3 / 6 / y ^ 3)
      exact (norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans
        ((Summable.tsum_le_tsum hterm_le (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hdom).trans
          (by rw [tsum_mul_left]))
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have htarget : (-LDelta 11) * (Complex.I * (y : ℂ)) ^ 10 +
          (2 * Real.pi * Complex.I * LDelta 10) * (Complex.I * (y : ℂ)) ^ 9 +
          (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) * (Complex.I * (y : ℂ)) ^ 8 =
        (y : ℂ) ^ 10 * (LDelta 11 - (2 * (Real.pi : ℂ) / (y : ℂ)) * LDelta 10 +
          (2 * (Real.pi : ℂ) ^ 2 / (y : ℂ) ^ 2) * LDelta 9) := by
      rw [hpow10, hpow9, hpow8]
      field_simp [hy0]
      ring
    rw [hP_split, htarget]
    have hsplit_norm : eichlerG (Complex.I * (y : ℂ)) + (y : ℂ) ^ 10 * eichlerG (Complex.I * ((y⁻¹ : ℝ) : ℂ)) -
        (y : ℂ) ^ 10 * (LDelta 11 - (2 * (Real.pi : ℂ) / (y : ℂ)) * LDelta 10 +
          (2 * (Real.pi : ℂ) ^ 2 / (y : ℂ) ^ 2) * LDelta 9) =
        eichlerG (Complex.I * (y : ℂ)) + (y : ℂ) ^ 10 *
          (eichlerG (Complex.I * ((y⁻¹ : ℝ) : ℂ)) -
            (LDelta 11 - (2 * (Real.pi : ℂ) / (y : ℂ)) * LDelta 10 +
              (2 * (Real.pi : ℂ) ^ 2 / (y : ℂ) ^ 2) * LDelta 9)) := by ring
    rw [hsplit_norm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]
    have hy_mul : y ^ 10 * (((2 * Real.pi) ^ 3 / 6 / y ^ 3) * C8) =
        ((2 * Real.pi) ^ 3 / 6 * C8) * y ^ 7 := by
      field_simp [hy.ne']
    linarith [hg_le, hy_mul, mul_le_mul_of_nonneg_left hrem_le (pow_nonneg hy.le 10)]
  let d : Fin 3 → ℂ :=
    ![pVec 0 - (-LDelta 11),
      pVec 1 - 2 * Real.pi * Complex.I * LDelta 10,
      pVec 2 - 2 * (Real.pi : ℂ) ^ 2 * LDelta 9]
  have hd_tendsto : Tendsto
      (fun y : ℝ ↦ ∑ j : Fin 3, d j * (Complex.I * (y : ℂ)) ^ (2 - j.val))
      atTop (𝓝 0) := by
    have hfull_div : Tendsto
        (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ 8 *
          (eichlerPeriod10 eichlerG (Complex.I * (y : ℂ)) -
            ((-LDelta 11) * (Complex.I * (y : ℂ)) ^ 10 +
              (2 * Real.pi * Complex.I * LDelta 10) * (Complex.I * (y : ℂ)) ^ 9 +
              (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) * (Complex.I * (y : ℂ)) ^ 8)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_zero : Tendsto (fun y : ℝ ↦ C1 * y⁻¹ ^ 8 + ((2 * Real.pi) ^ 3 / 6 * C8) * y⁻¹)
          atTop (𝓝 0) := by
        have hzero : (0 : ℝ) = C1 * 0 ^ 8 + ((2 * Real.pi) ^ 3 / 6 * C8) * 0 := by norm_num
        rw [hzero]
        exact (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 8)).add
          (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun _ _ ↦ norm_nonneg _) ?_ hbound_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
      have hy : 0 < y := by linarith
      rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hy.le]
      calc y⁻¹ ^ 8 * ‖eichlerPeriod10 eichlerG (Complex.I * (y : ℂ)) -
            ((-LDelta 11) * (Complex.I * (y : ℂ)) ^ 10 +
              (2 * Real.pi * Complex.I * LDelta 10) * (Complex.I * (y : ℂ)) ^ 9 +
              (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) * (Complex.I * (y : ℂ)) ^ 8)‖
        _ ≤ y⁻¹ ^ 8 * (C1 + ((2 * Real.pi) ^ 3 / 6 * C8) * y ^ 7) :=
          mul_le_mul_of_nonneg_left (hasymp y hy1) (by positivity)
        _ = C1 * y⁻¹ ^ 8 + ((2 * Real.pi) ^ 3 / 6 * C8) * y⁻¹ := by
          field_simp [hy.ne']
    have htail_zero : Tendsto
        (fun y : ℝ ↦ ∑ k : Fin 8, pVec ⟨k.val + 3, by omega⟩ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
        atTop (𝓝 0) := by
      have hraw : Tendsto
          (fun y : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin 8)),
            pVec ⟨k.val + 3, by omega⟩ * ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1))
          atTop (𝓝 (∑ _k ∈ (Finset.univ : Finset (Fin 8)), (0 : ℂ))) :=
        tendsto_finsetSum Finset.univ fun (k : Fin 8) _ ↦ by
          have hp : Tendsto (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ (k.val + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero k.val)] using tendsto_inv_I_mul_atTop.pow (k.val + 1)
          simpa using tendsto_const_nhds.mul hp
      simpa using hraw
    have hdiff0 := hfull_div.sub htail_zero
    rw [sub_zero] at hdiff0
    refine hdiff0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyU : Complex.I * (y : ℂ) ∈ UHP := by change 0 < (Complex.I * (y : ℂ)).im; simp [hy]
    rw [pVec_eval_eq hyU, sum_fin11]
    set z : ℂ := Complex.I * (y : ℂ)
    have hz : z ≠ 0 := uhp_ne_zero hyU
    simp only [Fin.sum_univ_eight, Fin.sum_univ_three]
    dsimp [d]
    field_simp [hz]
    ring
  have hd0 := poly_imag_tendsto_zero_imp_coeff_zero 2 d hd_tendsto 0
  have hd1 := poly_imag_tendsto_zero_imp_coeff_zero 2 d hd_tendsto 1
  have hd2 := poly_imag_tendsto_zero_imp_coeff_zero 2 d hd_tendsto 2
  dsimp [d] at hd0 hd1 hd2
  exact ⟨sub_eq_zero.mp hd0, sub_eq_zero.mp hd1, sub_eq_zero.mp hd2⟩

/-- **EB4.** `pVec` lies in `Span_ℂ(e₀, e₁, e₂)` with exact `L(Δ, 9), L(Δ, 10), L(Δ, 11)` coordinates. -/
theorem pVec_basis_expansion :
    pVec = (-LDelta 11) • e0C + (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) • e1C +
      ((Real.pi * Complex.I / 2) * LDelta 10) • e2C := by
  have hrel : ∀ z ∈ UHP,
      let P := fun w : ℂ ↦ ∑ j : Fin 11, pVec j * w ^ (10 - j.val)
      P z + z ^ 10 * P (-z⁻¹) = 0 ∧
      P z + z ^ 10 * P ((z - 1) / z) + (z - 1) ^ 10 * P (-(z - 1)⁻¹) = 0 := by
    intro z hz
    have h := eichler_slash_period_relations_of_periodic eichlerG
      (fun w _ ↦ eichlerG_periodic w) hz
    have h1 := pVec_eval_eq hz
    have h2 := pVec_eval_eq (neg_inv_mem_UHP hz)
    have hz1 : z - 1 ∈ UHP := by change 0 < (z - 1).im; change 0 < z.im at hz; simpa using hz
    have huz : (z - 1) / z ∈ UHP := by
      have hz_ne : z ≠ 0 := uhp_ne_zero hz
      have heq : (z - 1) / z = -z⁻¹ + 1 := by field_simp [hz_ne]; ring
      rw [heq]
      have hi := neg_inv_mem_UHP hz
      change 0 < (-z⁻¹ + 1).im; change 0 < (-z⁻¹).im at hi; simpa using hi
    have h3 := pVec_eval_eq huz
    have h4 := pVec_eval_eq (neg_inv_mem_UHP hz1)
    dsimp at h ⊢
    rw [← h1, ← h2, ← h3, ← h4]
    exact h
  let dVec : Fin 11 → ℂ :=
    pVec - (pVec 0 • e0C + pVec 2 • e1C + (pVec 1 / 4) • e2C)
  have hd_S : ∀ z ∈ UHP,
      let Q := fun w : ℂ ↦ ∑ j : Fin 11, dVec j * w ^ (10 - j.val)
      Q z + z ^ 10 * Q (-z⁻¹) = 0 ∧
      Q z + z ^ 10 * Q ((z - 1) / z) + (z - 1) ^ 10 * Q (-(z - 1)⁻¹) = 0 := by
    intro z hz
    have hp := hrel z hz
    have hz_ne : z ≠ 0 := uhp_ne_zero hz
    have hz1_uhp : z - 1 ∈ UHP := by change 0 < (z - 1).im; change 0 < z.im at hz; simpa using hz
    have hz1_ne : z - 1 ≠ 0 := uhp_ne_zero hz1_uhp
    dsimp at hp ⊢
    constructor
    · linear_combination hp.1 - (by
        simp only [sum_fin11, dVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          e0C, e1C, e2C, e0Q, e1Q, e2Q]
        dsimp
        field_simp [hz_ne]
        ring :
        ((∑ j : Fin 11, pVec j * z ^ (10 - j.val)) +
          z ^ 10 * ∑ j : Fin 11, pVec j * (-z⁻¹) ^ (10 - j.val)) -
        ((∑ j : Fin 11, dVec j * z ^ (10 - j.val)) +
          z ^ 10 * ∑ j : Fin 11, dVec j * (-z⁻¹) ^ (10 - j.val)) = 0)
    · linear_combination hp.2 - (by
        simp only [sum_fin11, dVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          e0C, e1C, e2C, e0Q, e1Q, e2Q]
        dsimp
        field_simp [hz_ne, hz1_ne]
        ring :
        ((∑ j : Fin 11, pVec j * z ^ (10 - j.val)) +
          z ^ 10 * (∑ j : Fin 11, pVec j * ((z - 1) / z) ^ (10 - j.val)) +
          (z - 1) ^ 10 * ∑ j : Fin 11, pVec j * (-(z - 1)⁻¹) ^ (10 - j.val)) -
        ((∑ j : Fin 11, dVec j * z ^ (10 - j.val)) +
          z ^ 10 * (∑ j : Fin 11, dVec j * ((z - 1) / z) ^ (10 - j.val)) +
          (z - 1) ^ 10 * ∑ j : Fin 11, dVec j * (-(z - 1)⁻¹) ^ (10 - j.val)) = 0)
  have hd_sym : (fun j : Fin 11 ↦ dVec j + (-1 : ℂ) ^ j.val * dVec ⟨10 - j.val, by omega⟩) = 0 := by
    apply poly10_eq_of_eqOn_UHP _ 0
    intro z hz
    have h1 := (hd_S z hz).1
    dsimp only at h1
    have hz_ne : z ≠ 0 := uhp_ne_zero hz
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [← h1, sum_fin11, sum_fin11, sum_fin11]
    dsimp
    field_simp [hz_ne]
    ring
  have hd0 : dVec 0 = 0 := by
    simp only [dVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0C, e1C, e2C, e0Q, e1Q, e2Q]
    dsimp; ring
  have hd1 : dVec 1 = 0 := by
    simp only [dVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0C, e1C, e2C, e0Q, e1Q, e2Q]
    dsimp; ring
  have hd2 : dVec 2 = 0 := by
    simp only [dVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0C, e1C, e2C, e0Q, e1Q, e2Q]
    dsimp; ring
  have hd10 : dVec 10 = 0 := by
    have h := congrFun hd_sym 0; dsimp at h; rw [hd0] at h; linear_combination h
  have hd9 : dVec 9 = 0 := by
    have h := congrFun hd_sym 1; dsimp at h; rw [hd1] at h; linear_combination -h
  have hd8 : dVec 8 = 0 := by
    have h := congrFun hd_sym 2; dsimp at h; rw [hd2] at h; linear_combination h
  have hd7 : dVec 7 = dVec 3 := by
    have h := congrFun hd_sym 3; dsimp at h; linear_combination -h
  have hd6 : dVec 6 = -dVec 4 := by
    have h := congrFun hd_sym 4; dsimp at h; norm_num at h; linear_combination h
  let u3 : Fin 11 → ℂ := ![
    2 * dVec 3 + dVec 5,
    -10 * dVec 3 - 2 * dVec 4 - 5 * dVec 5,
    24 * dVec 3 + 9 * dVec 4 + 10 * dVec 5,
    -36 * dVec 3 - 16 * dVec 4 - 10 * dVec 5,
    42 * dVec 3 + 14 * dVec 4 + 5 * dVec 5,
    -42 * dVec 3 - dVec 5,
    42 * dVec 3 - 14 * dVec 4 + 5 * dVec 5,
    -36 * dVec 3 + 16 * dVec 4 - 10 * dVec 5,
    24 * dVec 3 - 9 * dVec 4 + 10 * dVec 5,
    -10 * dVec 3 + 2 * dVec 4 - 5 * dVec 5,
    2 * dVec 3 + dVec 5]
  have hu3 : u3 = 0 := by
    apply poly10_eq_of_eqOn_UHP u3 0
    intro z hz
    have hU := (hd_S z hz).2
    dsimp at hU
    simp only [sum_fin11, hd0, hd1, hd2, hd6, hd7, hd8, hd9, hd10] at hU
    have hz_ne : z ≠ 0 := uhp_ne_zero hz
    have hz1_uhp : z - 1 ∈ UHP := by change 0 < (z - 1).im; change 0 < z.im at hz; simpa using hz
    have hz1_ne : z - 1 ≠ 0 := uhp_ne_zero hz1_uhp
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [← hU, sum_fin11]
    dsimp [u3]
    field_simp [hz_ne, hz1_ne]
    ring
  have ht0 : 2 * dVec 3 + dVec 5 = 0 := congrFun hu3 0
  have ht1 : -10 * dVec 3 - 2 * dVec 4 - 5 * dVec 5 = 0 := congrFun hu3 1
  have ht2 : 24 * dVec 3 + 9 * dVec 4 + 10 * dVec 5 = 0 := congrFun hu3 2
  have hd4 : dVec 4 = 0 := by linear_combination -(5 / 2 : ℂ) * ht0 - (1 / 2 : ℂ) * ht1
  have hd3 : dVec 3 = 0 := by
    rw [hd4] at ht2
    linear_combination (1 / 4 : ℂ) * ht2 - (5 / 2 : ℂ) * ht0
  have hd5 : dVec 5 = 0 := by linear_combination ht0 - 2 * hd3
  have hdVec_zero : ∀ i : Fin 11, dVec i = 0 := by
    have huniv : ∀ i : Fin 11,
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
      decide
    intro i
    rcases huniv i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
    · rw [hd6, hd4, neg_zero]
    · rw [hd7, hd3]
    · exact hd8
    · exact hd9
    · exact hd10
  obtain ⟨hp0, hp1, hp2⟩ := pVec_top_three
  ext i
  have hdi := sub_eq_zero.mp (hdVec_zero i)
  rw [hdi, hp0, hp1, hp2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **EB4.** Coordinate matrix of `(e0C, pVec, conjPVec)` in the basis `(e0C, e1C, e2C)` of `W₁₀ ⊗ ℂ`. -/
noncomputable def periodBasisMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -LDelta 11, -LDelta 11;
     0, 2 * (Real.pi : ℂ) ^ 2 * LDelta 9, 2 * (Real.pi : ℂ) ^ 2 * LDelta 9;
     0, (Real.pi * Complex.I / 2) * LDelta 10, -((Real.pi * Complex.I / 2) * LDelta 10)]

/-- **EB4.** `conjPVec` expands in `(e0C, e1C, e2C)` as the third column of `periodBasisMat`. -/
theorem conjPVec_basis_expansion :
    conjPVec = (-LDelta 11) • e0C + (2 * (Real.pi : ℂ) ^ 2 * LDelta 9) • e1C +
      (-((Real.pi * Complex.I / 2) * LDelta 10)) • e2C := by
  have hc9 : starRingEnd ℂ (LDelta 9) = LDelta 9 :=
    Complex.conj_eq_iff_im.mpr (by simpa only [Complex.ofReal_ofNat] using LDelta_gt_seven_im_zero 9 (by norm_num))
  have hc10 : starRingEnd ℂ (LDelta 10) = LDelta 10 :=
    Complex.conj_eq_iff_im.mpr (by simpa only [Complex.ofReal_ofNat] using LDelta_gt_seven_im_zero 10 (by norm_num))
  have hc11 : starRingEnd ℂ (LDelta 11) = LDelta 11 :=
    Complex.conj_eq_iff_im.mpr (by simpa only [Complex.ofReal_ofNat] using LDelta_gt_seven_im_zero 11 (by norm_num))
  ext i
  unfold conjPVec
  rw [congrFun pVec_basis_expansion i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg, map_div₀,
    map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hc9, hc10, hc11,
    e0C, e1C, e2C, map_ratCast]
  ring

/-- **EB4.** `periodBasisMat.det = -2 * π³ * I * LDelta 9 * LDelta 10 ≠ 0`. -/
theorem periodBasisMat_det_and_ne_zero :
    periodBasisMat.det = -2 * (Real.pi : ℂ) ^ 3 * Complex.I * LDelta 9 * LDelta 10 ∧
    periodBasisMat.det ≠ 0 := by
  have hdet : periodBasisMat.det = -2 * (Real.pi : ℂ) ^ 3 * Complex.I * LDelta 9 * LDelta 10 := by
    unfold periodBasisMat
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  obtain ⟨h9, h10, _⟩ := LDelta_nine_ten_eleven_ne_zero
  have hpi : (Real.pi : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) h9) h10

end Aperanton.EichlerBridgeTwelve

#print axioms Aperanton.EichlerBridgeTwelve.delta_imag_eq_ofReal
#print axioms Aperanton.EichlerBridgeTwelve.deltaReal_pos
#print axioms Aperanton.EichlerBridgeTwelve.lambdaDelta_real_im_zero_and_re_pos
#print axioms Aperanton.EichlerBridgeTwelve.LDelta_real_ne_zero
#print axioms Aperanton.EichlerBridgeTwelve.eichlerG_differentiableOn
#print axioms Aperanton.EichlerBridgeTwelve.deriv11_eichlerG
#print axioms Aperanton.EichlerBridgeTwelve.eichlerG_hecke_inf
#print axioms Aperanton.EichlerBridgeTwelve.bol_identity_uhp
#print axioms Aperanton.EichlerBridgeTwelve.deriv11_eichlerPeriod_delta
#print axioms Aperanton.EichlerBridgeTwelve.pVec_eval_eq
#print axioms Aperanton.EichlerBridgeTwelve.pVec_top_three
#print axioms Aperanton.EichlerBridgeTwelve.pVec_basis_expansion
#print axioms Aperanton.EichlerBridgeTwelve.conjPVec_basis_expansion
#print axioms Aperanton.EichlerBridgeTwelve.periodBasisMat_det_and_ne_zero
