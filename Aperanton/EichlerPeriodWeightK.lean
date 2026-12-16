/-
  Aperanton/EichlerPeriodWeightK.lean

  THE EICHLER SERIES AND THE PERIOD POLYNOMIAL OF A CUSP FORM OF LEVEL ONE, AT EVERY WEIGHT.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 63, items EK1 to EK5, staked at 04c156144a before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.  `k` a natural number, `f` a modular form of weight `k` for `SL₂(ℤ)`, `a n` its
  coefficients (`coeffSeq f n`).
    EK1  `eichlerInt f z = Σ_{n ≥ 1} a n · n^{-(k-1)} · e^{2πinz}`: it converges for `Im z > 0`
         (`summable_eichSeries`), it is holomorphic there (`eichlerInt_differentiableOn`), it has period one
         (`eichlerInt_periodic`), and for a cusp form its `(k-1)`-th derivative is `(2πi)^{k-1} f`
         (`deriv_iter_eichlerInt_cusp`).
    EK2  From here the weight is written `m + 2`.  `periodFun f z = eichlerInt f z − z^m · eichlerInt f (−1/z)`;
         for a cusp form it is, on the upper half plane, the polynomial `Σ_j periodVec f j · z^{m−j}`
         (`periodFun_eq`), and `periodVec f : Fin (m + 1) → ℂ` is the only vector with that property
         (`periodVec_unique`).  `periodVec f` is defined for every form, and is zero where no polynomial exists.
    EK3  For a cusp form of weight `k`, `Σ_n a n · n^{-s}` converges absolutely at every natural `s` with
         `k + 2 < 2s` (`summable_coeff_mul_inv_pow`); and for `2M + 2 < m`,
         `periodVec f M = −((−2πi)^M / M!) · Σ_n a n · n^{−(m+1−M)}` (`periodVec_top`).
    EK4  The two relations of a period polynomial, for `g(z) − z^{r+r} g(−1/z)` with `g` of period one and an
         EVEN exponent `r + r` (`period_relations_of_periodic`), and for `periodFun f` at the weight `r + r + 2`
         (`periodFun_relations`).
    EK5  `periodVec (f + g) = periodVec f + periodVec g` and `periodVec (c • f) = c • periodVec f`, for cusp
         forms (`periodVec_add`, `periodVec_smul`).

  HOW EK3 IS PROVED.  On `z = iy`: the period function less the claimed top part is the Eichler series at `iy`
  less `(iy)^m` times `Σ_n a n · n^{−(m+1)} · (e^{−x} − Σ_{j ≤ M} (−x)^j / j!)` at `x = 2πn/y`
  (`eichlerInt_I_inv_eq`).  For `x ≥ 0` the remainder of the exponential is at most `x^{M+1}/(M+1)!` and at
  most `2·x^M/M!` (`abs_expTail_le`, `abs_expTail_le_two`), so `y^M` times the series of the remainders tends
  to zero by dominated convergence (`tendsto_pow_mul_tail`); the Eichler series is bounded on `iy`, `y ≥ 1`
  (`norm_eichlerInt_I_mul_le`); and a polynomial that is `o(y^{m−M})` on the imaginary axis has its `M + 1`
  top coefficients zero (`top_coeff_of_tendsto`).

  NOT IN THIS FILE: the Hecke operators on `periodVec`, the independence of the periods, the trace formula.

  The weight-twelve statements of this kind are in `EichlerBridgeTwelve` (desk agy-r2), for `Δ`; this file follows
  their proofs with the weight and the form as parameters, and proves EK3 at every index of its range (the
  weight-twelve module states three).  Textbook mathematics (Eichler 1957; Kohnen and Zagier 1984 for the
  coefficients), W = 0.
-/
module

public import Mathlib
public import Aperanton.EichlerBridgeTwelve

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.EichlerPeriodWeightK

open Complex Finset Filter Set Topology UpperHalfPlane ModularForm
open scoped MatrixGroups
open Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen
open Aperanton.EichlerBridgeTwelve (UHP isOpen_UHP convex_UHP uhp_ne_zero neg_inv_mem_UHP
  bol_identity_uhp poly_imag_tendsto_zero_imp_coeff_zero)

noncomputable section

/-! ### A. Two lemmas on `e^{2πinz}` -/

theorem qParam_one_pow (z : ℂ) (n : ℕ) :
    Function.Periodic.qParam 1 z ^ n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem norm_exp_two_pi_I_mul (n : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-! ### B. EK1: the Eichler series and its derivatives -/

variable {k : ℕ}

/-- The `n`-th coefficient of the `j`-th derivative of the Eichler series of `f`. -/
def eichCoeff (f : ModularForm 𝒮ℒ (k : ℤ)) (j n : ℕ) : ℂ :=
  if n = 0 then 0
  else coeffSeq f n * ((n : ℂ)⁻¹) ^ (k - 1 - j) * (2 * Real.pi * Complex.I) ^ j

/-- The series `Σ_{n ≥ 1} a n · n^{-(k-1-j)} · (2πi)^j · e^{2πinz}`. -/
def eichSeries (f : ModularForm 𝒮ℒ (k : ℤ)) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, eichCoeff f j n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- **EK1, the Eichler series** `Σ_{n ≥ 1} a n · n^{-(k-1)} · e^{2πinz}`. -/
def eichlerInt (f : ModularForm 𝒮ℒ (k : ℤ)) : ℂ → ℂ := eichSeries f 0

theorem eichTerm_norm_le (f : ModularForm 𝒮ℒ (k : ℤ)) (j n : ℕ) {z : ℂ} {δ : ℝ} (hδz : δ ≤ z.im) :
    ‖eichCoeff f j n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ ≤
      (2 * Real.pi) ^ j * ‖coeffSeq f n * Function.Periodic.qParam 1 (Complex.I * (δ : ℂ)) ^ n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [eichCoeff, ↓reduceIte, zero_mul, norm_zero]
    positivity
  · unfold eichCoeff
    rw [ite_eq_right hn.ne', norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast,
      norm_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_two, norm_exp_two_pi_I_mul, qParam_one_pow, norm_mul,
      norm_exp_two_pi_I_mul]
    have him : (Complex.I * (δ : ℂ)).im = δ := by simp
    rw [him]
    have hinv_le : ((n : ℝ)⁻¹) ^ (k - 1 - j) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
    have hexp_le : Real.exp (-2 * Real.pi * (n : ℝ) * z.im) ≤
        Real.exp (-2 * Real.pi * (n : ℝ) * δ) := by
      have hc : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖coeffSeq f n‖ * ((n : ℝ)⁻¹) ^ (k - 1 - j) * (2 * Real.pi) ^ j *
          Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
        ≤ ‖coeffSeq f n‖ * 1 * (2 * Real.pi) ^ j * Real.exp (-2 * Real.pi * (n : ℝ) * δ) := by
          gcongr
      _ = (2 * Real.pi) ^ j * (‖coeffSeq f n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * δ)) := by ring

theorem summable_coeff_bound (f : ModularForm 𝒮ℒ (k : ℤ)) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ (2 * Real.pi) ^ j *
      ‖coeffSeq f n * Function.Periodic.qParam 1 (Complex.I * (δ : ℂ)) ^ n‖) := by
  let τ : ℍ := ⟨Complex.I * (δ : ℂ), by simp [hδ]⟩
  have hs := (hasSum_coeff f τ).summable.norm
  exact hs.mul_left ((2 * Real.pi) ^ j)

/-- **EK1.** The series converges absolutely at every point of the upper half plane. -/
theorem summable_eichSeries (f : ModularForm 𝒮ℒ (k : ℤ)) (j : ℕ) {z : ℂ} (hz : z ∈ UHP) :
    Summable (fun n : ℕ ↦ eichCoeff f j n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) :=
  Summable.of_norm_bounded (summable_coeff_bound f j hz) fun n ↦ eichTerm_norm_le f j n le_rfl

theorem hasDerivAt_eichTerm (f : ModularForm 𝒮ℒ (k : ℤ)) (j : ℕ) (hj : j < k - 1) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun y : ℂ ↦ eichCoeff f j n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y))
      (eichCoeff f (j + 1) n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w)) w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [eichCoeff, ↓reduceIte, zero_mul]
    exact hasDerivAt_const w 0
  · have hlin : HasDerivAt (fun y : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * y)
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) w := by
      have hid := (hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))
      rw [mul_one] at hid
      exact hid
    have hexp := (Complex.hasDerivAt_exp _).comp w hlin
    have hmul : HasDerivAt
        (fun y : ℂ ↦ eichCoeff f j n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y))
        (eichCoeff f j n * (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w) *
          (2 * Real.pi * Complex.I * (n : ℂ)))) w := hexp.const_mul (eichCoeff f j n)
    refine hmul.congr_deriv ?_
    unfold eichCoeff
    rw [ite_eq_right hn.ne', ite_eq_right hn.ne']
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsub : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
    have e0 : (n : ℂ)⁻¹ * (n : ℂ) = 1 := inv_mul_cancel₀ hn0
    rw [hsub, pow_succ, pow_succ]
    linear_combination (coeffSeq f n * ((n : ℂ)⁻¹) ^ (k - 1 - (j + 1)) *
      ((2 * ↑Real.pi * Complex.I) ^ j * (2 * ↑Real.pi * Complex.I)) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * w)) * e0

theorem hasDerivAt_eichSeries (f : ModularForm 𝒮ℒ (k : ℤ)) (j : ℕ) (hj : j < k - 1) {z : ℂ}
    (hz : z ∈ UHP) : HasDerivAt (eichSeries f j) (eichSeries f (j + 1) z) z := by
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
  exact hasDerivAt_tsum_of_isPreconnected (summable_coeff_bound f (j + 1) hδ) hOpen
    hConv.isPreconnected (fun n y _ ↦ hasDerivAt_eichTerm f j hj n y)
    (fun n y hy ↦ eichTerm_norm_le f (j + 1) n (le_of_lt hy))
    hzS (summable_eichSeries f j hz) hzS

/-- **EK1.** The iterated derivatives of the Eichler series, up to the order `k - 1`. -/
theorem deriv_iter_eichlerInt (f : ModularForm 𝒮ℒ (k : ℤ)) :
    ∀ (j : ℕ), j ≤ k - 1 → ∀ {z : ℂ}, z ∈ UHP → deriv^[j] (eichlerInt f) z = eichSeries f j z
  | 0, _, _, _ => rfl
  | j + 1, hj, z, hz => by
    have heq : Set.EqOn (deriv^[j] (eichlerInt f)) (eichSeries f j) UHP :=
      fun w hw ↦ deriv_iter_eichlerInt f j (by omega) hw
    rw [Function.iterate_succ_apply',
      (Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hz) heq).deriv_eq]
    exact (hasDerivAt_eichSeries f j (by omega) hz).deriv

/-- **EK1.** The Eichler series is holomorphic on the upper half plane, for `k ≥ 2`. -/
theorem eichlerInt_differentiableOn (f : ModularForm 𝒮ℒ (k : ℤ)) (hk : 2 ≤ k) :
    DifferentiableOn ℂ (eichlerInt f) UHP := fun _ hz ↦
  (hasDerivAt_eichSeries f 0 (by omega) hz).differentiableAt.differentiableWithinAt

/-- **EK1.** The Eichler series has period one. -/
theorem eichlerInt_periodic (f : ModularForm 𝒮ℒ (k : ℤ)) (z : ℂ) :
    eichlerInt f (z + 1) = eichlerInt f z := by
  unfold eichlerInt eichSeries
  refine tsum_congr fun n ↦ ?_
  congr 1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (z + 1) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- **EK1.** For a cusp form, the series at the order `k - 1` is `(2πi)^{k-1} f`. -/
theorem eichSeries_top_cusp (f : ModularForm 𝒮ℒ (k : ℤ)) (hf : IsCuspForm f) {z : ℂ}
    (hz : z ∈ UHP) :
    eichSeries f (k - 1) z = (2 * Real.pi * Complex.I) ^ (k - 1) * f ⟨z, hz⟩ := by
  let τ : ℍ := ⟨z, hz⟩
  have ha0 : coeffSeq f 0 = 0 := (isCuspForm_iff_coeffZero_eq_zero f).mp hf
  have hd := (hasSum_coeff f τ).mul_left ((2 * (Real.pi : ℂ) * Complex.I) ^ (k - 1))
  have hterm : (fun n : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ (k - 1) *
        (PowerSeries.coeff n (qExpansion 1 f) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)) =
      fun n : ℕ ↦ eichCoeff f (k - 1) n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : PowerSeries.coeff 0 (qExpansion 1 f) = 0 := ha0
      simp [eichCoeff, h0]
    · unfold eichCoeff
      rw [ite_eq_right hn.ne', Nat.sub_self, pow_zero, mul_one, ← qParam_one_pow]
      change (2 * (Real.pi : ℂ) * Complex.I) ^ (k - 1) *
        (coeffSeq f n * Function.Periodic.qParam 1 z ^ n) = _
      ring
  rw [hterm] at hd
  exact hd.tsum_eq

/-- **EK1.** For a cusp form of weight `k ≥ 1`, the `(k - 1)`-th derivative of the Eichler series is
`(2πi)^{k-1} f`. -/
theorem deriv_iter_eichlerInt_cusp (f : ModularForm 𝒮ℒ (k : ℤ)) (hf : IsCuspForm f) {z : ℂ}
    (hz : z ∈ UHP) :
    deriv^[k - 1] (eichlerInt f) z = (2 * Real.pi * Complex.I) ^ (k - 1) * f ⟨z, hz⟩ := by
  rw [deriv_iter_eichlerInt f (k - 1) le_rfl hz, eichSeries_top_cusp f hf hz]


/-! ### C. Iterated derivatives on the upper half plane -/

theorem hasDerivAt_neg_inv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -w⁻¹) ((z ^ 2)⁻¹) z := by
  have h := (hasDerivAt_inv hz).neg
  rwa [neg_neg] at h

theorem iter_deriv_differentiableOn {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) :
    ∀ j : ℕ, DifferentiableOn ℂ (deriv^[j] g) UHP
  | 0 => hg
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iter_deriv_differentiableOn hg j).deriv isOpen_UHP

theorem iter_deriv_sub :
    ∀ (j : ℕ) {g₁ g₂ : ℂ → ℂ}, DifferentiableOn ℂ g₁ UHP → DifferentiableOn ℂ g₂ UHP →
      ∀ w ∈ UHP, deriv^[j] (fun z : ℂ ↦ g₁ z - g₂ z) w = deriv^[j] g₁ w - deriv^[j] g₂ w
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, g₁, g₂, hg₁, hg₂, w, hw => by
    have heq : Set.EqOn (deriv^[j] (fun z : ℂ ↦ g₁ z - g₂ z))
        (fun z : ℂ ↦ deriv^[j] g₁ z - deriv^[j] g₂ z) UHP :=
      fun z hz ↦ iter_deriv_sub j hg₁ hg₂ z hz
    rw [Function.iterate_succ_apply',
      (Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hw) heq).deriv_eq]
    have hd₁ : HasDerivAt (deriv^[j] g₁) (deriv (deriv^[j] g₁) w) w :=
      ((iter_deriv_differentiableOn hg₁ j).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    have hd₂ : HasDerivAt (deriv^[j] g₂) (deriv (deriv^[j] g₂) w) w :=
      ((iter_deriv_differentiableOn hg₂ j).differentiableAt (isOpen_UHP.mem_nhds hw)).hasDerivAt
    change deriv (deriv^[j] g₁ - deriv^[j] g₂) w = _
    rw [(hd₁.sub hd₂).deriv, ← Function.iterate_succ_apply' deriv j g₁,
      ← Function.iterate_succ_apply' deriv j g₂]

/-- A function holomorphic on the upper half plane whose `(m + 1)`-th derivative vanishes there is a
polynomial of degree at most `m`. -/
theorem poly_of_iter_deriv_eq_zero :
    ∀ (m : ℕ) {g : ℂ → ℂ}, DifferentiableOn ℂ g UHP →
      (∀ z ∈ UHP, deriv^[m + 1] g z = 0) →
      ∃ c : Fin (m + 1) → ℂ, ∀ z ∈ UHP, g z = ∑ j : Fin (m + 1), c j * z ^ j.val
  | 0, g, hg, hd => by
    have hI : Complex.I ∈ UHP := by change (0 : ℝ) < Complex.I.im; simp
    refine ⟨fun _ ↦ g Complex.I, fun z hz ↦ ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one]
    exact isOpen_UHP.is_const_of_deriv_eq_zero convex_UHP.isPreconnected hg
      (fun w hw ↦ hd w hw) hz hI
  | m + 1, g, hg, hd => by
    have hdg : DifferentiableOn ℂ (deriv g) UHP := hg.deriv isOpen_UHP
    have hd2 : ∀ z ∈ UHP, deriv^[m + 1] (deriv g) z = 0 := by
      intro z hz
      have h := hd z hz
      rwa [Function.iterate_succ_apply deriv (m + 1) g] at h
    obtain ⟨c, hc⟩ := poly_of_iter_deriv_eq_zero m hdg hd2
    let Q : ℂ → ℂ := fun z ↦ ∑ i : Fin (m + 1), (c i / ((i.val + 1 : ℕ) : ℂ)) * z ^ (i.val + 1)
    have hQ_deriv : ∀ z : ℂ, HasDerivAt Q (∑ i : Fin (m + 1), c i * z ^ i.val) z := by
      intro z
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hi_ne : ((i.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
      have hp : HasDerivAt (fun w : ℂ ↦ (c i / ((i.val + 1 : ℕ) : ℂ)) * w ^ (i.val + 1))
          ((c i / ((i.val + 1 : ℕ) : ℂ)) * (((i.val + 1 : ℕ) : ℂ) * z ^ (i.val + 1 - 1))) z :=
        (hasDerivAt_pow (i.val + 1) z).const_mul (c i / ((i.val + 1 : ℕ) : ℂ))
      refine hp.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [hi_ne]
    have hdiff_sub : DifferentiableOn ℂ (fun z ↦ g z - Q z) UHP :=
      hg.sub (fun z _ ↦ (hQ_deriv z).differentiableAt.differentiableWithinAt)
    have hderiv_sub : Set.EqOn (deriv (fun z ↦ g z - Q z)) 0 UHP := by
      intro z hz
      have hgz : HasDerivAt g (deriv g z) z :=
        (hg.differentiableAt (isOpen_UHP.mem_nhds hz)).hasDerivAt
      change deriv (g - Q) z = 0
      rw [(hgz.sub (hQ_deriv z)).deriv, hc z hz, sub_self]
    have hI : Complex.I ∈ UHP := by change (0 : ℝ) < Complex.I.im; simp
    let c0 : ℂ := g Complex.I - Q Complex.I
    refine ⟨Fin.cons c0 (fun i : Fin (m + 1) ↦ c i / ((i.val + 1 : ℕ) : ℂ)), fun z hz ↦ ?_⟩
    have hconst : g z - Q z = g Complex.I - Q Complex.I :=
      isOpen_UHP.is_const_of_deriv_eq_zero convex_UHP.isPreconnected hdiff_sub hderiv_sub hz hI
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
    change g z = c0 + Q z
    linear_combination hconst

/-- Two polynomials of degree at most `m`, written with descending powers, that agree on the upper half plane
have the same coefficients. -/
theorem poly_eq_of_eqOn_UHP (m : ℕ) (c d : Fin (m + 1) → ℂ)
    (heq : ∀ z ∈ UHP, (∑ j : Fin (m + 1), c j * z ^ (m - j.val)) =
      ∑ j : Fin (m + 1), d j * z ^ (m - j.val)) : c = d := by
  have hlim : Tendsto
      (fun y : ℝ ↦ ∑ j : Fin (m + 1), (c j - d j) * (Complex.I * (y : ℂ)) ^ (m - j.val))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyU : Complex.I * (y : ℂ) ∈ UHP := by
      change 0 < (Complex.I * (y : ℂ)).im; simp [hy]
    change 0 = _
    rw [← sub_eq_zero.mpr (heq _ hyU), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  ext j
  exact sub_eq_zero.mp (poly_imag_tendsto_zero_imp_coeff_zero m (fun i ↦ c i - d i) hlim j)

/-! ### D. EK2: the period function is a polynomial.  The weight is written `m + 2`. -/

variable {m : ℕ}

/-- A modular form of weight `k` and level one at `-1/z`. -/
theorem modular_S (f : ModularForm 𝒮ℒ (k : ℤ)) {z : ℂ} (hz : z ∈ UHP) :
    f ⟨-z⁻¹, neg_inv_mem_UHP hz⟩ = z ^ k * f ⟨z, hz⟩ := by
  let τ : ℍ := ⟨z, hz⟩
  have hS := congrFun (slash_SL f ModularGroup.S) τ
  rw [ModularForm.SL_slash_apply] at hS
  have hS_smul : ModularGroup.S • τ = ⟨-z⁻¹, neg_inv_mem_UHP hz⟩ := by
    apply UpperHalfPlane.ext
    have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = (-z)⁻¹ :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul τ)
    change ((ModularGroup.S • τ : ℍ) : ℂ) = -z⁻¹
    rw [hcoe, inv_neg]
  have hdenom : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) z = z := by
    simp [UpperHalfPlane.denom]
  rw [hS_smul] at hS
  change f ⟨-z⁻¹, neg_inv_mem_UHP hz⟩ *
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) z ^ (-(k : ℤ)) =
    f τ at hS
  rw [hdenom] at hS
  have hzk : z ^ (-(k : ℤ)) = (z ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hzk] at hS
  have hz0 : z ^ k ≠ 0 := pow_ne_zero k (uhp_ne_zero hz)
  rw [← hS]
  field_simp

/-- **EK2, the period function** `P(z) = E(z) − z^m E(−1/z)` of a form of weight `m + 2`. -/
def periodFun (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (z : ℂ) : ℂ :=
  eichlerInt f z - z ^ m * eichlerInt f (-z⁻¹)

theorem eichlerInt_comp_neg_inv_differentiableOn (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) :
    DifferentiableOn ℂ (fun u : ℂ ↦ eichlerInt f (-u⁻¹)) UHP := by
  intro u hu
  have hfu : HasDerivAt (eichlerInt f) (deriv (eichlerInt f) (-u⁻¹)) (-u⁻¹) :=
    ((eichlerInt_differentiableOn f (by omega)).differentiableAt
      (isOpen_UHP.mem_nhds (neg_inv_mem_UHP hu))).hasDerivAt
  exact (hfu.comp u (hasDerivAt_neg_inv (uhp_ne_zero hu))).differentiableAt.differentiableWithinAt

theorem periodFun_differentiableOn (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) :
    DifferentiableOn ℂ (periodFun f) UHP :=
  (eichlerInt_differentiableOn f (by omega)).sub
    ((differentiable_id.pow m).differentiableOn.mul (eichlerInt_comp_neg_inv_differentiableOn f))

/-- **EK2 (Bol).** For a cusp form of weight `m + 2` the `(m + 1)`-th derivative of the period function
vanishes on the upper half plane. -/
theorem iter_deriv_periodFun (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) :
    ∀ z ∈ UHP, deriv^[m + 1] (periodFun f) z = 0 := by
  have hg := eichlerInt_differentiableOn f (by omega)
  have hterm2 : DifferentiableOn ℂ (fun u : ℂ ↦ u ^ m * eichlerInt f (-u⁻¹)) UHP :=
    (differentiable_id.pow m).differentiableOn.mul (eichlerInt_comp_neg_inv_differentiableOn f)
  intro z hz
  have e1 : m + 2 - 1 = m + 1 := by omega
  have h1 := deriv_iter_eichlerInt_cusp f hf hz
  have h2 := deriv_iter_eichlerInt_cusp f hf (neg_inv_mem_UHP hz)
  rw [e1] at h1 h2
  have hP : periodFun f = fun u : ℂ ↦ eichlerInt f u - u ^ m * eichlerInt f (-u⁻¹) := rfl
  rw [hP, iter_deriv_sub (m + 1) hg hterm2 z hz, bol_identity_uhp m hg z hz, h1, h2,
    modular_S f hz]
  have hz0 : z ≠ 0 := uhp_ne_zero hz
  field_simp
  ring

/-- **EK2.** The period function of a cusp form of weight `m + 2` is, on the upper half plane, a polynomial of
degree at most `m`. -/
theorem exists_periodVec (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) :
    ∃ c : Fin (m + 1) → ℂ, ∀ z ∈ UHP,
      periodFun f z = ∑ j : Fin (m + 1), c j * z ^ (m - j.val) := by
  obtain ⟨c, hc⟩ := poly_of_iter_deriv_eq_zero m (periodFun_differentiableOn f)
    (iter_deriv_periodFun f hf)
  refine ⟨fun j ↦ c (Fin.rev j), fun z hz ↦ ?_⟩
  rw [hc z hz, ← Equiv.sum_comp Fin.revPerm (fun j : Fin (m + 1) ↦ c j * z ^ j.val)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : (Fin.rev j).val = m - j.val := by
    rw [Fin.val_rev]
    omega
  change c (Fin.rev j) * z ^ (Fin.rev j).val = _
  rw [hv]

open Classical in
/-- **EK2, the period vector**: the coefficients of the period polynomial, the highest power first. -/
def periodVec (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) : Fin (m + 1) → ℂ :=
  if h : ∃ c : Fin (m + 1) → ℂ, ∀ z ∈ UHP,
      periodFun f z = ∑ j : Fin (m + 1), c j * z ^ (m - j.val) then Classical.choose h else 0

/-- **EK2.** The period function is the polynomial of the period vector. -/
theorem periodFun_eq (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) {z : ℂ}
    (hz : z ∈ UHP) : periodFun f z = ∑ j : Fin (m + 1), periodVec f j * z ^ (m - j.val) := by
  have h := exists_periodVec f hf
  unfold periodVec
  rw [dite_eq_left h]
  exact Classical.choose_spec h z hz

/-- **EK2.** The period vector is the only vector with that property. -/
theorem periodVec_unique (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f)
    (c : Fin (m + 1) → ℂ)
    (hc : ∀ z ∈ UHP, periodFun f z = ∑ j : Fin (m + 1), c j * z ^ (m - j.val)) :
    periodVec f = c :=
  poly_eq_of_eqOn_UHP m _ _ fun z hz ↦ (periodFun_eq f hf hz).symm.trans (hc z hz)

/-! ### E. EK4: the two relations -/

/-- **EK4.** For a function of period one and an even exponent `r + r`, the function
`P(z) = g(z) − z^(r+r) g(−1/z)` satisfies the two relations of a period polynomial. -/
theorem period_relations_of_periodic (r : ℕ) (g : ℂ → ℂ) (hper : ∀ w ∈ UHP, g (w + 1) = g w)
    {z : ℂ} (hz : z ∈ UHP) :
    (g z - z ^ (r + r) * g (-z⁻¹)) +
        z ^ (r + r) * (g (-z⁻¹) - (-z⁻¹) ^ (r + r) * g (-(-z⁻¹)⁻¹)) = 0 ∧
    (g z - z ^ (r + r) * g (-z⁻¹)) +
        z ^ (r + r) * (g ((z - 1) / z) - ((z - 1) / z) ^ (r + r) * g (-((z - 1) / z)⁻¹)) +
        (z - 1) ^ (r + r) *
          (g (-(z - 1)⁻¹) - (-(z - 1)⁻¹) ^ (r + r) * g (-(-(z - 1)⁻¹)⁻¹)) = 0 := by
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
  have hinv2 : -(-z⁻¹)⁻¹ = z := by field_simp [hz_ne]
  have hinv_z1 : -(-(z - 1)⁻¹)⁻¹ = z - 1 := by field_simp [hz1_ne]
  have key : z ^ (r + r) * (-z⁻¹) ^ (r + r) = 1 := by
    rw [← mul_pow, mul_neg, mul_inv_cancel₀ hz_ne, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have key1 : (z - 1) ^ (r + r) * (-(z - 1)⁻¹) ^ (r + r) = 1 := by
    rw [← mul_pow, mul_neg, mul_inv_cancel₀ hz1_ne, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have key2 : z ^ (r + r) * ((z - 1) / z) ^ (r + r) = (z - 1) ^ (r + r) := by
    rw [← mul_pow, mul_div_cancel₀ _ hz_ne]
  constructor
  · rw [hinv2]
    linear_combination (-(g z)) * key
  · rw [hg_uz, hg_inv_uz, hinv_z1, hg_sub1]
    linear_combination (-(g z)) * key1 + (-(g (-(z - 1)⁻¹))) * key2

/-- **EK4.** The period function of a form of even weight `2r + 2` satisfies the two relations. -/
theorem periodFun_relations (r : ℕ) (f : ModularForm 𝒮ℒ ((r + r + 2 : ℕ) : ℤ)) {z : ℂ}
    (hz : z ∈ UHP) :
    periodFun f z + z ^ (r + r) * periodFun f (-z⁻¹) = 0 ∧
    periodFun f z + z ^ (r + r) * periodFun f ((z - 1) / z) +
      (z - 1) ^ (r + r) * periodFun f (-(z - 1)⁻¹) = 0 :=
  period_relations_of_periodic r (eichlerInt f) (fun w _ ↦ eichlerInt_periodic f w) hz

/-! ### F. EK5: linearity -/

theorem coeffSeq_add {k' : ℤ} (f g : ModularForm 𝒮ℒ k') (n : ℕ) :
    coeffSeq (f + g) n = coeffSeq f n + coeffSeq g n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := f + g)
    (c := fun i => coeffSeq f i + coeffSeq g i)
    (fun τ => by
      have h := (hasSum_coeff f τ).add (hasSum_coeff g τ)
      have e : (fun i : ℕ => (coeffSeq f i + coeffSeq g i) • Function.Periodic.qParam 1 (τ : ℂ) ^ i)
          = fun i => PowerSeries.coeff i (qExpansion 1 f) * Function.Periodic.qParam 1 (τ : ℂ) ^ i +
              PowerSeries.coeff i (qExpansion 1 g) * Function.Periodic.qParam 1 (τ : ℂ) ^ i := by
        funext i
        change (coeffSeq f i + coeffSeq g i) * Function.Periodic.qParam 1 (τ : ℂ) ^ i
          = coeffSeq f i * Function.Periodic.qParam 1 (τ : ℂ) ^ i +
            coeffSeq g i * Function.Periodic.qParam 1 (τ : ℂ) ^ i
        ring
      rw [e]
      exact h) n).symm

theorem isCuspForm_add {k' : ℤ} {f g : ModularForm 𝒮ℒ k'} (hf : IsCuspForm f) (hg : IsCuspForm g) :
    IsCuspForm (f + g) := by
  rw [isCuspForm_iff_coeffZero_eq_zero] at hf hg ⊢
  have h := coeffSeq_add f g 0
  unfold coeffSeq at h
  rw [h, hf, hg, add_zero]

theorem isCuspForm_smul {k' : ℤ} (c : ℂ) {f : ModularForm 𝒮ℒ k'} (hf : IsCuspForm f) :
    IsCuspForm (c • f) := by
  rw [isCuspForm_iff_coeffZero_eq_zero] at hf ⊢
  have h := coeffSeq_smul c f 0
  unfold coeffSeq at h
  rw [h, hf, mul_zero]

theorem eichCoeff_add (f g : ModularForm 𝒮ℒ (k : ℤ)) (j n : ℕ) :
    eichCoeff (f + g) j n = eichCoeff f j n + eichCoeff g j n := by
  unfold eichCoeff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', ite_eq_right hn.ne', ite_eq_right hn.ne', coeffSeq_add]
    ring

theorem eichCoeff_smul (c : ℂ) (f : ModularForm 𝒮ℒ (k : ℤ)) (j n : ℕ) :
    eichCoeff (c • f) j n = c * eichCoeff f j n := by
  unfold eichCoeff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', ite_eq_right hn.ne', coeffSeq_smul]
    ring

theorem eichlerInt_add (f g : ModularForm 𝒮ℒ (k : ℤ)) {z : ℂ} (hz : z ∈ UHP) :
    eichlerInt (f + g) z = eichlerInt f z + eichlerInt g z := by
  unfold eichlerInt eichSeries
  rw [← (summable_eichSeries f 0 hz).tsum_add (summable_eichSeries g 0 hz)]
  refine tsum_congr fun n ↦ ?_
  rw [eichCoeff_add]
  ring

theorem eichlerInt_smul (c : ℂ) (f : ModularForm 𝒮ℒ (k : ℤ)) (z : ℂ) :
    eichlerInt (c • f) z = c * eichlerInt f z := by
  unfold eichlerInt eichSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [eichCoeff_smul]
  ring

theorem periodFun_add (f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) {z : ℂ} (hz : z ∈ UHP) :
    periodFun (f + g) z = periodFun f z + periodFun g z := by
  unfold periodFun
  rw [eichlerInt_add f g hz, eichlerInt_add f g (neg_inv_mem_UHP hz)]
  ring

theorem periodFun_smul (c : ℂ) (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (z : ℂ) :
    periodFun (c • f) z = c * periodFun f z := by
  unfold periodFun
  rw [eichlerInt_smul, eichlerInt_smul]
  ring

/-- **EK5.** The period vector is additive on the cusp forms. -/
theorem periodVec_add (f g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f)
    (hg : IsCuspForm g) : periodVec (f + g) = periodVec f + periodVec g := by
  refine periodVec_unique (f + g) (isCuspForm_add hf hg) _ fun z hz ↦ ?_
  rw [periodFun_add f g hz, periodFun_eq f hf hz, periodFun_eq g hg hz, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.add_apply]
  ring

/-- **EK5.** The period vector is homogeneous on the cusp forms. -/
theorem periodVec_smul (c : ℂ) (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) :
    periodVec (c • f) = c • periodVec f := by
  refine periodVec_unique (c • f) (isCuspForm_smul c hf) _ fun z hz ↦ ?_
  rw [periodFun_smul, periodFun_eq f hf hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### G. The remainder of the exponential series at `−x`, `x ≥ 0` -/

/-- The partial sum `Σ_{j ≤ n} (−x)^j / j!`. -/
def expSum (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), (-x) ^ j / (j.factorial : ℝ)

/-- The remainder `e^{−x} − Σ_{j ≤ n} (−x)^j / j!`. -/
def expTail (n : ℕ) (x : ℝ) : ℝ := Real.exp (-x) - expSum n x

theorem expSum_succ_eq (n : ℕ) (x : ℝ) :
    expSum (n + 1) x =
      (∑ j ∈ Finset.range (n + 1), (-x) ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 := by
  unfold expSum
  rw [Finset.sum_range_succ']
  simp

theorem expSum_at_zero (n : ℕ) : expSum n 0 = 1 := by
  cases n with
  | zero => simp [expSum]
  | succ n =>
    rw [expSum_succ_eq]
    simp

theorem hasDerivAt_expSum (n : ℕ) (x : ℝ) : HasDerivAt (expSum (n + 1)) (-(expSum n x)) x := by
  have h : expSum (n + 1) = fun x : ℝ =>
      (∑ j ∈ Finset.range (n + 1), (-x) ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 := by
    funext y
    exact expSum_succ_eq n y
  rw [h]
  have hs : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), (-x) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (∑ j ∈ Finset.range (n + 1), -((-x) ^ j / (j.factorial : ℝ))) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp := ((hasDerivAt_neg x).pow (j + 1)).div_const ((j + 1).factorial : ℝ)
    refine hp.congr_deriv ?_
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  refine (hs.add_const (1 : ℝ)).congr_deriv ?_
  unfold expSum
  rw [Finset.sum_neg_distrib]

theorem hasDerivAt_expTail (n : ℕ) (x : ℝ) : HasDerivAt (expTail (n + 1)) (-(expTail n x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  refine (he.sub (hasDerivAt_expSum n x)).congr_deriv ?_
  unfold expTail
  ring

theorem expTail_at_zero (n : ℕ) : expTail n 0 = 0 := by
  unfold expTail
  rw [expSum_at_zero, neg_zero, Real.exp_zero, sub_self]

/-- For `x ≥ 0` the remainder has the sign `(−1)^{n+1}` and is at most the next term. -/
theorem expTail_bounds : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
    0 ≤ (-1) ^ (n + 1) * expTail n x ∧
      (-1) ^ (n + 1) * expTail n x ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ)
  | 0, x, hx => by
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have e : expTail 0 x = Real.exp (-x) - 1 := by simp [expTail, expSum]
    rw [e]
    constructor
    · simp only [zero_add, pow_one]
      linarith
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      linarith
  | n + 1, x, hx => by
    have hconv : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
    have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
    have hsign : ∀ t : ℝ, (-1 : ℝ) ^ (n + 1 + 1) * -t = (-1) ^ (n + 1) * t := fun t => by
      rw [pow_succ]
      ring
    -- `g = (−1)^{n+2}·tail_{n+1}` has derivative `(−1)^{n+1}·tail_n`
    have hg : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ (n + 1 + 1) * expTail (n + 1) y)
        ((-1) ^ (n + 1) * expTail n y) y := fun y =>
      ((hasDerivAt_expTail n y).const_mul ((-1 : ℝ) ^ (n + 1 + 1))).congr_deriv (hsign _)
    have hmono : MonotoneOn (fun y : ℝ => (-1 : ℝ) ^ (n + 1 + 1) * expTail (n + 1) y) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv
        (fun y _ => (hg y).continuousAt.continuousWithinAt)
        (fun y _ => (hg y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [hint] at hy
      rw [(hg y).deriv]
      exact (expTail_bounds n y (le_of_lt hy)).1
    have h0 : (-1 : ℝ) ^ (n + 1 + 1) * expTail (n + 1) 0 = 0 := by rw [expTail_at_zero, mul_zero]
    have hlow := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
    simp only at hlow
    rw [h0] at hlow
    -- `h = x^{n+2}/(n+2)! − g` has a derivative that is not negative
    have hpow : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ))
        (y ^ (n + 1) / ((n + 1).factorial : ℝ)) y := fun y => by
      have hp := (hasDerivAt_pow (n + 1 + 1) y).div_const ((n + 1 + 1).factorial : ℝ)
      refine hp.congr_deriv ?_
      have hfac : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 1 + 1) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (n + 1)]
        push_cast
        ring
      have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
      rw [hfac]
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
    have hh : ∀ y : ℝ, HasDerivAt
        (fun y : ℝ => y ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ) -
          (-1 : ℝ) ^ (n + 1 + 1) * expTail (n + 1) y)
        (y ^ (n + 1) / ((n + 1).factorial : ℝ) - (-1) ^ (n + 1) * expTail n y) y := fun y =>
      (hpow y).sub (hg y)
    have hmono2 : MonotoneOn
        (fun y : ℝ => y ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ) -
          (-1 : ℝ) ^ (n + 1 + 1) * expTail (n + 1) y) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv
        (fun y _ => (hh y).continuousAt.continuousWithinAt)
        (fun y _ => (hh y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [hint] at hy
      rw [(hh y).deriv]
      linarith [(expTail_bounds n y (le_of_lt hy)).2]
    have hup := hmono2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
    simp only at hup
    rw [h0, zero_pow (Nat.succ_ne_zero (n + 1)), zero_div, sub_zero] at hup
    exact ⟨hlow, by linarith⟩

/-- `|e^{−x} − Σ_{j ≤ n} (−x)^j/j!| ≤ x^{n+1}/(n+1)!` for `x ≥ 0`. -/
theorem abs_expTail_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |expTail n x| ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨h1, h2⟩ := expTail_bounds n x hx
  have e : |expTail n x| = |(-1) ^ (n + 1) * expTail n x| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [e, abs_of_nonneg h1]
  exact h2

/-- `|e^{−x} − Σ_{j ≤ n} (−x)^j/j!| ≤ 2·x^n/n!` for `x ≥ 0`. -/
theorem abs_expTail_le_two (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |expTail n x| ≤ 2 * (x ^ n / (n.factorial : ℝ)) := by
  cases n with
  | zero =>
    have h := abs_expTail_le 0 hx
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    have e : expTail 0 x = Real.exp (-x) - 1 := by simp [expTail, expSum]
    rw [e, abs_le]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    constructor <;> linarith
  | succ n =>
    have h := abs_expTail_le n hx
    have e : expTail (n + 1) x = expTail n x - (-x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      unfold expTail expSum
      rw [Finset.sum_range_succ _ (n + 1)]
      ring
    have hterm : |(-x) ^ (n + 1) / ((n + 1).factorial : ℝ)| = x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx, Nat.abs_cast]
    calc |expTail (n + 1) x| = |expTail n x - (-x) ^ (n + 1) / ((n + 1).factorial : ℝ)| := by rw [e]
      _ ≤ |expTail n x| + |(-x) ^ (n + 1) / ((n + 1).factorial : ℝ)| := abs_sub _ _
      _ ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) + x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [hterm]
        linarith
      _ = 2 * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring

/-! ### H. EK3: the Dirichlet series, and the Eichler series on the imaginary axis -/

/-- The value `Σ_n a n · n^{−s}` of the Dirichlet series of `f`. -/
def dirichletVal (f : ModularForm 𝒮ℒ (k : ℤ)) (s : ℕ) : ℂ :=
  ∑' n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ s

/-- **EK3, convergence.** For a cusp form of weight `k` the Dirichlet series converges absolutely at every
natural `s` with `k + 2 < 2s` (Hecke's bound). -/
theorem summable_coeff_mul_inv_pow (f : ModularForm 𝒮ℒ (k : ℤ)) (hf : IsCuspForm f) (s : ℕ)
    (hs : k + 2 < 2 * s) : Summable (fun n : ℕ ↦ coeffSeq f n * ((n : ℂ)⁻¹) ^ s) := by
  obtain ⟨g, hg⟩ := LinearMap.mem_range.mp hf
  have hO := CuspFormClass.qExpansion_isBigO g
  rw [Subgroup.strictWidthInfty_SL2Z] at hO
  have hcoe : (fun n : ℕ ↦ (qExpansion 1 g).coeff n) = coeffSeq f := by
    funext n
    unfold coeffSeq
    rw [← hg]
    rfl
  rw [hcoe] at hO
  have hpow : (fun n : ℕ ↦ ((n : ℂ)⁻¹) ^ s) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ s) :=
    Asymptotics.isBigO_of_le _ fun n ↦ by
      rw [norm_pow, norm_inv, Complex.norm_natCast, norm_pow, norm_inv, Real.norm_natCast]
  have hprod := hO.mul hpow
  have hev : (fun n : ℕ ↦ (n : ℝ) ^ ((((k : ℕ) : ℤ) : ℝ) / 2) * ((n : ℝ)⁻¹) ^ s) =ᶠ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((((k : ℕ) : ℤ) : ℝ) / 2 - (s : ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_sub hn', Real.rpow_natCast, inv_pow]
    exact (div_eq_mul_inv _ _).symm
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ ((((k : ℕ) : ℤ) : ℝ) / 2 - (s : ℝ))) := by
    refine Real.summable_nat_rpow.mpr ?_
    have h : (k : ℝ) + 2 < 2 * (s : ℝ) := by exact_mod_cast hs
    push_cast
    linarith
  exact summable_of_isBigO_nat hsum (hprod.congr' Filter.EventuallyEq.rfl hev)

/-- The Eichler series of a form of weight `m + 2` on the imaginary axis. -/
theorem eichlerInt_I_mul (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (t : ℝ) :
    eichlerInt f (Complex.I * (t : ℂ)) =
      ∑' n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
        ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ) := by
  unfold eichlerInt eichSeries
  refine tsum_congr fun n ↦ ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (Complex.I * (t : ℂ))) =
      ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ)) * Complex.I_mul_I
  rw [hexp]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eichCoeff]
  · unfold eichCoeff
    have e : m + 2 - 1 - 0 = m + 1 := by omega
    rw [ite_eq_right hn.ne', pow_zero, mul_one, e]

/-- The Eichler series is bounded on the imaginary axis above `i`. -/
theorem norm_eichlerInt_I_mul_le (f : ModularForm 𝒮ℒ (k : ℤ)) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → ‖eichlerInt f (Complex.I * (y : ℂ))‖ ≤ C := by
  refine ⟨∑' n : ℕ, (2 * Real.pi) ^ 0 *
    ‖coeffSeq f n * Function.Periodic.qParam 1 (Complex.I * ((1 : ℝ) : ℂ)) ^ n‖, fun y hy ↦ ?_⟩
  have hz : (1 : ℝ) ≤ (Complex.I * (y : ℂ)).im := by simpa using hy
  have hUHP : Complex.I * (y : ℂ) ∈ UHP := by
    change 0 < (Complex.I * (y : ℂ)).im
    linarith
  unfold eichlerInt eichSeries
  refine (norm_tsum_le_tsum_norm (summable_eichSeries f 0 hUHP).norm).trans ?_
  exact (summable_eichSeries f 0 hUHP).norm.tsum_le_tsum (fun n ↦ eichTerm_norm_le f 0 n hz)
    (summable_coeff_bound f 0 one_pos)

/-! ### I. EK3: the series of the moments -/

theorem coeff_mul_inv_pow_mul_pow (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (n j : ℕ) (hj : j ≤ m) :
    coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ j =
      coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1 - j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 : m + 1 - j ≠ 0 := by omega
    simp [h2]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have e : m + 1 = (m + 1 - j) + j := by omega
    have e0 : ((n : ℂ)⁻¹) ^ j * (n : ℂ) ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hn0, one_pow]
    conv_lhs => rw [e, pow_add]
    linear_combination (coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1 - j)) * e0

theorem summable_coeff_moment (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) (j : ℕ)
    (hj : 2 * j + 2 < m) :
    Summable (fun n : ℕ ↦ coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ j) := by
  have h := summable_coeff_mul_inv_pow f hf (m + 1 - j) (by omega)
  refine h.congr fun n ↦ ?_
  exact (coeff_mul_inv_pow_mul_pow f n j (by omega)).symm

theorem tsum_coeff_moment (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (j : ℕ) (hj : j ≤ m) :
    ∑' n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ j = dirichletVal f (m + 1 - j) :=
  tsum_congr fun n ↦ coeff_mul_inv_pow_mul_pow f n j hj

theorem ofReal_expSum (M n : ℕ) (y : ℝ) :
    ((expSum M (2 * Real.pi * n / y) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (M + 1), (n : ℂ) ^ j *
        (((-(2 * Real.pi / y)) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
  unfold expSum
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e : -(2 * (Real.pi : ℂ) * (n : ℂ) / (y : ℂ)) = (n : ℂ) * -(2 * (Real.pi : ℂ) / (y : ℂ)) := by
    ring
  rw [e, mul_pow]
  ring

theorem norm_tail_term_le (b : ℂ) (M n : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖b * ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)‖ ≤
      ‖b‖ * (2 * ((2 * Real.pi * n / y) ^ M / (M.factorial : ℝ))) := by
  have hx : 0 ≤ 2 * Real.pi * n / y := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_expTail_le_two M hx) (norm_nonneg b)

theorem summable_tail_term (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) (M : ℕ)
    (hM : 2 * M + 2 < m) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ ↦ coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
      ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)) := by
  have hs := ((summable_coeff_moment f hf M hM).norm).mul_right
    (2 * ((2 * Real.pi / y) ^ M / (M.factorial : ℝ)))
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  refine (norm_tail_term_le _ M n hy).trans (le_of_eq ?_)
  have hR : ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ M‖ =
      ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ * (n : ℝ) ^ M := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
  have e : (2 * Real.pi * (n : ℝ) / y) ^ M = (n : ℝ) ^ M * (2 * Real.pi / y) ^ M := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hR, e]
  ring

/-- The Eichler series at `i/y`: the first `M + 1` moments and a remainder. -/
theorem eichlerInt_I_inv_eq (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) (M : ℕ)
    (hM : 2 * M + 2 < m) {y : ℝ} (hy : 0 < y) :
    eichlerInt f (Complex.I * ((y⁻¹ : ℝ) : ℂ)) =
      (∑ j ∈ Finset.range (M + 1), dirichletVal f (m + 1 - j) *
        (((-(2 * Real.pi / y)) ^ j / (j.factorial : ℝ) : ℝ) : ℂ)) +
      ∑' n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
        ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ) := by
  have hsplit : ∀ n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
      ((Real.exp (-(2 * Real.pi * n * y⁻¹)) : ℝ) : ℂ) =
      (∑ j ∈ Finset.range (M + 1), coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ j *
        (((-(2 * Real.pi / y)) ^ j / (j.factorial : ℝ) : ℝ) : ℂ)) +
      coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ) := by
    intro n
    have hx : 2 * Real.pi * n * y⁻¹ = 2 * Real.pi * n / y := by rw [div_eq_mul_inv]
    have hexp : Real.exp (-(2 * Real.pi * n * y⁻¹)) =
        expSum M (2 * Real.pi * n / y) + expTail M (2 * Real.pi * n / y) := by
      rw [hx]
      unfold expTail
      ring
    rw [hexp, Complex.ofReal_add, ofReal_expSum, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum1 : ∀ j ∈ Finset.range (M + 1), Summable (fun n : ℕ ↦
      coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ j *
        (((-(2 * Real.pi / y)) ^ j / (j.factorial : ℝ) : ℝ) : ℂ)) := by
    intro j hj
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (summable_coeff_moment f hf j (by omega)).mul_right _
  rw [eichlerInt_I_mul, tsum_congr hsplit,
    (summable_sum hsum1).tsum_add (summable_tail_term f hf M hM hy),
    Summable.tsum_finsetSum hsum1]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [tsum_mul_right, tsum_coeff_moment f j (by omega)]

/-- Tannery: `y^M` times the remainder tends to zero. -/
theorem tendsto_pow_mul_tail (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) (M : ℕ)
    (hM : 2 * M + 2 < m) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ)) ^ M * ∑' n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
      ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hbound : Summable (fun n : ℕ ↦ ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ M‖ *
      (2 * ((2 * Real.pi) ^ M / (M.factorial : ℝ)))) :=
    ((summable_coeff_moment f hf M hM).norm).mul_right _
  have hmain : Tendsto (fun y : ℝ ↦ ∑' n : ℕ, ((y : ℂ)) ^ M *
      (coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)))
      atTop (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) ?_
    · -- each term tends to zero
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun y : ℝ ↦ ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ *
          ((2 * Real.pi * n) ^ (M + 1) / ((M + 1).factorial : ℝ)) * y⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul
          (‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ *
            ((2 * Real.pi * n) ^ (M + 1) / ((M + 1).factorial : ℝ)))
      refine squeeze_zero' (Filter.Eventually.of_forall fun y ↦ norm_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hx : 0 ≤ 2 * Real.pi * n / y := by positivity
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hy]
      have h1 := abs_expTail_le M hx
      have e : y ^ M * ((2 * Real.pi * n / y) ^ (M + 1) / ((M + 1).factorial : ℝ)) =
          (2 * Real.pi * n) ^ (M + 1) / ((M + 1).factorial : ℝ) * y⁻¹ := by
        have hy0 : y ≠ 0 := hy.ne'
        rw [div_pow]
        field_simp
        ring
      calc y ^ M * (‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ * |expTail M (2 * Real.pi * n / y)|)
          ≤ y ^ M * (‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ *
              ((2 * Real.pi * n / y) ^ (M + 1) / ((M + 1).factorial : ℝ))) := by
            gcongr
        _ = ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ *
              ((2 * Real.pi * n) ^ (M + 1) / ((M + 1).factorial : ℝ)) * y⁻¹ := by
            rw [mul_left_comm, e]
            ring
    · -- the domination
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy n
      have hR : ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) * (n : ℂ) ^ M‖ =
          ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ * (n : ℝ) ^ M := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hL : ‖((y : ℂ)) ^ M * (coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
          ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ))‖ =
          y ^ M * ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
            ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      have h1 := norm_tail_term_le (coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)) M n hy
      have hy0 : y ≠ 0 := hy.ne'
      have hyy : y * (2 * Real.pi * (n : ℝ) / y) = 2 * Real.pi * (n : ℝ) := by
        rw [mul_comm, div_mul_cancel₀ _ hy0]
      have hpow : y ^ M * (2 * Real.pi * (n : ℝ) / y) ^ M = (2 * Real.pi) ^ M * (n : ℝ) ^ M := by
        rw [← mul_pow, hyy, mul_pow]
      have e : y ^ M * (‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ *
          (2 * ((2 * Real.pi * n / y) ^ M / (M.factorial : ℝ)))) =
          ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ * (n : ℝ) ^ M *
            (2 * ((2 * Real.pi) ^ M / (M.factorial : ℝ))) := by
        linear_combination (‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ * 2 / (M.factorial : ℝ)) * hpow
      rw [hR, hL]
      calc y ^ M * ‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
            ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)‖
          ≤ y ^ M * (‖coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1)‖ *
              (2 * ((2 * Real.pi * n / y) ^ M / (M.factorial : ℝ)))) := by
            gcongr
        _ = _ := e
  rw [tsum_zero] at hmain
  refine hmain.congr fun y ↦ ?_
  rw [tsum_mul_left]

/-! ### J. EK3: the top coefficients -/

theorem tendsto_inv_I_mul_pow (j : ℕ) (hj : 0 < j) :
    Tendsto (fun y : ℝ ↦ ((Complex.I * (y : ℂ))⁻¹) ^ j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ (Complex.I * (y : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    change y⁻¹ = ‖(Complex.I * (y : ℂ))⁻¹‖
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have h2 := h1.pow j
  rwa [zero_pow hj.ne'] at h2

/-- If a polynomial of degree at most `m`, less a polynomial with the powers `m, …, m − M`, is `o(y^{m−M})` on
the imaginary axis, the two have the same `M + 1` top coefficients. -/
theorem top_coeff_of_tendsto (m M : ℕ) (hM : M ≤ m) (p c : ℕ → ℂ)
    (h : Tendsto (fun y : ℝ ↦
        ((∑ j ∈ Finset.range (m + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j)) -
          ∑ j ∈ Finset.range (M + 1), c j * (Complex.I * (y : ℂ)) ^ (m - j)) /
          (Complex.I * (y : ℂ)) ^ (m - M)) atTop (𝓝 0)) :
    ∀ j, j ≤ M → p j = c j := by
  have htail : Tendsto (fun y : ℝ ↦ ∑ j ∈ Finset.Ico (M + 1) (m + 1),
      p j * ((Complex.I * (y : ℂ))⁻¹) ^ (j - M)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ ∑ j ∈ Finset.Ico (M + 1) (m + 1),
        p j * ((Complex.I * (y : ℂ))⁻¹) ^ (j - M)) atTop
        (𝓝 (∑ j ∈ Finset.Ico (M + 1) (m + 1), p j * 0)) := by
      refine tendsto_finsetSum _ fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      exact (tendsto_inv_I_mul_pow (j - M) (by omega)).const_mul (p j)
    simpa using h0
  have hlim : Tendsto (fun y : ℝ ↦ ∑ i : Fin (M + 1),
      (p i - c i) * (Complex.I * (y : ℂ)) ^ (M - i.val)) atTop (𝓝 0) := by
    have hsub := h.sub htail
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : Complex.I * (y : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
    have e1 : ∑ j ∈ Finset.range (M + 1), (p j - c j) * (Complex.I * (y : ℂ)) ^ (M - j) =
        (∑ j ∈ Finset.range (M + 1), (p j - c j) * (Complex.I * (y : ℂ)) ^ (m - j)) /
          (Complex.I * (y : ℂ)) ^ (m - M) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : m - j = (m - M) + (M - j) := by omega
      have hzp : (Complex.I * (y : ℂ)) ^ (m - M) ≠ 0 := pow_ne_zero _ hz
      rw [e, pow_add, eq_div_iff hzp]
      ring
    have e2 : ∑ j ∈ Finset.Ico (M + 1) (m + 1), p j * ((Complex.I * (y : ℂ))⁻¹) ^ (j - M) =
        (∑ j ∈ Finset.Ico (M + 1) (m + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j)) /
          (Complex.I * (y : ℂ)) ^ (m - M) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      have e : m - M = (m - j) + (j - M) := by omega
      have hz1 : (Complex.I * (y : ℂ)) ^ (m - j) ≠ 0 := pow_ne_zero _ hz
      have hz2 : (Complex.I * (y : ℂ)) ^ (j - M) ≠ 0 := pow_ne_zero _ hz
      have h2 : ((Complex.I * (y : ℂ)) ^ (j - M))⁻¹ * (Complex.I * (y : ℂ)) ^ (j - M) = 1 :=
        inv_mul_cancel₀ hz2
      rw [e, pow_add, inv_pow, eq_div_iff (mul_ne_zero hz1 hz2)]
      linear_combination (p j * (Complex.I * (y : ℂ)) ^ (m - j)) * h2
    have e3 : ∑ j ∈ Finset.range (m + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j) =
        ∑ j ∈ Finset.range (M + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j) +
          ∑ j ∈ Finset.Ico (M + 1) (m + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j) :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have e4 : ∑ j ∈ Finset.range (M + 1), (p j - c j) * (Complex.I * (y : ℂ)) ^ (m - j) =
        ∑ j ∈ Finset.range (M + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j) -
          ∑ j ∈ Finset.range (M + 1), c j * (Complex.I * (y : ℂ)) ^ (m - j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _
    change ((∑ j ∈ Finset.range (m + 1), p j * (Complex.I * (y : ℂ)) ^ (m - j)) -
        ∑ j ∈ Finset.range (M + 1), c j * (Complex.I * (y : ℂ)) ^ (m - j)) /
          (Complex.I * (y : ℂ)) ^ (m - M) -
        ∑ j ∈ Finset.Ico (M + 1) (m + 1), p j * ((Complex.I * (y : ℂ))⁻¹) ^ (j - M) =
      ∑ i : Fin (M + 1), (p i - c i) * (Complex.I * (y : ℂ)) ^ (M - i.val)
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (p j - c j) * (Complex.I * (y : ℂ)) ^ (M - j)) (M + 1),
      e1, e2, e3, e4, ← sub_div]
    congr 1
    ring
  intro j hj
  exact sub_eq_zero.mp
    (poly_imag_tendsto_zero_imp_coeff_zero M (fun i : Fin (M + 1) ↦ p i - c i) hlim
      ⟨j, by omega⟩)

/-- **EK3, the top coefficients.** For a cusp form `f` of weight `m + 2` and `2M + 2 < m`, the coefficient of
`z^{m−M}` of the period polynomial is `−((−2πi)^M / M!)·Σ_n a n · n^{−(m+1−M)}`. -/
theorem periodVec_top (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) (M : ℕ)
    (hM : 2 * M + 2 < m) :
    periodVec f ⟨M, by omega⟩ =
      -((-(2 * Real.pi * Complex.I)) ^ M / (M.factorial : ℂ)) * dirichletVal f (m + 1 - M) := by
  have key := top_coeff_of_tendsto m M (by omega)
    (fun j ↦ if h : j < m + 1 then periodVec f ⟨j, h⟩ else 0)
    (fun j ↦ -((-(2 * Real.pi * Complex.I)) ^ j / (j.factorial : ℂ)) * dirichletVal f (m + 1 - j))
    ?_ M le_rfl
  · have hlt : M < m + 1 := by omega
    simpa [hlt] using key
  obtain ⟨C, hC⟩ := norm_eichlerInt_I_mul_le f
  -- the limit of the two pieces
  have hA : Tendsto (fun y : ℝ ↦ eichlerInt f (Complex.I * (y : ℂ)) *
      ((Complex.I * (y : ℂ))⁻¹) ^ (m - M)) atTop (𝓝 0) := by
    have hpow := (tendsto_inv_I_mul_pow (m - M) (by omega)).norm
    rw [norm_zero] at hpow
    have hlim := hpow.const_mul C
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)
  have hB := (tendsto_pow_mul_tail f hf M hM).const_mul (Complex.I ^ M)
  rw [mul_zero] at hB
  have hAB := hA.sub hB
  rw [sub_zero] at hAB
  refine hAB.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hy0 : 0 < y := by linarith
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hz : Complex.I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hyc
  have hzU : Complex.I * (y : ℂ) ∈ UHP := by
    change 0 < (Complex.I * (y : ℂ)).im
    simpa using hy0
  -- the polynomial of the period vector
  have hP : ∑ j ∈ Finset.range (m + 1),
      (if h : j < m + 1 then periodVec f ⟨j, h⟩ else 0) * (Complex.I * (y : ℂ)) ^ (m - j) =
      periodFun f (Complex.I * (y : ℂ)) := by
    rw [periodFun_eq f hf hzU, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ (if h : j < m + 1 then periodVec f ⟨j, h⟩ else 0) * (Complex.I * (y : ℂ)) ^ (m - j))
      (m + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  -- the point `−1/z`
  have hinv : -(Complex.I * (y : ℂ))⁻¹ = Complex.I * ((y⁻¹ : ℝ) : ℂ) := by
    rw [mul_inv, Complex.inv_I, Complex.ofReal_inv]
    ring
  -- the terms of the claimed top part
  have hc : ∑ j ∈ Finset.range (M + 1),
      -((-(2 * Real.pi * Complex.I)) ^ j / (j.factorial : ℂ)) * dirichletVal f (m + 1 - j) *
        (Complex.I * (y : ℂ)) ^ (m - j) =
      -((Complex.I * (y : ℂ)) ^ m * ∑ j ∈ Finset.range (M + 1), dirichletVal f (m + 1 - j) *
        (((-(2 * Real.pi / y)) ^ j / (j.factorial : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hyy : (y : ℂ) / (y : ℂ) = 1 := div_self hyc
    have ez : (Complex.I * (y : ℂ)) * (-(2 * (Real.pi : ℂ) / (y : ℂ))) =
        -(2 * Real.pi * Complex.I) := by
      linear_combination (-(2 * (Real.pi : ℂ) * Complex.I)) * hyy
    have hzj : (Complex.I * (y : ℂ)) ^ j * (-(2 * (Real.pi : ℂ) / (y : ℂ))) ^ j =
        (-(2 * Real.pi * Complex.I)) ^ j := by rw [← mul_pow, ez]
    have hpow : (Complex.I * (y : ℂ)) ^ m =
        (Complex.I * (y : ℂ)) ^ (m - j) * (Complex.I * (y : ℂ)) ^ j := by
      rw [← pow_add]
      congr 1
      omega
    push_cast
    rw [hpow]
    linear_combination ((Complex.I * (y : ℂ)) ^ (m - j) * dirichletVal f (m + 1 - j) /
      (j.factorial : ℂ)) * hzj
  have hzM : (Complex.I * (y : ℂ)) ^ m =
      (Complex.I * (y : ℂ)) ^ (m - M) * (Complex.I ^ M * (y : ℂ) ^ M) := by
    rw [← mul_pow, ← pow_add]
    congr 1
    omega
  have hzp : (Complex.I * (y : ℂ)) ^ (m - M) ≠ 0 := pow_ne_zero _ hz
  change eichlerInt f (Complex.I * (y : ℂ)) * ((Complex.I * (y : ℂ))⁻¹) ^ (m - M) -
      Complex.I ^ M * ((y : ℂ) ^ M * ∑' n : ℕ, coeffSeq f n * ((n : ℂ)⁻¹) ^ (m + 1) *
        ((expTail M (2 * Real.pi * n / y) : ℝ) : ℂ)) =
    ((∑ j ∈ Finset.range (m + 1),
        (if h : j < m + 1 then periodVec f ⟨j, h⟩ else 0) * (Complex.I * (y : ℂ)) ^ (m - j)) -
      ∑ j ∈ Finset.range (M + 1),
        -((-(2 * Real.pi * Complex.I)) ^ j / (j.factorial : ℂ)) * dirichletVal f (m + 1 - j) *
          (Complex.I * (y : ℂ)) ^ (m - j)) / (Complex.I * (y : ℂ)) ^ (m - M)
  rw [hP, hc]
  unfold periodFun
  rw [hinv, eichlerInt_I_inv_eq f hf M hM hy0, hzM, inv_pow]
  generalize (Complex.I * (y : ℂ)) ^ (m - M) = W at hzp ⊢
  rw [eq_div_iff hzp]
  have hW : W⁻¹ * W = 1 := inv_mul_cancel₀ hzp
  linear_combination eichlerInt f (Complex.I * (y : ℂ)) * hW

end

end Aperanton.EichlerPeriodWeightK
