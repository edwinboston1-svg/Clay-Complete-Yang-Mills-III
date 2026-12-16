/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FinalCurrentStateToClayStandard4D

/-!
# The limit data of the assembly on the complex numbers, the premises at the zero function, and
# the comparison along a chain of the transfer step

Namespace `Aperanton.AssemblyLimitDataOnTheComplexNumbers4D`. The module imports
`FinalCurrentStateToClayStandard4D` and uses its structures and its assembly.

## What it proves
* `LD1` (`damp`, `damp_re`, `damp_im`, `inner_eq`, `damp_zero`, `damp_add`, `damp_symm`,
  `damp_one`, `damp_norm_le`, `inner_one_left`, `inner_damp_self`). `damp κ t` is the continuous
  real-linear map `z ↦ z.re + exp (-κ t) z.im i` of `ℂ`. `damp κ 0 = 1`,
  `damp κ (s + t) = damp κ s ∘ damp κ t`, `⟪damp κ t x, y⟫ = ⟪x, damp κ t y⟫`, `damp κ t 1 = 1`,
  and `‖damp κ t z‖ ≤ ‖z‖` for `κ, t ≥ 0`; `⟪w, z⟫ = w.re z.re + w.im z.im`, `⟪1, ψ⟫ = ψ.re`,
  `⟪ψ, damp κ t ψ⟫ = ψ.re² + exp (-κ t) ψ.im²`.
* `LD2` (`side_pos`, `spacing_tendsto_zero`, `tendsto_floor_mul`, `latCorr`, `latCorr_nonneg`,
  `latCorr_zero`, `latCorr_tendsto`, `latCorr_gap`, `limitDataOnComplex`, `continuumLimitPart`).
  For numbers `a m > 0` with `a m → 0` and `t ≥ 0`: `⌊t / a m⌋₊ a m → t`. For every `ℓ > 0`,
  every side `M ≥ 1` and every sequence `y` there is a `ContinuumSchwingerLimitData4D ℓ M y`:
  its space is `ℂ` as a real space, its vector is `1`, its maps are `damp (log (20 / 17) / ℓ) t`,
  its numbers are `C_lat ψ m k = ⟪ψ, damp (log (20 / 17) / ℓ) (k ℓ / (2 ^ m M)) ψ⟫`, its vector
  orthogonal to `1` is `i`, its functions of two points are `0` and its functions of four
  points are `1`. So the part `continuum_limit` of `FinalClayFrontierPremises4D A c_R ℓ` holds
  for every function `A`, every `c_R` and every `ℓ > 0` (`continuumLimitPart`).
* `LD3` (`premisesOfCrossoverAndUVStep`, `assembly_of_crossover_and_uv_step`). FROM a
  `CrossoverToUnboundedCold4D A` and a `BalabanUVTransferStep4D A c₁ …` at
  `c₁ = (11 / (24 π²)) c_R`, with `ℓ > 0`: a `FinalClayFrontierPremises4D A c_R ℓ`, and the
  conclusion of `final_current_state_to_clay_standard_4D`.
* `LD4` (`crossover_zero`, `uv_step_zero`, `clayStandard_nonempty`). At the function `A = 0`
  the statement `CrossoverToUnboundedCold4D` holds, and `BalabanUVTransferStep4D` holds for
  every `c₁ > 0`. For `c_R > 0` and `ℓ > 0` the type `ClayStandardYangMills4D c_R ℓ` has an
  element.
* `LD5` (`tendsto_zero_of_contraction`, `transfer_chain_tends_to_zero`). If `u m ≥ 0`,
  `u (m + 1) ≤ q u m + ε m` with `0 ≤ q < 1`, and `ε m → 0`, then `u m → 0`. FROM a
  `BalabanUVTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP` and values `A y M ≤ 1 / 80`, `M ≥ 1`, at
  unbounded couplings `y`: there are a side `M ≥ 1` and a sequence `y` with
  `A (y m) (2 ^ m M) ≤ 1 / 80`, `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ C_β / (y m)²`,
  `A (y (m + 1)) (2 ^ (m + 1) M) ≤ 68 (A (y m) (2 ^ m M))² + C_bd (2 C₂ / (y m) ^ (3 / 2))` for
  every `m`, `y m → ∞`, and `A (y m) (2 ^ m M) → 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Aperanton.AssemblyLimitDataOnTheComplexNumbers4D

open Filter Topology
open Aperanton.FinalCurrentStateToClayStandard4D

noncomputable section

/-! ## Section 1 (`LD1`). A family of maps of the complex numbers -/

/-- The continuous real-linear map `z ↦ z.re + exp (-κ * t) * z.im * I` of `ℂ`. -/
def damp (κ t : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    Real.exp (-κ * t) • (Complex.imCLM.smulRight Complex.I)

/-- The value of `damp κ t` at `z`. -/
theorem damp_apply (κ t : ℝ) (z : ℂ) :
    damp κ t z = (z.re : ℂ) + Real.exp (-κ * t) • (z.im • Complex.I) := rfl

/-- The real part of `damp κ t z` is `z.re`. -/
theorem damp_re (κ t : ℝ) (z : ℂ) : (damp κ t z).re = z.re := by
  rw [damp_apply, Complex.add_re, Complex.ofReal_re, Complex.smul_re, Complex.smul_re,
    Complex.I_re, smul_zero, smul_zero, add_zero]

/-- The imaginary part of `damp κ t z` is `exp (-κ * t) * z.im`. -/
theorem damp_im (κ t : ℝ) (z : ℂ) : (damp κ t z).im = Real.exp (-κ * t) * z.im := by
  rw [damp_apply, Complex.add_im, Complex.ofReal_im, Complex.smul_im, Complex.smul_im,
    Complex.I_im, zero_add, smul_eq_mul, smul_eq_mul, mul_one]

/-- The real inner product of two complex numbers. -/
theorem inner_eq (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `damp κ 0` is the identity. -/
theorem damp_zero (κ : ℝ) : damp κ 0 = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z ↦ Complex.ext ?_ ?_
  · rw [damp_re, ContinuousLinearMap.id_apply]
  · rw [damp_im, ContinuousLinearMap.id_apply, mul_zero, Real.exp_zero, one_mul]

/-- `damp κ (s + t)` is `damp κ s` after `damp κ t`. -/
theorem damp_add (κ s t : ℝ) : damp κ (s + t) = (damp κ s).comp (damp κ t) := by
  refine ContinuousLinearMap.ext fun z ↦ Complex.ext ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, damp_re, damp_re, damp_re]
  · rw [ContinuousLinearMap.comp_apply, damp_im, damp_im, damp_im, ← mul_assoc,
      ← Real.exp_add]
    congr 2
    ring

/-- `damp κ t` is symmetric. -/
theorem damp_symm (κ t : ℝ) (x y : ℂ) :
    inner ℝ (damp κ t x) y = inner ℝ x (damp κ t y) := by
  rw [inner_eq, inner_eq, damp_re, damp_im, damp_re, damp_im]
  ring

/-- `damp κ t` fixes `1`. -/
theorem damp_one (κ t : ℝ) : damp κ t 1 = 1 := by
  refine Complex.ext ?_ ?_
  · rw [damp_re]
  · rw [damp_im, Complex.one_im, mul_zero]

/-- For `κ ≥ 0` and `t ≥ 0`, `damp κ t` does not increase the norm. -/
theorem damp_norm_le {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (z : ℂ) : ‖damp κ t z‖ ≤ ‖z‖ := by
  have he : Real.exp (-κ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hκ ht])
  have he0 : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
  have h2 : Real.exp (-κ * t) * Real.exp (-κ * t) ≤ 1 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr he)]
  have hsq : ‖damp κ t z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, damp_re,
      damp_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (mul_self_nonneg z.im)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- The inner product of `1` with `ψ` is the real part of `ψ`. -/
theorem inner_one_left (ψ : ℂ) : inner ℝ (1 : ℂ) ψ = ψ.re := by
  rw [inner_eq, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]

/-- The inner product of `ψ` with `damp κ t ψ`. -/
theorem inner_damp_self (κ t : ℝ) (ψ : ℂ) :
    inner ℝ ψ (damp κ t ψ) = ψ.re * ψ.re + Real.exp (-κ * t) * (ψ.im * ψ.im) := by
  rw [inner_eq, damp_re, damp_im]
  ring

/-! ## Section 2 (`LD2`). The limit data on the complex numbers -/

/-- The side `2 ^ m * M` is positive for `M ≥ 1`. -/
theorem side_pos {M : ℕ} (hM : 1 ≤ M) (m : ℕ) : (0 : ℝ) < ((2 ^ m * M : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (pow_pos two_pos m) hM)

/-- The numbers `ℓ / (2 ^ m * M)` tend to zero. -/
theorem spacing_tendsto_zero (ℓ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun m : ℕ ↦ ℓ / ((2 ^ m * M : ℕ) : ℝ)) atTop (nhds 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hden : Tendsto (fun m : ℕ ↦ ((2 ^ m * M : ℕ) : ℝ)) atTop atTop := by
    refine (hpow.atTop_mul_const (Nat.cast_pos.mpr hM)).congr fun m ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact tendsto_const_nhds.div_atTop hden

/-- For numbers `a m > 0` with `a m → 0` and `t ≥ 0`: `⌊t / a m⌋₊ * a m → t`. -/
theorem tendsto_floor_mul {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m)
    (ha_zero : Tendsto a atTop (nhds 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ ↦ ((Nat.floor (t / a m) : ℕ) : ℝ) * a m) atTop (nhds t) := by
  have hlow : Tendsto (fun m : ℕ ↦ t - a m) atTop (nhds t) := by
    have h0 : Tendsto (fun m : ℕ ↦ t - a m) atTop (nhds (t - 0)) :=
      tendsto_const_nhds.sub ha_zero
    rwa [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m ↦ ?_)
    (fun m ↦ ?_)
  · change t - a m ≤ ((Nat.floor (t / a m) : ℕ) : ℝ) * a m
    have h1 := Nat.lt_floor_add_one (t / a m)
    have h2 := mul_lt_mul_of_pos_right h1 (ha_pos m)
    rw [div_mul_cancel₀ t (ha_pos m).ne', add_mul, one_mul] at h2
    linarith
  · change ((Nat.floor (t / a m) : ℕ) : ℝ) * a m ≤ t
    have h1 : ((Nat.floor (t / a m) : ℕ) : ℝ) ≤ t / a m :=
      Nat.floor_le (div_nonneg ht (ha_pos m).le)
    have h2 := mul_le_mul_of_nonneg_right h1 (ha_pos m).le
    rwa [div_mul_cancel₀ t (ha_pos m).ne'] at h2

/-- The numbers `⟪ψ, damp κ (k * (ℓ / (2 ^ m * M))) ψ⟫`. -/
def latCorr (κ ℓ : ℝ) (M : ℕ) (ψ : ℂ) (m k : ℕ) : ℝ :=
  inner ℝ ψ (damp κ ((k : ℝ) * (ℓ / ((2 ^ m * M : ℕ) : ℝ))) ψ)

/-- The numbers `latCorr` are non-negative. -/
theorem latCorr_nonneg (κ ℓ : ℝ) (M : ℕ) (ψ : ℂ) (m k : ℕ) : 0 ≤ latCorr κ ℓ M ψ m k := by
  unfold latCorr
  rw [inner_damp_self]
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _))

/-- At the step `0` the number `latCorr` is `‖ψ‖ ^ 2`. -/
theorem latCorr_zero (κ ℓ : ℝ) (M : ℕ) (ψ : ℂ) (m : ℕ) : latCorr κ ℓ M ψ m 0 = ‖ψ‖ ^ 2 := by
  unfold latCorr
  rw [Nat.cast_zero, zero_mul, damp_zero, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- Along the steps `⌊t / (ℓ / (2 ^ m * M))⌋₊` the numbers `latCorr` tend to `⟪ψ, damp κ t ψ⟫`. -/
theorem latCorr_tendsto (κ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (hM : 1 ≤ M) (ψ : ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ ↦ latCorr κ ℓ M ψ m (Nat.floor (t / (ℓ / ((2 ^ m * M : ℕ) : ℝ)))))
      atTop (nhds (inner ℝ ψ (damp κ t ψ))) := by
  have hcont : Continuous fun s : ℝ ↦ inner ℝ ψ (damp κ s ψ) := by
    have he : (fun s : ℝ ↦ inner ℝ ψ (damp κ s ψ)) =
        fun s : ℝ ↦ ψ.re * ψ.re + Real.exp (-κ * s) * (ψ.im * ψ.im) :=
      funext fun s ↦ inner_damp_self κ s ψ
    rw [he]
    exact continuous_const.add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hfl := tendsto_floor_mul (a := fun m : ℕ ↦ ℓ / ((2 ^ m * M : ℕ) : ℝ))
    (fun m ↦ div_pos hℓ (side_pos hM m)) (spacing_tendsto_zero ℓ hM) ht
  exact (hcont.tendsto t).comp hfl

/-- At `κ = log (20 / 17) / ℓ` and for `ψ` orthogonal to `1`, the number `latCorr` at the step
    `k` is at most `exp (-(log (20 / 17) / (2 ^ m * M)) * k)` times its value at the step `0`. -/
theorem latCorr_gap {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) {ψ : ℂ}
    (hψ : inner ℝ (1 : ℂ) ψ = 0) (m k : ℕ) :
    latCorr (Real.log (20 / 17) / ℓ) ℓ M ψ m k ≤
      Real.exp (-(Real.log (20 / 17) / ((2 ^ m * M : ℕ) : ℝ)) * (k : ℝ)) *
        latCorr (Real.log (20 / 17) / ℓ) ℓ M ψ m 0 := by
  have hre : ψ.re = 0 := by
    rw [inner_one_left] at hψ
    exact hψ
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  have hexp : -(Real.log (20 / 17) / ℓ) * ((k : ℝ) * (ℓ / ((2 ^ m * M : ℕ) : ℝ))) =
      -(Real.log (20 / 17) / ((2 ^ m * M : ℕ) : ℝ)) * (k : ℝ) := by
    calc -(Real.log (20 / 17) / ℓ) * ((k : ℝ) * (ℓ / ((2 ^ m * M : ℕ) : ℝ)))
        = -(Real.log (20 / 17) * (ℓ / ℓ)) * (k : ℝ) / ((2 ^ m * M : ℕ) : ℝ) := by ring
      _ = -(Real.log (20 / 17) / ((2 ^ m * M : ℕ) : ℝ)) * (k : ℝ) := by
          rw [div_self hℓ0, mul_one]
          ring
  have h0 : latCorr (Real.log (20 / 17) / ℓ) ℓ M ψ m 0 = ψ.im * ψ.im := by
    rw [latCorr_zero, Complex.sq_norm, Complex.normSq_apply, hre, mul_zero, zero_add]
  have hk : latCorr (Real.log (20 / 17) / ℓ) ℓ M ψ m k =
      Real.exp (-(Real.log (20 / 17) / ((2 ^ m * M : ℕ) : ℝ)) * (k : ℝ)) *
        (ψ.im * ψ.im) := by
    unfold latCorr
    rw [inner_damp_self, hre, hexp]
    ring
  exact le_of_eq (by rw [hk, h0])

/-- **`LD2` (`limitDataOnComplex`).** For `ℓ > 0`, a side `M ≥ 1` and any sequence `y`: a
    `ContinuumSchwingerLimitData4D ℓ M y` on the complex numbers as a real space. -/
def limitDataOnComplex {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} (hM : 1 ≤ M) (y : ℕ → ℝ) :
    ContinuumSchwingerLimitData4D ℓ M y where
  H := ℂ
  Ω := 1
  hΩ_norm := norm_one
  P := damp (Real.log (20 / 17) / ℓ)
  hP_zero := damp_zero _
  hP_add := fun s t _ _ ↦ damp_add _ s t
  hP_symm := fun t _ u v ↦ damp_symm _ t u v
  hP_vac := fun t _ ↦ damp_one _ t
  hP_contr := fun _ ht u ↦ damp_norm_le (div_pos (Real.log_pos (by norm_num)) hℓ).le ht u
  C_lat := latCorr (Real.log (20 / 17) / ℓ) ℓ M
  hC0_lat_nn := fun ψ _ m ↦ latCorr_nonneg _ ℓ M ψ m 0
  hC0_lim := fun ψ _ ↦ by
    have he : (fun m : ℕ ↦ latCorr (Real.log (20 / 17) / ℓ) ℓ M ψ m 0) = fun _ ↦ ‖ψ‖ ^ 2 :=
      funext fun m ↦ latCorr_zero _ ℓ M ψ m
    rw [he]
    exact tendsto_const_nhds
  hC_lim := fun ψ _ _ ht ↦ latCorr_tendsto _ hℓ hM ψ ht
  hlattice_gap := fun _ hψ m k ↦ latCorr_gap hℓ M hψ m k
  ψ_exc := Complex.I
  t₀ := 1
  B_exc := 1
  ε_exc := Real.exp (-(Real.log (20 / 17) / ℓ))
  ht₀_pos := one_pos
  hε_pos := Real.exp_pos _
  hψ_orth := by rw [inner_one_left, Complex.I_re]
  hψ_norm_le := le_of_eq (by rw [Complex.sq_norm, Complex.normSq_I])
  hψ_surv := le_of_eq (by
    rw [inner_damp_self, Complex.I_re, Complex.I_im]
    norm_num)
  S₂_lat := fun _ _ _ ↦ 0
  S₄_lat := fun _ _ _ _ _ ↦ 1
  S₂ := fun _ _ ↦ 0
  S₄ := fun _ _ _ _ ↦ 1
  hS₂_lim := fun _ _ ↦ tendsto_const_nhds
  hS₄_lim := fun _ _ _ _ ↦ tendsto_const_nhds
  hS₂_dim6 := fun _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩
  hS₄_dim6 := fun _ _ _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩
  x_ng := 0
  c₄ := 1
  hc₄_pos := one_pos
  hursell_floor := Filter.Eventually.of_forall fun _ ↦ by simp [ursell4Diag]

/-- **`LD2` (`continuumLimitPart`).** The part `continuum_limit` of
    `FinalClayFrontierPremises4D A c_R ℓ`, for every function `A`, every `c_R` and every
    `ℓ > 0`. -/
def continuumLimitPart (A : ℝ → ℕ → ℝ) (c_R : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ (M : ℕ) (y err : ℕ → ℝ), 1 ≤ M → (∀ m, 0 ≤ err m) → Summable err →
      (∀ m, (11 / (24 * Real.pi ^ 2)) * c_R ≤ y m) → (∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80) →
      (∀ m, |y (m + 1) - twoLoopStep ((11 / (24 * Real.pi ^ 2)) * c_R) (y m)| ≤ err m) →
      Tendsto y atTop atTop → ContinuumSchwingerLimitData4D ℓ M y :=
  fun _ y _ hM _ _ _ _ _ _ ↦ limitDataOnComplex hℓ hM y

/-! ## Section 3 (`LD3`). The assembly from its first two parts -/

/-- **`LD3` (`premisesOfCrossoverAndUVStep`).** FROM a `CrossoverToUnboundedCold4D A` and a
    `BalabanUVTransferStep4D` of `A` at `c₁ = (11 / (24 * π ^ 2)) * c_R`, with `ℓ > 0`: a
    `FinalClayFrontierPremises4D A c_R ℓ`. -/
def premisesOfCrossoverAndUVStep {A : ℝ → ℕ → ℝ} {c_R ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcross : CrossoverToUnboundedCold4D A) {β_uv₀ C_β C₂ C_bd κ_KP : ℝ}
    (huv : BalabanUVTransferStep4D A ((11 / (24 * Real.pi ^ 2)) * c_R) β_uv₀ C_β C₂ C_bd κ_KP) :
    FinalClayFrontierPremises4D A c_R ℓ where
  crossover := hcross
  β_uv₀ := β_uv₀
  C_β := C_β
  C₂ := C₂
  C_bd := C_bd
  κ_KP := κ_KP
  uv_step := huv
  continuum_limit := continuumLimitPart A c_R hℓ

/-- **`LD3` (`assembly_of_crossover_and_uv_step`).** FROM a `CrossoverToUnboundedCold4D A` and
    a `BalabanUVTransferStep4D` of `A` at `c₁ = (11 / (24 * π ^ 2)) * c_R`, with `ℓ > 0`: the
    conclusion of `final_current_state_to_clay_standard_4D`. -/
theorem assembly_of_crossover_and_uv_step {A : ℝ → ℕ → ℝ} {c_R ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcross : CrossoverToUnboundedCold4D A) {β_uv₀ C_β C₂ C_bd κ_KP : ℝ}
    (huv : BalabanUVTransferStep4D A ((11 / (24 * Real.pi ^ 2)) * c_R) β_uv₀ C_β C₂ C_bd κ_KP) :
    ∃ (𝒯 : ClayStandardYangMills4D c_R ℓ) (M : ℕ) (y err : ℕ → ℝ),
      0 < 𝒯.Δ ∧ 𝒯.Δ = Real.log (20 / 17) / ℓ ∧ 1 ≤ M ∧ Summable err ∧
      (∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80) ∧ Tendsto y atTop atTop :=
  final_current_state_to_clay_standard_4D hℓ finalCurrentStateLedger4D_proved
    (premisesOfCrossoverAndUVStep hℓ hcross huv)

/-! ## Section 4 (`LD4`). The premises at the zero function -/

/-- At the function `A = 0` the statement `CrossoverToUnboundedCold4D` holds. -/
theorem crossover_zero : CrossoverToUnboundedCold4D (fun _ _ ↦ (0 : ℝ)) :=
  .via_replica_coalescence fun B ↦ ⟨B, 1, 1, 1, 1, le_rfl, le_rfl, one_pos, one_pos,
    by norm_num, by norm_num, by simp⟩

/-- At the function `A = 0` the statement `BalabanUVTransferStep4D` holds for every `c₁ > 0`,
    with the threshold `1`, the three constants `0` and the radius `1`. -/
theorem uv_step_zero {c₁ : ℝ} (hc₁ : 0 < c₁) :
    BalabanUVTransferStep4D (fun _ _ ↦ (0 : ℝ)) c₁ 1 0 0 0 1 where
  hc₁ := hc₁
  hβ₀ := one_pos
  hCβ := le_rfl
  hC₂ := le_rfl
  hCbd := le_rfl
  hκ := one_pos
  hA_nn := fun _ _ ↦ le_rfl
  hstep := fun _ y _ _ _ ↦ ⟨twoLoopStep c₁ y, by simp, by simp⟩

/-- **`LD4` (`clayStandard_nonempty`).** For `c_R > 0` and `ℓ > 0` the type
    `ClayStandardYangMills4D c_R ℓ` has an element. -/
theorem clayStandard_nonempty {c_R ℓ : ℝ} (hc : 0 < c_R) (hℓ : 0 < ℓ) :
    Nonempty (ClayStandardYangMills4D c_R ℓ) := by
  have hc₁ : 0 < (11 / (24 * Real.pi ^ 2)) * c_R := by positivity
  obtain ⟨𝒯, -⟩ := assembly_of_crossover_and_uv_step hℓ crossover_zero (uv_step_zero hc₁)
  exact ⟨𝒯⟩

/-! ## Section 5 (`LD5`). The comparison along a chain of the transfer step -/

/-- If `u m ≥ 0`, `u (m + 1) ≤ q * u m + ε m` with `0 ≤ q < 1`, and `ε m → 0`, then
    `u m → 0`. -/
theorem tendsto_zero_of_contraction {u ε : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ m, 0 ≤ u m) (hstep : ∀ m, u (m + 1) ≤ q * u m + ε m)
    (hε : Tendsto ε atTop (nhds 0)) : Tendsto u atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ : 0 < (1 - q) * (η / 2) := mul_pos (by linarith) (by linarith)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hε.eventually (gt_mem_nhds hδ))
  have hbound : ∀ k : ℕ, u (m₀ + k) ≤ q ^ k * u m₀ + (η / 2) * (1 - q ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (m₀ + k)
      have h2 : ε (m₀ + k) < (1 - q) * (η / 2) := hm₀ (m₀ + k) (Nat.le_add_right _ _)
      have h3 : q * u (m₀ + k) ≤ q * (q ^ k * u m₀ + (η / 2) * (1 - q ^ k)) :=
        mul_le_mul_of_nonneg_left ih hq0
      have e : m₀ + (k + 1) = m₀ + k + 1 := rfl
      rw [e, pow_succ]
      linarith
  have hpow : Tendsto (fun k : ℕ ↦ q ^ k * u m₀) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (u m₀)
    rwa [zero_mul] at h
  obtain ⟨k₀, hk₀⟩ :=
    Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨m₀ + k₀, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = m₀ + k := ⟨n - m₀, by omega⟩
  have hk : k₀ ≤ k := by omega
  have h1 := hbound k
  have h2 := hk₀ k hk
  have h3 := mul_nonneg (half_pos hη).le (pow_nonneg hq0 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  linarith

/-- **`LD5` (`transfer_chain_tends_to_zero`).** FROM a `BalabanUVTransferStep4D` of `A` and
    values `A y M ≤ 1 / 80` with `M ≥ 1` at unbounded couplings `y`: there are a side `M ≥ 1` and
    a sequence `y` with `A (y m) (2 ^ m * M) ≤ 1 / 80`,
    `|y (m + 1) - twoLoopStep c₁ (y m)| ≤ C_β / (y m) ^ 2` and
    `A (y (m + 1)) (2 ^ (m + 1) * M) ≤ 68 * (A (y m) (2 ^ m * M)) ^ 2 +
    C_bd * (2 * C₂ / (y m) ^ (3 / 2))` for every `m`, with `y m → ∞` and
    `A (y m) (2 ^ m * M) → 0`. -/
theorem transfer_chain_tends_to_zero {A : ℝ → ℕ → ℝ} {c₁ β_uv₀ C_β C₂ C_bd κ_KP : ℝ}
    (hUV : BalabanUVTransferStep4D A c₁ β_uv₀ C_β C₂ C_bd κ_KP)
    (hunb : ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ M : ℕ, 1 ≤ M ∧ A y M ≤ 1 / 80) :
    ∃ (M : ℕ) (y : ℕ → ℝ), 1 ≤ M ∧ (∀ m, A (y m) (2 ^ m * M) ≤ 1 / 80) ∧
      (∀ m, |y (m + 1) - twoLoopStep c₁ (y m)| ≤ C_β / y m ^ 2) ∧
      (∀ m, A (y (m + 1)) (2 ^ (m + 1) * M) ≤
        68 * (A (y m) (2 ^ m * M)) ^ 2 + C_bd * ((2 * C₂) / y m ^ (3 / 2 : ℝ))) ∧
      Tendsto y atTop atTop ∧ Tendsto (fun m ↦ A (y m) (2 ^ m * M)) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁ : 0 < c₁ := hUV.hc₁
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hb : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 := by positivity
  have hT : ∀ y : ℝ, twoLoopStep c₁ y =
      y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y := fun _ ↦ rfl
  obtain ⟨B₀, hB_uv, hB_one, hB_a, hB_sq, hB_bd⟩ : ∃ B₀ : ℝ, β_uv₀ ≤ B₀ ∧ 1 ≤ B₀ ∧
      c₁ * Real.log 2 / 2 ≤ B₀ ∧ Real.sqrt (2 * C_β / (c₁ * Real.log 2)) < B₀ ∧
      3200 * C_bd * C₂ / 3 < B₀ := by
    refine ⟨max (max β_uv₀ (max 1 (c₁ * Real.log 2 / 2)))
      (max (Real.sqrt (2 * C_β / (c₁ * Real.log 2)) + 1) (3200 * C_bd * C₂ / 3 + 1)),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    · exact lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  have hB_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB_one
  have hy_le_rpow : ∀ y : ℝ, B₀ ≤ y → y ≤ y ^ (3 / 2 : ℝ) := by
    intro y hy
    have hy1 : 1 ≤ y := hB_one.trans hy
    have h1 := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rwa [Real.rpow_one] at h1
  have hrem_half : ∀ y : ℝ, B₀ ≤ y → C_β / y ^ 2 ≤ c₁ * Real.log 2 / 2 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hB_pos hy
    have h1 : 2 * C_β / (c₁ * Real.log 2) < y ^ 2 :=
      (Real.sqrt_lt' hy_pos).mp (lt_of_lt_of_le hB_sq hy)
    have h2 : 2 * C_β < y ^ 2 * (c₁ * Real.log 2) := (div_lt_iff₀ ha).mp h1
    rw [div_le_iff₀ (pow_pos hy_pos 2)]
    linarith
  have hbd_ok : ∀ y : ℝ, B₀ ≤ y → C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ)) ≤ 3 / 1600 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hB_pos hy
    have h1 : (2 * C₂) / y ^ (3 / 2 : ℝ) ≤ (2 * C₂) / y :=
      div_le_div_of_nonneg_left (by linarith [hUV.hC₂]) hy_pos (hy_le_rpow y hy)
    have h2 : C_bd * ((2 * C₂) / y) ≤ 3 / 1600 := by
      rw [mul_div_assoc', div_le_iff₀ hy_pos]
      have h3 : 3200 * C_bd * C₂ / 3 ≤ y := (lt_of_lt_of_le hB_bd hy).le
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hUV.hCbd).trans h2
  obtain ⟨y₀, hy₀, M, hM, hcold₀⟩ := hunb B₀
  have hs : ∀ (m : ℕ) (y : ℝ),
      (B₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80) →
      ∃ y' : ℝ, (B₀ + ((m + 1 : ℕ) : ℝ) * (c₁ * Real.log 2 / 2) ≤ y' ∧
        A y' (2 ^ (m + 1) * M) ≤ 1 / 80) ∧ (|y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2 ∧
        A y' (2 ^ (m + 1) * M) ≤
          68 * (A y (2 ^ m * M)) ^ 2 + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ))) := by
    rintro m y ⟨hy, hcold⟩
    have hmnn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2 / 2) :=
      mul_nonneg (Nat.cast_nonneg m) (by linarith)
    have hyB : B₀ ≤ y := by linarith
    have hy0 : 0 < y := lt_of_lt_of_le hB_pos hyB
    obtain ⟨y', hy', hc'⟩ := hUV.hstep (2 ^ m * M) y
      (Nat.mul_pos (pow_pos two_pos m) hM) (hB_uv.trans hyB) hcold
    have e : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
    rw [← e] at hc'
    refine ⟨y', ⟨?_, ?_⟩, hy', hc'⟩
    · have h1 := (abs_le.mp hy').1
      have h2 := hrem_half y hyB
      have h3 : 0 < ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / y := div_pos hb hy0
      rw [hT] at h1
      push_cast
      linarith
    · have hsq : (A y (2 ^ m * M)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hUV.hA_nn y (2 ^ m * M)) hcold 2
      have hbd := hbd_ok y hyB
      linarith
  obtain ⟨f, hP, hQ⟩ := exists_seq_of_step
    (P := fun m y ↦ B₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ y ∧ A y (2 ^ m * M) ≤ 1 / 80)
    (Q := fun m y y' ↦ |y' - twoLoopStep c₁ y| ≤ C_β / y ^ 2 ∧
      A y' (2 ^ (m + 1) * M) ≤
        68 * (A y (2 ^ m * M)) ^ 2 + C_bd * ((2 * C₂) / y ^ (3 / 2 : ℝ)))
    ⟨y₀, by simpa using hy₀, by simpa using hcold₀⟩ hs
  have hgrow : ∀ m : ℕ, B₀ + (m : ℝ) * (c₁ * Real.log 2 / 2) ≤ f m := fun m ↦ (hP m).1
  have htend : Tendsto f atTop atTop :=
    tendsto_atTop_mono hgrow (tendsto_atTop_add_const_left atTop B₀
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)))
  have hrp : Tendsto (fun m : ℕ ↦ (f m) ^ (3 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp htend
  have hε : Tendsto (fun m : ℕ ↦ C_bd * ((2 * C₂) / (f m) ^ (3 / 2 : ℝ))) atTop (nhds 0) := by
    have h : Tendsto (fun m : ℕ ↦ (2 * C₂) / (f m) ^ (3 / 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hrp
    have h' := h.const_mul C_bd
    rwa [mul_zero] at h'
  have hu : ∀ m : ℕ, 0 ≤ A (f m) (2 ^ m * M) := fun m ↦ hUV.hA_nn _ _
  have hstep_u : ∀ m : ℕ, A (f (m + 1)) (2 ^ (m + 1) * M) ≤
      (17 / 20 : ℝ) * A (f m) (2 ^ m * M) + C_bd * ((2 * C₂) / (f m) ^ (3 / 2 : ℝ)) := by
    intro m
    have h1 := (hQ m).2
    have h2 := mul_nonneg (hu m) (sub_nonneg.mpr (hP m).2)
    nlinarith
  exact ⟨M, f, hM, fun m ↦ (hP m).2, fun m ↦ (hQ m).1, fun m ↦ (hQ m).2, htend,
    tendsto_zero_of_contraction (q := 17 / 20) (by norm_num) (by norm_num) hu hstep_u hε⟩

end

end Aperanton.AssemblyLimitDataOnTheComplexNumbers4D
