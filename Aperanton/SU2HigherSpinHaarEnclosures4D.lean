/-
  Aperanton/SU2HigherSpinHaarEnclosures4D.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Clay YM-1:
    Higher-Spin `SU(2) ≅ S³` Weyl–Haar Character Recurrence, Spin-1 (`j = 2`, Adjoint) Analytic
    Enclosures, True `intervalIntegral` Convexity Near `β = 0`, & Kernel-Decidable Joint `(r₁, r₂)`
    Interval-Cover Verifier (Curing `CrossLaneWallReading.R1` and `§40.1 (1, 5)` on Actual Integrals):
    1. `su2BesselCos`, `su2SpinCharWeylNum`, `su2SpinCharRatio`, `su2Spin1CharNum`, `su2CharRatio2`:
       genuine `intervalIntegral` `SU(2)` spin-`n/2` Weyl character numerators and normalized ratios
       across all `n : ℕ`, proving exact three-term Bessel–Weyl character recurrence for every spin
       plus exact spin-1 (`j = 2`, dim 3 adjoint character `4 cos² θ - 1`) identity
       `su2Spin1CharNum β = 4 * su2WeylI2 β - su2WeylI0 β` and
       `su2CharRatio2 β = 1 - 4 * su2CharRatio1 β / β` (`β ≠ 0`);
    2. `su2Spin1_at_zero`, `su2CharRatio1_odd_and_su2CharRatio2_even`, `su2CharRatio2_pos_and_lt_one`,
       `amos_riccati_lower_bound`, & `su2CharRatio2_strictMonoOn`: proves `su2CharRatio2 0 = 0`,
       even parity `su2CharRatio2 (-β) = su2CharRatio2 β`, `0 < su2CharRatio2 β < 1` for all `β > 0`,
       Amos's exact Riccati lower bound `β < β * (su2CharRatio1 β)² + 4 * su2CharRatio1 β`,
       Turán-ratio bound `su2CharRatio2 β < (su2CharRatio1 β)²`, and `StrictMonoOn su2CharRatio2 (Set.Ici 0)`
       (contrasted with `¬ StrictMono su2CharRatio2` on `ℝ`);
    3. `su2CharRatio2_two_sided_bounds` & `su2CharRatio2_not_concave_near_zero`: proves for all `β > 0`
       the sharp two-sided bounds `β² / (24 + 4 β + β²) < su2CharRatio2 β < β² / 24` and
       `su2CharRatio2 β < β / (4 + β)`, deducing **directly on the actual `intervalIntegral`
       `su2CharRatio2`** (NOT a rational toy model) that `su2CharRatio2 1 < (su2CharRatio2 0 + su2CharRatio2 2) / 2`,
       `∀ b ∈ (0, 3], su2CharRatio2 (b / 2) < (su2CharRatio2 0 + su2CharRatio2 b) / 2`, and
       `∀ B > 0, ¬ ConcaveOn ℝ (Set.Icc 0 B) su2CharRatio2`, proving why certified covers MUST use
       monotonicity rather than concavity;
    4. `SU2Spin12Subbox`, `checkSU2Spin12CoverBool`, `checkSU2Spin12CoverBool_sound`, &
       `anti_R1_spin12_zero_and_tight_rows_refused_and_five_box_certified`: kernel-decidable
       (`decide +kernel`) joint `(r₁, r₂)` cover verifier over `[1/860, 150]`, refusing
       `[⟨1/860, 150, 0, 0, 0, 0⟩]` (`= false`) while certifying `su2Spin12FiveBoxCover` (`= true`).

  Serves: `DOCS/III-DEKASTYLON-...-PREREGISTRATION.md` YM-1 (staked at `70669b0a34`).
  Law 51 Scope: Exact single-link `SU(2)` higher-spin Weyl–Haar character integrals, non-concavity,
  and joint `(r₁, r₂)` rational cover soundness; multi-link 4D lattice mass-gap (`UNB`) remains open.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.SU2HaarBesselEnclosure4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.SU2HigherSpinHaarEnclosures4D

open MeasureTheory Set Filter Topology
open Aperanton.SU2HaarBesselEnclosure4D

/-! ## Section 1. General Spin-`n/2` `SU(2)` Weyl–Bessel Character Recurrence & Spin-1 Definitions -/

/-- `n`-th modified-Bessel cosine integral `C_n(β) = ∫_0^π e^{β cos θ} cos(n θ) dθ` (`= π I_n(β)`). -/
noncomputable def su2BesselCos (n : ℕ) (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)

/-- Unnormalized `SU(2)` spin-`n/2` (`dim = n + 1`) Weyl character integral
    `W_n(β) = ∫_0^π e^{β cos θ} sin((n + 1) θ) sin θ dθ = ∫_0^π e^{β cos θ} χ_{n/2}(θ) sin² θ dθ`. -/
noncomputable def su2SpinCharWeylNum (n : ℕ) (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    Real.exp (β * Real.cos θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ

/-- Normalized `SU(2)` spin-`n/2` (`dim = n + 1`) character ratio
    `r_n(β) = W_n(β) / ((n + 1) I₀(β)) = I_{n+1}^{Bessel}(β) / I_1^{Bessel}(β)`. -/
noncomputable def su2SpinCharRatio (n : ℕ) (β : ℝ) : ℝ :=
  su2SpinCharWeylNum n β / (((n + 1 : ℕ) : ℝ) * su2WeylI0 β)

/-- `SU(2)` spin-1 (`j = 2`, dim-3 adjoint character `sin(3θ)/sin(θ) = 4 cos² θ - 1`) Weyl numerator
    `su2Spin1CharNum β = ∫_0^π e^{β cos θ} (4 cos² θ - 1) sin² θ dθ`. -/
noncomputable def su2Spin1CharNum (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    Real.exp (β * Real.cos θ) * (4 * (Real.cos θ) ^ 2 - 1) * (Real.sin θ) ^ 2

/-- Normalized `SU(2)` spin-1 (adjoint) character ratio `r₂(β) = su2Spin1CharNum β / (3 * su2WeylI0 β)`. -/
noncomputable def su2CharRatio2 (β : ℝ) : ℝ :=
  su2Spin1CharNum β / (3 * su2WeylI0 β)

/-- Third `SU(2)` Weyl cosine moment `I₃(β) = ∫_0^π e^{β cos θ} cos³ θ sin² θ dθ`. -/
noncomputable def su2WeylI3 (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 3 * (Real.sin θ) ^ 2

private lemma sin_nat_mul_pi_eq_zero (k : ℕ) : Real.sin ((k : ℝ) * Real.pi) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : (((k + 1 : ℕ) : ℝ) * Real.pi) = (k : ℝ) * Real.pi + Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add_pi, ih, neg_zero]

/-- Exact alignment of the general spin-`n/2` Weyl family at `n = 0, 1, 2` with `su2WeylI0`,
    `su2WeylI1`, `su2CharRatio1`, `su2Spin1CharNum`, and `su2CharRatio2`. -/
theorem su2SpinChar_low_spins_alignment (β : ℝ) :
    su2SpinCharWeylNum 0 β = su2WeylI0 β ∧
    su2SpinCharRatio 0 β = 1 ∧
    su2SpinCharWeylNum 1 β = 2 * su2WeylI1 β ∧
    su2SpinCharRatio 1 β = su2CharRatio1 β ∧
    su2SpinCharWeylNum 2 β = su2Spin1CharNum β ∧
    su2SpinCharRatio 2 β = su2CharRatio2 β := by
  have hI0_ne := (su2WeylI0_pos_and_ratio_lt_one β).1.ne'
  have h0 : su2SpinCharWeylNum 0 β = su2WeylI0 β := by
    unfold su2SpinCharWeylNum su2WeylI0
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h1t : (((0 + 1 : ℕ) : ℝ) * θ) = θ := by push_cast; ring
    rw [h1t]
    ring
  have hr0 : su2SpinCharRatio 0 β = 1 := by
    unfold su2SpinCharRatio
    rw [h0]
    push_cast
    field_simp [hI0_ne]
  have h1 : su2SpinCharWeylNum 1 β = 2 * su2WeylI1 β := by
    unfold su2SpinCharWeylNum su2WeylI1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h2t : (((1 + 1 : ℕ) : ℝ) * θ) = 2 * θ := by push_cast; ring
    rw [h2t, Real.sin_two_mul]
    ring
  have hr1 : su2SpinCharRatio 1 β = su2CharRatio1 β := by
    unfold su2SpinCharRatio su2CharRatio1
    rw [h1]
    push_cast
    field_simp [hI0_ne]
  have h2 : su2SpinCharWeylNum 2 β = su2Spin1CharNum β := by
    unfold su2SpinCharWeylNum su2Spin1CharNum
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h3t : (((2 + 1 : ℕ) : ℝ) * θ) = 2 * θ + θ := by push_cast; ring
    rw [h3t, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hr2 : su2SpinCharRatio 2 β = su2CharRatio2 β := by
    unfold su2SpinCharRatio su2CharRatio2
    rw [h2]
    push_cast
    rfl
  exact ⟨h0, hr0, h1, hr1, h2, hr2⟩

/-- Exact trigonometric Bessel difference `2 W_n(β) = C_n(β) - C_{n+2}(β)` for all `n : ℕ, β : ℝ`. -/
theorem su2SpinCharWeylNum_two_mul_eq_bessel_diff (n : ℕ) (β : ℝ) :
    2 * su2SpinCharWeylNum n β = su2BesselCos n β - su2BesselCos (n + 2) β := by
  have hcn : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hcn2 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  unfold su2SpinCharWeylNum su2BesselCos
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hcn hcn2]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have ha : (n : ℝ) * θ = (((n + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
  have hb : (((n + 2 : ℕ) : ℝ) * θ) = (((n + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
  rw [ha, hb, Real.cos_sub, Real.cos_add]
  ring

/-- Exact FTC Bessel–Weyl bridge `(n + 1) C_{n+1}(β) = β W_n(β)` for every `n : ℕ` and `β : ℝ`. -/
theorem su2BesselCos_succ_eq_beta_weyl (n : ℕ) (β : ℝ) :
    ((n + 1 : ℕ) : ℝ) * su2BesselCos (n + 1) β = β * su2SpinCharWeylNum n β := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ)
  let F : ℝ → ℝ := fun θ ↦ Real.exp (β * Real.cos θ) * Real.sin (k * θ)
  let f' : ℝ → ℝ := fun θ ↦
    k * (Real.exp (β * Real.cos θ) * Real.cos (k * θ)) -
    β * (Real.exp (β * Real.cos θ) * Real.sin (k * θ) * Real.sin θ)
  have hderiv : ∀ θ : ℝ, HasDerivAt F (f' θ) θ := fun θ ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (β * Real.cos x))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul β).exp
    have hsin : HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * θ) * k) θ := by
      have hk : HasDerivAt (fun x : ℝ ↦ k * x) k θ := by
        simpa using (hasDerivAt_id θ).const_mul k
      exact (Real.hasDerivAt_sin (k * θ)).comp θ hk
    exact (hexp.mul hsin).congr_deriv (by dsimp [f']; ring)
  have h1_cont : Continuous (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos (k * θ)) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h2_cont : Continuous (fun θ ↦ Real.exp (β * Real.cos θ) * Real.sin (k * θ) * Real.sin θ) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul Real.continuous_sin
  have hint1 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos (k * θ)) volume 0 Real.pi :=
    h1_cont.intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * Real.sin (k * θ) * Real.sin θ) volume 0 Real.pi :=
    h2_cont.intervalIntegrable 0 Real.pi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hderiv θ) ((hint1.const_mul k).sub (hint2.const_mul β))
  have hends : F Real.pi - F 0 = 0 := by
    dsimp [F, k]
    simp only [sin_nat_mul_pi_eq_zero, mul_zero, Real.sin_zero, sub_self]
  rw [hends] at hftc
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, f' θ) =
      k * su2BesselCos (n + 1) β - β * su2SpinCharWeylNum n β := by
    dsimp [f', k]
    rw [intervalIntegral.integral_sub (hint1.const_mul k) (hint2.const_mul β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  linarith

/-- **General Spin-`n/2` Three-Term Weyl Character Recurrence (`su2SpinCharRatio_three_term_recurrence`):**
    For all `m : ℕ` and `β ≠ 0`:
    `r_{m+2}(β) = r_m(β) - (2 (m + 2) / β) * r_{m+1}(β)`. -/
theorem su2SpinCharRatio_three_term_recurrence (m : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    2 * ((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * su2SpinCharWeylNum (m + 1) β =
      ((m + 3 : ℕ) : ℝ) * β * su2SpinCharWeylNum m β -
      ((m + 1 : ℕ) : ℝ) * β * su2SpinCharWeylNum (m + 2) β ∧
    su2SpinCharRatio (m + 2) β =
      su2SpinCharRatio m β - (2 * ((m + 2 : ℕ) : ℝ) / β) * su2SpinCharRatio (m + 1) β := by
  have hdiff := su2SpinCharWeylNum_two_mul_eq_bessel_diff (m + 1) β
  have hc1 := su2BesselCos_succ_eq_beta_weyl m β
  have hc3 := su2BesselCos_succ_eq_beta_weyl (m + 2) β
  have hnum : 2 * ((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * su2SpinCharWeylNum (m + 1) β =
      ((m + 3 : ℕ) : ℝ) * β * su2SpinCharWeylNum m β -
      ((m + 1 : ℕ) : ℝ) * β * su2SpinCharWeylNum (m + 2) β := by
    linear_combination
      ((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * hdiff +
      ((m + 3 : ℕ) : ℝ) * hc1 - ((m + 1 : ℕ) : ℝ) * hc3
  refine ⟨hnum, ?_⟩
  have hI0_ne := (su2WeylI0_pos_and_ratio_lt_one β).1.ne'
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold su2SpinCharRatio
  have h12 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  have h23 : ((m + 2 + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h12, h23]
  field_simp [hβ, hI0_ne, hm1, hm2, hm3]
  linear_combination hnum

/-! ## Section 2. Spin-1 (`su2Spin1CharNum`, `su2CharRatio2`) Identities, Parity, & Strict Monotonicity -/

/-- Moment decomposition `su2Spin1CharNum β = 4 * su2WeylI2 β - su2WeylI0 β` and exact Bessel
    relation `β * su2Spin1CharNum β = 3 * β * su2WeylI0 β - 12 * su2WeylI1 β`. -/
theorem su2Spin1CharNum_eq_and_bessel (β : ℝ) :
    su2Spin1CharNum β = 4 * su2WeylI2 β - su2WeylI0 β ∧
    β * su2Spin1CharNum β = 3 * β * su2WeylI0 β - 12 * su2WeylI1 β := by
  have hf0 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hf2 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.pow 2)).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hdecomp : su2Spin1CharNum β = 4 * su2WeylI2 β - su2WeylI0 β := by
    unfold su2Spin1CharNum su2WeylI2 su2WeylI0
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (β * Real.cos θ) * (4 * (Real.cos θ) ^ 2 - 1) * (Real.sin θ) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (4 * (Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2) -
            Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub (hf2.const_mul 4) hf0,
      intervalIntegral.integral_const_mul]
  have hbessel := (su2Weyl_three_I1_eq_beta_sin4 β).2
  refine ⟨hdecomp, ?_⟩
  linear_combination β * hdecomp + 4 * hbessel

/-- **Exact Spin-1 Bessel Character Ratio Identity (`su2CharRatio2_eq_one_sub_four_ratio1_div`):**
    For all `β ≠ 0`, `su2CharRatio2 β = 1 - 4 * su2CharRatio1 β / β`. -/
theorem su2CharRatio2_eq_one_sub_four_ratio1_div {β : ℝ} (hβ : β ≠ 0) :
    su2CharRatio2 β = 1 - 4 * su2CharRatio1 β / β := by
  have hI0_ne := (su2WeylI0_pos_and_ratio_lt_one β).1.ne'
  have hb := (su2Spin1CharNum_eq_and_bessel β).2
  unfold su2CharRatio2 su2CharRatio1
  field_simp [hβ, hI0_ne]
  linear_combination hb

/-- Exact values at `β = 0`: `su2Spin1CharNum 0 = 0`, `su2CharRatio2 0 = 0`, `su2WeylI2 0 = π / 8`. -/
theorem su2Spin1_at_zero :
    su2Spin1CharNum 0 = 0 ∧
    su2CharRatio2 0 = 0 ∧
    su2WeylI2 0 = Real.pi / 8 := by
  have hnum0 : su2Spin1CharNum 0 = 0 := by
    unfold su2Spin1CharNum
    simp only [zero_mul, Real.exp_zero, one_mul]
    let G : ℝ → ℝ := fun θ ↦ (Real.sin θ) ^ 3 * Real.cos θ
    have hderiv : ∀ θ : ℝ, HasDerivAt G ((4 * (Real.cos θ) ^ 2 - 1) * (Real.sin θ) ^ 2) θ :=
      fun θ ↦ by
        have hs3 : HasDerivAt (fun x ↦ (Real.sin x) ^ 3) (3 * (Real.sin θ) ^ 2 * Real.cos θ) θ :=
          ((Real.hasDerivAt_sin θ).pow 3).congr_deriv (by ring)
        have hp := hs3.mul (Real.hasDerivAt_cos θ)
        refine hp.congr_deriv ?_
        have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        calc 3 * (Real.sin θ) ^ 2 * Real.cos θ * Real.cos θ + (Real.sin θ) ^ 3 * (-Real.sin θ)
            = (Real.sin θ) ^ 2 * (3 * (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) := by ring
          _ = (Real.sin θ) ^ 2 * (3 * (Real.cos θ) ^ 2 - (1 - (Real.cos θ) ^ 2)) := by
              conv_lhs => rhs; rw [hsc]
          _ = (4 * (Real.cos θ) ^ 2 - 1) * (Real.sin θ) ^ 2 := by ring
    have hcont : Continuous (fun θ ↦ (4 * (Real.cos θ) ^ 2 - 1) * (Real.sin θ) ^ 2) :=
      ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).mul
        (Real.continuous_sin.pow 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hderiv θ) (hcont.intervalIntegrable 0 Real.pi)
    rw [hftc]
    dsimp [G]
    rw [Real.sin_pi, Real.sin_zero]
    ring
  have hr0 : su2CharRatio2 0 = 0 := by
    unfold su2CharRatio2
    rw [hnum0, zero_div]
  have hI20 : su2WeylI2 0 = Real.pi / 8 := by
    have hd := (su2Spin1CharNum_eq_and_bessel 0).1
    have hI00 := su2Weyl_at_zero.1
    linarith
  exact ⟨hnum0, hr0, hI20⟩

/-- Exact reflection parity under `θ ↦ π - θ`: `su2CharRatio1` is odd and `su2CharRatio2` is even. -/
theorem su2CharRatio1_odd_and_su2CharRatio2_even (β : ℝ) :
    su2WeylI0 (-β) = su2WeylI0 β ∧
    su2WeylI1 (-β) = -su2WeylI1 β ∧
    su2CharRatio1 (-β) = -su2CharRatio1 β ∧
    su2Spin1CharNum (-β) = su2Spin1CharNum β ∧
    su2CharRatio2 (-β) = su2CharRatio2 β := by
  have hI0 : su2WeylI0 (-β) = su2WeylI0 β := by
    unfold su2WeylI0
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    have hexp_arg : β * -Real.cos θ = -β * Real.cos θ := by ring
    rw [hexp_arg]
  have hI1 : su2WeylI1 (-β) = -su2WeylI1 β := by
    unfold su2WeylI1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    have hexp_arg : β * -Real.cos θ = -β * Real.cos θ := by ring
    rw [hexp_arg]
    ring
  have hr1 : su2CharRatio1 (-β) = -su2CharRatio1 β := by
    unfold su2CharRatio1
    rw [hI1, hI0, neg_div]
  have hN2 : su2Spin1CharNum (-β) = su2Spin1CharNum β := by
    unfold su2Spin1CharNum
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.exp (β * Real.cos θ) * (4 * (Real.cos θ) ^ 2 - 1) * (Real.sin θ) ^ 2) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    have hexp_arg : β * -Real.cos θ = -β * Real.cos θ := by ring
    rw [hexp_arg]
    ring
  have hr2 : su2CharRatio2 (-β) = su2CharRatio2 β := by
    unfold su2CharRatio2
    rw [hN2, hI0]
  exact ⟨hI0, hI1, hr1, hN2, hr2⟩

/-- Strict positivity and `< 1` bound: for all `β > 0`, `0 < su2Spin1CharNum β`,
    `0 < su2CharRatio2 β`, and `su2CharRatio2 β < 1`. -/
theorem su2CharRatio2_pos_and_lt_one {β : ℝ} (hβ : 0 < β) :
    0 < su2Spin1CharNum β ∧
    0 < su2CharRatio2 β ∧
    su2CharRatio2 β < 1 := by
  have hI0_pos := (su2WeylI0_pos_and_ratio_lt_one β).1
  have hr1_pos := (su2WeylI1_pos_of_pos hβ).2
  have hr1_lt := (su2CharRatio1_two_sided_bounds hβ).2.1
  have hr2_eq := su2CharRatio2_eq_one_sub_four_ratio1_div hβ.ne'
  have hdiv_lt : 4 * su2CharRatio1 β / β < 1 := by
    rw [div_lt_one hβ]
    linarith
  have hdiv_pos : 0 < 4 * su2CharRatio1 β / β := by positivity
  have hr2_pos : 0 < su2CharRatio2 β := by linarith
  have hr2_lt : su2CharRatio2 β < 1 := by linarith
  have hN2_pos : 0 < su2Spin1CharNum β := by
    have h3I0 : 0 < 3 * su2WeylI0 β := by positivity
    have hprod := mul_pos hr2_pos h3I0
    have hid : su2CharRatio2 β * (3 * su2WeylI0 β) = su2Spin1CharNum β := by
      unfold su2CharRatio2; field_simp [hI0_pos.ne']
    rwa [hid] at hprod
  exact ⟨hN2_pos, hr2_pos, hr2_lt⟩

private lemma hasDerivAt_weyl_weighted2
    (w : ℝ → ℝ) (hw_cont : Continuous w) {B : ℝ} (_hB_nn : 0 ≤ B)
    (hw_bdd : ∀ θ : ℝ, |w θ| ≤ B) (β : ℝ) :
    HasDerivAt
      (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, Real.exp (b * Real.cos θ) * w θ)
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos θ * w θ) β := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  letI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hrew_F : (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, Real.exp (b * Real.cos θ) * w θ) =
      fun b : ℝ ↦ ∫ θ, Real.exp (b * Real.cos θ) * w θ ∂μ := by
    ext b
    exact intervalIntegral.integral_of_le Real.pi_pos.le
  have hrew_F' : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos θ * w θ) =
      ∫ θ, Real.exp (β * Real.cos θ) * Real.cos θ * w θ ∂μ :=
    intervalIntegral.integral_of_le Real.pi_pos.le
  rw [hrew_F, hrew_F']
  have h_bound : ∀ᵐ θ ∂μ, ∀ b ∈ Metric.ball β 1,
      ‖Real.exp (b * Real.cos θ) * Real.cos θ * w θ‖ ≤ Real.exp (|β| + 1) * B := by
    refine Filter.Eventually.of_forall fun θ b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb1 : |b| ≤ |β| + 1 := by
      have := abs_sub_abs_le_abs_sub b β
      linarith
    have hexp : Real.exp (b * Real.cos θ) ≤ Real.exp (|β| + 1) := by
      apply Real.exp_le_exp.mpr
      have h1 : |b * Real.cos θ| ≤ |b| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one θ)
      linarith [(abs_le.mp h1).2]
    have hcw : |Real.cos θ * w θ| ≤ B := by
      rw [abs_mul]
      calc |Real.cos θ| * |w θ|
          ≤ 1 * B := mul_le_mul (Real.abs_cos_le_one θ) (hw_bdd θ) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp hcw (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ θ ∂μ, ∀ b ∈ Metric.ball β 1,
      HasDerivAt (fun b' : ℝ ↦ Real.exp (b' * Real.cos θ) * w θ)
        (Real.exp (b * Real.cos θ) * Real.cos θ * w θ) b := by
    refine Filter.Eventually.of_forall fun θ b _ ↦ ?_
    have h1 : HasDerivAt (fun b' : ℝ ↦ b' * Real.cos θ) (Real.cos θ) b := by
      simpa using (hasDerivAt_id b).mul_const (Real.cos θ)
    exact (h1.exp.mul_const (w θ)).congr_deriv (by ring)
  have hcont_b : ∀ b : ℝ, Continuous (fun θ : ℝ ↦ Real.exp (b * Real.cos θ) * w θ) :=
    fun b ↦ (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul hw_cont
  have hint_β : Integrable (fun θ : ℝ ↦ Real.exp (β * Real.cos θ) * w θ) μ := by
    refine Integrable.mono' (integrable_const (Real.exp |β| * B)) (hcont_b β).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (β * Real.cos θ) ≤ Real.exp |β| := by
      apply Real.exp_le_exp.mpr
      have h1 : |β * Real.cos θ| ≤ |β| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one θ)
      exact (abs_le.mp h1).2
    exact mul_le_mul hexp (hw_bdd θ) (abs_nonneg _) (Real.exp_pos _).le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun (b : ℝ) (θ : ℝ) ↦ Real.exp (b * Real.cos θ) * w θ)
    (F' := fun (b : ℝ) (θ : ℝ) ↦ Real.exp (b * Real.cos θ) * Real.cos θ * w θ)
    (x₀ := β) (bound := fun _ ↦ Real.exp (|β| + 1) * B)
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b ↦ (hcont_b b).aestronglyMeasurable)
    hint_β
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_cos).mul hw_cont).aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2

theorem hasDerivAt_su2WeylI2 (β : ℝ) : HasDerivAt su2WeylI2 (su2WeylI3 β) β := by
  have h := hasDerivAt_weyl_weighted2 (fun θ ↦ (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2)
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)) zero_le_one
    (fun θ ↦ by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      calc (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2
          ≤ 1 * 1 := mul_le_mul (Real.cos_sq_le_one θ) (Real.sin_sq_le_one θ) (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1) β
  have hfn : su2WeylI2 = fun b : ℝ ↦
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (b * Real.cos θ) * ((Real.cos θ) ^ 2 * (Real.sin θ) ^ 2) := by
    ext b; unfold su2WeylI2; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hder : (∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * Real.cos θ * ((Real.cos θ) ^ 2 * (Real.sin θ) ^ 2)) = su2WeylI3 β := by
    unfold su2WeylI3; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hfn, ← hder]
  exact h

theorem hasDerivAt_su2Spin1CharNum (β : ℝ) :
    HasDerivAt su2Spin1CharNum (4 * su2WeylI3 β - su2WeylI1 β) β := by
  have hfn : su2Spin1CharNum = fun b : ℝ ↦ 4 * su2WeylI2 b - su2WeylI0 b :=
    funext fun b ↦ (su2Spin1CharNum_eq_and_bessel b).1
  rw [hfn]
  exact ((hasDerivAt_su2WeylI2 β).const_mul 4).sub (hasDerivAt_su2WeylI0 β)

/-- Exact spin-1 Bessel derivative `(d/dβ)(β⁴ su2Spin1CharNum β) = 3 β⁴ su2WeylI1 β` for all `β ∈ ℝ`. -/
theorem hasDerivAt_pow4_mul_su2Spin1CharNum (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ b ^ 4 * su2Spin1CharNum b) (3 * β ^ 4 * su2WeylI1 β) β := by
  have hfn : (fun b : ℝ ↦ b ^ 4 * su2Spin1CharNum b) =
      fun b : ℝ ↦ 3 * (b ^ 4 * su2WeylI0 b) - 12 * (b ^ 3 * su2WeylI1 b) := by
    ext b
    have hb := (su2Spin1CharNum_eq_and_bessel b).2
    linear_combination b ^ 3 * hb
  rw [hfn]
  have hb4 : HasDerivAt (fun b : ℝ ↦ b ^ 4) (4 * β ^ 3) β := by
    simpa using (hasDerivAt_pow 4 β)
  have h1 := (hb4.mul (hasDerivAt_su2WeylI0 β)).const_mul 3
  have h2 := (hasDerivAt_cube_mul_su2WeylI1 β).const_mul 12
  exact (h1.sub h2).congr_deriv (by ring)

/-- **Amos Riccati Lower Bound & Turán Ratio Inequality (`amos_riccati_lower_bound`):**
    Because `D(b) := b⁴ I₁(b)² + 4 b³ I₁(b) I₀(b) - b⁴ I₀(b)²` satisfies `D(0) = 0` and
    `D'(b) = 2 b³ I₁(b)² > 0` for all `b > 0`, for EVERY `β > 0`:
    1. `0 < β⁴ I₁(β)² + 4 β³ I₁(β) I₀(β) - β⁴ I₀(β)²`;
    2. `β < β * (su2CharRatio1 β)² + 4 * su2CharRatio1 β`;
    3. `su2CharRatio2 β < (su2CharRatio1 β)²`. -/
theorem amos_riccati_lower_bound {β : ℝ} (hβ : 0 < β) :
    0 < β ^ 4 * (su2WeylI1 β) ^ 2 + 4 * β ^ 3 * su2WeylI1 β * su2WeylI0 β -
        β ^ 4 * (su2WeylI0 β) ^ 2 ∧
    β < β * (su2CharRatio1 β) ^ 2 + 4 * su2CharRatio1 β ∧
    su2CharRatio2 β < (su2CharRatio1 β) ^ 2 := by
  let D : ℝ → ℝ := fun b ↦
    b ^ 4 * (su2WeylI1 b) ^ 2 + 4 * (b ^ 3 * su2WeylI1 b) * su2WeylI0 b -
      b ^ 4 * (su2WeylI0 b) ^ 2
  have hD_deriv : ∀ b : ℝ, HasDerivAt D (2 * b ^ 3 * (su2WeylI1 b) ^ 2) b := fun b ↦ by
    have hb4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * b ^ 3) b :=
      (hasDerivAt_pow 4 b).congr_deriv (by push_cast; ring)
    have hI1_sq : HasDerivAt (fun x : ℝ ↦ (su2WeylI1 x) ^ 2)
        (2 * su2WeylI1 b * su2WeylI2 b) b :=
      ((hasDerivAt_su2WeylI1 b).pow 2).congr_deriv (by push_cast; ring)
    have hI0_sq : HasDerivAt (fun x : ℝ ↦ (su2WeylI0 x) ^ 2)
        (2 * su2WeylI0 b * su2WeylI1 b) b :=
      ((hasDerivAt_su2WeylI0 b).pow 2).congr_deriv (by push_cast; ring)
    have ht1 := hb4.mul hI1_sq
    have ht2 := ((hasDerivAt_cube_mul_su2WeylI1 b).const_mul 4).mul (hasDerivAt_su2WeylI0 b)
    have ht3 := hb4.mul hI0_sq
    refine ((ht1.add ht2).sub ht3).congr_deriv ?_
    have hbessel := (su2Weyl_three_I1_eq_beta_sin4 b).2
    linear_combination 2 * b ^ 3 * su2WeylI1 b * hbessel
  have hD_mono : StrictMonoOn D (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun b _ ↦ (hD_deriv b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    rw [(hD_deriv b).deriv]
    have hI1_b := (su2WeylI1_pos_of_pos hb).1
    positivity
  have hD0 : D 0 = 0 := by dsimp [D]; ring
  have hD_pos : 0 < D β := by
    have h := hD_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hβ) hβ
    rwa [hD0] at h
  have hD_pos' : 0 < β ^ 4 * (su2WeylI1 β) ^ 2 + 4 * β ^ 3 * su2WeylI1 β * su2WeylI0 β -
      β ^ 4 * (su2WeylI0 β) ^ 2 := by
    dsimp [D] at hD_pos
    linarith
  have hI0_pos := (su2WeylI0_pos_and_ratio_lt_one β).1
  have hamos : β < β * (su2CharRatio1 β) ^ 2 + 4 * su2CharRatio1 β := by
    unfold su2CharRatio1
    have hdenom : 0 < β ^ 3 * (su2WeylI0 β) ^ 2 := by positivity
    have hq : 0 < (β ^ 4 * (su2WeylI1 β) ^ 2 + 4 * β ^ 3 * su2WeylI1 β * su2WeylI0 β -
        β ^ 4 * (su2WeylI0 β) ^ 2) / (β ^ 3 * (su2WeylI0 β) ^ 2) := div_pos hD_pos' hdenom
    have hrew : (β ^ 4 * (su2WeylI1 β) ^ 2 + 4 * β ^ 3 * su2WeylI1 β * su2WeylI0 β -
        β ^ 4 * (su2WeylI0 β) ^ 2) / (β ^ 3 * (su2WeylI0 β) ^ 2) =
        β * (su2WeylI1 β / su2WeylI0 β) ^ 2 + 4 * (su2WeylI1 β / su2WeylI0 β) - β := by
      field_simp [hβ.ne', hI0_pos.ne']
    linarith
  have hturan : su2CharRatio2 β < (su2CharRatio1 β) ^ 2 := by
    rw [su2CharRatio2_eq_one_sub_four_ratio1_div hβ.ne']
    have hdiv : 1 < (su2CharRatio1 β) ^ 2 + 4 * su2CharRatio1 β / β := by
      have h1 : β / β < (β * (su2CharRatio1 β) ^ 2 + 4 * su2CharRatio1 β) / β :=
        div_lt_div_of_pos_right hamos hβ
      have h2 : β / β = 1 := div_self hβ.ne'
      have h3 : (β * (su2CharRatio1 β) ^ 2 + 4 * su2CharRatio1 β) / β =
          (su2CharRatio1 β) ^ 2 + 4 * su2CharRatio1 β / β := by
        field_simp [hβ.ne']
      linarith
    linarith
  exact ⟨hD_pos', hamos, hturan⟩

/-- Exact derivative of `su2CharRatio2` on `ℝ` and strict positivity for `β > 0`. -/
theorem hasDerivAt_su2CharRatio2_and_pos (β : ℝ) :
    HasDerivAt su2CharRatio2
      (4 * (su2WeylI3 β * su2WeylI0 β - su2WeylI2 β * su2WeylI1 β) /
        (3 * (su2WeylI0 β) ^ 2)) β ∧
    (0 < β →
      0 < su2WeylI3 β * su2WeylI0 β - su2WeylI2 β * su2WeylI1 β ∧
      0 < deriv su2CharRatio2 β) := by
  have hI0_pos := (su2WeylI0_pos_and_ratio_lt_one β).1
  have h3I0_ne : 3 * su2WeylI0 β ≠ 0 := by positivity
  have hN2 := hasDerivAt_su2Spin1CharNum β
  have h3I0 := (hasDerivAt_su2WeylI0 β).const_mul 3
  have hq := hN2.div h3I0 h3I0_ne
  have hder_r2 : HasDerivAt su2CharRatio2
      (4 * (su2WeylI3 β * su2WeylI0 β - su2WeylI2 β * su2WeylI1 β) /
        (3 * (su2WeylI0 β) ^ 2)) β := by
    unfold su2CharRatio2
    refine hq.congr_deriv ?_
    have hd := (su2Spin1CharNum_eq_and_bessel β).1
    rw [hd]
    ring
  refine ⟨hder_r2, fun hβ ↦ ?_⟩
  -- Relate `4 * (I₃ I₀ - I₂ I₁)` to `D(β)` via `(β⁴ N₂)' = 3 β⁴ I₁`
  have hb4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * β ^ 3) β := by
    simpa using (hasDerivAt_pow 4 β)
  have hprod := hb4.mul hN2
  have huniq := hprod.unique (hasDerivAt_pow4_mul_su2Spin1CharNum β)
  -- `huniq : 4 * β ^ 3 * su2Spin1CharNum β + β ^ 4 * (4 * su2WeylI3 β - su2WeylI1 β) = 3 * β ^ 4 * su2WeylI1 β`
  have hd_eq := (su2Spin1CharNum_eq_and_bessel β).1
  have hb_eq := (su2Spin1CharNum_eq_and_bessel β).2
  have hcov_id : β ^ 5 * (4 * (su2WeylI3 β * su2WeylI0 β - su2WeylI2 β * su2WeylI1 β)) =
      12 * (β ^ 4 * (su2WeylI1 β) ^ 2 + 4 * β ^ 3 * su2WeylI1 β * su2WeylI0 β -
        β ^ 4 * (su2WeylI0 β) ^ 2) := by
    linear_combination
      (β * su2WeylI0 β) * huniq -
      (4 * β ^ 3 * su2WeylI0 β + β ^ 4 * su2WeylI1 β) * hb_eq +
      (β ^ 5 * su2WeylI1 β) * hd_eq
  have hD_pos := (amos_riccati_lower_bound hβ).1
  have hb5_pos : 0 < β ^ 5 := by positivity
  have h4cov_pos : 0 < 4 * (su2WeylI3 β * su2WeylI0 β - su2WeylI2 β * su2WeylI1 β) := by
    nlinarith
  have hcov_pos : 0 < su2WeylI3 β * su2WeylI0 β - su2WeylI2 β * su2WeylI1 β := by linarith
  rw [hder_r2.deriv]
  exact ⟨hcov_pos, div_pos h4cov_pos (by positivity)⟩

/-- **Strict Monotonicity of `su2CharRatio2` on `[0, ∞)` (`su2CharRatio2_strictMonoOn`),
    Strict Antitonicity on `(-∞, 0]`, and Refutation of Global `StrictMono` on `ℝ`:** -/
theorem su2CharRatio2_strictMonoOn :
    StrictMonoOn su2CharRatio2 (Set.Ici 0) ∧
    StrictAntiOn su2CharRatio2 (Set.Iic 0) ∧
    ¬ StrictMono su2CharRatio2 := by
  have hmono : StrictMonoOn su2CharRatio2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun b _ ↦ (hasDerivAt_su2CharRatio2_and_pos b).1.continuousAt.continuousWithinAt)
      fun b hb ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    exact (hasDerivAt_su2CharRatio2_and_pos b).2 hb |>.2
  have hanti : StrictAntiOn su2CharRatio2 (Set.Iic 0) := by
    intro a ha b hb hab
    rw [Set.mem_Iic] at ha hb
    have h1 := (su2CharRatio1_odd_and_su2CharRatio2_even a).2.2.2.2
    have h2 := (su2CharRatio1_odd_and_su2CharRatio2_even b).2.2.2.2
    rw [← h1, ← h2]
    exact hmono (show 0 ≤ -b by linarith) (show 0 ≤ -a by linarith) (by linarith)
  refine ⟨hmono, hanti, fun hglob ↦ ?_⟩
  have hlt : su2CharRatio2 (-2) < su2CharRatio2 0 := hglob (by norm_num : (-2 : ℝ) < 0)
  rw [(su2CharRatio1_odd_and_su2CharRatio2_even 2).2.2.2.2, su2Spin1_at_zero.2.1] at hlt
  linarith [(su2CharRatio2_pos_and_lt_one (by norm_num : (0 : ℝ) < 2)).2.1]

/-! ## Section 3. Sharp Two-Sided Analytic Bounds & True `intervalIntegral` Non-Concavity Near `β = 0` -/

/-- **Sharp Analytic Two-Sided Enclosures on `su2CharRatio2 β` (`su2CharRatio2_two_sided_bounds`):**
    For EVERY `β > 0`:
    1. `β ^ 2 / (24 + 4 * β + β ^ 2) < su2CharRatio2 β` (asymptotically exact at BOTH `β → 0` AND `β → ∞`);
    2. `su2CharRatio2 β < β ^ 2 / 24` (exact `β → 0` Taylor curvature);
    3. `su2CharRatio2 β < β / (4 + β)` (asymptotically exact `1 - 4 / β + O(β⁻²)` upper bound at `β → ∞`);
    4. `su2CharRatio2 β < (su2CharRatio1 β) ^ 2`. -/
theorem su2CharRatio2_two_sided_bounds {β : ℝ} (hβ : 0 < β) :
    β ^ 2 / (24 + 4 * β + β ^ 2) < su2CharRatio2 β ∧
    su2CharRatio2 β < β ^ 2 / 24 ∧
    su2CharRatio2 β < β / (4 + β) ∧
    su2CharRatio2 β < (su2CharRatio1 β) ^ 2 := by
  have hI0_pos := (su2WeylI0_pos_and_ratio_lt_one β).1
  -- 1. Lower Padé–Bessel bound `β² / (24 + 4 β + β²) < su2CharRatio2 β`
  let Q2 : ℝ → ℝ := fun b ↦
    (24 + 4 * b + b ^ 2) * (b ^ 4 * su2Spin1CharNum b) - 3 * b ^ 6 * su2WeylI0 b
  have hQ2_deriv : ∀ b : ℝ, HasDerivAt Q2
      (12 * b ^ 3 * ((1 - b) * (b * su2WeylI0 b - 4 * su2WeylI1 b) + b ^ 2 * su2WeylI1 b)) b :=
    fun b ↦ by
      have hp1 : HasDerivAt (fun x : ℝ ↦ 24 + 4 * x + x ^ 2) (4 + 2 * b) b := by
        have hx : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 b := by
          simpa using (hasDerivAt_id b).const_mul 4
        have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by
          simpa using (hasDerivAt_pow 2 b)
        exact (hx.const_add 24).add hx2
      have hp2 := hasDerivAt_pow4_mul_su2Spin1CharNum b
      have hb6 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 6) (18 * b ^ 5) b :=
        ((hasDerivAt_pow 6 b).const_mul 3).congr_deriv (by push_cast; ring)
      have hp3 := hb6.mul (hasDerivAt_su2WeylI0 b)
      refine ((hp1.mul hp2).sub hp3).congr_deriv ?_
      have hb_eq := (su2Spin1CharNum_eq_and_bessel b).2
      linear_combination (4 + 2 * b) * b ^ 3 * hb_eq
  have hQ2_mono : StrictMonoOn Q2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun b _ ↦ (hQ2_deriv b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    rw [(hQ2_deriv b).deriv]
    have hI0_b := (su2WeylI0_pos_and_ratio_lt_one b).1
    have hI1_b := (su2WeylI1_pos_of_pos hb).1
    have hbds1 := su2CharRatio1_two_sided_bounds hb
    have h4I1_lt : 4 * su2WeylI1 b < b * su2WeylI0 b := by
      have h := hbds1.2.1
      unfold su2CharRatio1 at h
      rw [div_lt_div_iff₀ hI0_b (by norm_num)] at h
      linarith
    have hbI0_lt : b * su2WeylI0 b < (4 + b) * su2WeylI1 b := by
      have h := hbds1.1
      unfold su2CharRatio1 at h
      rw [div_lt_div_iff₀ (by positivity) hI0_b] at h
      linarith
    have hbrack_pos : 0 < (1 - b) * (b * su2WeylI0 b - 4 * su2WeylI1 b) + b ^ 2 * su2WeylI1 b := by
      by_cases hb1 : b ≤ 1
      · have h1mb : 0 ≤ 1 - b := by linarith
        have hdiff : 0 < b * su2WeylI0 b - 4 * su2WeylI1 b := by linarith
        have hprod1 : 0 ≤ (1 - b) * (b * su2WeylI0 b - 4 * su2WeylI1 b) :=
          mul_nonneg h1mb hdiff.le
        have hprod2 : 0 < b ^ 2 * su2WeylI1 b := by positivity
        linarith
      · push Not at hb1
        have hbm1 : 0 < b - 1 := by linarith
        have hdiff_ub : b * su2WeylI0 b - 4 * su2WeylI1 b < b * su2WeylI1 b := by linarith
        have hmul_lt : (b - 1) * (b * su2WeylI0 b - 4 * su2WeylI1 b) <
            (b - 1) * (b * su2WeylI1 b) := mul_lt_mul_of_pos_left hdiff_ub hbm1
        have hpos_bI1 : 0 < b * su2WeylI1 b := mul_pos hb hI1_b
        nlinarith
    have hb3_pos : 0 < 12 * b ^ 3 := by positivity
    exact mul_pos hb3_pos hbrack_pos
  have hQ2_0 : Q2 0 = 0 := by dsimp [Q2]; ring
  have hQ2_pos : 0 < Q2 β := by
    have h := hQ2_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hβ) hβ
    rwa [hQ2_0] at h
  have hlo : β ^ 2 / (24 + 4 * β + β ^ 2) < su2CharRatio2 β := by
    unfold su2CharRatio2
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    dsimp [Q2] at hQ2_pos
    have hb4_pos : 0 < β ^ 4 := by positivity
    nlinarith
  -- 2. Upper Taylor curvature bound `su2CharRatio2 β < β² / 24` via `U2(b) = b⁶ I₀(b) - 8 (b⁴ N₂(b))`
  let U2 : ℝ → ℝ := fun b ↦ b ^ 6 * su2WeylI0 b - 8 * (b ^ 4 * su2Spin1CharNum b)
  have hU2_deriv : ∀ b : ℝ, HasDerivAt U2
      (6 * b ^ 4 * (b * su2WeylI0 b - 4 * su2WeylI1 b) + b ^ 6 * su2WeylI1 b) b := fun b ↦ by
    have hb6 : HasDerivAt (fun x : ℝ ↦ x ^ 6) (6 * b ^ 5) b := by
      simpa using (hasDerivAt_pow 6 b)
    have h1 := hb6.mul (hasDerivAt_su2WeylI0 b)
    have h2 := (hasDerivAt_pow4_mul_su2Spin1CharNum b).const_mul 8
    exact (h1.sub h2).congr_deriv (by ring)
  have hU2_mono : StrictMonoOn U2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun b _ ↦ (hU2_deriv b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    rw [(hU2_deriv b).deriv]
    have hI0_b := (su2WeylI0_pos_and_ratio_lt_one b).1
    have hI1_b := (su2WeylI1_pos_of_pos hb).1
    have h := (su2CharRatio1_two_sided_bounds hb).2.1
    unfold su2CharRatio1 at h
    rw [div_lt_div_iff₀ hI0_b (by norm_num)] at h
    have hdiff : 0 < b * su2WeylI0 b - 4 * su2WeylI1 b := by linarith
    positivity
  have hU2_0 : U2 0 = 0 := by dsimp [U2]; ring
  have hU2_pos : 0 < U2 β := by
    have h := hU2_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hβ) hβ
    rwa [hU2_0] at h
  have hhi_tay : su2CharRatio2 β < β ^ 2 / 24 := by
    unfold su2CharRatio2
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    dsimp [U2] at hU2_pos
    have hb4_pos : 0 < β ^ 4 := by positivity
    nlinarith
  -- 3. Asymptotic upper bound `su2CharRatio2 β < β / (4 + β)`
  have hhi_asymp : su2CharRatio2 β < β / (4 + β) := by
    rw [su2CharRatio2_eq_one_sub_four_ratio1_div hβ.ne']
    have hr1_lo := (su2CharRatio1_two_sided_bounds hβ).1
    have hmul : 4 * (β / (4 + β)) / β < 4 * su2CharRatio1 β / β := by
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr1_lo (by norm_num)) hβ
    have hident : 1 - 4 * (β / (4 + β)) / β = β / (4 + β) := by
      have h4b : (4 + β : ℝ) ≠ 0 := by positivity
      field_simp [hβ.ne', h4b]
      ring
    linarith
  exact ⟨hlo, hhi_tay, hhi_asymp, (amos_riccati_lower_bound hβ).2.2⟩

/-- **True `intervalIntegral` Non-Concavity of `su2CharRatio2` Near `β = 0`
    (`su2CharRatio2_not_concave_near_zero`, curing `§40.1 (5)` on Actual Integrals):**
    Proves directly on the `intervalIntegral` ratio `su2CharRatio2` (NOT a rational toy model):
    1. `su2CharRatio2 1 < (su2CharRatio2 0 + su2CharRatio2 2) / 2` (`su2CharRatio2 1 < 1/24 < 1/18 < ...`);
    2. For EVERY `b ∈ (0, 3]`, `su2CharRatio2 (b / 2) < (su2CharRatio2 0 + su2CharRatio2 b) / 2`;
    3. `∃ b > 0, su2CharRatio2 (b / 2) < (su2CharRatio2 0 + su2CharRatio2 b) / 2`;
    4. `¬ ConcaveOn ℝ (Set.Ici 0) su2CharRatio2`;
    5. For EVERY `B > 0`, `¬ ConcaveOn ℝ (Set.Icc 0 B) su2CharRatio2`. -/
theorem su2CharRatio2_not_concave_near_zero :
    su2CharRatio2 1 < (su2CharRatio2 0 + su2CharRatio2 2) / 2 ∧
    (∀ b : ℝ, 0 < b → b ≤ 3 →
      su2CharRatio2 (b / 2) < (su2CharRatio2 0 + su2CharRatio2 b) / 2) ∧
    (∃ b : ℝ, 0 < b ∧ su2CharRatio2 (b / 2) < (su2CharRatio2 0 + su2CharRatio2 b) / 2) ∧
    ¬ ConcaveOn ℝ (Set.Ici 0) su2CharRatio2 ∧
    (∀ B : ℝ, 0 < B → ¬ ConcaveOn ℝ (Set.Icc 0 B) su2CharRatio2) := by
  have hz0 := su2Spin1_at_zero.2.1
  have hmid_all : ∀ b : ℝ, 0 < b → b ≤ 3 →
      su2CharRatio2 (b / 2) < (su2CharRatio2 0 + su2CharRatio2 b) / 2 := by
    intro b hb0 hb3
    have hhi_half := (su2CharRatio2_two_sided_bounds (by positivity : 0 < b / 2)).2.1
    have hlo_b := (su2CharRatio2_two_sided_bounds hb0).1
    rw [hz0, zero_add]
    have hstep : (b / 2) ^ 2 / 24 < (b ^ 2 / (24 + 4 * b + b ^ 2)) / 2 := by
      have hden : 0 < 24 + 4 * b + b ^ 2 := by positivity
      have hlt48 : 24 + 4 * b + b ^ 2 < 48 := by nlinarith
      have h1 : (b / 2) ^ 2 / 24 = b ^ 2 / 96 := by ring
      have h2 : (b ^ 2 / (24 + 4 * b + b ^ 2)) / 2 = b ^ 2 / (2 * (24 + 4 * b + b ^ 2)) := by
        field_simp [hden.ne']
      rw [h1, h2, div_lt_div_iff₀ (by norm_num) (by positivity)]
      have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
      nlinarith
    linarith
  have h12 : su2CharRatio2 1 < (su2CharRatio2 0 + su2CharRatio2 2) / 2 := by
    have h := hmid_all 2 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hnot_Icc : ∀ B : ℝ, 0 < B → ¬ ConcaveOn ℝ (Set.Icc 0 B) su2CharRatio2 := by
    intro B hB hconc
    let b : ℝ := min B 2
    have hb_pos : 0 < b := lt_min hB (by norm_num)
    have hb_leB : b ≤ B := min_le_left B 2
    have hb_le3 : b ≤ 3 := (min_le_right B 2).trans (by norm_num)
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, hB.le⟩
    have hb_mem : b ∈ Set.Icc 0 B := ⟨hb_pos.le, hb_leB⟩
    have hconc_fn := hconc.2
    have hineq := @hconc_fn (0 : ℝ) h0_mem b hb_mem (1 / 2 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hineq
    have hstrict := hmid_all b hb_pos hb_le3
    have harg : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * b = b / 2 := by ring
    rw [harg] at hineq
    linarith
  have hnot_Ici : ¬ ConcaveOn ℝ (Set.Ici 0) su2CharRatio2 := by
    intro hconc
    have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
    have h2_mem : (2 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (by norm_num)
    have hconc_fn := hconc.2
    have hineq := @hconc_fn (0 : ℝ) h0_mem (2 : ℝ) h2_mem (1 / 2 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hineq
    have harg : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [harg] at hineq
    linarith
  exact ⟨h12, hmid_all, ⟨2, by norm_num, by simpa using h12⟩, hnot_Ici, hnot_Icc⟩

/-! ## Section 4. Kernel-Decidable Joint `(r₁, r₂)` Interval-Cover Verifier (`checkSU2Spin12CoverBool`) -/

/-- Certified rational interval row `[bLo, bHi]` carrying simultaneous `SU(2)` spin-`1/2` (`r₁`)
    and spin-`1` (`r₂`) character ratio enclosures `[r1Lo, r1Hi], [r2Lo, r2Hi] ⊂ [0, 1)`. -/
structure SU2Spin12Subbox where
  bLo : ℚ
  bHi : ℚ
  r1Lo : ℚ
  r1Hi : ℚ
  r2Lo : ℚ
  r2Hi : ℚ
  deriving DecidableEq, Repr

/-- Kernel-decidable algebraic-analytic certificate check on a single `SU2Spin12Subbox`:
    verifies well-formedness on `[bLo, bHi]`, two-sided Padé/Amos/Taylor/Riccati certificates for
    `su2CharRatio1`, AND two-sided Padé–Bessel/Taylor/asymptotic certificates for `su2CharRatio2`. -/
def checkSU2Spin12SubboxBool (s : SU2Spin12Subbox) : Bool :=
  decide (0 ≤ s.bLo ∧ s.bLo < s.bHi ∧
    0 ≤ s.r1Lo ∧ s.r1Lo ≤ s.r1Hi ∧ s.r1Hi < 1 ∧
    0 ≤ s.r2Lo ∧ s.r2Lo ≤ s.r2Hi ∧ s.r2Hi < 1 ∧
    ((4 + s.bLo) * s.r1Lo ≤ s.bLo ∨ s.bLo * s.r1Lo ^ 2 + 4 * s.r1Lo ≤ s.bLo) ∧
    (s.bHi ≤ 4 * s.r1Hi ∨ s.bHi ≤ s.bHi * s.r1Hi ^ 2 + 3 * s.r1Hi) ∧
    (24 + 4 * s.bLo + s.bLo ^ 2) * s.r2Lo ≤ s.bLo ^ 2 ∧
    (s.bHi ^ 2 ≤ 24 * s.r2Hi ∨ s.bHi ≤ (4 + s.bHi) * s.r2Hi))

/-- Contiguous joint `(r₁, r₂)` chain checker starting at `cur` up to `hiTarget`. -/
def checkSU2Spin12ChainFromBool : ℚ → List SU2Spin12Subbox → ℚ → Bool
  | cur, [], hiTarget => decide (hiTarget ≤ cur)
  | cur, s :: rest, hiTarget =>
      decide (s.bLo = cur) && checkSU2Spin12SubboxBool s &&
        checkSU2Spin12ChainFromBool s.bHi rest hiTarget

/-- Top-level kernel-decidable joint `(r₁, r₂)` `SU(2)` Haar–Bessel cover verifier for
    `[loTarget, hiTarget]`. -/
def checkSU2Spin12CoverBool (loTarget hiTarget : ℚ) : List SU2Spin12Subbox → Bool
  | [] => false
  | s0 :: rest =>
      decide (s0.bLo ≤ loTarget) && checkSU2Spin12SubboxBool s0 &&
        checkSU2Spin12ChainFromBool s0.bHi rest hiTarget

/-- Analytic soundness of a single certified `SU2Spin12Subbox` `s`: for EVERY real
    `β ∈ [s.bLo, s.bHi]`, BOTH `su2CharRatio1 β ∈ [s.r1Lo, s.r1Hi] ⊂ [0, 1)` AND
    `su2CharRatio2 β ∈ [s.r2Lo, s.r2Hi] ⊂ [0, 1)` hold on the actual `intervalIntegral`s! -/
theorem checkSU2Spin12SubboxBool_sound {s : SU2Spin12Subbox}
    (hok : checkSU2Spin12SubboxBool s = true)
    {β : ℝ} (hlo : (s.bLo : ℝ) ≤ β) (hhi : β ≤ (s.bHi : ℝ)) :
    0 ≤ (s.r1Lo : ℝ) ∧ (s.r1Lo : ℝ) ≤ su2CharRatio1 β ∧
    su2CharRatio1 β ≤ (s.r1Hi : ℝ) ∧ (s.r1Hi : ℝ) < 1 ∧
    0 ≤ (s.r2Lo : ℝ) ∧ (s.r2Lo : ℝ) ≤ su2CharRatio2 β ∧
    su2CharRatio2 β ≤ (s.r2Hi : ℝ) ∧ (s.r2Hi : ℝ) < 1 := by
  unfold checkSU2Spin12SubboxBool at hok
  rw [decide_eq_true_iff] at hok
  obtain ⟨hbLo0, hbLt, hr1Lo0, hr1Le, hr1Hi1, hr2Lo0, hr2Le, hr2Hi1,
    hc1_lo, hc1_hi, hc2_lo, hc2_hi⟩ := hok
  have hbLoR0 : (0 : ℝ) ≤ (s.bLo : ℝ) := by exact_mod_cast hbLo0
  have hbHi_pos : (0 : ℝ) < (s.bHi : ℝ) := lt_of_le_of_lt hbLoR0 (by exact_mod_cast hbLt)
  have hβ_nn : 0 ≤ β := hbLoR0.trans hlo
  have hr1LoR0 : (0 : ℝ) ≤ (s.r1Lo : ℝ) := by exact_mod_cast hr1Lo0
  have hr1HiR1 : (s.r1Hi : ℝ) < 1 := by exact_mod_cast hr1Hi1
  have hr1HiR0 : (0 : ℝ) ≤ (s.r1Hi : ℝ) := le_trans hr1LoR0 (by exact_mod_cast hr1Le)
  have hr2LoR0 : (0 : ℝ) ≤ (s.r2Lo : ℝ) := by exact_mod_cast hr2Lo0
  have hr2HiR1 : (s.r2Hi : ℝ) < 1 := by exact_mod_cast hr2Hi1
  have hr2HiR0 : (0 : ℝ) ≤ (s.r2Hi : ℝ) := le_trans hr2LoR0 (by exact_mod_cast hr2Le)
  -- 1. `r1Lo ≤ su2CharRatio1 β`
  have hr1_lo_bLo : (s.r1Lo : ℝ) ≤ su2CharRatio1 (s.bLo : ℝ) := by
    rcases eq_or_lt_of_le hbLoR0 with hb0 | hb_pos
    · rcases hc1_lo with hc | hc
      · have hcR : (4 + (s.bLo : ℝ)) * (s.r1Lo : ℝ) ≤ (s.bLo : ℝ) := by exact_mod_cast hc
        rw [← hb0] at hcR ⊢
        rw [su2Weyl_at_zero.2.2]
        linarith
      · have hcR : (s.bLo : ℝ) * (s.r1Lo : ℝ) ^ 2 + 4 * (s.r1Lo : ℝ) ≤ (s.bLo : ℝ) := by
          exact_mod_cast hc
        rw [← hb0] at hcR ⊢
        rw [su2Weyl_at_zero.2.2]
        linarith
    · rcases hc1_lo with hc | hc
      · have hcR : (4 + (s.bLo : ℝ)) * (s.r1Lo : ℝ) ≤ (s.bLo : ℝ) := by exact_mod_cast hc
        have hpad := (su2CharRatio1_two_sided_bounds hb_pos).1
        have hle_div : (s.r1Lo : ℝ) ≤ (s.bLo : ℝ) / (4 + (s.bLo : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        exact hle_div.trans hpad.le
      · have hcR : (s.bLo : ℝ) * (s.r1Lo : ℝ) ^ 2 + 4 * (s.r1Lo : ℝ) ≤ (s.bLo : ℝ) := by
          exact_mod_cast hc
        have hamos := (amos_riccati_lower_bound hb_pos).2.1
        by_contra! hlt
        have hr1_pos := (su2WeylI1_pos_of_pos hb_pos).2
        have hsq : (su2CharRatio1 (s.bLo : ℝ)) ^ 2 < (s.r1Lo : ℝ) ^ 2 := by nlinarith
        nlinarith
  have hr1_lo_β : (s.r1Lo : ℝ) ≤ su2CharRatio1 β :=
    hr1_lo_bLo.trans (su2CharRatio1_strictMono.monotone hlo)
  -- 2. `su2CharRatio1 β ≤ r1Hi`
  have hr1_hi_bHi : su2CharRatio1 (s.bHi : ℝ) ≤ (s.r1Hi : ℝ) := by
    have hbds := su2CharRatio1_two_sided_bounds hbHi_pos
    rcases hc1_hi with hlinQ | hricQ
    · have hlinR : (s.bHi : ℝ) ≤ 4 * (s.r1Hi : ℝ) := by exact_mod_cast hlinQ
      linarith [hbds.2.1]
    · have hricR : (s.bHi : ℝ) ≤ (s.bHi : ℝ) * (s.r1Hi : ℝ) ^ 2 + 3 * (s.r1Hi : ℝ) := by
        exact_mod_cast hricQ
      by_contra! hgt
      have hR_nn : 0 ≤ su2CharRatio1 (s.bHi : ℝ) := le_trans hr1HiR0 hgt.le
      have hsq_lt : (s.r1Hi : ℝ) ^ 2 < (su2CharRatio1 (s.bHi : ℝ)) ^ 2 := by nlinarith
      nlinarith [hbds.2.2]
  have hr1_hi_β : su2CharRatio1 β ≤ (s.r1Hi : ℝ) :=
    (su2CharRatio1_strictMono.monotone hhi).trans hr1_hi_bHi
  -- 3. `r2Lo ≤ su2CharRatio2 β` via `StrictMonoOn su2CharRatio2 (Set.Ici 0)`
  have hr2_mono := su2CharRatio2_strictMonoOn.1.monotoneOn
  have hr2_lo_bLo : (s.r2Lo : ℝ) ≤ su2CharRatio2 (s.bLo : ℝ) := by
    have hc2R : (24 + 4 * (s.bLo : ℝ) + (s.bLo : ℝ) ^ 2) * (s.r2Lo : ℝ) ≤ (s.bLo : ℝ) ^ 2 := by
      exact_mod_cast hc2_lo
    rcases eq_or_lt_of_le hbLoR0 with hb0 | hb_pos
    · rw [← hb0] at hc2R ⊢
      rw [su2Spin1_at_zero.2.1]
      linarith
    · have hpad2 := (su2CharRatio2_two_sided_bounds hb_pos).1
      have hle_div : (s.r2Lo : ℝ) ≤
          (s.bLo : ℝ) ^ 2 / (24 + 4 * (s.bLo : ℝ) + (s.bLo : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      exact hle_div.trans hpad2.le
  have hr2_lo_β : (s.r2Lo : ℝ) ≤ su2CharRatio2 β :=
    hr2_lo_bLo.trans (hr2_mono hbLoR0 hβ_nn hlo)
  -- 4. `su2CharRatio2 β ≤ r2Hi` via `StrictMonoOn su2CharRatio2 (Set.Ici 0)`
  have hr2_hi_bHi : su2CharRatio2 (s.bHi : ℝ) ≤ (s.r2Hi : ℝ) := by
    have hbds2 := su2CharRatio2_two_sided_bounds hbHi_pos
    rcases hc2_hi with htayQ | hasympQ
    · have htayR : (s.bHi : ℝ) ^ 2 ≤ 24 * (s.r2Hi : ℝ) := by exact_mod_cast htayQ
      linarith [hbds2.2.1]
    · have hasympR : (s.bHi : ℝ) ≤ (4 + (s.bHi : ℝ)) * (s.r2Hi : ℝ) := by exact_mod_cast hasympQ
      have hdiv_le : (s.bHi : ℝ) / (4 + (s.bHi : ℝ)) ≤ (s.r2Hi : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact hbds2.2.2.1.le.trans hdiv_le
  have hr2_hi_β : su2CharRatio2 β ≤ (s.r2Hi : ℝ) :=
    (hr2_mono hβ_nn hbHi_pos.le hhi).trans hr2_hi_bHi
  exact ⟨hr1LoR0, hr1_lo_β, hr1_hi_β, hr1HiR1,
    hr2LoR0, hr2_lo_β, hr2_hi_β, hr2HiR1⟩

private lemma checkSU2Spin12ChainFromBool_sound
    (cur : ℚ) (boxes : List SU2Spin12Subbox) (hiTarget : ℚ)
    (hchain : checkSU2Spin12ChainFromBool cur boxes hiTarget = true) :
    ∀ β : ℝ, (cur : ℝ) ≤ β → β ≤ (hiTarget : ℝ) →
      (cur = hiTarget ∧ β = (cur : ℝ)) ∨
      ∃ s ∈ boxes, (s.bLo : ℝ) ≤ β ∧ β ≤ (s.bHi : ℝ) ∧
        0 ≤ (s.r1Lo : ℝ) ∧ (s.r1Lo : ℝ) ≤ su2CharRatio1 β ∧
        su2CharRatio1 β ≤ (s.r1Hi : ℝ) ∧ (s.r1Hi : ℝ) < 1 ∧
        0 ≤ (s.r2Lo : ℝ) ∧ (s.r2Lo : ℝ) ≤ su2CharRatio2 β ∧
        su2CharRatio2 β ≤ (s.r2Hi : ℝ) ∧ (s.r2Hi : ℝ) < 1 := by
  induction boxes generalizing cur with
  | nil =>
    simp only [checkSU2Spin12ChainFromBool, decide_eq_true_eq] at hchain
    intro β hb_lo hb_hi
    have hcur_ge : (hiTarget : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hchain
    have heqR : (cur : ℝ) = (hiTarget : ℝ) := le_antisymm (hb_lo.trans hb_hi) hcur_ge
    exact Or.inl ⟨by exact_mod_cast heqR, le_antisymm (hb_hi.trans (le_of_eq heqR.symm)) hb_lo⟩
  | cons s rest ih =>
    simp only [checkSU2Spin12ChainFromBool, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨⟨hlo_eq, hsub⟩, hrest⟩ := hchain
    intro β hb_lo hb_hi
    by_cases hb_s : β ≤ (s.bHi : ℝ)
    · right
      have hbs_lo : (s.bLo : ℝ) ≤ β := by rw [hlo_eq]; exact hb_lo
      exact ⟨s, List.mem_cons_self, hbs_lo, hb_s,
        checkSU2Spin12SubboxBool_sound hsub hbs_lo hb_s⟩
    · push Not at hb_s
      rcases ih s.bHi hrest β hb_s.le hb_hi with ⟨_, hb_eq⟩ | ⟨s', hs', hprops⟩
      · linarith
      · exact Or.inr ⟨s', List.mem_cons_of_mem s hs', hprops⟩

/-- **Analytic Soundness of `checkSU2Spin12CoverBool` (`checkSU2Spin12CoverBool_sound`):**
    Whenever `checkSU2Spin12CoverBool loTarget hiTarget boxes = true` (`decide +kernel`), EVERY real
    coupling `β ∈ [loTarget, hiTarget]` lies in `[s.bLo, s.bHi]` for a certified row `s ∈ boxes`
    whose rational endpoints enclose BOTH `su2CharRatio1 β` AND `su2CharRatio2 β`! -/
theorem checkSU2Spin12CoverBool_sound
    {loTarget hiTarget : ℚ} {boxes : List SU2Spin12Subbox}
    (hcov : checkSU2Spin12CoverBool loTarget hiTarget boxes = true)
    {β : ℝ} (hlo : (loTarget : ℝ) ≤ β) (hhi : β ≤ (hiTarget : ℝ)) :
    ∃ s ∈ boxes,
      (s.bLo : ℝ) ≤ β ∧ β ≤ (s.bHi : ℝ) ∧
      0 ≤ (s.r1Lo : ℝ) ∧ (s.r1Lo : ℝ) ≤ su2CharRatio1 β ∧
      su2CharRatio1 β ≤ (s.r1Hi : ℝ) ∧ (s.r1Hi : ℝ) < 1 ∧
      0 ≤ (s.r2Lo : ℝ) ∧ (s.r2Lo : ℝ) ≤ su2CharRatio2 β ∧
      su2CharRatio2 β ≤ (s.r2Hi : ℝ) ∧ (s.r2Hi : ℝ) < 1 := by
  cases boxes with
  | nil => simp [checkSU2Spin12CoverBool] at hcov
  | cons s0 rest =>
    simp only [checkSU2Spin12CoverBool, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨hs0_lo, hs0_ok⟩, hchain⟩ := hcov
    have hbs0 : (s0.bLo : ℝ) ≤ β := le_trans (by exact_mod_cast hs0_lo) hlo
    by_cases hb_hi0 : β ≤ (s0.bHi : ℝ)
    · exact ⟨s0, List.mem_cons_self, hbs0, hb_hi0,
        checkSU2Spin12SubboxBool_sound hs0_ok hbs0 hb_hi0⟩
    · push Not at hb_hi0
      rcases checkSU2Spin12ChainFromBool_sound s0.bHi rest hiTarget hchain β hb_hi0.le hhi with
        ⟨_, hb_eq⟩ | ⟨s', hs', hprops⟩
      · linarith
      · exact ⟨s', List.mem_cons_of_mem s0 hs', hprops⟩

/-- Concrete 5-box joint `(r₁, r₂)` rational enclosure cover over `[1 / 860, 150]`. -/
def su2Spin12FiveBoxCover : List SU2Spin12Subbox :=
  [ ⟨1 / 860, 1, 1 / 3500, 1 / 4, 1 / 18000000, 1 / 24⟩,
    ⟨1, 4, 1 / 5, 7 / 10, 1 / 29, 1 / 2⟩,
    ⟨4, 16, 1 / 2, 23 / 25, 2 / 7, 4 / 5⟩,
    ⟨16, 60, 4 / 5, 49 / 50, 32 / 43, 15 / 16⟩,
    ⟨60, 160, 15 / 16, 991 / 1000, 150 / 161, 40 / 41⟩ ]

/-- **Two-Sided Joint `(r₁, r₂)` Anti-R1 Theorem
    (`anti_R1_spin12_zero_and_tight_rows_refused_and_five_box_certified`):**
    1. `[⟨1/860, 150, 0, 0, 0, 0⟩]` (all-zero forged row) is REFUSED (`= false`) by `decide +kernel`;
    2. `[⟨1/860, 1, 1/3500, 1/4, 0, 0⟩]` (valid `r₁` box with uncomputed `r₂ = 0` bounds on `[1/860, 1]`)
       is REFUSED (`= false`) by `decide +kernel`;
    3. `[⟨1/860, 150, 0, 991/1000, 0, 96/100⟩]` (forged tight `r₂` upper bound `96/100` at `β = 150`)
       is REFUSED (`= false`) by `decide +kernel` AND is genuinely FALSE on the `intervalIntegral`
       (`su2CharRatio2 150 > 1875 / 1927 > 96 / 100`);
    4. `su2Spin12FiveBoxCover` IS certified (`= true`) by `decide +kernel`, guaranteeing
       `1 / 3500 ≤ su2CharRatio1 β ≤ 991 / 1000 < 1` AND
       `1 / 18000000 ≤ su2CharRatio2 β ≤ 40 / 41 < 1` across ALL `β ∈ [1 / 860, 150]`! -/
theorem anti_R1_spin12_zero_and_tight_rows_refused_and_five_box_certified :
    checkSU2Spin12CoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 0, 0, 0⟩] = false ∧
    checkSU2Spin12CoverBool (1 / 860) 1 [⟨1 / 860, 1, 1 / 3500, 1 / 4, 0, 0⟩] = false ∧
    checkSU2Spin12CoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 991 / 1000, 0, 96 / 100⟩] = false ∧
    checkSU2Spin12CoverBool (1 / 860) 150 su2Spin12FiveBoxCover = true ∧
    (96 / 100 : ℝ) < su2CharRatio2 150 ∧
    (∀ β : ℝ, (1 / 860 : ℝ) ≤ β → β ≤ 150 →
      ((1 / 3500 : ℝ) ≤ su2CharRatio1 β ∧ su2CharRatio1 β ≤ (991 / 1000 : ℝ)) ∧
      ((1 / 18000000 : ℝ) ≤ su2CharRatio2 β ∧ su2CharRatio2 β ≤ (40 / 41 : ℝ))) := by
  have hcert : checkSU2Spin12CoverBool (1 / 860) 150 su2Spin12FiveBoxCover = true := by
    decide +kernel
  have h150 : (96 / 100 : ℝ) < su2CharRatio2 150 := by
    have hlo := (su2CharRatio2_two_sided_bounds (by norm_num : (0 : ℝ) < 150)).1
    linarith [show (96 / 100 : ℝ) < (150 : ℝ) ^ 2 / (24 + 4 * 150 + 150 ^ 2) by norm_num]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, hcert, h150,
    fun β hβ_lo hβ_hi ↦ ?_⟩
  obtain ⟨s, hs_mem, _, _, _, hr1_lo, hr1_hi, _, _, hr2_lo, hr2_hi, _⟩ :=
    checkSU2Spin12CoverBool_sound hcert
      (by norm_num; linarith : ((1 / 860 : ℚ) : ℝ) ≤ β)
      (by norm_num; linarith : β ≤ ((150 : ℚ) : ℝ))
  have hs_bounds :
      ((1 / 3500 : ℝ) ≤ (s.r1Lo : ℝ) ∧ (s.r1Hi : ℝ) ≤ (991 / 1000 : ℝ)) ∧
      ((1 / 18000000 : ℝ) ≤ (s.r2Lo : ℝ) ∧ (s.r2Hi : ℝ) ≤ (40 / 41 : ℝ)) := by
    simp only [su2Spin12FiveBoxCover, List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  exact ⟨⟨hs_bounds.1.1.trans hr1_lo, hr1_hi.trans hs_bounds.1.2⟩,
    ⟨hs_bounds.2.1.trans hr2_lo, hr2_hi.trans hs_bounds.2.2⟩⟩

end Aperanton.SU2HigherSpinHaarEnclosures4D

#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2SpinChar_low_spins_alignment
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2SpinCharWeylNum_two_mul_eq_bessel_diff
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2BesselCos_succ_eq_beta_weyl
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2SpinCharRatio_three_term_recurrence
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2Spin1CharNum_eq_and_bessel
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2CharRatio2_eq_one_sub_four_ratio1_div
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2Spin1_at_zero
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2CharRatio1_odd_and_su2CharRatio2_even
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2CharRatio2_pos_and_lt_one
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.hasDerivAt_su2WeylI2
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.hasDerivAt_su2Spin1CharNum
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.hasDerivAt_pow4_mul_su2Spin1CharNum
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.amos_riccati_lower_bound
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.hasDerivAt_su2CharRatio2_and_pos
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2CharRatio2_strictMonoOn
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2CharRatio2_two_sided_bounds
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.su2CharRatio2_not_concave_near_zero
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.checkSU2Spin12SubboxBool_sound
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.checkSU2Spin12CoverBool_sound
#print axioms Aperanton.SU2HigherSpinHaarEnclosures4D.anti_R1_spin12_zero_and_tight_rows_refused_and_five_box_certified
