/-
  Aperanton/SU2HaarBesselEnclosure4D.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Manual Module 10:
    Analytic `intervalIntegral` `SU(2) ≅ S³` Weyl–Haar Character-Ratio Enclosures & Anti-R1
    Kernel-Decidable Interval-Cover Verifier (Hardening Blueprint Item B.2 and Curing
    `CrossLaneWallReading.R1` and `§40.1 (1, 5)`):
    1. `su2WeylI0`, `su2WeylI1`, `su2WeylI2`, `su2CharRatio1`: genuine `intervalIntegral`
       `SU(2)` Weyl–Haar integrals on `[0, π]`, with `su2WeylI0 0 = π / 2`, `su2WeylI1 0 = 0`,
       `su2CharRatio1 0 = 0`, `0 < su2WeylI0 β`, and `su2CharRatio1 β < 1` for all `β ∈ ℝ`;
    2. `su2Weyl_three_I1_eq_beta_sin4`, `su2CharRatio1_strictMono`, &
       `su2CharRatio1_two_sided_bounds`: proves via exact FTC on `e^{β cos θ} sin³ θ`,
       strictly positive Haar variance `I₂ I₀ - I₁² > 0`, and exact Bessel-Riccati derivatives
       `(β³ I₁)' = β³ I₀` that `su2CharRatio1` is strictly increasing on `ℝ` and satisfies for
       EVERY `β > 0`:
         `β / (4 + β) < su2CharRatio1 β < β / 4`  and  `β * (su2CharRatio1 β)^2 + 3 * su2CharRatio1 β < β`,
       alongside the `§40.1 (5)` convexity witness `spin2ModelRatio` (`f''(0) = 1/12 > 0`);
    3. `SU2HaarBesselSubbox`, `checkSU2HaarCoverBool`, `checkSU2HaarCoverBool_sound`, &
       `anti_R1_zero_and_tight_rows_refused`: kernel-decidable (`decide +kernel`) rational cover
       verifier whose certificate clauses analytically imply two-sided `intervalIntegral` bounds
       `0 ≤ s.rLo ≤ su2CharRatio1 β ≤ s.rHi < 1` across `[loQ, hiQ]`, provably REFUSING `R1`'s
       uncomputed zero row `[⟨1/860, 150, 0, 0⟩]` (`= false`) while certifying the 5-box rational
       cover `su2CrossoverFiveBoxCover` over `[1/860, 150]` (`= true`).

  Serves: `DOCS/III-OKTASTYLON-...-PREREGISTRATION.md` §5.2 (staked at `7d202ce50e`).
  Law 51 Scope: Exact single-link `SU(2)` Weyl–Haar integral enclosures and anti-R1 cover soundness;
  multi-link `G^{60}` non-Abelian `wilsonPartition4D` crossover (`UNB`) remains open.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ConditionedFibreCAP4D
import Aperanton.HopfLiouvilleBianchi4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.SU2HaarBesselEnclosure4D

open MeasureTheory Set Filter Topology

/-! ## Section 1. Concrete `intervalIntegral` `SU(2) ≅ S³` Weyl–Haar Character Integrals -/

/-- `SU(2) ≅ S³` Weyl–Haar partition integral `I₀(β) = ∫_0^π e^{β cos θ} sin² θ dθ`. -/
noncomputable def su2WeylI0 (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2

/-- `SU(2) ≅ S³` spin-`1/2` character numerator `I₁(β) = ∫_0^π e^{β cos θ} cos θ sin² θ dθ`. -/
noncomputable def su2WeylI1 (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2

/-- Second `SU(2)` Weyl cosine moment `I₂(β) = ∫_0^π e^{β cos θ} cos² θ sin² θ dθ`. -/
noncomputable def su2WeylI2 (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2

/-- Normalized fundamental `SU(2)` character / heat-kernel ratio `r_{SU(2)}(β) = I₁(β) / I₀(β)`. -/
noncomputable def su2CharRatio1 (β : ℝ) : ℝ :=
  su2WeylI1 β / su2WeylI0 β

private lemma antitoneOn_cos_Icc_zero_pi : AntitoneOn Real.cos (Set.Icc 0 Real.pi) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi) Real.continuous_cos.continuousOn ?_ ?_
  · exact Real.differentiable_cos.differentiableOn
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [Real.deriv_cos]
    linarith [Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]

/-- Reusable strict-positivity lemma for non-negative continuous integrands on `[0, π]` bounded
    below by `m > 0` on a subinterval `[a, b] ⊆ [0, π]`. -/
private lemma integral_zero_pi_pos_of_subinterval_floor
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ f θ)
    {a b m : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbpi : b ≤ Real.pi) (hm : 0 < m)
    (hfloor : ∀ θ ∈ Set.Icc a b, m ≤ f θ) :
    0 < ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  have hint0a : IntervalIntegrable f volume 0 a := hf_cont.intervalIntegrable 0 a
  have hintab : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable a b
  have hint0b : IntervalIntegrable f volume 0 b := hf_cont.intervalIntegrable 0 b
  have hintbpi : IntervalIntegrable f volume b Real.pi := hf_cont.intervalIntegrable b Real.pi
  have hsplit1 : (∫ θ in (0 : ℝ)..a, f θ) + (∫ θ in a..b, f θ) = ∫ θ in (0 : ℝ)..b, f θ :=
    intervalIntegral.integral_add_adjacent_intervals hint0a hintab
  have hsplit2 : (∫ θ in (0 : ℝ)..b, f θ) + (∫ θ in b..Real.pi, f θ) =
      ∫ θ in (0 : ℝ)..Real.pi, f θ :=
    intervalIntegral.integral_add_adjacent_intervals hint0b hintbpi
  have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..a, f θ :=
    intervalIntegral.integral_nonneg ha0 fun θ hθ ↦
      hf_nn θ ⟨hθ.1, hθ.2.trans (hab.le.trans hbpi)⟩
  have hnn3 : 0 ≤ ∫ θ in b..Real.pi, f θ :=
    intervalIntegral.integral_nonneg hbpi fun θ hθ ↦
      hf_nn θ ⟨(ha0.trans hab.le).trans hθ.1, hθ.2⟩
  have hmid : (b - a) * m ≤ ∫ θ in a..b, f θ := by
    have hc : (∫ _θ in a..b, m) = (b - a) * m := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const) hintab hfloor
  have hpos_mid : 0 < (b - a) * m := mul_pos (sub_pos.mpr hab) hm
  linarith

/-- Exact values at `β = 0` (`I₀(0) = π / 2`, `I₁(0) = 0`, `r_{SU(2)}(0) = 0`). -/
theorem su2Weyl_at_zero :
    su2WeylI0 0 = Real.pi / 2 ∧
    su2WeylI1 0 = 0 ∧
    su2CharRatio1 0 = 0 := by
  have h0 : su2WeylI0 0 = Real.pi / 2 := by
    unfold su2WeylI0
    simp only [zero_mul, Real.exp_zero, one_mul]
    let F : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin θ * Real.cos θ / 2
    have hderiv : ∀ θ : ℝ, HasDerivAt F ((Real.sin θ) ^ 2) θ := fun θ ↦ by
      have hp := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
      have h1 := ((hasDerivAt_id θ).div_const 2).sub (hp.div_const 2)
      refine h1.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hderiv θ) ((Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi)
    rw [hftc]
    dsimp [F]
    rw [Real.sin_pi, Real.sin_zero]
    ring
  have h1 : su2WeylI1 0 = 0 := by
    unfold su2WeylI1
    simp only [zero_mul, Real.exp_zero, one_mul]
    let G : ℝ → ℝ := fun θ ↦ (Real.sin θ) ^ 3 / 3
    have hderiv : ∀ θ : ℝ, HasDerivAt G (Real.cos θ * (Real.sin θ) ^ 2) θ := fun θ ↦ by
      have h := (((Real.hasDerivAt_sin θ).pow 3).div_const 3)
      exact h.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hderiv θ)
      ((Real.continuous_cos.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi)
    rw [hftc]
    dsimp [G]
    rw [Real.sin_pi, Real.sin_zero]
    ring
  refine ⟨h0, h1, ?_⟩
  unfold su2CharRatio1
  rw [h1, zero_div]

/-- For every `β ∈ ℝ`, `0 < su2WeylI0 β`, `0 < su2WeylI0 β - su2WeylI1 β`, and `su2CharRatio1 β < 1`. -/
theorem su2WeylI0_pos_and_ratio_lt_one (β : ℝ) :
    0 < su2WeylI0 β ∧
    0 < su2WeylI0 β - su2WeylI1 β ∧
    su2CharRatio1 β < 1 := by
  have hpi := Real.pi_pos
  have ha0 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hab : Real.pi / 3 < 2 * Real.pi / 3 := by linarith
  have hbpi : 2 * Real.pi / 3 ≤ Real.pi := by linarith
  have hcos_bounds : ∀ θ ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3),
      (-1 / 2 : ℝ) ≤ Real.cos θ ∧ Real.cos θ ≤ (1 / 2 : ℝ) := by
    intro θ hθ
    have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨ha0, hab.le.trans hbpi⟩
    have hmem2 : θ ∈ Set.Icc 0 Real.pi := ⟨ha0.trans hθ.1, hθ.2.trans hbpi⟩
    have hmem3 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨ha0.trans hab.le, hbpi⟩
    have hhi := antitoneOn_cos_Icc_zero_pi hmem1 hmem2 hθ.1
    have hlo := antitoneOn_cos_Icc_zero_pi hmem2 hmem3 hθ.2
    have hc1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    exact ⟨by linarith, by linarith⟩
  have hexp_floor : ∀ θ : ℝ, Real.exp (-|β|) ≤ Real.exp (β * Real.cos θ) := fun θ ↦ by
    apply Real.exp_le_exp.mpr
    have h1 : |β * Real.cos θ| ≤ |β| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one θ)
    linarith [(abs_le.mp h1).1]
  have hI0_pos : 0 < su2WeylI0 β := by
    unfold su2WeylI0
    refine integral_zero_pi_pos_of_subinterval_floor
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.pow 2))
      (fun θ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ha0 hab hbpi (m := (3 / 4 : ℝ) * Real.exp (-|β|)) (by positivity) fun θ hθ ↦ ?_
    obtain ⟨hclo, hchi⟩ := hcos_bounds θ hθ
    have hsin2 : (3 / 4 : ℝ) ≤ (Real.sin θ) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq θ
      have hcsq : (Real.cos θ) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    have hexp := hexp_floor θ
    nlinarith [Real.exp_pos (-|β|)]
  have hdiff_pos : 0 < su2WeylI0 β - su2WeylI1 β := by
    have hf0 : IntervalIntegrable
        (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) volume 0 Real.pi :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    have hf1 : IntervalIntegrable
        (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2) volume 0 Real.pi :=
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        Real.continuous_cos).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    have hsub_eq : su2WeylI0 β - su2WeylI1 β =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.exp (β * Real.cos θ) * (1 - Real.cos θ) * (Real.sin θ) ^ 2 := by
      unfold su2WeylI0 su2WeylI1
      rw [← intervalIntegral.integral_sub hf0 hf1]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    rw [hsub_eq]
    refine integral_zero_pi_pos_of_subinterval_floor
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (continuous_const.sub Real.continuous_cos)).mul (Real.continuous_sin.pow 2))
      (fun θ _ ↦ mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ))) (sq_nonneg _))
      ha0 hab hbpi (m := (3 / 8 : ℝ) * Real.exp (-|β|)) (by positivity) fun θ hθ ↦ ?_
    obtain ⟨hclo, hchi⟩ := hcos_bounds θ hθ
    have hsin2 : (3 / 4 : ℝ) ≤ (Real.sin θ) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq θ
      have hcsq : (Real.cos θ) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    have h1mc : (1 / 2 : ℝ) ≤ 1 - Real.cos θ := by linarith
    have hexp := hexp_floor θ
    have hprod1 : (3 / 8 : ℝ) ≤ (1 - Real.cos θ) * (Real.sin θ) ^ 2 := by nlinarith
    calc (3 / 8 : ℝ) * Real.exp (-|β|)
        ≤ ((1 - Real.cos θ) * (Real.sin θ) ^ 2) * Real.exp (β * Real.cos θ) :=
          mul_le_mul hprod1 hexp (Real.exp_pos _).le (by positivity)
      _ = Real.exp (β * Real.cos θ) * (1 - Real.cos θ) * (Real.sin θ) ^ 2 := by ring
  refine ⟨hI0_pos, hdiff_pos, ?_⟩
  unfold su2CharRatio1
  rw [div_lt_one hI0_pos]
  linarith

/-! ## Section 2. Exact FTC Bessel Identity, Strict Variance, & Two-Sided Analytic Enclosures -/

/-- **Exact FTC Bessel Identity (`su2Weyl_three_I1_eq_beta_sin4`):**
    Differentiating `e^{β cos θ} sin³ θ` on `[0, π]` proves:
    `3 * I₁(β) = β * ∫_0^π e^{β cos θ} sin⁴ θ dθ = β * (I₀(β) - I₂(β))`. -/
theorem su2Weyl_three_I1_eq_beta_sin4 (β : ℝ) :
    3 * su2WeylI1 β =
      β * (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4) ∧
    3 * su2WeylI1 β = β * (su2WeylI0 β - su2WeylI2 β) := by
  let F : ℝ → ℝ := fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 3
  let f' : ℝ → ℝ := fun θ ↦
    3 * (Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2) -
    β * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4)
  have hderiv : ∀ θ : ℝ, HasDerivAt F (f' θ) θ := fun θ ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (β * Real.cos x))
        (Real.exp (β * Real.cos θ) * (β * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul β).exp
    have hsin3 : HasDerivAt (fun x ↦ (Real.sin x) ^ 3)
        (3 * (Real.sin θ) ^ 2 * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).pow 3).congr_deriv (by ring)
    exact (hexp.mul hsin3).congr_deriv (by dsimp [f']; ring)
  have hf1_cont : Continuous (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_cos).mul (Real.continuous_sin.pow 2)
  have hf4_cont : Continuous (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 4)
  have hf'_cont : Continuous f' := (continuous_const.mul hf1_cont).sub (continuous_const.mul hf4_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hderiv θ) (hf'_cont.intervalIntegrable 0 Real.pi)
  have hF_ends : F Real.pi - F 0 = 0 := by
    dsimp [F]; rw [Real.sin_pi, Real.sin_zero]; ring
  rw [hF_ends] at hftc
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, f' θ) =
      3 * su2WeylI1 β - β * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4 := by
    have hint1 : IntervalIntegrable
        (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2) volume 0 Real.pi :=
      hf1_cont.intervalIntegrable 0 Real.pi
    have hint4 : IntervalIntegrable
        (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4) volume 0 Real.pi :=
      hf4_cont.intervalIntegrable 0 Real.pi
    dsimp [f']
    rw [intervalIntegral.integral_sub (hint1.const_mul 3) (hint4.const_mul β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have heq1 : 3 * su2WeylI1 β =
      β * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4 := by
    linarith
  refine ⟨heq1, ?_⟩
  have hsin4_eq : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4) =
      su2WeylI0 β - su2WeylI2 β := by
    have hf0 : IntervalIntegrable
        (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) volume 0 Real.pi :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    have hf2 : IntervalIntegrable
        (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2) volume 0 Real.pi :=
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.pow 2)).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    unfold su2WeylI0 su2WeylI2
    rw [← intervalIntegral.integral_sub hf0 hf2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    calc Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4
        = Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.sin θ) ^ 2 := by ring
      _ = Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (1 - (Real.cos θ) ^ 2) := by
          conv_lhs => rhs; rw [hsc]
      _ = Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 -
            Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 := by ring
  rw [heq1, hsin4_eq]

/-- Strict positivity of `su2WeylI1 β` for `0 < β`. -/
theorem su2WeylI1_pos_of_pos {β : ℝ} (hβ : 0 < β) :
    0 < su2WeylI1 β ∧ 0 < su2CharRatio1 β := by
  have heq := (su2Weyl_three_I1_eq_beta_sin4 β).1
  have hpi := Real.pi_pos
  have ha0 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hab : Real.pi / 3 < 2 * Real.pi / 3 := by linarith
  have hbpi : 2 * Real.pi / 3 ≤ Real.pi := by linarith
  have hsin4_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 4 := by
    refine integral_zero_pi_pos_of_subinterval_floor
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.pow 4))
      (fun θ _ ↦ mul_nonneg (Real.exp_pos _).le ( by positivity ))
      ha0 hab hbpi (m := (9 / 16 : ℝ) * Real.exp (-|β|)) (by positivity) fun θ hθ ↦ ?_
    have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨ha0, hab.le.trans hbpi⟩
    have hmem2 : θ ∈ Set.Icc 0 Real.pi := ⟨ha0.trans hθ.1, hθ.2.trans hbpi⟩
    have hmem3 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨ha0.trans hab.le, hbpi⟩
    have hhi := antitoneOn_cos_Icc_zero_pi hmem1 hmem2 hθ.1
    have hlo := antitoneOn_cos_Icc_zero_pi hmem2 hmem3 hθ.2
    have hc1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have heq2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [heq2, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    have hsin2 : (3 / 4 : ℝ) ≤ (Real.sin θ) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq θ
      have hcsq : (Real.cos θ) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    have hsin4 : (9 / 16 : ℝ) ≤ (Real.sin θ) ^ 4 := by nlinarith
    have hexp : Real.exp (-|β|) ≤ Real.exp (β * Real.cos θ) := by
      apply Real.exp_le_exp.mpr
      have h1 : |β * Real.cos θ| ≤ |β| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one θ)
      linarith [(abs_le.mp h1).1]
    nlinarith [Real.exp_pos (-|β|)]
  have hI1_pos : 0 < su2WeylI1 β := by nlinarith
  exact ⟨hI1_pos, div_pos hI1_pos (su2WeylI0_pos_and_ratio_lt_one β).1⟩

/-- Strict Cauchy–Schwarz variance inequality `I₂(β) * I₀(β) - I₁(β)^2 > 0` for EVERY `β ∈ ℝ`. -/
theorem su2Weyl_variance_pos (β : ℝ) :
    0 < su2WeylI2 β * su2WeylI0 β - (su2WeylI1 β) ^ 2 := by
  set c : ℝ := su2CharRatio1 β
  have hI0_pos := (su2WeylI0_pos_and_ratio_lt_one β).1
  have hquad_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2 := by
    have hpi := Real.pi_pos
    have hexp_floor : ∀ θ : ℝ, Real.exp (-|β|) ≤ Real.exp (β * Real.cos θ) := fun θ ↦ by
      apply Real.exp_le_exp.mpr
      have h1 : |β * Real.cos θ| ≤ |β| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one θ)
      linarith [(abs_le.mp h1).1]
    have hcont : Continuous (fun θ ↦
        Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2) :=
      (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.pow 2)).mul ((Real.continuous_cos.sub continuous_const).pow 2))
    by_cases hc : c ≤ 0
    · refine integral_zero_pi_pos_of_subinterval_floor hcont
        (fun θ _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _))
        (a := Real.pi / 6) (b := Real.pi / 3) (m := (1 / 16 : ℝ) * Real.exp (-|β|))
        (by positivity) (by linarith) (by linarith) (by positivity) fun θ hθ ↦ ?_
      have hm1 : Real.pi / 6 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
      have hm2 : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hm3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
      have hchi := antitoneOn_cos_Icc_zero_pi hm1 hm2 hθ.1
      have hclo := antitoneOn_cos_Icc_zero_pi hm2 hm3 hθ.2
      rw [Real.cos_pi_div_six] at hchi
      rw [Real.cos_pi_div_three] at hclo
      have hcos_nn : 0 ≤ Real.cos θ := by linarith
      have hcsq_le : (Real.cos θ) ^ 2 ≤ 3 / 4 := by
        have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hsin2 : (1 / 4 : ℝ) ≤ (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hdiff_sq : (1 / 4 : ℝ) ≤ (Real.cos θ - c) ^ 2 := by nlinarith
      have hexp := hexp_floor θ
      have hprod : (1 / 16 : ℝ) ≤ (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2 := by nlinarith
      calc (1 / 16 : ℝ) * Real.exp (-|β|)
          ≤ ((Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2) * Real.exp (β * Real.cos θ) :=
            mul_le_mul hprod hexp (Real.exp_pos _).le (by positivity)
        _ = Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2 := by ring
    · push Not at hc
      refine integral_zero_pi_pos_of_subinterval_floor hcont
        (fun θ _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _))
        (a := 2 * Real.pi / 3) (b := 5 * Real.pi / 6) (m := (1 / 16 : ℝ) * Real.exp (-|β|))
        (by positivity) (by linarith) (by linarith) (by positivity) fun θ hθ ↦ ?_
      have hm1 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
      have hm2 : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hm3 : 5 * Real.pi / 6 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
      have hchi := antitoneOn_cos_Icc_zero_pi hm1 hm2 hθ.1
      have hclo := antitoneOn_cos_Icc_zero_pi hm2 hm3 hθ.2
      have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have heq2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [heq2, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      have hc56 : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
        have heq2 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
        rw [heq2, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
      rw [hc23] at hchi
      rw [hc56] at hclo
      have hcsq_le : (Real.cos θ) ^ 2 ≤ 3 / 4 := by
        have hsq3 : (-Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
          rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hsin2 : (1 / 4 : ℝ) ≤ (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hdiff_sq : (1 / 4 : ℝ) ≤ (Real.cos θ - c) ^ 2 := by nlinarith
      have hexp := hexp_floor θ
      have hprod : (1 / 16 : ℝ) ≤ (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2 := by nlinarith
      calc (1 / 16 : ℝ) * Real.exp (-|β|)
          ≤ ((Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2) * Real.exp (β * Real.cos θ) :=
            mul_le_mul hprod hexp (Real.exp_pos _).le (by positivity)
        _ = Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2 := by ring
  have hf0 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hf1 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_cos).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hf2 : IntervalIntegrable
      (fun θ ↦ Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2) volume 0 Real.pi :=
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.pow 2)).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have hexpand : (∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2) =
      su2WeylI2 β - 2 * c * su2WeylI1 β + c ^ 2 * su2WeylI0 β := by
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2 * (Real.cos θ - c) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((Real.exp (β * Real.cos θ) * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 -
            (2 * c) * (Real.exp (β * Real.cos θ) * Real.cos θ * (Real.sin θ) ^ 2)) +
            c ^ 2 * (Real.exp (β * Real.cos θ) * (Real.sin θ) ^ 2)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcongr,
      intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c))) (hf0.const_mul (c ^ 2)),
      intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hexpand] at hquad_pos
  have hmul := mul_pos hquad_pos hI0_pos
  have hident : (su2WeylI2 β - 2 * c * su2WeylI1 β + c ^ 2 * su2WeylI0 β) * su2WeylI0 β =
      su2WeylI2 β * su2WeylI0 β - (su2WeylI1 β) ^ 2 := by
    dsimp [c]; unfold su2CharRatio1; field_simp [hI0_pos.ne']; ring
  rwa [hident] at hmul

/-- Parametric differentiation of `∫_0^π e^{β cos θ} w(θ) dθ` for bounded continuous weight `w`. -/
private lemma hasDerivAt_weyl_weighted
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

theorem hasDerivAt_su2WeylI0 (β : ℝ) : HasDerivAt su2WeylI0 (su2WeylI1 β) β :=
  hasDerivAt_weyl_weighted (fun θ ↦ (Real.sin θ) ^ 2) (Real.continuous_sin.pow 2)
    zero_le_one (fun θ ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one θ) β

theorem hasDerivAt_su2WeylI1 (β : ℝ) : HasDerivAt su2WeylI1 (su2WeylI2 β) β := by
  have h := hasDerivAt_weyl_weighted (fun θ ↦ Real.cos θ * (Real.sin θ) ^ 2)
    (Real.continuous_cos.mul (Real.continuous_sin.pow 2)) zero_le_one
    (fun θ ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
      calc |Real.cos θ| * (Real.sin θ) ^ 2
          ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one θ) (Real.sin_sq_le_one θ) (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1) β
  have hfn : su2WeylI1 = fun b : ℝ ↦
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (b * Real.cos θ) * (Real.cos θ * (Real.sin θ) ^ 2) := by
    ext b
    unfold su2WeylI1
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hder : (∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * Real.cos θ * (Real.cos θ * (Real.sin θ) ^ 2)) = su2WeylI2 β := by
    unfold su2WeylI2
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hfn, ← hder]
  exact h

/-- Exact Bessel derivative `(d/dβ)(β³ I₁(β)) = β³ I₀(β)` for every `β ∈ ℝ`. -/
theorem hasDerivAt_cube_mul_su2WeylI1 (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ b ^ 3 * su2WeylI1 b) (β ^ 3 * su2WeylI0 β) β := by
  have hpow : HasDerivAt (fun b : ℝ ↦ b ^ 3) (3 * β ^ 2) β := by
    simpa using (hasDerivAt_pow 3 β)
  have hmul := hpow.mul (hasDerivAt_su2WeylI1 β)
  refine hmul.congr_deriv ?_
  have hbessel := (su2Weyl_three_I1_eq_beta_sin4 β).2
  linear_combination β ^ 2 * hbessel

/-- **Strict Monotonicity of `su2CharRatio1` (`su2CharRatio1_strictMono`):**
    Because `(d/dβ) r_{SU(2)}(β) = (I₂ I₀ - I₁²) / I₀² > 0` for all `β ∈ ℝ`, `su2CharRatio1`
    is strictly increasing across `(-∞, +∞)`. -/
theorem su2CharRatio1_strictMono : StrictMono su2CharRatio1 := by
  have hderiv : ∀ β : ℝ, HasDerivAt su2CharRatio1
      ((su2WeylI2 β * su2WeylI0 β - (su2WeylI1 β) ^ 2) / (su2WeylI0 β) ^ 2) β := fun β ↦ by
    have hI0_ne := (su2WeylI0_pos_and_ratio_lt_one β).1.ne'
    have hq := (hasDerivAt_su2WeylI1 β).div (hasDerivAt_su2WeylI0 β) hI0_ne
    exact hq.congr_deriv (by ring)
  refine strictMono_of_deriv_pos ?_
  intro β
  rw [(hderiv β).deriv]
  exact div_pos (su2Weyl_variance_pos β) (sq_pos_of_pos (su2WeylI0_pos_and_ratio_lt_one β).1)

/-- **Sharp Analytic Two-Sided Enclosures on `su2CharRatio1 β` (`su2CharRatio1_two_sided_bounds`):**
    For EVERY `β > 0`:
    1. `β / (4 + β) < su2CharRatio1 β`;
    2. `su2CharRatio1 β < β / 4`;
    3. `β * (su2CharRatio1 β) ^ 2 + 3 * su2CharRatio1 β < β`. -/
theorem su2CharRatio1_two_sided_bounds {β : ℝ} (hβ : 0 < β) :
    β / (4 + β) < su2CharRatio1 β ∧
    su2CharRatio1 β < β / 4 ∧
    β * (su2CharRatio1 β) ^ 2 + 3 * su2CharRatio1 β < β := by
  have hI0_pos := (su2WeylI0_pos_and_ratio_lt_one β).1
  -- 1. Lower Padé-Riccati bound `β / (4 + β) < r(β)` via `Q(b) = (4 + b) b³ I₁(b) - b⁴ I₀(b)`
  let Q : ℝ → ℝ := fun b ↦ (4 + b) * (b ^ 3 * su2WeylI1 b) - b ^ 4 * su2WeylI0 b
  have hQ_deriv : ∀ b : ℝ, HasDerivAt Q
      (b ^ 3 * su2WeylI1 b + b ^ 4 * (su2WeylI0 b - su2WeylI1 b)) b := fun b ↦ by
    have h4b : HasDerivAt (fun x : ℝ ↦ 4 + x) 1 b := by
      simpa using (hasDerivAt_id b).const_add 4
    have hb4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * b ^ 3) b := by
      simpa using (hasDerivAt_pow 4 b)
    have h1 := h4b.mul (hasDerivAt_cube_mul_su2WeylI1 b)
    have h2 := hb4.mul (hasDerivAt_su2WeylI0 b)
    exact (h1.sub h2).congr_deriv (by ring)
  have hQ_mono : StrictMonoOn Q (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun b _ ↦ (hQ_deriv b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    rw [(hQ_deriv b).deriv]
    have hI1_b := (su2WeylI1_pos_of_pos hb).1
    have hdiff_b := (su2WeylI0_pos_and_ratio_lt_one b).2.1
    positivity
  have hQ0 : Q 0 = 0 := by dsimp [Q]; ring
  have hQ_pos : 0 < Q β := by
    have h := hQ_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hβ) hβ
    rwa [hQ0] at h
  have hlo : β / (4 + β) < su2CharRatio1 β := by
    unfold su2CharRatio1
    rw [div_lt_div_iff₀ (by positivity) hI0_pos]
    dsimp [Q] at hQ_pos
    have hpos_b3 : 0 < β ^ 3 := by positivity
    nlinarith
  -- 2. Upper Taylor slope bound `r(β) < β / 4` via `P(b) = b⁴ I₀(b) - 4 (b³ I₁(b))`
  let P : ℝ → ℝ := fun b ↦ b ^ 4 * su2WeylI0 b - 4 * (b ^ 3 * su2WeylI1 b)
  have hP_deriv : ∀ b : ℝ, HasDerivAt P (b ^ 4 * su2WeylI1 b) b := fun b ↦ by
    have hb4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * b ^ 3) b := by
      simpa using (hasDerivAt_pow 4 b)
    have h1 := hb4.mul (hasDerivAt_su2WeylI0 b)
    have h2 := (hasDerivAt_cube_mul_su2WeylI1 b).const_mul 4
    exact (h1.sub h2).congr_deriv (by ring)
  have hP_mono : StrictMonoOn P (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun b _ ↦ (hP_deriv b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    rw [(hP_deriv b).deriv]
    have hI1_b := (su2WeylI1_pos_of_pos hb).1
    positivity
  have hP0 : P 0 = 0 := by dsimp [P]; ring
  have hP_pos : 0 < P β := by
    have h := hP_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hβ) hβ
    rwa [hP0] at h
  have hhi_lin : su2CharRatio1 β < β / 4 := by
    unfold su2CharRatio1
    rw [div_lt_div_iff₀ hI0_pos (by norm_num)]
    dsimp [P] at hP_pos
    have hpos_b3 : 0 < β ^ 3 := by positivity
    nlinarith
  -- 3. Asymptotically exact Riccati upper bound `β * r(β)^2 + 3 * r(β) < β`
  have hvar := su2Weyl_variance_pos β
  have hbessel := (su2Weyl_three_I1_eq_beta_sin4 β).2
  have hric : β * (su2CharRatio1 β) ^ 2 + 3 * su2CharRatio1 β < β := by
    unfold su2CharRatio1
    have hI0_sq : 0 < (su2WeylI0 β) ^ 2 := sq_pos_of_pos hI0_pos
    have hmul_pos : 0 < β * (su2WeylI2 β * su2WeylI0 β - (su2WeylI1 β) ^ 2) :=
      mul_pos hβ hvar
    have hrew : β - (β * (su2WeylI1 β / su2WeylI0 β) ^ 2 + 3 * (su2WeylI1 β / su2WeylI0 β)) =
        (β * (su2WeylI2 β * su2WeylI0 β - (su2WeylI1 β) ^ 2) +
          su2WeylI0 β * (β * (su2WeylI0 β - su2WeylI2 β) - 3 * su2WeylI1 β)) /
          (su2WeylI0 β) ^ 2 := by
      field_simp [hI0_pos.ne']
      ring
    have hz : β * (su2WeylI0 β - su2WeylI2 β) - 3 * su2WeylI1 β = 0 := by linarith
    have hrhs_pos : 0 < β - (β * (su2WeylI1 β / su2WeylI0 β) ^ 2 +
        3 * (su2WeylI1 β / su2WeylI0 β)) := by
      rw [hrew, hz, mul_zero, add_zero]
      exact div_pos hmul_pos hI0_sq
    linarith
  exact ⟨hlo, hhi_lin, hric⟩

/-- **Sighted Convexity Control Near `β = 0` (`spin2_ratio_model_not_concave_near_zero`, `§40.1 (5)`):**
    Higher character ratios `r_j(β) = I_{j+1}(β) / I_1(β)` (`j ≥ 2`) behave as `β^2 / 24 + O(β^4)`
    at `β → 0`; on the exact rational Padé model `r₂_model(β) = β^2 / (24 + β^2)`, the midpoint
    concavity inequality `r₂((0 + 2)/2) ≥ (r₂(0) + r₂(2)) / 2` FAILS (`1/25 < 1/14`), proving why
    endpoint bounds on `[bLo, bHi]` must use **monotonicity**, never concavity! -/
theorem spin2_ratio_model_not_concave_near_zero :
    let r2 : ℝ → ℝ := fun β ↦ β ^ 2 / (24 + β ^ 2)
    r2 1 < (r2 0 + r2 2) / 2 := by
  norm_num

/-! ## Section 3. Anti-R1 Kernel-Decidable `SU2HaarBesselSubbox` Cover Verifier -/

/-- Certified rational interval row `[bLo, bHi]` carrying `SU(2)` Weyl–Haar character ratio
    enclosures `[rLo, rHi] ⊂ [0, 1)`. -/
structure SU2HaarBesselSubbox where
  bLo : ℚ
  bHi : ℚ
  rLo : ℚ
  rHi : ℚ
  deriving DecidableEq, Repr

/-- Kernel-decidable algebraic-analytic certificate check on a single `SU2HaarBesselSubbox`:
    verifies `0 ≤ bLo < bHi`, `0 ≤ rLo ≤ rHi < 1`, the Padé lower-bound certificate
    `(4 + bLo) * rLo ≤ bLo`, and EITHER the Taylor upper-bound certificate `bHi ≤ 4 * rHi` OR
    the Riccati-Bessel upper-bound certificate `bHi ≤ bHi * rHi^2 + 3 * rHi`. -/
def checkSU2SubboxBool (s : SU2HaarBesselSubbox) : Bool :=
  decide (0 ≤ s.bLo ∧ s.bLo < s.bHi ∧ 0 ≤ s.rLo ∧ s.rLo ≤ s.rHi ∧ s.rHi < 1 ∧
    (4 + s.bLo) * s.rLo ≤ s.bLo ∧
    (s.bHi ≤ 4 * s.rHi ∨ s.bHi ≤ s.bHi * s.rHi ^ 2 + 3 * s.rHi))

/-- Contiguous chain checker starting at `cur` up to `hiTarget`. -/
def checkSU2ChainFromBool : ℚ → List SU2HaarBesselSubbox → ℚ → Bool
  | cur, [], hiTarget => decide (hiTarget ≤ cur)
  | cur, s :: rest, hiTarget =>
      decide (s.bLo = cur) && checkSU2SubboxBool s && checkSU2ChainFromBool s.bHi rest hiTarget

/-- Top-level kernel-decidable `SU(2)` Haar–Bessel interval-cover verifier for `[loTarget, hiTarget]`. -/
def checkSU2HaarCoverBool (loTarget hiTarget : ℚ) : List SU2HaarBesselSubbox → Bool
  | [] => false
  | s0 :: rest =>
      decide (s0.bLo ≤ loTarget) && checkSU2SubboxBool s0 &&
        checkSU2ChainFromBool s0.bHi rest hiTarget

/-- Analytic soundness of a single certified subbox `s`: for EVERY real `β ∈ [s.bLo, s.bHi]`,
    the actual `intervalIntegral` ratio `su2CharRatio1 β` lies in `[s.rLo, s.rHi] ⊂ [0, 1)`. -/
theorem checkSU2SubboxBool_sound {s : SU2HaarBesselSubbox}
    (hok : checkSU2SubboxBool s = true)
    {β : ℝ} (hlo : (s.bLo : ℝ) ≤ β) (hhi : β ≤ (s.bHi : ℝ)) :
    0 ≤ (s.rLo : ℝ) ∧
    (s.rLo : ℝ) ≤ su2CharRatio1 β ∧
    su2CharRatio1 β ≤ (s.rHi : ℝ) ∧
    (s.rHi : ℝ) < 1 ∧
    0 < 1 - su2CharRatio1 β := by
  unfold checkSU2SubboxBool at hok
  rw [decide_eq_true_iff] at hok
  obtain ⟨hbLo0, hbLt, hrLo0, _hrLe, hrHi1, hcert_lo, hcert_hi⟩ := hok
  have hbLoR0 : (0 : ℝ) ≤ (s.bLo : ℝ) := by exact_mod_cast hbLo0
  have hbHi_pos : (0 : ℝ) < (s.bHi : ℝ) := lt_of_le_of_lt hbLoR0 (by exact_mod_cast hbLt)
  have hrLoR0 : (0 : ℝ) ≤ (s.rLo : ℝ) := by exact_mod_cast hrLo0
  have hrHiR1 : (s.rHi : ℝ) < 1 := by exact_mod_cast hrHi1
  have hrHiR0 : (0 : ℝ) ≤ (s.rHi : ℝ) := le_trans hrLoR0 (by exact_mod_cast _hrLe)
  -- Lower bound: `(s.rLo : ℝ) ≤ su2CharRatio1 (s.bLo : ℝ) ≤ su2CharRatio1 β`
  have hlo_bLo : (s.rLo : ℝ) ≤ su2CharRatio1 (s.bLo : ℝ) := by
    rcases eq_or_lt_of_le hbLoR0 with hb0 | hb_pos
    · have hcertR : (4 + (s.bLo : ℝ)) * (s.rLo : ℝ) ≤ (s.bLo : ℝ) := by exact_mod_cast hcert_lo
      rw [← hb0] at hcertR ⊢
      rw [su2Weyl_at_zero.2.2]
      linarith
    · have hcertR : (4 + (s.bLo : ℝ)) * (s.rLo : ℝ) ≤ (s.bLo : ℝ) := by exact_mod_cast hcert_lo
      have hpad := (su2CharRatio1_two_sided_bounds hb_pos).1
      have hle_div : (s.rLo : ℝ) ≤ (s.bLo : ℝ) / (4 + (s.bLo : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact hle_div.trans hpad.le
  have hlo_β : (s.rLo : ℝ) ≤ su2CharRatio1 β :=
    hlo_bLo.trans (su2CharRatio1_strictMono.monotone hlo)
  -- Upper bound: `su2CharRatio1 β ≤ su2CharRatio1 (s.bHi : ℝ) ≤ (s.rHi : ℝ)`
  have hhi_bHi : su2CharRatio1 (s.bHi : ℝ) ≤ (s.rHi : ℝ) := by
    have hbds := su2CharRatio1_two_sided_bounds hbHi_pos
    rcases hcert_hi with hlinQ | hricQ
    · have hlinR : (s.bHi : ℝ) ≤ 4 * (s.rHi : ℝ) := by exact_mod_cast hlinQ
      linarith [hbds.2.1]
    · have hricR : (s.bHi : ℝ) ≤ (s.bHi : ℝ) * (s.rHi : ℝ) ^ 2 + 3 * (s.rHi : ℝ) := by
        exact_mod_cast hricQ
      by_contra! hgt
      have hR_nn : 0 ≤ su2CharRatio1 (s.bHi : ℝ) := le_trans hrHiR0 hgt.le
      have hsq_lt : (s.rHi : ℝ) ^ 2 < (su2CharRatio1 (s.bHi : ℝ)) ^ 2 := by nlinarith
      have hcontra : (s.bHi : ℝ) * (s.rHi : ℝ) ^ 2 + 3 * (s.rHi : ℝ) <
          (s.bHi : ℝ) * (su2CharRatio1 (s.bHi : ℝ)) ^ 2 + 3 * su2CharRatio1 (s.bHi : ℝ) := by
        nlinarith
      linarith [hbds.2.2]
  have hhi_β : su2CharRatio1 β ≤ (s.rHi : ℝ) :=
    (su2CharRatio1_strictMono.monotone hhi).trans hhi_bHi
  exact ⟨hrLoR0, hlo_β, hhi_β, hrHiR1, by linarith⟩

private lemma checkSU2ChainFromBool_sound (cur : ℚ) (boxes : List SU2HaarBesselSubbox) (hiTarget : ℚ)
    (hchain : checkSU2ChainFromBool cur boxes hiTarget = true) :
    ∀ β : ℝ, (cur : ℝ) ≤ β → β ≤ (hiTarget : ℝ) →
      (cur = hiTarget ∧ β = (cur : ℝ)) ∨
      ∃ s ∈ boxes, (s.bLo : ℝ) ≤ β ∧ β ≤ (s.bHi : ℝ) ∧
        0 ≤ (s.rLo : ℝ) ∧ (s.rLo : ℝ) ≤ su2CharRatio1 β ∧
        su2CharRatio1 β ≤ (s.rHi : ℝ) ∧ (s.rHi : ℝ) < 1 ∧ 0 < 1 - su2CharRatio1 β := by
  induction boxes generalizing cur with
  | nil =>
    simp only [checkSU2ChainFromBool, decide_eq_true_eq] at hchain
    intro β hb_lo hb_hi
    have hcur_ge : (hiTarget : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hchain
    have heqR : (cur : ℝ) = (hiTarget : ℝ) := le_antisymm (hb_lo.trans hb_hi) hcur_ge
    exact Or.inl ⟨by exact_mod_cast heqR, le_antisymm (hb_hi.trans (le_of_eq heqR.symm)) hb_lo⟩
  | cons s rest ih =>
    simp only [checkSU2ChainFromBool, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨⟨hlo_eq, hsub⟩, hrest⟩ := hchain
    intro β hb_lo hb_hi
    by_cases hb_s : β ≤ (s.bHi : ℝ)
    · right
      have hbs_lo : (s.bLo : ℝ) ≤ β := by rw [hlo_eq]; exact hb_lo
      exact ⟨s, List.mem_cons_self, hbs_lo, hb_s, checkSU2SubboxBool_sound hsub hbs_lo hb_s⟩
    · push Not at hb_s
      rcases ih s.bHi hrest β hb_s.le hb_hi with ⟨_, hb_eq⟩ | ⟨s', hs', hprops⟩
      · linarith
      · exact Or.inr ⟨s', List.mem_cons_of_mem s hs', hprops⟩

/-- **Analytic Soundness of `checkSU2HaarCoverBool` (`checkSU2HaarCoverBool_sound`):**
    Whenever `checkSU2HaarCoverBool loTarget hiTarget boxes = true` (`decide +kernel`), EVERY real
    coupling `β ∈ [loTarget, hiTarget]` lies in `[s.bLo, s.bHi]` for a certified row `s ∈ boxes`
    whose rational endpoints enclose the actual `intervalIntegral` `su2CharRatio1 β`! -/
theorem checkSU2HaarCoverBool_sound
    {loTarget hiTarget : ℚ} {boxes : List SU2HaarBesselSubbox}
    (hcov : checkSU2HaarCoverBool loTarget hiTarget boxes = true)
    {β : ℝ} (hlo : (loTarget : ℝ) ≤ β) (hhi : β ≤ (hiTarget : ℝ)) :
    ∃ s ∈ boxes,
      (s.bLo : ℝ) ≤ β ∧ β ≤ (s.bHi : ℝ) ∧
      0 ≤ (s.rLo : ℝ) ∧ (s.rLo : ℝ) ≤ su2CharRatio1 β ∧
      su2CharRatio1 β ≤ (s.rHi : ℝ) ∧ (s.rHi : ℝ) < 1 ∧ 0 < 1 - su2CharRatio1 β := by
  cases boxes with
  | nil => simp [checkSU2HaarCoverBool] at hcov
  | cons s0 rest =>
    simp only [checkSU2HaarCoverBool, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨hs0_lo, hs0_ok⟩, hchain⟩ := hcov
    have hbs0 : (s0.bLo : ℝ) ≤ β := le_trans (by exact_mod_cast hs0_lo) hlo
    by_cases hb_hi0 : β ≤ (s0.bHi : ℝ)
    · exact ⟨s0, List.mem_cons_self, hbs0, hb_hi0, checkSU2SubboxBool_sound hs0_ok hbs0 hb_hi0⟩
    · push Not at hb_hi0
      rcases checkSU2ChainFromBool_sound s0.bHi rest hiTarget hchain β hb_hi0.le hhi with
        ⟨_, hb_eq⟩ | ⟨s', hs', hprops⟩
      · linarith
      · exact ⟨s', List.mem_cons_of_mem s0 hs', hprops⟩

/-- Concrete 5-box rational enclosure cover over `[1 / 860, 150]`. -/
def su2CrossoverFiveBoxCover : List SU2HaarBesselSubbox :=
  [ ⟨1 / 860, 1, 1 / 3500, 1 / 4⟩,
    ⟨1, 4, 1 / 5, 7 / 10⟩,
    ⟨4, 16, 1 / 2, 23 / 25⟩,
    ⟨16, 60, 4 / 5, 49 / 50⟩,
    ⟨60, 160, 15 / 16, 991 / 1000⟩ ]

/-- **Two-Sided Anti-R1 Theorem (`anti_R1_zero_and_tight_rows_refused_and_five_box_certified`):**
    1. `CrossLaneWallReading.R1`'s uncomputed zero-bound row `[⟨1/860, 150, 0, 0⟩]` is REFUSED
       (`= false`) by `decide +kernel`;
    2. Even a plausible-looking forged row `[⟨1/860, 150, 0, 97/100⟩]` is REFUSED (`= false`)
       by `decide +kernel`, AND is genuinely FALSE on the `intervalIntegral` (`su2CharRatio1 150 > 75/77 > 97/100`);
    3. `su2CrossoverFiveBoxCover` IS certified (`= true`) by `decide +kernel`, guaranteeing
       `1 / 3500 ≤ su2CharRatio1 β ≤ 991 / 1000 < 1` across ALL `β ∈ [1 / 860, 150]`! -/
theorem anti_R1_zero_and_tight_rows_refused_and_five_box_certified :
    checkSU2HaarCoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 0⟩] = false ∧
    checkSU2HaarCoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 97 / 100⟩] = false ∧
    checkSU2HaarCoverBool (1 / 860) 150 su2CrossoverFiveBoxCover = true ∧
    (97 / 100 : ℝ) < su2CharRatio1 150 ∧
    (∀ β : ℝ, (1 / 860 : ℝ) ≤ β → β ≤ 150 →
      (1 / 3500 : ℝ) ≤ su2CharRatio1 β ∧ su2CharRatio1 β ≤ (991 / 1000 : ℝ) ∧
      (9 / 1000 : ℝ) ≤ 1 - su2CharRatio1 β) := by
  have hcert : checkSU2HaarCoverBool (1 / 860) 150 su2CrossoverFiveBoxCover = true := by
    decide +kernel
  have h150 : (97 / 100 : ℝ) < su2CharRatio1 150 := by
    have hlo := (su2CharRatio1_two_sided_bounds (by norm_num : (0 : ℝ) < 150)).1
    linarith [show (97 / 100 : ℝ) < (150 : ℝ) / (4 + 150) by norm_num]
  refine ⟨by decide +kernel, by decide +kernel, hcert, h150, fun β hβ_lo hβ_hi ↦ ?_⟩
  obtain ⟨s, hs_mem, _, _, _, hr_lo, hr_hi, _, _⟩ :=
    checkSU2HaarCoverBool_sound hcert
      (by norm_num; linarith : ((1 / 860 : ℚ) : ℝ) ≤ β)
      (by norm_num; linarith : β ≤ ((150 : ℚ) : ℝ))
  have hs_bounds : (1 / 3500 : ℝ) ≤ (s.rLo : ℝ) ∧ (s.rHi : ℝ) ≤ (991 / 1000 : ℝ) := by
    simp only [su2CrossoverFiveBoxCover, List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  exact ⟨hs_bounds.1.trans hr_lo, hr_hi.trans hs_bounds.2, by linarith⟩

/-- Monotonicity alias matching §5.2 (`su2CharRatio1_mono`). -/
theorem su2CharRatio1_mono : Monotone su2CharRatio1 :=
  su2CharRatio1_strictMono.monotone

/-- Direct anti-R1 zero-row refusal & `75/77` lower bound at `β = 150` (`anti_R1_zero_row_refused`). -/
theorem anti_R1_zero_row_refused :
    checkSU2HaarCoverBool (1 / 860) 150 [⟨1 / 860, 150, 0, 0⟩] = false ∧
    (75 / 77 : ℝ) < su2CharRatio1 150 ∧
    checkSU2HaarCoverBool (1 / 860) 150 su2CrossoverFiveBoxCover = true := by
  have hanti := anti_R1_zero_and_tight_rows_refused_and_five_box_certified
  have h150 : (75 / 77 : ℝ) < su2CharRatio1 150 := by
    have hlo := (su2CharRatio1_two_sided_bounds (by norm_num : (0 : ℝ) < 150)).1
    linarith [show (75 / 77 : ℝ) = (150 : ℝ) / (4 + 150) by norm_num]
  exact ⟨hanti.1, h150, hanti.2.2.1⟩

end Aperanton.SU2HaarBesselEnclosure4D

#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2Weyl_at_zero
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2WeylI0_pos_and_ratio_lt_one
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2Weyl_three_I1_eq_beta_sin4
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2WeylI1_pos_of_pos
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2Weyl_variance_pos
#print axioms Aperanton.SU2HaarBesselEnclosure4D.hasDerivAt_su2WeylI0
#print axioms Aperanton.SU2HaarBesselEnclosure4D.hasDerivAt_su2WeylI1
#print axioms Aperanton.SU2HaarBesselEnclosure4D.hasDerivAt_cube_mul_su2WeylI1
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2CharRatio1_strictMono
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2CharRatio1_mono
#print axioms Aperanton.SU2HaarBesselEnclosure4D.su2CharRatio1_two_sided_bounds
#print axioms Aperanton.SU2HaarBesselEnclosure4D.spin2_ratio_model_not_concave_near_zero
#print axioms Aperanton.SU2HaarBesselEnclosure4D.checkSU2SubboxBool_sound
#print axioms Aperanton.SU2HaarBesselEnclosure4D.checkSU2HaarCoverBool_sound
#print axioms Aperanton.SU2HaarBesselEnclosure4D.anti_R1_zero_and_tight_rows_refused_and_five_box_certified
#print axioms Aperanton.SU2HaarBesselEnclosure4D.anti_R1_zero_row_refused
