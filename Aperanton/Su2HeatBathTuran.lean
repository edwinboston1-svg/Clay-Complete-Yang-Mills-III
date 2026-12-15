/-
  Su2HeatBathTuran.lean -- the analytic core of the sharp one-link row of SU(2) (a text of
  2026-11-20; the Crossing page 69.43 (a)).

  THE ANALYTIC CORE.  The one-link heat-bath law of Wilson's SU(2) is, after a left translation, the
  class law with density proportional to `exp (κ cos θ) sin² θ` on `[0, π]` (`x₀ = cos θ` is the
  coordinate along the staple sum, `κ ≥ 0`).  With
      `J n κ = ∫_0^π sin^n θ · exp (κ cos θ) dθ`,   `K n κ = ∫_0^π sin^n θ cos θ · exp (κ cos θ) dθ`
  the law has `Z = J 2`, mean of `x₀` equal to `K 2 / J 2 = κ J 4 / (3 J 2)` and
  `E[x₀²] = (J 2 - J 4) / J 2`.

    V0  `ibp_a`, `ibp_b`: `(n+1) K n = κ J (n+2)` and `(n+1) J n - (n+2) J (n+2) = κ K (n+2)`.
    V0' `hasDerivAt_J`: `d/dκ J n = K n`.
    V1  `four_J4_le`: `4 J 4 ≤ 3 J 2`, that is `E[x₀²] ≥ 1/4`.  So a TRANSVERSE coordinate has
        second moment `(1 - E[x₀²])/3 ≤ 1/4`.
    V2  `nine_J2_le`: for `κ ≥ 0`, `9 J 2 ≤ 2 √(3κ² + 36) J 4` (a lower bound of the mean; equality at
        `κ = 0`).  Proof: `Ψ(κ) = κ⁴ e^{R/2} (J 4 / 3 - 3 J 2 / (2R))`, `R = √(3κ² + 36)`, has
        `Ψ' = κ³ e^{R/2} J 2 (R - 6)³ / (4 R³) ≥ 0` and `Ψ(0) = 0`.
    V3  `variance_le`: for `κ ≥ 0`, `J 2 (J 2 - J 4) - (κ J 4 / 3)² ≤ (J 2)² / 4`:
        THE VARIANCE OF THE LONGITUDINAL COORDINATE IS AT MOST 1/4.

  With V1 and V3 every coordinate of the heat-bath law has variance at most 1/4, which gives the
  one-link row `β` (kernel units) for each common plaquette in the place of the tilt lemma's `2 β`,
  and the cold window `β < 1/18` through `OneLinkRowColdWindow4D.exists_cold_side_of_row`.
  Parts 2 (the Haar reduction) and 3 (the staple algebra of the lattice) are not written yet.

  FROM WHICH HYPOTHESES.
  Each statement takes the hypotheses it names.

  ORIGIN.
  A text of the working directory, compiled against the library and entered on 2026-12-14:
  folder `STDLIB/build/aperanton/exothen2/vmf`,
  file `Su2HeatBathTuran.lean`.
-/
import Mathlib

set_option linter.style.header false

set_option linter.style.longLine false


namespace Exo2VMF

open MeasureTheory Real Set Filter Topology

noncomputable section

/-- `J n κ = ∫_0^π sin^n θ · exp (κ cos θ) dθ`. -/
def J (n : ℕ) (κ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, sin θ ^ n * exp (κ * cos θ)

/-- `K n κ = ∫_0^π sin^n θ cos θ · exp (κ cos θ) dθ`. -/
def K (n : ℕ) (κ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, sin θ ^ n * cos θ * exp (κ * cos θ)

lemma cont_J (n : ℕ) (κ : ℝ) : Continuous fun θ : ℝ ↦ sin θ ^ n * exp (κ * cos θ) := by
  fun_prop

lemma cont_K (n : ℕ) (κ : ℝ) : Continuous fun θ : ℝ ↦ sin θ ^ n * cos θ * exp (κ * cos θ) := by
  fun_prop

/-- **V0a.** `(n + 1) K n = κ J (n + 2)`: integrate `d/dθ [sin^{n+1} θ · e^{κ cos θ}]`. -/
theorem ibp_a (n : ℕ) (κ : ℝ) : ((n : ℝ) + 1) * K n κ = κ * J (n + 2) κ := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1) * exp (κ * cos θ))
        (((n : ℝ) + 1) * (sin θ ^ n * cos θ * exp (κ * cos θ)) -
          κ * (sin θ ^ (n + 2) * exp (κ * cos θ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1)) (((n : ℝ) + 1) * sin θ ^ n * cos θ) θ := by
      have h := (hasDerivAt_pow (n + 1) (sin θ)).comp θ (hasDerivAt_sin θ)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun θ : ℝ ↦ exp (κ * cos θ)) (exp (κ * cos θ) * (κ * (-sin θ))) θ :=
      ((hasDerivAt_cos θ).const_mul κ).exp
    have h := h1.mul h2
    convert h using 1
    ring
  have hf : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + 1) * (sin θ ^ n * cos θ * exp (κ * cos θ)))
      volume 0 π := ((cont_K n κ).const_mul _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ : ℝ ↦ κ * (sin θ ^ (n + 2) * exp (κ * cos θ)))
      volume 0 π := ((cont_J (n + 2) κ).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.sub hg)
  rw [intervalIntegral.integral_sub hf hg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : sin π ^ (n + 1) * exp (κ * cos π) - sin 0 ^ (n + 1) * exp (κ * cos 0) = 0 := by
    simp
  rw [h0] at h
  unfold K J
  linarith

/-- **V0b.** `(n + 1) J n - (n + 2) J (n + 2) = κ K (n + 2)`: integrate
`d/dθ [sin^{n+1} θ cos θ · e^{κ cos θ}]`. -/
theorem ibp_b (n : ℕ) (κ : ℝ) :
    ((n : ℝ) + 1) * J n κ - ((n : ℝ) + 2) * J (n + 2) κ = κ * K (n + 2) κ := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1) * cos θ * exp (κ * cos θ))
        (((n : ℝ) + 1) * (sin θ ^ n * exp (κ * cos θ)) -
          ((n : ℝ) + 2) * (sin θ ^ (n + 2) * exp (κ * cos θ)) -
          κ * (sin θ ^ (n + 2) * cos θ * exp (κ * cos θ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1)) (((n : ℝ) + 1) * sin θ ^ n * cos θ) θ := by
      have h := (hasDerivAt_pow (n + 1) (sin θ)).comp θ (hasDerivAt_sin θ)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun θ : ℝ ↦ exp (κ * cos θ)) (exp (κ * cos θ) * (κ * (-sin θ))) θ :=
      ((hasDerivAt_cos θ).const_mul κ).exp
    have h := (h1.mul (hasDerivAt_cos θ)).mul h2
    convert h using 1
    simp only [Pi.mul_apply]
    linear_combination (-(((n : ℝ) + 1) * sin θ ^ n * exp (κ * cos θ))) * sin_sq_add_cos_sq θ
  have hf : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + 1) * (sin θ ^ n * exp (κ * cos θ)))
      volume 0 π := ((cont_J n κ).const_mul _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + 2) * (sin θ ^ (n + 2) * exp (κ * cos θ)))
      volume 0 π := ((cont_J (n + 2) κ).const_mul _).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun θ : ℝ ↦ κ * (sin θ ^ (n + 2) * cos θ * exp (κ * cos θ)))
      volume 0 π := ((cont_K (n + 2) κ).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hf.sub hg).sub hk)
  rw [intervalIntegral.integral_sub (hf.sub hg) hk, intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : sin π ^ (n + 1) * cos π * exp (κ * cos π) -
      sin 0 ^ (n + 1) * cos 0 * exp (κ * cos 0) = 0 := by
    simp
  rw [h0] at h
  unfold K J
  linarith

/-- **V0'.** `d/dκ J n = K n`. -/
theorem hasDerivAt_J (n : ℕ) (κ₀ : ℝ) : HasDerivAt (J n) (K n κ₀) κ₀ := by
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) π → ∀ x ∈ Metric.ball κ₀ 1,
      ‖sin t ^ n * cos t * exp (x * cos t)‖ ≤ exp (|κ₀| + 1) := by
    refine Eventually.of_forall fun t _ x hx ↦ ?_
    have hx' : |x - κ₀| < 1 := by
      rwa [Metric.mem_ball, Real.dist_eq] at hx
    have hxabs : |x| ≤ |κ₀| + 1 := by
      have h1 : |x| ≤ |x - κ₀| + |κ₀| := by
        have := abs_add_le (x - κ₀) κ₀
        simpa using this
      linarith
    have hexp : x * cos t ≤ |κ₀| + 1 := by
      have h1 : x * cos t ≤ |x * cos t| := le_abs_self _
      have h2 : |x * cos t| ≤ |x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
    have hs : |sin t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
    have hc : |cos t| ≤ 1 := abs_cos_le_one t
    have he : exp (x * cos t) ≤ exp (|κ₀| + 1) := exp_le_exp.mpr hexp
    calc |sin t| ^ n * |cos t| * exp (x * cos t)
        ≤ 1 * 1 * exp (|κ₀| + 1) :=
          mul_le_mul (mul_le_mul hs hc (abs_nonneg _) zero_le_one) he (exp_pos _).le
            (by norm_num)
      _ = exp (|κ₀| + 1) := by ring
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) π → ∀ x ∈ Metric.ball κ₀ 1,
      HasDerivAt (fun x : ℝ ↦ sin t ^ n * exp (x * cos t))
        (sin t ^ n * cos t * exp (x * cos t)) x := by
    refine Eventually.of_forall fun t _ x _ ↦ ?_
    have h0 : HasDerivAt (fun y : ℝ ↦ y * cos t) (cos t) x := hasDerivAt_mul_const (cos t)
    have h := (h0.exp).const_mul (sin t ^ n)
    convert h using 1
    ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℝ) (t : ℝ) ↦ sin t ^ n * exp (x * cos t))
    (F' := fun (x : ℝ) (t : ℝ) ↦ sin t ^ n * cos t * exp (x * cos t))
    (x₀ := κ₀) (s := Metric.ball κ₀ 1) (a := 0) (b := π) (bound := fun _ ↦ exp (|κ₀| + 1))
    (μ := volume)
    (Metric.ball_mem_nhds κ₀ one_pos)
    (Eventually.of_forall fun x ↦ (cont_J n x).aestronglyMeasurable)
    ((cont_J n κ₀).intervalIntegrable _ _)
    (cont_K n κ₀).aestronglyMeasurable
    hbound intervalIntegrable_const hdiff
  exact h.2

/-- `J n κ > 0`. -/
theorem J_pos (n : ℕ) (κ : ℝ) : 0 < J n κ := by
  unfold J
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((cont_J n κ).intervalIntegrable _ _)
    (fun θ hθ ↦ ?_) pi_pos
  exact mul_pos (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) n) (exp_pos _)

/-- **V1.** `4 J 4 ≤ 3 J 2`: the second moment of the longitudinal coordinate is at least `1/4`. -/
theorem four_J4_le (κ : ℝ) : 4 * J 4 κ ≤ 3 * J 2 κ := by
  have h1 := ibp_b 2 κ
  have h2 := ibp_a 4 κ
  norm_num at h1 h2
  have h6 := J_pos 6 κ
  have hk : κ * K 4 κ = κ ^ 2 * J 6 κ / 5 := by
    have : K 4 κ = κ * J 6 κ / 5 := by linarith
    rw [this]
    ring
  have hnn : 0 ≤ κ ^ 2 * J 6 κ / 5 := by positivity
  linarith

/-- The function whose monotonicity gives V2. -/
def Psi (κ : ℝ) : ℝ :=
  κ ^ 4 * exp (sqrt (3 * κ ^ 2 + 36) / 2) *
    (J 4 κ / 3 - 3 * J 2 κ / (2 * sqrt (3 * κ ^ 2 + 36)))

/-- The derivative of `Psi`, for every `κ`. -/
theorem hasDerivAt_Psi (κ : ℝ) :
    HasDerivAt Psi
      ((4 * κ ^ 3 * exp (sqrt (3 * κ ^ 2 + 36) / 2) +
          κ ^ 4 * (exp (sqrt (3 * κ ^ 2 + 36) / 2) *
            (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36)) / 2))) *
          (J 4 κ / 3 - 3 * J 2 κ / (2 * sqrt (3 * κ ^ 2 + 36))) +
        κ ^ 4 * exp (sqrt (3 * κ ^ 2 + 36) / 2) *
          (K 4 κ / 3 -
            (3 * K 2 κ * (2 * sqrt (3 * κ ^ 2 + 36)) -
                3 * J 2 κ * (2 * (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36))))) /
              (2 * sqrt (3 * κ ^ 2 + 36)) ^ 2)) κ := by
  have hpos : (0 : ℝ) < 3 * κ ^ 2 + 36 := by positivity
  have hR0 : sqrt (3 * κ ^ 2 + 36) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have h0 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 + 36) (3 * (2 * κ)) κ := by
    have h := ((hasDerivAt_pow 2 κ).const_mul 3).add_const 36
    simpa using h
  have hR : HasDerivAt (fun x : ℝ ↦ sqrt (3 * x ^ 2 + 36))
      (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36))) κ := h0.sqrt hpos.ne'
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * κ ^ 3) κ := by
    have h := hasDerivAt_pow 4 κ
    simpa using h
  have hb : HasDerivAt (fun x : ℝ ↦ exp (sqrt (3 * x ^ 2 + 36) / 2))
      (exp (sqrt (3 * κ ^ 2 + 36) / 2) * (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36)) / 2)) κ :=
    (hR.div_const 2).exp
  have hc : HasDerivAt (fun x : ℝ ↦ J 4 x / 3 - 3 * J 2 x / (2 * sqrt (3 * x ^ 2 + 36)))
      (K 4 κ / 3 -
        (3 * K 2 κ * (2 * sqrt (3 * κ ^ 2 + 36)) -
            3 * J 2 κ * (2 * (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36))))) /
          (2 * sqrt (3 * κ ^ 2 + 36)) ^ 2) κ :=
    ((hasDerivAt_J 4 κ).div_const 3).sub
      (((hasDerivAt_J 2 κ).const_mul 3).div (hR.const_mul 2) (mul_ne_zero two_ne_zero hR0))
  exact (ha.mul hb).mul hc

/-- For `κ > 0` the derivative of `Psi` is `κ³ e^{R/2} J 2 · c₂` with
`c₂ = 1 - 6/R - 9κ²/(4R²) + 9κ²/(2R³) = (R - 6)³/(4R³) ≥ 0`. -/
theorem deriv_Psi_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv Psi κ := by
  rw [(hasDerivAt_Psi κ).deriv]
  set R : ℝ := sqrt (3 * κ ^ 2 + 36) with hRdef
  have hpos : (0 : ℝ) < 3 * κ ^ 2 + 36 := by positivity
  have hR2 : R ^ 2 = 3 * κ ^ 2 + 36 := sq_sqrt hpos.le
  have hRpos : 0 < R := sqrt_pos.mpr hpos
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hR0 : R ≠ 0 := hRpos.ne'
  have hR6 : 6 ≤ R := by
    by_contra hcon
    have hlt : R < 6 := not_le.mp hcon
    have hprod : 0 < (6 - R) * (6 + R) := mul_pos (by linarith) (by linarith)
    nlinarith [hprod, hR2, sq_nonneg κ]
  have hk2 : K 2 κ = κ * J 4 κ / 3 := by
    have h := ibp_a 2 κ
    norm_num at h
    linarith
  have hk4 : K 4 κ = (3 * J 2 κ - 4 * J 4 κ) / κ := by
    have h := ibp_b 2 κ
    norm_num at h
    rw [eq_div_iff hκ0]
    linarith
  have hid : (4 * κ ^ 3 * exp (R / 2) + κ ^ 4 * (exp (R / 2) * (3 * (2 * κ) / (2 * R) / 2))) *
        (J 4 κ / 3 - 3 * J 2 κ / (2 * R)) +
      κ ^ 4 * exp (R / 2) *
        (K 4 κ / 3 -
          (3 * K 2 κ * (2 * R) - 3 * J 2 κ * (2 * (3 * (2 * κ) / (2 * R)))) / (2 * R) ^ 2) =
      κ ^ 3 * exp (R / 2) * J 2 κ *
        (1 - 6 / R - 9 * κ ^ 2 / (4 * R ^ 2) + 9 * κ ^ 2 / (2 * R ^ 3)) := by
    rw [hk2, hk4]
    field_simp
    ring
  rw [hid]
  have hκ2 : κ ^ 2 = (R ^ 2 - 36) / 3 := by rw [hR2]; ring
  have hc2 : 1 - 6 / R - 9 * κ ^ 2 / (4 * R ^ 2) + 9 * κ ^ 2 / (2 * R ^ 3) =
      (R - 6) ^ 3 / (4 * R ^ 3) := by
    rw [hκ2]
    field_simp
    ring
  rw [hc2]
  have hJ2 := J_pos 2 κ
  have h63 : 0 ≤ (R - 6) ^ 3 := pow_nonneg (by linarith) 3
  have hden : 0 < 4 * R ^ 3 := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_pos hκ 3).le (exp_pos _).le) hJ2.le)
    (div_nonneg h63 hden.le)

/-- **V2.** For `κ ≥ 0`: `9 J 2 ≤ 2 √(3κ² + 36) J 4`. -/
theorem nine_J2_le {κ : ℝ} (hκ : 0 ≤ κ) : 9 * J 2 κ ≤ 2 * sqrt (3 * κ ^ 2 + 36) * J 4 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := ibp_b 2 0
    norm_num at h
    have h36 : sqrt (3 * (0 : ℝ) ^ 2 + 36) = 6 := by
      rw [show (3 * (0 : ℝ) ^ 2 + 36) = 6 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h36]
    linarith
  · have hmono : MonotoneOn Psi (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hasDerivAt_Psi x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_Psi x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      exact deriv_Psi_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : Psi 0 = 0 := by simp [Psi]
    rw [hP0] at hle
    have hRpos : 0 < sqrt (3 * κ ^ 2 + 36) := sqrt_pos.mpr (by positivity)
    have hfac : 0 < κ ^ 4 * exp (sqrt (3 * κ ^ 2 + 36) / 2) := by positivity
    have hinner : 0 ≤ J 4 κ / 3 - 3 * J 2 κ / (2 * sqrt (3 * κ ^ 2 + 36)) := by
      unfold Psi at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    have h2 : 3 * J 2 κ / (2 * sqrt (3 * κ ^ 2 + 36)) ≤ J 4 κ / 3 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h2
    linarith

/-- **V3, THE VARIANCE.** For `κ ≥ 0` the longitudinal coordinate of the heat-bath law has variance
at most `1/4`:  `J 2 (J 2 - J 4) - (κ J 4 / 3)² ≤ (J 2)² / 4`. -/
theorem variance_le {κ : ℝ} (hκ : 0 ≤ κ) :
    J 2 κ * (J 2 κ - J 4 κ) - (κ * J 4 κ / 3) ^ 2 ≤ J 2 κ ^ 2 / 4 := by
  have hpos : (0 : ℝ) < 3 * κ ^ 2 + 36 := by positivity
  have hR2 : sqrt (3 * κ ^ 2 + 36) ^ 2 = 3 * κ ^ 2 + 36 := sq_sqrt hpos.le
  have hRpos : 0 < sqrt (3 * κ ^ 2 + 36) := sqrt_pos.mpr hpos
  have h9 := nine_J2_le hκ
  have h4 := four_J4_le κ
  have hJ2 := J_pos 2 κ
  have hJ4 := J_pos 4 κ
  -- `(9 J 2)² ≤ (2 R J 4)²` and `0 ≤ 36 J 4 (3 J 2 - 4 J 4)`
  have hsq : (9 * J 2 κ) ^ 2 ≤ (2 * sqrt (3 * κ ^ 2 + 36) * J 4 κ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h9 2
  have hexp : (2 * sqrt (3 * κ ^ 2 + 36) * J 4 κ) ^ 2 = 4 * (3 * κ ^ 2 + 36) * J 4 κ ^ 2 := by
    rw [mul_pow, mul_pow, hR2]
    ring
  rw [hexp] at hsq
  have hT : 0 ≤ 36 * J 4 κ * (3 * J 2 κ - 4 * J 4 κ) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [hsq, hT]

/-! ## The two bounds of the ratio `J 4 / J 2` (the constants of the one-link law, second order)

With `x = J 4 / J 2` (three times the transverse variance), for `κ ≥ 0`:
    `3 / (2 + √(4 + κ²)) ≤ x ≤ 9 / (6 + √(36 + 6κ²))`.
The left bound is Turán's inequality `I₂² ≥ I₁ I₃` (the longitudinal variance is at most the
transverse one); the right bound is `D ≥ -m²/3`.  Both by a monotone function, as V2. -/

lemma K2_eq (κ : ℝ) : K 2 κ = κ * J 4 κ / 3 := by
  have h := ibp_a 2 κ
  norm_num at h
  linarith

lemma K4_eq {κ : ℝ} (hκ0 : κ ≠ 0) : K 4 κ = (3 * J 2 κ - 4 * J 4 κ) / κ := by
  have h := ibp_b 2 κ
  norm_num at h
  rw [eq_div_iff hκ0]
  linarith

/-- The function whose monotonicity gives Turán's bound. -/
def PsiT (κ : ℝ) : ℝ :=
  exp (sqrt (4 + κ ^ 2)) * ((sqrt (4 + κ ^ 2) - 2) * (sqrt (4 + κ ^ 2) - 2)) *
    ((2 + sqrt (4 + κ ^ 2)) * J 4 κ - 3 * J 2 κ)

theorem hasDerivAt_PsiT (κ : ℝ) :
    HasDerivAt PsiT
      ((exp (sqrt (4 + κ ^ 2)) * (2 * κ / (2 * sqrt (4 + κ ^ 2))) *
            ((sqrt (4 + κ ^ 2) - 2) * (sqrt (4 + κ ^ 2) - 2)) +
          exp (sqrt (4 + κ ^ 2)) *
            (2 * κ / (2 * sqrt (4 + κ ^ 2)) * (sqrt (4 + κ ^ 2) - 2) +
              (sqrt (4 + κ ^ 2) - 2) * (2 * κ / (2 * sqrt (4 + κ ^ 2))))) *
          ((2 + sqrt (4 + κ ^ 2)) * J 4 κ - 3 * J 2 κ) +
        exp (sqrt (4 + κ ^ 2)) * ((sqrt (4 + κ ^ 2) - 2) * (sqrt (4 + κ ^ 2) - 2)) *
          (2 * κ / (2 * sqrt (4 + κ ^ 2)) * J 4 κ + (2 + sqrt (4 + κ ^ 2)) * K 4 κ -
            3 * K 2 κ)) κ := by
  have hpos : (0 : ℝ) < 4 + κ ^ 2 := by positivity
  have h0 : HasDerivAt (fun x : ℝ ↦ 4 + x ^ 2) (2 * κ) κ := by
    have h := (hasDerivAt_pow 2 κ).const_add 4
    simpa using h
  have hT : HasDerivAt (fun x : ℝ ↦ sqrt (4 + x ^ 2)) (2 * κ / (2 * sqrt (4 + κ ^ 2))) κ :=
    h0.sqrt hpos.ne'
  have ha : HasDerivAt (fun x : ℝ ↦ exp (sqrt (4 + x ^ 2)))
      (exp (sqrt (4 + κ ^ 2)) * (2 * κ / (2 * sqrt (4 + κ ^ 2)))) κ := hT.exp
  have hb : HasDerivAt (fun x : ℝ ↦ (sqrt (4 + x ^ 2) - 2) * (sqrt (4 + x ^ 2) - 2))
      (2 * κ / (2 * sqrt (4 + κ ^ 2)) * (sqrt (4 + κ ^ 2) - 2) +
        (sqrt (4 + κ ^ 2) - 2) * (2 * κ / (2 * sqrt (4 + κ ^ 2)))) κ :=
    (hT.sub_const 2).mul (hT.sub_const 2)
  have hc : HasDerivAt (fun x : ℝ ↦ (2 + sqrt (4 + x ^ 2)) * J 4 x - 3 * J 2 x)
      (2 * κ / (2 * sqrt (4 + κ ^ 2)) * J 4 κ + (2 + sqrt (4 + κ ^ 2)) * K 4 κ -
        3 * K 2 κ) κ :=
    ((hT.const_add 2).mul (hasDerivAt_J 4 κ)).sub ((hasDerivAt_J 2 κ).const_mul 3)
  exact (ha.mul hb).mul hc

/-- For `κ > 0` the derivative of `PsiT` is `e^T (T - 2)² κ J 4 / T ≥ 0`, `T = √(4 + κ²)`. -/
theorem deriv_PsiT_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv PsiT κ := by
  rw [(hasDerivAt_PsiT κ).deriv]
  set T : ℝ := sqrt (4 + κ ^ 2) with hTdef
  have hpos : (0 : ℝ) < 4 + κ ^ 2 := by positivity
  have hT2 : T ^ 2 = 4 + κ ^ 2 := sq_sqrt hpos.le
  have hTpos : 0 < T := sqrt_pos.mpr hpos
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hT0 : T ≠ 0 := hTpos.ne'
  have hid : (exp T * (2 * κ / (2 * T)) * ((T - 2) * (T - 2)) +
          exp T * (2 * κ / (2 * T) * (T - 2) + (T - 2) * (2 * κ / (2 * T)))) *
          ((2 + T) * J 4 κ - 3 * J 2 κ) +
        exp T * ((T - 2) * (T - 2)) *
          (2 * κ / (2 * T) * J 4 κ + (2 + T) * K 4 κ - 3 * K 2 κ) =
      exp T * (T - 2) *
        (κ * ((2 + T) * J 4 κ - 3 * J 2 κ) + (T - 2) * (κ / T) * J 4 κ +
          (T ^ 2 - 4) * (3 * J 2 κ - 4 * J 4 κ) / κ - (T - 2) * κ * J 4 κ) := by
    rw [K2_eq, K4_eq hκ0]
    field_simp
    ring
  rw [hid]
  have hT24 : T ^ 2 - 4 = κ ^ 2 := by rw [hT2]; ring
  rw [hT24]
  have hid2 : κ * ((2 + T) * J 4 κ - 3 * J 2 κ) + (T - 2) * (κ / T) * J 4 κ +
        κ ^ 2 * (3 * J 2 κ - 4 * J 4 κ) / κ - (T - 2) * κ * J 4 κ =
      (T - 2) * κ * J 4 κ / T := by
    field_simp
    ring
  rw [hid2]
  have hT2le : 2 ≤ T := by
    by_contra hcon
    have hlt : T < 2 := not_le.mp hcon
    have hprod : 0 < (2 - T) * (2 + T) := mul_pos (by linarith) (by linarith)
    nlinarith [hprod, hT2, sq_nonneg κ]
  have hJ4 := J_pos 4 κ
  have hT2' : 0 ≤ T - 2 := by linarith
  exact mul_nonneg (mul_nonneg (exp_pos _).le hT2')
    (div_nonneg (mul_nonneg (mul_nonneg hT2' hκ.le) hJ4.le) hTpos.le)

/-- **V4, TURÁN'S BOUND.** For `κ ≥ 0`: `3 J 2 ≤ (2 + √(4 + κ²)) J 4`. -/
theorem three_J2_le {κ : ℝ} (hκ : 0 ≤ κ) : 3 * J 2 κ ≤ (2 + sqrt (4 + κ ^ 2)) * J 4 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := ibp_b 2 0
    norm_num at h
    have h4 : sqrt (4 + (0 : ℝ) ^ 2) = 2 := by
      rw [show (4 + (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h4]
    linarith
  · have hmono : MonotoneOn PsiT (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hasDerivAt_PsiT x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_PsiT x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      exact deriv_PsiT_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have h4 : sqrt (4 + (0 : ℝ) ^ 2) = 2 := by
      rw [show (4 + (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    have hP0 : PsiT 0 = 0 := by
      unfold PsiT
      rw [h4]
      ring
    rw [hP0] at hle
    have hp4 : (0 : ℝ) < 4 + κ ^ 2 := by positivity
    have hT2 : sqrt (4 + κ ^ 2) ^ 2 = 4 + κ ^ 2 := sq_sqrt hp4.le
    have hTpos : 0 < sqrt (4 + κ ^ 2) := sqrt_pos.mpr hp4
    have hTgt : 2 < sqrt (4 + κ ^ 2) := by
      by_contra hcon
      have hle2 : sqrt (4 + κ ^ 2) ≤ 2 := not_lt.mp hcon
      have hprod : 0 ≤ (2 - sqrt (4 + κ ^ 2)) * (2 + sqrt (4 + κ ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hprod, hT2, pow_pos hpos 2]
    have hfac : 0 < exp (sqrt (4 + κ ^ 2)) *
        ((sqrt (4 + κ ^ 2) - 2) * (sqrt (4 + κ ^ 2) - 2)) :=
      mul_pos (exp_pos _) (mul_pos (by linarith) (by linarith))
    have hinner : 0 ≤ (2 + sqrt (4 + κ ^ 2)) * J 4 κ - 3 * J 2 κ := by
      unfold PsiT at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    linarith

/-- The function whose monotonicity gives the upper bound of the ratio. -/
def PsiU (κ : ℝ) : ℝ :=
  exp (sqrt (36 + 6 * κ ^ 2) / 3) *
      ((sqrt (36 + 6 * κ ^ 2) - 6) * (sqrt (36 + 6 * κ ^ 2) - 6)) *
    (9 * J 2 κ - (6 + sqrt (36 + 6 * κ ^ 2)) * J 4 κ)

theorem hasDerivAt_PsiU (κ : ℝ) :
    HasDerivAt PsiU
      ((exp (sqrt (36 + 6 * κ ^ 2) / 3) * (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)) / 3) *
            ((sqrt (36 + 6 * κ ^ 2) - 6) * (sqrt (36 + 6 * κ ^ 2) - 6)) +
          exp (sqrt (36 + 6 * κ ^ 2) / 3) *
            (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)) * (sqrt (36 + 6 * κ ^ 2) - 6) +
              (sqrt (36 + 6 * κ ^ 2) - 6) * (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2))))) *
          (9 * J 2 κ - (6 + sqrt (36 + 6 * κ ^ 2)) * J 4 κ) +
        exp (sqrt (36 + 6 * κ ^ 2) / 3) *
            ((sqrt (36 + 6 * κ ^ 2) - 6) * (sqrt (36 + 6 * κ ^ 2) - 6)) *
          (9 * K 2 κ - (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)) * J 4 κ +
            (6 + sqrt (36 + 6 * κ ^ 2)) * K 4 κ))) κ := by
  have hpos : (0 : ℝ) < 36 + 6 * κ ^ 2 := by positivity
  have h0 : HasDerivAt (fun x : ℝ ↦ 36 + 6 * x ^ 2) (6 * (2 * κ)) κ := by
    have h := ((hasDerivAt_pow 2 κ).const_mul 6).const_add 36
    simpa using h
  have hS : HasDerivAt (fun x : ℝ ↦ sqrt (36 + 6 * x ^ 2))
      (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2))) κ := h0.sqrt hpos.ne'
  have ha : HasDerivAt (fun x : ℝ ↦ exp (sqrt (36 + 6 * x ^ 2) / 3))
      (exp (sqrt (36 + 6 * κ ^ 2) / 3) * (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)) / 3)) κ :=
    (hS.div_const 3).exp
  have hb : HasDerivAt
      (fun x : ℝ ↦ (sqrt (36 + 6 * x ^ 2) - 6) * (sqrt (36 + 6 * x ^ 2) - 6))
      (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)) * (sqrt (36 + 6 * κ ^ 2) - 6) +
        (sqrt (36 + 6 * κ ^ 2) - 6) * (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)))) κ :=
    (hS.sub_const 6).mul (hS.sub_const 6)
  have hc : HasDerivAt (fun x : ℝ ↦ 9 * J 2 x - (6 + sqrt (36 + 6 * x ^ 2)) * J 4 x)
      (9 * K 2 κ - (6 * (2 * κ) / (2 * sqrt (36 + 6 * κ ^ 2)) * J 4 κ +
        (6 + sqrt (36 + 6 * κ ^ 2)) * K 4 κ)) κ :=
    ((hasDerivAt_J 2 κ).const_mul 9).sub ((hS.const_add 6).mul (hasDerivAt_J 4 κ))
  exact (ha.mul hb).mul hc

/-- For `κ > 0` the derivative of `PsiU` is `e^{S/3} (S - 6)³ κ J 4 / S ≥ 0`,
`S = √(36 + 6κ²)`. -/
theorem deriv_PsiU_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv PsiU κ := by
  rw [(hasDerivAt_PsiU κ).deriv]
  set S : ℝ := sqrt (36 + 6 * κ ^ 2) with hSdef
  have hpos : (0 : ℝ) < 36 + 6 * κ ^ 2 := by positivity
  have hS2 : S ^ 2 = 36 + 6 * κ ^ 2 := sq_sqrt hpos.le
  have hSpos : 0 < S := sqrt_pos.mpr hpos
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hS0 : S ≠ 0 := hSpos.ne'
  have hid : (exp (S / 3) * (6 * (2 * κ) / (2 * S) / 3) * ((S - 6) * (S - 6)) +
          exp (S / 3) * (6 * (2 * κ) / (2 * S) * (S - 6) + (S - 6) * (6 * (2 * κ) / (2 * S)))) *
          (9 * J 2 κ - (6 + S) * J 4 κ) +
        exp (S / 3) * ((S - 6) * (S - 6)) *
          (9 * K 2 κ - (6 * (2 * κ) / (2 * S) * J 4 κ + (6 + S) * K 4 κ)) =
      exp (S / 3) * (S - 6) *
        (2 * κ * (9 * J 2 κ - (6 + S) * J 4 κ) + (S - 6) * (3 * κ - 6 * κ / S) * J 4 κ -
          (S ^ 2 - 36) * (3 * J 2 κ - 4 * J 4 κ) / κ) := by
    rw [K2_eq, K4_eq hκ0]
    field_simp
    ring
  rw [hid]
  have hS36 : S ^ 2 - 36 = 6 * κ ^ 2 := by rw [hS2]; ring
  rw [hS36]
  have hid2 : 2 * κ * (9 * J 2 κ - (6 + S) * J 4 κ) + (S - 6) * (3 * κ - 6 * κ / S) * J 4 κ -
        6 * κ ^ 2 * (3 * J 2 κ - 4 * J 4 κ) / κ =
      κ * J 4 κ * ((S - 6) * (S - 6)) / S := by
    field_simp
    ring
  rw [hid2]
  have hS6 : 6 ≤ S := by
    by_contra hcon
    have hlt : S < 6 := not_le.mp hcon
    have hprod : 0 < (6 - S) * (6 + S) := mul_pos (by linarith) (by linarith)
    nlinarith [hprod, hS2, sq_nonneg κ]
  have hJ4 := J_pos 4 κ
  have hS6' : 0 ≤ S - 6 := by linarith
  exact mul_nonneg (mul_nonneg (exp_pos _).le hS6')
    (div_nonneg (mul_nonneg (mul_nonneg hκ.le hJ4.le) (mul_nonneg hS6' hS6')) hSpos.le)

/-- **V5, THE UPPER BOUND OF THE RATIO.** For `κ ≥ 0`: `(6 + √(36 + 6κ²)) J 4 ≤ 9 J 2`. -/
theorem J4_le_upper {κ : ℝ} (hκ : 0 ≤ κ) :
    (6 + sqrt (36 + 6 * κ ^ 2)) * J 4 κ ≤ 9 * J 2 κ := by
  have h36 : sqrt (36 + 6 * (0 : ℝ) ^ 2) = 6 := by
    rw [show (36 + 6 * (0 : ℝ) ^ 2) = 6 ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := ibp_b 2 0
    norm_num at h
    rw [h36]
    linarith
  · have hmono : MonotoneOn PsiU (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hasDerivAt_PsiU x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_PsiU x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      exact deriv_PsiU_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : PsiU 0 = 0 := by
      unfold PsiU
      rw [h36]
      ring
    rw [hP0] at hle
    have hp36 : (0 : ℝ) < 36 + 6 * κ ^ 2 := by positivity
    have hS2 : sqrt (36 + 6 * κ ^ 2) ^ 2 = 36 + 6 * κ ^ 2 := sq_sqrt hp36.le
    have hSpos : 0 < sqrt (36 + 6 * κ ^ 2) := sqrt_pos.mpr hp36
    have hSgt : 6 < sqrt (36 + 6 * κ ^ 2) := by
      by_contra hcon
      have hle6 : sqrt (36 + 6 * κ ^ 2) ≤ 6 := not_lt.mp hcon
      have hprod : 0 ≤ (6 - sqrt (36 + 6 * κ ^ 2)) * (6 + sqrt (36 + 6 * κ ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hprod, hS2, pow_pos hpos 2]
    have hfac : 0 < exp (sqrt (36 + 6 * κ ^ 2) / 3) *
        ((sqrt (36 + 6 * κ ^ 2) - 6) * (sqrt (36 + 6 * κ ^ 2) - 6)) :=
      mul_pos (exp_pos _) (mul_pos (by linarith) (by linarith))
    have hinner : 0 ≤ 9 * J 2 κ - (6 + sqrt (36 + 6 * κ ^ 2)) * J 4 κ := by
      unfold PsiU at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    linarith

/-- **V6, `D ≤ 0`.** For `κ ≥ 0` the longitudinal variance is at most the transverse one:
`J 2 (J 2 - J 4) - (κ J 4 / 3)² ≤ J 2 · J 4 / 3`. -/
theorem long_var_le_trans {κ : ℝ} (hκ : 0 ≤ κ) :
    J 2 κ * (J 2 κ - J 4 κ) - (κ * J 4 κ / 3) ^ 2 ≤ J 2 κ * J 4 κ / 3 := by
  have hpos : (0 : ℝ) < 4 + κ ^ 2 := by positivity
  have hT2 : sqrt (4 + κ ^ 2) ^ 2 = 4 + κ ^ 2 := sq_sqrt hpos.le
  have h3 := three_J2_le hκ
  have h4 := four_J4_le κ
  have hJ4 := J_pos 4 κ
  -- `0 ≤ 3 J 2 - 2 J 4 ≤ T J 4`, squared
  have ha : 0 ≤ 3 * J 2 κ - 2 * J 4 κ := by linarith
  have hb : 3 * J 2 κ - 2 * J 4 κ ≤ sqrt (4 + κ ^ 2) * J 4 κ := by linarith
  have hsq : (3 * J 2 κ - 2 * J 4 κ) ^ 2 ≤ (sqrt (4 + κ ^ 2) * J 4 κ) ^ 2 :=
    pow_le_pow_left₀ ha hb 2
  have hexp : (sqrt (4 + κ ^ 2) * J 4 κ) ^ 2 = (4 + κ ^ 2) * J 4 κ ^ 2 := by
    rw [mul_pow, hT2]
  rw [hexp] at hsq
  nlinarith [hsq]

/-- **V7, `D ≥ -m²/3`.** For `κ ≥ 0`:
`J 2 · J 4 / 3 - (κ J 4 / 3)² / 3 ≤ J 2 (J 2 - J 4) - (κ J 4 / 3)²`. -/
theorem long_var_ge {κ : ℝ} (hκ : 0 ≤ κ) :
    J 2 κ * J 4 κ / 3 - (κ * J 4 κ / 3) ^ 2 / 3 ≤
      J 2 κ * (J 2 κ - J 4 κ) - (κ * J 4 κ / 3) ^ 2 := by
  have hpos : (0 : ℝ) < 36 + 6 * κ ^ 2 := by positivity
  have hS2 : sqrt (36 + 6 * κ ^ 2) ^ 2 = 36 + 6 * κ ^ 2 := sq_sqrt hpos.le
  have hSpos : 0 < sqrt (36 + 6 * κ ^ 2) := sqrt_pos.mpr hpos
  have h5 := J4_le_upper hκ
  have hJ4 := J_pos 4 κ
  -- `0 ≤ S J 4 ≤ 9 J 2 - 6 J 4`, squared
  have ha : 0 ≤ sqrt (36 + 6 * κ ^ 2) * J 4 κ := mul_nonneg hSpos.le hJ4.le
  have hb : sqrt (36 + 6 * κ ^ 2) * J 4 κ ≤ 9 * J 2 κ - 6 * J 4 κ := by linarith
  have hsq : (sqrt (36 + 6 * κ ^ 2) * J 4 κ) ^ 2 ≤ (9 * J 2 κ - 6 * J 4 κ) ^ 2 :=
    pow_le_pow_left₀ ha hb 2
  have hexp : (sqrt (36 + 6 * κ ^ 2) * J 4 κ) ^ 2 = (36 + 6 * κ ^ 2) * J 4 κ ^ 2 := by
    rw [mul_pow, hS2]
  rw [hexp] at hsq
  nlinarith [hsq]

end

end Exo2VMF
