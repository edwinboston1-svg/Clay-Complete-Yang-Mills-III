/-
  Aperanton/MellinContinuation.lean -- THE CONTINUATION OF THE VECTOR OF A WORD IN EVERY GAP AT
  ONCE, TO THE PRODUCT OF RIGHT HALF-PLANES, WITH ITS BOUND.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 50
  (staked alone, `b6140a026a`, before any line of this file), row G7 of 50.6.  It is step 4 of the
  node W1 of the wall W0 staked there; rows G1 to G6 are in `MellinKernel`, `MellinDoubling` and
  `MellinInversion`.  No datum, no family of a field theory and no lattice in this file.

  `halfN r = {ζ : Fin r → ℂ | Re ζ_j > 0 for every j}`.
  `WordSystem.contG r a ζ = ∫ invKerN r p ζ • Phi r a p dp`, the continuation.
  `contK c β r o`, the constant of its bound, a function of `(c, β, r, o)`.

  What is proved.
   `norm_fderiv_le_of_bound`: Cauchy's estimate for the derivative of a function on a complex
      normed space: `‖fderiv f x‖ ≤ M / R` if `f` is differentiable and bounded by `M` on the
      closed ball of radius `R`.
   `differentiableOn_integral_pi`: an integral `∫ F x a dμ(a)` is differentiable over `ℂ` in
      `x ∈ U ⊆ ℂ^r`, `U` open, if each `F · a` is and `F` is dominated, near every point of `U`, by
      an integrable function.  The derivative is bounded by Cauchy's estimate; its measurability
      in `a` is that of the difference quotients along the coordinate directions
      (`aestronglyMeasurable_fderiv_pi`, `clm_pi_eq_sum`).
   G7  `WordSystem.continuation`: under the laws, the identity of the adjoint, the symmetry and
       the growth, `contG r a` is differentiable over `ℂ` on `halfN r`, with values in `K`
       (`differentiableOn_contG`), and
       `‖contG r a ζ‖ ≤ contK c β r o · ∏ ν (a j) · ∏_j |ζ_j|⁻¹ (|ζ_j| / Re ζ_j)^{β·o·r + 2}`
       (`norm_contG_le`); under the density of the span of the vectors `vec P` it is
       `e^{-Σ t_j} vec (wg r a t)` at the real points (`contG_ofReal`, which is G6).
   `WordSystem.timeGap`: for every vector `u`, the scalar function
       `ζ ↦ e^{Σ ζ_j} ⟪u, contG r a ζ⟫` is differentiable over `ℂ` on `halfN r`, is
       `⟪u, vec (wg r a t)⟫` at the real points, and is at most
       `‖u‖ · contK · ∏ ν (a j) · ∏_j e^{Re ζ_j} |ζ_j|⁻¹ (|ζ_j| / Re ζ_j)^{β·o·r + 2}`: the
       statement W1 for a system of words.

  Classical (differentiation under the integral; Cauchy's estimate).  `W = 0`; the claim is the
  build.  NOT proved here: the known answer and the live sides (G8, G9, G1′), any statement about
  a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinInversion

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## Cauchy's estimate for a derivative on a complex normed space -/

/-- The line `w ↦ x + w • h` has derivative `h`. -/
lemma hasDerivAt_line {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (x h : H) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ x + w • h) h z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w • h) ((1 : ℂ) • h) z := (hasDerivAt_id z).smul_const h
  rw [one_smul] at h1
  exact h1.const_add x

/-- **CAUCHY'S ESTIMATE** for the derivative of a function on a complex normed space. -/
lemma norm_fderiv_le_of_bound {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : H → E} {x : H} {R M : ℝ} (hR : 0 < R)
    (hf : ∀ y ∈ Metric.closedBall x R, DifferentiableAt ℂ f y)
    (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / R := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hR.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hR.le) fun h ↦ ?_
  by_cases hh : h = 0
  · rw [hh, map_zero, norm_zero, norm_zero, mul_zero]
  have hh0 : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hρ : 0 < R / ‖h‖ := div_pos hR hh0
  have hmem : ∀ z : ℂ, ‖z‖ ≤ R / ‖h‖ → x + z • h ∈ Metric.closedBall x R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖z‖ * ‖h‖ ≤ R / ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_right hz hh0.le
      _ = R := div_mul_cancel₀ R hh0.ne'
  have hgd : ∀ z : ℂ, ‖z‖ ≤ R / ‖h‖ →
      HasDerivAt (fun w : ℂ ↦ f (x + w • h)) (fderiv ℂ f (x + z • h) h) z := by
    intro z hz
    exact HasFDerivAt.comp_hasDerivAt z (hf _ (hmem z hz)).hasFDerivAt (hasDerivAt_line x h z)
  have hdc : DiffContOnCl ℂ (fun w : ℂ ↦ f (x + w • h)) (Metric.ball 0 (R / ‖h‖)) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_ball (0 : ℂ) hρ.ne', Metric.mem_closedBall, dist_zero_right] at hz
    exact (hgd z hz).differentiableAt.differentiableWithinAt
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (R / ‖h‖), ‖f (x + z • h)‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hM _ (hmem z hz.le)
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc hC
  have h0 : ‖(0 : ℂ)‖ ≤ R / ‖h‖ := by
    rw [norm_zero]
    exact hρ.le
  have h3 := hgd 0 h0
  rw [zero_smul, add_zero] at h3
  rw [h3.deriv] at h1
  calc ‖fderiv ℂ f x h‖ ≤ M / (R / ‖h‖) := h1
    _ = M / R * ‖h‖ := by
        rw [div_div_eq_mul_div]
        ring

/-! ## The derivative of a family on `ℂ^r` is measurable in the parameter -/

/-- A continuous linear map on `ℂ^r` is the sum of its values on the coordinate vectors. -/
lemma clm_pi_eq_sum {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : (Fin r → ℂ) →L[ℂ] E) :
    L = ∑ k : Fin r, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) k).smulRight
      (L (Pi.single k (1 : ℂ))) := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hs : ∀ k : Fin r, (Pi.single k (1 : ℂ) : Fin r → ℂ) = fun j ↦ if k = j then 1 else 0 := by
    intro k
    funext j
    simp [Pi.single_apply, eq_comm]
  have h0 := LinearMap.pi_apply_eq_sum_univ (L : (Fin r → ℂ) →ₗ[ℂ] E) h
  rw [sum_apply]
  have h1 : ∀ k : Fin r,
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) k).smulRight
        (L (Pi.single k (1 : ℂ)))) h = h k • L (fun j ↦ if k = j then 1 else 0) := by
    intro k
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, hs k]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k]
  exact h0

/-- The derivative at a point of a family of functions on `ℂ^r` is measurable in the
parameter, being a limit of difference quotients along the coordinate directions. -/
lemma aestronglyMeasurable_fderiv_pi {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : (Fin r → ℂ) → α → E} {x₀ : Fin r → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ x ∈ Metric.closedBall x₀ ε, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ a, DifferentiableAt ℂ (fun x ↦ F x a) x₀) :
    AEStronglyMeasurable (fun a ↦ fderiv ℂ (fun y ↦ F y a) x₀) μ := by
  -- the steps of the difference quotients
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t = fun n : ℕ ↦ ((ε / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hpos : ∀ n : ℕ, 0 < ε / ((n + 2 : ℕ) : ℝ) := fun n ↦ div_pos hε (by positivity)
  have ht0 : ∀ n, t n ≠ 0 := by
    intro n
    rw [ht]
    exact Complex.ofReal_ne_zero.mpr (hpos n).ne'
  have htn : ∀ n, ‖t n‖ ≤ ε := by
    intro n
    rw [ht]
    show ‖((ε / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ ε
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos n)]
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    exact div_le_self hε.le h1
  have htl : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ht0 n⟩
    have h1 : Tendsto (fun n : ℕ ↦ ε / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ε).comp (tendsto_add_atTop_nat 2)
    have h2 : Tendsto (fun n : ℕ ↦ ((ε / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    rw [ht]
    exact h2
  have hD : ∀ k : Fin r, AEStronglyMeasurable
      (fun a ↦ fderiv ℂ (fun y ↦ F y a) x₀ (Pi.single k (1 : ℂ))) μ := by
    intro k
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (a : α) ↦
        (t n)⁻¹ • (F (x₀ + t n • Pi.single k (1 : ℂ)) a - F x₀ a)) ?_ ?_
    · intro n
      have hmem : x₀ + t n • Pi.single k (1 : ℂ) ∈ Metric.closedBall x₀ ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
          norm_one, mul_one]
        exact htn n
      exact ((hmeas _ hmem).sub (hmeas x₀ (Metric.mem_closedBall_self hε.le))).const_smul _
    · refine Eventually.of_forall fun a ↦ ?_
      have h0 : HasFDerivAt (fun y ↦ F y a) (fderiv ℂ (fun y ↦ F y a) x₀)
          (x₀ + (0 : ℂ) • Pi.single k (1 : ℂ)) := by
        rw [zero_smul, add_zero]
        exact (hdiff a).hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℂ) h0
        (hasDerivAt_line x₀ (Pi.single k (1 : ℂ)) 0)
      have hg : HasDerivAt (fun w : ℂ ↦ F (x₀ + w • Pi.single k (1 : ℂ)) a)
          (fderiv ℂ (fun y ↦ F y a) x₀ (Pi.single k (1 : ℂ))) 0 := hcomp
      have hs := hg.tendsto_slope_zero.comp htl
      refine hs.congr fun n ↦ ?_
      show (t n)⁻¹ • (F (x₀ + (0 + t n) • Pi.single k (1 : ℂ)) a -
          F (x₀ + (0 : ℂ) • Pi.single k (1 : ℂ)) a) =
        (t n)⁻¹ • (F (x₀ + t n • Pi.single k (1 : ℂ)) a - F x₀ a)
      rw [zero_add, zero_smul, add_zero]
  have hsum : (fun a ↦ fderiv ℂ (fun y ↦ F y a) x₀) =
      fun a ↦ ∑ k : Fin r,
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) k).smulRight
          (fderiv ℂ (fun y ↦ F y a) x₀ (Pi.single k (1 : ℂ))) :=
    funext fun a ↦ clm_pi_eq_sum _
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  have hc : Continuous fun f : E ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) k).smulRight f :=
    (ContinuousLinearMap.smulRightL ℂ (Fin r → ℂ) E
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) k)).continuous
  exact hc.comp_aestronglyMeasurable (hD k)

/-! ## Differentiation of an integral in a parameter of `ℂ^r` -/

/-- **AN INTEGRAL IS DIFFERENTIABLE OVER `ℂ` IN A PARAMETER OF `ℂ^r`** if the integrand is, and
is dominated near every point by an integrable function. -/
theorem differentiableOn_integral_pi {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set (Fin r → ℂ)} (hU : IsOpen U) {F : (Fin r → ℂ) → α → E}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ a, DifferentiableOn ℂ (fun x ↦ F x a) U)
    (hbound : ∀ x₀ ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall x₀ ε ⊆ U ∧
      ∃ bound : α → ℝ, Integrable bound μ ∧
        ∀ x ∈ Metric.closedBall x₀ ε, ∀ a, ‖F x a‖ ≤ bound a) :
    DifferentiableOn ℂ (fun x ↦ ∫ a, F x a ∂μ) U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hsub, bound, hbint, hb⟩ := hbound x₀ hx₀
  have hε2 : 0 < ε / 2 := half_pos hε
  have hball : Metric.ball x₀ (ε / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hε2
  have htri : ∀ x ∈ Metric.ball x₀ (ε / 2), ∀ y ∈ Metric.closedBall x (ε / 2),
      y ∈ Metric.closedBall x₀ ε := by
    intro x hx y hy
    rw [Metric.mem_closedBall] at hy ⊢
    rw [Metric.mem_ball] at hx
    linarith [dist_triangle y x x₀]
  have hdat : ∀ a, ∀ y ∈ Metric.closedBall x₀ ε, DifferentiableAt ℂ (fun z ↦ F z a) y :=
    fun a y hy ↦ (hdiff a).differentiableAt (hU.mem_nhds (hsub hy))
  have hF' : AEStronglyMeasurable (fun a ↦ fderiv ℂ (fun y ↦ F y a) x₀) μ :=
    aestronglyMeasurable_fderiv_pi hε (fun x hx ↦ hmeas x (hsub hx))
      (fun a ↦ hdat a x₀ (Metric.mem_closedBall_self hε.le))
  have hint : Integrable (F x₀) μ :=
    hbint.mono' (hmeas x₀ hx₀)
      (Eventually.of_forall fun a ↦ hb x₀ (Metric.mem_closedBall_self hε.le) a)
  have hmeas' : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ := by
    filter_upwards [hU.mem_nhds hx₀] with x hx using hmeas x hx
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := F)
    (F' := fun x a ↦ fderiv ℂ (fun y ↦ F y a) x) (x₀ := x₀)
    (bound := fun a ↦ bound a / (ε / 2)) hball hmeas' hint hF'
    (Eventually.of_forall fun a x hx ↦
      norm_fderiv_le_of_bound hε2 (fun y hy ↦ hdat a y (htri x hx y hy))
        (fun y hy ↦ hb y (htri x hx y hy) a))
    (hbint.div_const _)
    (Eventually.of_forall fun a x hx ↦
      (hdat a x (htri x hx x (Metric.mem_closedBall_self hε2.le))).hasFDerivAt)
  exact h.differentiableAt.differentiableWithinAt

/-! ## The product of right half-planes, and the kernel on it -/

/-- The product of right half-planes. -/
def halfN (r : ℕ) : Set (Fin r → ℂ) := {ζ | ∀ j, 0 < (ζ j).re}

lemma isOpen_halfN (r : ℕ) : IsOpen (halfN r) := by
  have h : halfN r = ⋂ j : Fin r, {ζ : Fin r → ℂ | 0 < (ζ j).re} := by
    ext ζ
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))

/-- Finitely many positive numbers have a positive lower bound. -/
lemma exists_pos_le_of_forall_pos :
    ∀ (r : ℕ) (x : Fin r → ℝ), (∀ j, 0 < x j) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, ρ ≤ x j
  | 0, _, _ => ⟨1, one_pos, fun j ↦ j.elim0⟩
  | r + 1, x, hx => by
    obtain ⟨ρ, hρ, h⟩ := exists_pos_le_of_forall_pos r (fun j ↦ x j.succ) (fun j ↦ hx j.succ)
    refine ⟨min ρ (x 0), lt_min hρ (hx 0), fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i)

/-- The weight falls as the rate grows. -/
lemma expWt_anti {δ δ' : ℝ} (h : δ ≤ δ') (k : ℕ) (p : ℝ) : expWt δ' k p ≤ expWt δ k p := by
  unfold expWt
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact neg_le_neg (mul_le_mul_of_nonneg_right h (abs_nonneg p))

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h2 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have h3 := Real.exp_one_lt_d9
    norm_num at h3 ⊢
    linarith
  rw [← h1] at h2
  exact (abs_le_of_sq_le_sq' h2 (by norm_num)).2

/-- The integral of the weight, for a rate at most 1. -/
lemma integral_expWt_le' {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    ∫ p : ℝ, expWt δ k p ≤ (k.factorial : ℝ) * 2 ^ (k + 3) * (1 / δ) ^ (k + 1) := by
  refine (integral_expWt_le hδ k).trans ?_
  have he : Real.exp (δ / 2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  have h1 : (2 / δ) ^ k = 2 ^ k * (1 / δ) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have h2 : 2 / (δ / 2) = 4 * (1 / δ) := by
    rw [div_div_eq_mul_div]
    ring
  rw [h1, h2]
  have hd : 0 ≤ 1 / δ := by positivity
  calc (k.factorial : ℝ) * (2 ^ k * (1 / δ) ^ k) * Real.exp (δ / 2) * (4 * (1 / δ))
      ≤ (k.factorial : ℝ) * (2 ^ k * (1 / δ) ^ k) * 2 * (4 * (1 / δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
          (by positivity)
    _ = (k.factorial : ℝ) * 2 ^ (k + 3) * (1 / δ) ^ (k + 1) := by ring

/-- The inverse kernel in every gap is differentiable on the product of half-planes. -/
lemma differentiableAt_invKerN {r : ℕ} (p : Fin r → ℝ) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    DifferentiableAt ℂ (fun ζ : Fin r → ℂ ↦ invKerN r p ζ) ζ := by
  have hd : ∀ j : Fin r, DifferentiableAt ℂ (fun ζ : Fin r → ℂ ↦ invKer (p j) (ζ j)) ζ := by
    intro j
    have h0 : ζ j ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hζ j))
    have h1 : DifferentiableAt ℂ
        (fun ζ : Fin r → ℂ ↦ ζ j ^ (-1 - (p j : ℂ) * Complex.I)) ζ :=
      (differentiableAt_apply (𝕜 := ℂ) j ζ).cpow (differentiableAt_const _) h0
    exact h1.const_mul ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * gam (p j))
  exact (HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun (j : Fin r) (ζ : Fin r → ℂ) ↦ invKer (p j) (ζ j))
    (g' := fun j ↦ fderiv ℂ (fun ζ : Fin r → ℂ ↦ invKer (p j) (ζ j)) ζ)
    fun j _ ↦ (hd j).hasFDerivAt).differentiableAt

lemma mellinBd_mul (c : ℝ) (β r : ℕ) (νp : ℝ) (o : ℕ) (s : ℝ) :
    mellinBd c β r νp o s = mellinBd c β r 1 o s * νp := by
  unfold mellinBd
  ring

lemma mellinBd_nonneg {c : ℝ} (hc : 0 ≤ c) (β r : ℕ) {νp : ℝ} (hν : 0 ≤ νp) (o : ℕ) :
    0 ≤ mellinBd c β r νp o 0 := by
  unfold mellinBd
  positivity

/-- The constant of the bound of the continuation. -/
def contK (c : ℝ) (β r o : ℕ) : ℝ :=
  mellinBd c β r 1 o 0 *
    ((((1 + β * o * r).factorial : ℕ) : ℝ) * 2 ^ (1 + β * o * r + 3)) ^ r

/-- The inner product with a fixed vector, as a continuous linear map. -/
def innerCLM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (u : K) : K →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ inner ℂ u v
      map_add' := inner_add_right u
      map_smul' := fun c v ↦ inner_smul_right u v c }
    ‖u‖ (fun v ↦ norm_inner_le_norm u v)

lemma innerCLM_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (u v : K) :
    innerCLM u v = inner ℂ u v := rfl

end

end Aperanton.MellinGap

namespace Aperanton.MellinGap

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

namespace WordSystem

/-- **THE CONTINUATION** of the vector of a word in every gap at once. -/
def contG (S : WordSystem K Gen ι) (r : ℕ) (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) : K :=
  ∫ p : Fin r → ℝ, invKerN r p ζ • S.Phi r a p

/-- The continuation is differentiable over `ℂ` on the product of right half-planes. -/
theorem differentiableOn_contG (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) :
    DifferentiableOn ℂ (fun ζ : Fin r → ℂ ↦ S.contG r a ζ) (halfN r) := by
  refine differentiableOn_integral_pi (isOpen_halfN r)
    (F := fun (ζ : Fin r → ℂ) (p : Fin r → ℝ) ↦ invKerN r p ζ • S.Phi r a p) ?_ ?_ ?_
  · intro ζ hζ
    exact (S.integrable_invKerN_smul_phi hL hA hsym hG r a hζ).aestronglyMeasurable
  · intro p ζ hζ
    exact ((differentiableAt_invKerN p hζ).smul_const _).differentiableWithinAt
  · intro ζ₀ hζ₀
    obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_of_forall_pos r (fun j ↦ (ζ₀ j).re) hζ₀
    have hρ2 : 0 < ρ / 2 := half_pos hρ
    obtain ⟨Rm, hRm⟩ : ∃ Rm : ℝ, Rm = ‖ζ₀‖ + ρ / 2 := ⟨_, rfl⟩
    have hRm0 : 0 < Rm := by
      rw [hRm]
      positivity
    have hre : ∀ ζ ∈ Metric.closedBall ζ₀ (ρ / 2), ∀ j, ρ / 2 ≤ (ζ j).re := by
      intro ζ hζ j
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      have h1 : ‖(ζ - ζ₀) j‖ ≤ ‖ζ - ζ₀‖ := norm_le_pi_norm (ζ - ζ₀) j
      have h2 : |((ζ - ζ₀) j).re| ≤ ‖(ζ - ζ₀) j‖ := Complex.abs_re_le_norm _
      have h3 : ((ζ - ζ₀) j).re = (ζ j).re - (ζ₀ j).re := by
        rw [Pi.sub_apply, Complex.sub_re]
      have h4 := (abs_le.mp (h2.trans (h1.trans hζ))).1
      rw [h3] at h4
      linarith [hρle j]
    have hnorm : ∀ ζ ∈ Metric.closedBall ζ₀ (ρ / 2), ∀ j, ‖ζ j‖ ≤ Rm := by
      intro ζ hζ j
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      have h1 : ‖ζ j‖ ≤ ‖ζ‖ := norm_le_pi_norm ζ j
      have h2 : ‖ζ‖ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := by
        have h5 := norm_add_le ζ₀ (ζ - ζ₀)
        rwa [add_sub_cancel] at h5
      rw [hRm]
      linarith
    have hsub : Metric.closedBall ζ₀ (ρ / 2) ⊆ halfN r := fun ζ hζ j ↦
      lt_of_lt_of_le hρ2 (hre ζ hζ j)
    refine ⟨ρ / 2, hρ2, hsub, ?_⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ρ / 2 / Rm := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]
      positivity
    obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = β * (∑ j, ord (a j)) * r := ⟨_, rfl⟩
    obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) 0 :=
      ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by linarith [hG.one_le]
    have hν : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun j _ ↦ hG.nu_nonneg _
    have hB0 : 0 ≤ B₀ := by
      rw [hB₀]
      exact mellinBd_nonneg hc0 β r hν _
    refine ⟨fun p ↦ B₀ * ∏ j, ((ρ / 2)⁻¹ * expWt δ (1 + κ) (p j)), ?_, ?_⟩
    · exact (Integrable.fintype_prod
        (f := fun (_ : Fin r) (q : ℝ) ↦ (ρ / 2)⁻¹ * expWt δ (1 + κ) q)
        (μ := fun _ ↦ volume) (fun _ ↦ (integrable_expWt hδ0 _).const_mul _)).const_mul _
    · intro ζ hζ p
      have h1 := S.norm_invKerN_smul_phi_le hL hA hsym hG r a p (hsub hζ)
      rw [← hκ, ← hB₀] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB0)
      refine Finset.prod_le_prod₀
        (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (expWt_nonneg _ _ _))
        fun j _ ↦ ?_
      have hrej := hre ζ hζ j
      have hnj := hnorm ζ hζ j
      have hzj : ρ / 2 ≤ ‖ζ j‖ := hrej.trans (Complex.re_le_norm _)
      have hinv : ‖ζ j‖⁻¹ ≤ (ρ / 2)⁻¹ := inv_anti₀ hρ2 hzj
      have hδj : δ ≤ (ζ j).re / ‖ζ j‖ := by
        rw [hδ]
        exact div_le_div₀ (hρ2.le.trans hrej) hrej (lt_of_lt_of_le hρ2 hzj) hnj
      exact mul_le_mul hinv (expWt_anti hδj _ _) (expWt_nonneg _ _ _)
        (inv_nonneg.mpr hρ2.le)

/-- The bound of the continuation. -/
theorem norm_contG_le (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    ‖S.contG r a ζ‖ ≤ contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
      ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = β * (∑ j, ord (a j)) * r := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) 0 :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by linarith [hG.one_le]
  have hν : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun j _ ↦ hG.nu_nonneg _
  have hB0 : 0 ≤ B₀ := by
    rw [hB₀]
    exact mellinBd_nonneg hc0 β r hν _
  have hζ0 : ∀ j, ζ j ≠ 0 := fun j ↦ Complex.ne_zero_of_re_pos (hζ j)
  have hn0 : ∀ j, 0 < ‖ζ j‖ := fun j ↦ norm_pos_iff.mpr (hζ0 j)
  have hδ : ∀ j, 0 < (ζ j).re / ‖ζ j‖ := fun j ↦ div_pos (hζ j) (hn0 j)
  have hδ1 : ∀ j, (ζ j).re / ‖ζ j‖ ≤ 1 := fun j ↦
    (div_le_one (hn0 j)).mpr (Complex.re_le_norm _)
  have hbI : Integrable (fun p : Fin r → ℝ ↦
      B₀ * ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j))) :=
    (Integrable.fintype_prod
      (f := fun (j : Fin r) (q : ℝ) ↦ ‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q)
      (μ := fun _ ↦ volume) (fun j ↦ (integrable_expWt (hδ j) _).const_mul _)).const_mul _
  have h1 : ‖S.contG r a ζ‖ ≤
      ∫ p : Fin r → ℝ, B₀ * ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j)) := by
    show ‖∫ p : Fin r → ℝ, invKerN r p ζ • S.Phi r a p‖ ≤ _
    refine norm_integral_le_of_norm_le hbI (Eventually.of_forall fun p ↦ ?_)
    have h := S.norm_invKerN_smul_phi_le hL hA hsym hG r a p hζ
    rw [← hκ, ← hB₀] at h
    exact h
  have h2 : ∫ p : Fin r → ℝ,
      B₀ * ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j)) =
      B₀ * ∏ j, (‖ζ j‖⁻¹ * ∫ q : ℝ, expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q) := by
    rw [integral_const_mul]
    congr 1
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin r ↦ ℝ)
      (fun (j : Fin r) (q : ℝ) ↦ ‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q)
      (μ := fun _ ↦ volume)
    refine h.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [integral_const_mul]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((1 + κ).factorial : ℝ) * 2 ^ (1 + κ + 3) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  have h3 : ∀ j : Fin r, ‖ζ j‖⁻¹ * ∫ q : ℝ, expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q ≤
      C * (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (κ + 2)) := by
    intro j
    have h := integral_expWt_le' (hδ j) (hδ1 j) (1 + κ)
    rw [one_div_div, ← hC] at h
    have e : 1 + κ + 1 = κ + 2 := by ring
    rw [e] at h
    calc ‖ζ j‖⁻¹ * ∫ q : ℝ, expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q
        ≤ ‖ζ j‖⁻¹ * (C * (‖ζ j‖ / (ζ j).re) ^ (κ + 2)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
      _ = C * (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (κ + 2)) := by ring
  have h5 : ∏ j : Fin r, (C * (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (κ + 2))) =
      C ^ r * ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (κ + 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : ∏ j, (‖ζ j‖⁻¹ * ∫ q : ℝ, expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q) ≤
      C ^ r * ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (κ + 2)) := by
    rw [← h5]
    exact Finset.prod_le_prod₀
      (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (integral_nonneg fun q ↦ expWt_nonneg _ _ _))
      (fun j _ ↦ h3 j)
  have hB₀' : B₀ = mellinBd c β r 1 (∑ j, ord (a j)) 0 * ∏ j, nu (a j) := by
    rw [hB₀]
    exact mellinBd_mul c β r _ _ 0
  calc ‖S.contG r a ζ‖
      ≤ ∫ p : Fin r → ℝ, B₀ * ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j)) := h1
    _ = B₀ * ∏ j, (‖ζ j‖⁻¹ * ∫ q : ℝ, expWt ((ζ j).re / ‖ζ j‖) (1 + κ) q) := h2
    _ ≤ B₀ * (C ^ r * ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (κ + 2))) :=
        mul_le_mul_of_nonneg_left h4 hB0
    _ = contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
          ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)) := by
        unfold contK
        rw [← hκ, ← hC, hB₀']
        ring

/-- The continuation is the vector of the word at the real points (row G6). -/
theorem contG_ofReal (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) (r : ℕ) (a : Fin (r + 1) → ι)
    {t : Fin r → ℝ} (ht : t ∈ orthant r) :
    S.contG r a (fun j ↦ ((t j : ℝ) : ℂ)) =
      ((Real.exp (-(∑ j, t j)) : ℝ) : ℂ) • S.vec (S.wg r a t) :=
  (S.inversion hL hA hsym hG hD r a t ht).symm

/-- **G7, THE CONTINUATION**: differentiable over `ℂ` on the product of right half-planes, the
vector of the word at the real points, and bounded by a power of `|ζ_j| / Re ζ_j` in each
gap. -/
theorem continuation (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) (r : ℕ) (a : Fin (r + 1) → ι) :
    DifferentiableOn ℂ (fun ζ : Fin r → ℂ ↦ S.contG r a ζ) (halfN r) ∧
    (∀ t ∈ orthant r, S.contG r a (fun j ↦ ((t j : ℝ) : ℂ)) =
      ((Real.exp (-(∑ j, t j)) : ℝ) : ℂ) • S.vec (S.wg r a t)) ∧
    ∀ ζ ∈ halfN r, ‖S.contG r a ζ‖ ≤ contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
      ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)) :=
  ⟨S.differentiableOn_contG hL hA hsym hG r a,
    fun t ht ↦ S.contG_ofReal hL hA hsym hG hD r a ht,
    fun ζ hζ ↦ S.norm_contG_le hL hA hsym hG r a hζ⟩

/-- **THE STATEMENT W1 FOR A SYSTEM OF WORDS**: for every vector `u`, the function of the gaps
`t ↦ ⟪u, vec (wg r a t)⟫` is the restriction to the positive reals of a function
differentiable over `ℂ` on the product of right half-planes, with a bound. -/
theorem timeGap (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner) (hsym : IsSymm S.T)
    {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) (u : K) (r : ℕ)
    (a : Fin (r + 1) → ι) :
    ∃ G : (Fin r → ℂ) → ℂ,
      DifferentiableOn ℂ G (halfN r) ∧
      (∀ t ∈ orthant r, G (fun j ↦ ((t j : ℝ) : ℂ)) = inner ℂ u (S.vec (S.wg r a t))) ∧
      ∀ ζ ∈ halfN r, ‖G ζ‖ ≤ ‖u‖ * (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j))) *
        ∏ j, (Real.exp (ζ j).re *
          (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2))) := by
  refine ⟨fun ζ ↦ Complex.exp (∑ j, ζ j) * innerCLM u (S.contG r a ζ), ?_, ?_, ?_⟩
  · have h1 : Differentiable ℂ (fun ζ : Fin r → ℂ ↦ Complex.exp (∑ j, ζ j)) := by fun_prop
    have h2 : DifferentiableOn ℂ (fun ζ : Fin r → ℂ ↦ innerCLM u (S.contG r a ζ)) (halfN r) :=
      (innerCLM u).differentiable.comp_differentiableOn
        (S.differentiableOn_contG hL hA hsym hG r a)
    exact h1.differentiableOn.mul h2
  · intro t ht
    show Complex.exp (∑ j, ((t j : ℝ) : ℂ)) *
        innerCLM u (S.contG r a (fun j ↦ ((t j : ℝ) : ℂ))) = inner ℂ u (S.vec (S.wg r a t))
    rw [S.contG_ofReal hL hA hsym hG hD r a ht, innerCLM_apply, inner_smul_right, ← mul_assoc]
    have h1 : Complex.exp (∑ j, ((t j : ℝ) : ℂ)) * ((Real.exp (-(∑ j, t j)) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero]
    rw [h1, one_mul]
  · intro ζ hζ
    have h1 := S.norm_contG_le hL hA hsym hG r a hζ
    have h2 : ‖Complex.exp (∑ j, ζ j)‖ = ∏ j, Real.exp (ζ j).re := by
      rw [Complex.norm_exp, Complex.re_sum, Real.exp_sum]
    have h3 : ‖innerCLM u (S.contG r a ζ)‖ ≤ ‖u‖ * ‖S.contG r a ζ‖ := by
      rw [innerCLM_apply]
      exact norm_inner_le_norm u _
    have hprod0 : 0 ≤ ∏ j, Real.exp (ζ j).re := Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le
    have e : ∏ j, (Real.exp (ζ j).re *
        (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2))) =
        (∏ j, Real.exp (ζ j).re) *
          ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)) :=
      Finset.prod_mul_distrib
    show ‖Complex.exp (∑ j, ζ j) * innerCLM u (S.contG r a ζ)‖ ≤ _
    rw [norm_mul, h2, e]
    calc (∏ j, Real.exp (ζ j).re) * ‖innerCLM u (S.contG r a ζ)‖
        ≤ (∏ j, Real.exp (ζ j).re) * (‖u‖ * (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
            ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)))) :=
          mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hprod0
      _ = ‖u‖ * (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j))) *
            ((∏ j, Real.exp (ζ j).re) *
              ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2))) := by
          ring

end WordSystem

end

end Aperanton.MellinGap

#print axioms Aperanton.MellinGap.norm_fderiv_le_of_bound
#print axioms Aperanton.MellinGap.aestronglyMeasurable_fderiv_pi
#print axioms Aperanton.MellinGap.differentiableOn_integral_pi
#print axioms Aperanton.MellinGap.WordSystem.differentiableOn_contG
#print axioms Aperanton.MellinGap.WordSystem.norm_contG_le
#print axioms Aperanton.MellinGap.WordSystem.contG_ofReal
#print axioms Aperanton.MellinGap.WordSystem.continuation
#print axioms Aperanton.MellinGap.WordSystem.timeGap
