/-
  Aperanton/HolomorphicLimitTools.lean -- ROWS E1 AND E5 OF THE CLAY SPEC PAGE'S SECTION 56, AND THE
  LIMIT OF A SEQUENCE OF DIFFERENTIABLE FUNCTIONS WHOSE STEPS ARE LOCALLY SUMMABLE.  NO DATUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), rows E1 and E5,
  and the step (ii) of row E6 in 56.4.  No datum, no family and no field theory in this file.

  What is proved, for complex normed spaces `E`, `X`.
   E1  `eq_of_eq_on_real_line`: `X` complete, `U ⊂ E` open and convex, `F`, `G` differentiable over
       `ℂ` on `U`, `a ∈ U`, `a + i b ∈ U`, and `F = G` at every point `a - s b` (`s` real) of `U`.
       Then `F (a + i b) = G (a + i b)`.  The line `z ↦ a + z (i b)` meets `U` in an open convex
       set of `ℂ` that holds `0` and `1`; its points `i s` are the points `a - s b`
       (`line_I_mul`), and they accumulate at `0` (`tendsto_I_mul_inv_nhdsNE`).
   E5  `norm_sub_le_of_bounded_ball`: `f` differentiable over `ℂ` on the open ball of radius `r`
       around `z`, `‖f‖ ≤ M` there.  Then `‖f z' - f z‖ ≤ (2 M / r) ‖z' - z‖` for EVERY `z'` of the
       ball (the stake asks it for `‖z' - z‖ ≤ r / 2`).  `norm_fderiv_le_of_bounded_ball`:
       `‖fderiv ℂ f z‖ ≤ 2 M / r`.  Both are the Schwarz lemma of Mathlib on the ball.
   The limit  `exists_differentiableOn_limit`: `X` complete, `U` open, `G k` differentiable over `ℂ`
       on `U`, and around every point of `U` a ball of `U`, an index `k₀` and a summable `u` with
       `‖G (k₀ + k + 1) - G (k₀ + k)‖ ≤ u k` on the ball.  Then there is `T`, differentiable over
       `ℂ` on `U`, with `G k z → T z` at every `z ∈ U`.

  Classical (the identity theorem on a line; the Schwarz lemma; a series of differentiable
  functions with summable derivatives).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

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

open Filter Topology Metric

namespace Aperanton.HolomorphicLimit

noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ## E1. The identity through the real points -/

/-- Points of the imaginary axis that tend to `0` and are not `0`. -/
lemma tendsto_I_mul_inv_nhdsNE :
    Tendsto (fun k : ℕ ↦ Complex.I * (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
    have h3 := h2.const_mul Complex.I
    rwa [Complex.ofReal_zero, mul_zero] at h3
  · refine Eventually.of_forall fun k ↦ ?_
    show Complex.I * (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ) ≠ 0
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')

/-- The point of the line `z ↦ a + z (i b)` at the parameter `i s` is the point `a - s b`. -/
lemma line_I_mul (a b : E) (s : ℝ) :
    a + (Complex.I * (s : ℂ)) • (Complex.I • b) = a - (s : ℂ) • b := by
  rw [smul_smul, mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_smul, sub_eq_add_neg]

/-- **ROW E1: THE IDENTITY THROUGH THE REAL POINTS.**  Two functions differentiable over `ℂ` on an
open convex set that agree at every point `a - s b` (`s` real) of the set agree at `a + i b`, when
`a` and `a + i b` are in the set. -/
theorem eq_of_eq_on_real_line [CompleteSpace X] {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    {F G : E → X} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U) {a b : E}
    (ha : a ∈ U) (hab : a + Complex.I • b ∈ U)
    (hreal : ∀ s : ℝ, a - (s : ℂ) • b ∈ U → F (a - (s : ℂ) • b) = G (a - (s : ℂ) • b)) :
    F (a + Complex.I • b) = G (a + Complex.I • b) := by
  have hlin : IsLinearMap ℝ (fun z : ℂ ↦ z • (Complex.I • b)) :=
    ⟨fun z z' ↦ add_smul z z' _, fun s z ↦ smul_assoc s z _⟩
  have hDc : Convex ℝ ((fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U) :=
    (hUc.translate_preimage_right a).is_linear_preimage hlin
  have hφ : Differentiable ℂ (fun z : ℂ ↦ a + z • (Complex.I • b)) :=
    (differentiable_const a).add (differentiable_id.smul_const (Complex.I • b))
  have hDo : IsOpen ((fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U) := hU.preimage hφ.continuous
  have h0 : (0 : ℂ) ∈ (fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U := by
    show a + (0 : ℂ) • (Complex.I • b) ∈ U
    rw [zero_smul, add_zero]
    exact ha
  have h1 : (1 : ℂ) ∈ (fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U := by
    show a + (1 : ℂ) • (Complex.I • b) ∈ U
    rw [one_smul]
    exact hab
  have hFφ : DifferentiableOn ℂ (fun z : ℂ ↦ F (a + z • (Complex.I • b)))
      ((fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U) :=
    hF.comp hφ.differentiableOn fun z hz ↦ hz
  have hGφ : DifferentiableOn ℂ (fun z : ℂ ↦ G (a + z • (Complex.I • b)))
      ((fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U) :=
    hG.comp hφ.differentiableOn fun z hz ↦ hz
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      F (a + z • (Complex.I • b)) = G (a + z • (Complex.I • b)) := by
    have hmem : ∀ᶠ k : ℕ in atTop, Complex.I * (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ) ∈
        (fun z : ℂ ↦ a + z • (Complex.I • b)) ⁻¹' U :=
      (tendsto_I_mul_inv_nhdsNE.mono_right nhdsWithin_le_nhds).eventually_mem (hDo.mem_nhds h0)
    refine tendsto_I_mul_inv_nhdsNE.frequently (hmem.mono fun k hk ↦ ?_).frequently
    have hk' : a + (Complex.I * (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) • (Complex.I • b) ∈ U := hk
    show F (a + (Complex.I * (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) • (Complex.I • b)) =
      G (a + (Complex.I * (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) • (Complex.I • b))
    rw [line_I_mul] at hk' ⊢
    exact hreal _ hk'
  have hEq := (hFφ.analyticOnNhd hDo).eqOn_of_preconnected_of_frequently_eq
    (hGφ.analyticOnNhd hDo) hDc.isPreconnected h0 hfreq
  have h := hEq h1
  have e : a + (1 : ℂ) • (Complex.I • b) = a + Complex.I • b := by rw [one_smul]
  rw [← e]
  exact h

/-! ## E5. A bounded differentiable function moves little -/

/-- A function bounded by `M` on a ball maps the ball into the closed ball of radius `2 M` around
its value at the centre. -/
lemma mapsTo_closedBall_of_bounded {f : E → X} {z : E} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ w ∈ ball z r, ‖f w‖ ≤ M) :
    Set.MapsTo f (ball z r) (closedBall (f z) (2 * M)) := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  calc ‖f w - f z‖ ≤ ‖f w‖ + ‖f z‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM w hw) (hM z (mem_ball_self hr))
    _ = 2 * M := (two_mul M).symm

/-- **ROW E5: A BOUNDED DIFFERENTIABLE FUNCTION MOVES LITTLE.**  For `f` differentiable over `ℂ` on
the open ball of radius `r` around `z` and bounded by `M` there, and `z'` in the ball:
`‖f z' - f z‖ ≤ (2 M / r) ‖z' - z‖`. -/
theorem norm_sub_le_of_bounded_ball {f : E → X} {z z' : E} {r M : ℝ}
    (hd : DifferentiableOn ℂ f (ball z r)) (hM : ∀ w ∈ ball z r, ‖f w‖ ≤ M)
    (hz' : z' ∈ ball z r) : ‖f z' - f z‖ ≤ 2 * M / r * ‖z' - z‖ := by
  have hr : 0 < r := nonempty_ball.mp ⟨z', hz'⟩
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (mapsTo_closedBall_of_bounded hr hM) hz'
  rwa [dist_eq_norm, dist_eq_norm] at h

/-- The derivative at the centre of a ball on which the function is bounded by `M`. -/
theorem norm_fderiv_le_of_bounded_ball {f : E → X} {z : E} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball z r)) (hM : ∀ w ∈ ball z r, ‖f w‖ ≤ M) :
    ‖fderiv ℂ f z‖ ≤ 2 * M / r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (mapsTo_closedBall_of_bounded hr hM) hr

/-! ## The limit of a sequence with locally summable steps -/

/-- On a ball: a sequence of functions differentiable over `ℂ` whose steps from an index on are
bounded by a summable sequence has a limit, differentiable at every point of the ball of half the
radius. -/
lemma exists_limit_on_ball [CompleteSpace X] {U : Set E} (hU : IsOpen U) {G : ℕ → E → X}
    (hG : ∀ k, DifferentiableOn ℂ (G k) U) {z₀ : E} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hsub : ball z₀ ρ₀ ⊆ U) {k₀ : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (hbd : ∀ (k : ℕ), ∀ z ∈ ball z₀ ρ₀, ‖G (k₀ + k + 1) z - G (k₀ + k) z‖ ≤ u k) :
    ∃ L : E → X, (∀ x ∈ ball z₀ (ρ₀ / 2), DifferentiableAt ℂ L x) ∧
      ∀ x ∈ ball z₀ (ρ₀ / 2), Tendsto (fun k ↦ G k x) atTop (𝓝 (L x)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ρ₀ / 2 := ⟨_, rfl⟩
  rw [← hρ]
  have hρpos : 0 < ρ := by rw [hρ]; exact half_pos hρ₀
  have hball : ∀ x ∈ ball z₀ ρ, ball x ρ ⊆ ball z₀ ρ₀ := by
    intro x hx w hw
    rw [mem_ball] at hx hw ⊢
    calc dist w z₀ ≤ dist w x + dist x z₀ := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add hw hx
      _ = ρ₀ := by rw [hρ]; ring
  have hsmall : ball z₀ ρ ⊆ ball z₀ ρ₀ := ball_subset_ball (by rw [hρ]; linarith)
  -- the steps
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E → X, f = fun k z ↦ G (k₀ + k + 1) z - G (k₀ + k) z := ⟨_, rfl⟩
  have hfx : ∀ k z, f k z = G (k₀ + k + 1) z - G (k₀ + k) z := fun k z ↦ by rw [hf]
  have hfd : ∀ k, DifferentiableOn ℂ (f k) (ball z₀ ρ₀) := by
    intro k
    have h : DifferentiableOn ℂ (fun z ↦ G (k₀ + k + 1) z - G (k₀ + k) z) (ball z₀ ρ₀) :=
      ((hG (k₀ + k + 1)).mono hsub).sub ((hG (k₀ + k)).mono hsub)
    rw [hf]
    exact h
  have hfb : ∀ k, ∀ z ∈ ball z₀ ρ₀, ‖f k z‖ ≤ u k := by
    intro k z hz
    rw [hfx]
    exact hbd k z hz
  have hderiv : ∀ k x, x ∈ ball z₀ ρ → HasFDerivAt (f k) (fderiv ℂ (f k) x) x := fun k x hx ↦
    ((hfd k).differentiableAt (isOpen_ball.mem_nhds (hsmall hx))).hasFDerivAt
  have hderivb : ∀ k x, x ∈ ball z₀ ρ → ‖fderiv ℂ (f k) x‖ ≤ 2 * u k / ρ := fun k x hx ↦
    norm_fderiv_le_of_bounded_ball hρpos ((hfd k).mono (hball x hx))
      (fun w hw ↦ hfb k w (hball x hx hw))
  have hu' : Summable fun k ↦ 2 * u k / ρ := (hu.mul_left 2).div_const ρ
  have hz₀' : z₀ ∈ ball z₀ ρ := mem_ball_self hρpos
  have hsum : ∀ x ∈ ball z₀ ρ, Summable fun k ↦ f k x := fun x hx ↦
    Summable.of_norm_bounded hu fun k ↦ hfb k x (hsmall hx)
  have hD : ∀ x ∈ ball z₀ ρ, HasFDerivAt (fun y ↦ ∑' k, f k y) (∑' k, fderiv ℂ (f k) x) x :=
    fun x hx ↦ hasFDerivAt_tsum_of_isPreconnected hu' isOpen_ball
      (convex_ball z₀ ρ).isPreconnected hderiv hderivb hz₀' (hsum z₀ hz₀') hx
  refine ⟨fun y ↦ G k₀ y + ∑' k, f k y, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ((hG k₀).differentiableAt (hU.mem_nhds (hsub (hsmall hx)))).add
      (hD x hx).differentiableAt
  · have htel : ∀ k : ℕ, G (k₀ + k) x = G k₀ x + ∑ j ∈ Finset.range k, f j x := by
      intro k
      induction k with
      | zero => simp only [Finset.sum_range_zero, add_zero]
      | succ k ih =>
        have e : k₀ + (k + 1) = k₀ + k + 1 := (Nat.add_assoc k₀ k 1).symm
        have h1 : f k x = G (k₀ + k + 1) x - G (k₀ + k) x := hfx k x
        rw [Finset.sum_range_succ, e, h1, ← add_assoc (G k₀ x), ← ih]
        abel
    have h1 : Tendsto (fun k : ℕ ↦ G k₀ x + ∑ j ∈ Finset.range k, f j x) atTop
        (𝓝 (G k₀ x + ∑' k, f k x)) :=
      tendsto_const_nhds.add (hsum x hx).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun k : ℕ ↦ G (k + k₀) x) atTop (𝓝 (G k₀ x + ∑' k, f k x)) :=
      h1.congr fun k ↦ by
        show G k₀ x + ∑ j ∈ Finset.range k, f j x = G (k + k₀) x
        rw [add_comm k k₀, htel k]
    exact (tendsto_add_atTop_iff_nat (f := fun k ↦ G k x) k₀).mp h2

/-- **THE LIMIT OF A SEQUENCE OF DIFFERENTIABLE FUNCTIONS WHOSE STEPS ARE LOCALLY SUMMABLE.**  If
around every point of the open set `U` there are a ball of `U`, an index `k₀` and a summable `u`
with `‖G (k₀ + k + 1) - G (k₀ + k)‖ ≤ u k` on the ball, then the functions `G k`, differentiable
over `ℂ` on `U`, converge at every point of `U` to a function differentiable over `ℂ` on `U`. -/
theorem exists_differentiableOn_limit [CompleteSpace X] {U : Set E} (hU : IsOpen U)
    {G : ℕ → E → X} (hG : ∀ k, DifferentiableOn ℂ (G k) U)
    (hloc : ∀ z₀ ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ball z₀ ρ ⊆ U ∧ ∃ (k₀ : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ (k : ℕ), ∀ z ∈ ball z₀ ρ, ‖G (k₀ + k + 1) z - G (k₀ + k) z‖ ≤ u k) :
    ∃ T : E → X, DifferentiableOn ℂ T U ∧ ∀ z ∈ U, Tendsto (fun k ↦ G k z) atTop (𝓝 (T z)) := by
  have key : ∀ z₀ ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : E → X,
      (∀ x ∈ ball z₀ ρ, DifferentiableAt ℂ L x) ∧
      ∀ x ∈ ball z₀ ρ, Tendsto (fun k ↦ G k x) atTop (𝓝 (L x)) := by
    intro z₀ hz₀
    obtain ⟨ρ₀, hρ₀, hsub, k₀, u, hu, hbd⟩ := hloc z₀ hz₀
    obtain ⟨L, hL1, hL2⟩ := exists_limit_on_ball hU hG hρ₀ hsub hu hbd
    exact ⟨ρ₀ / 2, half_pos hρ₀, L, hL1, hL2⟩
  choose! ρ hρ L hL hLt using key
  refine ⟨fun z ↦ L z z, fun z₀ hz₀ ↦ ?_,
    fun z hz ↦ hLt z hz z (mem_ball_self (hρ z hz))⟩
  have heq : (fun z ↦ L z z) =ᶠ[𝓝 z₀] L z₀ := by
    have hnb : ball z₀ (ρ z₀) ∩ U ∈ 𝓝 z₀ :=
      Filter.inter_mem (ball_mem_nhds z₀ (hρ z₀ hz₀)) (hU.mem_nhds hz₀)
    filter_upwards [hnb] with z hz
    exact tendsto_nhds_unique (hLt z hz.2 z (mem_ball_self (hρ z hz.2))) (hLt z₀ hz₀ z hz.1)
  exact ((hL z₀ hz₀ z₀ (mem_ball_self (hρ z₀ hz₀))).congr_of_eventuallyEq
    heq).differentiableWithinAt

end

end Aperanton.HolomorphicLimit

#print axioms Aperanton.HolomorphicLimit.eq_of_eq_on_real_line
#print axioms Aperanton.HolomorphicLimit.norm_sub_le_of_bounded_ball
#print axioms Aperanton.HolomorphicLimit.norm_fderiv_le_of_bounded_ball
#print axioms Aperanton.HolomorphicLimit.exists_differentiableOn_limit
