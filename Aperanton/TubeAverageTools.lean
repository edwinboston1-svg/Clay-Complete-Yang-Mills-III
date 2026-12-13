/-
  Aperanton/TubeAverageTools.lean -- THE AVERAGE OF A DIFFERENTIABLE FUNCTION AGAINST A WEIGHT OF SMALL
  SUPPORT: IT IS NEAR THE FUNCTION, AND IT IS DIFFERENTIABLE.  NO DATUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), the by-hand
  proof of row E6 (i) in 56.4: the functions `H` of that proof and their two properties.  No datum,
  no family and no field theory in this file.

  The objects.  `E`, `X` complex normed spaces, `(Y, ν)` a measure space, `ω : Y → ℂ` a weight,
  `σ : Y → E` a shift.  The average of `G : E → X` at `p` is `∫ ω(h) • G (p + σ h) dν(h)`.

  What is proved.
   `norm_average_sub_le`: `X` complete, `G` differentiable over `ℂ` on the open ball of radius `ϱ`
       around `p` with `‖G‖ ≤ M` there, `∫ ω = 1`, `∫ ‖ω‖ = 1`, `‖σ h‖ ≤ δ` wherever `ω h ≠ 0`,
       `0 ≤ δ < ϱ`.  Then `‖∫ ω(h) • G (p + σ h) dν − G p‖ ≤ (2 M / ϱ) δ`.  (Row E5 under the
       integral.)
   `differentiableOn_average`: `E` of finite dimension, `G : E → ℂ` differentiable on `W`, `U` open,
       `p + σ h ∈ W` for `p ∈ U` wherever `ω h ≠ 0`, the integrand measurable in `h`, and `G`
       bounded near every point of `U` along the shifts.  Then `p ↦ ∫ ω(h) G (p + σ h) dν` is
       differentiable over `ℂ` on `U`.  (`differentiableOn_integral_findim` of section 51's T9.)
   `continuous_average_integrand`: `Y` a topological space, `ω` and `σ` continuous, `G` continuous
       on the open `W`, and `p + σ h ∈ W` on the closed support of `ω`.  Then
       `h ↦ ω(h) G (p + σ h)` is continuous.

  Classical.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.MellinTube
import Aperanton.HolomorphicLimitTools

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory Metric

namespace Aperanton.HolomorphicLimit

noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ## The average is near the function -/

/-- **THE AVERAGE AGAINST A WEIGHT OF SMALL SUPPORT IS NEAR THE FUNCTION.** -/
theorem norm_average_sub_le [CompleteSpace X] {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {G : E → X} {p : E} {ϱ M δ : ℝ}
    (hd : DifferentiableOn ℂ G (ball p ϱ)) (hM : ∀ q ∈ ball p ϱ, ‖G q‖ ≤ M)
    {ω : Y → ℂ} (hω : Integrable ω ν) (hω1 : ∫ h, ω h ∂ν = 1) (hωn : ∫ h, ‖ω h‖ ∂ν = 1)
    {σ : Y → E} (hσ : ∀ h, ω h ≠ 0 → ‖σ h‖ ≤ δ) (hδ0 : 0 ≤ δ) (hδ : δ < ϱ)
    (hint : Integrable (fun h ↦ ω h • G (p + σ h)) ν) :
    ‖∫ h, ω h • G (p + σ h) ∂ν - G p‖ ≤ 2 * M / ϱ * δ := by
  have hϱ : 0 < ϱ := lt_of_le_of_lt hδ0 hδ
  have hM0 : 0 ≤ M := (norm_nonneg (G p)).trans (hM p (mem_ball_self hϱ))
  have h5 : 0 ≤ 2 * M / ϱ := div_nonneg (by linarith) hϱ.le
  have hc : Integrable (fun h ↦ ω h • G p) ν := hω.smul_const (G p)
  have h1 : ∫ h, ω h • G p ∂ν = G p := by
    rw [integral_smul_const, hω1, one_smul]
  have h2 : ∫ h, ω h • G (p + σ h) ∂ν - G p = ∫ h, (ω h • G (p + σ h) - ω h • G p) ∂ν := by
    have h3 := integral_sub hint hc
    rw [h1] at h3
    exact h3.symm
  rw [h2]
  have hb : Integrable (fun h ↦ ‖ω h‖ * (2 * M / ϱ * δ)) ν := hω.norm.mul_const _
  refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun h ↦ ?_)).trans (le_of_eq ?_)
  · show ‖ω h • G (p + σ h) - ω h • G p‖ ≤ ‖ω h‖ * (2 * M / ϱ * δ)
    rw [← smul_sub, norm_smul]
    by_cases h0 : ω h = 0
    · simp only [h0, norm_zero, zero_mul, le_refl]
    · have hs := hσ h h0
      have hmem : p + σ h ∈ ball p ϱ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hs hδ
      have h3 := norm_sub_le_of_bounded_ball hd hM hmem
      have h4 : ‖p + σ h - p‖ = ‖σ h‖ := by rw [add_sub_cancel_left]
      rw [h4] at h3
      calc ‖ω h‖ * ‖G (p + σ h) - G p‖ ≤ ‖ω h‖ * (2 * M / ϱ * ‖σ h‖) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ ≤ ‖ω h‖ * (2 * M / ϱ * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h5) (norm_nonneg _)
  · rw [integral_mul_const, hωn, one_mul]

/-! ## The average is differentiable -/

/-- **THE AVERAGE IS DIFFERENTIABLE OVER `ℂ`** on an open set all of whose shifted points are in the
set where the function is differentiable. -/
theorem differentiableOn_average [FiniteDimensional ℂ E] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {G : E → ℂ} {W U : Set E} (hU : IsOpen U) (hG : DifferentiableOn ℂ G W)
    {ω : Y → ℂ} (hω : Integrable ω ν) {σ : Y → E}
    (hmem : ∀ p ∈ U, ∀ h, ω h ≠ 0 → p + σ h ∈ W)
    (hmeas : ∀ p ∈ U, AEStronglyMeasurable (fun h ↦ ω h * G (p + σ h)) ν)
    (hbd : ∀ p₀ ∈ U, ∃ s ∈ 𝓝 p₀, ∃ M : ℝ, ∀ p ∈ s, ∀ h, ω h ≠ 0 → ‖G (p + σ h)‖ ≤ M) :
    DifferentiableOn ℂ (fun p ↦ ∫ h, ω h * G (p + σ h) ∂ν) U := by
  refine Aperanton.MellinGap.differentiableOn_integral_findim hU hmeas (fun h ↦ ?_)
    (fun p₀ hp₀ ↦ ?_)
  · by_cases h0 : ω h = 0
    · have e : (fun p : E ↦ ω h * G (p + σ h)) = fun _ ↦ (0 : ℂ) := by
        funext p
        rw [h0, zero_mul]
      rw [e]
      exact differentiableOn_const 0
    · have hadd : Differentiable ℂ (fun p : E ↦ p + σ h) :=
        differentiable_id.add_const (σ h)
      have hcomp : DifferentiableOn ℂ (fun p : E ↦ G (p + σ h)) U :=
        hG.comp hadd.differentiableOn fun p hp ↦ hmem p hp h h0
      exact hcomp.const_mul (ω h)
  · obtain ⟨s, hs, M, hM⟩ := hbd p₀ hp₀
    refine ⟨s, hs, fun h ↦ ‖ω h‖ * M, hω.norm.mul_const M, fun p hp h ↦ ?_⟩
    show ‖ω h * G (p + σ h)‖ ≤ ‖ω h‖ * M
    rw [norm_mul]
    by_cases h0 : ω h = 0
    · simp only [h0, norm_zero, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hM p hp h h0) (norm_nonneg _)

/-! ## The integrand is continuous -/

/-- **THE INTEGRAND OF THE AVERAGE IS CONTINUOUS** when the weight and the shift are, the function
is continuous on an open set, and the shifted points of the closed support of the weight are in
that set. -/
theorem continuous_average_integrand {Y : Type*} [TopologicalSpace Y] {G : E → ℂ} {W : Set E}
    (hW : IsOpen W) (hG : ContinuousOn G W) {ω : Y → ℂ} (hω : Continuous ω) {σ : Y → E}
    (hσ : Continuous σ) {p : E} (hsupp : ∀ h ∈ tsupport ω, p + σ h ∈ W) :
    Continuous (fun h ↦ ω h * G (p + σ h)) := by
  have hadd : Continuous (fun h : Y ↦ p + σ h) := continuous_const.add hσ
  have hV : IsOpen {h : Y | p + σ h ∈ W} := hW.preimage hadd
  have hcomp : ContinuousOn (fun h : Y ↦ G (p + σ h)) {h : Y | p + σ h ∈ W} :=
    hG.comp hadd.continuousOn fun h hh ↦ hh
  refine ContinuousOn.continuous_of_tsupport_subset (hω.continuousOn.mul hcomp) hV ?_
  exact tsupport_mul_subset_left.trans fun h hh ↦ hsupp h hh

end

end Aperanton.HolomorphicLimit

#print axioms Aperanton.HolomorphicLimit.norm_average_sub_le
#print axioms Aperanton.HolomorphicLimit.differentiableOn_average
#print axioms Aperanton.HolomorphicLimit.continuous_average_integrand
