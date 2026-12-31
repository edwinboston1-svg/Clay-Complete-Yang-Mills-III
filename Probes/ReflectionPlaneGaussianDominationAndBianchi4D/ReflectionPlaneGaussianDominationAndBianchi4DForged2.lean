import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false

open MeasureTheory
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

namespace Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D

/-- **Forged2:** Weakens `θ e < 1` to `θ e ≤ 1` in `reflectionPlane_gaussian_domination_joint_mgf`,
    where the Gaussian MGF pole `(1 - θ)^{-1/2}` blows up at `θ = 1`. Must be rejected. -/
theorem forged2_theta_pole {X E : Type*} [MeasurableSpace X] [Fintype E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (F : X → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (a : E → X → ℝ) (ha : ∀ e, Measurable (a e))
    (hZ0 : 0 < ∫ xy : X × X,
      F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ))
    (θ : E → ℝ) (hθ0 : ∀ e, 0 ≤ θ e) (hθ1_weak : ∀ e, θ e ≤ 1) :
    (∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))
        ∂(μ.prod μ)) /
      (∫ xy : X × X,
        F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ)) ≤
      (∏ e : E, Real.sqrt (1 - θ e))⁻¹ :=
  reflectionPlane_gaussian_domination_joint_mgf μ c hc F hFm hF0 hFM a ha hZ0 θ hθ0 hθ1_weak

end Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D
