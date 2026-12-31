/- G110: C2's series near a point with the hypothesis of another point.  It must fail to elaborate
   by a type mismatch at the forged argument `hθ₁`. -/
import Aperanton.MollifiedStrip

open Aperanton.SymmetricJet

theorem g110 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X : Type*} {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) {r : ℝ} {k : ℝ → ℝ}
    (hk : IsKer r k) {θ₀ θ₁ : ℂ} (hθ₁ : r + |θ₁.re| < δ x) :
    ∃ (y : ℕ → K) (C ρ ε : ℝ), 0 < ρ ∧ 0 < ε ∧ JetBd y C ρ ∧
      ∀ θ : ℂ, ‖θ - θ₀‖ < ε →
        stripF hS x k θ = jetGroup (molFamily_jetFamily hS) θ₀.im (jetF y (θ - θ₀)) :=
  stripF_eq_series hS x hk (θ₀ := θ₀) hθ₁
