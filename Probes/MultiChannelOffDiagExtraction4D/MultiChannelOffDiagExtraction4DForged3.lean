import Aperanton.MultiChannelOffDiagExtraction4D

/-
  Negative control G3 for `Aperanton.MultiChannelOffDiagExtraction4D`:
  `schwartz_ball_rescaling_pin` handed `hΩ_bad : ‖Ω‖ = 2` where unit vacuum `‖Ω‖ = 1` is required
  (must fail with exact 1 `Application type mismatch`; mathematically, `v - ⟪Ω, v⟫ • Ω` amplifies
  by factor `3` along `Ω` when `‖Ω‖ = 2`).
-/

section Forged3Control

open Finset
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.MultiChannelOffDiagExtraction4D

theorem forged_mc_os_g3
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (r_bad : ℝ) (hΩ_bad : ‖Ω‖ = r_bad) (Q : ℕ)
    (Ψ : SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (h_orth : ∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω, Ψ f⟫_ℂ = 0)
    (h_bound : ∃ C_up : ℝ, 0 < C_up ∧
      ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖Ψ f‖ ≤ C_up * (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f)
    (h_nontriv : ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧ Ψ f₀ ≠ 0) :
    ∃ α_scale : ℝ, 0 < α_scale := by
  obtain ⟨α_scale, hα, -⟩ :=
    schwartz_ball_rescaling_pin Ω hΩ_bad Q Ψ h_orth h_bound h_nontriv
  exact ⟨α_scale, hα⟩

end Forged3Control
