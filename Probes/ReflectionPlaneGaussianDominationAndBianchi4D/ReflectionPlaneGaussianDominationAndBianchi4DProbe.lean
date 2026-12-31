import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

namespace Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D

private def probeBox4 : Fin 4 → ℕ := ![4, 4, 4, 4]

private instance : ∀ μ : Fin 4, NeZero (probeBox4 μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨by decide⟩

private def probePlaq01 : Plaquette4D probeBox4 :=
  (fun _ ↦ 0, ⟨(0, 1), by decide⟩)

theorem gd1_probe_shift_and_mgf {X E : Type*} [MeasurableSpace X] [Fintype E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (F : X → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (a : E → X → ℝ) (ha : ∀ e, Measurable (a e))
    (hZ0 : 0 < ∫ xy : X × X,
      F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ))
    (θ : E → ℝ) (hθ0 : ∀ e, 0 ≤ θ e) (hθ1 : ∀ e, θ e < 1) :
    (∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))
        ∂(μ.prod μ)) /
      (∫ xy : X × X,
        F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ)) ≤
      (∏ e : E, Real.sqrt (1 - θ e))⁻¹ :=
  reflectionPlane_gaussian_domination_joint_mgf μ c hc F hFm hF0 hFM a ha hZ0 θ hθ0 hθ1

theorem gd2_probe_fss_lo_and_multigroup {β : ℝ} (hβ : 0 < β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4
        (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U probePlaq01))) ≤ 2 ∧
    ymExpect4D Circle circlePlaq4D β probeBox4
        (fun U ↦ β * (1 - circlePlaq4D (plaquetteHolonomy4D U probePlaq01))) ≤ 1 ∧
    ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β probeBox4
        (fun U ↦ β * ((3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
          (plaquetteHolonomy4D U probePlaq01))) ≤ ((3 * 3 : ℕ) : ℝ) := by
  have hsu2 := su2_plaquette_deficit_mean_le_two_4D (N := probeBox4) (p := probePlaq01)
    0 (Or.inl rfl) (m := 2) rfl (le_refl 2) hβ
  have hmg := u1_and_sun_gaussian_domination_layer_mgf_4D (N := probeBox4) (p := probePlaq01)
    0 (Or.inl rfl) (m := 2) rfl (le_refl 2) hβ (θ := 1 / 2) (by norm_num) (by norm_num) 3
  exact ⟨hsu2, hmg.1.2, hmg.2.2⟩

theorem gd2_probe_peierls_and_moments {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4
        (fun U ↦ (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U probePlaq01))) ^ k) ≤
      (((k : ℝ) + 2) / Real.exp 1) ^ k * (((k : ℝ) + 2) ^ 2 / 4) :=
  su2_plaquette_moment_bound_4D (N := probeBox4) (p := probePlaq01)
    0 (Or.inl rfl) (m := 2) rfl (le_refl 2) hβ k

theorem gd3_probe_exp50_and_su3_exp225 {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4
        (fun U ↦ Real.exp
          (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U probePlaq01)))) ≤
        Real.exp 50 ∧
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4
        {U | δ ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U probePlaq01)} ≤
        Real.exp 50 * Real.exp (-(β * δ)) ∧
    ymExpect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β probeBox4
        (fun U ↦ Real.exp
          (β * ((3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
            (plaquetteHolonomy4D U probePlaq01)))) ≤
        Real.exp (25 * ((3 : ℝ) ^ 2)) := by
  have h1 := su2_exp_plaquette_deficit_le_exp50_4D (N := probeBox4) probePlaq01
    (m₁ := 2) rfl (le_refl 2) (m₂ := 2) rfl (le_refl 2) 2 (by decide) (by decide)
    (by decide : 2 ≤ probeBox4 2) hβ hβ.le le_rfl
  have h2 := su2_plaquette_largeField_exp50_4D (N := probeBox4) probePlaq01
    (m₁ := 2) rfl (le_refl 2) (m₂ := 2) rfl (le_refl 2) 2 (by decide) (by decide)
    (by decide : 2 ≤ probeBox4 2) hβ δ
  have h3 := sun_exp_plaquette_deficit_le_exp25nsq_4D (N := probeBox4) 3 probePlaq01
    (m₁ := 2) rfl (le_refl 2) (m₂ := 2) rfl (le_refl 2) 2 (by decide) (by decide)
    (by decide : 2 ≤ probeBox4 2) hβ hβ.le le_rfl
  exact ⟨h1, h2, h3⟩

theorem gd4_probe_two_sided_window {β : ℝ} (hβ : 0 < β) :
    let uBar : (Link4D probeBox4 → SU2Group) → ℝ := fun U ↦
      (∑ p : Plaquette4D probeBox4,
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) / 2) /
        (Fintype.card (Plaquette4D probeBox4) : ℝ)
    let XBar : (Link4D probeBox4 → SU2Group) → ℝ := fun U ↦ (2 * β) * (1 - uBar U)
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4 uBar / 4 ≤
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4 XBar ∧
      (2 * β) / (8 * β + 1) ≤
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4 XBar ∧
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β probeBox4 XBar ≤ 2 :=
  su2_plaquette_deficit_two_sided_window_4D (N := probeBox4) (fun _ ↦ 2)
    (fun μ ↦ by fin_cases μ <;> rfl) (fun _ ↦ le_refl 2) hβ

end Aperanton.Probes.ReflectionPlaneGaussianDominationAndBianchi4D
