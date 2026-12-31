import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

namespace Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D

/-- **Forged1 (lattice-measure control on `linkHaar4D (SUNGroup 3)`):**
    Weakens `gradedKPDobrushinAlpha 3 β c_rect A ρ ≤ 1 - γ₀` to `≤ 2 - γ₀` in
    `gradedKP_dressedCutMid_heatBath_poincare_unconditional` on `SUNGroup 3`. Must be rejected. -/
theorem forged1_su3_alpha_exceeds_one
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {K_s : ℕ}
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (hrN : ∀ μ : Fin 4, K_s < N μ)
    (L : ℕ) (β c_rect : ℝ) {A ρ γ₀ : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (halpha_weak : gradedKPDobrushinAlpha (3 : ℝ) β c_rect A ρ ≤ 2 - γ₀)
    (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    {τ u : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {h : (Link4D N → SUNGroup 3) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ₀ * gibbsVar (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β c_rect
          (gradedKPPatchPotential K_s w) τ u) h ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β c_rect
          (gradedKPPatchPotential K_s w) τ u) h :=
  gradedKP_dressedCutMid_heatBath_poincare_unconditional hN3 hrN L
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).continuous_wilsonPlaq
    (fun g ↦ abs_charPlaq_le_dim (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep g)
    β c_rect hA hρ0 hρ1 hγ₀_0 hγ₀_1 halpha_weak w hw_cont hw_bd hτ hu hh

end Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D
