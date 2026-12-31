/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BanachTubeTwoLoopScheduleFormB4D

/-!
# Positive Probe for `Aperanton.BanachTubeTwoLoopScheduleFormB4D` (`UNB §110 BTTF`)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.BanachTubeTwoLoopScheduleFormB4D

namespace Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D

theorem bttf1_probe_su2_linkHaar4D
    (G : Set (Link4D (cube4 2) → SU2Group)) (hG : MeasurableSet G)
    {k R : ℕ} (L : Fin k → ℕ)
    (c : Fin k → ℝ) (hc : ∀ i : Fin k, 0 ≤ c i)
    {M_mgf : ℝ} (hM : 0 ≤ M_mgf)
    (X Y : Fin k → (Link4D (cube4 2) → SU2Group) → ℝ)
    (hX_meas : ∀ i : Fin k, Measurable (X i))
    (hY_nn : ∀ (i : Fin k) (ω : Link4D (cube4 2) → SU2Group), ω ∈ G → 0 ≤ Y i ω)
    (hmaj : ∀ (i : Fin k) (ω : Link4D (cube4 2) → SU2Group), ω ∈ G →
      |X i ω| ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (1 + Y i ω) ^ (L i))
    (hexp_int : Integrable
      (fun ω ↦ G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω)
      (linkHaar4D SU2Group (cube4 2)))
    (hexp_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω
        ∂(linkHaar4D SU2Group (cube4 2)) ≤ M_mgf ^ k) :
    ∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω
        ∂(linkHaar4D SU2Group (cube4 2)) ≤
      (∏ i : Fin k, (c i * Real.exp 1 * M_mgf * (L i : ℝ) ^ (L i)) *
        ((R : ℝ)⁻¹) ^ (4 * L i)) * (Nat.factorial k : ℝ) ^ 2 :=
  (casimirOffset_joint_weibull_product_moment_le (linkHaar4D SU2Group (cube4 2))
    G hG L c hc hM X Y hX_meas hY_nn hmaj hexp_int hexp_le).2

theorem bttf2_probe_schedule_matched
    {S : Type*} (InTube : S → Prop) (step : S → S) (β_of : S → ℝ)
    (hinv : ∀ ⦃s : S⦄, InTube s → InTube (step s))
    {β_gkpd β_UV b_uv δ_win : ℝ}
    (hδ_win : 0 < δ_win) (hδ_le_b : δ_win ≤ b_uv)
    (huv_step : ∀ ⦃s : S⦄, InTube s → β_UV ≤ β_of s → β_of (step s) ≤ β_of s - b_uv)
    (hwin_step : ∀ ⦃s : S⦄, InTube s → β_gkpd ≤ β_of s → β_of s ≤ β_UV →
      β_of (step s) ≤ β_of s - δ_win) :
    ∃ k_cross : ℕ, ∀ (m : ℕ) (s₀ : S),
      InTube s₀ → β_of s₀ ≤ β_UV + (m : ℝ) * b_uv →
      ∃ k ≤ m + k_cross,
        InTube (step^[k] s₀) ∧
        β_of (step^[k] s₀) < β_gkpd ∧
        ∀ M_gkpd : ℕ, 2 ^ k * M_gkpd ≤ 2 ^ m * (2 ^ k_cross * M_gkpd) :=
  banachTube_schedule_matched_formB_crossing InTube step β_of hinv
    hδ_win hδ_le_b huv_step hwin_step

theorem bttf3_probe_mesoscopic_tendsto
    (k₁ : ℕ → ℕ) (β_min φ w : ℕ → ℝ)
    (hk₁_top : Tendsto k₁ atTop atTop) (hβ_top : Tendsto β_min atTop atTop)
    (hφ_nn : ∀ m : ℕ, 0 ≤ φ m)
    (hφ_le : ∀ m : ℕ, φ m ≤ 1 * (1 / 2 : ℝ) ^ (k₁ m) + 2 * 1 * Real.exp (-(1 * β_min m)))
    (hw_le : ∀ m : ℕ, |w m| ≤ 1 * (β_min m)⁻¹ + 1 * (1 / 2 : ℝ) ^ (k₁ m)) :
    Tendsto φ atTop (𝓝 0) ∧ Tendsto (fun m ↦ |w m|) atTop (𝓝 0) :=
  mesoscopic_dyadicL2_polymer_and_aniso_tendsto_zero k₁ β_min φ w
    zero_lt_one hk₁_top hβ_top hφ_nn hφ_le hw_le

end Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D
