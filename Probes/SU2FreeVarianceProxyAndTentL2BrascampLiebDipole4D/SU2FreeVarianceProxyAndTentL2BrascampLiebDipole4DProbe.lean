/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D

/-!
# Positive KATs & Axiom Audit for `SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D`
-/

set_option autoImplicit false

namespace Aperanton.SU2FreeVarianceProxyDipoleProbe

open Set MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D
open Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D

/-- `K1`: Non-incident single-link trace correlation vanishes identically on `(4,4,4,4)` at `β = 3`
    (`e₁ = (0, 0)` vs `e₂ = (fun _ ↦ 2, 0)`). -/
theorem kat1_su2_nonincident_link_traces_cov_zero :
    let N₄ : Fin 4 → ℕ := fun _ ↦ 4
    let s₀ := charPlaq SU2Group su2FundRep
    let e₁ : Link4D N₄ := ((fun _ ↦ (0 : ZMod 4)), 0)
    let e₂ : Link4D N₄ := ((fun _ ↦ (2 : ZMod 4)), 0)
    ymExpect4D SU2Group s₀ 3 N₄ (fun U ↦ s₀ (U e₁) * s₀ (U e₂)) = 0 := by
  set N₄ : Fin 4 → ℕ := fun _ ↦ 4
  have hne₁ : shiftSite4D (N := N₄) (fun _ ↦ (0 : ZMod 4)) 0 ≠ (fun _ ↦ (0 : ZMod 4)) :=
    shiftSite4D_ne_self (fun _ ↦ (0 : ZMod 4)) (by decide : 2 ≤ N₄ 0)
  have h_start : (fun _ : Fin 4 ↦ (2 : ZMod 4)) ≠
      shiftSite4D (N := N₄) (fun _ ↦ (0 : ZMod 4)) 0 := by
    intro h
    have h1 := congrFun h 1
    unfold shiftSite4D at h1
    simp at h1
    exact absurd h1 (by decide)
  have h_end : shiftSite4D (N := N₄) (fun _ ↦ (2 : ZMod 4)) 0 ≠
      shiftSite4D (N := N₄) (fun _ ↦ (0 : ZMod 4)) 0 := by
    intro h
    have h1 := congrFun h 1
    unfold shiftSite4D at h1
    simp at h1
    exact absurd h1 (by decide)
  exact ymExpect4D_nonincident_links_cov_zero SU2Group hne₁ h_start h_end
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) 3
    (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    su2_haar_char

/-- `K2`: Degenerate `X = 0, σ_sq = 0, β = 0` check of `FVBL2a` and `R = 20` radius foil check of
    `FVBL3b`. -/
theorem kat2_degenerate_zero_proxy_and_radius20_foil (t : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (fun _ ↦ 2)
      ((∅ : Set (Link4D (fun _ ↦ 2) → SU2Group)).indicator
        fun _ ↦ Real.exp (t * (0 : ℝ))) ≤
      Real.exp ((1 / 2) * (0 : ℝ) * t ^ 2) ∧
    ((20 : ℝ)⁻¹) ^ 6 < (1 / 364 : ℝ) * ((20 : ℝ)⁻¹) ^ 4 := by
  set N₂ : Fin 4 → ℕ := fun _ ↦ 2
  refine ⟨?_, by exact_mod_cast curl_inv_pow6_lt_tent_inv_pow4_above_radius (le_refl 20)⟩
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  refine (ymExpect4D_su2_smallField_freeVarianceProxy_of_mgf (N := N₂)
    (r₀ := Real.pi / 2) (β := 0) (σ_sq := 0) hpi le_rfl le_rfl
    MeasurableSet.empty (fun _ hU ↦ False.elim hU) continuous_const (fun _ _ ↦ rfl)
    (fun s ↦ ?_) t).2
  obtain ⟨_, _, _, _, _, ⟨hZe_pos, _⟩, _⟩ :=
    su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq (N := N₂)
      hpi (le_refl (Real.pi / 2)) (le_refl (0 : ℝ))
  simp only [mul_zero, Real.exp_zero, mul_one, zero_mul]
  unfold su2ConvexWilsonPartition4D at hZe_pos ⊢
  rw [div_self hZe_pos.ne']

/-- `K3`: All-radius `1 ≤ R` tent `ℓ²` bound at `C_W = 1`. -/
theorem kat3_tent_l2_all_radii {R : ℕ} (hR : 1 ≤ R) :
    ∑ _x ∈ boxZ4 R, ((1 : ℝ) / (R : ℝ) ^ 4) ^ 2 ≤ 81 * ((R : ℝ)⁻¹) ^ 4 := by
  have h := (tentProfile_l2_le_inv_pow4 hR (fun _ ↦ (1 : ℝ) / (R : ℝ) ^ 4)
    (fun _ _ ↦ by
      have hpos : (0 : ℝ) ≤ 1 / (R : ℝ) ^ 4 := by positivity
      rw [abs_of_nonneg hpos])).1
  simpa only [one_pow, mul_one] using h


end Aperanton.SU2FreeVarianceProxyDipoleProbe
