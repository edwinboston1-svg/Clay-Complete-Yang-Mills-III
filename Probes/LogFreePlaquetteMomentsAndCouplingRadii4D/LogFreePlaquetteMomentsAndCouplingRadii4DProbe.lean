/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe (`Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DProbe`)

Exercises `LFPM1`–`LFPM4` on concrete `SU2Group` and `SUNGroup 2` (`cube4 4` and the two-loop
schedule), feeding the unconditional reflection-plane Gaussian domination bounds
`su2_exp_plaquette_deficit_le_exp50_4D` (`GD3b`) and `sun_exp_plaquette_deficit_le_exp25nsq_4D`
(`GD3d`) directly into `LFPM1`–`LFPM4` with zero `hexp` / `hexp_even` hypotheses
(`§9BC.1`–`§9BC.2`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.CarrierSmallBallRate4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

private lemma su2_even_cube_exp50 {n M : ℕ} [NeZero M] (hn : 2 ≤ n) (hM : M = 2 * n)
    {θ β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (p : Plaquette4D (cube4 M)) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 M)
      (fun U ↦ Real.exp (θ * β *
        (charPlaq SU2Group su2FundRep 1 -
          charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤ Real.exp 50 := by
  have h3 : ∀ a b : Fin 4, ∃ ρ : Fin 4, ρ ≠ a ∧ ρ ≠ b := by decide
  obtain ⟨ρ, hρ1, hρ2⟩ := h3 p.2.1.1 p.2.1.2
  have hs1_eq : charPlaq SU2Group su2FundRep 1 = 2 :=
    (charPlaq_one_dim (G := SU2Group) su2FundRep).trans (by norm_num)
  have hNρ : 2 ≤ cube4 M ρ := by change 2 ≤ M; omega
  have hgd := su2_exp_plaquette_deficit_le_exp50_4D (N := cube4 M) p hM hn hM hn ρ hρ1 hρ2 hNρ
    hβ (mul_pos hθ hβ).le (mul_le_of_le_one_left hβ.le hθ1)
  rwa [hs1_eq]

private lemma sun2_even_cube_exp100 {n M : ℕ} [NeZero M] (hn : 2 ≤ n) (hM : M = 2 * n)
    {θ β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (p : Plaquette4D (cube4 M)) :
    ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 M)
      (fun U ↦ Real.exp (θ * β *
        ((sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq 1 -
          (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      Real.exp 100 := by
  have h3 : ∀ a b : Fin 4, ∃ ρ : Fin 4, ρ ≠ a ∧ ρ ≠ b := by decide
  obtain ⟨ρ, hρ1, hρ2⟩ := h3 p.2.1.1 p.2.1.2
  have hw_eq : (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq =
      charPlaq (SUNGroup 2) (sunFundRep 2) := rfl
  have hs1_eq : charPlaq (SUNGroup 2) (sunFundRep 2) 1 = ((2 : ℕ) : ℝ) :=
    charPlaq_one_dim (G := SUNGroup 2) (sunFundRep 2)
  have hNρ : 2 ≤ cube4 M ρ := by change 2 ≤ M; omega
  have hgd := sun_exp_plaquette_deficit_le_exp25nsq_4D 2 (N := cube4 M) p hM hn hM hn ρ hρ1 hρ2
    hNρ hβ (mul_pos hθ hβ).le (mul_le_of_le_one_left hβ.le hθ1)
  have h100 : (25 : ℝ) * (((2 : ℕ) : ℝ) ^ 2) = 100 := by norm_num
  rw [hw_eq, hs1_eq]
  rwa [h100] at hgd

/-- `LFPM1` & `LFPM2`: Unconditional `SU(2)` plaquette deficit and centered `plaqCubeCellField`
    moments on `cube4 4` at `β = 1 / 2`, `θ = 1 / 3` (`C_exp = exp 50`). -/
theorem probe_lfpm1_and_lfpm2 (p : Plaquette4D (cube4 4)) :
    (3 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp 3 ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) (1 / 2) (cube4 4)
        (fun U ↦ (charPlaq SU2Group su2FundRep 1 -
          charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ^ 2) ≤
      Real.exp 50 * (1 / ((1 / 3 : ℝ) * (1 / 2 : ℝ))) ^ 2 * ((2 : ℕ).factorial : ℝ) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) (1 / 2) (cube4 4)
        (fun U ↦ |plaqCubeCellField (charPlaq SU2Group su2FundRep) 0 U -
          fieldMean (charPlaq SU2Group su2FundRep) (1 / 2) (cube4 4)
            (plaqCubeCellField (charPlaq SU2Group su2FundRep))| ^ 2) ≤
      (2 * Real.exp 50) *
        (1 / (charPlaq SU2Group su2FundRep 1 * (1 / 3 : ℝ) * (1 / 2 : ℝ))) ^ 2 *
        ((2 : ℕ).factorial : ℝ) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hs1_eq : charPlaq SU2Group su2FundRep 1 = 2 :=
    (charPlaq_one_dim (G := SU2Group) su2FundRep).trans (by norm_num)
  have habs : ∀ u : SU2Group, |charPlaq SU2Group su2FundRep u| ≤ charPlaq SU2Group su2FundRep 1 :=
    fun u ↦ by rw [hs1_eq]; exact abs_charPlaq_le_dim SU2Group su2FundRep u
  have hs_le : ∀ u : SU2Group, charPlaq SU2Group su2FundRep u ≤ charPlaq SU2Group su2FundRep 1 :=
    fun u ↦ (le_abs_self _).trans (habs u)
  have hs1_pos : 0 < charPlaq SU2Group su2FundRep 1 := by rw [hs1_eq]; norm_num
  have hexp : ∀ q : Plaquette4D (cube4 4),
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) (1 / 2) (cube4 4)
        (fun U ↦ Real.exp ((1 / 3 : ℝ) * (1 / 2 : ℝ) *
          (charPlaq SU2Group su2FundRep 1 -
            charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)))) ≤ Real.exp 50 :=
    fun q ↦ su2_even_cube_exp50 (n := 2) (M := 4) le_rfl rfl (by norm_num) (by norm_num)
      (by norm_num) q
  exact ⟨monomial_div_factorial_le_exp (by norm_num) 2,
    plaqDeficit_moments_of_const_exp_bound SU2Group hs hs_le (by norm_num) (by norm_num)
      p (hexp p) 2,
    (plaqCubeCell_and_centered_moments_of_const_exp_bound SU2Group hs habs hs1_pos
      (by norm_num) (by norm_num) (Real.exp_pos 50).le hexp 0 (by decide : 1 ≤ 2)).2⟩

/-- `LFPM3a` & `LFPM3b`: Unconditional `SU(2)` annulus (`≤ 4 * exp 50`) and `SUNGroup 2`
    `spanningCutSetGoodEvent4D` (`≤ 4 * exp 100`) MGF bounds on `cube4 4` (zero measure
    hypotheses!). -/
theorem probe_lfpm3_unconditional_su2 {β : ℝ} (hβ : 0 < β) {R : ℕ} (hR : 1 ≤ R)
    {a : ℝ} (ha : 0 ≤ a) (ha_le : 2 * a ≤ 2 * 1 * β)
    (hrange : 2 * (R : ℝ) ^ 4 ≤
      (sunFaithfulGaugeCarrier 2 le_rfl).c_R * 1 * (2 : ℝ) * 1 * β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (fun U ↦ Real.exp (a *
          |annulusCondCentred SU2Group (charPlaq SU2Group su2FundRep) β 4 R
            (plaqCubeCellField (charPlaq SU2Group su2FundRep)) 0 U|)) ≤
      4 * Real.exp 50 ∧
    ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (cube4 4)
        (Set.indicator
          (spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) (1 / 10) 4 R)
          (fun U ↦ Real.exp ((((sunFaithfulGaugeCarrier 2 le_rfl).c_R * 1)⁻¹ *
            (R : ℝ) ^ 4) *
            |annulusCondCentred (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
              β 4 R (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq)
              0 U|))) ≤
      4 * Real.exp 100 := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hs1_eq : charPlaq SU2Group su2FundRep 1 = 2 :=
    (charPlaq_one_dim (G := SU2Group) su2FundRep).trans (by norm_num)
  have habs : ∀ u : SU2Group, |charPlaq SU2Group su2FundRep u| ≤ charPlaq SU2Group su2FundRep 1 :=
    fun u ↦ by rw [hs1_eq]; exact abs_charPlaq_le_dim SU2Group su2FundRep u
  have hs1_pos : 0 < charPlaq SU2Group su2FundRep 1 := by rw [hs1_eq]; norm_num
  have hexp4 : ∀ q : Plaquette4D (cube4 4),
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (fun U ↦ Real.exp ((1 : ℝ) * β *
          (charPlaq SU2Group su2FundRep 1 -
            charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)))) ≤ Real.exp 50 :=
    fun q ↦ su2_even_cube_exp50 (n := 2) (M := 4) le_rfl rfl zero_lt_one le_rfl hβ q
  have ha_le' : 2 * a ≤ charPlaq SU2Group su2FundRep 1 * 1 * β := by rwa [hs1_eq]
  exact ⟨annulus_expMoment_le_four_mul_of_const_exp_bound SU2Group hs habs hs1_pos
      zero_lt_one hβ (Real.one_le_exp (by norm_num)) hexp4 hR ha ha_le',
    spanningCutSet_mgf_pure_linear_beta_radii (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl)
      (1 / 10) zero_lt_one zero_lt_one hβ (Real.one_le_exp (by norm_num)) le_rfl 4
      (fun q ↦ sun2_even_cube_exp100 (n := 2) (M := 4) le_rfl rfl zero_lt_one le_rfl hβ q)
      hR hrange⟩

/-- `LFPM4`: Feeding `sun_exp_plaquette_deficit_le_exp25nsq_4D 2` directly into
    `coldPair_mgf_of_radii_above_pure_linear_beta` on `SUNGroup 2` (`2 ≤ M₁`, zero `hexp_even`!). -/
theorem probe_lfpm4_sun2_schedule
    (hlarge : ∀ (M₁ : ℕ) [NeZero M₁], 2 ≤ M₁ → ∀ (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 0 < β →
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
        (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ (1 / 16 : ℝ) * (dyadicConfBase M₁ m : ℝ) →
        (sunFaithfulGaugeCarrier 2 le_rfl).c_R * 1 * (2 : ℝ) * 1 * β < 2 * (R : ℝ) ^ 4 →
        ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
          (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator
            (spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) (1 / 10)
              (twoLoopTorusSide M₁ K m) R)
            (fun U ↦ Real.exp ((((sunFaithfulGaugeCarrier 2 le_rfl).c_R * 1)⁻¹ *
              (R : ℝ) ^ 4) *
              |annulusCondCentred (SUNGroup 2)
                (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
                (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq)
                0 U|))) ≤ 4 * Real.exp 100)
    (M₁ : ℕ) [NeZero M₁] (hM₁ : 2 ≤ M₁) (K : ℕ → ℕ) (m : ℕ) (β : ℝ) (hβ : 0 < β)
    (hcold : swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
      (dyadicConfBase M₁ m) ≤ 1 / 80)
    (R : ℕ) (hR1 : 1 ≤ R) (hRη : (R : ℝ) ≤ (1 / 16 : ℝ) * (dyadicConfBase M₁ m : ℝ)) :
    ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
      (cube4 (twoLoopTorusSide M₁ K m))
      (Set.indicator
        (spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) (1 / 10)
          (twoLoopTorusSide M₁ K m) R)
        (fun U ↦ Real.exp ((((sunFaithfulGaugeCarrier 2 le_rfl).c_R * 1)⁻¹ *
          (R : ℝ) ^ 4) *
          |annulusCondCentred (SUNGroup 2)
            (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
            (twoLoopTorusSide M₁ K m) R
            (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq)
            0 U|))) ≤ 4 * Real.exp 100 :=
  coldPair_mgf_of_radii_above_pure_linear_beta (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl)
    (1 / 10) zero_lt_one zero_lt_one (Real.one_le_exp (by norm_num)) le_rfl
    (fun n M _ hn hM {b} hb p ↦ sun2_even_cube_exp100 hn hM zero_lt_one le_rfl hb p)
    hlarge M₁ hM₁ K m β hβ hcold R hR1 hRη

end Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DProbe
