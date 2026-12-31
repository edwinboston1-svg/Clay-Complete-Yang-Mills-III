/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedTwoCutoffAndExponent4D

/-!
# Verification Probe (`k1`–`k4`) for `Aperanton.IntegratedTwoCutoffAndExponent4D`
-/

set_option autoImplicit false

namespace Aperanton.IntegratedTwoCutoffAndExponent4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UniqueCauchyLimitAndFlow4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IntegratedTwoCutoffAndExponent4D

noncomputable section

/-- `k1`: Concrete `SU2Group` `linkHaar4D SU2Group (cube4 2)` signed mandatory-cover zero-crossing
    (`Ξ_{w_sign}({0}) = 0`) and finite integrated comparison bound `≤ Real.exp 1 - 1` at `β = 2`. -/
theorem k1_su2_cube2_signedCover_zeroCrossing_and_bound :
    let x₀ : Site4D (cube4 2) := 0
    let x₁ : Site4D (cube4 2) := Function.update (0 : Site4D (cube4 2)) 0 1
    let w_base : Finset (Site4D (cube4 2)) → ℝ := fun γ ↦ if γ = {x₀} then 1 else 0
    let w_sign : Finset (Site4D (cube4 2)) → ℝ :=
      fun γ ↦ if γ = {x₀} then 1 else if γ = {x₀, x₁} then -1 else 0
    let X : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦
      ∑ p : Plaquette4D (cube4 2),
        (2 : ℝ) * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
    let Z₀ := wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) 2 (cube4 2)
    mandatoryCoverSum4D (cube4 2) {x₀} w_sign = 0 ∧
    (∫ U, Real.exp (X U) *
        |mandatoryCoverSum4D (cube4 2) {x₀} w_sign - mandatoryCoverSum4D (cube4 2) {x₀} w_base|
        ∂(linkHaar4D SU2Group (cube4 2))) / Z₀ ≤ Real.exp 1 - 1 :=
  ⟨integratedTwoCutoff_exponent_and_signedCover_foils.2.2.2.1,
    (integratedTwoCutoff_exponent_and_signedCover_foils.2.2.2.2 2).2⟩

/-- `k2`: Concrete non-power-of-two even length `2 * 3 = 6` instantiation of
    `seamRP_chessboard_1d_even_le`. -/
theorem k2_seamRP_1d_even_six
    (E : (ZMod (2 * 3) → ℝ) → ℝ)
    (hE_nn : ∀ g, 0 ≤ E g)
    (hE_shift : ∀ (g : ZMod (2 * 3) → ℝ) (s : ZMod (2 * 3)), E (fun j ↦ g (j + s)) = E g)
    (hE_seam : ∀ g : ZMod (2 * 3) → ℝ,
      (E g) ^ 2 ≤
        E (fun j ↦ if j.val < 3 then g j else g (((2 * 3 - 1 - j.val : ℕ) : ZMod (2 * 3)))) *
        E (fun j ↦ if j.val < 3 then g (((2 * 3 - 1 - j.val : ℕ) : ZMod (2 * 3))) else g j))
    (F : ZMod (2 * 3) → ℝ) :
    E F ≤ ∏ j : ZMod (2 * 3), (E (fun _ ↦ F j)) ^ ((1 : ℝ) / ((2 * 3 : ℕ) : ℝ)) :=
  seamRP_chessboard_1d_even_le (n := 3) (by decide) E hE_nn hE_shift hE_seam F

/-- `k3`: Concrete 4D `θ = 5 / 4 < 1 + (2 - 1 / 2) / 4 = 11 / 8 < 3 / 2` exponent witness
    producing `ρ > 0` with `5 / 4 < 1 + ρ` and `4 * ρ < 3 / 2`. -/
theorem k3_fourDim_exponent_five_fourths :
    ∃ ρ : ℝ, 0 < ρ ∧ (5 / 4 : ℝ) < 1 + ρ ∧ (4 : ℝ) * ρ < 3 / 2 := by
  obtain ⟨⟨ρ, hρ, h1, h2, _⟩, _, _⟩ :=
    fourDim_exponent_threshold_exists_rho (d := 4) (κ := 3 / 2) (θ := 5 / 4)
      (by decide) (by norm_num) (by norm_num)
  exact ⟨ρ, hρ, h1, by norm_num at h2; exact h2⟩

/-- `k4`: Sharp borderline `θ = 3 / 2` obstruction from `ITCE4`. -/
theorem k4_borderline_three_halves_refused :
    ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ (3 / 2 : ℝ) < 1 + ρ ∧ 4 * ρ < 2 :=
  integratedTwoCutoff_exponent_and_signedCover_foils.1

end

end Aperanton.IntegratedTwoCutoffAndExponent4DProbe
