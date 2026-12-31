/-
  SU2PinnedCasimirProbe.lean -- POSITIVE KNOWN ANSWERS (`K1`–`K4`) AND AXIOM PRINT FOR
  `SU2PinnedCharacterPositivityAndCasimirStiffness4D`.
-/
import Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D

namespace SU2PinnedCasimirProbe

noncomputable section

private lemma zAxis_unit : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num

private lemma xAxis_unit : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num

/-- **K1:** At `β_pin = 0`, `su2PinnedStiffness4D = 0` and `1 - Z_pin(su2NegOne)/Z_pin(1) = 0`. -/
theorem k1_beta_pin_zero_stiffness_and_twist
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) :
    su2PinnedStiffness4D β 0 N zAxis_unit = 0 ∧
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β 0 N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β 0 N 1 = 0 := by
  constructor
  · unfold su2PinnedStiffness4D su2PinCurrentObs
    simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), sub_self, mul_zero,
      MeasureTheory.integral_zero, zero_div]
  · have hZ := wilsonPartition4D_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) β N
    rw [pinnedHolonomyZ4D_beta_pin_zero, pinnedHolonomyZ4D_beta_pin_zero,
      div_self hZ.ne', sub_self]

/-- **K2:** Every `SU(2)` spin weight `w_m ≥ 0` on the concrete `4⁴` torus (`n = 2`), and axis
    isotropy equates the `x`-axis and `z`-axis pinned partition functions at every angle `t`. -/
theorem k2_spinWeight_nonneg_and_isotropy (β β_pin t : ℝ) :
    (∀ m : ℕ, 0 ≤ su2PinnedSpinWeight β β_pin (fun _ ↦ 4) m) ∧
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4)
        (su2AxisGroup xAxis_unit t) =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4)
        (su2AxisGroup zAxis_unit t) :=
  ⟨su2PinnedSpinWeight_nonneg (n := 2) rfl (by norm_num) (show 2 ≤ 4 by norm_num) β β_pin,
   su2PinnedHolonomyZ_axis_indep (show 2 ≤ 4 by norm_num) β β_pin xAxis_unit zAxis_unit t⟩

/-- **K3:** Applying `SPCP4` (`su2_ymExpect4D_pinned_twist_le_two_stiffness`) at `β_pin = 0` with
    `κ₀ = 0` yields `1 - ymExpect4D ... su2NegOne / ymExpect4D ... 1 ≤ 0`. -/
theorem k3_ymExpect4D_zero_pin_bound (β : ℝ) :
    let s₀ := charPlaq SU2Group su2FundRep
    let pinObs (g : SU2Group) : (Link4D (fun _ ↦ 4) → SU2Group) → ℝ := fun U ↦
      posHalfPinWeight s₀ 0 g (reflLinkConfig0 U) * posHalfPinWeight s₀ 0 1 U
    1 - ymExpect4D SU2Group s₀ β (fun _ ↦ 4) (pinObs su2NegOne) /
        ymExpect4D SU2Group s₀ β (fun _ ↦ 4) (pinObs 1) ≤ 0 := by
  intro s₀ pinObs
  have h := (su2_ymExpect4D_pinned_twist_le_two_stiffness (N := fun _ ↦ 4) (n := 2)
    rfl (by norm_num) (show 2 ≤ 4 by norm_num) β 0 zAxis_unit).2 (κ₀ := 0) (by
      unfold su2PinCurrentObs
      simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self, mul_zero]
      have hz0 : ymExpect4D SU2Group s₀ β (fun _ ↦ 4) (fun _ ↦ (0 : ℝ)) = 0 :=
        ymExpect4D_const SU2Group (continuous_charPlaq SU2Group su2FundRep) β (fun _ ↦ 4) 0
      rw [hz0])
  dsimp only [s₀, pinObs] at h ⊢
  linarith

/-- **K4:** Finite-chord bound `SPCP2b` instantiated at `h = 1 / 2` and unconditional Casimir
    stiffness bound `SPCP3b` on `4⁴`. -/
theorem k4_chord_half_and_casimir_on_4torus (β β_pin : ℝ) :
    ((1 - Real.cos (1 / 2)) *
        (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4)
            su2NegOne /
          pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) 1) ≤
      2 * (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4)
            (su2AxisGroup zAxis_unit (1 / 2)) /
          pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) 1)) ∧
    (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4)
          su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) 1 ≤
      2 * su2PinnedStiffness4D β β_pin (fun _ ↦ 4) zAxis_unit) :=
  ⟨su2_pinned_chord_bound (n := 2) rfl (by norm_num) (show 2 ≤ 4 by norm_num) β β_pin zAxis_unit
      (by norm_num) le_rfl,
   su2_pinned_casimir_stiffness_bound_50_3_d (n := 2) rfl (by norm_num) (show 2 ≤ 4 by norm_num)
      β β_pin zAxis_unit⟩


end

end SU2PinnedCasimirProbe
