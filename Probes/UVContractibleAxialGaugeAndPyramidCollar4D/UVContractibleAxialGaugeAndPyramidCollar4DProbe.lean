/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

set_option autoImplicit false

namespace Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

noncomputable section

/-- `k1`: Concrete `SU(2)` instantiation of `boxAxialGauge4D_plaqLadder_deficit_and_frob_le` on
    `cube4 4` (`R = 2`, `2 + 1 < 4`): on `[0, 2]^4`, `boxAxialGauge4D` bounds the `su2FundRep`
    deficit by `6 * ∑_{p ∈ boxPlaqs4D 4 2 0} (2 - charPlaq)` and trivializes flat links. -/
theorem k1_su2_boxAxialGauge_cube4_four (U : Link4D (cube4 4) → SU2Group)
    (x : Site4D (cube4 4)) (hx : ∀ α : Fin 4, relBoxCoord4D 0 x α ≤ 2) (μ : Fin 4) :
    ((∀ p ∈ boxPlaqs4D 4 2 0, plaquetteHolonomy4D U p = 1) →
      boxAxialGauge4D U 0 (x, μ) = 1) ∧
    ((2 : ℝ) - charPlaq SU2Group su2FundRep (boxAxialGauge4D U 0 (x, μ))) ≤
      6 * ∑ p ∈ boxPlaqs4D 4 2 0,
        ((2 : ℝ) - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := by
  have hb := boxAxialGauge4D_plaqLadder_deficit_and_frob_le (by decide : 2 + 1 < 4)
    su2FundRep U 0 x hx μ
  have h21 : ((2 : ℝ) - charPlaq SU2Group su2FundRep (boxAxialGauge4D U 0 (x, μ))) ≤
      (3 * (2 : ℝ)) * ∑ p ∈ boxPlaqs4D 4 2 0,
        ((2 : ℝ) - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := by
    exact_mod_cast hb.2.1
  exact ⟨hb.1, by linarith only [h21]⟩

/-- `k2`: Concrete 3-variable AM-GM evaluation `|2 * (-3) * 6| * 3 = 108 ≤ 251 = 2³ + 3³ + 6³`. -/
theorem k2_amgm_three_vars :
    |∏ i : Fin 3, (![(2 : ℝ), -3, 6] i)| * (3 : ℝ) ≤
      ∑ i : Fin 3, |![(2 : ℝ), -3, 6] i| ^ 3 ∧
    (∑ i : Fin 3, |![(2 : ℝ), -3, 6] i| ^ 3) = 251 := by
  refine ⟨(real_prod_abs_le_avg_pow (by decide : 1 ≤ 3) ![(2 : ℝ), -3, 6]).1, ?_⟩
  simp [Fin.sum_univ_three]
  norm_num

/-- `k3`: Concrete `SU(2)` instantiation of `su2_flat_toron_contractible_vs_periodic_obstruction`
    on `cube4 2` (`R = 0` trivializes vs `R = 1` periodic Polyakov obstruction). -/
theorem k3_su2_flat_toron_obstruction :
    let U_tor : Link4D (cube4 2) → SU2Group :=
      fun e ↦ if e.2 = 3 then LatticeGaugeModel4D.su2DiagI else 1
    (∀ p : Plaquette4D (cube4 2), plaquetteHolonomy4D U_tor p = 1) ∧
    boxAxialGauge4D U_tor 0 (0, 3) = 1 ∧
    (∀ g : Site4D (cube4 2) → SU2Group,
      ∃ x : Site4D (cube4 2), gaugeTransform4D g U_tor (x, 3) ≠ 1) := by
  have h := su2_flat_toron_contractible_vs_periodic_obstruction
  exact ⟨h.1, h.2.1 3, h.2.2⟩

/-- `k4`: Concrete unitary telescoping bound `deficit_and_frob_prodRangeG_le` at `u _ = 1`,
    `K = 5` on `su2FundRep` (`charPlaq SU2Group su2FundRep 1 = 2`, deficit `= 0`). -/
theorem k4_su2_prodRangeG_identity_zero :
    (∑ i : Fin 2, ∑ j : Fin 2,
        Complex.normSq
          (su2FundRep.ρ (prodRangeG (fun _ ↦ (1 : SU2Group)) 5) i j -
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) = 0 := by
  have hb := (deficit_and_frob_prodRangeG_le su2FundRep (fun _ ↦ (1 : SU2Group)) 5).1
  have hnn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      Complex.normSq
        (su2FundRep.ρ (prodRangeG (fun _ ↦ (1 : SU2Group)) 5) i j -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char
    rw [su2FundRep.ρ_one]
    simp
  simp only [h1, Nat.cast_ofNat, sub_self, Finset.sum_const_zero, mul_zero] at hb
  linarith

end

end Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DProbe
