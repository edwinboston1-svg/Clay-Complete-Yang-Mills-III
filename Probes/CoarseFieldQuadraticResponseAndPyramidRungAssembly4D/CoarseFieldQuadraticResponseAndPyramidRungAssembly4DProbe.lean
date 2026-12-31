/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D

section Probe

noncomputable def su2Lie : IsCompactConnectedSimpleLieGroup SU2Group :=
  sunIsCompactConnectedSimpleLieGroup 2 (by decide)

theorem probe_localCarrierLogRadius_pos :
    0 < localCarrierLogRadius su2Lie :=
  (localCarrierLogRadius_props su2Lie).1

theorem probe_card_boxPlaqs4D_zero :
    (boxPlaqs4D 4 0 (0 : Site4D (cube4 4))).card ≤ 6 := by
  simpa using card_boxPlaqs4D_le 4 0 (0 : Site4D (cube4 4))

theorem probe_unitary_plaqDeficit_one :
    (((2 : ℕ) : ℝ) - (Matrix.trace ((1 : Matrix.unitaryGroup (Fin 2) ℂ) * 1).1).re) = 0 := by
  have h := unitary_plaqDeficit_mul_eq (1 : Matrix.unitaryGroup (Fin 2) ℂ) 1
  have h1 : (Matrix.trace (1 : Matrix.unitaryGroup (Fin 2) ℂ).1).re = ((2 : ℕ) : ℝ) := by
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = ((2 : ℕ) : ℝ)
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hz : ((1 : Matrix.unitaryGroup (Fin 2) ℂ).1 - 1) = 0 := sub_self _
  rw [h, h1, hz, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.trace_zero, Complex.zero_re]
  ring

theorem probe_quartic_sixteenth_vs_fourth :
    ((15 : ℝ) ^ 4 * (1 / 16 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 4) ∧
    ((4 : ℝ) ^ 2 ≤ ((2 ^ 2 * (3 + 1) - 1 : ℕ) : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 2) := by
  have h := quarticScale_mul_sixteenthPow_bounded_vs_fourthPow_unbounded
    (R' := 3) (by decide)
  exact ⟨by simpa [show ((3 : ℝ) + 1) = 4 by norm_num] using h.1 (r := 1) (R := 15) (by decide),
    h.2 1⟩

#print axioms probe_localCarrierLogRadius_pos
#print axioms probe_card_boxPlaqs4D_zero
#print axioms probe_unitary_plaqDeficit_one
#print axioms probe_quartic_sixteenth_vs_fourth

end Probe
