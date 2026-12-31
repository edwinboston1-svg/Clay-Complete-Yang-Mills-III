/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

/-!
# Forged Control 4 (Lattice-Measure `ymExpect4D SU2Group` Control Weakening `0 ≤ M_c` in `UCDC5`)

Must FAIL with a single Lean type error on bare 4D Wilson `ymExpect4D SU2Group (cube4 2)`.
-/

set_option autoImplicit false

namespace Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged4

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

private lemma forged4_su2_weak_mc
    {M_c : ℝ} (hMc_weak : -1 ≤ M_c)
    (hbd : ∀ (_i : Fin 2) (_U : Link4D (cube4 2) → SU2Group),
      (0 : ℝ) ≤ M_c * Real.exp ((1 / 2) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 2 (cube4 2)
      (fun _U ↦ ∏ _i : Fin 2, (0 : ℝ)) ≤
      M_c ^ 2 * Real.exp ((1 / 2) * ∑ _i : Fin 2, (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) :=
  (ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness.1
    (continuous_charPlaq SU2Group su2FundRep) 2 (fun _ _ ↦ (0 : ℝ))
    (fun _ ↦ measurable_const) (fun _ _ ↦ le_rfl) (M_c := M_c) hMc_weak
    (fun _ ↦ 1) (fun _ ↦ 1) hbd).2

end Aperanton.UVCappedDyadicCollarSubGaussianMGF4DForged4
