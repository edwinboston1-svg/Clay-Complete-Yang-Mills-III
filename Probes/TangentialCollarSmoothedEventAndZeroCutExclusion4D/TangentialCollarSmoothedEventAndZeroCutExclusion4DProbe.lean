/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

/-!
# Positive Probe for `Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D`

Exercises `TCSE1`–`TCSE4` concretely on `SU(2)` at `M = 16, r = 2, δ_col = 1`.

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

/-- Concrete `SU(2)` verification of `TCSE4` at `M = 16, r = 2, δ_col = 1`. -/
theorem probe_su2_landau_collar_cutoff_exclusion :
    (∀ e : Link4D (cube4 16), 2 * 2 + 3 ≤ torusInfDist 16 0 e.1 →
      collarCutoffConfig4D 16 (2 * 2) 0 (su2LandauCollarFoil4D 16) e = 1) ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) 16 2
      (collarCutoffConfig4D 16 (2 * 2) 0 (su2LandauCollarFoil4D 16)) = 4 ∧
    collarCutoffConfig4D 16 (2 * 2) 0 (su2LandauCollarFoil4D 16) ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) 1 16 2 := by
  have h := su2LandauCollarFoil_cutoff_refused_by_tangentialCollar
    (M := 16) (r := 2) (δ_col := 1) (by decide) (by decide) (by norm_num)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-- Concrete `SU(2)` Markov complement bound (`TCSE3a`) at `M = 16, r = 2, δ_col = 1`. -/
theorem probe_tcse3a_su2_markov (β : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 16)
        ((smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) 1 16 2)ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 16)
        (smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) 16 2) / 1 := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hs_le : ∀ g : SU2Group, charPlaq SU2Group su2FundRep g ≤ charPlaq SU2Group su2FundRep 1 :=
    fun g ↦ by
      have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
        simpa using Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim su2FundRep
      rw [h1]
      exact (le_abs_self _).trans (abs_charPlaq_le_dim SU2Group su2FundRep g)
  exact smoothedTangentialCollar_markov_compl_le SU2Group hs hs_le β
    (by norm_num : (0 : ℝ) < 1) (by decide : 4 * 2 + 3 ≤ 16)

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DProbe
