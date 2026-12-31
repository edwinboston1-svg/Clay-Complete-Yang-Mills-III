/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

/-!
# Positive Probe (`ETCM1`–`ETCM4`) for `Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D`

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

/-- Concrete `SU(2)` (`M = 16, r = 2`) instantiation of `ETCM1a` and `ETCM4b` (`§9AU` foil). -/
theorem probe_su2_evenThinCollar_card_and_cutoff_refusal :
    (evenThinCollarPlaqSet4D 16 2).card = 8 ∧
    (∀ e : Link4D (cube4 16), 2 * 2 + 3 ≤ torusInfDist 16 0 e.1 →
      su2EvenCollarCutoffFoil4D 16 2 e = 1) ∧
    su2EvenCollarCutoffFoil4D 16 2 ∉
      evenThinCollarGoodEvent4D su2FaithfulCarrierETCM 1 16 2 := by
  have hcard : (evenThinCollarPlaqSet4D 16 2).card = 2 ^ 3 :=
    card_evenThinCollarPlaqSet4D (M := 16) (r := 2) (by decide)
  have href := su2EvenCollarCutoffFoil_refused_by_evenThinCollar
    (M := 16) (r := 2) (by decide) (by decide)
  exact ⟨by omega, href.1, href.2.2 (by norm_num : (1 : ℝ) ≤ 4)⟩

/-- Concrete `SU2Group` tail rate witness (`ETCM2b`) and sub-ballistic MGF tail (`ETCM3`). -/
theorem probe_etcm2_etcm3_su2
    {K : ℕ → ℕ} (hK : Filter.Tendsto K Filter.atTop Filter.atTop)
    {β_sc : ℕ → ℝ} (hβ : Filter.Tendsto β_sc Filter.atTop Filter.atTop) :
    (∃ C_rate : ℝ, 0 < C_rate) ∧
    (∀ᶠ m : ℕ in Filter.atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      (R : ℝ) ≤ (1 : ℝ) * 1 / 4 * β_sc m →
      ymExpect4D SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
        (cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide 1 K m))
        (((⋂ j ∈ Finset.range
              (Aperanton.NestedBallMartingaleMGFAndShellVariance4D.dyadicStepsTo R hR
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide 1 K m / 8)),
            evenThinCollarGoodEvent4D su2FaithfulCarrierETCM 1
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide 1 K m)
              (2 ^ j * R))ᶜ).indicator fun U ↦
          Real.exp (((1 : ℝ)⁻¹ * (R : ℝ) ^ 4) *
            |Aperanton.UVCompositeOperatorLocalization4D.ballCondExpect SU2Group
              su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide 1 K m) R 0
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField
                su2FaithfulCarrierETCM.wilsonPlaq 0) U -
              Aperanton.ClaySpecLatticeVariance4D.fieldMean
                su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                (cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide 1 K m))
                (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField
                  su2FaithfulCarrierETCM.wilsonPlaq)|)) ≤ 1) := by
  obtain ⟨C_rate, hC_pos, _⟩ :=
    evenThinCollarGoodEvent4D_compl_prob_le_evenBox su2FaithfulCarrierETCM
  exact ⟨⟨C_rate, hC_pos⟩,
    evenThinCollar_subBallistic_badTail_eventually_le_one su2FaithfulCarrierETCM
      (M₁ := 1) (δ_col := 1) (C_sh := 1) zero_lt_one zero_lt_one hK hβ⟩

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DProbe
