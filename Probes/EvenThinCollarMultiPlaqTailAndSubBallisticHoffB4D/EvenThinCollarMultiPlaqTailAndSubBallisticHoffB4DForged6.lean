import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged6

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

-- Forged 6 (written 2026-12-02): ONE HYPOTHESIS of `ETCM2b` is bent and handed to the module's
-- own row. The row gives the tail of the collar event at every coupling `1 ≤ β`; here the
-- same bound is claimed at every `0 ≤ β`. Every other clause is as the row asks it. The unbent
-- copy is `unbent_forged6` of the second positive text.
theorem forged_collar_tail_at_every_nonnegative_coupling :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n r : ℕ} [NeZero M], M = 2 * n → 4 * r + 5 ≤ M →
      ∀ {β δ_col : ℝ}, 0 ≤ β →
        ymExpect4D SU2Group su2FaithfulCarrierETCM.wilsonPlaq β (cube4 M)
            ((evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col M r)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (C_rate * β ^ (8 * Module.finrank ℝ su2FaithfulCarrierETCM.lieAlg) *
            Real.exp (-(β * δ_col))) ^ (r ^ 3) := by
  obtain ⟨C_rate, hC_pos, hbound⟩ :=
    evenThinCollarGoodEvent4D_compl_prob_le_evenBox su2FaithfulCarrierETCM
  refine ⟨C_rate, hC_pos, fun {M n r} _ hMn hM {β δ_col} hβ_bent ↦ ?_⟩
  exact hbound hMn hM hβ_bent

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged6
