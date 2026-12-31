import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged5

open Set Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

-- Forged 5 (written 2026-12-02): the open HYPOTHESIS `hev` of `RHFD2e` is bent and handed to the
-- module's own row. The row asks, for all large truncations, a matching of the Gram modes of the
-- slice at the two couplings with `log q₁ ≤ (1 - c_dn) * log q₀` (no gap shrinks by more than the
-- factor `1 - c_dn`); here the gaps may shrink by the factor `1 - 2 * c_dn`. Every other part of
-- the hypothesis is as the row asks it. The unbent copy is `unbent_forged5` of the second
-- positive text.
theorem forged_twoCoupling_step_with_double_shrink
    (R : ContUnitaryRep SU2Group 2) {β₀ β₁ c_dn c_up : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hcdn0 : 0 ≤ c_dn) (hcdn1 : c_dn < 1) (hcup0 : 0 ≤ c_up)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hev_bent : ∀ᶠ K : ℕ in atTop,
      ∃ (i₀ : SliceMode M 2 K) (σ : Equiv.Perm (SliceMode M 2 K)),
        gramModeRatio SU2Group M R β₀ K i₀ = 1 ∧
        gramModeRatio SU2Group M R β₁ K (σ i₀) = 1 ∧
        (∀ i : SliceMode M 2 K, 0 < gramModeRatio SU2Group M R β₁ K (σ i) →
          0 < gramModeRatio SU2Group M R β₀ K i ∧
            Real.log (gramModeRatio SU2Group M R β₁ K (σ i)) ≤
              (1 - 2 * c_dn) * Real.log (gramModeRatio SU2Group M R β₀ K i)) ∧
        (∀ i : SliceMode M 2 K, 0 < gramModeRatio SU2Group M R β₀ K i →
          0 < gramModeRatio SU2Group M R β₁ K (σ i) ∧
            (1 + c_up) * Real.log (gramModeRatio SU2Group M R β₀ K i) ≤
              Real.log (gramModeRatio SU2Group M R β₁ K (σ i)))) :
    exactAxis0Defect SU2Group R β₁ (2 * L) M - exactAxis0Defect SU2Group R β₀ (2 * L) M ≤
      2 * (c_dn / (1 - c_dn)) * exactAxis0Defect SU2Group R β₁ L M +
        c_up * exactAxis0Defect SU2Group R β₀ (2 * L) M :=
  @exactAxis0Defect_twoCoupling_step_le_of_gramModeRatio SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β₀ β₁ c_dn c_up hβ₀ hβ₁ hcdn0 hcdn1 hcup0 L inferInstance M inferInstance hev_bent

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged5
