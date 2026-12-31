import Aperanton.ThreeQuarterEntropyAndVirialSlack4D

set_option autoImplicit false

open Aperanton.ThreeQuarterEntropyAndVirialSlack4D

noncomputable section

-- Forged2 (exponent upper-endpoint forgery on `entropy_le_rpow_finset`):
-- Weakens `α < 1` to `α ≤ 1` (genuinely false at `α = 1`, where RHS `log(S / S) = 0`).
theorem forged2_rpow_alpha_le_one {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) {α : ℝ} (hα0 : 0 < α) (hα1_forged : α ≤ 1) :
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      (1 / (1 - α)) * (∑ i ∈ t, w i) *
        Real.log ((∑ i ∈ t, w i ^ α) / ∑ i ∈ t, w i) :=
  entropy_le_rpow_finset t w hw hα0 hα1_forged

end
