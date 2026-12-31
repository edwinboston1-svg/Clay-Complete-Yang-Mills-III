import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged5

open Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

-- Forged 5 (written 2026-12-02): a HYPOTHESIS on `swapDefect4D` is bent and handed to the module's
-- own row, the one that ends at (UNB). `ratio_bar45_descent_to_sixteen_cold80` asks the base
-- window `[β_floor, β_UV]` under the bar `1 / 700` at the side `M₀`; here it is only under the
-- plain bar `1 / 80`. The contract and the bound on the cumulative step error are as the row asks
-- them. The unbent copy is `unbent_forged5_forged6` of the second positive text.
theorem forged_unb_from_a_base_window_at_the_plain_bar
    {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract su3IsCompactConnectedSimpleLieGroup.carrier
      b β_floor β_UV)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase_bent : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ ≤ 1 / 80)
    (hcum_131 : ∀ (β : ℝ), β_floor ≤ β → ∀ (r₀ : ℕ),
      (∀ k < r₀, β_UV < iterRatioCoupling S β k) →
      (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k)) ≤ 131 / 6300) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (@ratio_bar45_descent_to_sixteen_cold80
    SU3Group inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su3IsCompactConnectedSimpleLieGroup.repDim
    su3IsCompactConnectedSimpleLieGroup.carrier
    b β_floor β_UV S M₀ hM₀ hbase_bent hcum_131).2

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged5
