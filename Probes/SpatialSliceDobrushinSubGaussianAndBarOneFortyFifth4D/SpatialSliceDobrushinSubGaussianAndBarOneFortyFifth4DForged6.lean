import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged6

open Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

-- Forged 6 (written 2026-12-02): the open HYPOTHESIS `hcum_131` is bent and handed to the module's
-- own row, the one that ends at (UNB). `ratio_bar45_descent_to_sixteen_cold80` asks the sum of
-- the step errors of the contract along every active prefix at most `131 / 6300`; here it is
-- asked only at most `1 / 30`. The contract and the base window are as the row asks them. The
-- unbent copy is `unbent_forged5_forged6` of the second positive text.
theorem forged_unb_from_a_cumulative_step_error_of_one_thirtieth
    {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract su3IsCompactConnectedSimpleLieGroup.carrier
      b β_floor β_UV)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase700 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ ≤ 1 / 700)
    (hcum_bent : ∀ (β : ℝ), β_floor ≤ β → ∀ (r₀ : ℕ),
      (∀ k < r₀, β_UV < iterRatioCoupling S β k) →
      (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k)) ≤ 1 / 30) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (@ratio_bar45_descent_to_sixteen_cold80
    SU3Group inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su3IsCompactConnectedSimpleLieGroup.repDim
    su3IsCompactConnectedSimpleLieGroup.carrier
    b β_floor β_UV S M₀ hM₀ hbase700 hcum_bent).2

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Forged6
