import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged6

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

-- Forged 6 (written 2026-12-02): the open HYPOTHESIS `hslope_doubled` of `RHFD3c` is bent and
-- handed to the module's own row. The row asks the slope bound of the doubled side at every
-- coupling of the step where its defect is at most `1 / 80`; here it is asked only where the
-- defect is at most `1 / 160`. Every other hypothesis is as the row asks it (the budget `160`
-- included). The unbent copy is `unbent_forged4` of the second positive text.
theorem forged_wide_slope_on_the_smaller_sublevel
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D SU2Group F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget_wide : ∀ m : ℕ, 160 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope_bent : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D SU2Group F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ 1 / 160 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  @hcold_sc_of_doubledFirst_wide_slope SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    F_sc M₀ hM₀ β_sc₀ hβ_sc₀ δβ_sc hδ_sc_lo hcold₀ hstep_nn K hK hbudget_wide hslope_bent

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged6
