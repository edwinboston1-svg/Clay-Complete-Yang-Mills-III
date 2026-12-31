import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged5

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ColdPairTail4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

-- Forged 5 (written 2026-12-02): THE COLD-BOX HYPOTHESIS `hcold₁` of `BACV3c` is bent and
-- handed to the module's own row. The row asks the bar `1 / 80` at every point of the
-- schedule; here the bar `1 / 75` is asked there. Every other clause is as the row asks it.
-- The unbent copy is `unbent_forged3_5` of the second positive text.
theorem forged_macroTop_var_tendsto_zero_from_the_bar_one_seventy_fifth
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_sc m)
    (hcold₁_bent : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
        (β_sc m) (dyadicConfBase 8 m) ≤ 1 / 75) :
    Tendsto (fun m : ℕ ↦
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
        (β_sc m) (cube4 (twoLoopTorusSide 8 K m))
        (fun U ↦ (boxAveragedCubeField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
            (macroCubeSites4D (twoLoopTorusSide 8 K m) (twoLoopTorusSide 8 K m / 16) 0) U -
          fieldMean (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
            (β_sc m) (cube4 (twoLoopTorusSide 8 K m))
            (plaqCubeCellField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq)) ^ 2))
      atTop (𝓝 0) :=
  @cold_macroTop_boxAveraged_var_tendsto_zero (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 (sunFaithfulGaugeCarrier 2 le_rfl) 8 inferInstance K hK_top β_sc hβ_pos hcold₁_bent

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged5
