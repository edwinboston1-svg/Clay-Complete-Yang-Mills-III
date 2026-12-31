import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DProbe2

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ColdPairTail4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks `r ≤ L` for `2 * r + 1 ≤ L`).
theorem unbent_forged1
    {L r : ℕ} [NeZero L] (hrL : 2 * r + 1 ≤ L) (z : Site4D (cube4 L)) :
    (macroCubeSites4D L r z).card = (2 * r + 1) ^ 4 ∧
      (macroCubeSites4D L r z).Nonempty :=
  @macroCubeSites4D_card L r inferInstance hrL z

-- The unbent copy of `Forged2` (the control asks `Q.card ≤ 256` for `Q.Nonempty`).
theorem unbent_forged2
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    (Q : Finset (Site4D (cube4 4))) (hQ : Q.Nonempty) :
    ymExpect4D SU2Group s β (cube4 4) (boxAveragedCubeField s Q) =
      fieldMean s β (cube4 4) (plaqCubeCellField s) :=
  @ymExpect4D_boxAveragedCubeField_eq_fieldMean SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (cube4 4) inferInstance s hs β Q hQ

-- The unbent copy of `Forged3` (the control asks `∀ m, 1 ≤ K m` for `Tendsto K atTop atTop`)
-- and of `Forged5` (the control asks the cold bar `1 / 75` for `1 / 80`): `BACV3c`, the row
-- of the module that takes a cold box at every point of the schedule, kept whole.
theorem unbent_forged3_5
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_pos : ∀ m : ℕ, 0 < β_sc m)
    (hcold₁ : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
        (β_sc m) (dyadicConfBase 8 m) ≤ 1 / 80) :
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
    2 (sunFaithfulGaugeCarrier 2 le_rfl) 8 inferInstance K hK_top β_sc hβ_pos hcold₁

-- The unbent copy of `Forged4` (the control asks the bar `1` for `1 / 80`).
theorem unbent_forged4
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 80)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    {Q : Finset (Site4D (cube4 (2 * M)))} (hQ : Q.Nonempty) :
    ymExpect4D SU2Group (charPlaq SU2Group R) β (cube4 (2 * M))
        (fun U ↦ (boxAveragedCubeField (charPlaq SU2Group R) Q U -
          fieldMean (charPlaq SU2Group R) β (cube4 (2 * M))
            (plaqCubeCellField (charPlaq SU2Group R))) ^ 2) ≤
      (8192 + ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        (64000000 * (N₀ : ℝ) ^ 4 +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) / (Q.card : ℝ) :=
  @cold_boxAveragedCubeField_var_le_inv_card SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N₀ hN₀ hcold k hk M inferInstance hM hM4 Q hQ

-- The unbent copy of `Forged6` (the control asks `β ≤ 1 / (43 * d)` for `β ≤ 1 / (430 * d)`):
-- `BACV4`, the row of the module with no hypothesis but the strong-coupling window, kept
-- whole for every non-abelian carrier of the kernel's SU(2).
theorem unbent_forged6 {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier SU2Group d) {β : ℝ}
    (hβ0 : 0 < β) (hβle : β ≤ 1 / (430 * (d : ℝ)))
    (k : ℕ) (hk : 1 ≤ k)
    {Q : Finset (Site4D (cube4 (2 * (2 ^ k * 16))))} (hQ : Q.Nonempty) :
    ymExpect4D SU2Group C.wilsonPlaq β (cube4 (2 * (2 ^ k * 16)))
        (fun U ↦ (boxAveragedCubeField C.wilsonPlaq Q U -
          fieldMean C.wilsonPlaq β (cube4 (2 * (2 ^ k * 16)))
            (plaqCubeCellField C.wilsonPlaq)) ^ 2) ≤
      (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64000000 * (16 : ℝ) ^ 4 +
          4 * ((2 * (2 ^ k * 16) : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) /
        (Q.card : ℝ) :=
  @unconditional_boxAveraged_var_inv_card_4D SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    d C β hβ0 hβle k hk Q hQ

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3_5
#print axioms unbent_forged4
#print axioms unbent_forged6

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DProbe2
