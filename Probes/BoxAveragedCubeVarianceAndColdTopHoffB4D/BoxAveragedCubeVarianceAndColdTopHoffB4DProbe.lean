/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe for `Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D`

Instantiates `BACV2`–`BACV4` unconditionally on `SU(2)` (`SUNGroup 2`).

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DProbe

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ColdPairTail4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

/-- Concrete unconditional `SU(2)` instantiation of `BACV2a`, `BACV2b`, `BACV3b`, and `BACV4`. -/
theorem probe_su2_unconditional_boxAveraged_var (k : ℕ) (hk : 1 ≤ k) :
    3 / (80 * (16 : ℝ)) ≤ 1 - tailRate 16 ∧
    (3 / 5 : ℝ) ≤ tailRate 16 ^ 12 ∧
    (macroCubeSites4D (2 * (2 ^ k * 16)) 4 0).card = 9 ^ 4 ∧
    ymExpect4D (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
        (1 / 1000) (cube4 (2 * (2 ^ k * 16)))
        (fun U ↦ (boxAveragedCubeField
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
            (macroCubeSites4D (2 * (2 ^ k * 16)) 4 0) U -
          fieldMean (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
            (1 / 1000) (cube4 (2 * (2 ^ k * 16)))
            (plaqCubeCellField
              (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq)) ^ 2) ≤
      (8192 + ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        (64000000 * (16 : ℝ) ^ 4 +
          4 * ((2 * (2 ^ k * 16) : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) /
        (9 ^ 4 : ℝ) := by
  have hM_pos : 0 < 2 * (2 ^ k * 16) := by positivity
  have : NeZero (2 * (2 ^ k * 16)) := ⟨hM_pos.ne'⟩
  have hfit : 2 * 4 + 1 ≤ 2 * (2 ^ k * 16) := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
    omega
  obtain ⟨hcard, hne⟩ := macroCubeSites4D_card (L := 2 * (2 ^ k * 16)) hfit 0
  have hdim : (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim = 2 := rfl
  have hle : (1 / 1000 : ℝ) ≤
      1 / (430 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) := by
    rw [hdim]; norm_num
  have hvar := unconditional_boxAveraged_var_inv_card_4D (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier (by norm_num) hle k hk hne
  have hrhs :
      (8192 +
          ((3 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ) + 2) /
              ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) ^ 2 *
            (64000000 * (16 : ℝ) ^ 4 +
              4 * ((2 * (2 ^ k * 16) : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) /
        ((macroCubeSites4D (2 * (2 ^ k * 16)) 4 0).card : ℝ) =
      (8192 + ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        (64000000 * (16 : ℝ) ^ 4 +
          4 * ((2 * (2 ^ k * 16) : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) /
        (9 ^ 4 : ℝ) := by
    rw [hcard, hdim]; push_cast; norm_num
  exact ⟨one_sub_tailRate_ge (by decide : 0 < 16),
    tailRate_pow_twelve_ge (by decide : 0 < 16), hcard.trans (by norm_num),
    hvar.trans_eq hrhs⟩

/-- Concrete `SU(2)` instantiation of `BACV3c` (`cold_macroTop_boxAveraged_var_tendsto_zero`). -/
theorem probe_su2_macroTop_tendsto_zero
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
  cold_macroTop_boxAveraged_var_tendsto_zero (SUNGroup 2)
    (sunFaithfulGaugeCarrier 2 (by decide)) 8 hK_top hβ_pos hcold₁

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DProbe
