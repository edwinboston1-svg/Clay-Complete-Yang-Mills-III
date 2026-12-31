/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.NestedBallMartingaleMGFAndShellVariance4D`

- `K1`: unconditional `SU2Group` witness on `cube4 8` at radius `2` of `MJ3`
  (`ymExpect4D_exp_abs_annulusCondCentred_le`) for `plaqCubeCellField`.
- `K2`: unconditional `SU2Group` Azuma–Hoeffding martingale MGF bound (`MM2`,
  `ymExpect4D_azuma_hoeffding_ballCondExpect`) on `cube4 4` along the 2-shell dyadic chain
  `1 → 2 → 4`, yielding `≤ exp (4 * t ^ 2)` at every `β` and `t` with zero hypotheses.
- `K3`: unconditional `SU2Group` 2-link outer-collar locality (`CL0` + `CL2`,
  `ballCondExpect_ballIncrement_fn_congr_outerCollar`) on `cube4 8` for shell `1 → 2`.
- `K4`: known arithmetic pin `2 * exp (128 / 255) ≤ 4` (`MM4`) and `SU2Group` instantiation of
  `W2A1` (`coldPair_mgf_of_dyadic_shells_above_coupling`).
-/

set_option autoImplicit false

namespace Aperanton.NestedBallMartingaleMGFAndShellVariance4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

/-- `K1`: unconditional `SU2Group` exponential-moment comparison between `annulusCondCentred` at
    radius `2` on `cube4 8` and the single ball of radius `2`. -/
theorem probe_k1_annulus_exp_le_ball_su2 (β : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ Real.exp (a * |annulusCondCentred SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2
          (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 U|)) ≤
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
        (fun U ↦ Real.exp (a * |ballCondExpect SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
          fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 8)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)|)) :=
  ymExpect4D_exp_abs_annulusCondCentred_le SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β (M := 8) (R := 2)
    (by norm_num) 0
    (continuous_plaqCubeCellField
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 0) ha

/-- `K2`: unconditional `SU2Group` Azuma–Hoeffding reverse-martingale MGF bound on `cube4 4` along
    `r = (1, 2, 4)` (`|ballIncrement| ≤ 2`, `(1 / 2) * (2 ^ 2 + 2 ^ 2) * t ^ 2 = 4 * t ^ 2`). -/
theorem probe_k2_azuma_hoeffding_dyadic_su2 (β t : ℝ) :
    ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 4)
        (fun U ↦ Real.exp (t * (ballCondExpect SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 4 1 0
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) U -
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 4)
            (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0)))) ≤
      Real.exp (4 * t ^ 2) := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  have hs : Continuous s := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hΦ : Continuous (plaqCubeCellField s (0 : Site4D (cube4 4))) :=
    continuous_plaqCubeCellField hs 0
  have hs1 : s 1 = (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) := by
    change charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 = _
    exact charPlaq_one_dim su2IsCompactConnectedSimpleLieGroup.carrier.rep
  have hs1_pos : 0 < s 1 := by
    rw [hs1]
    exact Nat.cast_pos.mpr
      (lt_of_lt_of_le zero_lt_two su2IsCompactConnectedSimpleLieGroup.carrier.two_le_dim)
  have habs : ∀ u : SU2Group, |s u| ≤ s 1 := fun u ↦ by
    rw [hs1]
    change |charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep u| ≤ _
    exact abs_charPlaq_le_dim SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep u
  have hΦ_bdd : ∀ U : Link4D (cube4 4) → SU2Group,
      |plaqCubeCellField s (0 : Site4D (cube4 4)) U| ≤ 1 :=
    abs_plaqCubeCellField_le s habs hs1_pos 0
  have hinc_bdd : ∀ j < 2, ∀ V : Link4D (cube4 4) → SU2Group,
      |ballIncrement SU2Group s β 4 (2 ^ j) (2 ^ (j + 1)) 0 (plaqCubeCellField s 0) V| ≤ 2 :=
    fun j _ V ↦ by
      unfold ballIncrement
      calc |ballCondExpect SU2Group s β 4 (2 ^ j) 0 (plaqCubeCellField s 0) V -
              ballCondExpect SU2Group s β 4 (2 ^ (j + 1)) 0 (plaqCubeCellField s 0) V|
          ≤ |ballCondExpect SU2Group s β 4 (2 ^ j) 0 (plaqCubeCellField s 0) V| +
              |ballCondExpect SU2Group s β 4 (2 ^ (j + 1)) 0 (plaqCubeCellField s 0) V| :=
            abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_ballCondExpect_le SU2Group hs β 4 (2 ^ j) 0 hΦ hΦ_bdd V)
            (abs_ballCondExpect_le SU2Group hs β 4 (2 ^ (j + 1)) 0 hΦ hΦ_bdd V)
        _ = 2 := by norm_num
  have h := ymExpect4D_azuma_hoeffding_ballCondExpect SU2Group hs β (M := 4) (n := 2) 0 hΦ
    (fun j ↦ 2 ^ j) (fun j _ ↦ Nat.pow_le_pow_right (by decide) (by omega)) (by norm_num)
    (fun _ ↦ 2) (fun _ _ ↦ by norm_num) hinc_bdd t
  have hsum : (1 / 2 : ℝ) * (∑ _j ∈ Finset.range 2, (2 : ℝ) ^ 2) * t ^ 2 = 4 * t ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  simpa only [pow_zero, hsum] using h

/-- `K3`: 2-link outer-collar locality (`CL0` + `CL2`) on `SU2Group`, `cube4 8`, shell `1 → 2`. -/
theorem probe_k3_outer_collar_locality_su2 (β t : ℝ)
    {W₁ W₂ : Link4D (cube4 8) → SU2Group}
    (hW : ∀ e : Link4D (cube4 8),
      ¬ ballLinkPred 8 2 0 e → torusInfDist 8 0 e.1 ≤ 4 → W₁ e = W₂ e) :
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
      (fun V ↦ Real.exp (t * ballIncrement SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 1 2 0
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) V)) W₁ =
    ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 2 0
      (fun V ↦ Real.exp (t * ballIncrement SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β 8 1 2 0
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0) V)) W₂ :=
  ballCondExpect_ballIncrement_fn_congr_outerCollar SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (M := 8) (r₁ := 1) (r₂ := 2)
    (by norm_num) 0
    (fun _ _ hU ↦ plaqCubeCellField_congr_ballLinkPred _ (le_refl 1) 0 hU)
    (fun x ↦ Real.exp (t * x)) hW

/-- `K4`: arithmetic pin `2 * exp (128 / 255) ≤ 4` and `SU2Group` coupling-threshold witness from
    `W2A1`. -/
theorem probe_k4_dyadic_pin_and_su2_w2a1 :
    2 * Real.exp (128 / 255 : ℝ) ≤ 4 ∧
    ∃ A_su2 : ℝ, 1 ≤ A_su2 ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d),
        F.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq →
      ∀ {η C_ann₀ M_mgf M_bad ε₀ : ℝ}, 0 < C_ann₀ → 12 ≤ M_mgf → 4 + M_bad ≤ M_mgf →
        (∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D SU2Group F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ (R : ℕ) (hR1 : 1 ≤ R), (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            F.c_R * C_ann₀ * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β <
              4 * A_su2 * (1 + Real.log β) * (R : ℝ) ^ 4 →
            DyadicShellGoodEventMGF4D SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R hR1
              (F.c_R * C_ann₀) M_bad) →
        ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 1 ≤ β →
          swapDefect4D SU2Group F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
          ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
            ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
                (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |annulusCondCentred SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                    (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  ⟨two_mul_exp_128_div_255_le_four,
    coldPair_mgf_of_dyadic_shells_above_coupling su2IsCompactConnectedSimpleLieGroup⟩

end

end Aperanton.NestedBallMartingaleMGFAndShellVariance4DProbe
