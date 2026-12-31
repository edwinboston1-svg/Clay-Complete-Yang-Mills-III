/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

/-!
# Probe of `ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D`

Exercises `EFHR1`–`EFHR4` concretely on `SU2Group`, `SUNGroup 3`, and `Circle` (`U(1)`):
- `P1`: `EFHR1` fixed-coupling `1 / 900 → 1 / 200 → 1 / 40000 → 1 / 20000` trace squaring and
  `W9Walk.aW 4` specialization on `SU2Group`.
- `P2`: `EFHR2` exact plaquette counts (`24 * N^4` vs `1536 * N^4`), `HasDerivAt`, and
  Feynman–Hellmann interval-integral identity on `SUNGroup 3`.
- `P3`: `EFHR3` truncation-free `W9Walk` (`32^J * L_star`), `TSB1` `faithfulTwoLoopStep` rung, and
  self-propagating `5`-step `UnboundedCold` bridge on `SUNGroup 3`.
- `P4`: `EFHR4` unconditional `N_m = 2^m * 8` (`∀ m`) zero-coupling exactness and positive
  small-step coldness across `SU2Group`, `SUNGroup 3`, and `Circle`, plus margin & carrier foils.
-/

set_option autoImplicit false

namespace Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TraceRung
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

/-- `P1`: `EFHR1` fixed-coupling trace squaring and `W9Walk.aW 4` super-contraction on `SU2Group`.
-/
theorem probe_P1_su2_doubledTime_supercontraction
    {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hA : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N ≤ W9Walk.aW 4) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    exactAxis0Defect SU2Group su2GaugeCarrier.rep β N (slice4 N) ≤ 9 / 1000 ∧
    (∀ᶠ K : ℕ in atTop, normTrace SU2Group (slice4 N) su2GaugeCarrier.rep β K N - 1 ≤ 1 / 200) ∧
    (∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (slice4 N) su2GaugeCarrier.rep β K (2 * N) - 1 ≤ 1 / 40000) ∧
    exactAxis0Defect SU2Group su2GaugeCarrier.rep β (2 * N) (slice4 N) < 1 / 19000 ∧
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 * N) ≤ 1 / 20000 := by
  have h := doubledTime_swapDefect4D_le_of_bar_nine_hundred SU2Group su2GaugeCarrier.rep hβ N
    (hA.trans aW_four_le)
  have hw := doubledTime_swapDefect4D_le_of_aW_four SU2Group su2GaugeCarrier.rep hβ N hA
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, hw.1⟩

/-- `P2`: `EFHR2` exact plaquette counts (`12 * N^4`, `768 * N^4`, `1536 * N^4`) and
    Feynman–Hellmann integral identity on `SUNGroup 3`. -/
theorem probe_P2_su3_feynman_hellmann_integral
    (h3 : 2 ≤ 3) {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N] :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    letI : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
    let F₃ := sunFaithfulGaugeCarrier 3 h3
    Fintype.card (Plaquette4D (cons4 (2 * N) (fun _ ↦ N))) = 12 * N ^ 4 ∧
    Fintype.card (Plaquette4D (cons4 (2 * N) (slice4 N))) = 768 * N ^ 4 ∧
    swapDefect4D (SUNGroup 3) F₃.wilsonPlaq β' (2 * N) -
      swapDefect4D (SUNGroup 3) F₃.wilsonPlaq β (2 * N) =
      ∫ u in β..β',
        (1536 * (N : ℝ) ^ 4) *
          (meanPlaq4D (SUNGroup 3) F₃.wilsonPlaq u (cons4 (2 * N) (slice4 N)) -
            meanPlaq4D (SUNGroup 3) F₃.wilsonPlaq u (cons4 (4 * N) (slice4 N))) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  intro F₃
  have hc := card_plaquette4D_cons4 N (slice4 N) N
  exact ⟨hc.2.1, hc.2.2.1,
    (exactAxis0Defect_doubleSlice4_sub_eq_intervalIntegral
      (SUNGroup 3) F₃.rep β β' N).2.2 hβ hβ'⟩

/-- `P3`: `EFHR3` two-loop step convergence and `5`-step `UnboundedCold` bridge on `SUNGroup 3`. -/
theorem probe_P3_su3_twoLoop_rung_and_fiveStep_bridge
    (h3 : 2 ≤ 3) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (M₀ : ℕ) [NeZero M₀]
    (hmono5 : ∀ j : ℕ,
      faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_cross δβ (5 * j) ≤
        faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_cross δβ (5 * (j + 1)))
    (hanchor : swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq
      (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 h3) β_cross δβ 0) M₀ ≤ 1 / 80)
    (hshift5 : ∀ j : ℕ,
      let F₃ := sunFaithfulGaugeCarrier 3 h3
      let β₀ := faithfulTwoLoopBetaSchedule F₃ β_cross δβ (5 * j)
      let β₁ := faithfulTwoLoopBetaSchedule F₃ β_cross δβ (5 * (j + 1))
      let N_j := 16 * (32 ^ j * M₀)
      letI : NeZero (2 * N_j) :=
        ⟨mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num)
          (mul_ne_zero (pow_ne_zero j (by norm_num)) (NeZero.ne M₀)))⟩
      letI : NeZero (4 * N_j) :=
        ⟨mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
          (mul_ne_zero (pow_ne_zero j (by norm_num)) (NeZero.ne M₀)))⟩
      swapDefect4D (SUNGroup 3) F₃.wilsonPlaq β₀ N_j ≤ W9Walk.aW 4 →
      ∀ u ∈ Set.Icc β₀ β₁,
        (β₁ - β₀) * (1536 * (N_j : ℝ) ^ 4) *
          (meanPlaq4D (SUNGroup 3) F₃.wilsonPlaq u (cons4 (2 * N_j) (slice4 N_j)) -
            meanPlaq4D (SUNGroup 3) F₃.wilsonPlaq u (cons4 (4 * N_j) (slice4 N_j))) ≤ 249 / 20000) :
    Tendsto (faithfulTwoLoopStep (sunFaithfulGaugeCarrier 3 h3) β_cross δβ) atTop
      (𝓝 (faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 h3) * Real.log 2)) ∧
    UnboundedCold (swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq) := by
  refine ⟨(twoLoopStep_cold_rung_of_plaquette_shift (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 h3) hβc hδ_lo hδ_zero M₀).1,
    (unboundedCold_of_fiveStep_twoLoop_plaquette_shift (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 h3) hβc hδ_lo M₀ hmono5 hanchor hshift5).2⟩

/-- `P4`: `EFHR4` unconditional `N_m = 2^m * 8` small-step coldness on `SU2Group`, `SUNGroup 3`,
    and `Circle`, paired with margin and `U(1)`/`SO(3)` foils. -/
theorem probe_P4_unconditional_dyadic8_and_foils (h3 : 2 ≤ 3) (m : ℕ) :
    let N_m : ℕ := 2 ^ m * 8
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 N_m = 0 ∧
    (∀ {Δβ : ℝ}, 0 ≤ Δβ →
      Δβ * (3072 * (2 : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000 →
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq Δβ (2 * N_m) ≤ 1 / 80) ∧
    (∀ {Δβ : ℝ}, 0 ≤ Δβ →
      Δβ * (3072 * (3 : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000 →
      swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq Δβ (2 * N_m) ≤ 1 / 80) ∧
    (∀ {Δβ : ℝ}, 0 ≤ Δβ →
      Δβ * (3072 * (1 : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000 →
      swapDefect4D Circle (charPlaq Circle u1FundRep4D) Δβ (2 * N_m) ≤ 1 / 80) ∧
    IsEmpty (FaithfulGaugeCarrier Circle 1) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  intro N_m
  have hsu2 := zero_coupling_and_smallStep_cold_dyadic8 SU2Group su2GaugeCarrier.rep m
  have hsu3 := zero_coupling_and_smallStep_cold_dyadic8 (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 h3).rep m
  have hu1 := zero_coupling_and_smallStep_cold_dyadic8 Circle u1FundRep4D m
  have hfoil := margin_and_carrier_foils 1
  refine ⟨hsu2.2.2.1, ?_, ?_, ?_, hfoil.2.2.1.1, hfoil.2.2.2.1⟩
  · intro Δβ hΔ hbd
    have h0 : swapDefect4D SU2Group (charPlaq SU2Group su2GaugeCarrier.rep) 0 (2 ^ m * 8) ≤
        1 / 900 := by
      dsimp only at hsu2; rw [hsu2.2.2.1]; norm_num
    exact hsu2.2.2.2.2 le_rfl hΔ h0 (by
      change (Δβ - 0) * (3072 * ((2 : ℕ) : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000
      push_cast; linarith [hbd])
  · intro Δβ hΔ hbd
    have h0 : swapDefect4D (SUNGroup 3)
        (charPlaq (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).rep) 0 (2 ^ m * 8) ≤ 1 / 900 := by
      dsimp only at hsu3; rw [hsu3.2.2.1]; norm_num
    exact hsu3.2.2.2.2 le_rfl hΔ h0 (by
      change (Δβ - 0) * (3072 * ((3 : ℕ) : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000
      push_cast; linarith [hbd])
  · intro Δβ hΔ hbd
    have h0 : swapDefect4D Circle (charPlaq Circle u1FundRep4D) 0 (2 ^ m * 8) ≤ 1 / 900 := by
      dsimp only at hu1; rw [hu1.2.2.1]; norm_num
    exact hu1.2.2.2.2 le_rfl hΔ h0 (by
      change (Δβ - 0) * (3072 * ((1 : ℕ) : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000
      push_cast; linarith [hbd])

end Aperanton.Probes.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
