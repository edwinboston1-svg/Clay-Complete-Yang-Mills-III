/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4DProbe

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedDobrushinColdBase4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

/-- `K1`: Symbolic `{L_c : ℕ} [NeZero L_c]` check of `FTS1` on `boxFull4D L_c`. -/
theorem k1_staggered_schur_vs_plaq_rect_symbolic (L_c : ℕ) [NeZero L_c] :
    let B := staggeredTransverseMode L_c
    (∑ ℓ : Link4D (boxFull4D L_c), (B ℓ) ^ 2 = 32 * (L_c : ℝ) ^ 4) ∧
    (∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2 = 512 * (L_c : ℝ) ^ 4) ∧
    (∀ r : Rect1x2_4D (boxFull4D L_c), linRect1x2Curl B r = 0) ∧
    0 ≤ fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) aBlockUV B ∧
    treeSchurQuadForm aBlockUV B ≤ 256 * (L_c : ℝ) ^ 4 ∧
    ∀ {β : ℝ}, 0 < β → ∀ c_r : ℝ,
      256 * β * (L_c : ℝ) ^ 4 ≤
        β * ((∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2) +
              c_r * (∑ r : Rect1x2_4D (boxFull4D L_c), (linRect1x2Curl B r) ^ 2)) -
          β * treeSchurQuadForm aBlockUV B := by
  have h := staggeredTransverseMode_schur_lt_plaq_and_rect_zero L_c
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- `K2`: Concrete `Spin(8)` (`Spin4kGroup 2`) Killing-ratio `6 = 2 * 3`, ratio `1 / 2`, slope
    inequality, and `faithfulTwoLoopBetaSchedule` covariance (`FTS2`). -/
theorem k2_spin8_killingRatio_six_and_schedule_covariance
    (ℓ_conf β_cross : ℝ) (M₀ m : ℕ) (δβ : ℕ → ℝ) :
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F_dir := spin4kDiracFaithfulCarrier 2 le_rfl
    F_dir.c_R = 3 ∧
    killingRatio L_sp = 6 ∧
    killingCouplingRatio F_dir L_sp = 1 / 2 ∧
    faithfulOneLoopSlope F_dir ≠ oneLoopBetaSlope4D (Spin4kGroup 2) L_sp ∧
    faithfulTwoLoopBetaSchedule F_dir ((1 / 2 : ℝ) * β_cross)
        (fun j ↦ (1 / 2 : ℝ) * δβ j) m =
      (1 / 2 : ℝ) * twoLoopBetaSchedule (Spin4kGroup 2) L_sp β_cross δβ m := by
  intro L_sp F_dir
  have hc3 : F_dir.c_R = 3 := by
    change (CompactSimpleGaugeFamily.spinDeven 2 le_rfl).kappaFund = 3
    unfold CompactSimpleGaugeFamily.kappaFund CompactSimpleGaugeFamily.dualCoxeter
      CompactSimpleGaugeFamily.dynkinIndexFund CompactSimpleGaugeFamily.rootType
      Aperanton.AllCompactSimpleLieGroups.CompactSimpleRootType.dualCoxeter
    norm_num
  obtain ⟨hk2, hrat, _, hne⟩ := spin4k_killingRatio_eq_two_mul_dirac_and_slope_half 2 le_rfl
  have hk6 : killingRatio L_sp = 6 := by linarith [hk2, hc3]
  have hsched := (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F_dir L_sp ℓ_conf M₀
    β_cross δβ m).2.2.2
  rw [hrat] at hsched
  exact ⟨hc3, hk6, hrat, hne, hsched⟩

/-- `K3`: Concrete `SU(2)` (`SUNGroup 2`) `r₀`-rung sub-box shift and `1 / √u` two-loop drift
    telescope (`FTS3`). -/
theorem k3_su2_subbox_shift_and_twoloop_drift_telescope
    (M₀ r₀ m : ℕ) (δβ : ℕ → ℝ) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_cross) :
    let F := sunFaithfulGaugeCarrier 2 le_rfl
    let c₁ := faithfulOneLoopSlope F
    dyadicConfBase M₀ (m + r₀) = dyadicConfBase (2 ^ r₀ * M₀) m ∧
    faithfulTwoLoopBetaSchedule F β_cross δβ (m + r₀) =
      faithfulTwoLoopBetaSchedule F (β_cross + (r₀ : ℝ) * (c₁ * Real.log 2))
        (fun j ↦ δβ (j + r₀)) m ∧
    ∑ j ∈ Finset.range m,
      |faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) (j + 1) -
          faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) j - c₁ * Real.log 2 -
          ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) /
            faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) (j + 1)| ≤
        4 * c₁ / Real.sqrt (β_cross / c₁) := by
  obtain ⟨hb, hs⟩ := faithfulTwoLoop_dyadic_subbox_shift_eq (sunFaithfulGaugeCarrier 2 le_rfl)
    M₀ β_cross δβ r₀ m
  have hd := (faithfulTwoLoop_step_drift_telescope (sunFaithfulGaugeCarrier 2 le_rfl) hβc m).2.1
  exact ⟨hb, hs, hd⟩

/-- `K4`: Concrete `Spin(8)` (`spin4kDiracFaithfulCarrier 2 le_rfl`) universal hot growth,
    arbitrary-ceiling `C = 7` exclusion (`FTS5`), and cover-transfer schedule bridge (`FTS4`). -/
theorem k4_spin8_hot_growth_and_arbitrary_ceiling_guard
    (M : ℕ) [NeZero M] {𝒜 : Set (SideTheory (Spin4kGroup 2))}
    (hceil : ∀ T ∈ 𝒜, theoryDefect (Spin4kGroup 2) T M ≤ 7)
    {β_sc : ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc)
    {δβ_sc : ℕ → ℝ}
    (hδ_lo :
      ∀ n : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ δβ_sc n)
    (hδ_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold : ∀ n : ℕ,
      swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc δβ_sc n)
        (dyadicConfBase M n) ≤ 1 / 80) :
    let F_dir := spin4kDiracFaithfulCarrier 2 le_rfl
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl
    (∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * Real.sqrt β ≤ Real.exp (swapDefect4D (Spin4kGroup 2) F_dir.wilsonPlaq β M)) ∧
    (∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      wilsonTheory (Spin4kGroup 2) F_dir.continuous_wilsonPlaq β ∉ 𝒜) ∧
    (∀ n : ℕ,
      swapDefect4D (Spin4kGroup 2) F_dir.wilsonPlaq
        (killingCouplingRatio F_dir L_sp *
          twoLoopBetaSchedule (Spin4kGroup 2) L_sp
            (β_sc / killingCouplingRatio F_dir L_sp)
            (fun j ↦ δβ_sc j / killingCouplingRatio F_dir L_sp) n)
        (dyadicConfBase M n) ≤ 1 / 80) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  exact ⟨faithfulCarrier_exp_swapDefect_ge (spin4kDiracFaithfulCarrier 2 le_rfl) hM,
    faithful_exists_threshold_wilsonTheory_notMem_of_defect_le
      (spin4kDiracFaithfulCarrier 2 le_rfl) hceil,
    (faithful_cold_schedule_implies_cover_transfer_schedule
      (spin4kDiracFaithfulCarrier 2 le_rfl) (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
      M hβ_sc hδ_lo hδ_zero hcold).2.2.2⟩

/-- `K5`: `rfl` verification that all five re-exported constants equal their home definitions. -/
theorem k5_reexport_home_identities :
    @killingCouplingRatio = @Aperanton.UVOctaveScales4D.killingCouplingRatio ∧
    @faithfulOneLoopSlope = @Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope ∧
    @faithfulTransmutedLambdaYM =
      @Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTransmutedLambdaYM ∧
    @faithfulTwoLoopBetaSchedule =
      @Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule ∧
    aBlockUV = Aperanton.DressedBlockedTheory4D.aBlockUV :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4DProbe
