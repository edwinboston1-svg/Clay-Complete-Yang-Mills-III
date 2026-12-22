/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AdjointRPAndPfaffianTwistDeletion4D
import Aperanton.FirstEntryOfTheBlockTowerIntoTheExitWindowFromTheFallOfTheCouplingInOneStep4D

/-!
# The block tower enters the exit window when the first steps lower the coupling by more than
# the slope

`iterated_threeZone_firstEntry_of_twoSidedFall` asks that every step lower the coupling by between
half the one-loop slope `c₁` and the slope. The reading of the one-loop fall of the coefficient of
the action in the first stapled block step from Wilson's action
(`hand_20261210b/fall_1221/STAKE.md`) is 0.5585 at the sharpness `a = 8 β` for SU(2), three
slopes: the first step falls by more than the window is wide.

This module lets it. A number of steps `k₀` and a bound `D ≥ 0` are given; every step lowers the
coupling by at least `c₁ / 2` and at most `D`, and by at most `c₁` once the tower carries `k₀`
sharpnesses. The bare coupling starts `k₀ D` above the top of the window, so the first `k₀` steps
end above the top and the entry is made by a step that falls by at most `c₁`.

* `firstSteps_invariant_step`: if a coupling is at least `top + (k₀ - k) D` and a step lowers it
  by at most `D`, the new coupling is at least `top + (k₀ - (k + 1)) D`.
* `iterated_threeZone_firstEntry_of_fallAfterFirstSteps`: under that hypothesis on the step
  witness, every bare coupling at or above `β_center + c₁ / 2 + k₀ D` has a number of steps `k`
  and an exit theory at the side `M₀`, of that bare coupling and of `k` sharpnesses, inside the
  window, with the budget `1 / 10240` of the tower.
* `faithful_threeZone_unboundedCold_of_fallAfterFirstSteps_weld`: with the two exit hypotheses
  of `faithful_threeZone_formB_and_momentumCold_weld`, every coupling above a threshold has a
  cold dyadic box, and the boxes are cold at unbounded couplings.
* `disjunctive_unboundedCold_weld_of_fallAfterFirstSteps`: the conclusion of
  `disjunctive_route2_route4_q1_unboundedCold_weld` from its three routes, the first with that
  hypothesis.

At `k₀ = 0` and `D = c₁` the hypothesis is the one of
`iterated_threeZone_firstEntry_of_twoSidedFall`.
-/

set_option autoImplicit false

namespace Aperanton.FirstEntryWithTheFirstStepsFree

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.ColdClassHotWilsonGuard4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
open Aperanton.SmallFieldPolymerReblockAndFormBWeld4D
open Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.AdjointRPAndPfaffianTwistDeletion4D

noncomputable section

/-! ## Two statements of the module of the tower, set again -/

private lemma card_boxHalf_and_Full_eq_fuw (L : ℕ) [NeZero L] :
    (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 ∧
    (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
  have hh : (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    rw [Fintype.card_pi, Fin.prod_univ_four, ZMod.card (boxHalf4D L 0),
      ZMod.card (boxHalf4D L 1), ZMod.card (boxHalf4D L 2), ZMod.card (boxHalf4D L 3)]
    dsimp [boxHalf4D]; push_cast; ring
  have hf : (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, Nat.cast_mul, Nat.cast_ofNat, hh]; ring
  exact ⟨hh, hf⟩

private lemma explicit_exitSide_heatBath_bound_fuw
    (d M₀ : ℕ) {B_Φ β_max C_rect γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hβ_max : 0 ≤ β_max) (hC_rect : 0 ≤ C_rect) (hγ₀ : 0 < γ₀)
    (hM_ge_K1 : Real.exp 1 + (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ) ≤
      (M₀ : ℝ))
    (hM_ge_sq :
      (8 * max (500 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8))
        (1000 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) / γ₀)) ^ 2 ≤ (M₀ : ℝ))
    {β_eff c_rect : ℝ} (hβ : |β_eff| ≤ β_max) (hcr : |c_rect| ≤ C_rect) :
    500 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
    1000 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ := by
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  have hΔ_pos : 0 < Δ_6 := by dsimp [Δ_6]; positivity
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  have hCc_pos : 0 < C_coeff := lt_max_of_lt_left (by positivity)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ)
  have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
  have hM_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  set s := Real.sqrt (M₀ : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
  have hs_sq : s ^ 2 = (M₀ : ℝ) := Real.sq_sqrt hM_pos.le
  have h8C_le_s : 8 * C_coeff ≤ s := by
    have h1 := Real.sqrt_le_sqrt hM_ge_sq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * C_coeff)] at h1
  have hK_cur_le : (6 : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤ K_amp := by
    dsimp [K_amp]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ)),
      mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))]
  let Λ : ℝ := Real.exp 1 +
    ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3
  have hΛ_pos : 0 < Λ := by
    dsimp only [Λ]
    have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
        (M₀ : ℝ) ^ 3 := by positivity
    linarith [Real.exp_pos 1]
  have hΛ_le_s8 : Λ ≤ s ^ 8 := by
    have hM3_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM_ge1
    have h1 : Λ ≤ (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 := by
      dsimp only [Λ]
      have hK' : ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤
          K_amp := by simpa using hK_cur_le
      have hm := mul_le_mul_of_nonneg_right hK' (by positivity : (0 : ℝ) ≤ (M₀ : ℝ) ^ 3)
      have he_le : Real.exp 1 ≤ Real.exp 1 * (M₀ : ℝ) ^ 3 :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hM3_ge1
      linarith
    have h2 : (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 ≤ (M₀ : ℝ) ^ 4 := by
      calc (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3
          ≤ (M₀ : ℝ) * (M₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM_ge_K1 (by positivity)
        _ = (M₀ : ℝ) ^ 4 := by ring
    have hs8 : (M₀ : ℝ) ^ 4 = s ^ 8 := by
      calc (M₀ : ℝ) ^ 4 = (s ^ 2) ^ 4 := by rw [hs_sq]
        _ = s ^ 8 := by ring
    linarith
  have hlogΛ_le : Real.log Λ ≤ 8 * s := by
    have hl1 : Real.log Λ ≤ Real.log (s ^ 8) := Real.log_le_log hΛ_pos hΛ_le_s8
    rw [Real.log_pow] at hl1
    have hl2 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    push_cast at hl1; linarith
  have hlog_nn : 0 ≤ Real.log Λ := by
    have hΛ_ge1 : 1 ≤ Λ := by
      dsimp only [Λ]
      have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := by positivity
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_nonneg hΛ_ge1
  have hmain_Cc : C_coeff * Real.log Λ ≤ (M₀ : ℝ) := by
    calc C_coeff * Real.log Λ
        ≤ C_coeff * (8 * s) := mul_le_mul_of_nonneg_left hlogΛ_le hCc_pos.le
      _ = (8 * C_coeff) * s := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_right h8C_le_s hs_pos.le
      _ = (M₀ : ℝ) := by rw [← sq, hs_sq]
  refine ⟨?_, ?_⟩
  · have hc1 : 500 * ((6 : ℕ) : ℝ) * Δ_6 ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hc1 hlog_nn).trans hmain_Cc
  · rw [div_le_iff₀ hM_pos]
    have hc2 : 1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_right _ _
    have hm := (mul_le_mul_of_nonneg_right hc2 hlog_nn).trans hmain_Cc
    have hm' := mul_le_mul_of_nonneg_right hm hγ₀.le
    have hlhs : (1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ * Real.log Λ) * γ₀ =
        1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ := by field_simp [hγ₀.ne']
    have hgoal : 1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ ≤ γ₀ * (M₀ : ℝ) :=
      hlhs.symm.le.trans (hm'.trans_eq (mul_comm _ _))
    exact hgoal

/-! ## Half of the schedule lies under the couplings above the window -/

private lemma half_schedule_le_window_top_fuw {c β₀ : ℝ} (hc : 0 < c) (hβ : 2 * c ≤ β₀)
    (i : ℕ) :
    (1 / 2 : ℝ) * (β₀ + (i : ℝ) * (c * Real.log 2) +
        c * (51 / 121 : ℝ) * Real.log (β₀ / c + (i : ℝ) * Real.log 2)) ≤
      β₀ + c * (51 / 121 : ℝ) * Real.log (β₀ / c) + (1 / 2 : ℝ) * c +
        ((i : ℝ) - 1) * ((1 / 2 : ℝ) * c) := by
  have hl_hi : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hu0_ge : 2 ≤ β₀ / c := (le_div_iff₀ hc).mpr hβ
  have hu_pos : 0 < β₀ / c := by linarith
  have hL0_nn : 0 ≤ Real.log (β₀ / c) := Real.log_nonneg (by linarith)
  have hxl_nn : 0 ≤ (i : ℝ) * Real.log 2 := mul_nonneg hx0 hlog2.le
  have hsum_pos : 0 < β₀ / c + (i : ℝ) * Real.log 2 := by linarith
  have hlog_le : Real.log (β₀ / c + (i : ℝ) * Real.log 2) ≤
      Real.log (β₀ / c) + (i : ℝ) * Real.log 2 / 2 := by
    have hy_pos : 0 < (β₀ / c + (i : ℝ) * Real.log 2) / (β₀ / c) := div_pos hsum_pos hu_pos
    have h1 := Real.log_le_sub_one_of_pos hy_pos
    rw [Real.log_div hsum_pos.ne' hu_pos.ne'] at h1
    have h2 : (β₀ / c + (i : ℝ) * Real.log 2) / (β₀ / c) - 1 =
        (i : ℝ) * Real.log 2 / (β₀ / c) := by
      rw [add_div, div_self hu_pos.ne']
      ring
    have h3 : (i : ℝ) * Real.log 2 / (β₀ / c) ≤ (i : ℝ) * Real.log 2 / 2 :=
      div_le_div_of_nonneg_left hxl_nn (by norm_num) hu0_ge
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le
    (mul_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 51 / 121))
  have hxc : 0 ≤ (i : ℝ) * c := mul_nonneg hx0 hc.le
  have hxcl : (i : ℝ) * c * Real.log 2 ≤ (i : ℝ) * c * (0.6932 : ℝ) :=
    mul_le_mul_of_nonneg_left hl_hi.le hxc
  have hcL : 0 ≤ c * Real.log (β₀ / c) := mul_nonneg hc.le hL0_nn
  have hβ₀ : 0 < β₀ := by linarith
  linarith [hmul, hxcl, hcL, hxc, hβ₀]

/-! ## The first steps -/

/-- **One of the first steps.** If a coupling is at least `top + (k₀ - k) D` and a step lowers it
    by at most `D`, the new coupling is at least `top + (k₀ - (k + 1)) D`. -/
theorem firstSteps_invariant_step {top β β' D : ℝ} {k₀ k : ℕ} (hk : k + 1 ≤ k₀)
    (hβ : top + ((k₀ - k : ℕ) : ℝ) * D ≤ β) (hfall : β - D ≤ β') :
    top + ((k₀ - (k + 1) : ℕ) : ℝ) * D ≤ β' := by
  have hcast : ((k₀ - k : ℕ) : ℝ) = ((k₀ - (k + 1) : ℕ) : ℝ) + 1 := by
    have hsub : k₀ - k = (k₀ - (k + 1)) + 1 := by omega
    rw [hsub]
    push_cast
    ring
  rw [hcast] at hβ
  linarith

/-! ## The first entry into the window -/

set_option maxHeartbeats 1600000 in
-- one long induction: the default budget of heartbeats ends inside its proof
/-- **The block tower enters the exit window when the first steps fall by more than the slope.**
    Let `c₁` be the one-loop slope, `k₀` a number of steps and `D ≥ 0`. Let every tower whose
    coupling `β` is above `β_uv_min` have a step witness, at some constant `C_rem`, whose new
    coupling obeys `β - D ≤ β' ≤ β - c₁ / 2`, and `β - c₁ ≤ β'` when the tower carries at least `k₀`
    sharpnesses. Then for every bare coupling `β_bare` at or above `β_center + c₁ / 2 + k₀ D` there
    are a number of steps `k` and an exit theory at the side `M₀` with the bare coupling `β_bare`
    and `k` sharpnesses, in the tube of the window `[β_center - c₁ / 2, β_center + c₁ / 2]`, with
    the budgets of `iterated_threeZone_twoLoop_from_bareWilson`. -/
theorem iterated_threeZone_firstEntry_of_fallAfterFirstSteps
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    (hM_even : ∃ n₀ : ℕ, M₀ = 2 * n₀)
    {B_Φ C_rect κ B_banach β_sc₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hβ1 : 1 ≤ β_sc₀)
    (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (huv : β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀)
    (hrect_cap : C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
      (1 - ρ_p) * B_Φ)
    (hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 48000)
    (k₀ : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hstep_rg : ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
      (W : CutoffBanachPolymerTower G d F B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀ (K + 1)),
      β_uv_min < W.β_eff →
      ∃ (C_rem : ℝ) (S : ThreeZoneSmallFieldStepWitness G F M₀ K B_Φ B_poly 0 β_top C_rect
          η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W),
        W.β_eff - D ≤ S.β'_eff ∧
        S.β'_eff ≤ W.β_eff - (1 / 2 : ℝ) * faithfulOneLoopSlope F ∧
        (k₀ ≤ W.sharpnesses.length → W.β_eff - faithfulOneLoopSlope F ≤ S.β'_eff))
    {β_bare : ℝ}
    (hbare : faithfulTwoLoopTargetCenter F β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F +
      (k₀ : ℝ) * D ≤ β_bare) :
    let c₁ := faithfulOneLoopSlope F
    let β_center := faithfulTwoLoopTargetCenter F β_sc₀
    let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
    ∃ (k : ℕ) (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀) (η_w η_l1 : ℝ),
      T.β_bare = β_bare ∧
      T.sharpnesses.length = k ∧
      η_w ≤ 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ∧
      η_l1 ≤ 1 / 10240 ∧
      InCutoffBanachPolymerTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
        (β_center + (1 / 2 : ℝ) * c₁) C_rect η_w η_l1 T := by
  intro c₁ β_center B_poly
  obtain ⟨C_rate, hC_pos, hbase_rp⟩ := cutoffBanachTower_bareWilson_base G F
  have hc₁ : 0 < c₁ := by dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hβ0' : 2 * c₁ ≤ β_sc₀ := hβ0
  have hβ0_pos : 0 < β_sc₀ := by linarith
  have hhalf_pos : 0 < (1 / 2 : ℝ) * β_sc₀ := by linarith
  have hBp_nn : 0 ≤ B_poly := by dsimp [B_poly]; positivity
  let B : ℕ → ℝ := fun n ↦ faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n
  let η_w_ceil : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
  have hηw_ceil_nn : 0 ≤ η_w_ceil := by dsimp [η_w_ceil]; positivity
  have hBi : ∀ i : ℕ, B i = β_sc₀ + (i : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (i : ℝ) * Real.log 2) := fun i ↦ by
    dsimp [B, c₁]; unfold faithfulTwoLoopBetaSchedule; dsimp only; ring
  have hcenter_eq : β_center = β_sc₀ + c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁) := by
    have h0 := hBi 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    exact h0
  have hu0_ge : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ0'
  have hL0_nn : 0 ≤ Real.log (β_sc₀ / c₁) := Real.log_nonneg (by linarith)
  have hcenter_ge : β_sc₀ ≤ β_center := by
    rw [hcenter_eq]
    have : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hL0_nn
    linarith
  set β_fl := β_center - (1 / 2 : ℝ) * c₁ with hβ_fl
  set β_tg := β_center + (1 / 2 : ℝ) * c₁ with hβ_tg
  have hbare0 : β_tg + (k₀ : ℝ) * D ≤ β_bare := hbare
  have hk0D : (0 : ℝ) ≤ (k₀ : ℝ) * D := mul_nonneg (Nat.cast_nonneg k₀) hD
  have hbare' : β_tg ≤ β_bare := by linarith
  have hkey : ∀ i : ℕ,
      (1 / 2 : ℝ) * B i ≤ β_tg + ((i : ℝ) - 1) * ((1 / 2 : ℝ) * c₁) := fun i ↦ by
    rw [hBi i, hβ_tg, hcenter_eq]
    exact half_schedule_le_window_top_fuw hc₁ hβ0' i
  obtain ⟨N, hN⟩ : ∃ N : ℕ, β_bare - β_tg ≤ (N : ℝ) * ((1 / 2 : ℝ) * c₁) :=
    ⟨Nat.ceil ((β_bare - β_tg) / ((1 / 2 : ℝ) * c₁)),
      (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * c₁)).mp (Nat.le_ceil _)⟩
  let B_top := β_bare + c₁
  have hβ_bare_ge1 : 1 ≤ β_bare := by linarith
  have hβ_bare_nn : 0 ≤ β_bare := by linarith
  have hbare_le_top : β_bare ≤ B_top := by dsimp [B_top]; linarith
  -- the bare tower of depth `N`
  let A_top : ℝ := 6 * (16 * (((2 ^ N * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
    β_bare ^ (8 * Module.finrank ℝ F.lieAlg)
  have hAtop_pos : 0 < A_top := by
    have hM_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
    have hpow_pos : (0 : ℝ) < ((2 ^ N * M₀ : ℕ) : ℝ) := by positivity
    dsimp [A_top]; positivity
  let δ_0 : ℝ := (Real.log (96000 * A_top + 1) + 1) / β_bare
  have hδ0_pos : 0 < δ_0 := by
    have hl : 0 ≤ Real.log (96000 * A_top + 1) := Real.log_nonneg (by linarith)
    dsimp [δ_0]; positivity
  have hεtop_le : A_top * Real.exp (-(β_bare * δ_0)) ≤ 1 / 96000 := by
    have hmul : β_bare * δ_0 = Real.log (96000 * A_top + 1) + 1 := by
      dsimp [δ_0]; field_simp [(by linarith : (0 : ℝ) < β_bare).ne']
    rw [hmul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hexp_ge : 96000 * A_top + 1 ≤ Real.exp (Real.log (96000 * A_top + 1) + 1) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    linarith
  have hεtop_cond :
      (let ε_top : ℝ := 6 * (16 * (((2 ^ N * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
          β_bare ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β_bare * δ_0));
        ε_top < 1 ∧ ε_top / (1 - ε_top) ≤ 2 * (1 / 48000 : ℝ)) := by
    dsimp only
    have h1 : 6 * (16 * (((2 ^ N * M₀ : ℕ) : ℝ) ^ 4)) * C_rate *
        β_bare ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β_bare * δ_0)) ≤ 1 / 96000 :=
      hεtop_le
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨W₀, hW₀b, hW₀sh, hW₀eff, _, _⟩ :=
    hbase_rp M₀ hM_even N hBΦ_pos.le hBp_nn hCr_pos.le hβ_bare_ge1 hβ_bare_nn hbare_le_top
      hδ0_pos (by norm_num : (0 : ℝ) ≤ 1 / 48000) hεtop_cond
  -- a tower whose coupling is in the window gives the exit theory
  have hland : ∀ (k : ℕ) (βseq ηseq : ℕ → ℝ) (η_w : ℝ)
      (W : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k) M₀ (N - k)),
      ηseq 0 = 1 / 48000 →
      (∀ s < k, β_tg < βseq s ∧ βseq (s + 1) ≤ βseq s - (1 / 2 : ℝ) * c₁ ∧
        ηseq (s + 1) ≤ ηseq s +
          (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)) +
          2 * ηseq s * (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s))) →
      W.β_bare = β_bare → W.sharpnesses.length = k → W.β_eff = βseq k → η_w ≤ η_w_ceil →
      β_fl ≤ βseq k → βseq k ≤ β_tg →
      ∃ (j : ℕ) (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀) (ηw ηl : ℝ),
        T.β_bare = β_bare ∧ T.sharpnesses.length = j ∧ ηw ≤ η_w_ceil ∧ ηl ≤ 1 / 10240 ∧
        InCutoffBanachPolymerTube G F B_Φ B_poly β_fl β_tg C_rect ηw ηl T := by
    intro k βseq ηseq η_w W hη0 hhist hWb hWlen hWeff hηw_bd hlo hhi
    have hchain : ∀ i s : ℕ, s + i < k →
        βseq (s + i) + (i : ℝ) * ((1 / 2 : ℝ) * c₁) ≤ βseq s := by
      intro i
      induction i with
      | zero => intro s _; simp
      | succ i ih =>
        intro s hs
        have h1 := ih s (by omega)
        have h2 := (hhist (s + i) (by omega)).2.1
        have hidx : s + (i + 1) = s + i + 1 := by omega
        rw [hidx]
        push_cast
        linarith
    have htube : ∀ s < k, (1 / 2 : ℝ) * B (k - s) ≤ βseq s := by
      intro s hs
      have hk := hkey (k - s)
      have hc := hchain (k - 1 - s) s (by omega)
      have hidx : s + (k - 1 - s) = k - 1 := by omega
      rw [hidx] at hc
      have habove := (hhist (k - 1) (by omega)).1
      have hcast : ((k - s : ℕ) : ℝ) - 1 = ((k - 1 - s : ℕ) : ℝ) := by
        have hks : k - s = (k - 1 - s) + 1 := by omega
        rw [hks]; push_cast; ring
      rw [hcast] at hk
      linarith
    let δseq : ℕ → ℝ := fun s ↦ A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)
    let η_sh : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | j + 1 => ηseq j
    let δ_sh : ℕ → ℝ := fun n ↦ match n with | 0 => 1 / 48000 | j + 1 => δseq j
    have hδsh_nn : ∀ j < k + 1, 0 ≤ δ_sh j := fun j _ ↦ by
      cases j with
      | zero => dsimp [δ_sh]; norm_num
      | succ j => dsimp [δ_sh, δseq]; positivity
    have hstep_sh : ∀ j < k + 1, η_sh (j + 1) ≤ η_sh j + δ_sh j + 2 * η_sh j * δ_sh j := by
      intro j hj
      cases j with
      | zero => dsimp [η_sh, δ_sh]; linarith [hη0]
      | succ j => exact (hhist j (Nat.succ_lt_succ_iff.mp hj)).2.2
    have hgron := nonlinear_l1_step_gronwall_le η_sh δ_sh (k + 1) rfl hδsh_nn hstep_sh
    have hsum_δ_le : (∑ s ∈ Finset.range k, δseq s) ≤ 1 / 48000 :=
      (twoLoop_schedule_tube_sum_invSq_and_exp_le F hβ0 hα hA2 hA0 k βseq htube).trans hl1_cap
    have hsum_sh : (∑ j ∈ Finset.range (k + 1), δ_sh j) ≤ 1 / 24000 := by
      rw [Finset.sum_range_succ']
      change (∑ s ∈ Finset.range k, δseq s) + (1 / 48000 : ℝ) ≤ 1 / 24000
      linarith
    have hηm_le : ηseq k ≤ 1 / 10240 := by
      have hexp_b : 1 + 2 * ηseq k ≤ Real.exp (1 / 12000 : ℝ) := by
        have h1 : 1 + 2 * η_sh (k + 1) ≤ Real.exp (2 * ∑ j ∈ Finset.range (k + 1), δ_sh j) :=
          hgron.1.trans hgron.2.1
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have hexp_inv : (11999 / 12000 : ℝ) ≤ Real.exp (-(1 / 12000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 12000 : ℝ))]
      have hexp_mul : Real.exp (1 / 12000 : ℝ) * Real.exp (-(1 / 12000 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp_ub : Real.exp (1 / 12000 : ℝ) ≤ 12000 / 11999 := by
        nlinarith [Real.exp_pos (1 / 12000 : ℝ)]
      linarith
    have hlo_m : β_fl ≤ W.β_eff := by rw [hWeff]; exact hlo
    have hhi_m : W.β_eff ≤ β_tg := by rw [hWeff]; exact hhi
    let j0 : Fin (N - k + 1) := ⟨0, Nat.zero_lt_succ _⟩
    let T₀ : CutoffBanachPolymerExitTheory G d F B_Φ B_poly (2 ^ 0 * M₀) := W.level j0
    have hT₀_tb : InCutoffBanachPolymerTube G F B_Φ B_poly β_fl β_tg C_rect η_w (ηseq k) T₀ :=
      { hBΦ_nn := (W.htube j0).hBΦ_nn
        hBp_nn := (W.htube j0).hBp_nn
        hηw_nn := (W.htube j0).hηw_nn
        hηl1_nn := (W.htube j0).hηl1_nn
        hβ_lo := (W.heff_eq j0).symm ▸ hlo_m
        hβ_hi := (W.heff_eq j0).symm ▸ hhi_m
        hrect_bd := (W.htube j0).hrect_bd
        hΦ_bd := (W.htube j0).hΦ_bd
        hWK_h := (W.htube j0).hWK_h
        hWK_f := (W.htube j0).hWK_f
        hKp_h_norm := (W.htube j0).hKp_h_norm
        hKp_f_norm := (W.htube j0).hKp_f_norm
        hRt_h_bd := (W.htube j0).hRt_h_bd
        hRt_f_bd := (W.htube j0).hRt_f_bd
        hElf_h_l1 := (W.htube j0).hElf_h_l1
        hElf_f_l1 := (W.htube j0).hElf_f_l1 }
    have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
    have hcast_bp : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
        (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly L),
        T.β_bare = β_bare → T.sharpnesses.length = k →
        InCutoffBanachPolymerTube G F B_Φ B_poly β_fl β_tg C_rect η_w (ηseq k) T →
        ∃ T_m : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀,
          T_m.β_bare = β_bare ∧ T_m.sharpnesses.length = k ∧
          InCutoffBanachPolymerTube G F B_Φ B_poly β_fl β_tg C_rect η_w (ηseq k) T_m := by
      intro L _ hL T hb hlen htb; subst hL; exact ⟨T, hb, hlen, htb⟩
    obtain ⟨T_m, hTmb, hTmlen, hTm_tb⟩ := hcast_bp hpow0 T₀
      ((W.hbare_eq j0).trans hWb)
      (by rw [W.hsharp_eq j0, hWlen])
      hT₀_tb
    exact ⟨k, T_m, η_w, ηseq k, hTmb, hTmlen, hηw_bd, hηm_le, hTm_tb⟩
  -- the steps: at every `k ≤ N` the entry has happened, or the tower stands at the step `k`
  have hind : ∀ k ≤ N,
      (∃ (j : ℕ) (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀) (ηw ηl : ℝ),
        T.β_bare = β_bare ∧ T.sharpnesses.length = j ∧ ηw ≤ η_w_ceil ∧ ηl ≤ 1 / 10240 ∧
        InCutoffBanachPolymerTube G F B_Φ B_poly β_fl β_tg C_rect ηw ηl T) ∨
      (∃ (βseq : ℕ → ℝ) (ηseq : ℕ → ℝ) (η_w η_l : ℝ)
        (W : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w η_l M₀ (N - k)),
        η_l = ηseq k ∧
        ηseq 0 = 1 / 48000 ∧
        (∀ s < k, β_tg < βseq s ∧ βseq (s + 1) ≤ βseq s - (1 / 2 : ℝ) * c₁ ∧
          ηseq (s + 1) ≤ ηseq s +
            (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)) +
            2 * ηseq s * (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s))) ∧
        W.β_bare = β_bare ∧
        W.sharpnesses.length = k ∧
        W.β_eff = βseq k ∧
        η_w ≤ η_w_ceil ∧
        β_fl ≤ βseq k ∧
        βseq k ≤ β_bare - (k : ℝ) * ((1 / 2 : ℝ) * c₁) ∧
        (k ≤ k₀ → β_tg + ((k₀ - k : ℕ) : ℝ) * D ≤ βseq k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine Or.inr ⟨fun _ ↦ β_bare, fun _ ↦ 1 / 48000, 0, 1 / 48000, W₀, rfl, rfl,
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _), hW₀b,
        by rw [hW₀sh, List.length_nil], hW₀eff, hηw_ceil_nn, ?_, ?_, ?_⟩
      · change β_fl ≤ β_bare
        linarith
      · change β_bare ≤ β_bare - ((0 : ℕ) : ℝ) * ((1 / 2 : ℝ) * c₁)
        simp
      · intro _
        change β_tg + ((k₀ - 0 : ℕ) : ℝ) * D ≤ β_bare
        rw [Nat.sub_zero]
        exact hbare0
    | succ k ih =>
      intro hk1
      have hkN : k < N := Nat.lt_of_succ_le hk1
      rcases ih hkN.le with hdone |
        ⟨βseq, ηseq, η_w, η_l, W_raw, hηl, hη0, hhist, hWb, hWlen, hWeff, hηw_bd, hlo, hup,
          hearly⟩
      · exact Or.inl hdone
      · subst hηl
        by_cases hin : βseq k ≤ β_tg
        · exact Or.inl (hland k βseq ηseq η_w W_raw hη0 hhist hWb hWlen hWeff hηw_bd hlo hin)
        · have hin' : β_tg < βseq k := lt_of_not_ge hin
          obtain ⟨j, hj⟩ : ∃ j : ℕ, N - k = j + 1 := ⟨N - (k + 1), by omega⟩
          have hj' : N - (k + 1) = j := by omega
          have hcast_in : ∀ {K₁ K₂ : ℕ} (hK : K₁ = K₂)
              (T : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k) M₀ K₁),
              T.β_bare = β_bare → T.sharpnesses.length = k → T.β_eff = βseq k →
              ∃ T' : CutoffBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k)
                  M₀ K₂,
                T'.β_bare = β_bare ∧ T'.sharpnesses.length = k ∧ T'.β_eff = βseq k := by
            intro K₁ K₂ hK T hb hl he; subst hK; exact ⟨T, hb, hl, he⟩
          obtain ⟨W, hWb', hWlen', hWeff'⟩ := hcast_in hj W_raw hWb hWlen hWeff
          have hβk_gt : β_tg < W.β_eff := by rw [hWeff']; exact hin'
          have hhot_half : (1 / 2 : ℝ) * β_sc₀ < W.β_eff := by linarith
          have hhot_uv : β_uv_min < W.β_eff := lt_of_le_of_lt huv hhot_half
          obtain ⟨_, S, hloD, hhi0, hlate0⟩ := hstep_rg W hhot_uv
          have hβ'_hi : S.β'_eff ≤ W.β_eff - (1 / 2 : ℝ) * c₁ := hhi0
          have hearly' : k + 1 ≤ k₀ → β_tg + ((k₀ - (k + 1) : ℕ) : ℝ) * D ≤ S.β'_eff := by
            intro hk
            have h1 := hearly (by omega)
            have hcast : ((k₀ - k : ℕ) : ℝ) = ((k₀ - (k + 1) : ℕ) : ℝ) + 1 := by
              have hsub : k₀ - k = (k₀ - (k + 1)) + 1 := by omega
              rw [hsub]; push_cast; ring
            rw [hcast] at h1
            have h2 : βseq k - D ≤ S.β'_eff := by rw [← hWeff']; exact hloD
            linarith
          have hβ'_fl : β_fl ≤ S.β'_eff := by
            by_cases hk : k₀ ≤ k
            · have hlate : W.β_eff - c₁ ≤ S.β'_eff := hlate0 (by rw [hWlen']; exact hk)
              linarith
            · have h1 := hearly' (by omega)
              have h2 : (0 : ℝ) ≤ ((k₀ - (k + 1) : ℕ) : ℝ) * D :=
                mul_nonneg (Nat.cast_nonneg _) hD
              linarith
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((1 / 2 : ℝ) * c₁) := by positivity
          have hW_le_bare : W.β_eff ≤ β_bare := by rw [hWeff']; linarith
          have hβ'_nn : (0 : ℝ) ≤ S.β'_eff := by linarith
          have hβ'_top : S.β'_eff ≤ B_top := by dsimp [B_top]; linarith
          let δ_k : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
          have hkp_le : C_kp * Real.exp (-c_lf * W.β_eff) ≤ B_poly := by
            dsimp [B_poly]
            have hexp_le : Real.exp (-c_lf * W.β_eff) ≤ Real.exp (-(c_lf / 2) * β_sc₀) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have h1 := mul_le_mul_of_nonneg_left hexp_le hC_kp
            have hnn : 0 ≤ C_kp * Real.exp (-(c_lf / 2) * β_sc₀) := by positivity
            linarith
          obtain ⟨W', hW'b, hW'sh, hW'eff, _, _, _⟩ :=
            cutoffBanachTower_threeZone_step G F M₀ j
              hκ hB_ban h4_le hhalf_pos hCr_pos.le hBΦ_pos.le hBp_nn
              hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn hA2 hA0
              W hhot_half S hkp_le hβ'_nn hβ'_top hrect_cap hpatch_cap
          let βseq' : ℕ → ℝ := fun n ↦ if n ≤ k then βseq n else S.β'_eff
          let η_next : ℝ := ηseq k + δ_k + 2 * ηseq k * δ_k
          let ηseq' : ℕ → ℝ := fun n ↦ if n ≤ k then ηseq n else η_next
          have hη'0 : ηseq' 0 = 1 / 48000 := by simp [ηseq', hη0]
          have hη'_k1 : ηseq' (k + 1) = η_next := by
            dsimp [ηseq']; rw [ite_eq_right (by omega)]
          have hβ'_k1 : βseq' (k + 1) = S.β'_eff := by
            dsimp [βseq']; rw [ite_eq_right (by omega)]
          have hβ'_k : βseq' k = βseq k := by dsimp [βseq']; rw [ite_eq_left le_rfl]
          have hη'_k : ηseq' k = ηseq k := by dsimp [ηseq']; rw [ite_eq_left le_rfl]
          have hhist' : ∀ s < k + 1,
              β_tg < βseq' s ∧ βseq' (s + 1) ≤ βseq' s - (1 / 2 : ℝ) * c₁ ∧
              ηseq' (s + 1) ≤ ηseq' s +
                (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) +
                2 * ηseq' s * (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) := by
            intro s hs
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hsk
            · have h1 : s ≤ k := hlt.le
              have h2 : s + 1 ≤ k := hlt
              have hs_old := hhist s hlt
              simp only [βseq', ηseq', ite_eq_left h1, ite_eq_left h2]
              exact hs_old
            · rw [hsk]
              have hδ_eq : δ_k = A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k) := by
                dsimp [δ_k]; rw [hWeff']
              rw [hη'_k1, hβ'_k1, hβ'_k, hη'_k]
              refine ⟨hin', ?_, le_of_eq ?_⟩
              · rw [← hWeff']; exact hβ'_hi
              · dsimp only [η_next]
                rw [hδ_eq]
          have hW'len : W'.sharpnesses.length = k + 1 := by
            rw [hW'sh, List.length_append, hWlen']; rfl
          have hη_cast : ηseq k + δ_k + 2 * ηseq k * δ_k = ηseq' (k + 1) := hη'_k1.symm
          rw [hj']
          refine Or.inr ⟨βseq', ηseq', η_w_ceil, _, W', hη_cast, hη'0, hhist',
            hW'b.trans hWb', hW'len, ?_, le_rfl, ?_, ?_, ?_⟩
          · rw [hβ'_k1]; exact hW'eff
          · rw [hβ'_k1]; exact hβ'_fl
          · rw [hβ'_k1]; push_cast; linarith
          · rw [hβ'_k1]; exact hearly'
  rcases hind N le_rfl with hdone |
    ⟨βseq, ηseq, η_w, η_l, W, hηl, hη0, hhist, hWb, hWlen, hWeff, hηw_bd, hlo, hup, _⟩
  · exact hdone
  · subst hηl
    exact hland N βseq ηseq η_w W hη0 hhist hWb hWlen hWeff hηw_bd hlo (by linarith)

/-! ## Cold boxes at unbounded couplings from the fall of the coupling -/

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **Cold boxes at unbounded couplings when the first steps fall by more than the slope.** Under
    the two exit hypotheses of `faithful_threeZone_formB_and_momentumCold_weld`, let every tower
    whose coupling `β` is above `β_uv_min` have a step witness, at some constant `C_rem`, whose
    new coupling obeys `β - D ≤ β' ≤ β - c₁ / 2`, and `β - c₁ ≤ β'` when the tower carries at
    least `k₀` sharpnesses. Then there are a side `M₀` and a coupling `β₁` such that every coupling
    `β ≥ β₁` has a number of doublings `k` with `swapDefect4D` at most `1 / 80` on the box of side
    `dyadicConfBase M₀ k`, and the boxes are cold at unbounded couplings. -/
theorem faithful_threeZone_unboundedCold_of_fallAfterFirstSteps_weld
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {B_Φ C_rect κ B_banach m_gap γ₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hm_gap : 0 < m_gap) (hγ₀ : 0 < γ₀)
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (k₀ : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hstep_rg : ∀ (M₀ : ℕ) [NeZero M₀],
      48 ≤ M₀ →
      4 ≤ (κ / 2) * (M₀ : ℝ) →
      ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
        (W : CutoffBanachPolymerTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀ (K + 1)),
        β_uv_min < W.β_eff →
        ∃ (C_rem : ℝ) (S : ThreeZoneSmallFieldStepWitness G_sc F_sc M₀ K B_Φ B_poly 0 β_top
            C_rect η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W),
          W.β_eff - D ≤ S.β'_eff ∧
          S.β'_eff ≤ W.β_eff - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ∧
          (k₀ ≤ W.sharpnesses.length → W.β_eff - faithfulOneLoopSlope F_sc ≤ S.β'_eff))
    (hexit_cut_rem : ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
      ∀ {B_poly β_lo β_hi η_w η_l1 : ℝ}
        (T : CutoffBanachPolymerExitTheory G_sc d_sc F_sc B_Φ B_poly M₀),
        InCutoffBanachPolymerTube G_sc F_sc B_Φ B_poly β_lo β_hi C_rect η_w η_l1 T →
        (let B_h := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U'))
        ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F_sc.wilsonPlaq T.δ_cut U) * B_h U
          ∂(linkHaar4D G_sc (boxHalf4D M₀)) ≤
          (1 / 10240 : ℝ) * ∫ U, B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀))) ∧
        (let B_f := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V'))
        ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F_sc.wilsonPlaq T.δ_cut V) * B_f V
          ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
          (2 * (1 / 10240 : ℝ)) * ∫ V, B_f V ∂(linkHaar4D G_sc (boxFull4D M₀))))
    (hexit_poinc : ∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
      ∃ β_sc₀ : ℝ,
        β_min ≤ β_sc₀ ∧
        ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {β_eff c_rect : ℝ},
            faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤
              β_eff →
            β_eff ≤
              faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
            |c_rect| ≤ C_rect →
            ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
              Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f) ∧
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f)) :
    ∃ (M₀ : ℕ) (_ : NeZero M₀) (β₁ : ℝ),
      10 ≤ (M₀ : ℝ) * m_gap ∧
      (∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80) ∧
      (∀ β : ℝ, β₁ ≤ β → ∃ k : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq β (dyadicConfBase M₀ k) ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β (8 * dyadicConfBase M₀ k) ≤ 1 / 120) ∧
      UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  obtain ⟨β_min₀, hβmin₀_ge, hcaps₀⟩ :=
    exists_twoLoop_exitCoupling_for_drift_and_caps F_sc
      (C_r1 := C_r1) (C_p1 := C_p1) (C_rem := 0) (β_uv_min := β_uv_min)
      (A_2 := 4 * A_2) (A_0 := 4 * A_0)
      hBΦ_pos hCr_pos hρr_lt1 hρp_lt1 hCp2_nn hα (by linarith) (by linarith)
  obtain ⟨M_wrap, hMw_pos, h4_Mw, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 5120)
  let M_corr : ℕ := max 1 (Nat.ceil (10 / m_gap))
  have hMc_pos : 0 < M_corr := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  let C_const : ℝ := 2 * ((M_corr : ℝ) + (M_wrap : ℝ) + 50 + Real.exp 1 + (8 * C_coeff) ^ 2 +
    72 * (d_sc : ℝ) * C_rect + 6 * B_Φ)
  let C_lin : ℝ := C_const + 216 * (d_sc : ℝ)
  have hClin_pos : 0 < C_lin := by dsimp [C_lin, C_const, C_coeff, Δ_6]; positivity
  let α_lf : ℝ := c_lf / 2
  have hα_lf : 0 < α_lf := half_pos hc_lf
  let β_abs_req : ℝ := 5120 * (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) + 1
  let β_min : ℝ := max β_min₀ (max 1 β_abs_req)
  have hβmin_ge : 2 * faithfulOneLoopSlope F_sc ≤ β_min := hβmin₀_ge.trans (le_max_left _ _)
  obtain ⟨β_sc₀, hβ_ge, hwin_poinc⟩ := hexit_poinc β_min hβmin_ge
  have hβ_ge0 : β_min₀ ≤ β_sc₀ := (le_max_left _ _).trans hβ_ge
  have hβ_ge1 : (1 : ℝ) ≤ β_sc₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_ge_abs : β_abs_req ≤ β_sc₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_pos : 0 < β_sc₀ := by linarith
  obtain ⟨hβ0, huv, _, hrect_cap, hpatch_cap, hl1_cap4⟩ := hcaps₀ hβ_ge0
  have hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F_sc * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F_sc / 2))) ≤ 1 / 48000 := by
    have hrew :
        (4 * A_2) * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F_sc * β_sc₀)) +
          (4 * A_0) * Real.exp (-(α_0 / 2) * β_sc₀) /
            (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F_sc / 2))) =
        4 * (A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F_sc * β_sc₀)) +
          A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
            (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F_sc / 2)))) := by ring
    linarith
  set β_floor := faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  set β_target := faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  have hβ_max_le : max (|β_floor|) (|β_target|) ≤ 3 * β_sc₀ := by
    have hlog_le : Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
        β_sc₀ / faithfulOneLoopSlope F_sc :=
      (Real.log_le_sub_one_of_pos (div_pos hβ_pos hc₁)).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) :=
      Real.log_nonneg (by
        have h2 : 2 ≤ β_sc₀ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr hβ0
        linarith)
    have hctr_hi : faithfulTwoLoopTargetCenter F_sc β_sc₀ ≤ 2 * β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule; dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hm1 : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
          faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) * (β_sc₀ / faithfulOneLoopSlope F_sc) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            (β_sc₀ / faithfulOneLoopSlope F_sc) = (51 / 121 : ℝ) * β_sc₀ := by
        field_simp [hc₁.ne']
      linarith
    have hctr_lo : β_sc₀ ≤ faithfulTwoLoopTargetCenter F_sc β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule; dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hnn : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) := by positivity
      linarith
    have hfl_nn : 0 ≤ β_floor := by dsimp [β_floor]; linarith
    have htg_nn : 0 ≤ β_target := by dsimp [β_target]; linarith
    rw [max_le_iff, abs_of_nonneg hfl_nn, abs_of_nonneg htg_nn]
    exact ⟨by dsimp [β_floor]; linarith, by dsimp [β_target]; linarith⟩
  let β_max : ℝ := max (|β_floor|) (|β_target|)
  have hβ_max_nn : 0 ≤ β_max := le_trans (abs_nonneg _) (le_max_left _ _)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d_sc : ℝ) * β_max + 12 * (d_sc : ℝ) * C_rect + B_Φ)
  let X_thresh : ℝ := max (Real.exp 1 + K_amp) ((8 * C_coeff) ^ 2)
  let M_hb : ℕ := max 48 (Nat.ceil X_thresh + 1)
  let M_base : ℕ := max M_corr (max M_wrap M_hb)
  let M₀ : ℕ := 2 * M_base
  have hM_even : ∃ n₀ : ℕ, M₀ = 2 * n₀ := ⟨M_base, rfl⟩
  have hMb_le_M₀ : M_base ≤ M₀ := by dsimp [M₀]; omega
  have hM₀_ge_corr : M_corr ≤ M₀ := (le_max_left _ _).trans hMb_le_M₀
  have hM₀_ge_wrap : M_wrap ≤ M₀ :=
    (le_trans (le_max_left M_wrap M_hb) (le_max_right _ _)).trans hMb_le_M₀
  have hM₀_ge_hb : M_hb ≤ M₀ :=
    (le_trans (le_max_right M_wrap M_hb) (le_max_right _ _)).trans hMb_le_M₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMc_pos hM₀_ge_corr
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have h48_M₀ : 48 ≤ M₀ := (le_max_left 48 _).trans hM₀_ge_hb
  have h4_M₀ : 4 ≤ (κ / 2) * (M₀ : ℝ) := by
    have hm : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge_wrap
    exact h4_Mw.trans (mul_le_mul_of_nonneg_left hm (half_pos hκ).le)
  have hM_ge_X : X_thresh ≤ (M₀ : ℝ) := by
    have hceil : Nat.ceil X_thresh + 1 ≤ M₀ := (le_max_right 48 _).trans hM₀_ge_hb
    exact (Nat.le_ceil X_thresh).trans (by exact_mod_cast (by omega : Nat.ceil X_thresh ≤ M₀))
  have hM_ge_K1 : Real.exp 1 + K_amp ≤ (M₀ : ℝ) := (le_max_left _ _).trans hM_ge_X
  have hM_ge_sq : (8 * C_coeff) ^ 2 ≤ (M₀ : ℝ) := (le_max_right _ _).trans hM_ge_X
  have hM₀_le_lin : (M₀ : ℝ) ≤ C_lin * β_sc₀ := by
    have hX_nn : 0 ≤ X_thresh := le_trans (sq_nonneg (8 * C_coeff)) (le_max_right _ _)
    have hK_le : K_amp ≤ 108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [K_amp]
      have hm := mul_le_mul_of_nonneg_left hβ_max_le (by positivity : (0 : ℝ) ≤ 6 * (d_sc : ℝ))
      linarith
    have hX_le : X_thresh ≤ Real.exp 1 + (8 * C_coeff) ^ 2 +
        108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [X_thresh]
      have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
      exact max_le (by linarith [sq_nonneg (8 * C_coeff)])
        (by linarith [Real.exp_pos 1, hK_nn, hK_le])
    have hceil_lt : (Nat.ceil X_thresh : ℝ) < X_thresh + 1 := Nat.ceil_lt_add_one hX_nn
    have hMhb_le : (M_hb : ℝ) ≤ max 48 (X_thresh + 2) := by
      dsimp [M_hb]; push_cast; exact max_le_max_left 48 (by linarith)
    have hMb_le_sum : (M_base : ℝ) ≤ (M_corr : ℝ) + (M_wrap : ℝ) + 50 + X_thresh := by
      have hm1 : (M_base : ℝ) = max (M_corr : ℝ) (max (M_wrap : ℝ) (M_hb : ℝ)) := by
        dsimp [M_base]; push_cast; rfl
      rw [hm1]
      refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) M_wrap]) (max_le ?_ ?_)
      · linarith [Nat.cast_nonneg (α := ℝ) M_corr]
      · have hc_nn : (0 : ℝ) ≤ (M_corr : ℝ) := Nat.cast_nonneg M_corr
        have hw_nn : (0 : ℝ) ≤ (M_wrap : ℝ) := Nat.cast_nonneg M_wrap
        exact hMhb_le.trans (max_le (by linarith) (by linarith))
    have hM0_2 : (M₀ : ℝ) = 2 * (M_base : ℝ) := by dsimp [M₀]; push_cast; ring
    have h1 : (M₀ : ℝ) ≤ C_const + 216 * (d_sc : ℝ) * β_sc₀ := by
      rw [hM0_2]; dsimp [C_const]; linarith
    have hCc_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
    have hCc_mul : C_const ≤ C_const * β_sc₀ := le_mul_of_one_le_right hCc_nn hβ_ge1
    dsimp [C_lin]; linarith
  let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
  have hpoly_abs_le : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤ 1 / 5120 := by
    have hM4 : (M₀ : ℝ) ^ 4 ≤ (C_lin * β_sc₀) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_le_lin 4
    have hq := quartic_mul_exp_neg_le_inv_side hα_lf hβ_pos
    have hstep1 : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤
        16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) := by
      dsimp [B_poly, α_lf]
      have hexp_nn : 0 ≤ Real.exp (-(c_lf / 2) * β_sc₀) := (Real.exp_pos _).le
      have hrew1 : 8 * (M₀ : ℝ) ^ 4 * (2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (M₀ : ℝ) ^ 4 := by ring
      have hrew2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (C_lin * β_sc₀) ^ 4 := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hM4 (by positivity)
    have hstep2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) ≤
        (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ :=
      (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
    have hstep3 : (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ ≤ 1 / 5120 := by
      rw [div_le_iff₀ hβ_pos]; dsimp [β_abs_req] at hβ_ge_abs; linarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hηw_M₀ : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 5120 := by
    have h0 := (hwrap_cap M₀ hM₀_ge_wrap 0).1
    have hcard_M₀ : (Fintype.card (Site4D (boxHalf4D (2 ^ 0 * M₀))) : ℝ) = 8 * (M₀ : ℝ) ^ 4 := by
      simpa using (card_boxHalf_and_Full_eq_fuw M₀).1
    have hpow0_r : ((2 ^ 0 * M₀ : ℕ) : ℝ) = (M₀ : ℝ) := by simp
    rwa [hcard_M₀, hpow0_r] at h0
  have h10_mass : 10 ≤ (M₀ : ℝ) * m_gap := by
    have h1 : (Nat.ceil (10 / m_gap) : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hM₀_ge_corr
    have h2 : 10 / m_gap ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans h1
    exact (div_le_iff₀ hm_gap).mp h2
  have h6_mom : ∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80 :=
    fun K ↦ boxMomentumRenyi2Cube_cold_one_and_six_species.2.2 K h10_mass
  have hrung : ∀ β_bare : ℝ, β_target + (k₀ : ℝ) * D ≤ β_bare → ∃ k : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq β_bare (dyadicConfBase M₀ k) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep β_bare (8 * dyadicConfBase M₀ k) ≤ 1 / 120 := fun β_bare hb ↦ by
    obtain ⟨k, T_cut, η_w, η_l1, hTbare, hTlen, hηw_bd, hηl1_bd, hT_tb⟩ :=
      iterated_threeZone_firstEntry_of_fallAfterFirstSteps G_sc F_sc M₀ hM_even
        hκ hB_ban h4_M₀ hBΦ_pos hCr_pos hρr_nn hρr_lt1 hCr1_nn
        hρp_nn hρp_lt1 hCp1_nn hCp2_nn hα hA2 hA0 hc_lf hC_kp hβ_ge1
        hβ0 huv hrect_cap hpatch_cap hl1_cap k₀ hD (hstep_rg M₀ h48_M₀ h4_M₀) hb
    obtain ⟨hrem_h, hrem_f⟩ := hexit_cut_rem M₀ h48_M₀ T_cut hT_tb
    obtain ⟨T_m, _, hTm_bare, hTm_sh, _, _, _, hTm_tb⟩ :=
      cutoffExit_to_generalRangeExit G_sc F_sc M₀ (by norm_num : (0 : ℝ) ≤ 1 / 10240)
        T_cut hT_tb hrem_h hrem_f
    have habs_m : 8 * (M₀ : ℝ) ^ 4 * B_poly + η_w ≤ 1 / 2560 := by
      have hw_m : η_w ≤ 1 / 5120 := hηw_bd.trans hηw_M₀
      linarith
    have hl1_tot : η_l1 + (1 / 10240 : ℝ) ≤ 1 / 5120 := by linarith [hηl1_bd]
    have hTm_exit : InGeneralRangeCoupledExitTube G_sc F_sc 6 B_Φ β_floor β_target C_rect
        T_m.base :=
      (banachPolymer_exit_absorption_to_gradedBudget G_sc F_sc M₀ T_m hTm_tb habs_m).2
        le_rfl hl1_tot
    have hβ_abs : |T_m.base.β_eff| ≤ β_max := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ β_max := le_max_left _ _
        linarith [hTm_exit.hβ_lo]
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ β_max := le_max_right _ _
        linarith [hTm_exit.hβ_hi]
    obtain ⟨hlen_m, hgap_m⟩ := explicit_exitSide_heatBath_bound_fuw d_sc M₀
      hBΦ_pos.le hβ_max_nn hCr_pos.le hγ₀ hM_ge_K1 hM_ge_sq hβ_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h48_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd T_m.base.hΦ_cont T_m.base.hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc 6 M₀ T_m.base hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    have hbare_nn : 0 ≤ β_bare := by
      have h := T_m.base.hβ_bare
      rw [hTm_bare, hTbare] at h
      exact h
    have hdm_pos : 0 < dyadicConfBase M₀ k := dyadicConfBase_pos hM₀_pos k
    have hside_eq : 2 ^ T_m.base.sharpnesses.length * M₀ = dyadicConfBase M₀ k := by
      rw [hTm_sh, hTlen]; rfl
    have : NeZero (2 ^ T_m.base.sharpnesses.length * M₀) :=
      ⟨Nat.pos_iff_ne_zero.mp (by rw [hside_eq]; exact hdm_pos)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.base.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare (dyadicConfBase M₀ k) := by
      rw [T_m.base.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.base.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.base.hβ_bare (2 ^ T_m.base.sharpnesses.length * M₀),
        hTm_bare, hTbare, hside_eq]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq β_bare (dyadicConfBase M₀ k) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      hbare_nn hdm_pos hbridge).1
    exact ⟨k, hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro B_min
    obtain ⟨k, hk, _⟩ := hrung (max B_min (β_target + (k₀ : ℝ) * D)) (le_max_right _ _)
    exact ⟨max B_min (β_target + (k₀ : ℝ) * D), le_max_left _ _, dyadicConfBase M₀ k,
      dyadicConfBase_pos hM₀_pos k, hk⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨M₀, inferInstance, β_target + (k₀ : ℝ) * D, h10_mass, h6_mom, hrung, hunb_swap, hunb_cub⟩

/-! ## The weld of the three routes -/

open Aperanton.EvenBoxPlaquetteChessboard4D Aperanton.PlaquetteChessboard4D
  Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeGroup4D
  Aperanton.LatticeGroup4D.SignedPerm4 Aperanton.CentreFluxSwapSplit4D
  Aperanton.CentreFluxBounds4D Aperanton.CentreFluxSU2Sectors4D
  Aperanton.SiteReflectionSchwarz4D Aperanton.OneLinkDobrushinColdWindow4D
  Aperanton.SimplyConnectedHeatKernelBridge4D
  Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D in
/-- **Cold boxes at unbounded couplings from the three routes, the first with its first steps
    free.** The hypothesis is the one of `disjunctive_route2_route4_q1_unboundedCold_weld` with
    its first route changed in one place: there are `k₀` and `D ≥ 0` such that every tower of
    coupling `β` above `β_uv_min` has a step witness, at some constant `C_rem`, whose new coupling
    obeys `β - D ≤ β' ≤ β - c₁ / 2`, and `β - c₁ ≤ β'` when the tower carries at least `k₀`
    sharpnesses, `c₁` the one-loop slope. -/
theorem disjunctive_unboundedCold_weld_of_fallAfterFirstSteps
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hroute :
      (∃ (B_Φ C_rect κ B_banach m_gap γ₀ : ℝ)
         (ρ_r C_r1 ρ_p C_p1 C_p2 α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ) (k₀ : ℕ) (D : ℝ),
        0 ≤ D ∧ 0 < κ ∧ 0 ≤ B_banach ∧ 0 < m_gap ∧ 0 < γ₀ ∧ 0 < B_Φ ∧ 0 < C_rect ∧
        0 ≤ ρ_r ∧ ρ_r < 1 ∧ 0 ≤ C_r1 ∧ 0 ≤ ρ_p ∧ ρ_p < 1 ∧ 0 ≤ C_p1 ∧ 0 ≤ C_p2 ∧
        0 < α_0 ∧ 0 ≤ A_2 ∧ 0 ≤ A_0 ∧ 0 < c_lf ∧ 0 ≤ C_kp ∧
        (∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ → 4 ≤ (κ / 2) * (M₀ : ℝ) →
          ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
            (W : CutoffBanachPolymerTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect
              η_w η_l1 M₀ (K + 1)),
            β_uv_min < W.β_eff →
            ∃ (C_rem : ℝ) (S : ThreeZoneSmallFieldStepWitness G_sc F_sc M₀ K B_Φ B_poly 0 β_top
                C_rect η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W),
              W.β_eff - D ≤ S.β'_eff ∧
              S.β'_eff ≤ W.β_eff - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ∧
              (k₀ ≤ W.sharpnesses.length →
                W.β_eff - faithfulOneLoopSlope F_sc ≤ S.β'_eff)) ∧
        (∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {B_poly β_lo β_hi η_w η_l1 : ℝ}
            (T : CutoffBanachPolymerExitTheory G_sc d_sc F_sc B_Φ B_poly M₀),
            InCutoffBanachPolymerTube G_sc F_sc B_Φ B_poly β_lo β_hi C_rect η_w η_l1 T →
            (let B_h := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
              (fun U' ↦ localPatchAction4D T.Φ_loc U' +
                ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U'))
            ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F_sc.wilsonPlaq T.δ_cut U) *
              B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀)) ≤
              (1 / 10240 : ℝ) * ∫ U, B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀))) ∧
            (let B_f := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
              (fun V' ↦ localPatchAction4D T.Φ_loc V' +
                ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V'))
            ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F_sc.wilsonPlaq T.δ_cut V) *
              B_f V ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
              (2 * (1 / 10240 : ℝ)) * ∫ V, B_f V ∂(linkHaar4D G_sc (boxFull4D M₀)))) ∧
        (∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
          ∃ β_sc₀ : ℝ, β_min ≤ β_sc₀ ∧
            ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
              ∀ {β_eff c_rect : ℝ},
                faithfulTwoLoopTargetCenter F_sc β_sc₀ -
                    (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤ β_eff →
                β_eff ≤
                  faithfulTwoLoopTargetCenter F_sc β_sc₀ +
                    (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
                |c_rect| ≤ C_rect →
                ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
                  Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
                  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                    ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                      Measure.Obs f Kf → IsGaugeInvariantObs f →
                      γ₀ * gibbsVar (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f ≤
                        heatBathDirichlet (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f) ∧
                  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                    ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                      Measure.Obs f Kf → IsGaugeInvariantObs f →
                      γ₀ * gibbsVar (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f ≤
                        heatBathDirichlet (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f))) ∨
      (∃ (β_seq : ℕ → ℝ) (n_seq : ℕ → ℕ) (z₁ z₂ : G_sc) (C_q : ℝ)
         (hn_pos : ∀ k, 0 < n_seq k),
        Tendsto β_seq atTop atTop ∧
        z₁ ∈ Subgroup.center G_sc ∧ z₂ ∈ Subgroup.center G_sc ∧
        0 ≤ C_q ∧
        (∀ k : ℕ,
          let M := 2 * n_seq k
          letI : NeZero M := ⟨by have := hn_pos k; omega⟩
          let N : Fin 4 → ℕ := fun _ ↦ M
          letI : ∀ μ, NeZero (N μ) := fun _ ↦ inferInstanceAs (NeZero M)
          C_q * (1 - twPartition G_sc F_sc.wilsonPlaq (β_seq k) N (twoPlaneTwist4D z₁ z₂) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_seq k) N) ≤ 1 / 80 ∧
          swapDefect4D G_sc F_sc.wilsonPlaq (β_seq k) M ≤
            C_q * (1 - twPartition G_sc F_sc.wilsonPlaq (β_seq k) N (twoPlaneTwist4D z₁ 1) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_seq k) N))) ∨
      Nonempty (Route4AdiabaticTwistedGapWitness G_sc F_sc)) :
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    rcases hroute with hR2 | hrest
    · rcases hR2 with ⟨B_Φ, C_rect, κ, B_banach, m_gap, γ₀,
        ρ_r, C_r1, ρ_p, C_p1, C_p2, α_0, A_2, A_0, c_lf, C_kp, β_uv_min, k₀, D,
        hD, hκ, hBb, hmg, hγ0, hBΦ, hCr, hρr0, hρr1, hCr1, hρp0, hρp1, hCp1, hCp2,
        hα, hA2, hA0, hclf, hCkp, hstep, hrem, hpoinc⟩
      obtain ⟨_, _, _, _, _, _, hs, _⟩ :=
        faithful_threeZone_unboundedCold_of_fallAfterFirstSteps_weld G_sc F_sc
          hκ hBb hmg hγ0 hBΦ hCr hρr0 hρr1 hCr1 hρp0 hρp1 hCp1 hCp2 hα hA2 hA0 hclf hCkp
          k₀ hD hstep hrem hpoinc
      exact hs
    · exact (disjunctive_route2_route4_q1_unboundedCold_weld G_sc F_sc (Or.inr hrest)).2.1
  exact ⟨hunb_swap, (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap⟩

end

end Aperanton.FirstEntryWithTheFirstStepsFree
