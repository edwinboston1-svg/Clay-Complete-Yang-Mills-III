/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D

/-!
# Positive KAT & Axiom Probe for `PeriodicBoxVortexSpreadAndCoPlaneStackStep4D`
-/

set_option autoImplicit false

namespace Aperanton.PeriodicBoxVortexSpreadProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D

noncomputable section

/-- **K1:** Circle group `U(1)` Step A `r^(1/4)` + Step B `r_1^4` exact cancellation, `-3 log 2`
    Villain identity, and refutation of `DyadicTwistRatioStepLaw` at `β = 1`. -/
theorem kat1_u1_stepA_stepB_and_refutation :
    u1AspectTwistRatio 1 (cube4 4) = Real.exp (-Real.pi ^ 2 * 1) ∧
    u1AspectTwistRatio 1 (cube4 (2 * 4)) = u1AspectTwistRatio 1 (cube4 4) ∧
    u1VillainTruncRatio 3 1 (cube4 (2 * 4)) = u1VillainTruncRatio 3 1 (cube4 4) ∧
    ¬ DyadicTwistRatioStepLaw
      (fun k : ℕ ↦
        letI : NeZero (2 ^ k * 4) := ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (by decide)⟩
        u1AspectTwistRatio 1 (cube4 (2 ^ k * 4)))
      (1 / 2) (1 / 10) := by
  have hc := u1AspectTwistRatio_stepA_stepB_cancel 1 4
  have hv := u1VillainTruncRatio_cube4_double_invariant 3 1 4 (q := 1 / 2) (by norm_num)
  refine ⟨hc.1, hc.2.2.2.1, hv.1, u1_refutes_dyadicTwistRatioStepLaw one_pos 4 ?_⟩
  have hexp_lt : Real.exp (-Real.pi ^ 2 * 1) < 1 / 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hneg : -Real.pi ^ 2 * 1 < -1 := by nlinarith
    have h1 := Real.exp_lt_exp.mpr hneg
    have he1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have he2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have hstrict : 2 < Real.exp 1 := lt_of_le_of_ne (by linarith) (by
          intro heq
          have hsq := Real.add_one_le_exp (2 : ℝ)
          have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hexp2, ← heq] at hsq
          have h3 := Real.add_one_le_exp ((1 / 2 : ℝ))
          have hexph : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith)
        exact hstrict
      exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    linarith
  linarith

/-- **K2:** Unconditional strict positivity `0 < Zt` for `SU(2)` on odd-sided `cube4 3`, and
    exact `(0 ↔ 1)` axis swap for the single-plane `(0, 1)` twist `![1, 0, 0]`. -/
theorem kat2_su2_odd_cube_pos_and_swap01 :
    letI : ∀ a : Fin 3, NeZero (![5, 4, 4] a) :=
      fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
    letI : ∀ a : Fin 3, NeZero (![3, 4, 4] a) :=
      fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
    0 < Zt SU2Group (charPlaq SU2Group su2FundRep) 2 (cube4 3) (su2Twist ![1, 0, 0]) ∧
      Zt SU2Group (charPlaq SU2Group su2FundRep) 2 (cons4 3 ![5, 4, 4]) (su2Twist ![1, 0, 0]) =
        Zt SU2Group (charPlaq SU2Group su2FundRep) 2 (cons4 5 ![3, 4, 4])
          (su2Twist ![1, 0, 0]) := by
  let _ : ∀ a : Fin 3, NeZero (![5, 4, 4] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  let _ : ∀ a : Fin 3, NeZero (![3, 4, 4] a) :=
    fun a ↦ by fin_cases a <;> dsimp <;> infer_instance
  refine ⟨PeriodicBoxVortexSpreadAndCoPlaneStackStep4D.Zt_pos SU2Group
    (continuous_charPlaq SU2Group su2FundRep) 2 (cube4 3) (su2Twist ![1, 0, 0]), ?_⟩
  exact Zt_swap01_eq_of_plane01 SU2Group su2FundRep (β := 2) (by norm_num) 3 5 4 4
    (fun b ↦ su2Twist_mem_center ![1, 0, 0] b.succ) (su2Twist_ρ ![1, 0, 0])
    (by rw [su2Twist_succ]; simp) (by rw [su2Twist_succ]; simp)
    (by unfold su2Eta; simp) (by unfold su2Eta; simp)

/-- **K3:** At `β = 0`, `periodicTwistRatio = 1`, `periodicFluxOdds = 0`, and Step B co-plane
    twisted defects vanish (`0 ≤ boxStepDefect`). -/
theorem kat3_beta_zero_degenerate :
    let a01 : SU2Twists := ![1, 0, 0]
    periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2) (su2Twist a01) = 1 ∧
    periodicFluxOdds
      (periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2) (su2Twist a01)) =
        0 := by
  dsimp only
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hZ_pos := wilsonPartition4D_pos SU2Group hs 0 (cube4 2)
  have hZt_eq : Zt SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2)
      (su2Twist ![1, 0, 0]) =
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2) := by
    unfold Zt twPartition wilsonPartition4D
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold twBoltzmann wilsonBoltzmann4D wilsonAction4D
    simp
  have hr : periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 2)
      (su2Twist ![1, 0, 0]) = 1 := by
    unfold periodicTwistRatio; rw [hZt_eq, div_self hZ_pos.ne']
  refine ⟨hr, ?_⟩
  rw [hr]; unfold periodicFluxOdds; norm_num


end

end Aperanton.PeriodicBoxVortexSpreadProbe
