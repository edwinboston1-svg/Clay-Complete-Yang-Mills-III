/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D

/-!
# Positive KATs & Axiom Audit for `PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D`
-/

set_option autoImplicit false

namespace Aperanton.PeriodicBoxStackFirstVillainFoilProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumRungBridge4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicBoxStackFirstVillainFoilAndDefectThreshold4D

/-- `K1`: Degenerate `β = 0` check (`u1VillainTruncRatio 1 0 (cube4 2) = 2 / 3`) and concrete
    `β = 1` Circle Villain refutation of `(TW)` on `cube4 2 → coPlaneHalfBox 2`. -/
theorem kat1_circle_villain_zero_and_refutes_tw_at_one :
    u1VillainTruncRatio 1 0 (cube4 2) = 2 / 3 ∧
    u1VillainTruncRatio 1 1 (coPlaneHalfBox 2) <
      (u1VillainTruncRatio 1 1 (cube4 2)) ^ (2 : ℕ) := by
  have hA1 : coPlaneOverVortexArea (cube4 2) = 1 := coPlaneOverVortexArea_cube4_eq_one 2
  have hA2 : coPlaneOverVortexArea (coPlaneHalfBox 2) = 2 := coPlaneOverVortexArea_coPlaneHalfBox 2
  have hA4 : coPlaneOverVortexArea (coPlaneDoubledBox 2) = 4 :=
    coPlaneOverVortexArea_coPlaneDoubledBox 2
  have hmain := u1VillainTrunc1_at_zero_and_refutes_twStack
    (N := cube4 2) (N' := coPlaneHalfBox 2) (N'' := coPlaneDoubledBox 2)
    (by rw [hA1]; norm_num) (by rw [hA2, hA1]; ring) (by rw [hA4, hA1]; ring)
  refine ⟨hmain.1, hmain.2.1 1 ?_⟩
  rw [hA1, mul_one]
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  rw [div_lt_one (by positivity)]
  linarith

/-- `K2`: Subthreshold contraction `f(1 / 10) < 1 / 10` vs suprathreshold expansion
    `275 / 1000 < f(275 / 1000)` (`r(4,4,4,4) ≈ 0.275` at `β_std = 2.40`). -/
theorem kat2_defectFree_subthreshold_vs_suprathreshold :
    defectFreeDoublingMap (1 / 10 : ℝ) < 1 / 10 ∧
    (275 / 1000 : ℝ) < defectFreeDoublingMap (275 / 1000 : ℝ) :=
  ⟨defectFreeDoublingMap_strictMono_and_repelling_threshold.2.2.2.1,
    defectFreeDoublingMap_strictMono_and_repelling_threshold.2.2.2.2.2
      (275 / 1000) (by norm_num) (by norm_num)⟩

/-- `K3`: Concrete `SU(2)` twist-eater centralizer rigidity check (`su2NegOne` is in the
    centralizer, `su2DiagI` is not). -/
theorem kat3_su2_eater_centralizer_discrete :
    let dI := Aperanton.LatticeGaugeModel4D.su2DiagI
    (su2NegOne * dI = dI * su2NegOne ∧ su2NegOne * su2Swap = su2Swap * su2NegOne) ∧
    ¬ (dI * su2Swap = su2Swap * dI) := by
  obtain ⟨hiff, hne1, hne_neg⟩ := su2_eater_centralizer_eq_center
  refine ⟨(hiff su2NegOne).mpr (Or.inr rfl), fun hcomm ↦ ?_⟩
  rcases (hiff Aperanton.LatticeGaugeModel4D.su2DiagI).mp ⟨rfl, hcomm⟩ with h1 | h2
  · exact hne1 h1
  · exact hne_neg h2


end Aperanton.PeriodicBoxStackFirstVillainFoilProbe
