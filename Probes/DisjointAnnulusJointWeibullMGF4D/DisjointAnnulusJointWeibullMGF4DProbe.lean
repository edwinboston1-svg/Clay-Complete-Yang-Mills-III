/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DisjointAnnulusJointWeibullMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.DisjointAnnulusJointWeibullMGF4DProbe

open Aperanton Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVCompositeOperatorLocalization4D

/-- `K1`: Instantiate `DAJW1a` and `DAJW1b` (`iInter_indicator_exp_sum_eq_prod_indicator`,
    `compl_iInter_indicator_one_le_sum`). -/
theorem probe_K1 (G_ev : Fin 3 → Set ℝ) (Y : Fin 3 → ℝ → ℝ) (x : ℝ) :
    (⋂ i : Fin 3, G_ev i).indicator (fun w ↦ Real.exp (∑ i : Fin 3, Y i w)) x =
      (∏ i : Fin 3, (G_ev i).indicator (fun w ↦ Real.exp (Y i w)) x) ∧
    ((⋂ i : Fin 3, G_ev i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x ≤
      ∑ i : Fin 3, ((G_ev i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x :=
  ⟨iInter_indicator_exp_sum_eq_prod_indicator 3 G_ev Y x,
    compl_iInter_indicator_one_le_sum 3 G_ev x⟩

/-- `K2`: Instantiate `DAJW2b` (`ymExpect4D_disjoint_balls_measurable_bdd_prod_le`) on `SU(2)`. -/
theorem probe_K2 (β : ℝ) (σ : Fin 2 → Site4D (cube4 8))
    (hdisj : ∀ i j : Fin 2, i ≠ j → 1 + 1 < torusInfDist 8 (σ i) (σ j)) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    ymExpect4D SU2Group s β (cube4 8) (fun _ ↦ ∏ _i : Fin 2, (1 : ℝ)) ≤ (1 : ℝ) ^ 2 := by
  intro s
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  refine (ymExpect4D_disjoint_balls_measurable_bdd_prod_le SU2Group hs β σ (fun _ ↦ 1) hdisj
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
    (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl) zero_le_one fun i W ↦ ?_).2
  unfold ballCondExpect ballCondPartition
  simp only [mul_one]
  exact (div_self (ballCondPartition_pos SU2Group hs β 8 1 (σ i) W).ne').le

/-- `K3`: Instantiate `DAJW3a` (`annulusCondCentred_congr_ball_two_mul_add_one`) on `SU(2)`. -/
theorem probe_K3 (β : ℝ) (W₁ W₂ : Link4D (cube4 8) → SU2Group)
    (hW : ∀ e, ballLinkPred 8 (2 * 1 + 1) 0 e → W₁ e = W₂ e) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    annulusCondCentred SU2Group s β 8 1 (fun _ _ ↦ 0) 0 W₁ =
      annulusCondCentred SU2Group s β 8 1 (fun _ _ ↦ 0) 0 W₂ :=
  annulusCondCentred_congr_ball_two_mul_add_one SU2Group _ β le_rfl le_rfl
    (fun _ _ ↦ 0) 0 (fun _ _ _ ↦ rfl) hW

/-- `K4`: Instantiate `DAJW4` (`dajw_candor_fence_4D`). -/
theorem probe_K4 : (2 * 2 + 1) + (2 * 2 + 1) < 4 * 2 + 3 :=
  dajw_candor_fence_4D 2 (by decide)

#print axioms probe_K1
#print axioms probe_K2
#print axioms probe_K3
#print axioms probe_K4

end Aperanton.DisjointAnnulusJointWeibullMGF4DProbe
