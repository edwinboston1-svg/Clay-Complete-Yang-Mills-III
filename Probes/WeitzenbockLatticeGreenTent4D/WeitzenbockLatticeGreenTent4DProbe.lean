/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Positive Probe (`WLGT1`–`WLGT4`) for `Aperanton.WeitzenbockLatticeGreenTent4D`

Exercises every theorem family (`WLGT1`–`WLGT4`) on concrete finitely supported functions,
step cutoffs, and central-binomial / Poisson parameters on `SiteZ4`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.WeitzenbockLatticeGreenTent4D.Probe

open Finset BigOperators
open Aperanton.WeitzenbockLatticeGreenTent4D

/-- `WLGT1`: Concrete Bianchi vanishing, Weitzenböck identity, and non-harmonic foil (`≠ 0`). -/
theorem wlgt1_bianchi_weitzenbock_and_foil (A : SiteZ4 → Fin 4 → ℝ) (x : SiteZ4) :
    fieldStrengthZ4 A 1 0 x = -(fieldStrengthZ4 A 0 1 x) ∧
    bianchiDefectZ4 (fieldStrengthZ4 A) 0 1 2 x = 0 ∧
    -(lapZ4 (fieldStrengthZ4 A 0 1) x) =
      fwdDiffZ4 0 (coDerivZ4 (fieldStrengthZ4 A) 1) x -
        fwdDiffZ4 1 (coDerivZ4 (fieldStrengthZ4 A) 0) x ∧
    (∃ B : SiteZ4 → Fin 4 → ℝ, lapZ4 (fieldStrengthZ4 B 0 1) 0 ≠ 0) :=
  ⟨(bianchi_fieldStrengthZ4 A 2 0 1 x).1,
   (bianchi_fieldStrengthZ4 A 0 1 2 x).2,
   weitzenbock_fieldStrengthZ4 A 0 1 x,
   nonharmonic_fieldStrengthZ4_foil⟩

/-- `WLGT2`: Discrete Green summation by parts for `δ_0`, annulus weight support on `[4, 6]`,
    and exact origin Green-tent representation at `R = 3`. -/
theorem wlgt2_green_sbp_and_origin_rep (g G_z4 F : SiteZ4 → ℝ)
    (hGreen : ∀ x : SiteZ4, -(lapZ4 G_z4 x) = if x = 0 then 1 else 0) :
    (∑ x ∈ boxZ4 1, g x * lapZ4 (fun z ↦ if z = 0 then (1 : ℝ) else 0) x) =
      (∑ x ∈ boxZ4 1, lapZ4 g x * (if x = 0 then (1 : ℝ) else 0)) ∧
    (∀ y ∈ boxZ4 3,
      tentAnnulusWeight G_z4 (fun x ↦ if x ∈ boxZ4 4 then (1 : ℝ) else 0) y = 0) ∧
    F 0 =
      (∑ y ∈ annulusZ4 4 6,
        tentAnnulusWeight G_z4 (fun x ↦ if x ∈ boxZ4 4 then (1 : ℝ) else 0) y * F y) +
      ∑ x ∈ boxZ4 6,
        G_z4 x * (if x ∈ boxZ4 4 then (1 : ℝ) else 0) * (-(lapZ4 F x)) := by
  have hsupp0 : ∀ x : SiteZ4, x ∉ boxZ4 0 → (if x = 0 then (1 : ℝ) else 0) = 0 := by
    intro x hx
    have hne : x ≠ 0 := fun h0 ↦ hx (by subst h0; simp [mem_boxZ4_iff, infNormZ4])
    simp [hne]
  have hχ_in : ∀ x ∈ boxZ4 4, (if x ∈ boxZ4 4 then (1 : ℝ) else 0) = 1 :=
    fun x hx ↦ by simp [hx]
  have hχ_out : ∀ x, x ∉ boxZ4 5 → (if x ∈ boxZ4 4 then (1 : ℝ) else 0) = 0 := fun x hx ↦ by
    have hnot : x ∉ boxZ4 4 := fun hm ↦ hx (boxZ4_mono (by omega : 4 ≤ 5) hm)
    simp [hnot]
  exact ⟨sum_mul_lapZ4_eq_sum_lapZ4_mul g _ hsupp0,
    (tentAnnulusWeight_support_annulus (R := 3) (by omega) G_z4 _ hχ_in hχ_out).1,
    discrete_green_tent_annulus_representation (R := 3) (by omega) G_z4 _ F hGreen hχ_in hχ_out⟩

/-- `WLGT3` & `WLGT4`: Quintic smoothstep bounds, `O(R⁻⁴)` weight bound, curl summation by parts,
    central-binomial `4^(2k)` bound, unimodality, and Poisson / Gaussian decay inequalities. -/
theorem wlgt3_wlgt4_quintic_curl_and_bessel (A : SiteZ4 → Fin 4 → ℝ) :
    quinticStep (-1) = 1 ∧
    quinticStep 2 = 0 ∧
    |quinticStep (3 / 4) - quinticStep (1 / 4)| ≤ 2 * |(3 / 4 : ℝ) - 1 / 4| ∧
    |tentAnnulusWeight (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 0| ≤
      ((1 : ℝ) * 1 + 8 * 1 * 1) / ((2 : ℕ) : ℝ) ^ 4 ∧
    (∑ x ∈ boxZ4 1, (if x = 0 then (1 : ℝ) else 0) * fieldStrengthZ4 A 0 1 x) =
      (∑ x ∈ boxZ4 1,
        (-(bwdDiffZ4 0 (fun z ↦ if z = 0 then (1 : ℝ) else 0) x) * A x 1 +
          bwdDiffZ4 1 (fun z ↦ if z = 0 then (1 : ℝ) else 0) x * A x 0)) ∧
    ((Nat.choose (2 * 3) 3 : ℝ)) ^ 2 * ((3 : ℝ) + 1) ≤ (4 : ℝ) ^ (2 * 3) ∧
    Nat.choose (2 * 3) (3 + 1 + 1) ≤ Nat.choose (2 * 3) (3 + 1) ∧
    1 - Real.exp (-2) ≤ 2 * 2 / (1 + 2) ∧
    (2 : ℝ) * Real.exp (-((2 : ℝ) ^ 2 / 2)) ≤ 1 := by
  have hsupp0 : ∀ x : SiteZ4, x ∉ boxZ4 0 → (if x = 0 then (1 : ℝ) else 0) = 0 := by
    intro x hx
    have hne : x ≠ 0 := fun h0 ↦ hx (by subst h0; simp [mem_boxZ4_iff, infNormZ4])
    simp [hne]
  have hlap1 : lapZ4 (fun _ ↦ (1 : ℝ)) 0 = 0 := by
    rw [lapZ4_eq_sum_secondDiff]; simp; norm_num
  have hwt := tentAnnulusWeight_abs_le_inv_pow4 (R := 2) (by omega)
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (C_0 := 1) (C_1 := 1) (C_χ1 := 1) (C_χ2 := 1)
    zero_le_one zero_le_one zero_le_one zero_le_one (y := 0)
    (by norm_num) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by rw [hlap1]; norm_num)
  exact ⟨quinticStep_c2_bounds.1 (-1) (by norm_num),
    quinticStep_c2_bounds.2.1 2 (by norm_num),
    quinticStep_c2_bounds.2.2.2 (1 / 4) (3 / 4),
    hwt,
    curl_summation_by_parts_eq_link_functional _ hsupp0 A 0 1,
    centralBinom_sq_mul_succ_le_four_pow 3,
    choose_two_mul_anti 3 1,
    poisson_inv_sqrt_bridge_ineqs.1 2 (by norm_num),
    poisson_inv_sqrt_bridge_ineqs.2 2⟩

end Aperanton.WeitzenbockLatticeGreenTent4D.Probe
