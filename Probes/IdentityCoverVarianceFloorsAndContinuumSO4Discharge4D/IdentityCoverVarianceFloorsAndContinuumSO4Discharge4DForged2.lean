/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# Forged Control 2 for `Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D`

Tests that `hintr_mgf_of_collar_subWeibull_integer_moments` (`IVFS2b`) rejects weakening the
factorial growth exponent `(Nat.factorial n : ℝ) ^ (L_weib α)` to
`(Nat.factorial n : ℝ) ^ (L_weib α + 1)`, paired with the compiled `L_weib = 1` divergence
countermodel (`mvars=0`).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged2

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

noncomputable section

local instance icnrForged2Side_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- Compiled countermodel: at `L = 1`, `(1 / 2) ^ 4 * (4!) ^ 2 / 4! = 3 / 2 > 1` and
    `(1 / 2) ^ n * (n!) ^ 2 / n!` is non-summable (`¬ Summable`). -/
theorem countermodel_extra_factorial_power_not_summable :
    ¬ Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 /
      (Nat.factorial n : ℝ)) := by
  intro hsum
  have hlim := hsum.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at hlim
  have hge1 : ∀ n : ℕ, 4 ≤ n →
      (1 : ℝ) ≤ (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial n : ℝ) := by
    intro n hn
    have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsimp : (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial n : ℝ) =
        (Nat.factorial n : ℝ) / (2 : ℝ) ^ n := by
      field_simp [hfn_pos.ne']
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [hsimp, one_le_div (by positivity)]
    have hnat : 2 ^ n ≤ Nat.factorial n := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
      clear hn hfn_pos hsimp hlim hsum
      induction k with
      | zero => norm_num [Nat.factorial]
      | succ m ih =>
          have h2 : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by ring
          have hf : Nat.factorial (m + 1 + 4) = (m + 5) * Nat.factorial (m + 4) :=
            Nat.factorial_succ (m + 4)
          rw [h2, hf]
          exact Nat.mul_le_mul (by omega) ih
    exact_mod_cast hnat
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 / (Nat.factorial n : ℝ) < 1 :=
    hlim.eventually (Iio_mem_nhds one_pos)
  obtain ⟨N, hN4, hN_lt⟩ := (Filter.eventually_ge_atTop 4 |>.and hev_lt).exists
  linarith [hge1 N hN4]

/-- Deliberately forged invocation: weakens `(Nat.factorial n : ℝ) ^ (L_weib α)` to
    `(Nat.factorial n : ℝ) ^ (L_weib α + 1)` in `hintr_mgf_of_collar_subWeibull_integer_moments`.
    Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged2_extra_factorial_exponent_refused
    {ℓ_conf γ_lf M_mom r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hM_nn : 0 ≤ M_mom)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (hL_pos : ∀ α, 1 ≤ L_weib α)
    (c_mom C_lf_1 : FullChannelIdx4D → ℝ) (hc_pos : ∀ α, 0 < c_mom α)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (hmom_bent : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∀ᶠ m : ℕ in atTop,
        (∀ (n : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU3Group),
          ballCondExpect SU3Group
            (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
              (fun U ↦
                |annulusCondCentred SU3Group
                  (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField su3IsCompactConnectedSimpleLieGroup
                    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ℓ_conf M₁ β_cross δβ K base
                    p_uv α m) 0 U| ^ n)) W ≤
          M_mom *
            (c_mom α *
              ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv α)) ^ n *
            (Nat.factorial n : ℝ) ^ (L_weib α + 1)) ∧
        ymExpect4D SU3Group
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
          ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
          C_lf_1 α *
            Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    1 ≤ 2 + 2 * M_mom :=
  (hintr_mgf_of_collar_subWeibull_integer_moments (γ_lf := γ_lf) (r_UV := r_UV)
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) su3IsCompactConnectedSimpleLieGroup
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) hℓ hM_nn M₁ β_cross δβ β_sc K base
    L_weib p_uv hL_pos c_mom C_lf_1 hc_pos G_loc hG_meas hmom_bent).1

end

end Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged2
