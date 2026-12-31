/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

/-!
# Verification Probe (`k1`–`k5`) for `Aperanton.CurvedShellSubGaussianAndHoffBMaster4D`
(`CSHM1`–`CSHM5`)

Instantiates all five `CSHM` theorem groups concretely on `linkHaar4D SU2Group (cube4 2)` and
`su2IsCompactConnectedSimpleLieGroup`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellSubGaussianAndHoffBMaster4DProbe

open Filter Set Topology MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

private lemma k1_cshm1_zero_fib_one_eighteenth :
    (1 / 18 : ℝ) * ∑ _b : Fin 1, ∑ _i : Fin 0, ((0 : ℝ)) ^ 2 ≤ ∑ _b : Fin 1, (0 : ℝ) :=
  allM0_curved_fibre_one_eighteenth_floor
    (fun (_ : Fin 0) (_ : Fin 0) ↦ 0) (fun _ _ ↦ 0) (fun (_ : Fin 0) _ _ ↦ 0)
    (fun b _ ↦ b) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (ε_sf := 1 / 4) (δ_curv := 1 / 36) le_rfl le_rfl
    (fun _ p ↦ Fin.elim0 p) (fun r ↦ Fin.elim0 r) (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma k2_cshm2_su2_herbst_zero_observable (t : ℝ) :
    ∫ _U : Link4D (cube4 2) → SU2Group, Real.exp (t * (0 : ℝ)) ∂(linkHaar4D SU2Group (cube4 2)) ≤
      Real.exp ((1 / 2) * ((1 : ℝ) ^ 2 / 1) * t ^ 2) :=
  herbst_lsi_subgaussian_mgf_le (linkHaar4D SU2Group (cube4 2)) aestronglyMeasurable_const
    (B_X := 0) one_pos (fun _ ↦ by simp) (by simp)
    (fun s ↦ by
      simp only [mul_zero, Real.exp_zero, integral_zero, integral_const, probReal_univ, one_smul,
        Real.log_one, sub_self, mul_one]
      positivity) t

private lemma k3_cshm3_gd2_tail_at_170 :
    96 * (16 * Real.exp (-(3 / 4 : ℝ) * 170 * (1 / 12 : ℝ))) < 1 / 16 :=
  (gd2_block96_complement_tail_at_164 (by norm_num : (164 : ℝ) ≤ 170)).2

private lemma k4_cshm4_su2_dgsd_tower_zero :
    ∫ ω : Link4D (cube4 2) → SU2Group,
        (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
          (fun _ ↦ Real.exp (1 * (0 : ℝ)) * ∏ _j ∈ Finset.range 0, (1 : ℝ)) ω
          ∂(linkHaar4D SU2Group (cube4 2)) ≤
      Real.exp (1 / 2) *
        Real.exp ((1 / 2) * (1 * (2 : ℝ)⁻¹ ^ 4 + (0 * (2 : ℝ)⁻¹ ^ 4) ^ 2) * 1 ^ 2) :=
  multiscale_tower_subgaussian_mgf_of_dgsd_sum (linkHaar4D SU2Group (cube4 2))
    Set.univ MeasurableSet.univ (fun _ _ ↦ 1) (fun _ ↦ 0)
    aestronglyMeasurable_const (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ _ ↦ zero_le_one) (fun _ ↦ 0)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (by simp only [Finset.range_zero, Finset.sum_empty]; positivity)

private lemma k5_cshm5_su2_uvCapped_hoffB
    (β_lat : ℕ → ℝ)
    (hsplit_uv :
      let r_UV := ((1 : ℝ) / (4 : ℕ)) / (2 : ℝ) ^ 2
      ∀ (k : ℕ), 2 ≤ k → ∀ {δ_uv : ℝ}, 0 < δ_uv → δ_uv ≤ r_UV →
        ∃ C_span : ℝ,
          ∀ᶠ m : ℕ in atTop,
            ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)),
              (∀ i j : Fin k, i ≠ j →
                ∀ z : Site4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)),
                  SiteNear4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)) 1 (σ i) z →
                  ¬ SiteNear4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)) 1 (σ j) z) →
              (∀ i j : Fin k, i ≠ j →
                δ_uv / 3 ≤ twoLoopSpacing 1 4 m *
                  (torusInfDist (twoLoopTorusSide 4 (fun n ↦ n + 1) m) (σ i) (σ j) : ℝ)) →
              |ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  (β_lat m) (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m))
                  (fun U ↦ ∏ i : Fin k,
                    centred su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
                      (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m))
                      (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
                      (σ i) U)| ≤
                (killingRatio su2IsCompactConnectedSimpleLieGroup) ^ k * (1 : ℝ) ^ k *
                  (Nat.factorial k : ℝ) ^ 2 *
                  (twoLoopSpacing 1 4 m) ^ (4 * k) * δ_uv ^ (-(4 * (k : ℤ))) +
                  C_span * Real.exp (-(kappaBanachUV * δ_uv / twoLoopSpacing 1 4 m))) :
    Nat.floor ((1 / 32 : ℝ) / (32 * twoLoopSpacing 1 4 5)) ≤ 2 ^ (5 - 2) := by
  have hk_ir : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  exact (curved_uvCapped_hoffB_twoLoopSchedule_master su2IsCompactConnectedSimpleLieGroup
    (ℓ_conf := 1) (C₀ := 1) one_pos le_rfl (M₀ := 4) 2 hk_ir β_lat hsplit_uv).1
    (by decide) (by norm_num) (by norm_num)

end Aperanton.CurvedShellSubGaussianAndHoffBMaster4DProbe
