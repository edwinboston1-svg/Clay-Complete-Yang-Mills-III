/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

/-!
# Known-Answer Probe and Axiom Audit for Subtracted-Tower Stress and Sub-Weibull Welds

Exercises concrete known answers on special unitary groups:
- `kat1_wickProperSubList_counts`: two-plaquette words carry 2 proper non-empty counterterms and
  three-plaquette words carry 6 proper non-empty counterterms;
- `kat2_su2_meanSubtractedTunedTower_classLaws`: tuned mean-subtracted tower with two-loop beta
  schedule satisfies all three Free-Base-Tower Class laws with zero extra subtraction premises;
- `kat3_sun2_stress_dichotomy_cube4_4`: concrete four-torus stress second-moment dichotomy
  between inverse-square unscaled moments and coupling-uniform scaled moments;
- `kat4_multinomial_and_zero_beta`: concrete multinomial factorial check (720 <= 2304) and zero
  coupling exponential moment check.
-/

set_option autoImplicit false

namespace Aperanton.MeanSubtractedTunedTowerProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D

/-- `K1`: Exact counterterm counts `2^2 - 2 = 2` (`k = 2`) and `2^3 - 2 = 6` (`k = 3`). -/
theorem kat1_wickProperSubList_counts :
    (wickProperSubList (fun _ ↦ (1 : ℝ))
      [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4)), (0, 0, 1)]).length = 2 ∧
    (wickProperSubList (fun _ ↦ (1 : ℝ))
      [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4)), (0, 0, 1), (0, 2, 3)]).length = 6 :=
  ⟨rfl, rfl⟩

/-- `K2`: Concrete `SU2Group` inhabitation of Root 846's 3-law class by
    `meanSubtractedTunedTower4D` along `twoLoopBetaSchedule` (`δβ = 0`). -/
theorem kat2_su2_meanSubtractedTunedTower_classLaws
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let L := su2IsCompactConnectedSimpleLieGroup
    let F := su2FaithfulGaugeCarrier
    let β_G := twoLoopBetaSchedule SU2Group L (2 * oneLoopBetaSlope4D SU2Group L) (fun _ ↦ 0)
    have hβ := twoLoopBetaSchedule_polyBounded L (ℓ_conf := 1) (B_δ := 0)
      zero_lt_one le_rfl M₁ (fun _ ↦ 0) le_rfl
      (fun _ ↦ neg_nonpos.mpr (oneLoopSlope_and_dyadicStep_pos SU2Group L).1.le)
      (fun _ ↦ le_rfl)
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim 2 (twoLoopSpacing 1 M₁)
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
        (twoLoopSpacing 1 M₁) β_G (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (twoLoopSpacing_properties zero_lt_one (NeZero.pos M₁)).1 hβ.1
        (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)) ∧
    IsReflWiredRenormPackage4D L.carrier F.rep M₁ K (twoLoopSpacing 1 M₁)
      (meanSubtractedTunedTower4D L.carrier.wilsonPlaq (twoLoopTorusSide M₁ K)
        (twoLoopSpacing 1 M₁) β_G (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (twoLoopSpacing_properties zero_lt_one (NeZero.pos M₁)).1 hβ.1
        (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one))
      canonicalReflWiredPUV nonTagBijectiveEmbed := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let L := su2IsCompactConnectedSimpleLieGroup
  let F := su2FaithfulGaugeCarrier
  let β_G := twoLoopBetaSchedule SU2Group L (2 * oneLoopBetaSlope4D SU2Group L) (fun _ ↦ 0)
  have hβ := twoLoopBetaSchedule_polyBounded L (ℓ_conf := 1) (B_δ := 0)
    zero_lt_one le_rfl M₁ (fun _ ↦ 0) le_rfl
    (fun _ ↦ neg_nonpos.mpr (oneLoopSlope_and_dyadicStep_pos SU2Group L).1.le)
    (fun _ ↦ le_rfl)
  have h1_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |(1 : ℝ)| ≤ C * (twoLoopSpacing 1 M₁ m)⁻¹ ^ q :=
    ⟨1, 0, zero_le_one, fun _ ↦ by simp⟩
  have hcl := meanSubtractedTunedTower4D_classLaws_and_cellRefl0 L F
    (z_tr₀ := 1) zero_lt_one M₁ K β_G (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    hβ.1 (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) tendsto_const_nhds
    hβ.2 h1_poly h1_poly
  exact ⟨hcl.1, hcl.2.1⟩

/-- `K3`: Concrete `SUNGroup 2` (`cube4 4`) stress `L^2` scaling dichotomy (`O(1 / β^2)` vs
    `O(1)`). -/
theorem kat3_sun2_stress_dichotomy_cube4_4 {β : ℝ} (hβ : 0 < β) :
    let s := charPlaq (SUNGroup 2) (sunFundRep 2)
    ymExpect4D (SUNGroup 2) s β (cube4 4)
        (fun U ↦ |plaqStressTensorField s 0 1 0 U| ^ 2) ≤
      Real.exp (25 * ((2 : ℝ) ^ 2)) * (3 / ((2 : ℝ) * β)) ^ 2 * (Nat.factorial 2 : ℝ) ∧
    ymExpect4D (SUNGroup 2) s β (cube4 4)
        (fun U ↦ |(1 * β) * plaqStressTensorField s 0 1 0 U| ^ 2) ≤
      Real.exp (25 * ((2 : ℝ) ^ 2)) * (3 * |(1 : ℝ)| / (2 : ℝ)) ^ 2 * (Nat.factorial 2 : ℝ) :=
  sun_stress_moment_dichotomy_unscaled_vs_tuned (N_c := 2) (n_side := 2) (M := 4) (k := 2)
    (by decide) (by decide) rfl hβ 1 0 1 0 (by decide)

/-- `K4`: Multinomial `(2 * 3)! ≤ 2^6 * (3!)^2` (`720 ≤ 2304`) and degenerate `β = 0` MGF `= 1`. -/
theorem kat4_multinomial_and_zero_beta :
    Nat.factorial (2 * 3) ≤ 2 ^ (2 * 3) * (Nat.factorial 3) ^ 2 ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (cube4 4) (fun _ ↦ Real.exp 0) = 1 :=
  ⟨multinomial_factorial_le_pow_mul_factorial_pow 2 3,
    (subtractedPlaqCombo_zero_beta_mgf_eq_one (charPlaq SU2Group su2FundRep)
      (continuous_charPlaq SU2Group su2FundRep) 4 [] (R := 5) (by decide)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      (fun _ ↦ 4) 0).2⟩

#print axioms kat1_wickProperSubList_counts
#print axioms kat2_su2_meanSubtractedTunedTower_classLaws
#print axioms kat3_sun2_stress_dichotomy_cube4_4
#print axioms kat4_multinomial_and_zero_beta

end Aperanton.MeanSubtractedTunedTowerProbe
