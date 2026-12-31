/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D

/-!
# Positive KATs & Axiom Audit for `FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D`
-/

set_option autoImplicit false

namespace Aperanton.FullMeasureAlgebraicCollarProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.ClayMillenniumSpec4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
open Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D

/-- `K1`: Strict generalization check: `AlgebraicCollarContinuumSO4MasterHyp` implies
    `FullMeasureAlgebraicCollarContinuumSO4MasterHyp` on `SU2Group`. -/
theorem kat1_su2_fullMeasureMaster_generalizes_algebraicCollarMaster
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    (F_sc : FaithfulGaugeCarrier SU2Group L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hmast : AlgebraicCollarContinuumSO4MasterHyp F_sc L F_sc hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal) :
    FullMeasureAlgebraicCollarContinuumSO4MasterHyp F_sc L F_sc hℓ M₁
      β_cross δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal :=
  fullMeasureMaster_of_algebraicCollarMaster F_sc L F_sc hplaq hℓ M₁ β_cross δβ β_sc K ν₀
    hK_top hC₀ S hlaws ho4 hreal hmast

/-- `K2`: Concrete `SU2Group` `cube4 6` degenerate `β = 0` satisfaction of the full-measure
    separated `n`-point collar clause at `M_mgf = 1, C_lf_joint = 0` across all `n : ℕ`. -/
theorem kat2_su2_zero_beta_fullMeasureJointCollar_satisfied
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Fin n → Site4D (cube4 6)) :
    let s₀ := charPlaq SU2Group su2FundRep
    ∃ (G_joint : Set (Link4D (cube4 6) → SU2Group))
      (Y : Fin n → (Link4D (cube4 6) → SU2Group) → ℝ),
      MeasurableSet G_joint ∧
      (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
      (∀ i : Fin n, ∀ U ∈ G_joint,
        |annulusCondCentred SU2Group s₀ 0 6 2 (plaqCubeCellField s₀) (σ i) U| ≤
          1 * ((2 : ℝ)⁻¹) ^ (4 : ℕ) * (Y i U) ^ (1 : ℕ)) ∧
      Integrable
        (fun U ↦ wilsonBoltzmann4D s₀ 0 U *
          G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
        (linkHaar4D SU2Group (cube4 6)) ∧
      ymExpect4D SU2Group s₀ 0 (cube4 6)
        (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ (1 : ℝ) ^ n ∧
      ymExpect4D SU2Group s₀ 0 (cube4 6)
        (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (0 : ℝ) * Real.exp (-(1 * (2 : ℝ))) :=
  fullMeasureJointCollar_zero_beta_satisfied_at_M_mgf_one SU2Group
    (continuous_charPlaq SU2Group su2FundRep) 6 2
    (fun _ ↦ plaqCubeCellField (charPlaq SU2Group su2FundRep))
    (fun _ x ↦ continuous_plaqCubeCellField (continuous_charPlaq SU2Group su2FundRep) x)
    (fun _ x u U ↦ plaqCubeCellField_shift (charPlaq SU2Group su2FundRep) x u U)
    (fun _ z _ _ hU ↦ plaqCubeCellField_congr_ballLinkPred (charPlaq SU2Group su2FundRep)
      (by omega : 1 ≤ 2) z hU)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ 4) (fun _ ↦ 1) 1 n αs σ

/-- `K3`: Concrete `n = 1` refusal of `M_mgf = 1 / 2 < 1` along `twoLoopSpacing`. -/
theorem kat3_su2_refutes_M_mgf_half_along_twoLoopSpacing :
    ¬ (∀ᶠ m : ℕ in atTop,
      (∀ _i : Fin 1,
        ∀ _U ∈ (Set.univ : Set (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group)),
          (0 : ℝ) ≤ 0) ∧
      Integrable (fun U ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) 0 U *
        (Set.univ : Set (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group)).indicator
          (fun _W ↦ Real.exp (∑ _i : Fin 1, (0 : ℝ))) U)
        (linkHaar4D SU2Group (cube4 (twoLoopTorusSide 2 id m))) ∧
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0
        (cube4 (twoLoopTorusSide 2 id m))
        ((Set.univ : Set (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group)).indicator
          (fun _W ↦ Real.exp (∑ _i : Fin 1, (0 : ℝ)))) ≤ (1 / 2 : ℝ) ^ 1 ∧
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0
        (cube4 (twoLoopTorusSide 2 id m))
        ((Set.univ : Set (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
        (1 : ℝ) * Real.exp
          (-(1 * (uvAnnulusRadius 1 (twoLoopSpacing 1 2 m) : ℝ)))) :=
  (fullMeasureJointCollar_forces_one_le_M_mgf_and_refutes_lt_one SU2Group
    (continuous_charPlaq SU2Group su2FundRep)).2 (by norm_num : (1 / 2 : ℝ) < 1)
    one_pos one_pos one_pos 2 id (fun _ ↦ 0) (fun _ ↦ Set.univ) (fun _ _ _ ↦ 0)
    (fun _ ↦ MeasurableSet.univ)


end Aperanton.FullMeasureAlgebraicCollarProbe
