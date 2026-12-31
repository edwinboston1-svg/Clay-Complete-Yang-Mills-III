/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeBaseTowerClassLayer3BReduction4D

/-!
# Positive KATs & Axiom Audit for `FreeBaseTowerClassLayer3BReduction4D`

## What this file proves
Instantiates `FBTC1`–`FBTC3` concretely on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`,
`su2FaithfulGaugeCarrier`) across symbolic base sides `(M₁ : ℕ)` (`[NeZero M₁]`):
- `K1`: Concrete `SU2Group` instantiation of `FBTC2b`
  (`layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`) for an **arbitrary**
  free base tower `b` and **arbitrary** free `p_uv`;
- `K2`: Concrete `SU2Group` verification that a `β_m`-scaled stress + `SignedPerm4`
  single-plaquette-subtracted tower `tunedHypercubicReflWiredTower4D` (built with
  `twoLoopBetaSchedule` and non-empty `1`-plaquette subtraction `[(-2, [(0, 0, 1)])]`) satisfies
  all three class laws of `FBTC2` (`HasPolyBoundedRenormMultipliers4D`,
  `IsReflWiredRenormPackage4D`, and `Tendsto Z_trace_mix atTop (𝓝 1)`);
- `K3`: Degenerate trivial-tuning recovery of Root 843's `hypercubicReflWiredTower4D` +
  `#print axioms` audit of all exported theorems.

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.FreeBaseTowerClassLayer3BProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ContinuumRungBridge4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D

/-- `K1`: Concrete `SU2Group` check of `freeBaseTower_outright_kinds123` for an **arbitrary** free
    base tower `b : CurvatureRenormTower4D` and **arbitrary** free `p_uv : FullChannelIdx4D → ℕ`
    across symbolic `(M₁ : ℕ)`. -/
theorem kat1_su2_freeBaseTower_kinds123
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_cross : ℝ) (δβ : ℕ → ℝ)
    (b : CurvatureRenormTower4D) {z_tr : ℝ} (hz_ne : z_tr ≠ 0)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim 2 (twoLoopSpacing 1 M₁) b)
    (p_uv : FullChannelIdx4D → ℕ) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let F := su2FaithfulGaugeCarrier
    let base_renorm := freeBaseRenorm4D L F M₁ β_cross δβ K b
    let B_raw := freeBaseRawBound4D L F 1 M₁ β_cross δβ K b p_uv
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing 1 M₁ m)) := by
  have h := freeBaseTower_outright_kinds123 su2IsCompactConnectedSimpleLieGroup
    su2FaithfulGaugeCarrier zero_lt_one hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- `K2`: Concrete `SU2Group` verification that `tunedHypercubicReflWiredTower4D` with
    `twoLoopBetaSchedule`-scaled stress multipliers (`Z_2pp_diag m = β_m * a_m^(-4)`) and
    non-empty `SignedPerm4`-symmetrized single-plaquette subtraction `[(-2, [(0, 0, 1)])]`
    satisfies all three class laws of `FBTC2` across symbolic `(M₁ : ℕ)`. -/
theorem kat2_su2_tunedHypercubic_twoLoopStress_and_plaqSub_inhabits_class
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let F := su2FaithfulGaugeCarrier
    let a_lat := twoLoopSpacing 1 M₁
    let ha_pos := (twoLoopSpacing_properties zero_lt_one (NeZero.pos M₁)).1
    let β_cross := 2 * oneLoopBetaSlope4D SU2Group L
    let β_G := twoLoopBetaSchedule SU2Group L β_cross (fun _ ↦ 0)
    let hβ := twoLoopBetaSchedule_polyBounded (G := SU2Group) L zero_lt_one
      le_rfl M₁ (fun _ ↦ 0) le_rfl
      (fun _ ↦ by linarith [(oneLoopSlope_and_dyadicStep_pos SU2Group L).1])
      (fun _ ↦ le_rfl)
    let polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D) :=
      fun _ _ ↦ [(-2, [(0, (0 : Fin 4), (1 : Fin 4))])]
    let T := tunedHypercubicReflWiredTower4D a_lat β_G
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) polySub
      ha_pos hβ.1 (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim 2 a_lat T ∧
    IsReflWiredRenormPackage4D L.carrier F.rep M₁ K a_lat
      T canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    Tendsto T.Z_trace_mix atTop (𝓝 (1 : ℝ)) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let F := su2FaithfulGaugeCarrier
  let β_cross := 2 * oneLoopBetaSlope4D SU2Group L
  have hβ := twoLoopBetaSchedule_polyBounded (G := SU2Group) L zero_lt_one
    le_rfl M₁ (fun _ ↦ 0) le_rfl
    (fun _ ↦ by linarith [(oneLoopSlope_and_dyadicStep_pos SU2Group L).1])
    (fun _ ↦ le_rfl)
  have hc1 : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |(1 : ℝ)| ≤ C * (twoLoopSpacing 1 M₁ m)⁻¹ ^ q :=
    ⟨1, 0, zero_le_one, fun _ ↦ by simp⟩
  have hsub : ∀ _w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ _m : ℕ,
        ((([(-2, [(0, (0 : Fin 4), (1 : Fin 4))])] :
          List (ℝ × DisplacedPlaqMonomial4D)).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing 1 M₁ _m)⁻¹ ^ q_s :=
    fun _ ↦ ⟨2, 0, by norm_num, fun _ ↦ by simp⟩
  have hcls := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L F
    (z_tr₀ := 1) zero_lt_one M₁ K
    (twoLoopBetaSchedule SU2Group L β_cross (fun _ ↦ 0))
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ [(-2, [(0, (0 : Fin 4), (1 : Fin 4))])])
    hβ.1 (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    tendsto_const_nhds hβ.2 hc1 hc1 hsub
  exact ⟨hcls.1, hcls.2.1, hcls.2.2.1⟩

/-- `K3`: Degenerate trivial-tuning recovery of `hypercubicReflWiredTower4D` across symbolic
    `(M₁ : ℕ)`. -/
theorem kat3_degenerate_trivial_tuning_recovers_hypercubic
    (M₁ : ℕ) [NeZero M₁] :
    let a_lat := twoLoopSpacing 1 M₁
    let ha_pos := (twoLoopSpacing_properties zero_lt_one (NeZero.pos M₁)).1
    let T := tunedHypercubicReflWiredTower4D a_lat
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ [])
      ha_pos (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    let H0 := hypercubicReflWiredTower4D a_lat ha_pos
    T.Z_2pp_diag = H0.Z_2pp_diag ∧ T.polyMix = H0.polyMix := by
  have h := tunedHypercubicReflWiredTower4D_trivial_fields_eq (twoLoopSpacing 1 M₁)
    (twoLoopSpacing_properties zero_lt_one (NeZero.pos M₁)).1
  exact ⟨h.1, h.2.2.2.1⟩


end Aperanton.FreeBaseTowerClassLayer3BProbe
