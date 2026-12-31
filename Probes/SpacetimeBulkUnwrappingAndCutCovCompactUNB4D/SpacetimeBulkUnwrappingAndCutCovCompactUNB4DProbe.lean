/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

/-!
# Positive Probe for `Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`

Per `§9BY.3` and `§9CS.10`, this positive probe:
1. Compiles **unbent copies of all four negative controls** (`Forged1`--`Forged4`) word-for-word
   except for restoring the single bent hypothesis in each (`SBUC2` and `SBUC3a`);
2. Exercises the unconditional Wilson-measure theorems of `SBUC1`--`SBUC4` whole on `SU2Group`,
   `SUNGroup 3` (`SU3Group`), `SONGroup 3` (`SO(3)`), `Spin4kGroup 2` (`Spin(8)`), and all `20`
   constructors of `CompactSimpleGaugeFamily`, with zero trivial-goal theorems.
-/

set_option autoImplicit false

namespace Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DProbe

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.UnboundedCold Aperanton.Psychrotes
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.UVOctaveScales4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D (su2MixedPlaqLogCurv)
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

/-- **Unbent copy of `Forged1` (`SBUC2` on `SU2Group`):** with `swapDefect4D ≤ 1 / 75` intact,
    proves the unconditional cut-projected variance-product bound on `defectSlope`. -/
theorem unbent_forged1_middleHalfSlab_cutProj_slope
    {β : ℝ} {m : ℕ} [NeZero (m + 1)] (hm : 0 < m)
    (hβ : 0 ≤ β)
    (hsub : swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (m + 1) ≤ 1 / 75) :
    defectSlope (G := SU2Group)
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (m + 1) ≤
      32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
        Real.sqrt (ymVar4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) *
        Real.sqrt (ymVar4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m)) :=
  ((defectSlope_le_of_middleHalfSlab_var_and_cutProj_var
    (continuous_charPlaq SU2Group su2FundRep) hm).2 hβ hsub).1

/-- **Unbent copy of `Forged2` (`SBUC3a.1` on `#P1 SU3Group`):** with the
    `((2 ^ k * M : ℕ) : ℝ) ^ 4` 4D volume power intact in the open side-after-ceiling
    variance-product hypothesis, discharges `UnboundedCold` on `SU3Group`. -/
theorem unbent_forged2_sideAfterCeiling_cutVar_power_unb
    {M : ℕ} (hM2 : 2 ≤ M)
    (hgen : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ,
            lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (2 ^ k * M) ≤ 1 / 75 →
            ymVar4D SU3Group
                su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (condExpCut SU3Group
                  su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m
                  (middleHalfSlabAvgPlaq SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) *
              ymVar4D SU3Group
                su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_of_compact_ceiling_middleSlab_cutCov
    su3IsCompactConnectedSimpleLieGroup hM2).1 (fun {B} hB ↦ hgen (B := B) hB)

/-- **Unbent copy of `Forged3` (`SBUC3a.2` on `SU2Group`):** with the `1 / 75` sublevel band intact
    in the open susceptibility × cut-variance hypothesis, discharges `UnboundedCold` on
    `SU2Group`. -/
theorem unbent_forged3_susceptibility_cutVar_sublevel_unb
    {M : ℕ} (hM2 : 2 ≤ M)
    (hsusc_cut : ∀ {B : ℝ}, 0 < B → ∃ (χ_B C_cut : ℝ), 0 < χ_B ∧ 0 < C_cut ∧
      ∀ (k m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
        m + 1 = 2 ^ k * M →
        ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
          β ≤ B →
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (2 ^ k * M) ≤ 1 / 75 →
          ymVar4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) ≤
            χ_B / ((2 ^ k * M : ℕ) : ℝ) ^ 4 ∧
          ymVar4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (spaceSides m) m) ≤
            C_cut * ((k : ℝ) + 1) ^ 2 /
              (1024 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_of_compact_ceiling_middleSlab_cutCov
    su2IsCompactConnectedSimpleLieGroup hM2).2 (fun {B} hB ↦ hsusc_cut (B := B) hB)

/-- **Unbent copy of `Forged4` (`SBUC3a.1` on `#P1 SU3Group`):** with the divergent reciprocal sum
    `atTop` intact in the open side-after-ceiling hypothesis, discharges `UnboundedCold`. -/
theorem unbent_forged4_sideAfterCeiling_divergent_sum_unb
    {M : ℕ} (hM2 : 2 ≤ M)
    (hgen : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ,
            lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (2 ^ k * M) ≤ 1 / 75 →
            ymVar4D SU3Group
                su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (condExpCut SU3Group
                  su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m
                  (middleHalfSlabAvgPlaq SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) *
              ymVar4D SU3Group
                su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_of_compact_ceiling_middleSlab_cutCov
    su3IsCompactConnectedSimpleLieGroup hM2).1 (fun {B} hB ↦ hgen (B := B) hB)

/-- Concrete Wilson-measure check exercising `SBUC1`, `SBUC3c`, `SBUC4a`, and `SBUC4b` whole on
    `SU2Group`, `SU3Group`, `SONGroup 3`, `Spin4kGroup 2`, and all `20` families. -/
theorem probe_su2_su3_so3_spin8_and_all20_sbuc :
    (∀ (β : ℝ) {m : ℕ} (hm : 0 < m) (v : Site3D (spaceSides m))
      (U : Link4D (cons4 (m + 1) (spaceSides m)) → SU2Group),
      swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m
          (Peristrophe.shiftConfig (consSite4D 0 v) U) =
        swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (spaceSides m) m U ∧
      ymCov4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m) =
        ymCov4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
          (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m)) ∧
    (∀ {m : ℕ} [NeZero (m + 1)] (hm : 0 < m),
      ymCov4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
        (cons4 (m + 1) (spaceSides m))
        (middleHalfSlabAvgPlaq SU3Group
          su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)
        (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (spaceSides m) m) = 0 ∧
      defectSlope (G := SU3Group)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 (m + 1) = 0) ∧
    (∀ tag : CompactSimpleGaugeFamily,
      (isCyclicSCTag20 tag.tag = true ∧ tag.pi1Order = 1) ∨
      (∃ (k : ℕ) (hk : 2 ≤ k), tag = .spinDeven k hk ∧
        killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
        (MonoidHom.id (Spin4kGroup k)).ker = ⊥) ∨
      (2 ≤ tag.pi1Order)) ∧
    (su2MixedPlaqLogCurv (1 / 4) 0 = 1 ∧ ¬ SimplyConnectedSpace (SONGroup 3)) := by
  refine ⟨fun β {m} hm v U ↦
    ⟨swapInner_spatialShift_invariant
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m v U,
     (ymCov4D_midpoint_eq_bulkInteriorAvgPlaq
      (continuous_charPlaq SU2Group su2FundRep) β hm).2.2.1.2⟩,
    ?_, fun tag ↦ (all20_middleSlab_unwrapping_and_layer3A_partition tag).2,
    ⟨sbuc_su2_mixedAction_logConcavity_vs_bhanotCreutz_and_so3_spin8_foils.1.2.1,
     sbuc_su2_mixedAction_logConcavity_vs_bhanotCreutz_and_so3_spin8_foils.2.2.1⟩⟩
  intro m _ hm
  exact ⟨(su2_and_su3_beta_zero_bulkUnwrapping_and_cutVar_checks.2.1 hm).2.2.1,
    (su2_and_su3_beta_zero_bulkUnwrapping_and_cutVar_checks.2.1 hm).2.2.2⟩

end Aperanton.Probes.SpacetimeBulkUnwrappingAndCutCovCompactUNB4DProbe
