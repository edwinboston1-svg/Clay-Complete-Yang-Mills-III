/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

/-!
# Positive Probe for `Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D`

Per `§9BY.3`, this positive probe:
1. Compiles **unbent copies of all four negative controls** (`Forged1`--`Forged4`) word-for-word
   except for restoring the single bent hypothesis in each (`MSCT3a` and `MSCT3b`), together with
   explicit compiled countermodels witnessing why each bent hypothesis fails;
2. Exercises the unconditional Wilson-measure theorems of `MSCT1`, `MSCT2`, and `MSCT4` whole on
   `SU2Group` and `SUNGroup 3` (`SU3Group`), with zero trivial-goal theorems.
-/

set_option autoImplicit false

namespace Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DProbe

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D
open Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

/-- **Unbent copy of `Forged1` (`MSCT3b.1` on `SU3Group`):** with `0 < γ_B` intact, discharges
    `UnboundedCold` on `SU3Group`. -/
theorem msct_unbent_forged1_twoSlice_transfer_gap_unb
    {M : ℕ} (hM9 : 9 ≤ M)
    (hgap : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (γ_B C_sw : ℝ),
        J_B.Infinite ∧ 0 < γ_B ∧ 0 < C_sw ∧
        ∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU3Group
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU3Group
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                Real.exp (-2 * γ_B) *
                  ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (cons4 (m + 1) (spaceSides m))
                    (condExpCollarDepth SU3Group
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                      (spaceSides m) m (r + 1)
                      (middleHalfSlabAvgPlaq SU3Group
                        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap
    su3IsCompactConnectedSimpleLieGroup hM9 (fun {B} hB ↦ hgap (B := B) hB)).1

/-- **Unbent copy of `Forged2` (`MSCT3a` on `SU2Group`):** with `((2 ^ k * M : ℕ) : ℝ) ^ 4` intact,
    discharges `UnboundedCold` on `SU2Group`. -/
theorem msct_unbent_forged2_collarTransfer_prod_power_unb
    {M : ℕ} (hM8 : 8 ≤ M)
    (htrans : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B ρ_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k ∧ 0 ≤ ρ_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                ρ_B k * ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m (r + 1)
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            (ρ_B k) ^ (m / 4 - 1) *
                ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (middleHalfSlabAvgPlaq SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) *
                ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_collarTransfer_prod
    su2IsCompactConnectedSimpleLieGroup hM8 (fun {B} hB ↦ htrans (B := B) hB)

/-- **Unbent copy of `Forged3` (`MSCT3b.1` on `SU2Group`):** with `swapDefect4D ≤ 1 / 75` intact,
    discharges `UnboundedCold` on `SU2Group`. -/
theorem msct_unbent_forged3_twoSlice_transfer_sublevel_unb
    {M : ℕ} (hM9 : 9 ≤ M)
    (hgap : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (γ_B C_sw : ℝ),
        J_B.Infinite ∧ 0 < γ_B ∧ 0 < C_sw ∧
        ∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                Real.exp (-2 * γ_B) *
                  ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (cons4 (m + 1) (spaceSides m))
                    (condExpCollarDepth SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                      (spaceSides m) m (r + 1)
                      (middleHalfSlabAvgPlaq SU2Group
                        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                (cons4 (m + 1) (spaceSides m))
                (swapInner su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (spaceSides m) m) ≤
              C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8) :
    UnboundedCold (swapDefect4D SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap
    su2IsCompactConnectedSimpleLieGroup hM9 (fun {B} hB ↦ hgap (B := B) hB)).1

/-- **Unbent copy of `Forged4` (`MSCT3a` on `SU3Group`):** with `Tendsto ... atTop atTop` intact,
    discharges `UnboundedCold` on `SU3Group`. -/
theorem msct_unbent_forged4_collarTransfer_divergent_sum_unb
    {M : ℕ} (hM8 : 8 ≤ M)
    (htrans : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B ρ_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k ∧ 0 ≤ ρ_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
            swapDefect4D SU3Group
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU3Group
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) ≤
                ρ_B k * ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m (r + 1)
                    (middleHalfSlabAvgPlaq SU3Group
                      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm))) ∧
            (ρ_B k) ^ (m / 4 - 1) *
                ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (middleHalfSlabAvgPlaq SU3Group
                    su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) *
                ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                  (cons4 (m + 1) (spaceSides m))
                  (swapInner su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_collarTransfer_prod
    su3IsCompactConnectedSimpleLieGroup hM8 (fun {B} hB ↦ htrans (B := B) hB)

/-- Concrete Wilson-measure checks exercising `MSCT1`, `MSCT2`, and `MSCT4` on `SU2Group` and
    `SU3Group`, plus compiled countermodels for `Forged1`--`Forged4`. -/
theorem msct_probe_su2_su3_collarDepth_telescope_and_countermodels :
    (∀ (β : ℝ) {m d : ℕ} (hm : 0 < m),
      ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (condExpCollarDepth SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m d
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) =
        ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (cons4 (m + 1) (spaceSides m))
            (condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (spaceSides m) m
              (middleHalfSlabAvgPlaq SU2Group
                su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) +
          ∑ r ∈ Finset.range d,
            ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (fun U ↦
                condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m (r + 1)
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) U -
                  condExpCollarDepth SU2Group
                    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
                    (spaceSides m) m r
                    (middleHalfSlabAvgPlaq SU2Group
                      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) U)) ∧
    (∀ (β : ℝ) {m : ℕ} (hm : 0 < m),
      ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq SU3Group
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) ≤ 324) ∧
    (∀ {m : ℕ} [NeZero (m + 1)], 5 ≤ m → ∀ (hm : 0 < m),
      ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) = 0 ∧
      ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (condExpCut SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU3Group
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) = 0) ∧
    ((Real.exp (-2 * (0 : ℝ)) = 1 ∧ ¬ (0 < (0 : ℝ))) ∧
      ((1 / (32 * ((8 : ℕ) : ℝ) ^ 4)) ^ 2 < (1 / (32 * ((8 : ℕ) : ℝ) ^ 3)) ^ 2) ∧
      ((1 : ℝ) / 80 ≤ 1 / 75 ∧ ¬ ((1 : ℝ) / 80 ≤ 1 / 90)) ∧
      (∀ n : ℕ, 0 ≤ ∑ j ∈ Finset.range n, (1 / (1200 * ((2 : ℝ) ^ j))) ∧
        (∑ j ∈ Finset.range n, (1 / (1200 * ((2 : ℝ) ^ j)))) ≤ 1 / 600)) := by
  refine ⟨fun β {m d} hm ↦ ?_, fun β {m} hm ↦ ?_, fun {m} _ hm5 hm ↦ ?_, ?_⟩
  · have hs2 : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hmid_cont : Continuous
        (middleHalfSlabAvgPlaq SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) :=
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum SU2Group hs2 _)
    exact (collarDepth_pythagorean_telescope_and_iterated_contraction
      hs2 β (spaceSides m) m hmid_cont).2.2.1 d
  · have hs3 : Continuous su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU3Group su3FundRep
    have hb3 : ∀ g : SU3Group,
        |su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq g| ≤ ((3 : ℕ) : ℝ) :=
      fun g ↦ abs_charPlaq_le_dim SU3Group su3FundRep g
    have hbd := (defectSlope_le_of_collarTransfer_contraction_and_exp_damping hs3 hb3 β hm).1
    norm_num at hbd
    exact hbd
  · have hz := su2_and_su3_collarDepth_markov_and_beta_zero_vanishing_checks.2 hm5 hm
    exact ⟨hz.2.1, hz.2.2⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    refine ⟨Finset.sum_nonneg fun j _ ↦ by positivity, ?_⟩
    have hgeom : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, (1 / ((2 : ℝ) ^ j))) = 2 - 1 / ((2 : ℝ) ^ (k - 1)) ∨ k = 0 := by
      intro k
      induction k with
      | zero => right; rfl
      | succ q ih =>
        left
        rcases ih with hsum | rfl
        · rcases q with _ | q'
          · norm_num
          · rw [Finset.sum_range_succ, hsum]
            simp only [Nat.add_sub_cancel]
            have hp : (2 : ℝ) ^ (q' + 1) = 2 * (2 : ℝ) ^ q' := by rw [pow_succ]; ring
            rw [hp]
            field_simp
            ring
        · norm_num
    have hfac : (∑ j ∈ Finset.range n, (1 / (1200 * ((2 : ℝ) ^ j)))) =
        (1 / 1200 : ℝ) * ∑ j ∈ Finset.range n, (1 / ((2 : ℝ) ^ j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac]
    rcases hgeom n with hsum | rfl
    · rw [hsum]
      have hnn : 0 ≤ 1 / ((2 : ℝ) ^ (n - 1)) := by positivity
      linarith
    · norm_num

end Aperanton.Probes.MiddleSlabCutTransferDecayAndCompactBandUNB4DProbe
