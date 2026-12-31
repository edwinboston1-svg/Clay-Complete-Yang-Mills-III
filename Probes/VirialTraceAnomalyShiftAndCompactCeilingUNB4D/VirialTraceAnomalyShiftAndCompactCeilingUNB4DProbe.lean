/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D

/-!
# Positive Probe for `Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D` (`Wave 91`)
Exercises `VTAC1`, `VTAC2`, `VTAC3a`--`VTAC3b` (kept whole on `SU2Group` and `SUNGroup 3`), and
`VTAC4`, plus verbatim unbent copies of all four hypothesis-bending controls (`0` `: True`).
-/

set_option autoImplicit false

namespace Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D

noncomputable section

theorem probe_su2_su3_zero_shift :
    virialTraceShiftDensity SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 4 = 0 ∧
    defectSlope (G := SU2Group)
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 4 = 0 ∧
    virialTraceShiftDensity (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq 0 4 = 0 :=
  vtac_su2_su3_zero_coupling_checks

theorem probe_su3_iff_virialTraceShift :
    UnboundedCold
      (swapDefect4D (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq) ↔
      ∀ {B : ℝ}, 0 < B →
        ∃ (J : Set ℕ) (K : ℕ → ℝ),
          (∀ k ∈ J, 0 < K k) ∧
          (∀ k ∈ J, ∀ β : ℝ,
            lastColdOf (SUNGroup 3) (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
              (2 ^ k * 2) ≤ β → β ≤ B →
            swapDefect4D (SUNGroup 3)
              (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β
              (2 ^ k * 2) ≤ 1 / 75 →
            96 * ((2 ^ k * 2 : ℕ) : ℝ) ^ 4 *
              virialTraceShiftDensity (SUNGroup 3)
                (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β
                (2 ^ k * 2) ≤ K k) ∧
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
            atTop atTop :=
  unboundedCold_iff_compact_ceiling_virialTraceShift (SUNGroup 3)
    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) two_pos

theorem unbent_forged1_su2
    {M : ℕ} (hM : 0 < M)
    (hfreq : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (C_B : ℝ),
        J_B.Infinite ∧ 0 < C_B ∧
        ∀ k ∈ J_B, ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
          swapDefect4D SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          virialTraceShiftDensity SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_frequent_virialTraceShift SU2Group
    su2IsCompactConnectedSimpleLieGroup hM hfreq

theorem unbent_forged2_su2
    {M : ℕ} (hM : 0 < M)
    (hfreq : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (C_B : ℝ),
        J_B.Infinite ∧ 0 < C_B ∧
        ∀ k ∈ J_B, ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
          swapDefect4D SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          virialTraceShiftDensity SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_frequent_virialTraceShift SU2Group
    su2IsCompactConnectedSimpleLieGroup hM hfreq

theorem unbent_forged3_su2
    {M : ℕ} (hM : 0 < M)
    (hfreq : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (C_B : ℝ),
        J_B.Infinite ∧ 0 < C_B ∧
        ∀ k ∈ J_B, ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
          swapDefect4D SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          virialTraceShiftDensity SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_frequent_virialTraceShift SU2Group
    su2IsCompactConnectedSimpleLieGroup hM hfreq

theorem unbent_forged4_su2
    {M : ℕ} (hM : 0 < M)
    (hfreq : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (C_B : ℝ),
        J_B.Infinite ∧ 0 < C_B ∧
        ∀ k ∈ J_B, ∀ β : ℝ,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
            β ≤ B →
          swapDefect4D SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          virialTraceShiftDensity SU2Group
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_compact_ceiling_frequent_virialTraceShift SU2Group
    su2IsCompactConnectedSimpleLieGroup hM hfreq

end

end Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4DProbe
