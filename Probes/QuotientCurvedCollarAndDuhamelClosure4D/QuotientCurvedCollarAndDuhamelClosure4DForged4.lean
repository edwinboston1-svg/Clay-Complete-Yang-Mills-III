/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Forged control 4 for `Aperanton.QuotientCurvedCollarAndDuhamelClosure4D`

Bends the covariance-amplitude non-negativity hypothesis `0 ≤ ε_cov` in
`plaqDistShell_card_le_and_duhamelCov_sum_le` (`QCCD3a`) to `-1 ≤ ε_cov`; must be rejected by the
Lean 4 kernel (`errors=1`, `warnings=0`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCurvedCollarAndDuhamelClosure4DForged4

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-- Forged: supplies `hε_bad : -1 ≤ ε_cov` where `0 ≤ ε_cov` is required in
    `plaqDistShell_card_le_and_duhamelCov_sum_le`. -/
theorem forged_negative_duhamel_cov_bound
    (μ : Measure Unit)
    {ε_cov : ℝ} (hε_bad : -1 ≤ ε_cov)
    (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 4),
      |duhamelActionCovPair μ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t| ≤
        ε_cov / ((plaqMinSiteDist 4 (![0] : Fin 1 → Site4D (cube4 4)) p + 1 : ℕ) : ℝ) ^ 6) :
    |∫ t in (0 : ℝ)..1, ∑ _p : Plaquette4D (cube4 4),
        duhamelActionCovPair μ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t| ≤
      6 * ((1 : ℕ) : ℝ) *
        (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := by
  have hfn : 0 ≤ ε_cov →
      |∫ t in (0 : ℝ)..1, ∑ _p : Plaquette4D (cube4 4),
          duhamelActionCovPair μ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t| ≤
        6 * ((1 : ℕ) : ℝ) *
          (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) * ε_cov := fun hε_nn ↦
    plaqDistShell_card_le_and_duhamelCov_sum_le.2.2 (Ω := Unit) μ
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      Nat.one_pos (![0] : Fin 1 → Site4D (cube4 4)) (fun _ _ ↦ 0) hε_nn hcov
  exact hfn hε_bad

end Aperanton.QuotientCurvedCollarAndDuhamelClosure4DForged4
