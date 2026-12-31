/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D

/-!
# Negative Control `Forged3` (Mercator Pole `q ≤ 1` vs `q < 1`) for
`Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D`

Weakens `(hq : |α| * η * S_ct < 1)` to `(hq_bad : |α| * η * S_ct ≤ 1)` in
`combesThomas_log_det_rem3_banach_and_wrap_le` (where `1 - q = 0` diverges). Must fail with
`LEAN_RC=1` (`errors=1`, `warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DForged3

open Finset Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.PerturbativeUVDriftCone4D

local instance instNeZeroBoxFull_ctld_f3 : ∀ μ : Fin 4, NeZero (boxFull4D 4 μ) := fun μ ↦
  ⟨by fin_cases μ <;> simp [boxFull4D]⟩

theorem forged3_mercator_pole_q_eq_one
    (K : Matrix (Site4D (boxFull4D 4) × Fin 2) (Site4D (boxFull4D 4) × Fin 2) ℝ)
    (κ η : ℝ) (hκ : 0 < κ) (hη : 0 ≤ η)
    (hK : ∀ (x y : Site4D (boxFull4D 4)) (a b : Fin 2),
      |K (x, a) (y, b)| ≤ η * Real.exp (-κ * (torusPairDist4D x y : ℝ)))
    (hq_bad : (Fintype.card (Fin 2) : ℝ) * η * ((2 / (1 - Real.exp (-(κ / 8)))) ^ 4) ≤ 1)
    (N_ord : ℕ) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    let q : ℝ := (Fintype.card (Fin 2) : ℝ) * η * S_ct
    let B_rem3 : ℝ := ((Fintype.card (Fin 2) : ℝ) * η) ^ 3 * S_ct ^ 2 / (1 - q)
    ((∑ X : Finset (Site4D (boxFull4D 4)), detRem3Polymer K N_ord X) =
      ∑ m ∈ Finset.range N_ord,
        ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * Matrix.trace (K ^ (m + 3))) ∧
    polymerBanachNorm (κ / 2) (torusSpan4D (boxFull4D 4))
        (fun X ↦ if (0 : Site4D (boxFull4D 4)) ∈ X then detRem3Polymer K N_ord X else 0) ≤
      B_rem3 ∧
    (∀ L_wrap : ℕ,
      |∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D (boxFull4D 4)) ↦
            L_wrap ≤ torusSpan4D (boxFull4D 4) X),
          detRem3Polymer K N_ord X| ≤
        (Fintype.card (Site4D (boxFull4D 4)) : ℝ) * B_rem3 *
          Real.exp (-(κ / 2) * (L_wrap : ℝ))) :=
  combesThomas_log_det_rem3_banach_and_wrap_le
    (Nc := boxFull4D 4) (α := Fin 2) hκ hη hK hq_bad N_ord

end Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DForged3
