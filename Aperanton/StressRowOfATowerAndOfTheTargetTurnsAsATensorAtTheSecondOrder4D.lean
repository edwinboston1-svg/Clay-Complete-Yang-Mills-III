/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.NoPairOfPositiveMultipliersMakesTheSecondOrderOfTheStressRowTurnAsATensor4D

/-!
# The stress row of a tower turns as a tensor at the second order

Namespace `Aperanton.StressRowOfTheTowerAtSecondOrder4D`.

## What it binds

The channel observable `latticeChannelObs4D` of a tower (root 473) at the stress tag, the pin
`hPin_stress2pp` of the target (root 391), and the second order of a stress row on constant
fields of one colour of SU(2) (roots 2579 and 2580).

## What it holds

1. `latticeChannelObs4D_stress_eq`, for every gauge carrier, every tower, every rung, site and
   configuration: the stress row of a tower is the row on the field of root 383 with the
   multiplier `- Z_2pp_diag` on the diagonal and `Z_2pp_off` off it, plus the same term on the
   diagonal. `phi_chan_stress_eq` is the same for the pin of the target.
2. `rowOf_signChanged_eq`: on the second order, the row with the multipliers `z_d`, `z_o` on the
   field of root 2577 is the row with `- z_d`, `z_o` on the field of root 383.
3. `tendsto_towerStressRow_linConf`: for SU(2), on a torus of a side at least 2, on the constant
   fields of one colour with the potential `t A`, the stress row of a tower over `t²` tends to
   `rowOf Z_2pp_diag Z_2pp_off c (secondOrderSignChanged A)`, when its term on the diagonal over
   `t²` tends to `c`.
4. `towerStressRow_turns`: with one multiplier (`Z_2pp_diag m = Z_2pp_off m`) and a term on the
   diagonal that is unchanged by the turns, there is a matrix of second orders `S A` such that
   the stress row at the potential `t A` over `t²` tends to `S A` at all sixteen components, and
   `S (R A Rᵀ) = R (S A) Rᵀ` for EVERY orthogonal `R` and every potential `A`.

## The control

5. `towerStressRow_turn_entry_iff`: at the turn `turn34` and the potential `pot13` of root 2579
   the entry `(1, 2)` of the second order of the row keeps the law of a tensor IF AND ONLY IF
   `Z_2pp_off m = Z_2pp_diag m`. On the field of root 383 the same entry asks
   `z_o = - z_d` (`rowSecondOrder_turn_entry_iff`, root 2580), which no two positive multipliers
   meet; here two equal positive multipliers meet it.

## The field it works towards

`hPin_stress2pp` with `hZ_2pp_diag_pos` and `hZ_2pp_off_pos` of the target (root 391), and the
rotation conjunct of a tower at the stress tags.
-/

set_option autoImplicit false

open Filter Topology Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressFieldDiagonalSignChanged4D
open Aperanton.StressFieldOnConstantFieldsOfOneColour4D
open Aperanton.StressRowMultipliersAtSecondOrder4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D

namespace Aperanton.StressRowOfTheTowerAtSecondOrder4D

noncomputable section

/-! ## 1. The row of a tower and of the target on the field of root 383 -/

/-- One row on the field of root 2577 is the row on the field of root 383 with the sign of the
diagonal multiplier changed. -/
lemma row_signChanged_eq {L : ℕ} {G : Type*} [Group G] (s : G → ℝ) (z_d z_o e : ℝ)
    (μ ν : Fin 4) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    (if μ = ν then z_d else z_o) * plaqStressTensorFieldCov s μ ν x U +
        (if μ = ν then e else 0) =
      (if μ = ν then -z_d else z_o) * plaqStressTensorField s μ ν x U +
        (if μ = ν then e else 0) := by
  by_cases h : μ = ν
  · subst h
    rw [plaqStressTensorFieldCov_diag, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    ring
  · rw [plaqStressTensorFieldCov_of_ne s h, ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- **THE STRESS ROW OF A TOWER** is the row on the field of root 383 with the multiplier
`- Z_2pp_diag` on the diagonal and `Z_2pp_off` off it, plus the same term on the diagonal. -/
theorem latticeChannelObs4D_stress_eq {G : Type*} [Group G] [TopologicalSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D) (μ ν : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
    (U : Link4D (cube4 (N_lat m)) → G) :
    latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) m x U =
      (if μ = ν then -P.Z_2pp_diag m else P.Z_2pp_off m) *
          plaqStressTensorField C.wilsonPlaq μ ν x U +
        (if μ = ν then (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U - P.c_trace_sub m)
          else 0) :=
  row_signChanged_eq C.wilsonPlaq (P.Z_2pp_diag m) (P.Z_2pp_off m)
    ((1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U - P.c_trace_sub m)) μ ν x U

/-- The same for the pin of the target, for every system of channels of the target. -/
theorem phi_chan_stress_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G} {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) (μ ν : Fin 4) (m : ℕ)
    (x : Site4D (cube4 (core.N_lat m))) (U : Link4D (cube4 (core.N_lat m)) → G) :
    jw1.φ_chan (jw1.embedTag (.stress2pp μ ν)) m x U =
      (if μ = ν then -jw1.Z_2pp_diag m else jw1.Z_2pp_off m) *
          plaqStressTensorField L.carrier.wilsonPlaq μ ν x U +
        (if μ = ν then
          (1 / 4 : ℝ) * (jw1.Z_trace_mix m * core.φ_lat m x U - jw1.c_trace_sub m) else 0) := by
  rw [jw1.hPin_stress2pp μ ν m x U]
  exact row_signChanged_eq L.carrier.wilsonPlaq (jw1.Z_2pp_diag m) (jw1.Z_2pp_off m)
    ((1 / 4 : ℝ) * (jw1.Z_trace_mix m * core.φ_lat m x U - jw1.c_trace_sub m)) μ ν x U

/-! ## 2. The second order of the row -/

/-- On the second order the row with the multipliers `z_d`, `z_o` on the field of root 2577 is
the row with `- z_d`, `z_o` on the field of root 383. -/
theorem rowOf_signChanged_eq (z_d z_o c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    rowOf z_d z_o c (secondOrderSignChanged A) = rowOf (-z_d) z_o c (secondOrderAsDefined A) := by
  ext i j
  have hS : secondOrderAsDefined A i j = stressDiagSign i j * secondOrderSignChanged A i j := by
    unfold secondOrderAsDefined secondOrderSignChanged
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    rw [rowOf_apply_self, rowOf_apply_self, hS, stressDiagSign_self]
    ring
  · rw [rowOf_apply_of_ne z_d z_o c _ h, rowOf_apply_of_ne (-z_d) z_o c _ h, hS,
      stressDiagSign_of_ne h, one_mul]

section SU2

variable {d_aux : ℕ} (R_aux : ContUnitaryRep SU2Group d_aux) (N_lat : ℕ → ℕ)
  (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ)
  (P : CurvatureRenormTower4D) (m : ℕ)

/-- The term on the diagonal of the stress row of a tower, on the constant field of one colour
with the potential `t A`, at the site 0. -/
def towerTraceTerm (A : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (P.Z_trace_mix m *
    φ_0pp m (0 : Site4D (cube4 (N_lat m))) (linConf fun κ ν' ↦ t * A κ ν') - P.c_trace_sub m)

/-- The stress row of a tower for SU(2) on the constant field of one colour with the potential
`t A`, at the site 0. -/
def towerStressRow (A : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (t : ℝ) : ℝ :=
  latticeChannelObs4D su2GaugeCarrier R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) m
    (0 : Site4D (cube4 (N_lat m))) (linConf fun κ ν' ↦ t * A κ ν')

/-- **THE SECOND ORDER OF THE STRESS ROW OF A TOWER.** On the constant fields of one colour of
SU(2) the stress row over `t²` tends to the row with the two multipliers of the tower on the
second order of the field of root 2577. -/
theorem tendsto_towerStressRow_linConf (hL : 2 ≤ N_lat m) (A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (hc : Tendsto (fun t : ℝ ↦ towerTraceTerm N_lat φ_0pp P m A t / t ^ 2) (𝓝[≠] 0) (𝓝 c))
    (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦ towerStressRow R_aux N_lat φ_0pp P m A μ ν t / t ^ 2) (𝓝[≠] 0)
      (𝓝 (rowOf (P.Z_2pp_diag m) (P.Z_2pp_off m) c (secondOrderSignChanged A) μ ν)) := by
  rw [rowOf_signChanged_eq]
  refine (tendsto_stressRow_linConf hL (-P.Z_2pp_diag m) (P.Z_2pp_off m) A
    (towerTraceTerm N_lat φ_0pp P m A) c hc μ ν).congr fun t ↦ ?_
  unfold towerStressRow
  rw [latticeChannelObs4D_stress_eq]
  rfl

/-- **THE STRESS ROW OF A TOWER TURNS AS A TENSOR AT THE SECOND ORDER.** With one multiplier and
a term on the diagonal whose second order is unchanged by the turns: the second orders of the
sixteen components at the potential `A` form a matrix `S A`, and `S (R A Rᵀ) = R (S A) Rᵀ` for
every orthogonal `R`. -/
theorem towerStressRow_turns (hL : 2 ≤ N_lat m) (hz : P.Z_2pp_diag m = P.Z_2pp_off m)
    (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (hq : ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
      Tendsto (fun t : ℝ ↦ towerTraceTerm N_lat φ_0pp P m A t / t ^ 2) (𝓝[≠] 0) (𝓝 (q A)))
    (hinv : ∀ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R * Rᵀ = 1 →
      q (R * A * Rᵀ) = q A) :
    ∃ S : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4),
        Tendsto (fun t : ℝ ↦ towerStressRow R_aux N_lat φ_0pp P m A μ ν t / t ^ 2) (𝓝[≠] 0)
          (𝓝 (S A μ ν))) ∧
      ∀ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R * Rᵀ = 1 →
        S (R * A * Rᵀ) = R * S A * Rᵀ := by
  refine ⟨fun A ↦ rowOf (P.Z_2pp_diag m) (P.Z_2pp_off m) (q A) (secondOrderSignChanged A),
    fun A μ ν ↦ tendsto_towerStressRow_linConf R_aux N_lat φ_0pp P m hL A (q A) (hq A) μ ν,
    fun R A hR hR' ↦ ?_⟩
  have h := rowSecondOrder_neg_turns (P.Z_2pp_off m) q hinv R A hR hR'
  unfold rowSecondOrder at h
  change rowOf (P.Z_2pp_diag m) (P.Z_2pp_off m) (q (R * A * Rᵀ))
      (secondOrderSignChanged (R * A * Rᵀ)) =
    R * rowOf (P.Z_2pp_diag m) (P.Z_2pp_off m) (q A) (secondOrderSignChanged A) * Rᵀ
  rw [rowOf_signChanged_eq, rowOf_signChanged_eq, hz]
  exact h

/-- **THE CONTROL: THE TWO MULTIPLIERS ARE EQUAL.** At the turn `turn34` and the potential
`pot13` of root 2579, whatever the term on the diagonal: the entry `(1, 2)` of the second order
of the stress row of a tower at the turned potential is the entry `(1, 2)` of the turned matrix
if and only if the two multipliers are equal. -/
theorem towerStressRow_turn_entry_iff (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    rowOf (P.Z_2pp_diag m) (P.Z_2pp_off m) (q (turn34 * pot13 * turn34ᵀ))
          (secondOrderSignChanged (turn34 * pot13 * turn34ᵀ)) 1 2 =
        (turn34 * rowOf (P.Z_2pp_diag m) (P.Z_2pp_off m) (q pot13)
          (secondOrderSignChanged pot13) * turn34ᵀ) 1 2 ↔
      P.Z_2pp_off m = P.Z_2pp_diag m := by
  have h := rowSecondOrder_turn_entry_iff (-P.Z_2pp_diag m) (P.Z_2pp_off m) q
  unfold rowSecondOrder at h
  rw [rowOf_signChanged_eq, rowOf_signChanged_eq, h, neg_neg]

end SU2

end

end Aperanton.StressRowOfTheTowerAtSecondOrder4D
