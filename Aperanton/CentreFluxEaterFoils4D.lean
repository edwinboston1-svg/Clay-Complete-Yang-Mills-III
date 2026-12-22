/-
  Aperanton/CentreFluxEaterFoils4D.lean -- BOTH FOILS ON CONCRETE CARRIERS: `Q₈` EATS ITS CENTRE TWIST,
  `ℤ/2` DOES NOT.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  34.3 (staked before this module, commit 3938db1f0b).  Seat iii-6f, 2026-11-17.

  SURROUNDING WORK AT THE HOT END (`β → ∞`).  It lands at no finite coupling above the proven cold set.

  Instances of `CentreFluxEater4D`, with the scoped instances and the plaquette function `deltaPlaq`
  of `FiniteGroupColdControl4D` (desk agy-r2).
    FO1 `q8_eaten`, `q8_vortexFreeEnergy_sublinear`: for `QuaternionGroup 2` with `deltaPlaq`, on every
        lattice the twist by `a 2` in one direction is eaten and `β⁻¹ * log (Z / Zt) → 0`.
    FO2 `z2_vortexFreeEnergy_linear`: for `Multiplicative (ZMod 2)` with `deltaPlaq`, on every lattice
        and for the twist by the nontrivial element in a direction `ν ≠ 0`, there is `δ > 0` with
        `β⁻¹ * log (Z / Zt) → δ`.

  WHAT THIS IS NOT.  Anything at a finite coupling.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxEater4D
import Aperanton.FiniteGroupColdControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Filter Topology MeasureTheory

namespace Aperanton.CentreFluxEaterFoils4D

open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxEater4D
open Aperanton.FiniteGroupColdControl4D
open scoped Aperanton.FiniteGroupColdControl4D

noncomputable section

/-! ## The plaquette function `deltaPlaq` -/

section Delta

variable {H : Type*} [Group H] [DecidableEq H]

lemma deltaPlaq_one : deltaPlaq H (1 : H) = 1 := by
  simp [deltaPlaq]

lemma deltaPlaq_le_one (g : H) : deltaPlaq H g ≤ deltaPlaq H 1 := by
  rw [deltaPlaq_one]
  unfold deltaPlaq
  split_ifs <;> norm_num

lemma deltaPlaq_lt_one {g : H} (hg : g ≠ 1) : deltaPlaq H g < deltaPlaq H 1 := by
  rw [deltaPlaq_one]
  simp [deltaPlaq, hg]

end Delta

/-! ## FO1. `Q₈` eats its centre twist -/

/-- The twist of `Q₈` by its central element `a 2` in the direction `ν`. -/
def q8Twist (ν : Fin 4) : Fin 4 → QuaternionGroup 2 :=
  fun μ ↦ if μ = ν then QuaternionGroup.a 2 else 1

/-- **FO1.** On every lattice the twist of `Q₈` by `a 2` in one direction is eaten. -/
theorem q8_eaten (N : Fin 4 → ℕ) (ν : Fin 4) :
    Eaten (timeTwist 0 (q8Twist ν) : Plaquette4D N → QuaternionGroup 2) := by
  refine eaten_timeTwist_of_pair _ (QuaternionGroup.a 1)
    (fun μ ↦ if μ = ν then QuaternionGroup.xa 0 else 1) ?_ ?_
  · intro b c _ _
    by_cases hb : b = ν
    · by_cases hc : c = ν
      · rw [ite_eq_left hb, ite_eq_left hc]
      · rw [ite_eq_left hb, ite_eq_right hc, mul_one, one_mul]
    · rw [ite_eq_right hb, mul_one, one_mul]
  · intro μ _
    show QuaternionGroup.a 1 * (if μ = ν then QuaternionGroup.xa 0 else 1) *
        (QuaternionGroup.a 1)⁻¹ * (if μ = ν then QuaternionGroup.xa 0 else 1)⁻¹ =
      (if μ = ν then (QuaternionGroup.a 2 : QuaternionGroup 2) else 1)⁻¹
    by_cases h : μ = ν
    · rw [ite_eq_left h, ite_eq_left h]
      decide
    · rw [ite_eq_right h, ite_eq_right h]
      group

/-- **FO1.** For `Q₈` with `deltaPlaq`, on every lattice, the free energy of the centre twist per unit
of coupling tends to zero. -/
theorem q8_vortexFreeEnergy_sublinear (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (ν : Fin 4) :
    Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log
      (wilsonPartition4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β N /
        Zt (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β N (q8Twist ν))) atTop (𝓝 0) :=
  tendsto_vortexFreeEnergy_of_eaten (QuaternionGroup 2) continuous_of_discreteTopology
    deltaPlaq_le_one (q8_eaten N ν)

/-! ## FO2. `ℤ/2` does not -/

/-- The twist of `ℤ/2` by its nontrivial element in the direction `ν`. -/
def z2Twist (ν : Fin 4) : Fin 4 → Multiplicative (ZMod 2) :=
  fun μ ↦ if μ = ν then Multiplicative.ofAdd 1 else 1

lemma z2Twist_self_ne_one (ν : Fin 4) : z2Twist ν ν ≠ 1 := by
  show (if ν = ν then (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) else 1) ≠ 1
  rw [ite_eq_left rfl]
  decide

/-- **FO2.** For `ℤ/2` with `deltaPlaq`, on every lattice and for the twist by the nontrivial element in
a direction `ν ≠ 0`, the free energy of the twist per unit of coupling tends to a positive number. -/
theorem z2_vortexFreeEnergy_linear (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {ν : Fin 4}
    (hν : (0 : Fin 4) < ν) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log
        (wilsonPartition4D (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N /
          Zt (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β N (z2Twist ν)))
        atTop (𝓝 δ) :=
  tendsto_vortexFreeEnergy_of_comm (Multiplicative (ZMod 2)) (fun a b ↦ mul_comm a b)
    continuous_of_discreteTopology (fun _ hg ↦ deltaPlaq_lt_one hg) hν (z2Twist_self_ne_one ν)

end

end Aperanton.CentreFluxEaterFoils4D

#print axioms Aperanton.CentreFluxEaterFoils4D.q8_eaten
#print axioms Aperanton.CentreFluxEaterFoils4D.q8_vortexFreeEnergy_sublinear
#print axioms Aperanton.CentreFluxEaterFoils4D.z2_vortexFreeEnergy_linear
