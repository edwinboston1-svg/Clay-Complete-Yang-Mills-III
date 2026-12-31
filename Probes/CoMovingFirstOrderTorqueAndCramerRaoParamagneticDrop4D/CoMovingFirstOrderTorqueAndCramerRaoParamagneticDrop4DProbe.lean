/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDrop4D

/-!
# Consumer Probe for `CoMovingFirstOrderTorqueAndCramerRaoParamagneticDrop4D`
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
open Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDrop4D

namespace Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDropProbe

noncomputable section

/-- Concrete check of `selfReading_skewLinkFlow_breaks_invariance_foil`,
    `abelian_commutator_sideWallTorque_eq_zero_foil`, and
    `simpleLie_exists_config_pos_covSideWallTorqueDeriv` on `cube4 4 -> cube4 2` across every
    compact connected simple Lie group `(G, L)`. -/
theorem probe_lie_sideWall_covariant_torque_and_foils
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let hNf : ∀ μ : Fin 4, cube4 4 μ = 2 * cube4 2 μ := fun _ ↦ rfl
    let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let X0 : Site4D (cube4 2) := fun _ ↦ 0
    let ξ : Fin 4 → Bool := fun μ ↦ μ = 0 ∨ μ = 2
    let pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(0, 1), by decide⟩
    (∃ (Z : (Link4D (cube4 4) → carrierRange L) → rangeTangent L) (s : ℝ)
      (U : Link4D (cube4 4) → carrierRange L),
      Continuous Z ∧ Z (skewLinkFlow L ((fun _ ↦ 0), 0) Z s U) ≠ Z U) ∧
    (sideWallPlaqTorque L (Nf := cube4 4) 1 σ₀ 0 X0 ξ pq (fun _ ↦ 1) = 0 ∧
      covSideWallGenerator L (Nf := cube4 4) σ₀ 0 X0 ξ pq (fun _ ↦ 1) = 0) ∧
    (∀ (X_gen : rangeTangent L), X_gen.1 ≠ 0 →
      ∃ (U : Link4D (cube4 4) → carrierRange L) (dJ : ℝ),
        HasDerivAt
          (fun s : ℝ ↦ sideWallPlaqTorque L 1 σ₀ X_gen X0 ξ pq
            (skewLinkFlow L (sideWallFarLink (Nf := cube4 4) X0 ξ pq)
              (covSideWallGenerator L (Nf := cube4 4) σ₀ X_gen X0 ξ pq) s U))
          dJ 0 ∧
        0 < dJ) := by
  intro hNf σ₀ X0 ξ pq
  have h1 := selfReading_skewLinkFlow_breaks_invariance_foil L
    (N := cube4 4) ((fun _ ↦ 0), (0 : Fin 4))
  have h2 := abelian_commutator_sideWallTorque_eq_zero_foil L (Nc := cube4 2) (Nf := cube4 4)
    1 σ₀ 0 (fun _ ↦ 0) ξ pq (fun _ ↦ 1) (by simp)
  refine ⟨h1, h2, fun X_gen hX ↦ ?_⟩
  exact simpleLie_exists_config_pos_covSideWallTorqueDeriv L hNf one_pos σ₀ X_gen hX
    (fun _ ↦ 0) ξ pq (by decide) (by decide) (by decide)
    ⟨2, by decide⟩

/-- Concrete check of `twoWall_roughMisalignment_or_smoothParamagnetic_softening` across every
    `(G, L)` on `cube4 4 -> cube4 2`. -/
theorem probe_lie_twoWall_softening
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (V : Link4D (cube4 2) → carrierRange L) :
    (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * (1 : ℝ) ^ 2) /
      ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * 1) < (lieDim L : ℝ) * 1 :=
  (twoWall_roughMisalignment_or_smoothParamagnetic_softening L
    (Nf := cube4 4) (Nc := cube4 2) one_pos 1 (1 / 2) continuous_const (fun _ ↦ one_pos)
    ((fun _ ↦ 0), 0) V).1.2

end

end Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDropProbe

#print axioms Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDropProbe.probe_lie_sideWall_covariant_torque_and_foils
#print axioms Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDropProbe.probe_lie_twoWall_softening
