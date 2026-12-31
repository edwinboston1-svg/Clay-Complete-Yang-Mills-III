/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeterWeylFiniteCenterCore
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.Su2SharpEquipartition4D

/-!
# PeterWeylFiniteCenterCore Probe — KATs & Abelian Refusal (`PW1`–`PW4`)
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.PeterWeylFiniteCenterCore

open MeasureTheory Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.PeterWeylFiniteCenterCore

/-- **K1:** `exists_faithfulGaugeCarrier_of_simple` instantiated on `SONGroup 3` (`SO(3)`) and
`Spin4kGroup 2` (`Spin(8)`, upgrading its non-faithful chiral `S_+` carrier across `ℤ_2 × ℤ_2`). -/
theorem k1_so3_and_spin8_faithful_carriers :
    (∃ d : ℕ, Nonempty (FaithfulGaugeCarrier (SONGroup 3) d)) ∧
    (∃ d : ℕ, Nonempty (FaithfulGaugeCarrier (Spin4kGroup 2) d)) :=
  ⟨exists_faithfulGaugeCarrier_of_simple (SONGroup 3) so3IsCompactConnectedSimpleLieGroup,
   exists_faithfulGaugeCarrier_of_simple (Spin4kGroup 2)
     (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide))⟩

/-- **K2:** `faithful_wilsonProb4D_plaquette_largeField_of_simple` on `SU2Group` with the intrinsic
exponent `8 * simpleLieDim = 24`. The dimension `3` is the library's `su2_lieDim`
(`Aperanton.Su2SharpEquipartition4D`).

As first written this known answer was stated on `SU3Group` with the exponent `64`, its first line
being `8 * simpleLieDim su3IsCompactConnectedSimpleLieGroup = 64 := rfl`. `simpleLieDim` is the
rank of the tangent space of the matrix range, which no unfolding computes, and the library holds
no theorem that this rank is `8` for `SU(3)`; Lean refused the `rfl`. The statement is carried to
`SU(2)`, where the rank is a theorem. Changed 2026-11-21. -/
theorem k2_su2_faithful_wilsonProb4D_largeField :
    8 * simpleLieDim su2IsCompactConnectedSimpleLieGroup = 24 ∧
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier SU2Group d) (C_rate : ℝ),
      2 ≤ d ∧ 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
        (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D SU2Group F.wilsonPlaq β N
              {U | δ ≤ (d : ℝ) -
                F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ 24 * Real.exp (-(β * δ)) := by
  have hdim3 : simpleLieDim su2IsCompactConnectedSimpleLieGroup = 3 :=
    Aperanton.Su2SharpEquipartition4D.su2_lieDim
  have hdim : 8 * simpleLieDim su2IsCompactConnectedSimpleLieGroup = 24 := by omega
  refine ⟨hdim, ?_⟩
  have h := faithful_wilsonProb4D_plaquette_largeField_of_simple SU2Group
    su2IsCompactConnectedSimpleLieGroup
  rwa [hdim] at h

/-- **K3:** `faithful_ymExpect4D_closedLoop_gauge_inv_of_simple` on `Spin4kGroup 2` (`Spin(8)`). -/
theorem k3_spin8_faithful_ymExpect4D_closedLoop_gauge_inv :
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier (Spin4kGroup 2) d),
      2 ≤ d ∧ Function.Injective F.rep.ρ ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
        (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
        (x : Site4D N) (g : Site4D N → Spin4kGroup 2),
        (∀ U : Link4D N → Spin4kGroup 2,
          closedLoopPolyCombo F.rep p mix x (gaugeTransform4D g U) =
            closedLoopPolyCombo F.rep p mix x U) ∧
        ymExpect4D (Spin4kGroup 2) F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo F.rep p mix x (gaugeTransform4D g U)) =
          ymExpect4D (Spin4kGroup 2) F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo F.rep p mix x U) :=
  faithful_ymExpect4D_closedLoop_gauge_inv_of_simple (Spin4kGroup 2)
    (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide))

/-- **K4:** `probHaar_integral_pos_of_nonneg` on constant `1 : SU2Group → ℝ` across both `probHaar`
and 4D `linkHaar4D`. -/
theorem k4_probHaar_and_linkHaar4D_pos :
    (0 < ∫ _x : SU2Group, (1 : ℝ) ∂(probHaar SU2Group)) ∧
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (_ℓ : Link4D N),
      0 < ∫ _U : Link4D N → SU2Group, (1 : ℝ) ∂(linkHaar4D SU2Group N)) :=
  probHaar_integral_pos_of_nonneg (G := SU2Group) (g := fun _ ↦ (1 : ℝ))
    continuous_const (fun _ ↦ zero_le_one) (x₀ := 1) zero_lt_one

/-- **K5:** Two-sided abelian control refusing `SONGroup 2` (`SO(2) ≅ U(1)`). -/
theorem k5_so2_refused :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) ∧
    ∀ d : ℕ, IsEmpty (FaithfulGaugeCarrier (SONGroup 2) d) :=
  ⟨so2_not_compactConnectedSimpleLieGroup, so2_no_faithfulGaugeCarrier⟩

end Aperanton.Probes.Layer0.PeterWeylFiniteCenterCore
