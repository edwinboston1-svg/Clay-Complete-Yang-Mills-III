/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVOctaveScales4D
import Aperanton.UVPropagatorAndAnisotropySymanzik4D
import Aperanton.UVPlanarSquareCumulantDischarge4D
import Aperanton.CentralQuotientLocalEquiv4D

/-!
# Known answers `K1`–`K4` for `Aperanton.UVOctaveScales4D`

Staked on the page
`DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, section 5.5, row
`UD9`, before this file was written.

The module holds three definitions and no theorem, so a known answer here is what a definition
unfolds to, and what it evaluates to at given numbers.

1. `K1` (`k1_ratio`): the ratio is `F_sc.c_R / killingRatio L`.
2. `K2` (`k2_octave_scale`, `k2_octave_scale_at_zero`, `k2_octave_scale_eight_three`): the octave
   scale is `2⁻¹ ^ s₀ * ℓ_conf`; at `s₀ = 0` it is `ℓ_conf`; at `ℓ_conf = 8`, `s₀ = 3` it is `1`.
3. `K3` (`k3_coarse_side`, `k3_coarse_side_value`): the coarse side is
   `2 * (2 ^ K m * (2 ^ s₁ * M₀))`; at `M₀ = 3`, `K` constant `1`, `s₁ = 2` it is `48`.
4. `K4` (`k4_three_modules_export_the_three`): the seven names that three modules of the library
   export are these three constants.

The controls `Forged1`–`Forged4` repeat `K2`, `K3`, `K1` and `K3` with one bent piece each.
-/

set_option autoImplicit false

namespace Aperanton.UVOctaveScales4DProbe

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D

/-- `K1`. The ratio of the carrier's quadratic constant to the Killing ratio of the group. -/
theorem k1_ratio {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) :
    UVOctaveScales4D.killingCouplingRatio F_sc L = F_sc.c_R / killingRatio L :=
  rfl

/-- `K2`. The octave scale, unfolded. -/
theorem k2_octave_scale (ℓ_conf : ℝ) (s₀ : ℕ) :
    UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ = (2 : ℝ)⁻¹ ^ s₀ * ℓ_conf :=
  rfl

/-- `K2`. At the octave `0` the scale is the length itself. -/
theorem k2_octave_scale_at_zero (ℓ_conf : ℝ) :
    UVOctaveScales4D.uvOctaveScale ℓ_conf 0 = ℓ_conf := by
  rw [k2_octave_scale, pow_zero, one_mul]

/-- `K2`. Three octaves below the length `8` the scale is `1`. -/
theorem k2_octave_scale_eight_three : UVOctaveScales4D.uvOctaveScale 8 3 = 1 := by
  rw [k2_octave_scale]
  norm_num

/-- `K3`. The coarse side, unfolded. -/
theorem k3_coarse_side (M₀ : ℕ) (K : ℕ → ℕ) (s₁ m : ℕ) :
    UVOctaveScales4D.uvCoarseSide M₀ K s₁ m = 2 * (2 ^ K m * (2 ^ s₁ * M₀)) :=
  rfl

/-- `K3`. At `M₀ = 3`, `K` constant `1` and `s₁ = 2` the coarse side is `48`, at every rung. -/
theorem k3_coarse_side_value (m : ℕ) :
    UVOctaveScales4D.uvCoarseSide 3 (fun _ ↦ 1) 2 m = 48 :=
  rfl

/-- `K4`. Each of the three modules that held a copy now exports the one constant. -/
theorem k4_three_modules_export_the_three {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (s₀ M₀ : ℕ) (K : ℕ → ℕ) (s₁ m : ℕ) :
    Aperanton.UVPropagatorAndAnisotropySymanzik4D.killingCouplingRatio F_sc L =
        UVOctaveScales4D.killingCouplingRatio F_sc L ∧
      Aperanton.UVPlanarSquareCumulantDischarge4D.killingCouplingRatio F_sc L =
        UVOctaveScales4D.killingCouplingRatio F_sc L ∧
      Aperanton.CentralQuotientLocalEquiv4D.killingCouplingRatio F_sc L =
        UVOctaveScales4D.killingCouplingRatio F_sc L ∧
      Aperanton.UVPropagatorAndAnisotropySymanzik4D.uvOctaveScale ℓ_conf s₀ =
        UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ ∧
      Aperanton.UVPlanarSquareCumulantDischarge4D.uvOctaveScale ℓ_conf s₀ =
        UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ ∧
      Aperanton.UVPropagatorAndAnisotropySymanzik4D.uvCoarseSide M₀ K s₁ m =
        UVOctaveScales4D.uvCoarseSide M₀ K s₁ m ∧
      Aperanton.UVPlanarSquareCumulantDischarge4D.uvCoarseSide M₀ K s₁ m =
        UVOctaveScales4D.uvCoarseSide M₀ K s₁ m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aperanton.UVOctaveScales4DProbe

#print axioms Aperanton.UVOctaveScales4DProbe.k1_ratio
#print axioms Aperanton.UVOctaveScales4DProbe.k2_octave_scale
#print axioms Aperanton.UVOctaveScales4DProbe.k2_octave_scale_at_zero
#print axioms Aperanton.UVOctaveScales4DProbe.k2_octave_scale_eight_three
#print axioms Aperanton.UVOctaveScales4DProbe.k3_coarse_side
#print axioms Aperanton.UVOctaveScales4DProbe.k3_coarse_side_value
#print axioms Aperanton.UVOctaveScales4DProbe.k4_three_modules_export_the_three
