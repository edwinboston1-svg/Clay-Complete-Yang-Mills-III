/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 24.2:

1. `K1` (`k1_su3_clock_shift_stabilizer_and_third_charge`): concrete QCD `SU(3)` (`N = 3`)
   clock-and-shift twist eater `(sunClock 3, sunShift 3)`, commutator `= sunCenterIndex 3 1 ≠ 1`,
   discrete stabilizer `= Subgroup.center SU3Group` (cardinality `3`), and `Q = -1 / 3 ∉ ℤ` of
   exact additive order `3` mod `ℤ`.
2. `K2` (`k2_su2_and_su3_eaten_twist_sublinear_free_energy`): concrete `SU(2)` and `SU(3)`
   eaten-twist sublinear vortex free energy `β⁻¹ log(Z / Z_tw) → 0` on `cube4 2` alongside
   `Q = -1 / 2 ∉ ℤ`.
3. `K3` (`k3_u1_circle_refusal_not_eaten_and_linear_vortex`): concrete compact 4D `U(1)` (`Circle`,
   `z = u1NegOne ≠ 1`) refusal on `cube4 2`: `¬ Eaten` AND `∃ δ > 0, β⁻¹ log(Z / Z_tw) → δ` under
   the genuine Wilson cosine plaquette `u1WilsonPlaq`.
4. `K4` (`k4_su3_psu3_quotient_twistEater_flat_axial_noLift_and_rayleigh_ceiling`): concrete
   `SU(3) → PSU(3)` (`sunQuotCover 2 3`) quotient twist eater on `cube4 4`: globally flat
   (`plaq = 1`), local `boxAxialGauge4D = 1` (`R = 2`), no flat `SU(3)` cover lift, and flat
   constant-frame Rayleigh ceiling `= 0` at `U = 1`.

Controls `Forged1`–`Forged4` bend one hypothesis each of `QGTF1`, `QGTF2`, `QGTF3`, and `QGTF4`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxEater4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

/-- **K1:** Concrete QCD `SU(3)` (`N = 3`) clock-and-shift twist eater, discrete `Z(SU(3))`
    stabilizer (cardinality `3`), and exact `Q = -1 / 3 ∉ ℤ` fractional instanton quantum. -/
theorem k1_su3_clock_shift_stabilizer_and_third_charge :
    let h3 : 2 ≤ 3 := by decide
    let P := sunClock 3 h3
    let Q := sunShift 3 h3
    let z₁ : SU3Group := (sunCenterIndex 3 ⟨1, by decide⟩).1
    (P * Q * P⁻¹ * Q⁻¹ = z₁ ∧ z₁ ∈ Subgroup.center SU3Group ∧ z₁ ≠ 1) ∧
    (∀ g : SU3Group, (g * P = P * g ∧ g * Q = Q * g) ↔ g ∈ Subgroup.center SU3Group) ∧
    Nat.card (Subgroup.center SU3Group) = 3 ∧
    thooftFracCharge 3 (route4MinimalFlux 1 1) = -(1 : ℚ) / 3 ∧
    (∀ m : ℤ, thooftFracCharge 3 (route4MinimalFlux 1 1) ≠ (m : ℚ)) := by
  have h1 := sun_clock_shift_commutator_and_discrete_stabilizer 3 (by decide)
  have h3 := sun_fractional_instanton_sector_quantization 3 (by decide)
  have hq : thooftFracCharge 3 (route4MinimalFlux 1 1) = -(1 : ℚ) / 3 := by
    have he := h3.1.1
    rw [su3_center_card] at he
    norm_num at he ⊢
    exact he
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2, hq, h3.1.2.1⟩

/-- **K2:** Concrete `SU(2)` and `SU(3)` eaten-twist sublinear vortex free energy on `cube4 2`
    paired with `Q = -1 / 2 ∉ ℤ`. -/
theorem k2_su2_and_su3_eaten_twist_sublinear_free_energy :
    (Tendsto (fun β : ℝ ↦
        β⁻¹ * Real.log (wilsonPartition4D (SUNGroup 2)
            (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 2) /
          Zt (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 2)
            (sunCenterTwist 2 (by decide) (fun _ ↦ 1))))
      atTop (𝓝 0)) ∧
    (Tendsto (fun β : ℝ ↦
        β⁻¹ * Real.log (wilsonPartition4D SU3Group
            (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 2) /
          Zt SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β (cube4 2)
            (sunCenterTwist 3 (by decide) (fun _ ↦ 1))))
      atTop (𝓝 0)) ∧
    (∀ m : ℤ, thooftFracCharge 2 (route4MinimalFlux 1 1) ≠ (m : ℚ)) := by
  have h2 := route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene 2 (by decide)
  have h3 := route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene 3 (by decide)
  exact ⟨(h2.1.2.1 (N_lat := cube4 2) (fun _ ↦ 1)).2,
    (h3.1.2.1 (N_lat := cube4 2) (fun _ ↦ 1)).2, h2.1.2.2⟩

/-- **K3:** Concrete compact 4D `U(1)` (`Circle`, `z = u1NegOne`) refusal on `cube4 2`:
    `¬ Eaten` and strictly positive linear vortex free energy `∃ δ > 0, β⁻¹ log(Z/Z_tw) → δ`. -/
theorem k3_u1_circle_refusal_not_eaten_and_linear_vortex :
    let tz : Fin 4 → Circle := fun μ ↦ if μ = 1 then u1NegOne else 1
    ¬ Eaten (timeTwist 0 tz : Plaquette4D (cube4 2) → Circle) ∧
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun β : ℝ ↦
          β⁻¹ * Real.log (wilsonPartition4D Circle u1WilsonPlaq β (cube4 2) /
            Zt Circle u1WilsonPlaq β (cube4 2) tz))
        atTop (𝓝 δ) :=
  (route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene 2 (by decide)).2.2.1.2.2
    (N_lat := cube4 2)

/-- **K4:** Concrete `SU(3) → PSU(3)` (`sunQuotCover 2 3`) quotient twist eater on `cube4 4`:
    globally flat (`plaq = 1`), local `boxAxialGauge4D = 1` (`R = 2`), no flat `SU(3)` cover lift,
    and flat constant-frame Rayleigh ceiling `= 0` at `U = 1`. -/
theorem k4_su3_psu3_quotient_twistEater_flat_axial_noLift_and_rayleigh_ceiling :
    (∀ p : Plaquette4D (cube4 4),
      plaquetteHolonomy4D (sunQuotTwistEater4D 3 (by decide) (sunQuotCover 2 3) 1 4) p = 1) ∧
    (∀ (z₀ x : Site4D (cube4 4)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ 2) → ∀ (μ : Fin 4),
      boxAxialGauge4D (sunQuotTwistEater4D 3 (by decide) (sunQuotCover 2 3) 1 4) z₀ (x, μ) = 1) ∧
    (¬ ∃ U : Link4D (cube4 4) → SU3Group,
      (sunQuotCover 2 3 ∘ U = sunQuotTwistEater4D 3 (by decide) (sunQuotCover 2 3) 1 4) ∧
      (∀ p : Plaquette4D (cube4 4), plaquetteHolonomy4D U p = 1)) ∧
    (∀ ξ : Matrix (Fin 3) (Fin 3) ℂ,
      sunConstFrameRayleigh4D (fun _ : Link4D (cube4 4) ↦ (1 : SU3Group)) ξ = 0) := by
  have hsc := sunQuot_simplyConnected_universalCover_and_ymExpect4D 2 3 (by decide) (by decide)
    (by decide)
  have hker_cent : (sunQuotCover 2 3).ker ≤ Subgroup.center SU3Group := hsc.2.2.2.1
  have hker_card : Nat.card (sunQuotCover 2 3).ker = 3 := hsc.2.2.2.2.1
  have hker_eq_center : (sunQuotCover 2 3).ker = Subgroup.center SU3Group := by
    have hfin : (Subgroup.center SU3Group : Set SU3Group).Finite := sun_center_finite (by decide)
    have : Finite (Subgroup.center SU3Group) := hfin.to_subtype
    exact Subgroup.eq_of_le_of_card_ge hker_cent (by rw [hker_card, su3_center_card])
  have hz1_ker : (sunCenterIndex 3 ⟨1 % 3, Nat.mod_lt 1 (by decide)⟩).1 ∈
      (sunQuotCover 2 3).ker := by
    rw [hker_eq_center]
    exact (sunCenterIndex 3 ⟨1 % 3, Nat.mod_lt 1 (by decide)⟩).2
  have hz1_ne1 : (sunCenterIndex 3 ⟨1 % 3, Nat.mod_lt 1 (by decide)⟩).1 ≠ 1 :=
    (sun_clock_shift_commutator_and_discrete_stabilizer 3 (by decide)).1.2.2
  have hq2 := (sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear 3 (by decide)).2.2
    (sunQuotCover 2 3) hker_cent 1 4 hz1_ker
  have hq4 :=
    (route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene 3 (by decide)).2.2.2 (M := 4)
  exact ⟨hq2.1, hq2.2.1 (by decide : 2 + 1 < 4), hq2.2.2 hz1_ne1,
    fun ξ ↦ (hq4 (fun _ ↦ 1) ξ).2⟩

end Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DProbe
