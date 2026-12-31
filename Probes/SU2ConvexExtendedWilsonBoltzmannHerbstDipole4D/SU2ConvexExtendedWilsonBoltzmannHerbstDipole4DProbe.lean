/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D

/-!
# Positive KATs & Axiom Audit for `SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D`
-/

set_option autoImplicit false

namespace Aperanton.SU2ConvexExtendedWilsonBoltzmannProbe

open Set
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D

/-- `K1`: Degenerate `β = 0`, flat `U = 1`, and global majorization on `cube4 2` at
    `r₀ = π / 3, β = 2`. -/
theorem kat1_su2_convex_wilson_cube4_two :
    let s₀ := charPlaq SU2Group su2FundRep
    su2ConvexWilsonBoltzmann4D (N := cube4 2) (Real.pi / 3) 0 1 = 1 ∧
    su2ConvexWilsonBoltzmann4D (N := cube4 2) (Real.pi / 3) 2 1 =
      wilsonBoltzmann4D (N := cube4 2) s₀ 2 1 ∧
    su2ConvexWilsonPartition4D (Real.pi / 3) 2 (cube4 2) ≤
      wilsonPartition4D SU2Group s₀ 2 (cube4 2) := by
  have hpi := Real.pi_pos
  have h := su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq
    (N := cube4 2) (r₀ := Real.pi / 3) (β := 2) (by linarith) (by linarith) (by norm_num)
  exact ⟨h.1 1, h.2.1, h.2.2.2.2.2.1.2⟩

/-- `K2`: Concrete `ymExpect4D SU2Group` instantiation on `cube4 2` for degenerate observable
    `X = 0` at `r₀ = 0, β_min = 0, β = 4, R = 2`. -/
theorem kat2_ymExpect4D_su2_dipole_zero_obs :
    let c_dip := 4802 * (1 : ℝ) ^ 2 /
      kappaPureUVBE su2IsCompactConnectedSimpleLieGroup 1 0
    let G_flat : Set (Link4D (cube4 2) → SU2Group) :=
      {U | ∀ p : Plaquette4D (cube4 2),
        2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0}
    0 < c_dip ∧
    ∀ t : ℝ,
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 4 (cube4 2)
        (G_flat.indicator fun _ ↦ Real.exp (t * (0 : ℝ))) ≤
        Real.exp (((c_dip * ((2 : ℕ) : ℝ)⁻¹ ^ 4) / 2) * t ^ 2) := by
  let G_flat : Set (Link4D (cube4 2) → SU2Group) :=
    {U | ∀ p : Plaquette4D (cube4 2),
      2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0}
  have hG_closed : IsClosed G_flat := by
    have heq : G_flat = ⋂ p : Plaquette4D (cube4 2),
        {U | 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 0} := by
      ext U; simp [G_flat]
    rw [heq]
    exact isClosed_iInter fun p ↦ isClosed_le
      (continuous_const.sub ((continuous_charPlaq SU2Group su2FundRep).comp
        (continuous_plaquetteHolonomy4D SU2Group p))) continuous_const
  exact ymExpect4D_su2_tentAnnulus_curl_dipole_mgf_le
    (N := cube4 2) (r₀ := 0) (a := 1) (β_min := 0) (β := 4) (C_dW := 1) (L_lip := 0)
    le_rfl (by linarith [Real.pi_pos]) one_pos le_rfl (by norm_num) one_pos
    (R := 2) (by norm_num) (fun _ ↦ 0) 0 1 (fun _ _ ↦ by simp [bwdDiffZ4])
    (G_sf := G_flat) hG_closed.measurableSet
    (fun U hU p ↦ by rw [Real.cos_zero]; simpa using hU p)
    (X := fun _ ↦ 0) continuous_const (by simp)
    (by
      have hnn : 0 ≤ ∑ x ∈ boxZ4 (2 * 2 + 1),
          ((-(bwdDiffZ4 0 (fun _ ↦ 0) x)) ^ 2 + (bwdDiffZ4 1 (fun _ ↦ 0) x) ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith)
    (fun _ ↦ by
      dsimp only
      simp [su2ConvexWilsonPartition4D])

/-- `K3`: Foil check at `r₀ = 2 * π / 3`. -/
theorem kat3_foil_two_pi_div_three :
    convexCosExt (2 * Real.pi / 3) (4 * Real.pi) < 1 - Real.cos (4 * Real.pi) :=
  convexCosExt_gt_pi_div_two_fails_foil.2


end Aperanton.SU2ConvexExtendedWilsonBoltzmannProbe
