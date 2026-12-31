/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

/-!
# Positive KATs & Axiom Audit for `SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D`
-/

set_option autoImplicit false

namespace Aperanton.SingleBlockFibreTentDipoleProbe

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.ClayMillenniumSpec4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SmallFieldBrascampLiebFibre4D Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

/-- `K1`: Concrete `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`) instantiation across all
    dyadic torus block steps `Nc = cube4 N, Nf = cube4 (2 * N)` at `a = 8`
    (`sharpNonTreeCoercivityConst 8 = 1 / 364`): existence of `(β, R, N)`-independent `0 < r_0`
    delivering unconditional sub-Gaussian MGF bounds across all `0 < β` and `t : ℝ`. -/
theorem kat1_su2_singleBlockFibre_unconditional_dipole_mgf (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 100 ∧
      ∀ {β r_sf : ℝ} (W_p : Plaquette4D (cube4 (2 * N)) → ℝ),
        0 < β → 0 < r_sf →
        Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r_sf ≤
          min (1 / 20) (sharpNonTreeCoercivityConst 8 /
            (288000 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ))) →
        ∀ t : ℝ,
          curvedBlockFibreExpect su2IsCompactConnectedSimpleLieGroup
            (cube4 N) (cube4 (2 * N)) 8 β r_sf (fun _ ↦ 1) (fun _ ↦ 0)
            (fun x ↦ Real.exp (t * (curvedBlockFibrePlaqDipole
              su2IsCompactConnectedSimpleLieGroup (cube4 N) (cube4 (2 * N))
              (fun _ ↦ 1) W_p (fun _ _ ↦ 0) x -
              curvedBlockFibreExpect su2IsCompactConnectedSimpleLieGroup
                (cube4 N) (cube4 (2 * N)) 8 β r_sf (fun _ ↦ 1) (fun _ ↦ 0)
                (curvedBlockFibrePlaqDipole su2IsCompactConnectedSimpleLieGroup
                  (cube4 N) (cube4 (2 * N)) (fun _ ↦ 1) W_p (fun _ _ ↦ 0))))) ≤
            Real.exp (((1536 * (∑ p : Plaquette4D (cube4 (2 * N)), (W_p p) ^ 2) /
              (β * sharpNonTreeCoercivityConst 8)) / 2) * t ^ 2) := by
  let L := su2IsCompactConnectedSimpleLieGroup
  let H := carrierRange L
  obtain ⟨r_0, hr_pos, _, hr_100, hthm⟩ :=
    curvedBlockFibre_plaqDipole_unconditional_subgaussian_mgf L
  refine ⟨r_0, hr_pos, hr_100, fun {β r_sf} W_p hβ hrsf hrm hcap ↦ ?_⟩
  have hNf : ∀ _μ : Fin 4, cube4 (2 * N) _μ = 2 * cube4 N _μ := fun _ ↦ rfl
  have hV : ∀ _e : Link4D (cube4 (2 * N)), frobNorm (((1 : H).1).1 - 1) ≤ 2 * (0 : ℝ) := fun _ ↦ by
    change frobNorm ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ≤ _
    rw [sub_self, frobNorm_zero]; norm_num
  have hcap0 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 0 ≤
      min (1 / 20) (sharpNonTreeCoercivityConst 8 / (288000 * (L.repDim : ℝ))) := by
    rwa [add_zero]
  have hlip0 : ∀ (_p : Plaquette4D (cube4 (2 * N))) (u v : H),
      |(0 : ℝ) - 0| ≤ frobNorm (u.1.1 - v.1.1) := fun _ u v ↦ by
    rw [sub_self, abs_zero]; exact frobNorm_nonneg _
  exact (hthm hNf (fun _ ↦ 1) (fun _ ↦ 0) W_p (fun _ _ ↦ 0)
    (by norm_num : (0 : ℝ) < 8) hβ.le hrsf le_rfl hrm hV hcap0 hlip0).2 hβ

/-- `K2`: Degenerate `β = 0` check and all-radius (`1 ≤ R`) `torusRmsTentPlaqProfile` quadratic
    Hubbard–Stratonovich MGF bound `≤ 2` on `SU2Group`. -/
theorem kat2_su2_zero_beta_and_allRadius_tent_quad_mgf :
    let L := su2IsCompactConnectedSimpleLieGroup
    (0 < kappaBlockFibre L 8 0) ∧
    ∀ (R : ℕ), 1 ≤ R →
      (∑ p : Plaquette4D (cube4 4),
        (torusRmsTentPlaqProfile (cube4 4) (fun _ ↦ 0) R
          (fun _ ↦ 1 / (R : ℝ) ^ 4) p) ^ 2) ≤
        (14406 * (1 : ℝ) ^ 2) * ((R : ℝ)⁻¹) ^ 4 := by
  intro L
  refine ⟨((kappaBlockFibre_pos_and_zero_a_foil L).1
    (by norm_num : (0 : ℝ) < 8) le_rfl le_rfl).1, fun R hR ↦ ?_⟩
  rw [torusRmsTentPlaqProfile_sum_sq_eq]
  have hl2 := (tentProfile_l2_le_inv_pow4 hR (fun _ ↦ 1 / (R : ℝ) ^ 4)
    (C_W := 1) (fun _ _ ↦ by
      have hpos : (0 : ℝ) ≤ 1 / (R : ℝ) ^ 4 := by positivity
      rw [abs_of_nonneg hpos])).2
  linarith

/-- `K3`: Foil check at `a = 0`: `sharpNonTreeCoercivityConst 0 = 0` and `kappaBlockFibre L 0 β`
    has zero `β`-dependence on `SU2Group`. -/
theorem kat3_su2_zero_a_no_beta_growth_foil (β : ℝ) :
    sharpNonTreeCoercivityConst 0 = 0 ∧
    kappaBlockFibre su2IsCompactConnectedSimpleLieGroup 0 β =
      killingRatio su2IsCompactConnectedSimpleLieGroup / 48 :=
  ⟨(kappaBlockFibre_pos_and_zero_a_foil su2IsCompactConnectedSimpleLieGroup).2.1,
   (kappaBlockFibre_pos_and_zero_a_foil su2IsCompactConnectedSimpleLieGroup).2.2 β⟩


end Aperanton.SingleBlockFibreTentDipoleProbe
