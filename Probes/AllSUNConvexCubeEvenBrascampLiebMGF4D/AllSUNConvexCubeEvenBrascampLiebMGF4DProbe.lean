/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D`

- `K1`: known answers of `CCBL1`: the curvature floor `2 / 3` at `u = 1`, and evenness.
- `K2`: known answer of `CCBL2`: the configuration in the `96`-plaquette sum ball at
  `r_sf = 1 / 72` whose perturbed form is `-23 / 18`.
- `K3`: known answers of `CCBL3`: the rotation is its own inverse, and the odd observable on
  `[-2, 2]` has variance above `1 / 2`.
- `K4`: the lattice form of `CCBL4` restated on `SUNGroup 3` and `cube4 2` and applied
  (`F = 0`, `f = 0`, `W = 0`, `D = 1`, `r_sf = 1`).

The probe written beside the module on 2026-11-25 never ran (the module was not in the build)
and does not compile against it (nine errors: two universe levels left open, one placeholder,
and the arguments of its `K4` in an order the statement does not have). This file replaces it.
-/

set_option autoImplicit false

namespace Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DProbe

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.Peristrophe
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-- `K1`: the curvature floor at `u = 1`, and evenness of the root-pair function. -/
theorem probe_k1_curvature_floor_and_evenness (u : ℝ) :
    (2 / 3 : ℝ) ≤ 2 * (1 / Real.sin 1 ^ 2 - 1 / (1 : ℝ) ^ 2) ∧
    negLogSincSq (-u) = negLogSincSq u := by
  have h := sun_haar_log_jacobian_concave_on_alcove_cube.{0}
  have h1pi : |(1 : ℝ)| < Real.pi := by
    rw [abs_one]; linarith [Real.pi_gt_three]
  exact ⟨h.2.2.2.1 one_ne_zero h1pi, h.1 u⟩

/-- `K2`: the sum-ball configuration with perturbed form `-23 / 18`. -/
theorem probe_k2_sumball_foil :
    ∃ (x_spike v₀ : Fin 96 → ℝ),
      (∑ p : Fin 96, |x_spike p|) ≤ 96 * (1 / 72 : ℝ) ∧
      (∑ p : Fin 96, (v₀ p) ^ 2) = 1 ∧
      (1 / 18 : ℝ) * (∑ p : Fin 96, (v₀ p) ^ 2) -
        1 * (∑ p : Fin 96, |x_spike p| * (v₀ p) ^ 2) = -(23 / 18 : ℝ) :=
  (nonabelian_plaquette_bch_hessian_floor_on_cube (D := 96)
    (β := 36) (C_BCH := 1) (r_sf := 1 / 72)
    (by norm_num) one_pos (by norm_num)
    (fun _ ↦ 0) (fun _ ↦ by norm_num)).2.2

/-- `K3`: the rotation is an involution; the odd observable on `[-2, 2]` is refused. -/
theorem probe_k3_involution_and_odd_refusal (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    clrRotFwd (clrRotFwd p) = p ∧
    (1 / 2 : ℝ) <
      (∫ x in (-2 : ℝ)..2, x ^ 2 * Real.exp (-(x ^ 2 / 2))) /
        (∫ x in (-2 : ℝ)..2, Real.exp (-(x ^ 2 / 2))) := by
  have h := even_cube_rotation_variance_and_mgf_half_constant.{0}
  exact ⟨(h.1 p).1, h.2.2.2.2.2⟩

/-- `K4`: the lattice form of `CCBL4` on `SUNGroup 3` and `cube4 2`, restated and applied. -/
theorem probe_k4_su3_lattice_mgf
    {κ : ℝ} (hκ : 0 < κ)
    (hW_sc : ∀ x y : Fin 1 → ℝ,
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
      (0 : ℝ) ≤ (0 + 0) / 2 - (κ / 8) * ∑ i : Fin 1, (x i - y i) ^ 2)
    (β : ℝ)
    (K_sf : Set (Link4D (cube4 2) → SUNGroup 3)) (hK_meas : MeasurableSet K_sf)
    (hμK_bd : |cubeBoltzmannExpect 1 (-1 : ℝ) 1 (fun _ ↦ 0) (fun _ ↦ 0)| ≤ 1)
    (hlf : wilsonProb4D (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β (cube4 2)
      K_sfᶜ ≤ (1 : ℝ))
    (hmean : ymExpect4D (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β (cube4 2)
      (K_sf.indicator (fun _ ↦ (0 : ℝ) -
        cubeBoltzmannExpect 1 (-1 : ℝ) 1 (fun _ ↦ 0) (fun _ ↦ 0))) = 0)
    (hmgf : ∀ t : ℝ,
      ymExpect4D (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β (cube4 2)
        (K_sf.indicator (fun _ ↦ Real.exp (t * ((0 : ℝ) -
          cubeBoltzmannExpect 1 (-1 : ℝ) 1 (fun _ ↦ 0) (fun _ ↦ 0))))) =
        wilsonProb4D (SUNGroup 3)
          (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β (cube4 2)
          K_sf *
          cubeBoltzmannExpect 1 (-1 : ℝ) 1 (fun _ ↦ 0)
            (fun _ ↦ Real.exp (t * ((0 : ℝ) -
              cubeBoltzmannExpect 1 (-1 : ℝ) 1 (fun _ ↦ 0) (fun _ ↦ 0)))))
    (t : ℝ) :
    ymExpect4D (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β (cube4 2)
      (fun _ ↦ Real.exp (t * ((0 : ℝ) -
        ymExpect4D (SUNGroup 3)
          (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β (cube4 2)
          (fun _ ↦ 0)))) ≤
      Real.exp (2 * (1 : ℝ) * (1 : ℝ) * |t| + (0 : ℝ) ^ 2 * t ^ 2 / κ) +
        (1 : ℝ) * Real.exp (2 * (1 : ℝ) * |t|) :=
  (zero_extension_cube_mgf_discharges_single_shell_hoffB.{0, 0} 1 (r_sf := 1) (κ := κ)
    (L_lip := 0) one_pos hκ (W := fun _ ↦ 0) (f := fun _ ↦ 0)
    continuous_const continuous_const hW_sc (fun _ _ _ _ ↦ by simp)).2.2
    3 (by decide) 2 β K_sf hK_meas (F := fun _ ↦ 0) continuous_const
    (B_F := 1) (ε_lf := 1) zero_le_one (fun _ ↦ by norm_num) hμK_bd
    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq hlf hmean hmgf t

end Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DProbe
