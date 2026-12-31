/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# Forged control 3: the lattice form of `CCBL4` at a curvature that is only nonnegative

`zero_extension_cube_mgf_discharges_single_shell_hoffB` asks `0 < κ`. Here its form on
`ymExpect4D (SUNGroup 3)` over `cube4 2` (the statement of the probe's `K4`) is given `0 ≤ κ`:
a hypothesis of a statement on the lattice measure, bent. Every other argument is as in `K4`.
The control written beside the module on 2026-11-25 bent the same hypothesis; it is rewritten
because its other arguments were in an order the statement does not have.
-/

set_option autoImplicit false

namespace Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged3

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.Peristrophe
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

theorem forged3_su3_lattice_mgf_at_nonneg_curvature
    {κ : ℝ} (hκ_bad : 0 ≤ κ)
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
    (L_lip := 0) one_pos hκ_bad (W := fun _ ↦ 0) (f := fun _ ↦ 0)
    continuous_const continuous_const hW_sc (fun _ _ _ _ ↦ by simp)).2.2
    3 (by decide) 2 β K_sf hK_meas (F := fun _ ↦ 0) continuous_const
    (B_F := 1) (ε_lf := 1) zero_le_one (fun _ ↦ by norm_num) hμK_bd
    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq hlf hmean hmgf t

end Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged3
