/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalAllArityTubePolyBound4D

set_option autoImplicit false

namespace Aperanton.GlobalAllArityTubePolyBound4DForged4

open Aperanton.GlobalAllArityTubePolyBound4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.LorentzForwardTube4D
open Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D

/-- Forged4 (genuine 4D `SU(2)` lattice-measure control): bends `2 ≤ M` to `1 ≤ M` in
    `su2_haar_ultralocal_global_tubePolyBound` (false at `M = 1`: commutator mean is `1/2 ≠ 0`). -/
theorem forged4_su2_haar_cube_ge_one
    {M : ℕ} [∀ μ : Fin 4, NeZero (cube4 M μ)] (hM : 1 ≤ M) (p₀ : Plaquette4D (cube4 M)) :
    let T_su2 : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ := fun m _ ↦
      ((ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) : ℝ) : ℂ)
    (∀ m : ℕ, DifferentiableOn ℂ (T_su2 m) (ForwardTubeSet m)) ∧
      (∀ m : ℕ, HasTubePolyBound m (T_su2 m)) ∧
      (∀ ζ : Fin 0 → Fin 4 → ℂ, T_su2 0 ζ = 0) ∧
      (∀ ζ : Fin 1 → Fin 4 → ℂ, T_su2 1 ζ = 1) ∧
      (∀ ζ : Fin 3 → Fin 4 → ℂ, T_su2 3 ζ = 2) :=
  su2_haar_ultralocal_global_tubePolyBound hM p₀

end Aperanton.GlobalAllArityTubePolyBound4DForged4
