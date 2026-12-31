/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

/-!
# Probe of `Aperanton.SpatialSectorExchangeAndNeutralDoubling4D` (`SXN1`–`SXN5`)
-/

set_option autoImplicit false

namespace Aperanton.SpatialSectorExchangeAndNeutralDoubling4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

private lemma neZero_upd {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (j : Fin 3)
    (Y : ℕ) [NeZero Y] (a : Fin 3) : NeZero (Function.update Ms j Y a) := by
  by_cases h : a = j
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

/-- P1 (`SXN2d`): Spatial exchange law of the `SU(2)` neutral sector along any spatial axis `j`. -/
theorem p1_su2_spatial_exchange {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] (p r : ℕ) [NeZero (X + p)] [NeZero (X + r)] [NeZero (X + p + r)] :
    letI := neZero_upd (Ms := Ms) j X
    letI := neZero_upd (Ms := Ms) j (X + p)
    letI := neZero_upd (Ms := Ms) j (X + r)
    letI := neZero_upd (Ms := Ms) j (X + p + r)
    sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j (X + p))) su2Twist 0 *
      sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j (X + r))) su2Twist 0 ≤
    sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j X)) su2Twist 0 *
      sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j (X + p + r))) su2Twist 0 :=
  su2_sector_zero_spatial_exchange hβ T Ms j X p r rfl rfl rfl

/-- P2 (`SXN3a` & `SXN3b`): `-log 4` floor and spatial antitonicity on `SU(2)`. -/
theorem p2_su2_spatial_floor_and_antitone {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin 3) (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (X X' : ℕ) [NeZero X] [NeZero X'] (hXX' : X ≤ X') :
    -Real.log 4 ≤ spatialNeutralDefect SU2Group su2FundRep β j T Ms X' su2Twist ∧
    spatialNeutralDefect SU2Group su2FundRep β j T Ms X' su2Twist ≤
      spatialNeutralDefect SU2Group su2FundRep β j T Ms X su2Twist :=
  ⟨neg_log_four_le_spatialNeutralDefect SU2Group su2FundRep hβ j T Ms X'
      su2NegOne_mem_center su2FundRep_ρ_negOne,
   spatialNeutralDefect_antitone SU2Group su2FundRep hβ j T Ms X X' hXX'
      su2NegOne_mem_center su2FundRep_ρ_negOne⟩

/-- P3 (`SXN3d`): Unconditional Walsh–Hadamard magnetic partial-sum dominance via `ymExpect4D`. -/
theorem p3_su2_walsh_dominance (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    sector SU2Group (charPlaq SU2Group su2FundRep) β N su2Twist (su2CharOfBits ![0, 1, 0]) +
      sector SU2Group (charPlaq SU2Group su2FundRep) β N su2Twist (su2CharOfBits ![0, 1, 1]) <
    sector SU2Group (charPlaq SU2Group su2FundRep) β N su2Twist (su2CharOfBits ![0, 0, 0]) +
      sector SU2Group (charPlaq SU2Group su2FundRep) β N su2Twist (su2CharOfBits ![0, 0, 1]) :=
  (su2_magnetic_walsh_dominance β N).2

/-- P4 (`SXN4` & `SXN5`): Quadratic slab neutral doubling and sharp `1 / 70` vs `1 / 69` bracket. -/
theorem p4_su2_quad_slab_and_sharp_70_bar {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    slabNeutralDefect SU2Group su2FundRep β (2 * L) Ms su2Twist ≤
      SwapDefectSpine.B_map (slabNeutralDefect SU2Group su2FundRep β L Ms su2Twist) ∧
    SwapDefectSpine.F_4d_sharp (1 / 70) < 1 / 70 ∧
    (1 / 69 : ℝ) < SwapDefectSpine.F_4d_sharp (1 / 69) :=
  ⟨(slabNeutralDefect_double_le_B_map_and_B_sharp SU2Group su2FundRep hβ L Ms
      (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add).1,
   (bar_seventy_sharp (by norm_num) (le_refl (1 / 70))).2.2,
   one_div_sixty_nine_lt_F_4d_sharp⟩

end Aperanton.SpatialSectorExchangeAndNeutralDoubling4DProbe
