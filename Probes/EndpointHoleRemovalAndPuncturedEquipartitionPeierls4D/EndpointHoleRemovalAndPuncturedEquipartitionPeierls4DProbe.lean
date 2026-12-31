/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionProbe

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

noncomputable section

private abbrev dimTwo4 : Fin 4 → ℕ := fun _ ↦ 2
private abbrev dimFour4 : Fin 4 → ℕ := fun _ ↦ 4

private lemma hNf_two_four : ∀ μ : Fin 4, dimFour4 μ = 2 * dimTwo4 μ :=
  fun _ ↦ rfl

/-- Positive KAT 1: On the `2^4 → 4^4` doubled 4D torus, a 1-cell pocket `Λ_B = {0}` has at most
    `128` endpoint-hole fine links, `384` vertex-touching plaquettes, and `8` active coarse links,
    and `blockStepDensity_eq_holeTouch_mul_holeRest` holds identically on `SU(2)`. -/
theorem su2_oneCell_endpointHole_counts_and_split_kat
    (Vc : Link4D dimTwo4 → SU2Group) (W : Link4D dimFour4 → SU2Group) :
    (Finset.univ.filter (endpointHolePred hNf_two_four ({0} : Finset (Site4D dimTwo4)))).card ≤
      128 ∧
    (plaqTouchesFinset hNf_two_four ({0} : Finset (Site4D dimTwo4))).card ≤ 384 ∧
    (regActiveCoarseLinks dimTwo4 ({0} : Finset (Site4D dimTwo4))).card ≤ 8 ∧
    CovariantStapledBlockGauge4D.stapledBlockKer SU2Group
        (charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) 1 W Vc *
      wilsonBoltzmann4D
        (charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) 1 W =
      holeTouchDensity SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep hNf_two_four
        1 1 ({0} : Finset (Site4D dimTwo4)) Vc W *
      holeRestDensity SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep hNf_two_four
        1 1 ({0} : Finset (Site4D dimTwo4)) Vc W := by
  refine ⟨?_, ?_, ?_,
    blockStepDensity_eq_holeTouch_mul_holeRest SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.rep hNf_two_four 1 1 {0} Vc W⟩
  · simpa using (card_endpointHole_le hNf_two_four ({0} : Finset (Site4D dimTwo4))).1
  · simpa using card_plaqTouchesFinset_le hNf_two_four ({0} : Finset (Site4D dimTwo4))
  · simpa using card_regActiveCoarseLinks_le ({0} : Finset (Site4D dimTwo4))

/-- Positive KAT 2: Symmetric 1D harmonic box `H(x) = (β / 2) * (x 0)^2` (`c_κ = 1`, `ℓ_asym = 0`)
    gives exact zero mean displacement and `β * E_H[(x 0)^2] ≤ 1`, and geometric pocket sum at
    `A_adj = 4`, `q = 1 / 16` (`A_adj * q = 1 / 4 ≤ 1 / 2`) stays `≤ 1 / 2` for every `M_max`. -/
theorem harmonic_equipartition_and_pocket_geom_kat {β : ℝ} (hβ : 0 < β) (M_max : ℕ) :
    boxProbExpect 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2) (fun x ↦ x 0) = 0 ∧
    β * boxProbExpect 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2)
      (fun x ↦ (x 0) ^ 2) ≤ 1 ∧
    (∑ m ∈ Finset.range M_max, ((4 : ℝ) * (1 / 16 : ℝ)) ^ (m + 1)) ≤ 1 / 2 := by
  have hW_c : Continuous (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2) :=
    continuous_const.mul ((continuous_apply 0).pow 2)
  have hW_sc : MidConvexOn 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2) (1 * β) := by
    intro x y _ _
    simp only [Fin.sum_univ_one]
    have hid : (β / 2) * ((x 0 + y 0) / 2) ^ 2 =
        ((β / 2) * (x 0) ^ 2 + (β / 2) * (y 0) ^ 2) / 2 -
          ((1 * β) / 8) * (x 0 - y 0) ^ 2 := by ring
    exact le_of_eq hid
  have hW_asym : ∀ x y : Fin 1 → ℝ,
      (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) → (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) →
      |(((β / 2) * (x 0) ^ 2) - ((β / 2) * ((-x) 0) ^ 2)) -
          (((β / 2) * (y 0) ^ 2) - ((β / 2) * ((-y) 0) ^ 2))| ≤
        2 * 0 * Real.sqrt (∑ j : Fin 1, (x j - y j) ^ 2) := fun x y _ _ ↦ by
    change |(((β / 2) * (x 0) ^ 2) - ((β / 2) * (-x 0) ^ 2)) -
      (((β / 2) * (y 0) ^ 2) - ((β / 2) * (-y 0) ^ 2))| ≤ _
    simp
  obtain ⟨hmean, hsq⟩ := chartBox_coord_mean_displacement_and_sq_le
    zero_lt_one zero_lt_one hβ le_rfl hW_c hW_sc hW_asym 0
  have h0 : boxProbExpect 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2)
      (fun x ↦ x 0) = 0 := by
    rw [zero_div] at hmean
    exact abs_nonpos_iff.mp hmean
  have hsq1 : β * boxProbExpect 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2)
      (fun x ↦ (x 0) ^ 2) ≤ 1 := by
    simpa using hsq
  have hpock := pocketAnimalSum_geom_le (A_adj := 4) (q := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num) M_max
  exact ⟨h0, hsq1, by linarith⟩

#print axioms su2_oneCell_endpointHole_counts_and_split_kat
#print axioms harmonic_equipartition_and_pocket_geom_kat

end

end Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionProbe
