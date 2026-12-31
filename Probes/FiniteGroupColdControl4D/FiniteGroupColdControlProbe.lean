import Aperanton.FiniteGroupColdControl4D

/-!
  FiniteGroupColdControlProbe.lean (written 2026-12-02).

  A positive text for `FiniteGroupColdControl4D` alone. The landing's probe (`DeltaWall1Probe`)
  serves eight modules and keeps of this one only `1 / 80 < log 8 < log 92`; the landing's one
  control for this module hands a statement of another shape (the conclusion is bent). This
  text holds the unbent copies of three controls that each bend ONE hypothesis
  (`FiniteGroupColdForged1`, `FiniteGroupColdForged2`, `FiniteGroupColdForged3`), and a kernel
  proof that the statement of the third is false.

  The rows on `swapDefect4D` here are about the finite groups `Q₈` and `ℤ/2ℤ`: they are the
  module's foil, and say nothing about (UNB) for a connected group.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
-- The module's row `finiteGroup_has_strict_plaq_gap` carries `[Fintype H] [DecidableEq H]` and the
-- module sets these two options (its lines 35 and 36); K-FG2 keeps the row's own binder list.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option autoImplicit false

namespace Aperanton.FiniteGroupColdControlProbe

open Filter Set Topology Finset Real
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.FiniteGroupColdControl4D

/-- **K-FG1:** the first row kept whole (the unbent copy of `FiniteGroupColdForged1`). -/
theorem kfg1_no_plaq_gap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : G, g ≠ 1 ∧ L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g :=
  simpleLie_no_plaq_gap L hδ

/-- **K-FG2:** the second row kept whole (the unbent copy of `FiniteGroupColdForged2`). -/
theorem kfg2_finite_gap (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    [Nontrivial H] {s : H → ℝ} (hfaith : ∀ g : H, g ≠ 1 → s g < s 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : H, g ≠ 1 → s g ≤ s 1 - δ :=
  finiteGroup_has_strict_plaq_gap H hfaith

/-- **K-FG3:** the limit of the defect of `Q₈` at the side 1 (the unbent copy of
`FiniteGroupColdForged3`). -/
theorem kfg3_q8_side_one :
    Tendsto (fun β : ℝ ↦ swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β 1)
      atTop (𝓝 (Real.log 92)) :=
  (q8_flat_deconfinement_eventually_gt_log8 1).1

/-- **K-FG4:** the statement of `FiniteGroupColdForged3` is false: at the side 0 the defect is
the constant 0, and `log 92` is positive. -/
theorem kfg4_forged_statement_false :
    ¬ Tendsto (fun β : ℝ ↦ swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β 0)
      atTop (𝓝 (Real.log 92)) := by
  intro h
  have h0 : (fun β : ℝ ↦ swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β 0) =
      fun _ : ℝ ↦ (0 : ℝ) := by
    funext β
    unfold swapDefect4D
    simp
  rw [h0] at h
  have heq : (0 : ℝ) = Real.log 92 := tendsto_nhds_unique tendsto_const_nhds h
  have hpos : (0 : ℝ) < Real.log 92 := Real.log_pos (by norm_num)
  linarith

end Aperanton.FiniteGroupColdControlProbe

#print axioms Aperanton.FiniteGroupColdControlProbe.kfg1_no_plaq_gap
#print axioms Aperanton.FiniteGroupColdControlProbe.kfg2_finite_gap
#print axioms Aperanton.FiniteGroupColdControlProbe.kfg3_q8_side_one
#print axioms Aperanton.FiniteGroupColdControlProbe.kfg4_forged_statement_false
#print axioms Aperanton.FiniteGroupColdControl4D.nontrivial_of_simpleLie
#print axioms Aperanton.FiniteGroupColdControl4D.simpleLie_no_plaq_gap
#print axioms Aperanton.FiniteGroupColdControl4D.finiteGroup_has_strict_plaq_gap
#print axioms Aperanton.FiniteGroupColdControl4D.log_eight_and_log_ninetyTwo_gt_cold_bar
#print axioms Aperanton.FiniteGroupColdControl4D.q8_flat_deconfinement_eventually_gt_log8
#print axioms Aperanton.FiniteGroupColdControl4D.q8_and_z2_flat_deconfinement_above_cold_bar
