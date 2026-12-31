import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ConstructiveCrossoverAndTreeRG4D

/-!
# Probe of `OptimalFourDimSymBoxContraction4D` (written 2026-11-30)

Known answers and consumers of the module's rows `OSBC3`, `OSBC5`, `OSBC6`:

* two numeric known answers that fail if a constant of the module is wrong;
* the bar `1/45` at Wilson's `SU(2)` theory;
* `(UNB)` stated with the library's `UnboundedCold`, at the bar `1/45`;
* the hypothesis `hE2` of `ConstructiveCrossoverAndTreeRG4D` discharged on Wilson's measure;
* the wide walk run from the library's own (narrower) comparison hypothesis;
* the additive chain with no steps, which is the bar theorem.

Nothing here proves a cold box at any coupling.
-/

set_option autoImplicit false

namespace Aperanton.Probes.OptimalFourDimSymBoxContraction4D

open SwapDefectSpine SwapDefectChain
open Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.UnboundedCold (UnboundedCold)

/-- Known answer: at `1/45` the new map contracts and the library's map expands. -/
theorem osbc_probe_contracts_where_sharp_expands :
    F_4d_opt (1 / 45 : ℝ) < 1 / 45 ∧ (1 / 45 : ℝ) < F_4d_sharp (1 / 45 : ℝ) := by
  obtain ⟨-, -, hf, hs⟩ := bar_4d_opt_at_one_fortyfifth
  constructor
  · have h : (19 / 20 : ℝ) * (1 / 45 : ℝ) < 1 / 45 := by norm_num
    exact lt_of_le_of_lt hf h
  · have h : (1 / 45 : ℝ) < 7 / 5 * (1 / 45 : ℝ) := by norm_num
    exact lt_of_lt_of_le h hs

/-- Known answer: the two quadratic bounds at the interior point `1/90`
(`(171/4)/8100 = 19/3600`, `40/8100 = 4/810`). -/
theorem osbc_probe_quadratic_at_one_ninetieth :
    F_4d_opt (1 / 90 : ℝ) ≤ 19 / 3600 ∧ F_4d_opt (1 / 90 : ℝ) ≤ 4 / 810 := by
  have h45 := (F_4d_opt_le_sq_of_le_one_fortyfifth (by norm_num : (0 : ℝ) ≤ 1 / 90)
    (by norm_num : (1 / 90 : ℝ) ≤ 1 / 45)).2
  have h60 := F_4d_opt_le_sq_of_le_one_sixtieth (by norm_num : (0 : ℝ) ≤ 1 / 90)
    (by norm_num : (1 / 90 : ℝ) ≤ 1 / 60)
  have e1 : (171 / 4 : ℝ) * (1 / 90 : ℝ) ^ 2 = 19 / 3600 := by norm_num
  have e2 : (40 : ℝ) * (1 / 90 : ℝ) ^ 2 = 4 / 810 := by norm_num
  rw [e1] at h45
  rw [e2] at h60
  exact ⟨h45, h60⟩

/-- The bar `1/45` at Wilson's `SU(2)` theory, every coupling and every side. -/
theorem osbc_probe_su2_bar (β : ℝ) (N : ℕ)
    (hA : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 45) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (16 * N) ≤ 1 / 80 :=
  swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group su2FundRep β N hA

/-- `(UNB)`, stated with the library's definition, holds if and only if it holds at the bar
`1/45`. -/
theorem osbc_probe_unb_iff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) ↔
      (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
        swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) :=
  unboundedCold_bar_one_fortyfifth_iff G R

/-- The hypothesis `hE2` of `theorem_E2_one_step_and_direct_cold_bar_80` is a theorem on Wilson's
measure: a defect of at most `9/680` at `(β, N)` gives at most `81/11560` at `(β, 2 N)`. -/
theorem osbc_probe_hE2_on_wilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 9 / 680) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 81 / 11560 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  have hE2 := swapDefect4D_double_le_sq_of_le_one_sixtieth G R β N
    (hA.trans (by norm_num : (9 / 680 : ℝ) ≤ 1 / 60))
  exact (Aperanton.ConstructiveCrossoverAndTreeRG4D.theorem_E2_one_step_and_direct_cold_bar_80
    hA0 hA hE2).1

/-- The wide walk runs from the library's own comparison hypothesis (the constant `25/18`):
the hypothesis of `TraceRung.walk_of_defect_comparison` implies the one asked here. -/
theorem osbc_probe_wide_walk_from_narrow_comparison
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G C.rep (βs (j + 1)) (2 * N) (slice4 N) ≤
        25 / 18 * exactAxis0Defect G C.rep (βs j) N (slice4 N)) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 512 ^ J * L_star := by
  refine walk_of_defect_comparison_wide G C βs hβs hL J hanchor fun j hj N _ hA ↦ ?_
  have h := hcomp j hj N hA
  have h0 : 0 ≤ exactAxis0Defect G C.rep (βs j) N (slice4 N) :=
    (kernel_box_facts G C.rep (hβs j) N).2.1
  have hmono : 25 / 18 * exactAxis0Defect G C.rep (βs j) N (slice4 N) ≤
      200 / 81 * exactAxis0Defect G C.rep (βs j) N (slice4 N) :=
    mul_le_mul_of_nonneg_right (by norm_num) h0
  exact h.trans hmono

/-- The additive chain with no steps is the bar theorem. -/
theorem osbc_probe_chain_without_steps
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (M : ℕ)
    (hbase : swapDefect4D G (charPlaq G R) β M ≤ 1 / 45) :
    swapDefect4D G (charPlaq G R) β (16 * M) ≤ 1 / 80 :=
  (cold_sides_of_additive_chain_under_one_fortyfifth G R (fun _ ↦ β) (fun _ ↦ M)
    (fun _ ↦ 0) hbase (fun _ _ ↦ by simp) (fun _ ↦ by simp) 0).2

end Aperanton.Probes.OptimalFourDimSymBoxContraction4D
