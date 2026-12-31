/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D

set_option autoImplicit false

namespace Aperanton.TouchSplitBufferedChartEquipartitionProbe

open Finset MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D

noncomputable section

private def tbceSU2Carrier : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- Positive KAT 1: On `SU(2)` `cube4 16`, `bottleneckSpanBump4D` evaluates to `1` on the flat
    identity configuration `fun _ ↦ 1` and ignores every link inside `ballLinkPred 16 1 0`. -/
theorem su2_bottleneckSpanBump4D_one_on_identity :
    bottleneckSpanBump4D tbceSU2Carrier 1 16 1 (fun _ : Link4D (cube4 16) ↦ (1 : SU2Group)) = 1 ∧
    (∀ U : Link4D (cube4 16) → SU2Group,
      (∀ e : Link4D (cube4 16), ¬ ballLinkPred 16 1 0 e → U e = 1) →
      bottleneckSpanBump4D tbceSU2Carrier 1 16 1 U = 1) := by
  obtain ⟨_, _, hext, hone, _⟩ := bottleneckSpanBump4D_laws tbceSU2Carrier zero_lt_one 16 1
  have hid_mem : (fun _ : Link4D (cube4 16) ↦ (1 : SU2Group)) ∈
      spanningCutSetGoodEvent4D tbceSU2Carrier (1 / 2) 16 (2 * (1 + 1)) := by
    intro ⟨γ, hne, _, hmem, _, _⟩
    obtain ⟨pl, hpl⟩ := (hmem (γ.head hne) (List.head_mem hne)).1
    have hhol : plaquetteHolonomy4D (fun _ : Link4D (cube4 16) ↦ (1 : SU2Group))
        (γ.head hne, pl) = 1 := by
      unfold plaquetteHolonomy4D
      simp
    have hw1 : tbceSU2Carrier.wilsonPlaq 1 = 2 := by
      have h1 : charPlaq SU2Group tbceSU2Carrier.rep 1 = 2 := by
        simpa using charPlaq_one_dim tbceSU2Carrier.rep
      exact h1
    rw [hhol, hw1] at hpl
    linarith
  have h1 : bottleneckSpanBump4D tbceSU2Carrier 1 16 1 (fun _ ↦ 1) = 1 := hone _ hid_mem
  exact ⟨h1, fun U hU ↦ (hext U (fun _ ↦ 1) hU).trans h1⟩

/-- Positive KAT 2: Small-radius direct UV-window MGF bound on `SU(2)` `cube4 6` at `R = 1`
    and coupling `β = 5`. -/
theorem su2_smallRadius_annulusCondCentred_exp_le_kat :
    let C0 : ℝ := max 1 (2 * (1 : ℝ) ^ 4 / tbceSU2Carrier.c_R)
    ymExpect4D SU2Group tbceSU2Carrier.wilsonPlaq 5 (cube4 6)
      (Set.univ.indicator (fun U ↦
        Real.exp (((tbceSU2Carrier.c_R * C0)⁻¹ * (1 : ℝ) ^ 4) *
          |annulusCondCentred SU2Group tbceSU2Carrier.wilsonPlaq 5 6 1
            (plaqCubeCellField tbceSU2Carrier.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
  intro C0
  have hC_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_sm : 2 * ((1 : ℕ) : ℝ) ^ 4 / tbceSU2Carrier.c_R ≤ C0 := by
    dsimp only [C0]
    push_cast
    exact le_max_right _ _
  simpa only [Nat.cast_one] using
    (smallRadius_annulusCondCentred_exp_le tbceSU2Carrier 5 (M' := 6) (R := 1) (R_small := 1)
      (C_ann₀ := C0) le_rfl le_rfl hC_pos hC_sm MeasurableSet.univ).2

/-- Positive KAT 3: Singleton bad set `{0}` on `cube4 4` yields maximal step-connected bad pocket
    `B = {0}`. -/
theorem singleton_maximal_badPocket_kat :
    ∃ B : Finset (Site4D (cube4 4)),
      (0 : Site4D (cube4 4)) ∈ B ∧ B = {0} ∧ IsStepConnected4D 4 B := by
  obtain ⟨B, hzB, _, _, hB_sub, hB_conn, _⟩ :=
    exists_maximal_stepConnected_badPocket_of_no_escape (Nc := cube4 4) 4 Finset.univ
      ({0} : Finset (Site4D (cube4 4))) (Finset.mem_singleton_self 0)
      (fun _ _ _ _ ↦ Finset.subset_univ _)
  have hEq : B = {0} := Finset.Subset.antisymm hB_sub (Finset.singleton_subset_iff.mpr hzB)
  exact ⟨B, hzB, hEq, hB_conn⟩

#print axioms su2_bottleneckSpanBump4D_one_on_identity
#print axioms su2_smallRadius_annulusCondCentred_exp_le_kat
#print axioms singleton_maximal_badPocket_kat

end

end Aperanton.TouchSplitBufferedChartEquipartitionProbe
