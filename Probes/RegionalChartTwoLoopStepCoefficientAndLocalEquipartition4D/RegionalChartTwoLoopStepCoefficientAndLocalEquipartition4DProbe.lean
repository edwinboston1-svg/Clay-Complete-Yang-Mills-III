/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D

/-!
# Probe and Axiom Audit for RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartTwoLoopStepCoefficientProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D

noncomputable section

/-- KAT 1: 1D harmonic quadratic action `H(x) = (β / 2) * (x 0)^2` on `[-1, 1]^1` satisfies
    the coordinate virial inequality `E_H[(x 0) * (β * x 0)] ≤ 1` and odd-observable parity
    cancellation `E_H[x 0] = 0`. -/
theorem kat1_harmonic_virial_and_odd_parity {β : ℝ} (_hβ : 0 < β) :
    boxProbExpect 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2)
      (fun x ↦ (x 0 - 0) * (β * x 0)) ≤ 1 ∧
    boxProbExpect 1 (-1) 1 (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2)
      (fun x ↦ x 0) = 0 := by
  have hH : Continuous (fun x : Fin 1 → ℝ ↦ (β / 2) * (x 0) ^ 2) :=
    continuous_const.mul ((continuous_apply 0).pow 2)
  have hdH : ∀ j : Fin 1, Continuous (fun x : Fin 1 → ℝ ↦ β * x j) :=
    fun j ↦ continuous_const.mul (continuous_apply j)
  have hderiv : ∀ (j : Fin 1) (x : Fin 1 → ℝ), (∀ k : Fin 1, x k ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (β / 2) * (Function.update x j s 0) ^ 2)
          (β * Function.update x j t j) t := by
    intro j x _ t _
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [Function.update_self]
    have hp := ((hasDerivAt_pow 2 t).const_mul (β / 2))
    refine hp.congr_deriv ?_
    ring
  refine ⟨?_, ?_⟩
  · exact boxProbExpect_coord_virial_le_one zero_lt_one ⟨by norm_num, by norm_num⟩
      hH hdH hderiv 0
  · exact boxProbExpect_even_odd_eq_zero 1 hH (continuous_apply 0)
      (fun x ↦ by change (β / 2) * (-x 0) ^ 2 = _; ring)
      (fun _ ↦ rfl)

/-- KAT 2: Universal SU(2) wrong-ratio divergence foil (`κ' = 0 ≠ 51 / 121`) and uniform 4D
    torus exponential shell-sum ceiling on `cube4 4`. -/
theorem kat2_su2_wrongRatio_foil_and_torus4D_shell_sum :
    Tendsto
      (fun r : ℝ ↦
        twoLoopMatchWeight (twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup) 1 r *
          |twoLoopModelRadial 1 0 1 r -
            twoLoopModelRadial 1
              (twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup) 1 r|)
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    ∑ y : Site4D (cube4 4),
        Real.exp (-(1 : ℝ) * (UVCurvedFibreAndCoarseCumulant4D.siteInfDist 0 y : ℝ)) ≤
      (2 / (1 - Real.exp (-((1 : ℝ) / 4)))) ^ 4 := by
  have hne : (0 : ℝ) ≠ twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup := by
    rw [twoLoopRatio4D_eq SU2Group su2IsCompactConnectedSimpleLieGroup]
    norm_num
  exact ⟨twoLoopMatchWeight_wrongRatio_diverges_foil su2IsCompactConnectedSimpleLieGroup
    zero_lt_one zero_lt_one zero_lt_one le_rfl hne,
    torus4D_exp_siteInfDist_sum_le zero_lt_one 0⟩

end

#print axioms kat1_harmonic_virial_and_odd_parity
#print axioms kat2_su2_wrongRatio_foil_and_torus4D_shell_sum

end Aperanton.RegionalChartTwoLoopStepCoefficientProbe
