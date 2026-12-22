/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D

/-!
# Absolute coefficient bounds for the path weights and centre turns

The nonconstant denominators have value one at zero amplitude. Bounds
on their reciprocals use the finite second-order expansion. Both charge
sectors and the two turns of a coarse step are included.
-/
namespace Aperanton.AbsoluteJetBoundsForTheWilsonPathAndCentreWeights4D

open Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D
open scoped Matrix.Norms.L2Operator
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.RowAndColumnBoundsForTheCentredWilsonWalks4D
open Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D

set_option autoImplicit false
noncomputable section

def wireCost := (phaseCost + phaseCost ^ 2) * phaseCost
def denomCost := 1 + phaseCost
def inverseCost := denomCost + denomCost ^ 2
def turnCost := max 1 (denomCost * inverseCost)
def centreCost := max (inverseCost * phaseCost) (inverseCost * inverseCost * phaseCost)
def stepCost := turnCost * max 1 wireCost * turnCost

theorem half_average_bound {u v : Jet2 ℂ} {A : ℝ}
    (hu : jetSize u ≤ A) (hv : jetSize v ≤ A) :
    jetSize (constHom (1 / 2 : ℂ) * (u + v)) ≤ A := by
  have h := size_mul_bound (size_const (1 / 2 : ℂ)).le
    ((size_add _ _).trans (add_le_add hu hv))
  refine h.trans_eq ?_
  rw [norm_div, norm_one, Complex.norm_ofNat]
  ring

theorem path_weight_bound (M : ℕ) (c : Bool) (μ : Fin 4) (X : Fin M)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    jetSize (pathWeight M c μ X η σ) ≤ wireCost := by
  obtain ⟨hp, hm⟩ := path_mean_cost M μ X
  have hP : jetSize (Jet2.recip (halfMeanP M μ X) * pathHalfP M μ X η σ) ≤ wireCost :=
    size_mul_bound (size_recip (halfMeanP_c0 M μ X) hp)
      (half_path_cost true false _ _ (stapled_length μ η σ))
  have hM : jetSize (Jet2.recip (halfMeanM M μ X) * pathHalfM M μ X η σ) ≤ wireCost :=
    size_mul_bound (size_recip (halfMeanM_c0 M μ X) hm)
      (half_path_cost false true _ _ (stapled_length μ η σ))
  unfold pathWeight
  split
  · exact hM
  · exact half_average_bound hP hM

theorem centre_denom_bound (M : ℕ) (x : Fin (2 * M)) :
    jetSize (den M x) ≤ denomCost ∧ jetSize (denc M x) ≤ denomCost := by
  obtain ⟨hp, hm⟩ := corner_mean_cost M x
  have hi : jetSize (cenI M x) ≤ phaseCost := by
    unfold cenI
    rw [sub_eq_add_neg]
    exact half_average_bound hp ((size_neg _).le.trans hm)
  exact ⟨(size_add _ _).trans (add_le_add size_one.le hi),
    (size_sub _ _).trans (add_le_add size_one.le hi)⟩

theorem centre_turn_bound (M : ℕ) (c : Bool) (x : Fin (2 * M)) :
    jetSize (cenTurn M c x) ≤ turnCost ∧ jetSize (cenTurnInv M c x) ≤ turnCost := by
  obtain ⟨hp, hm⟩ := centre_denom_bound M x
  cases c
  · simp only [cenTurn, cenTurnInv, Bool.false_eq_true, ↓reduceIte, size_one, and_self]
    exact le_max_left (1:ℝ) (denomCost * inverseCost)
  · exact ⟨le_max_of_le_right (size_mul_bound hm (size_recip (den_c0 _ _) hp)),
      le_max_of_le_right (size_mul_bound hp (size_recip (denc_c0 _ _) hm))⟩

theorem centre_weight_bound (M : ℕ) (c : Bool) (x : Fin (2 * M))
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    jetSize (cenWeight M c x η σ) ≤ centreCost := by
  obtain ⟨hp, hm⟩ := centre_denom_bound M x
  have hP : jetSize (outHalfP M x η σ) ≤ phaseCost :=
    half_path_cost true false _ _ ((out_length η σ).trans (by decide))
  have hM : jetSize (outHalfM M x η σ) ≤ phaseCost :=
    half_path_cost false true _ _ ((out_length η σ).trans (by decide))
  have hden := size_recip (den_c0 M x) hp
  have hdenc := size_recip (denc_c0 M x) hm
  unfold cenWeight
  split
  · exact le_max_of_le_left (size_mul_bound hden hM)
  · exact le_max_of_le_right
      (size_mul_bound (size_mul_bound hden hdenc) (half_average_bound hP hM))

theorem plane_end_bound (M : ℕ) {E₂ E₃ E₄ : ℂ}
    (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    (μ : Fin 4) (X : Fin M) : jetSize (planeEnd M E₂ E₃ E₄ μ X) ≤ 1 := by
  have hbd (x : Fin (2 * M)) : jetSize (bd x) ≤ 1 := by
    simpa [sgnFac] using (size_sgn 0 x).le
  have hs : jetSize (if μ = 0 then bd (dblPos X) * bd (nxt0 (dblPos X)) else 1) ≤ 1 := by
    split
    · exact (size_mul_bound (hbd _) (hbd _)).trans_eq (one_mul _)
    · exact size_one.le
  have he := (size_cst h2 h3 h4 μ).le
  exact (size_mul_bound hs (size_mul_bound he he)).trans_eq (by norm_num)

theorem coarse_step_bound (M : ℕ) (c : Bool) {E₂ E₃ E₄ : ℂ}
    (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    (μ : Fin 4) (X : Fin M) : jetSize (coarseStep M c E₂ E₃ E₄ μ X) ≤ max 1 wireCost := by
  have hp := plane_end_bound M h2 h3 h4 μ X
  obtain ⟨ha, hb⟩ := path_mean_cost M μ X
  unfold coarseStep
  split
  · refine le_max_of_le_right (le_trans
      (size_mul_bound hp (size_mul_bound ha (size_recip (halfMeanM_c0 M μ X) hb))) ?_)
    rw [one_mul, mul_comm]
    exact le_rfl
  · rw [mul_one]
    exact le_max_of_le_left hp

theorem centred_step_bound (M : ℕ) (c : Bool) {E₂ E₃ E₄ : ℂ}
    (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    (μ : Fin 4) (X : Fin M) : jetSize (centredStep M c E₂ E₃ E₄ μ X) ≤ stepCost :=
  size_mul_bound (size_mul_bound (centre_turn_bound M c (dblPos X)).1
    (coarse_step_bound M c h2 h3 h4 μ X)) (centre_turn_bound M c (endPos μ X)).2

end
end Aperanton.AbsoluteJetBoundsForTheWilsonPathAndCentreWeights4D
