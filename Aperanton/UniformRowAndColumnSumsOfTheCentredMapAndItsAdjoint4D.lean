/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AbsoluteJetBoundsForTheWilsonPathAndCentreWeights4D

/-!
# A uniform row and column bound for the complete normalized maps

Fix the coarse direction and alias. Varying the observed link gives
a row estimate and varying the starting site gives a column estimate.
Either way the centre turns and the normalization act by multiplication
on a bounded path sum.
-/
namespace Aperanton.UniformRowAndColumnSumsOfTheCentredMapAndItsAdjoint4D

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
open Aperanton.AbsoluteJetBoundsForTheWilsonPathAndCentreWeights4D

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem sum_weighted_size {u v : ι → Jet2 ℂ} {A B : ℝ} (hA : 0 ≤ A)
    (hu : ∀ i, jetSize (u i) ≤ A) (hv : (∑ i, jetSize (v i)) ≤ B) :
    (∑ i, jetSize (u i * v i)) ≤ A * B := by
  refine (sum_le_sum (s := Finset.univ) (fun i _ ↦ size_mul_bound (hu i)
    (le_rfl : jetSize (v i) ≤ jetSize (v i)))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hv hA

variable {M : ℕ} {E₂ E₃ E₄ : ℂ}

theorem sum_centre_reading (c : Bool) (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    {x : ι → Fin (2 * M)} {j : ι → Idx (2 * M)} (h : walkSeparation x j) :
    (∑ i, jetSize (cenRow M c E₂ E₃ E₄ (x i) (j i))) ≤ centreCost * 340 ^ 4 := by
  unfold cenRow
  refine sum_size_avgC _ fun η σ ↦ ?_
  exact sum_weighted_size (by unfold centreCost inverseCost denomCost phaseCost; positivity)
    (fun i ↦ centre_weight_bound M c (x i) η σ)
    (transport_sum_bound c h2 h3 h4 h _ (out_length η σ))

theorem sum_wire_reading (c : Bool) (n2 n3 n4 : ℕ) (μ : Fin 4) (k : Fin 8)
    {x : ι → Fin M} {j : ι → Idx (2 * M)}
    (h : walkSeparation (fun i ↦ dblPos (x i)) j) :
    (∑ i, jetSize (stapledP M c n2 n3 n4 (μ, x i) (j i, k))) ≤ wireCost * 340 ^ 10 := by
  simp only [stapledP, Matrix.of_apply]
  refine sum_size_avg μ _ fun η σ ↦ ?_
  exact sum_weighted_size (by unfold wireCost phaseCost; positivity)
    (fun i ↦ path_weight_bound M c μ (x i) η σ)
    (transport_sum_bound c (phE_unit _ _) (phE_unit _ _) (phE_unit _ _) h _
      (stapled_length μ η σ))

def readingCost : ℝ :=
  turnCost * (wireCost * 340 ^ 10) + centreCost * 340 ^ 4 +
    stepCost * (centreCost * 340 ^ 4)

theorem reading_cost_nonneg : 0 ≤ readingCost := by
  unfold readingCost stepCost turnCost centreCost wireCost inverseCost denomCost phaseCost
  positivity

theorem sum_centred_reading (c : Bool) (n2 n3 n4 : ℕ) (μ : Fin 4) (k : Fin 8)
    {x : ι → Fin M} {j : ι → Idx (2 * M)}
    (hs : walkSeparation (fun i ↦ dblPos (x i)) j)
    (he : walkSeparation (fun i ↦ endPos μ (x i)) j) :
    (∑ i, jetSize (centredP M c n2 n3 n4 (μ, x i) (j i, k))) ≤ readingCost := by
  let z := aliasTriple M n2 n3 n4 k
  have h2 := phE_unit M z.1
  have h3 := phE_unit M z.2.1
  have h4 := phE_unit M z.2.2
  have ht : 0 ≤ turnCost := zero_le_one.trans (le_max_left _ _)
  have hd : 0 ≤ stepCost := by
    have h0 := zero_le_one.trans (le_max_left (1:ℝ) wireCost)
    unfold stepCost
    positivity
  have h₁ := sum_weighted_size ht (fun i ↦ (centre_turn_bound M c (dblPos (x i))).1)
    (sum_wire_reading c n2 n3 n4 μ k hs)
  have h₂ := sum_centre_reading c h2 h3 h4 hs
  have h₃ := sum_weighted_size hd (fun i ↦ centred_step_bound M c h2 h3 h4 μ (x i))
    (sum_centre_reading c h2 h3 h4 he)
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [centredP, Matrix.of_apply]
  exact (size_add _ _).trans (add_le_add (size_sub _ _) le_rfl)

theorem reading_rows (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Idx M) :
    (∑ j, jetSize (centredP M c n2 n3 n4 i j)) ≤ 8 * readingCost := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine (sum_le_sum (s := Finset.univ) fun k _ ↦
    sum_centred_reading c n2 n3 n4 i.1 k (x := fun _ ↦ i.2) (j := id)
      (Or.inr ⟨fun _ _ ↦ rfl, Function.injective_id⟩)
      (Or.inr ⟨fun _ _ ↦ rfl, Function.injective_id⟩)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem reading_columns (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (j : Idx (2 * M) × Fin 8) :
    (∑ i, jetSize (centredP M c n2 n3 n4 i j)) ≤ 4 * readingCost := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s := Finset.univ) fun μ _ ↦
    sum_centred_reading c n2 n3 n4 μ j.2 (x := id) (j := fun _ ↦ j.1)
      (Or.inl ⟨doubled_injective, fun _ _ ↦ rfl⟩)
      (Or.inl ⟨final_injective μ, fun _ _ ↦ rfl⟩)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

def normalizationCost : ℝ := ‖(((Real.sqrt 8 : ℝ) : ℂ)⁻¹)‖ * (1 + phaseCost ^ 2)

theorem normalized_entries (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Idx M)
    (j : Idx (2 * M) × Fin 8) :
    jetSize (normQ M c n2 n3 n4 i j) ≤
      normalizationCost * jetSize (centredP M c n2 n3 n4 i j) ∧
    jetSize (normQd M c n2 n3 n4 j i) ≤
      normalizationCost * jetSize (centredP M c n2 n3 n4 i j) := by
  have hs := (size_const (((Real.sqrt 8 : ℝ) : ℂ)⁻¹)).le
  have hr := root_size_bound M i.1 i.2
  simp only [normQ, normQd, Matrix.smul_apply, smul_eq_mul, rootRadii, Matrix.diagonal_mul,
    Matrix.mul_diagonal, jetAdjoint, Matrix.transpose_apply, Matrix.map_apply]
  unfold normalizationCost
  rw [mul_assoc]
  constructor
  · exact size_mul_bound hs (size_mul_bound hr le_rfl)
  · rw [mul_comm (Jet2.map _ _)]
    exact size_mul_bound hs (size_mul_bound hr (size_conj _).le)

end
end Aperanton.UniformRowAndColumnSumsOfTheCentredMapAndItsAdjoint4D
