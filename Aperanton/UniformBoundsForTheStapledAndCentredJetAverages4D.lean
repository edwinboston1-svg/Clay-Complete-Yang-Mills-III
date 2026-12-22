/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RowAndColumnBoundsForTheCentredWilsonWalks4D

/-!
# The two path averages and the radius of the variable penalty

The coefficient bound for an average is taken after summing over an
arbitrary finite index. This preserves row and column estimates with
the same constant. The second coefficient of the root of the radius
is controlled by the actual variance of the 192 path phases.
-/
namespace Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D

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

set_option autoImplicit false
noncomputable section

theorem averaged_size {ι α β : Type*} [Fintype ι] (s : Finset α) (t : Finset β) {c : ℂ}
    (hc : ‖c‖ * s.card * t.card = 1) (F : ι → α → β → Jet2 ℂ) {B : ℝ}
    (h : ∀ a b, (∑ i, jetSize (F i a b)) ≤ B) :
    (∑ i, jetSize (constHom c * ∑ a ∈ s, ∑ b ∈ t, F i a b)) ≤ B := by
  calc
    _ ≤ ∑ i, ‖c‖ * ∑ a ∈ s, ∑ b ∈ t, jetSize (F i a b) := by
      refine sum_le_sum fun i _ ↦ size_mul_bound (size_const c).le ?_
      exact (size_sum s _).trans (sum_le_sum fun a _ ↦ size_sum t _)
    _ = ‖c‖ * ∑ a ∈ s, ∑ b ∈ t, ∑ i, jetSize (F i a b) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (‖c‖ * ·) (sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    _ ≤ ‖c‖ * ∑ _a ∈ s, ∑ _b ∈ t, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ h a b)
        (norm_nonneg _)
    _ = B := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hc, one_mul]

variable {ι : Type*} [Fintype ι]

theorem sum_size_avg (μ : Fin 4)
    (F : ι → (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) {B : ℝ}
    (h : ∀ a b, (∑ i, jetSize (F i a b)) ≤ B) :
    (∑ i, jetSize (avg μ (F i))) ≤ B := by
  refine averaged_size (wires μ) Finset.univ (c := 1 / 192) ?_ F h
  rw [wires_card, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

theorem sum_size_avgC (F : ι → (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) {B : ℝ}
    (h : ∀ a b, (∑ i, jetSize (F i a b)) ≤ B) :
    (∑ i, jetSize (avgC (F i))) ≤ B := by
  refine averaged_size Finset.univ Finset.univ (c := 1 / 384) ?_ F h
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hc]
  norm_num [Nat.factorial]

theorem size_avg (μ : Fin 4) (F : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) {B : ℝ}
    (h : ∀ a b, jetSize (F a b) ≤ B) : jetSize (avg μ F) ≤ B := by
  simpa using sum_size_avg μ (fun _ : Unit ↦ F) (B := B) (fun a b ↦ by simpa using h a b)

theorem size_avgC (F : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) {B : ℝ}
    (h : ∀ a b, jetSize (F a b) ≤ B) : jetSize (avgC F) ≤ B := by
  simpa using sum_size_avgC (fun _ : Unit ↦ F) (B := B) (fun a b ↦ by simpa using h a b)

def phaseCost : ℝ := 13 ^ 10

theorem half_walk_bound {N : ℕ} (p q : Bool) (l : List (Fin 4 × Bool)) (x : Fin N)
    (w : Jet2 ℂ) :
    jetSize (walkEnd inx ipv (hlfFac p) (hlfFac q) l x w).2 ≤
      jetSize w * 13 ^ l.length := by
  induction l generalizing x w with
  | nil => simp [walkEnd]
  | cons a l ih =>
    rw [walkEnd, List.length_cons, pow_succ', ← mul_assoc]
    split
    · exact (ih _ _).trans (mul_le_mul_of_nonneg_right
        (size_mul_bound le_rfl (half_factor_bound _ _ _)) (by positivity))
    · exact (ih _ _).trans (mul_le_mul_of_nonneg_right
        (size_mul_bound le_rfl (half_factor_bound _ _ _)) (by positivity))

theorem half_path_cost {N : ℕ} (p q : Bool) (l : List (Fin 4 × Bool)) (x : Fin N)
    (h : l.length ≤ 10) :
    jetSize (walkEnd inx ipv (hlfFac p) (hlfFac q) l x 1).2 ≤ phaseCost := by
  refine (half_walk_bound p q l x 1).trans ?_
  rw [size_one, one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem path_mean_cost (M : ℕ) (μ : Fin 4) (X : Fin M) :
    jetSize (halfMeanP M μ X) ≤ phaseCost ∧ jetSize (halfMeanM M μ X) ≤ phaseCost :=
  ⟨size_avg μ _ (fun η σ ↦ half_path_cost true false _ _ (stapled_length μ η σ)),
    size_avg μ _ (fun η σ ↦ half_path_cost false true _ _ (stapled_length μ η σ))⟩

theorem corner_mean_cost (M : ℕ) (x : Fin (2 * M)) :
    jetSize (cenP M x) ≤ phaseCost ∧ jetSize (cenM M x) ≤ phaseCost :=
  ⟨size_avgC _ (fun η σ ↦ half_path_cost true false _ _
      ((out_length η σ).trans (by decide))),
    size_avgC _ (fun η σ ↦ half_path_cost false true _ _
      ((out_length η σ).trans (by decide)))⟩

theorem phase_variance_le (M : ℕ) (μ : Fin 4) (X : Fin M) :
    phaseVariance M μ X ≤ (2 * phaseCost) ^ 2 := by
  have he (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
      Complex.normSq ((pathHalfP M μ X η σ).c1 - (halfMeanP M μ X).c1) ≤
        (2 * phaseCost) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    rw [two_mul]
    exact add_le_add ((size_coeff _).2.1.trans
      (half_path_cost true false _ _ (stapled_length μ η σ)))
      ((size_coeff _).2.1.trans (path_mean_cost M μ X).1)
  unfold phaseVariance
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := wires μ) fun η _ ↦
    sum_le_sum (s := Finset.univ) fun σ _ ↦ he η σ) (by norm_num : (0:ℝ) ≤ 1 / 192)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, wires_card, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem root_size_bound (M : ℕ) (μ : Fin 4) (X : Fin M) :
    jetSize (rootJet M μ X) ≤ 1 + phaseCost ^ 2 := by
  have h := phase_variance_le M μ X
  simp only [jetSize, rootJet, norm_one, norm_zero, add_zero, norm_div, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (phaseVariance_nonneg M μ X), Complex.norm_ofNat]
  linarith

end
end Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D
