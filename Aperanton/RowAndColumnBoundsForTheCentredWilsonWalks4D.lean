/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D

/-!
# Row and column estimates for the background walks

Each step permutes the sites. When the starting site runs injectively
and the test link stays fixed, a given step contributes at most once.
The same is true when the roles are reversed. This avoids an estimate
by the number of sites even for walks crossing the seam.
-/
namespace Aperanton.RowAndColumnBoundsForTheCentredWilsonWalks4D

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

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {N M : ℕ}

def walkSeparation (x : ι → Fin N) (j : ι → Fin 4 × Fin N) : Prop :=
  (Function.Injective x ∧ ∀ a b, j a = j b) ∨
  ((∀ a b, x a = x b) ∧ Function.Injective j)

theorem step_separation {x : ι → Fin N} {j : ι → Fin 4 × Fin N}
    (h : walkSeparation x j) {p : Fin N → Fin M} (hp : Function.Injective p)
    {k : ι → Fin 4 × Fin M} (hk : ∀ a b, k a = k b ↔ j a = j b) :
    walkSeparation (fun i ↦ p (x i)) k := by
  rcases h with ⟨hx, hj⟩ | ⟨hx, hj⟩
  · exact Or.inl ⟨hp.comp hx, fun a b ↦ (hk a b).mpr (hj a b)⟩
  · exact Or.inr ⟨fun a b ↦ congrArg p (hx a b), fun _ _ e ↦ hj ((hk _ _).mp e)⟩

theorem advance_separation {x : ι → Fin N} {j : ι → Fin 4 × Fin N}
    (h : walkSeparation x j) {p : Fin N → Fin N} (hp : Function.Injective p) :
    walkSeparation (fun i ↦ p (x i)) j :=
  step_separation h hp (fun _ _ ↦ Iff.rfl)

theorem inx_injective (ν : Fin 4) : Function.Injective (inx (N := N) ν) :=
  Function.LeftInverse.injective (g := ipv ν) (ipv_inx ν)

theorem ipv_injective (ν : Fin 4) : Function.Injective (ipv (N := N) ν) :=
  Function.LeftInverse.injective (g := inx ν) (inx_ipv ν)

theorem doubled_injective : Function.Injective (dblPos (M := M)) := by
  intro x y h
  have e := congrArg Fin.val h
  simp only [dblPos] at e
  exact Fin.ext (by omega)

theorem final_injective (μ : Fin 4) : Function.Injective (endPos (M := M) μ) := by
  by_cases h : μ = 0
  · have hi : Function.Injective (nxt0 (N := 2 * M)) := by
      intro i j he
      apply inx_injective (N := 2 * M) 0
      simpa [inx] using he
    intro i j he
    apply doubled_injective
    exact hi (hi (by simpa [endPos, h] using he))
  · intro i j he
    apply doubled_injective
    simpa [endPos, h] using he

variable [Fintype ι]

theorem single_walk_sum {x : ι → Fin N} {j : ι → Fin 4 × Fin N}
    (h : walkSeparation x j) (μ : Fin 4) {w : ι → Jet2 ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, jetSize (w i) ≤ B) :
    (∑ i, jetSize ((Pi.single (μ, x i) (w i) : Fin 4 × Fin N → Jet2 ℂ) (j i))) ≤ B := by
  classical
  by_cases he : ∃ i, j i = (μ, x i)
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
    · rw [hi, Pi.single_eq_same]
      exact hw i
    intro a _ ha
    have hne : j a ≠ (μ, x a) := by
      intro e
      apply ha
      rcases h with ⟨hx,hj⟩ | ⟨hx,hj⟩
      · exact hx (congrArg Prod.snd (e.symm.trans ((hj a i).trans hi)))
      · exact hj (e.trans ((congrArg (fun z ↦ (μ,z)) (hx a i)).trans hi.symm))
    rw [Pi.single_eq_of_ne hne, size_zero]
  · push Not at he
    refine le_trans (b := 0) ?_ hB
    exact le_of_eq (sum_eq_zero fun i _ ↦ by rw [Pi.single_eq_of_ne (he i), size_zero])

theorem read_sum_bound {fc fi : Fin 4 → Fin N → Jet2 ℂ}
    (hc : ∀ μ y, jetSize (fc μ y) ≤ 169) (hi : ∀ μ y, jetSize (fi μ y) ≤ 169)
    (l : List (Fin 4 × Bool)) {x : ι → Fin N} {j : ι → Fin 4 × Fin N}
    (h : walkSeparation x j) {w : ι → Jet2 ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, jetSize (w i) ≤ B) :
    (∑ i, jetSize (walkRead inx ipv fc fi l (x i) (w i) (j i))) ≤
      B * 340 ^ l.length := by
  induction l generalizing x w B with
  | nil => simpa [walkRead] using hB
  | cons u l ih =>
    have he : B * 169 + B * 169 * 340 ^ l.length ≤ B * 340 ^ (u :: l).length := by
      rw [List.length_cons, pow_succ]
      have hk := mul_le_mul_of_nonneg_left
        (one_le_pow₀ (show (1 : ℝ) ≤ 340 by norm_num) (n := l.length)) hB
      linarith
    have add (f g : ι → Jet2 ℂ) (hf : (∑ i, jetSize (f i)) ≤ B * 169)
        (hg : (∑ i, jetSize (g i)) ≤ B * 169 * 340 ^ l.length) :
        (∑ i, jetSize (f i + g i)) ≤ B * 340 ^ (u :: l).length := by
      refine (sum_le_sum (fun i _ ↦ size_add (f i) (g i))).trans ?_
      rw [Finset.sum_add_distrib]
      exact (add_le_add hf hg).trans he
    by_cases hu : u.2 = true
    · have hp := advance_separation h (ipv_injective u.1)
      have ha (i) := size_mul_bound (hw i) (hi u.1 (ipv u.1 (x i)))
      simp only [walkRead, hu, ↓reduceIte, Pi.add_apply]
      refine add _ _ ?_ (ih hp (by positivity : 0 ≤ B * 169) ha)
      exact single_walk_sum hp u.1 (by positivity) (fun i ↦ (size_neg _).le.trans (ha i))
    · have hp := advance_separation h (inx_injective u.1)
      have ha (i) := size_mul_bound (hw i) (hc u.1 (x i))
      simp only [walkRead, hu]
      refine add _ _ ?_ (ih hp (by positivity : 0 ≤ B * 169) ha)
      exact (single_walk_sum h u.1 hB hw).trans (by linarith)

theorem out_length (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (outList η σ).length ≤ 4 := by
  unfold outList
  split_ifs <;> simp

theorem stapled_length (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (stapledWalk μ η σ).length ≤ 10 := by
  have hb : (backList η σ).length ≤ 4 := by
    unfold backList
    split_ifs <;> simp
  simp only [stapledWalk, List.length_append, List.length_cons, List.length_nil]
  have ho := out_length η σ
  omega

theorem transport_sum_bound (c : Bool) {E₂ E₃ E₄ : ℂ}
    (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    {x : ι → Fin N} {j : ι → Fin 4 × Fin N} (h : walkSeparation x j)
    (l : List (Fin 4 × Bool)) {d : ℕ} (hl : l.length ≤ d) :
    (∑ i, jetSize (walkRead inx ipv (adjFac c true E₂ E₃ E₄)
      (adjFac c false (starRingEnd ℂ E₂) (starRingEnd ℂ E₃) (starRingEnd ℂ E₄))
        l (x i) 1 (j i))) ≤ 340 ^ d := by
  have ha : ∀ i : ι, jetSize ((fun _ : ι ↦ (1 : Jet2 ℂ)) i) ≤ 1 := fun _ ↦ size_one.le
  refine (read_sum_bound (adjoint_factor_bound c true h2 h3 h4)
    (adjoint_factor_bound c false ((Complex.norm_conj _).trans h2)
      ((Complex.norm_conj _).trans h3) ((Complex.norm_conj _).trans h4))
    l h zero_le_one ha).trans ?_
  rw [one_mul]
  exact pow_le_pow_right₀ (by norm_num) hl

end
end Aperanton.RowAndColumnBoundsForTheCentredWilsonWalks4D
