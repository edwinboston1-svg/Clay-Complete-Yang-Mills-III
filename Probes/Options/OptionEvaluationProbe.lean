/-
  OptionEvaluationProbe.lean -- known answers K58 and K59 for the evaluation of the options of the
  cold box (module ColdBoxOptionEvaluation4D; the Clay spec page's section 72, staked
  `de87c622d0`).

    K58 P8.2 on the family of K50 (b), `h = (1, 1/100)`, `f = (1, 0)`: the family is cold in the
        weighted mean at `1/101`, the sector other than the first has purity `0`, so
        `θ = 1/101`, and the theorem's bound `(100/101)(99/101) = 9900/10201` stands against the
        purity of the family, which is `10000/10201`.  The bound is not vacuous and is not sharp.
    K59 P8.3 on three equal pure sectors at `κ = 1/5`, `ε = 0`: the family is cold in the weighted
        mean at `0` and is not cold at `−log((1 − 2/5)(1 − 2/5 − 0)) = log (25/9)` (its defect is
        `log 3`), and the theorem returns two different sectors of weight at least `1/5` and of
        purity at least `1`.
  Expected: accepted; every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ColdBoxOptionEvaluation4D

open Aperanton.SectorPurity

namespace Aperanton.Probes.OptionEvaluation

/-- K58. -/
theorem k58_tiny :
    (9900 : ℝ) / 10201 ≤ purity ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] ∧
      purity ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] = 10000 / 10201 := by
  have hW : WeightedCold ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] (1 / 101) := by
    unfold WeightedCold weight secPurity
    norm_num [Fin.sum_univ_two]
  have himp : ∀ q : Fin 2, q ≠ 0 → secPurity ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] q ≤ 0 := by
    intro q hq
    fin_cases q
    · exact absurd rfl hq
    · unfold secPurity
      norm_num
  have hh : ∀ q : Fin 2, (0 : ℝ) ≤ ![(1 : ℝ), 1 / 100] q := by
    intro q
    fin_cases q <;> norm_num
  have hf : ∀ q : Fin 2, (0 : ℝ) ≤ ![(1 : ℝ), 0] q := by
    intro q
    fin_cases q <;> norm_num
  have hfh : ∀ q : Fin 2, ![(1 : ℝ), 0] q ≤ ![(1 : ℝ), 1 / 100] q ^ 2 := by
    intro q
    fin_cases q <;> norm_num
  have hH : (0 : ℝ) < ∑ k : Fin 2, ![(1 : ℝ), 1 / 100] k := by
    norm_num [Fin.sum_univ_two]
  have h := purity_ge_of_weightedCold_of_impure hh hf hfh hH hW (q₀ := 0) (pbar := 0)
    (by norm_num) himp (by norm_num)
  refine ⟨le_trans (le_of_eq ?_) h, ?_⟩
  · norm_num
  · unfold purity
    norm_num [Fin.sum_univ_two]

/-- K59. -/
theorem k59_three_equal :
    ∃ q₁ q₂ : Fin 3, q₁ ≠ q₂ ∧
      (1 / 5 : ℝ) ≤ weight (fun _ : Fin 3 ↦ (1 : ℝ)) q₁ ∧
      (1 / 5 : ℝ) ≤ weight (fun _ : Fin 3 ↦ (1 : ℝ)) q₂ ∧
      (1 : ℝ) ≤ secPurity (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) q₁ ∧
      (1 : ℝ) ≤ secPurity (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) q₂ := by
  have hcard : ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 := by
    rw [Fintype.card_fin]
    norm_num
  have hH : (0 : ℝ) < ∑ _k : Fin 3, (1 : ℝ) := by norm_num
  have hnot : ¬ FullCold (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1)
      (-Real.log ((1 - ((Fintype.card (Fin 3) : ℝ) - 1) * (1 / 5)) *
        (1 - ((Fintype.card (Fin 3) : ℝ) - 1) * (1 / 5) - 0))) := by
    apply not_fullCold_const
    rw [hcard]
    have e : (1 - ((3 : ℝ) - 1) * (1 / 5)) * (1 - ((3 : ℝ) - 1) * (1 / 5) - 0) = 9 / 25 := by
      norm_num
    rw [e, ← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨q₁, q₂, hne, h1, h2, h3, h4⟩ :=
    exists_two_weighted_pure_of_weightedCold_of_not_fullCold
      (h := fun _ : Fin 3 ↦ (1 : ℝ)) (f := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) hH
      weightedCold_const (κ := 1 / 5) (by norm_num)
      (by rw [hcard]; norm_num) (by rw [hcard]; norm_num) hnot
  exact ⟨q₁, q₂, hne, h1, h2, le_trans (by norm_num) h3, le_trans (by norm_num) h4⟩

end Aperanton.Probes.OptionEvaluation

#print axioms Aperanton.Probes.OptionEvaluation.k58_tiny
#print axioms Aperanton.Probes.OptionEvaluation.k59_three_equal
