/-
  WeightedHotEndProbe.lean -- known answer K60 for the largest sector under the weighted test
  (module ColdBoxWeightedHotEnd4D; the Clay spec page's section 74, staked `8ac3dc44d3`).

    K60 P8.5 on the family of K50 (b), `h = (1, 1/100)`, `f = (1, 0)`: the first sector is the
        largest, the theorem gives its weight at least `1/2` (it is `100/101`), the family is cold
        in the weighted mean at `1/101`, and the theorem's bound `1 − 2/101 = 99/101` stands
        against the purity of the first sector, which is `1`.
  Expected: accepted; the `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ColdBoxWeightedHotEnd4D

open Aperanton.SectorPurity

namespace Aperanton.Probes.WeightedHotEnd

/-- K60. -/
theorem k60_largest :
    (99 : ℝ) / 101 ≤ secPurity ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] 0 ∧
      secPurity ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] 0 = 1 ∧
      (1 : ℝ) / 2 ≤ weight ![(1 : ℝ), 1 / 100] 0 := by
  have hW : WeightedCold ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] (1 / 101) := by
    unfold WeightedCold weight secPurity
    norm_num [Fin.sum_univ_two]
  have hh : ∀ q : Fin 2, (0 : ℝ) ≤ ![(1 : ℝ), 1 / 100] q := by
    intro q
    fin_cases q <;> norm_num
  have hfh : ∀ q : Fin 2, ![(1 : ℝ), 0] q ≤ ![(1 : ℝ), 1 / 100] q ^ 2 := by
    intro q
    fin_cases q <;> norm_num
  have hH : (0 : ℝ) < ∑ k : Fin 2, ![(1 : ℝ), 1 / 100] k := by
    norm_num [Fin.sum_univ_two]
  have hmax : ∀ q : Fin 2, weight ![(1 : ℝ), 1 / 100] q ≤ weight ![(1 : ℝ), 1 / 100] 0 := by
    intro q
    fin_cases q
    · exact le_refl _
    · unfold weight
      norm_num [Fin.sum_univ_two]
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by
    rw [Fintype.card_fin]
    norm_num
  have h1 := secPurity_ge_of_weightedCold_of_max hh hfh hH hW hmax
  have h2 := inv_card_le_weight_of_max hH hmax
  rw [hcard] at h1 h2
  refine ⟨le_trans (by norm_num) h1, ?_, le_trans (by norm_num) h2⟩
  unfold secPurity
  norm_num

end Aperanton.Probes.WeightedHotEnd

#print axioms Aperanton.Probes.WeightedHotEnd.k60_largest
