/-
  OptionsForged129.lean -- G129 (the Clay spec page's section 72): P8.3 handed a family that is
  not cold at ANOTHER bar.  `exists_two_weighted_pure_of_weightedCold_of_not_fullCold` asks that
  the family is not cold at `−log(c (c − ε))`, `c = 1 − (card − 1) κ`; here the family is only
  known not to be cold at `1/80`.
  Expected: REFUSED, one error, an application type mismatch at `hnot`.
-/
import Aperanton.ColdBoxOptionEvaluation4D

open Aperanton.SectorPurity

theorem forged129 {ι : Type*} [Fintype ι] (h f : ι → ℝ) (hh : ∀ q, 0 ≤ h q)
    (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (ε κ : ℝ)
    (hW : WeightedCold h f ε) (hκ : 0 < κ) (hκ1 : ((Fintype.card ι : ℝ) - 1) * κ ≤ 1)
    (hpos : 0 < (1 - ((Fintype.card ι : ℝ) - 1) * κ) *
      (1 - ((Fintype.card ι : ℝ) - 1) * κ - ε))
    (hnot : ¬ FullCold h f (1 / 80)) :
    ∃ q₁ q₂ : ι, q₁ ≠ q₂ ∧ κ ≤ weight h q₁ ∧ κ ≤ weight h q₂ ∧
      1 - ε / κ ≤ secPurity h f q₁ ∧ 1 - ε / κ ≤ secPurity h f q₂ :=
  exists_two_weighted_pure_of_weightedCold_of_not_fullCold hh hf hfh hH hW hκ hκ1 hpos hnot
