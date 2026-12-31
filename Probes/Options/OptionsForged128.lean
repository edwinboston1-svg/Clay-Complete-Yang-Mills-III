/-
  OptionsForged128.lean -- G128 (the Clay spec page's section 72): P8.2 handed the bound of the
  purities around ANOTHER sector.  `sum_weight_erase_le_of_weightedCold` bounds the weight of the
  sectors other than `q₀` when every sector other than `q₀` is impure; here the hypothesis is
  about the sectors other than `q₁`.
  Expected: REFUSED, one error, an application type mismatch at `himp`.
-/
import Aperanton.ColdBoxOptionEvaluation4D

open Aperanton.SectorPurity

theorem forged128 {ι : Type*} [Fintype ι] [DecidableEq ι] (h f : ι → ℝ) (hh : ∀ q, 0 ≤ h q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (ε pbar : ℝ) (hW : WeightedCold h f ε) (q₀ q₁ : ι)
    (hp : pbar < 1) (himp : ∀ q, q ≠ q₁ → secPurity h f q ≤ pbar) :
    ∑ q ∈ Finset.univ.erase q₀, weight h q ≤ ε / (1 - pbar) :=
  sum_weight_erase_le_of_weightedCold hh hfh hW hp himp
