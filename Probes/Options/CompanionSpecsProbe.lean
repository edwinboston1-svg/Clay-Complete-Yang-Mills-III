/-
  CompanionSpecsProbe.lean -- known answers K50 to K53 for the companion specs of the cold box (modules
  SectorPurityOptions and ColdBoxCompanionSpecs4D; the Clay spec page's section 65, staked `a4911f2b8c`).

    K50 (a) three equal pure sectors: cold sector by sector and cold in the weighted mean at the
            bar `0`, the defect is `log 3`, and the family is not cold at the bar `1/80`.
            So (C) and (W) do not give (A).
        (b) one pure sector beside a sector `1/100` of purity `0`: the defect is `2 log (101/100)`,
            and the family is cold sector by sector at no bar.  So (A) does not give (C).
    K51 two sectors of weight `1/2` whose means of a field are `1` and `3`, each sector factorising
        exactly: the connected function of the mixture is `1`; and its matrix form, the transfer
        matrix `1` on two levels with the observable `diag (1, 3)`: the connected function is `1`
        at EVERY lag `x`, `y`, `s` and every time `L`.  Purity sector by sector gives no decay.
    K52 a concentrated family (one sector carries everything): the entropy of the weights is `0`.
    K53 SU(2): the family has eight sectors, it is not blind, and the purity of the box splits
        over the eight sectors at `β = 1`, `L = 1`.
  Expected: accepted; every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ColdBoxCompanionSpecs4D

open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs

namespace Aperanton.Probes.CompanionSpecs

/-- K50 (a). -/
theorem k50_equal_pure :
    SectorwiseCold (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) 0 ∧
      WeightedCold (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) 0 ∧
      defect (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) = Real.log 3 ∧
      ¬ FullCold (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 1) (1 / 80) := by
  have hcard : ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 := by
    rw [Fintype.card_fin]
    norm_num
  refine ⟨sectorwiseCold_const, weightedCold_const, ?_, ?_⟩
  · rw [defect_const, hcard]
  · apply not_fullCold_const
    rw [hcard, Real.lt_log_iff_exp_lt (by norm_num)]
    have h := exp_bar_sub_one_lt
    linarith

/-- K50 (b). -/
theorem k50_tiny :
    defect ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] = 2 * Real.log (101 / 100) ∧
      ∀ ε : ℝ, ¬ SectorwiseCold ![(1 : ℝ), 1 / 100] ![(1 : ℝ), 0] ε := by
  refine ⟨?_, fun ε ↦ not_sectorwiseCold_tiny (by norm_num) ε⟩
  rw [defect_tiny]
  norm_num

/-- K51, the mixture. -/
theorem k51_two_sectors :
    ∑ q : Fin 2, ![(1 / 2 : ℝ), 1 / 2] q * (![(1 : ℝ), 3] q * ![(1 : ℝ), 3] q) -
        (∑ q : Fin 2, ![(1 / 2 : ℝ), 1 / 2] q * ![(1 : ℝ), 3] q) *
          (∑ q : Fin 2, ![(1 / 2 : ℝ), 1 / 2] q * ![(1 : ℝ), 3] q) = 1 := by
  have h := mixture_conn_of_factorised ![(1 / 2 : ℝ), 1 / 2] ![(1 : ℝ), 3] ![(1 : ℝ), 3]
    (by norm_num [Fin.sum_univ_two])
  rw [h]
  norm_num [Fin.sum_univ_two]

/-- K51, the matrix form: the connected function does not depend on the lags. -/
theorem k51_matrix (x y s L : ℕ) :
    ((Matrix.diagonal ![(1 : ℝ), 3]).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ x *
          Matrix.diagonal ![(1 : ℝ), 3] * (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ y).trace /
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ L).trace -
      ((Matrix.diagonal ![(1 : ℝ), 3] * (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ s).trace /
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ L).trace) ^ 2 = 1 := by
  simp only [one_pow, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Matrix.trace_one, Fintype.card_fin, Fin.sum_univ_two]
  norm_num

/-- K52. -/
theorem k52_concentrated : fluxEntropy ![(2 : ℝ), 0, 0] = 0 := by
  refine fluxEntropy_of_concentrated (q₀ := 0) (fun q hq ↦ ?_) (by norm_num)
  fin_cases q
  · exact absurd rfl hq
  · rfl
  · rfl

/-- K53. -/
theorem k53_su2 :
    Fintype.card (AddChar SU2Twists ℂ) = 8 ∧
      (¬ ∀ u : SU2Group, charPlaq SU2Group su2FundRep (su2NegOne * u) =
        charPlaq SU2Group su2FundRep u) ∧
      Real.exp (-swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) 1 1) =
        ∑ ψ : AddChar SU2Twists ℂ, weight (secH SU2Group su2FundRep 1 1 su2Twist) ψ ^ 2 *
          secPurity (secH SU2Group su2FundRep 1 1 su2Twist)
            (secF SU2Group su2FundRep 1 1 su2Twist) ψ :=
  ⟨card_su2_sectors, not_blind, su2_exp_neg_swapDefect4D_eq_sum zero_le_one 1⟩

end Aperanton.Probes.CompanionSpecs

#print axioms Aperanton.Probes.CompanionSpecs.k50_equal_pure
#print axioms Aperanton.Probes.CompanionSpecs.k50_tiny
#print axioms Aperanton.Probes.CompanionSpecs.k51_two_sectors
#print axioms Aperanton.Probes.CompanionSpecs.k51_matrix
#print axioms Aperanton.Probes.CompanionSpecs.k52_concentrated
#print axioms Aperanton.Probes.CompanionSpecs.k53_su2
