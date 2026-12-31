import Aperanton.ThreeQuarterEntropyAndVirialSlack4D

set_option autoImplicit false

open Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.HalfTimeEntropyAllCouplings4D
open Aperanton.ThreeQuarterEntropyAndVirialSlack4D

noncomputable section

/-- **K1:** Singleton equality of `entropy_le_threeQuarter_finset` at `w = 1 / 16`
    (`(1/16)^{3/4} = 1/8`). -/
theorem k1_threeQuarter_singleton_sixteenth :
    ∑ _i ∈ ({(0 : Fin 1)} : Finset (Fin 1)), (1 / 16 : ℝ) * Real.log (1 / (1 / 16 : ℝ)) =
      4 * (∑ _i ∈ ({(0 : Fin 1)} : Finset (Fin 1)), (1 / 16 : ℝ)) *
        Real.log ((∑ _i ∈ ({(0 : Fin 1)} : Finset (Fin 1)), (1 / 16 : ℝ) ^ (3 / 4 : ℝ)) /
          ∑ _i ∈ ({(0 : Fin 1)} : Finset (Fin 1)), (1 / 16 : ℝ)) ∧
    (1 / 16 : ℝ) ^ (3 / 4 : ℝ) = 1 / 8 := by
  refine ⟨entropy_threeQuarter_singleton_eq (0 : Fin 1) (fun _ ↦ (1 / 16 : ℝ)) (by norm_num), ?_⟩
  have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) (3 / 4)
  have hlog : Real.log ((1 / 16 : ℝ) ^ (3 / 4 : ℝ)) = Real.log (1 / 8 : ℝ) := by
    have h8 : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.log_rpow (by norm_num), h16, h8, Real.log_pow, Real.log_pow]
    ring
  calc (1 / 16 : ℝ) ^ (3 / 4 : ℝ)
      = Real.exp (Real.log ((1 / 16 : ℝ) ^ (3 / 4 : ℝ))) := (Real.exp_log hpos).symm
    _ = Real.exp (Real.log (1 / 8 : ℝ)) := congrArg Real.exp hlog
    _ = 1 / 8 := Real.exp_log (by norm_num)

/-- **K2:** Appending a zero weight leaves `entropy_le_threeQuarter_finset` invariant and valid. -/
theorem k2_threeQuarter_zero_weight_valid :
    ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        (![(1 / 16 : ℝ), 0] i) * Real.log (1 / (![(1 / 16 : ℝ), 0] i)) ≤
      4 * (∑ i ∈ (Finset.univ : Finset (Fin 2)), ![(1 / 16 : ℝ), 0] i) *
        Real.log ((∑ i ∈ (Finset.univ : Finset (Fin 2)), (![(1 / 16 : ℝ), 0] i) ^ (3 / 4 : ℝ)) /
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![(1 / 16 : ℝ), 0] i) :=
  entropy_le_threeQuarter_finset Finset.univ ![(1 / 16 : ℝ), 0] fun i _ ↦ by
    fin_cases i <;> norm_num

/-- **K3:** `gram_entropy_threeQuarter_eventually_le` instantiated on `SU2Group`
    (`su2FundRep`, `m = 1`, `ε = 1`); its hypothesis is on `swapDefect4D`. -/
theorem k3_su2_threeQuarter_entropy_eventually_le {β : ℝ} (hβ : 0 ≤ β)
    (hA : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (4 * 1) ≤ 1 / 75) :
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 (2 * 1)) 2 K)]
      (i₀ : SliceMode (slice4 (2 * 1)) 2 K),
      (∀ i, gramEig SU2Group (slice4 (2 * 1)) su2FundRep β K i ≤
          gramEig SU2Group (slice4 (2 * 1)) su2FundRep β K i₀) →
      2 * ∑ i ∈ Finset.univ.erase i₀,
          gramRatio SU2Group (slice4 (2 * 1)) su2FundRep β K i₀ i ^ (4 * 1) *
            Real.log (1 / gramRatio SU2Group (slice4 (2 * 1)) su2FundRep β K i₀ i ^ (4 * 1)) ≤
        560 / 69 * (polyAxis0Defect SU2Group su2FundRep β K (4 * 1) (slice4 (2 * 1)) *
          (Real.log (1 / polyAxis0Defect SU2Group su2FundRep β K (4 * 1) (slice4 (2 * 1))) +
            (exactAxis0Defect SU2Group su2FundRep β (3 * 1) (slice4 (2 * 1)) + 1) + Real.log 2)) :=
  gram_entropy_threeQuarter_eventually_le SU2Group su2FundRep hβ 1 hA one_pos

/-- **K4:** `hasDerivAt_defect_le_entropy_plus_slack_of_oneSided` at a zero gap with the positive
    slack `δ = 1` (the constant matrix `1`, `c₁ = 1`, `L = 1`). -/
theorem k4_oneSided_slack_const_diag (β : ℝ) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun _b : ℝ ↦ 2 * Real.log ((((1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 1).trace) -
          Real.log ((((1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (2 * 1)).trace)) A' β ∧
      A' ≤ 2 * 1 * ∑ _k ∈ Finset.univ.erase (0 : Fin 2),
          (((1 : ℝ) / 1) ^ 1) * Real.log (1 / (((1 : ℝ) / 1) ^ 1)) +
        2 * 1 * 1 * ∑ _k ∈ Finset.univ.erase (0 : Fin 2), ((1 : ℝ) / 1) ^ 1 := by
  refine hasDerivAt_defect_le_entropy_plus_slack_of_oneSided
    (M := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (M' := 0)
    (fun i j ↦ hasDerivAt_const β _) 1 (fun _ ↦ 1)
    (by simp) (by simp) (by simp) 1 Nat.one_pos (0 : Fin 2)
    (fun _ ↦ one_pos) (fun _ ↦ le_rfl) zero_le_one zero_le_one ?_ ?_
  · simp
  · intro _k _
    simp

/-- **K5:** `powerLaw_transition_violates_linear_sublevel_slope` at `c₀ = 1, η = 1`
    (`U(1)` / mean-field `ν = 1`). -/
theorem k5_meanField_nu1_violates_linear_slope :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 1 * ((2 : ℝ) ^ k) ^ (1 : ℝ) ≤ C * ((k : ℝ) + 1) :=
  powerLaw_transition_violates_linear_sublevel_slope one_pos one_pos

end

#print axioms k1_threeQuarter_singleton_sixteenth
#print axioms k2_threeQuarter_zero_weight_valid
#print axioms k3_su2_threeQuarter_entropy_eventually_le
#print axioms k4_oneSided_slack_const_diag
#print axioms k5_meanField_nu1_violates_linear_slope
