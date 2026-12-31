import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/- PROBE 1 (the rules on a class contain root 891's). On the tower of root 891 read as a tower
   on the class of all functions, the centred reduction of this module is root 891's statement
   `cleanShellGroup_centered_reduction`, word for word. -/
example {Ω : Type*} (T : CondExpectTower Ω)
    {Φ χ₁ : Ω → ℝ} {B c ε₁ : ℝ}
    (hΦ : ∀ ω, |Φ ω| ≤ B) (hc : |c| ≤ B)
    (hχ : ∀ ω, 0 ≤ χ₁ ω ∧ χ₁ ω ≤ 1)
    (hclean : ∀ ω₀, |T.E 1 (fun ω ↦ (Φ ω - c) * χ₁ ω) ω₀| ≤ ε₁) :
    let Ψ : Ω → ℝ := fun ω ↦ (Φ ω - c) * (1 - χ₁ ω)
    (∀ ω, |Ψ ω| ≤ 2 * B * (1 - χ₁ ω)) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ ω₀ : Ω,
      |((T.E M Φ ω₀ - T.globalE Φ) - (T.E M Ψ ω₀ - T.globalE Ψ))| ≤ 2 * ε₁) :=
  (cleanGroup_centered_reduction_on_class (ofCondExpectTower T) trivial trivial hΦ hc hχ
    hclean).2

/- PROBE 2 (the degenerate cutoff). With the cutoff `χ = 1` the residual of the centred
   reduction is the zero function: the hypothesis `|E_1[Φ - c]| ≤ ε₁` gives
   `|E_M Φ - mean Φ| ≤ 2 ε₁` up to the centred value of the zero function. The instance checks
   that the statement specialises as it reads. -/
example {Ω : Type*} (T : ClassCondExpectTower Ω) {Φ : Ω → ℝ} {B c ε₁ : ℝ}
    (hΦa : T.Adm Φ) (hΦ : ∀ ω, |Φ ω| ≤ B) (hc : |c| ≤ B)
    (hclean : ∀ ω₀, |T.E 1 (fun ω ↦ (Φ ω - c) * (1 : ℝ)) ω₀| ≤ ε₁) :
    ∀ ω, |(Φ ω - c) * (1 - (1 : ℝ))| ≤ 2 * B * (1 - (1 : ℝ)) :=
  (cleanGroup_centered_reduction_on_class T (χ₁ := fun _ ↦ (1 : ℝ)) hΦa (T.adm_const 1) hΦ hc
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hclean).2.1

#print axioms cleanGroup_centered_reduction_on_class
#print axioms multiplicativeRoughStep_split_bound_on_class
#print axioms nestedRoughGroups_joint_contraction_on_class
