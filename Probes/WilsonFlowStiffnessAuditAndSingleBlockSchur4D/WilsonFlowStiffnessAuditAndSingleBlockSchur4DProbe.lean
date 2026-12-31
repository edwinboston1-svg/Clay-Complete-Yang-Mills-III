/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

/-!
# Positive Probe for `Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D` (`UNB §116 WFSA`)
-/

set_option autoImplicit false

open MeasureTheory Set Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

namespace Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D

theorem wfsa1_probe_m_cov_one_wrap (c : Fin 1 → Fin 1 → ℝ) :
    (1 : ℝ) * ∑ b : Fin 1, ∑ i : Fin 1, (c b i) ^ 2 ≤
      ∑ b : Fin 1, ∑ _p : Fin 1, (c b 0) ^ 2 := by
  refine allM0_singleBlock_covering_dualWitness_schur_coercivity
    (B := Fin 1) (Nbr := Fin 1) (P := Fin 1) (F₀ := Fin 1)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun b _ ↦ c b 0) c 1 ?_ ?_ ?_
  · intro b _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      zero_mul, add_zero]
  · intro _ _ _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul]
  · intro c₀
    simp only [singleBlockDualMatrix, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    exact le_of_eq (by ring)

theorem wfsa2_probe_su2_linkHaar4D_basin (p₀ : Plaquette4D (cube4 2)) :
    (∃ σ ∈ Set.Icc (0 : ℝ) 1, Real.exp (-σ) ≤ Real.exp (-0) / 1) ∧
    (linkHaar4D SU2Group (cube4 2) Set.univ).toReal * (1 : ℝ) ≤
      ∫ U : Link4D (cube4 2) → SU2Group,
        (3 + charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀))
        ∂(linkHaar4D SU2Group (cube4 2)) := by
  have hcont : Continuous (fun U : Link4D (cube4 2) → SU2Group ↦
      3 + charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) :=
    continuous_const.add ((continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy4D SU2Group p₀))
  have hbd : ∀ U : Link4D (cube4 2) → SU2Group,
      1 ≤ 3 + charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) := fun U ↦ by
    have h := (abs_le.mp (abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy4D U p₀))).1
    push_cast at h
    linarith
  exact flow_minGradSq_decay_vs_criticalBasin_action_floor
    (linkHaar4D SU2Group (cube4 2)) (s := fun σ ↦ Real.exp (-σ)) (g := fun σ ↦ Real.exp (-σ))
    zero_lt_one (Real.exp_pos _).le (Real.continuous_exp.comp continuous_neg)
    (fun σ ↦ by
      have h := (Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_neg σ)
      rw [mul_neg, mul_one] at h
      exact h)
    Set.univ MeasurableSet.univ
    (fun U ↦ 3 + charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun U ↦ le_trans zero_le_one (hbd U)) (fun U _ ↦ hbd U)

theorem wfsa3_probe_su2_linkHaar4D_contact_wall
    (H J_IR J_UV O : (Link4D (cube4 2) → SU2Group) → ℝ) {κ B_IR B_UV B_O : ℝ}
    (hIR_m : AEStronglyMeasurable J_IR (linkHaar4D SU2Group (cube4 2)))
    (hUV_m : AEStronglyMeasurable J_UV (linkHaar4D SU2Group (cube4 2)))
    (hO_m : AEStronglyMeasurable O (linkHaar4D SU2Group (cube4 2)))
    (hIR_b : ∀ ω, |J_IR ω| ≤ B_IR) (hUV_b : ∀ ω, |J_UV ω| ≤ B_UV) (hO_b : ∀ ω, |O ω| ≤ B_O)
    (hH_decomp : ∫ ω, H ω ∂(linkHaar4D SU2Group (cube4 2)) =
      κ + ∫ ω, (J_IR ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)) +
        ∫ ω, (J_UV ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)))
    (hO2_pos : 0 < ∫ ω, (O ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)))
    (hUV_orth : ∫ ω, J_UV ω * O ω ∂(linkHaar4D SU2Group (cube4 2)) = 0) :
    κ + ∫ ω, (J_UV ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2)) ≤
      ∫ ω, H ω ∂(linkHaar4D SU2Group (cube4 2)) -
        (∫ ω, (J_IR ω + J_UV ω) * O ω ∂(linkHaar4D SU2Group (cube4 2))) ^ 2 /
          (∫ ω, (O ω) ^ 2 ∂(linkHaar4D SU2Group (cube4 2))) :=
  cramerRao_uvOrthogonal_estimator_leaves_bare_contact_wall
    (linkHaar4D SU2Group (cube4 2)) H J_IR J_UV O hIR_m hUV_m hO_m hIR_b hUV_b hO_b
    hH_decomp hO2_pos hUV_orth

theorem wfsa4_probe_roughWall_polyakov (t : ℝ) :
    4 * (Real.sin t) ^ 2 ≤
      quatDiffSq4 (quatConj4 (Real.cos t) (Real.sin t * 1) (Real.sin t * 0) (Real.sin t * 0)
        0 1 0 0) (0, 1, 0, 0) +
      quatDiffSq4 (quatConj4 (Real.cos t) (Real.sin t * 1) (Real.sin t * 0) (Real.sin t * 0)
        0 0 1 0) (0, 0, 1, 0) :=
  (su2_roughWall_orthogonalPolyakov_commutator_floor (n₁ := 1) (n₂ := 0) (n₃ := 0)
    (by norm_num) t).2.1

end Aperanton.Probes.WilsonFlowStiffnessAuditAndSingleBlockSchur4D
