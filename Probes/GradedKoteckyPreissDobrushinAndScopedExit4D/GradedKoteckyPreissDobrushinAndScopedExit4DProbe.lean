import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

namespace Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D

theorem gkpd1_probe_sum_and_osc (K_s : ℕ) :
    ∑ k ∈ Finset.Icc 1 K_s, ((k + 1 : ℕ) : ℝ) ^ 4 * (1 / 2 : ℝ) ^ k ≤
      (2 : ℝ) ^ 4 * (Nat.factorial 4 : ℝ) * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ (4 + 1) :=
  sum_succ_pow_mul_geom_le 4 K_s (by norm_num) (by norm_num)

theorem gkpd2_probe_su3_unconditional_poincare
    {K_s : ℕ} (hK : K_s < 4)
    (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ (1 / 10 ^ 12 : ℝ) * (1 / 2 : ℝ) ^ k)
    {τ u : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {h : (Link4D (fun _ ↦ 4) → SUNGroup 3) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    (1 / 2 : ℝ) * gibbsVar (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := fun _ ↦ 4) 2
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (1 / 200) (1 / 2000)
          (gradedKPPatchPotential K_s w) τ u) h ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := fun _ ↦ 4) 2
          (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (1 / 200) (1 / 2000)
          (gradedKPPatchPotential K_s w) τ u) h := by
  have hb3 : ∀ g : SUNGroup 3,
      |(sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq g| ≤ (3 : ℝ) := fun g ↦
    abs_charPlaq_le_dim (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep g
  have hα : gradedKPDobrushinAlpha (3 : ℝ) (1 / 200) (1 / 2000) (1 / 10 ^ 12) (1 / 2) ≤
      1 - (1 / 2 : ℝ) := by
    unfold gradedKPDobrushinAlpha; norm_num
  exact gradedKP_dressedCutMid_heatBath_poincare_unconditional
    (fun _ ↦ by norm_num) (fun _ ↦ hK) 2
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).continuous_wilsonPlaq hb3
    (1 / 200) (1 / 2000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hα w hw_cont hw_bd hτ hu hh

theorem gkpd4_probe_separation_and_anchors :
    (∀ M : ℝ, ∃ K_s : ℕ, M < ((K_s + 1 : ℕ) : ℝ) ^ 8 * (1 : ℝ)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) :=
  ⟨(unstructured_vs_graded_dobrushin_separation_4D zero_lt_one zero_le_one
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).1,
   gkpd_su3_su2_anchor_and_candor.2.2⟩

end Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D
