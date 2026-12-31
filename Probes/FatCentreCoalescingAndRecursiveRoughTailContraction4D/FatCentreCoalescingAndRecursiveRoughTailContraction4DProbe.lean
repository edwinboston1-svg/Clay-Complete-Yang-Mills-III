/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

set_option autoImplicit false

namespace Aperanton.FatCentreCoalescingAndRecursiveRoughTailContractionProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

/-- `K1`: Concrete check of `coreBlockDim` and `coalesceFatDim` on 3 merged inner shells of
    dimensions `3, 4, 5` (`5 + 4 + 3 = 12`) and outer shell preservation (`coalesceFatDim ... 0`).
-/
theorem kat1_coreBlockDim_and_coalesceFatDim :
    coreBlockDim (fun k ↦ k + 2) 1 2 = 12 ∧
    coalesceFatDim (fun k ↦ k + 2) 0 2 1 = 12 ∧
    coalesceFatDim (fun k ↦ k + 2) 0 2 0 = 2 := by
  exact ⟨by decide, by decide, by decide⟩

private def unitClassTower : ClassCondExpectTower Unit where
  Adm := fun _ ↦ True
  E := fun _ f _ ↦ f ()
  globalE := fun f ↦ f ()
  adm_const := fun _ ↦ trivial
  adm_add := by intros; trivial
  adm_mul := by intros; trivial
  adm_E := by intros; trivial
  E_const := by intros; rfl
  globalE_const := by intros; rfl
  E_add := by intros; rfl
  globalE_add := by intros; rfl
  E_smul := by intros; rfl
  globalE_smul := by intros; rfl
  E_mono := by intro _ _ _ _ _ h _; exact h ()
  globalE_mono := by intro _ _ _ _ h; exact h ()
  E_tower := by intros; rfl
  globalE_tower := by intros; rfl

/-- `K2`: Degenerate `p_rough = 0`, `δ_max = 0` check of `closedForm_roughTail_on_class` on
    `unitClassTower` and concrete `SU(2)` `embedFatCoreVec` zero-perturbation check on `4^4`. -/
theorem kat2_closedForm_zero_rough_and_su2_embedFatCore :
    ((∀ k < 2, (1 / 2 : ℝ) ≤ unitClassTower.globalE (fun _ : Unit ↦ (1 : ℝ))) ∧
      (∀ k < 2,
        |unitClassTower.E 4 (fun _ : Unit ↦ (1 : ℝ) - 1) () -
          unitClassTower.globalE (fun _ : Unit ↦ (1 : ℝ) - 1)| ≤ 0)) ∧
    embedFatCoreVec (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
      (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl) 0 0 1 0 = 0 := by
  refine ⟨?_, ?_⟩
  · have h := closedForm_roughTail_on_class unitClassTower 1 2 4 (by omega)
      (χ := fun _ _ ↦ (1 : ℝ)) (δ_max := 0) (p_rough := 0)
      le_rfl le_rfl (by norm_num) (fun _ _ ↦ trivial)
      (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)
      (fun a j haj _ ↦ ⟨if a = j then 1 else 0, by split_ifs <;> norm_num, fun _ ↦ by
        dsimp only [unitClassTower]
        by_cases h1 : a = j
        · subst h1; simp [roughRangeProd]
        · have hlt : a < j := Nat.lt_of_le_of_ne haj h1
          have hmem : a ∈ Finset.Ico a j := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
          have hp0 : roughRangeProd (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ)) a j () = 0 :=
            Finset.prod_eq_zero hmem (by ring)
          rw [hp0]; simp [h1]⟩)
      ()
      (fun a b hab _ ↦ by
        dsimp only [unitClassTower]
        by_cases h1 : a = b
        · subst h1; simp [roughRangeProd]
        · have hlt : a < b := Nat.lt_of_le_of_ne hab h1
          have hmem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
          have hp0 : roughRangeProd (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ)) a b () = 0 :=
            Finset.prod_eq_zero hmem (by ring)
          have hne : b - a ≠ 0 := by omega
          rw [hp0]; simp [zero_pow hne])
    dsimp only at h
    refine ⟨h.1, fun k hk ↦ (h.2 k hk).trans_eq ?_⟩
    have hne : 2 - k ≠ 0 := by omega
    simp [zero_pow hne]
  · unfold embedFatCoreVec
    dsimp only
    let L2 := sunIsCompactConnectedSimpleLieGroup 2 (by decide)
    let D := annulusShellDim4D L2 (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl) 0 0 (0 + 1 + 1)
    let D_fat := coalesceFatDim D 0 1
    have happ0 : (fun i ↦ Fin.append
        (0 : Fin (D_fat (0 + 1)) → ℝ)
        (0 : Fin (flatDim D_fat 0) → ℝ)
        ((coalesceFatEquiv D 0 1).symm
          (annulusChartEquivFlatDim L2 (fun _ ↦ rfl) 0 0 (0 + 1 + 1) i))) = 0 := by
      funext i
      induction (coalesceFatEquiv D 0 1).symm
          (annulusChartEquivFlatDim L2 (fun _ ↦ rfl) 0 0 (0 + 1 + 1) i) using Fin.addCases with
      | left a => rw [Fin.append_left]; rfl
      | right b => rw [Fin.append_right]; rfl
    rw [happ0]
    have h0 := (LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D.embedRegChartVec_laws
      L2 (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
      (concentricBlockAnnulus4D 0 0 (0 + 1 + 1))).2.2.1 0 0
    simpa using h0

#print axioms kat1_coreBlockDim_and_coalesceFatDim
#print axioms kat2_closedForm_zero_rough_and_su2_embedFatCore

end Aperanton.FatCentreCoalescingAndRecursiveRoughTailContractionProbe
