/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

/-!
# Positive KATs & Axiom Audit for `ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D`

## What this file proves
1. `K1` (`kat1_singleton_pocket_and_empty_bad_separatingShell`): verifies the `k = 1` (`0`-step
   walk) lattice-animal bound `(stepConnectedPocketsOfSize {0} 7 1).card ≤ 1` on
   `Nc = fun _ ↦ 4`
   and the `B_0 = ∅` separating clean buffer-shell cut-set theorem across `[7, 14]` on
   `Nc = fun _ ↦ 32`.
2. `K2` (`kat2_su2_spanningBadPocket_volume_free_tail`): instantiates `CBPS3b`
   (`iterTowerExpect4D_hasSpanningBadPocket_le`) on `SU2Group` across all even-side coarse boxes
   `Nc μ = 2 * n' μ` and all radii `7 ≤ R`.
3. `K3` (`kat3_ballCondExpect_cleanUniv_exact_centering`): verifies `CBPS4b`
   (`ballCondExpect_centered_diff_le_of_cleanEvent`) at `G_clean = Set.univ`, `ε_clean = 0` on
   `cube4 2`, recovering exact equality `ballCondExpect = ymExpect4D`.
4. `#print axioms` audit strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Aperanton.ConnectedBadPocketPolymerSumProbe

open Set Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

/-- `K1`: Degenerate `k = 1` (`0`-step walk) pocket bound and `B_0 = ∅` separating clean shell
    across `[7, 14]`. -/
theorem kat1_singleton_pocket_and_empty_bad_separatingShell :
    (stepConnectedPocketsOfSize ({0} : Finset (Site4D (fun _ ↦ 4))) 7 1).card ≤ 1 ∧
    (∀ w ∈ separatingCleanBufferShell4D (0 : Site4D (fun _ ↦ 32)) 7 ∅,
      7 < siteInfDist (0 : Site4D (fun _ ↦ 32)) w ∧
      siteInfDist (0 : Site4D (fun _ ↦ 32)) w ≤ 14) ∧
    (∀ (γ : List (Site4D (fun _ ↦ 32))) (hne : γ ≠ []),
      IsStepWalk4D 1 γ →
      siteInfDist (0 : Site4D (fun _ ↦ 32)) (γ.head hne) ≤ 7 →
      14 ≤ siteInfDist (0 : Site4D (fun _ ↦ 32)) (γ.getLast hne) →
      ∃ w ∈ γ, w ∈ separatingCleanBufferShell4D (0 : Site4D (fun _ ↦ 32)) 7 ∅) := by
  have h1 := (card_stepConnectedPocketsOfSize_le
    ({0} : Finset (Site4D (fun _ ↦ 4))) 7 (k := 1) le_rfl).1
  simp only [Finset.card_singleton, Nat.sub_self, Nat.mul_zero, pow_zero, mul_one] at h1
  have hno_empty : ¬ HasSpanningBadPocket4D (0 : Site4D (fun _ ↦ 32)) 7 ∅ := by
    rintro ⟨P, hP_sub, _, ⟨b₁, hb₁, _⟩, _⟩
    exact Finset.notMem_empty b₁ (hP_sub hb₁)
  obtain ⟨hsh, hcut⟩ := separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket
    (0 : Site4D (fun _ ↦ 32)) (R := 7) le_rfl ∅ hno_empty
  exact ⟨h1, fun w hw ↦ ⟨(hsh w hw).2.2.1, (hsh w hw).2.2.2⟩, hcut⟩

open Classical in
/-- Abstract-`L` wrapper predicate for `CBPS3b` across all even-side coarse boxes and `7 ≤ R`. -/
def HasVolumeFreeSpanningBadPocketTail
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
    ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
      (∀ μ, Nc μ = 2 * n' μ) →
      ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        (((15 ^ 8 : ℕ) : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ≤ 1 / 2 →
      ∀ (z₀ : Site4D Nc) {R : ℕ}, 7 ≤ R →
        iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ (1 : ℝ) * β₀) β₀ Nc 1
            (({ tr | HasSpanningBadPocket4D z₀ R
              (Finset.univ.filter fun z ↦
                tr ∈ cellBadStepEvent L (Nf := scaleBox4D 1 Nc)
                  (fun _ ↦ rfl) (1 / 1024) 1 z) } :
              Set (ScaleTower4D G Nc 1)).indicator fun _ ↦ (1 : ℝ)) ≤
          2 * (((2 * (R + 4) + 1) ^ 4 : ℕ) : ℝ) *
            (((15 ^ 8 : ℕ) : ℝ) *
              (C_bad * Real.exp (-c_bad * β₀))) ^ ((R - 7) / 7 + 1)

private theorem hasVolumeFreeSpanningBadPocketTail_of_lie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    HasVolumeFreeSpanningBadPocketTail L := by
  obtain ⟨C_bad, c_bad, hCb, hcb, hbd⟩ :=
    iterTowerExpect4D_hasSpanningBadPocket_le L
      (a_ker := 1) (δ_f := 1 / 1024) (δ_w := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C_bad, c_bad, hCb, hcb, fun Nc _ n' hn' {β₀} hβ1 hq z₀ {R} hR ↦
    (hbd Nc n' hn' hβ1 hq z₀ hR).2⟩

/-- `K2`: Concrete `SU2Group` instantiation of `CBPS3b`. -/
theorem kat2_su2_spanningBadPocket_volume_free_tail :
    HasVolumeFreeSpanningBadPocketTail su2IsCompactConnectedSimpleLieGroup :=
  hasVolumeFreeSpanningBadPocketTail_of_lie su2IsCompactConnectedSimpleLieGroup

/-- `K3`: Degenerate `G_clean = Set.univ`, `ε_clean = 0` exact centering recovery for `CBPS4b`. -/
theorem kat3_ballCondExpect_cleanUniv_exact_centering
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β c₀ : ℝ)
    (W : Link4D (cube4 2) → G) :
    ballCondExpect G s β 2 1 0 (fun _ ↦ c₀) W =
      ymExpect4D G s β (cube4 2) (fun _ ↦ c₀) := by
  have hconst : ∀ W' : Link4D (cube4 2) → G,
      ballCondExpect G s β 2 1 0 (fun _ ↦ c₀) W' = c₀ := fun W' ↦ by
    unfold ballCondExpect ballCondPartition
    simp_rw [mul_comm _ c₀, MeasureTheory.integral_const_mul]
    have hZ : ballCondPartition G s β 2 1 0 W' ≠ 0 :=
      (ballCondPartition_pos G hs β 2 1 0 W').ne'
    exact mul_div_cancel_right₀ c₀ hZ
  have hbd := ballCondExpect_centered_diff_le_of_cleanEvent G hs β
    (M := 2) (ρ := 1) 0 continuous_const
    (B_Φ := |c₀|) (fun _ ↦ le_rfl)
    (G_clean := Set.univ) MeasurableSet.univ
    (c_ρ := c₀) (ε_clean := 0)
    (fun W' _ ↦ by rw [hconst W', sub_self, abs_zero])
    (Set.mem_univ W)
  simp only [Set.compl_univ, Set.indicator_empty, two_mul, add_zero, zero_add] at hbd
  have hzero_ym : ymExpect4D G s β (cube4 2) (fun _ ↦ (0 : ℝ)) = 0 :=
    Aperanton.Peristrophe.ymExpect4D_const (G := G) (N := cube4 2) hs β 0
  rw [hzero_ym, mul_zero] at hbd
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbd)

end Aperanton.ConnectedBadPocketPolymerSumProbe

section AxiomAudit
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.ConnectedBadPocketPolymerSumProbe

#print axioms kat1_singleton_pocket_and_empty_bad_separatingShell
#print axioms kat2_su2_spanningBadPocket_volume_free_tail
#print axioms kat3_ballCondExpect_cleanUniv_exact_centering
end AxiomAudit
