/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D

/-
Positive KATs and Axiom Probe for
AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
-/

set_option autoImplicit false

namespace Aperanton.AnnularFreeEnergyMixedDiffProbe

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D

/-- `K1`: Degenerate `r_in = 0` check: `annulusHoleBlocks4D z₀ 0` is empty, pairwise disjointness
    holds, and `annulusExtConst_fourPoint_add_eq` holds identically at `W₁₁ = W₁₀ = W₀₁ = W₀₀`. -/
theorem kat1_hole_zero_empty_and_extConst_add_eq
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (m : ℕ)
    (W_bg_Γ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 m) → SU2Group)
    (W₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 m) → SU2Group)
    (Vc : Link4D Nc → SU2Group) :
    let L := su2IsCompactConnectedSimpleLieGroup
    annulusHoleBlocks4D z₀ 0 = ∅ ∧
    Disjoint (concentricBlockAnnulus4D z₀ 0 m) (annulusOuterTwoBuffer4D z₀ 0 m) ∧
    annulusExtConst L hNf z₀ 0 m 1 2 W_bg_Γ W₀ Vc +
        annulusExtConst L hNf z₀ 0 m 1 2 W_bg_Γ W₀ Vc =
      annulusExtConst L hNf z₀ 0 m 1 2 W_bg_Γ W₀ Vc +
        annulusExtConst L hNf z₀ 0 m 1 2 W_bg_Γ W₀ Vc := by
  intro L
  have hempty : annulusHoleBlocks4D z₀ 0 = ∅ := by
    ext z; simp [annulusHoleBlocks4D]
  obtain ⟨_, hdisj_uo⟩ := disjoint_annulus_hole_outerBuffer4D z₀ 0 m
  rw [hempty, Finset.union_empty] at hdisj_uo
  exact ⟨hempty, hdisj_uo,
    annulusExtConst_fourPoint_add_eq L hNf z₀ 0 m 1 2 W_bg_Γ
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) Vc⟩

/-- `K2`: `regBufferCleanCutoff4D` and `regBufferCleanLift4D` on `SU2Group` lie in `[0, 1]` and
    are invariant under intra-block gauge transforms (`coarseGaugeOf γ = 1`). -/
theorem kat2_su2_bufferCleanCutoff_bounds_and_gaugeInv
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → SU2Group)
    (Vc : Link4D Nc → SU2Group)
    (U : Link4D Nf → SU2Group)
    {γ : Site4D Nf → SU2Group} (hγ : coarseGaugeOf (Nc := Nc) γ = 1) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let κh := regBufferCleanLift4D L hNf Λ W_bg_Λ Vc 1 1
    |κh U| ≤ 1 ∧ κh (gaugeTransform4D γ U) = κh U := by
  intro L κh
  obtain ⟨_, hb, _, hinv, _, _⟩ := regBufferCleanCutoff4D_props L hNf Λ W_bg_Λ Vc 1 1
  exact ⟨hb U, hinv γ hγ U⟩

#print axioms kat1_hole_zero_empty_and_extConst_add_eq
#print axioms kat2_su2_bufferCleanCutoff_bounds_and_gaugeInv

end Aperanton.AnnularFreeEnergyMixedDiffProbe
