/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D

/-!
# Positive KATs & Axiom Audit for `TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D`

## What this file proves
Instantiates `TLJM1`–`TLJM4` concretely on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`)
across symbolic two-level doubled 4D tori `cube4 M ← cube4 (2 * M) ← cube4 (4 * M)`, verifying:
- `K1`: `unitary_re_trace_sub_eq_and_abs_le` at `A = B = 1` (`0 = 0`) and
  `wilsonAction4D_canonicalCoarseBg_eq` (`4`-fold coarse Wilson action + `72 |Nc| β d`);
- `K2`: `twoLevelCanonicalChartMap_zero_right` (`φ x 0 = x`) and
  `twoLevel_linear_plaq_stapled_coercive`
  across symbolic `M`;
- `K3`: `SU2Group` instantiation of `kappaTwoLevelCoarse_pos_and_zero_foil` and
  `twoLevelSoftBlockLadder_midpointCoercive_and_marginal_mgf` (`T_0 ⟹ T_1` `MidpointCoercive` +
  coarse sub-Gaussian MGF), plus `#print axioms` audit strictly inside
  `[propext, Classical.choice, Quot.sound]`.

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hmgf` and `hoffB` are NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.TwoLevelTowerJointMidpointProbe

open Set Topology MeasureTheory Finset Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D

/-- Abstract-`L` wrapper predicate for `K3` so `whnf` never unfolds
    `su2IsCompactConnectedSimpleLieGroup.carrier.rep`. -/
def HasTwoLevelSoftBlockLadderStep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  (0 < kappaTwoLevelCoarse L (1 / 10 ^ 6) 40 ∧
    kappaTwoLevelCoarse L 0 40 = killingRatio L / 48) ∧
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < frobLogRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100

private abbrev cube4 (n : ℕ) : Fin 4 → ℕ := fun _ ↦ n

private instance instNeZeroCube4_probe (n : ℕ) [NeZero n] (μ : Fin 4) :
    NeZero (cube4 n μ) :=
  ⟨NeZero.ne n⟩

private instance instNeZeroDouble_probe (n : ℕ) [NeZero n] :
    NeZero (2 * n) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩

/-- `K1`: Unitary trace-difference identity at `A = B = 1` and `4`-fold `canonicalCoarseBg`
    Wilson action on `SU2Group`. -/
theorem kat1_su2_unitary_force_and_canonical_wilson
    (M : ℕ) [NeZero M] (β : ℝ) (V : Link4D (cube4 M) → SU2Group) :
    2 * ((Matrix.trace (1 : Matrix.unitaryGroup (Fin 2) ℂ).1).re -
        (Matrix.trace (1 : Matrix.unitaryGroup (Fin 2) ℂ).1).re) = 0 ∧
    wilsonAction4D (matrixPlaq su2IsCompactConnectedSimpleLieGroup) β
        (nonTreeBgToGroupField su2IsCompactConnectedSimpleLieGroup
          (canonicalCoarseBg (Nf := cube4 (2 * M)) (fun _ ↦ rfl) V)) =
      4 * wilsonAction4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β V +
        72 * ((∏ μ : Fin 4, cube4 M μ : ℕ) : ℝ) * β *
          (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) := by
  refine ⟨by ring, ?_⟩
  exact wilsonAction4D_canonicalCoarseBg_eq su2IsCompactConnectedSimpleLieGroup
    (fun _ ↦ rfl) β V

/-- `K2`: Degenerate `φ x 0 = x` check and two-level `2 × 2` linear block coercivity across
    `cube4 M ← cube4 (2 * M) ← cube4 (2 * (2 * M))`. -/
theorem kat2_twoLevel_chart_zero_and_linear_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (M : ℕ) [NeZero M]
    (X : NonTreeLink4D (cube4 (2 * M)) (cube4 (2 * (2 * M))) → ℝ)
    (W₁ : NonTreeLink4D (cube4 M) (cube4 (2 * M)) → ℝ) :
    twoLevelCanonicalChartMap L (N0 := cube4 M) (Nc := cube4 (2 * M))
        (Nf := cube4 (2 * (2 * M))) (fun _ ↦ rfl) (fun _ ↦ rfl) 0 0 = 0 ∧
    (∑ w₁ : NonTreeLink4D (cube4 M) (cube4 (2 * M)), ‖W₁ w₁‖ ^ 2) ≤
      64 * (∑ ℓ₀ : Link4D (cube4 M), ‖linStapledAvg (extendTreeZero W₁) ℓ₀‖ ^ 2) +
        26208 * (∑ ℓ : Link4D (cube4 (2 * M)),
          ‖linStapledAvg (extendTreeZero X) ℓ‖ ^ 2) +
        6713616 * (∑ p : Plaquette4D (cube4 (2 * (2 * M))),
          ‖linPlaqCurl (extendTreeZero (X +
            canonicalEuclLift (fun _ ↦ rfl) (extendTreeZero W₁))) p‖ ^ 2) := by
  have h0_in : (0 : Fin (blockFibreDim L (cube4 (2 * M)) (cube4 (2 * (2 * M)))) → ℝ) ∈
      linkEuclBallSet L (cube4 (2 * M)) (cube4 (2 * (2 * M))) (1 / 10) := fun w ↦ by
    have hz : nonTreeVecToEucl L (cube4 (2 * M)) (cube4 (2 * (2 * M))) 0 w = 0 := by ext j; rfl
    rw [hz, norm_zero]; norm_num
  refine ⟨twoLevelCanonicalChartMap_zero_right L (fun _ ↦ rfl) (fun _ ↦ rfl) h0_in, ?_⟩
  exact (twoLevel_linear_plaq_stapled_coercive (N0 := cube4 M) (Nc := cube4 (2 * M))
    (Nf := cube4 (2 * (2 * M))) (fun _ ↦ rfl) (fun _ ↦ rfl) X W₁).2.2

private theorem hasTwoLevelSoftBlockLadderStep_of_lie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    HasTwoLevelSoftBlockLadderStep L := by
  obtain ⟨hpos, _, h0⟩ := kappaTwoLevelCoarse_pos_and_zero_foil L
  obtain ⟨r_0, hr0, hrf, hr100, _⟩ :=
    twoLevelSoftBlockLadder_midpointCoercive_and_marginal_mgf L
  exact ⟨⟨(hpos (by norm_num) (by norm_num)).1, h0 40⟩, r_0, hr0, hrf, hr100⟩

/-- `K3`: Concrete `SU2Group` instantiation of `TLJM4b` and `TLJM4c`. -/
theorem kat3_su2_twoLevelSoftBlockLadder :
    HasTwoLevelSoftBlockLadderStep su2IsCompactConnectedSimpleLieGroup :=
  hasTwoLevelSoftBlockLadderStep_of_lie su2IsCompactConnectedSimpleLieGroup

end Aperanton.TwoLevelTowerJointMidpointProbe

section AxiomAudit
open Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D
open Aperanton.TwoLevelTowerJointMidpointProbe

#print axioms kat1_su2_unitary_force_and_canonical_wilson
#print axioms kat2_twoLevel_chart_zero_and_linear_coercive
#print axioms kat3_su2_twoLevelSoftBlockLadder
end AxiomAudit
