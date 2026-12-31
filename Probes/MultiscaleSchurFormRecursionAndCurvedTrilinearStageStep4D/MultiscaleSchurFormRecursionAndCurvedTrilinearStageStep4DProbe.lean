/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-!
# Positive KATs & Axiom Audit for `MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D`

## What this file proves
1. `K1` (`kat1_iterBlockSchurForm4D_three_levels_zero_on_grad`): verifies across `J = 3` dyadic
   doublings (`2^4 → 4^4 → 8^4 → 16^4`) at constant sharpness `aSeq = fun _ ↦ 1` that
   `iterBlockSchurForm4D ℝ (fun _ ↦ 1) 3 (fun _ ↦ 2) (latticeGrad4D g) = 0` for every coarse
   site potential `g`, with additive upper constant `iterSchurUpperConst (fun _ ↦ 1) 3 = 769`.
2. `K2` (`kat2_two_sided_curl_and_zero_loss_additive_bed`): verifies `MSFC1c` (`0 < min (1 / 18444)
   (1 / 72)` two-sided curl equivalence on `(2,2,2,2) ← (4,4,4,4) ← (8,8,8,8)`) and `MSFC3a` on
   the zero-error bed (`C_env = C_mean = C_lam = C_cross = 0`, `lam = 0`), recovering zero
   stiffness loss `κ_j - 0 = κ_j`.
3. `K3` (`kat3_su2_trilinear_chart_lift_squareMismatch`): instantiates `MSFC4` on `SU2Group` (via
   abstract-`L` wrapper so `whnf` never unfolds `SU2Group`) across every dyadic box triple
   `N0 ← 2 * N0 ← 4 * N0`.
4. `#print axioms` audit strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Aperanton.MultiscaleSchurFormRecursionProbe

open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-- `K1`: Across `J = 3` doublings at constant sharpness `a = 1`, `iterBlockSchurForm4D` vanishes
    identically on every coarse gauge gradient with additive upper constant `1 + 3 * 256 = 769`.
-/
theorem kat1_iterBlockSchurForm4D_three_levels_zero_on_grad :
    iterSchurUpperConst (fun _ ↦ (1 : ℝ)) 3 = 769 ∧
    ∀ g : Site4D (fun _ ↦ 2) → ℝ,
      iterBlockSchurForm4D ℝ (fun _ ↦ (1 : ℝ)) 3 (fun _ ↦ 2) (latticeGrad4D g) = 0 := by
  refine ⟨by simp [iterSchurUpperConst]; norm_num, fun g ↦ ?_⟩
  exact (iterBlockSchurForm4D_nonneg_gauge_inv_and_upper_le
    (E := ℝ) (aSeq := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) 3 (fun _ ↦ 2)).2.2.2.2.1 g

/-- `K2`: Two-sided coarse-curl equivalence on `2^4 ← 4^4 ← 8^4` at `a_0 = 1`, and zero-loss
    recovery (`C_lad = 0`) of `MSFC3a` on a quadratic two-variable bed. -/
theorem kat2_two_sided_curl_and_zero_loss_additive_bed :
    (∀ Y : Link4D (fun _ ↦ 4) → ℝ,
      (1 / 18444 : ℝ) * (∑ P : Plaquette4D (fun _ ↦ 4), ‖linPlaqCurl Y P‖ ^ 2) ≤
        blockSchurStepForm4D (Nc := fun _ ↦ 4) (Nf := fun _ ↦ 8) (fun _ ↦ rfl) 1
          (fun A ↦ ∑ p : Plaquette4D (fun _ ↦ 8), ‖linPlaqCurl A p‖ ^ 2) Y ∧
      blockSchurStepForm4D (Nc := fun _ ↦ 4) (Nf := fun _ ↦ 8) (fun _ ↦ rfl) 1
          (fun A ↦ ∑ p : Plaquette4D (fun _ ↦ 8), ‖linPlaqCurl A p‖ ^ 2) Y ≤
        257 * (∑ P : Plaquette4D (fun _ ↦ 4), ‖linPlaqCurl Y P‖ ^ 2)) ∧
    boxMarginalNegLog 1 (-1) 1 (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ (x 0) ^ 2 + y ^ 2) 0 +
        ((2 : ℝ) / 8) * 4 ≤
      (boxMarginalNegLog 1 (-1) 1 (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ (x 0) ^ 2 + y ^ 2) 1 +
        boxMarginalNegLog 1 (-1) 1
          (fun (x : Fin 1 → ℝ) (y : ℝ) ↦ (x 0) ^ 2 + y ^ 2) (-1)) / 2 := by
  refine ⟨fun Y ↦ ?_, ?_⟩
  · obtain ⟨_, hlo, hhi⟩ := blockSchurStepForm4D_base_two_sided_curl
      (E := ℝ) (N0 := fun _ ↦ 2) (Nc := fun _ ↦ 4) (Nf := fun _ ↦ 8)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (a_0 := 1) zero_lt_one Y
    have hmin : min (1 / 18444 : ℝ) (1 / 72) = 1 / 18444 := by norm_num
    have hmax : (1 + 256 * (1 : ℝ)) = 257 := by norm_num
    rw [hmin] at hlo
    rw [hmax] at hhi
    exact ⟨hlo, hhi⟩
  · let Φ : (Fin 1 → ℝ) → ℝ → ℝ := fun x y ↦ (x 0) ^ 2 + y ^ 2
    have hcont : ∀ y : ℝ, Continuous fun x : Fin 1 → ℝ ↦ Φ x y :=
      fun _ ↦ ((continuous_apply 0).pow 2).add continuous_const
    have hstep := covariantTrilinearShiftDensity_midpoint_on_average_additive_loss
      (a := -1) (b := 1) (by norm_num) 1 (Φ := Φ) (y := 1) (y' := -1) (ym := 0)
      (hcont 1) (hcont (-1)) (hcont 0)
      (lam := fun _ ↦ 0) continuous_const
      (q_fib := fun dx ↦ (dx 0) ^ 2) (fun dx ↦ sq_nonneg (dx 0))
      (κ_j := 2) (Q_dy := 4) (C_env := 0) (C_mean := 0) (C_lam := 0) (C_cross := 0)
      (by norm_num) (by norm_num) le_rfl le_rfl
      (fun x x' _ _ ↦ by dsimp only [Φ]; linarith)
      (fun x x' _ _ ↦ by dsimp only [Φ]; norm_num)
      (fun _ _ _ _ ↦ by norm_num)
      (fun x _ ↦ by dsimp only [Φ]; norm_num)
      (by
        dsimp only [boxProbExpect]
        simp only [zero_mul]
        have hz : boxIterIntegral 1 (-1) 1 (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) = 0 := by
          have h := boxIterIntegral_const_mul_left 1 (-1) 1 0
            (continuous_const : Continuous fun _ : Fin 1 → ℝ ↦ (1 : ℝ))
          simpa using h
        rw [hz, zero_div]
        norm_num)
    dsimp only at hstep
    rw [Real.sqrt_zero] at hstep
    linarith

/-- Abstract-`L` wrapper predicate for `MSFC4` on `SU2Group` across all `N0 ← 2 N0 ← 4 N0`. -/
def HasTrilinearChartSquareMismatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∀ (N0 Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (N0 μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (_hNc : ∀ μ : Fin 4, Nc μ = 2 * N0 μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ),
    let E_L := EuclideanSpace ℝ (Fin (blockFibreLieDim L))
    (∀ Y : Link4D Nc → E_L,
      (∑ p : Plaquette4D Nf,
          ‖linPlaqCurl (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) p‖ ^ 2) ≤
        ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 ∧
      (∑ ℓ : Link4D Nc,
          ‖linStapledAvg (Nc := Nc)
              (extendTreeZero (trilinearNonTreeChartLift L hNf Y)) ℓ - Y ℓ‖ ^ 2) ≤
        256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ∧
    (∀ g : Site4D Nc → E_L,
      (∀ p : Plaquette4D Nf,
        linPlaqCurl
          (extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))) p = 0) ∧
      (∀ ℓ : Link4D Nc,
        linStapledAvg (Nc := Nc)
          (extendTreeZero (trilinearNonTreeChartLift L hNf (latticeGrad4D g))) ℓ =
          latticeGrad4D g ℓ)) ∧
    (∀ W₁ : NonTreeLink4D N0 Nc → E_L,
      let Y := extendTreeZero W₁
      let S_P1 := ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2
      let S_W1 := ∑ ℓ₀ : Link4D N0, ‖linStapledAvg (Nc := N0) Y ℓ₀‖ ^ 2
      (∑ e : Link4D Nf, ‖trilinearHalfLinkLift4D hNf Y e‖ ^ 2) ≤
        1456 * S_P1 + 256 * S_W1 ∧
      (∑ w : NonTreeLink4D Nc Nf, ‖trilinearNonTreeChartLift L hNf Y w‖ ^ 2) ≤
        79724 * S_P1 + 8192 * S_W1)

private theorem hasTrilinearChartSquareMismatch_of_lie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    HasTrilinearChartSquareMismatch L :=
  fun _ _ _ _ _ _ hNc hNf ↦
    wilsonChart_trilinearLift_squareMismatch_bounds L hNc hNf

/-- `K3`: Concrete `SU2Group` instantiation of `MSFC4` across all `N0 ← 2 N0 ← 4 N0`. -/
theorem kat3_su2_trilinear_chart_lift_squareMismatch :
    HasTrilinearChartSquareMismatch su2IsCompactConnectedSimpleLieGroup :=
  hasTrilinearChartSquareMismatch_of_lie su2IsCompactConnectedSimpleLieGroup

end Aperanton.MultiscaleSchurFormRecursionProbe

section AxiomAudit
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.MultiscaleSchurFormRecursionProbe

#print axioms kat1_iterBlockSchurForm4D_three_levels_zero_on_grad
#print axioms kat2_two_sided_curl_and_zero_loss_additive_bed
#print axioms kat3_su2_trilinear_chart_lift_squareMismatch
end AxiomAudit
