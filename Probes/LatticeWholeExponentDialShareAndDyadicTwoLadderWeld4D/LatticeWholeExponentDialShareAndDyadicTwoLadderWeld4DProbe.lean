/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

/-!
# Consumer Probe for `LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D`

Instantiates `LWED1`--`LWED3` on 4D `SU2Group`, checking the `1 / 16` quarter-angle Symanzik share,
the whole-exponent regional dial derivative on `cube4 4 -> cube4 2`, the odd-side zero-rung
obstruction at `N = 13`, and the two-ladder `blockAlong` swap-defect bound, and prints the kernel
axioms of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.GradedBridgeReduction4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

namespace Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeldProbe

noncomputable section

private instance linkHaar4D_isProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : IsProbabilityMeasure (linkHaar4D G N) :=
  linkHaar4D_isProbabilityMeasure G N

/-- Concrete check of `sixteen_subSquares_quarterAngle_symanzik_share` and
    `odd_side_no_positive_rung_ladder` at `N = 13` (`k = 6`). -/
theorem probe_sixteen_share_and_odd_thirteen (r M : ℕ) :
    (16 : ℝ) * ((1 / 16 : ℝ) * 5) = 5 ∧
    |(1 - Real.cos ((1 : ℝ) / 4)) - (1 / 16 : ℝ) * (1 - Real.cos 1)| ≤ 1 / 384 ∧
    13 ≠ 2 ^ (r + 1) * M ∧
    scaleBox4D (r + 1) (boxHalf4D M) 0 ≠ 13 := by
  have hs := sixteen_subSquares_quarterAngle_symanzik_share 5 1
  have ho := odd_side_no_positive_rung_ladder 6 r M
  have h1 : (1 : ℝ) ^ 4 / 384 = 1 / 384 := by norm_num
  rw [h1] at hs
  exact ⟨hs.1, hs.2.1, ho.1, ho.2⟩

/-- Concrete `SU(2)` check of `wholeDialledOneRungWeight_pos` and
    `hasDerivAt_log_wholeDialledOneRungWeight_zero` at constant dial observable `1`. -/
theorem probe_su2_wholeDialled_deriv_const (V : Link4D (cube4 2) → SU2Group) :
    let L := su2IsCompactConnectedSimpleLieGroup
    0 < wholeDialledOneRungWeight (Nf := cube4 4) (Nc := cube4 2)
      L.carrier.wilsonPlaq 1 2 (fun _ _ ↦ (1 : ℝ)) 0 V ∧
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (wholeDialledOneRungWeight (Nf := cube4 4) (Nc := cube4 2)
        L.carrier.wilsonPlaq 1 2 (fun _ _ ↦ (1 : ℝ)) τ V))
      (softFibreMean SU2Group L.carrier.wilsonPlaq 2
        (fun U : Link4D (cube4 4) → SU2Group ↦
          stapledBlockKer SU2Group (Nf := cube4 4) (Nc := cube4 2)
            L.carrier.wilsonPlaq 1 U V)
        (fun _ ↦ (1 : ℝ))) 0 := by
  intro L
  exact ⟨wholeDialledOneRungWeight_pos L.carrier.continuous_wilsonPlaq 1 2 V continuous_const 0,
    hasDerivAt_log_wholeDialledOneRungWeight_zero L.carrier.continuous_wilsonPlaq 1 2 V
      continuous_const⟩

/-- Concrete `SU(2)` degenerate two-ladder check (`r = 0`, `[]` vs `[0]` at `b = β' = 0`), where
    `stapledBlockKer ... 0 = 1` and `wilsonBoltzmann4D ... 0 = 1` give exact zero defect difference
    through `twoLadder_swapDefect4D_diff_le_of_baseLogRatio`. -/
theorem probe_su2_twoLadder_zero_coupling :
    let L := su2IsCompactConnectedSimpleLieGroup
    |swapDefect4D SU2Group L.carrier.wilsonPlaq 0 (2 * (2 ^ 0 * 1)) -
      swapDefect4D SU2Group L.carrier.wilsonPlaq 0 (2 ^ 0 * 1)| ≤ 3 * 0 := by
  intro L
  have hker0 : ∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (V : Link4D Nc → SU2Group),
      stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq 0 U V = 1 :=
    fun U V ↦ stapledBlockKer_zero SU2Group L.carrier.wilsonPlaq U V
  have hP_h : ∀ V : Link4D (boxHalf4D 1) → SU2Group,
      (blockAlong SU2Group L.carrier.continuous_wilsonPlaq []
        (wilsonTheory SU2Group L.carrier.continuous_wilsonPlaq 0) 1).half V = 1 :=
    fun V ↦ wilsonBoltzmann4D_beta_zero L.carrier.wilsonPlaq V
  have hP_f : ∀ V : Link4D (boxFull4D 1) → SU2Group,
      (blockAlong SU2Group L.carrier.continuous_wilsonPlaq []
        (wilsonTheory SU2Group L.carrier.continuous_wilsonPlaq 0) 1).full V = 1 :=
    fun V ↦ wilsonBoltzmann4D_beta_zero L.carrier.wilsonPlaq V
  have hQ_h : ∀ V : Link4D (boxHalf4D 1) → SU2Group,
      (blockAlong SU2Group L.carrier.continuous_wilsonPlaq [0]
        (wilsonTheory SU2Group L.carrier.continuous_wilsonPlaq 0) 1).half V = 1 := by
    intro V
    change ∫ U : Link4D (boxHalf4D (2 * 1)) → SU2Group,
      stapledBlockKer SU2Group L.carrier.wilsonPlaq 0 U V *
        wilsonBoltzmann4D L.carrier.wilsonPlaq 0 U
      ∂(linkHaar4D SU2Group (boxHalf4D (2 * 1))) = 1
    simp [hker0, wilsonBoltzmann4D_beta_zero]
  have hQ_f : ∀ V : Link4D (boxFull4D 1) → SU2Group,
      (blockAlong SU2Group L.carrier.continuous_wilsonPlaq [0]
        (wilsonTheory SU2Group L.carrier.continuous_wilsonPlaq 0) 1).full V = 1 := by
    intro V
    change ∫ U : Link4D (boxFull4D (2 * 1)) → SU2Group,
      stapledBlockKer SU2Group L.carrier.wilsonPlaq 0 U V *
        wilsonBoltzmann4D L.carrier.wilsonPlaq 0 U
      ∂(linkHaar4D SU2Group (boxFull4D (2 * 1))) = 1
    simp [hker0, wilsonBoltzmann4D_beta_zero]
  exact twoLadder_swapDefect4D_diff_le_of_baseLogRatio SU2Group
    L.carrier.continuous_wilsonPlaq (M₀ := 1) 0 [] [0] rfl rfl le_rfl le_rfl
    (r_h := fun _ ↦ 0) (r_f := fun _ ↦ 0) continuous_const continuous_const 0
    (fun V ↦ by rw [hQ_h V, hP_h V]; simp)
    (fun V ↦ by rw [hQ_f V, hP_f V]; simp)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

end

end Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeldProbe

#print axioms Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeldProbe.probe_sixteen_share_and_odd_thirteen
#print axioms Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeldProbe.probe_su2_wholeDialled_deriv_const
#print axioms Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeldProbe.probe_su2_twoLadder_zero_coupling
