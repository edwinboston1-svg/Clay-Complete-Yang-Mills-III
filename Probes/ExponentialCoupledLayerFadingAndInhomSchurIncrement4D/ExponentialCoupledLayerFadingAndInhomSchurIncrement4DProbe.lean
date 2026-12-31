/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

set_option autoImplicit false

namespace Aperanton.ExponentialCoupledLayerFadingProbe

open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

private instance neZero_two_probe (μ : Fin 4) :
    NeZero ((fun _ : Fin 4 ↦ 2) μ) :=
  ⟨Nat.succ_ne_zero 1⟩

private instance neZero_scale_two_probe (J : ℕ) (μ : Fin 4) :
    NeZero (scaleBox4D J (fun _ : Fin 4 ↦ 2) μ) := by
  induction J with
  | zero => exact ⟨Nat.succ_ne_zero 1⟩
  | succ J ih =>
      exact ⟨Nat.mul_ne_zero (Nat.succ_ne_zero 1)
        (@NeZero.ne ℕ _ (scaleBox4D J (fun _ ↦ 2) μ) ih)⟩

/-- `K1`: Stiff-regime macro-block step positivity (`R_ratio = 20`, `γ = 3 / 10`) and
    `flatLayerProj`/`flatLayerSet` round-trip check. -/
theorem kat1_expLayerMacroStep_stiff_pos_and_layer_roundtrip :
    0 < expLayerMacroStep 20 (3 / 10) ∧
    flatLayerProj (fun _ ↦ 1) 1 1
      (flatLayerSet (fun _ ↦ 1) 1 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (7 : ℝ))) 0 = 7 := by
  refine ⟨expLayerMacroStep_pos 20 (3 / 10), ?_⟩
  unfold flatLayerProj flatLayerSet
  simp [flatHead]

/-- `K2`: Dial concavity and exact zero multiscale increment on every pure coarse gauge gradient
    `latticeGrad4D g` across arbitrary dyadic height `J : ℕ` on `(2, 2, 2, 2)`. -/
theorem kat2_inhomBlockSchurForm4D_concave_and_grad_zero_increment
    (J : ℕ) (w dw : Plaquette4D (scaleBox4D J (fun _ : Fin 4 ↦ 2)) → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hwdw : ∀ p, 0 ≤ w p + dw p)
    (g : Site4D (fun _ : Fin 4 ↦ 2) → ℝ) :
    let Nc : Fin 4 → ℕ := fun _ ↦ 2
    let aSeq : ℕ → ℝ := fun _ ↦ 1
    (1 / 2 : ℝ) * inhomBlockSchurForm4D ℝ aSeq Nc J w (latticeGrad4D g) +
        (1 / 2 : ℝ) * inhomBlockSchurForm4D ℝ aSeq Nc J (fun p ↦ w p + dw p) (latticeGrad4D g) ≤
      inhomBlockSchurForm4D ℝ aSeq Nc J
        (fun p ↦ (1 / 2 : ℝ) * w p + (1 / 2 : ℝ) * (w p + dw p)) (latticeGrad4D g) ∧
    inhomBlockSchurForm4D ℝ aSeq Nc J (fun p ↦ w p + dw p) (latticeGrad4D g) -
        inhomBlockSchurForm4D ℝ aSeq Nc J w (latticeGrad4D g) = 0 := by
  have ha : ∀ k : ℕ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hc := inhomBlockSchurForm4D_concave ℝ ha (fun _ ↦ 2) J hw hwdw
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (latticeGrad4D g)
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1m] at hc
  refine ⟨hc, ?_⟩
  obtain ⟨_, _, _, hgrad_w⟩ :=
    inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv (E := ℝ) ha (fun _ ↦ 2) J hw
  obtain ⟨_, _, _, hgrad_wdw⟩ :=
    inhomBlockSchurForm4D_nonneg_homog_and_gauge_inv (E := ℝ) ha (fun _ ↦ 2) J hwdw
  rw [hgrad_wdw g, hgrad_w g, sub_self]

/-- `K3`: Base `J = 0` check of `inhomBlockSchurForm4D_increment_of_localCurl_le` on `(2, 2, 2, 2)`
    for arbitrary signed `dw` (`w ≥ 0`, `w + dw ≥ 0`) and locally curl-bounded `Y`. -/
theorem kat3_inhomBlockSchurForm4D_base_localCurl_increment
    (w dw : Plaquette4D (scaleBox4D 0 (fun _ : Fin 4 ↦ 2)) → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hwdw : ∀ p, 0 ≤ w p + dw p)
    (Y : Link4D (fun _ : Fin 4 ↦ 2) → ℝ) (M_loc : ℝ)
    (hcurl : ∀ p : Plaquette4D (scaleBox4D 0 (fun _ : Fin 4 ↦ 2)), dw p ≠ 0 →
      ‖linPlaqCurl Y p‖ ^ 2 ≤ M_loc) :
    |inhomBlockSchurForm4D ℝ (fun _ ↦ 1) (fun _ ↦ 2) 0 (fun p ↦ w p + dw p) Y -
        inhomBlockSchurForm4D ℝ (fun _ ↦ 1) (fun _ ↦ 2) 0 w Y| ≤
      (∑ p : Plaquette4D (scaleBox4D 0 (fun _ : Fin 4 ↦ 2)), |dw p|) * M_loc := by
  have ha : ∀ k : ℕ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have h := inhomBlockSchurForm4D_increment_of_localCurl_le ℝ ha (fun _ ↦ 2) 0 hw hwdw
    (Y := Y) (M_loc := M_loc)
    (fun ε hε ↦ ⟨PUnit.unit, by
      dsimp only [inhomBlockSchurForm4D, descendBlockSchurForm4D,
        trajTopField4D, trajCouplerCost4D]
      linarith, fun p hp ↦ by simpa [trajTopField4D] using hcurl p hp⟩)
    (fun ε hε ↦ ⟨PUnit.unit, by
      dsimp only [inhomBlockSchurForm4D, descendBlockSchurForm4D,
        trajTopField4D, trajCouplerCost4D]
      linarith, fun p hp ↦ by simpa [trajTopField4D] using hcurl p hp⟩)
  simpa using h

#print axioms kat1_expLayerMacroStep_stiff_pos_and_layer_roundtrip
#print axioms kat2_inhomBlockSchurForm4D_concave_and_grad_zero_increment
#print axioms kat3_inhomBlockSchurForm4D_base_localCurl_increment

end Aperanton.ExponentialCoupledLayerFadingProbe
