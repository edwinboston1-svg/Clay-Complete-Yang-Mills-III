/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D

/-!
# The second difference along any move with the sharp constant of the variance

## What it binds

The Gibbs mean `Measure.gibbs` and the Gibbs variance `gibbsVar` of a weight on a finite
product; the ladder's partition `iterTrajPartition`, its effective weight
`iterStapledBoltzmann4D`, its mean `iterTrajExpect`, its variance `trajVar`, its first
difference `trajFirstDiff` and its composite transported move `ladderMove` (roots 1026, 1027);
Wilson's expectation `ymExpect4D`, the fibre mean and variance `softFibreMean`, `softFibreVar`,
the stapled kernel and the first difference `transFirstDiff` of one rung (root 1025).

## What it proves

* `SVC1` (`neg_log_gibbs_exp_neg_le_gibbs_sub_sharp`). THE CUMULANT WITH THE SHARP CONSTANT: for
  a measurable `D` with `|D| ≤ δ`, `0 ≤ δ ≤ 1 / 2`, under any Gibbs weight,
  `-log E[exp (-D)] ≤ E[D] - (1 / 2 - δ) Var(D)`.
* `SVC2` (`neg_log_integral_sub_le_gibbs_sub_sharp_of_measurePreserving`,
  `neg_log_integral_secondDifference_le_gibbs_sub_sharp_of_measurePreserving`). ONE MOVE AND TWO
  MOVES of a finite product, with the sharp constant.
* `SVC3` (`neg_log_iterTrajPartition_secondDifference_le_mean_sub_sharp_var`,
  `neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_var_of_ladderMove`). THE
  LADDER AT EVERY DEPTH: along any two measure-preserving moves of the trajectory whose first
  differences are at most `δ`, the second difference of `-log` of the ladder's partition is at
  most the two trajectory means minus `(1 / 2 - δ)` times the two trajectory variances; the
  same for the effective weight of the coarsest field with the whole ladder co-moving.
* `SVC4` (`stapled_integratedSlice_secondDifference_le_mean_sub_sharp_var_of_transMove`). ONE
  RUNG: the second difference of the integrated slice along a coarse field, the fine field
  moved by the transported move, is at most the fibre means of the two first differences minus
  `(1 / 2 - δ)` times their fibre variances.

## How it meets the other roots

Roots 1025 to 1027 keep the variance with the constant `1 / 5`, at first differences up to `1`.
For a turn of size `ε` the first differences are `±ε J₁ + ε² J₂ / 2` to the second order, so
those inequalities read `ε² (E[J₂] - (2 / 5) Var[J₁])`: two fifths of the variance of root 995's
exact value `E[J₂] - Var[J₁]`. Here the constant is `1 / 2 - δ` with `δ` the size of the first
differences, so the inequality reads `ε² (E[J₂] - (1 - 2 δ) Var[J₁])` and tends to root 995's
value as the turn tends to the unit, with no derivative taken. The reading of 2026-12-10 weighs
the variance of the first-order term against the mean of the second-order term of the same
plaquettes; that weighing needs the whole variance, which this module keeps. The count read
from root 961 stays seven.

## Its strength

No statement takes a named hypothesis; each takes the bound `δ ≤ 1 / 2` of the first
differences, which holds for turns close to the unit.

## The domain of the theorems

`SVC1`, `SVC2`: every finite index set, every probability measure, every weight between two
positive bounds. `SVC3`: every compact second countable Hausdorff group, every continuous
plaquette function, every sharpness sequence, every coupling, every coarsest box, every depth.
`SVC4`: the character of a continuous unitary representation on every doubled torus.
-/

set_option autoImplicit false

namespace Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D

noncomputable section

/-! ## Section 0. The exponential to the second order with a cubic remainder -/

/-- For `|x| ≤ 1`: `1 - x + x² / 2 - (2 / 9) |x|³ ≤ exp (-x)`. -/
private lemma exp_neg_ge_quadratic_sub_cubic {x : ℝ} (hx : |x| ≤ 1) :
    1 - x + x ^ 2 / 2 - 2 / 9 * |x| ^ 3 ≤ Real.exp (-x) := by
  have hb := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, (-x) ^ m / (m.factorial : ℝ) = 1 - x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
    ring
  rw [hsum, abs_neg] at hb
  have hb' : |Real.exp (-x) - (1 - x + x ^ 2 / 2)| ≤ 2 / 9 * |x| ^ 3 := by
    refine le_trans hb (le_of_eq ?_)
    norm_num [Nat.factorial]
    ring
  have h := (abs_le.mp hb').1
  linarith

/-! ## Sections 1 and 2 (`SVC1`, `SVC2`). Any Gibbs weight on any finite product -/

section Abstract

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]

/-- **`SVC1` (`neg_log_gibbs_exp_neg_le_gibbs_sub_sharp`).** THE CUMULANT WITH THE SHARP
    CONSTANT: for a measurable `D` with `|D| ≤ δ`, `0 ≤ δ ≤ 1 / 2`,
    `-log E[exp (-D)] ≤ E[D] - (1 / 2 - δ) Var(D)` under any Gibbs weight. -/
theorem neg_log_gibbs_exp_neg_le_gibbs_sub_sharp {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Measure.Weight W m M) {D : (S → G) → ℝ} (hDm : Measurable D) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hD : ∀ ω, |D ω| ≤ δ) :
    -Real.log (Measure.gibbs μ W (fun ω ↦ Real.exp (-D ω))) ≤
      Measure.gibbs μ W D - (1 / 2 - δ) * gibbsVar μ W D := by
  classical
  have hDo : Measure.Obs D δ := ⟨hDm, hD⟩
  have hE : Measure.Obs (fun ω ↦ Real.exp (-D ω)) (Real.exp 1) :=
    ⟨Real.measurable_exp.comp hDm.neg, fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD ω)).1])⟩
  have hv_def : gibbsVar μ W D =
      Measure.gibbs μ W (fun ω ↦ (D ω - Measure.gibbs μ W D) ^ 2) := rfl
  set mD : ℝ := Measure.gibbs μ W D with hmD
  set A : ℝ := Measure.gibbs μ W (fun ω ↦ Real.exp (-D ω)) with hA
  set v : ℝ := gibbsVar μ W D with hv
  have hm1 : |mD| ≤ δ := Measure.abs_gibbs_le (μ := μ) hW hDo δ hD
  have hXo : Measure.Obs (fun ω : S → G ↦ (D ω - mD) ^ 2) _ :=
    obs_sq (obs_sub hDo (obs_const (S := S) (G := G) mD))
  have hX : ∀ ω : S → G, |D ω - mD| ≤ 2 * δ := fun ω ↦ by
    have h1 := abs_le.mp (hD ω)
    have h2 := abs_le.mp hm1
    rw [abs_le]
    constructor <;> linarith
  have hv0 : 0 ≤ v := by
    rw [hv_def]
    exact gibbs_nonneg hW hXo fun _ ↦ sq_nonneg _
  have hv4 : v ≤ 4 * δ ^ 2 := by
    rw [hv_def]
    refine Measure.gibbs_le_of_le (μ := μ) hW hXo (4 * δ ^ 2) fun ω ↦ ?_
    have h := abs_le.mp (hX ω)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * δ - (D ω - mD))
      (by linarith : (0 : ℝ) ≤ 2 * δ + (D ω - mD))]
  have hP : Measure.Obs (fun ω : S → G ↦
      1 + mD + (-1 * D ω + (1 / 2 - 4 * δ / 9) * (D ω - mD) ^ 2)) _ :=
    obs_add (obs_const (S := S) (G := G) (1 + mD))
      (obs_add (obs_smul (-1) hDo) (obs_smul (1 / 2 - 4 * δ / 9) hXo))
  have hR : Measure.Obs (fun ω : S → G ↦ Real.exp mD * Real.exp (-D ω)) _ :=
    obs_smul (Real.exp mD) hE
  have hpt : ∀ ω : S → G, 0 ≤ Real.exp mD * Real.exp (-D ω) -
      (1 + mD + (-1 * D ω + (1 / 2 - 4 * δ / 9) * (D ω - mD) ^ 2)) := fun ω ↦ by
    have hX1 : |D ω - mD| ≤ 1 := by linarith [hX ω]
    have hb := exp_neg_ge_quadratic_sub_cubic hX1
    have hexp : Real.exp (-(D ω - mD)) = Real.exp mD * Real.exp (-D ω) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcube : |D ω - mD| ^ 3 ≤ 2 * δ * (D ω - mD) ^ 2 := by
      have h2 : |D ω - mD| ^ 2 = (D ω - mD) ^ 2 := sq_abs _
      calc |D ω - mD| ^ 3 = |D ω - mD| * |D ω - mD| ^ 2 := by ring
        _ ≤ 2 * δ * |D ω - mD| ^ 2 := mul_le_mul_of_nonneg_right (hX ω) (sq_nonneg _)
        _ = 2 * δ * (D ω - mD) ^ 2 := by rw [h2]
    rw [← hexp]
    nlinarith [hb, hcube]
  have hmono : Measure.gibbs μ W (fun ω ↦
        1 + mD + (-1 * D ω + (1 / 2 - 4 * δ / 9) * (D ω - mD) ^ 2)) ≤
      Measure.gibbs μ W (fun ω ↦ Real.exp mD * Real.exp (-D ω)) := by
    have h := gibbs_nonneg (μ := μ) hW (obs_sub hR hP) hpt
    rw [Measure.gibbs_sub (μ := μ) hW hR hP] at h
    linarith
  have e1 : Measure.gibbs μ W (fun ω ↦
        1 + mD + (-1 * D ω + (1 / 2 - 4 * δ / 9) * (D ω - mD) ^ 2)) =
      1 + mD + (-1 * mD + (1 / 2 - 4 * δ / 9) * v) := by
    rw [gibbs_add hW (obs_const (S := S) (G := G) (1 + mD))
        (obs_add (obs_smul (-1) hDo) (obs_smul (1 / 2 - 4 * δ / 9) hXo)),
      gibbs_add hW (obs_smul (-1) hDo) (obs_smul (1 / 2 - 4 * δ / 9) hXo),
      gibbs_const μ hW (1 + mD), gibbs_smul (μ := μ) (-1) W D,
      gibbs_smul (μ := μ) (1 / 2 - 4 * δ / 9) W (fun ω ↦ (D ω - mD) ^ 2)]
    rfl
  have e2 : Measure.gibbs μ W (fun ω ↦ Real.exp mD * Real.exp (-D ω)) = Real.exp mD * A :=
    gibbs_smul (μ := μ) (Real.exp mD) W (fun ω ↦ Real.exp (-D ω))
  rw [e1, e2] at hmono
  set y : ℝ := (1 / 2 - 4 * δ / 9) * v with hy
  have hmean' : 1 + y ≤ Real.exp mD * A := by linarith
  have hc0 : 0 ≤ 1 / 2 - 4 * δ / 9 := by linarith
  have hy0 : 0 ≤ y := mul_nonneg hc0 hv0
  have h1y : 0 < 1 + y := by linarith
  have hA_pos : 0 < A := by
    by_contra hA0
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos mD).le (not_lt.mp hA0)
    linarith
  have hlog1 : Real.log (1 + y) ≤ mD + Real.log A := by
    have h := Real.log_le_log h1y hmean'
    rw [Real.log_mul (Real.exp_pos mD).ne' hA_pos.ne', Real.log_exp] at h
    exact h
  have hlog2 : y - y ^ 2 ≤ Real.log (1 + y) := by
    have h := Real.one_sub_inv_le_log_of_pos h1y
    have hz : (1 + y)⁻¹ * (1 + y) = 1 := inv_mul_cancel₀ h1y.ne'
    have hz_le : (1 + y)⁻¹ ≤ 1 - y + y ^ 2 := by
      refine le_of_mul_le_mul_right ?_ h1y
      rw [hz]
      nlinarith [pow_nonneg hy0 3]
    linarith
  have hcc : (1 / 2 - 4 * δ / 9) ^ 2 ≤ 1 / 4 := by nlinarith
  have hvv : v ^ 2 ≤ 4 * δ ^ 2 * v := by nlinarith
  have hy2 : y ^ 2 ≤ δ ^ 2 * v := by
    have h1 : y ^ 2 = (1 / 2 - 4 * δ / 9) ^ 2 * v ^ 2 := by
      rw [hy]
      ring
    have h2 : (1 / 2 - 4 * δ / 9) ^ 2 * v ^ 2 ≤ 1 / 4 * (4 * δ ^ 2 * v) :=
      mul_le_mul hcc hvv (sq_nonneg v) (by norm_num)
    rw [h1]
    linarith
  have hfin : (1 / 2 - δ) * v ≤ y - y ^ 2 := by
    have h3 : 0 ≤ δ * (5 / 9 - δ) * v :=
      mul_nonneg (mul_nonneg hδ0 (by linarith)) hv0
    rw [hy] at hy2 ⊢
    nlinarith [hy2, h3]
  linarith

/-- **`SVC2` (`neg_log_integral_sub_le_gibbs_sub_sharp_of_measurePreserving`).** ONE MOVE, WITH
    THE SHARP CONSTANT: when the first difference `log W - log (W' ∘ T)` is at most
    `δ ≤ 1 / 2` in absolute value, the first difference of `-log ∫` is at most its Gibbs mean
    minus `(1 / 2 - δ)` times its Gibbs variance. -/
theorem neg_log_integral_sub_le_gibbs_sub_sharp_of_measurePreserving {W W' : (S → G) → ℝ}
    {m M m' M' : ℝ} (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    {T : (S → G) → (S → G)}
    (hT : MeasurePreserving T (Measure.conf μ) (Measure.conf μ)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hD : ∀ ω, |Real.log (W ω) - Real.log (W' (T ω))| ≤ δ) :
    -Real.log (∫ ω, W' ω ∂(Measure.conf μ)) - -Real.log (∫ ω, W ω ∂(Measure.conf μ)) ≤
      Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (W' (T ω))) -
        (1 / 2 - δ) * gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (W' (T ω))) := by
  classical
  have hDm : Measurable fun ω : S → G ↦ Real.log (W ω) - Real.log (W' (T ω)) :=
    (Real.measurable_log.comp hW.meas).sub
      ((Real.measurable_log.comp hW'.meas).comp hT.measurable)
  have hfun : (fun ω : S → G ↦ W' (T ω) / W ω) =
      fun ω ↦ Real.exp (-(Real.log (W ω) - Real.log (W' (T ω)))) := by
    funext ω
    rw [neg_sub, Real.exp_sub, Real.exp_log (hW'.pos (T ω)), Real.exp_log (hW.pos ω)]
  have hid := integral_eq_mul_gibbs_ratio_of_measurePreserving μ hW hW' hT
  rw [hfun] at hid
  have hZ := Measure.integral_W_pos (μ := μ) hW
  have hZ' := Measure.integral_W_pos (μ := μ) hW'
  have hA_pos : 0 < Measure.gibbs μ W
      (fun ω ↦ Real.exp (-(Real.log (W ω) - Real.log (W' (T ω))))) := by
    by_contra h0
    have h := mul_nonpos_of_nonneg_of_nonpos hZ.le (not_lt.mp h0)
    rw [← hid] at h
    linarith
  have hlog : Real.log (∫ ω, W' ω ∂(Measure.conf μ)) =
      Real.log (∫ ω, W ω ∂(Measure.conf μ)) + Real.log (Measure.gibbs μ W
        (fun ω ↦ Real.exp (-(Real.log (W ω) - Real.log (W' (T ω)))))) :=
    (congrArg Real.log hid).trans (Real.log_mul hZ.ne' hA_pos.ne')
  have hcum := neg_log_gibbs_exp_neg_le_gibbs_sub_sharp μ hW hDm hδ0 hδ hD
  linarith

/-- **`SVC2`
    (`neg_log_integral_secondDifference_le_gibbs_sub_sharp_of_measurePreserving`).** TWO MOVES,
    WITH THE SHARP CONSTANT. -/
theorem neg_log_integral_secondDifference_le_gibbs_sub_sharp_of_measurePreserving
    {W Wp Wm : (S → G) → ℝ} {m M mp Mp mm Mm : ℝ} (hW : Measure.Weight W m M)
    (hWp : Measure.Weight Wp mp Mp) (hWm : Measure.Weight Wm mm Mm)
    {Tp Tm : (S → G) → (S → G)}
    (hTp : MeasurePreserving Tp (Measure.conf μ) (Measure.conf μ))
    (hTm : MeasurePreserving Tm (Measure.conf μ) (Measure.conf μ)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hp : ∀ ω, |Real.log (W ω) - Real.log (Wp (Tp ω))| ≤ δ)
    (hm : ∀ ω, |Real.log (W ω) - Real.log (Wm (Tm ω))| ≤ δ) :
    -Real.log (∫ ω, Wp ω ∂(Measure.conf μ)) + -Real.log (∫ ω, Wm ω ∂(Measure.conf μ)) -
        2 * -Real.log (∫ ω, W ω ∂(Measure.conf μ)) ≤
      Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (Wp (Tp ω))) +
        Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (Wm (Tm ω))) -
        (1 / 2 - δ) * (gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (Wp (Tp ω))) +
          gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (Wm (Tm ω)))) := by
  have h1 := neg_log_integral_sub_le_gibbs_sub_sharp_of_measurePreserving μ hW hWp hTp hδ0 hδ
    hp
  have h2 := neg_log_integral_sub_le_gibbs_sub_sharp_of_measurePreserving μ hW hWm hTm hδ0 hδ
    hm
  linarith

end Abstract

/-! ## Section 3 (`SVC3`). The ladder at every depth -/

section Ladder

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **`SVC3` (`neg_log_iterTrajPartition_secondDifference_le_mean_sub_sharp_var`).** THE SECOND
    DIFFERENCE OF THE LADDER'S PARTITION AT EVERY DEPTH, WITH THE SHARP CONSTANT: for three
    coarsest fields and any two measure-preserving moves of the whole trajectory whose first
    differences are at most `δ ≤ 1 / 2` in absolute value. -/
theorem neg_log_iterTrajPartition_secondDifference_le_mean_sub_sharp_var {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V Vp Vm : Link4D Nc → G) {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hp : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tp V Vp ω| ≤ δ)
    (hm : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tm V Vm ω| ≤ δ) :
    -Real.log (iterTrajPartition G s aSeq β Nc r Vp) +
          -Real.log (iterTrajPartition G s aSeq β Nc r Vm) -
        2 * -Real.log (iterTrajPartition G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm) -
        (1 / 2 - δ) * (trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm)) := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V) (iterTrajBoltzmann_pos G hs aSeq β Nc r V)
  obtain ⟨mp, Mp, hWp⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r Vp)
    (iterTrajBoltzmann_pos G hs aSeq β Nc r Vp)
  obtain ⟨mm, Mm, hWm⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r Vm)
    (iterTrajBoltzmann_pos G hs aSeq β Nc r Vm)
  exact neg_log_integral_secondDifference_le_gibbs_sub_sharp_of_measurePreserving (probHaar G)
    hW hWp hWm hTp hTm hδ0 hδ hp hm

/-- **`SVC3`
    (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_var_of_ladderMove`).**
    THE SECOND DIFFERENCE OF THE EFFECTIVE ACTION OF THE COARSEST FIELD ALONG A COARSE FIELD
    `W₀`, AT EVERY DEPTH, THE WHOLE LADDER CO-MOVING, WITH THE SHARP CONSTANT. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_var_of_ladderMove
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4)) (W₀ V : Link4D Nc → G) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hp : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω| ≤ δ)
    (hm : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω| ≤ δ) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀)) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀⁻¹)) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) -
        (1 / 2 - δ) * (trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹))) := by
  have h := neg_log_iterTrajPartition_secondDifference_le_mean_sub_sharp_var G hs aSeq β Nc r
    V (V * W₀) (V * W₀⁻¹) (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀)
    (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀⁻¹) hδ0 hδ hp hm
  rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r (V * W₀),
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r (V * W₀⁻¹),
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r V] at h
  exact h

end Ladder

/-! ## Section 4 (`SVC4`). One rung -/

section OneRung

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- `-log` of Wilson's mean of a positive continuous weight is `-log` of the integral of the
    weight times Wilson's weight, plus the logarithm of the partition function. -/
private lemma neg_log_ymExpect4D_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) :
    -Real.log (ymExpect4D G s β N κ) =
      -Real.log (∫ U, wilsonBoltzmann4D s β U * κ U ∂(Measure.conf (probHaar G))) +
        Real.log (wilsonPartition4D G s β N) := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (W := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * κ U)
    ((continuous_wilsonBoltzmann4D G hs β).mul hκ)
    (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))
  have hI := Measure.integral_W_pos (μ := probHaar G) hW
  have hZ := wilsonPartition4D_pos G hs β N
  have hy : ymExpect4D G s β N κ =
      (∫ U, wilsonBoltzmann4D s β U * κ U ∂(Measure.conf (probHaar G))) /
        wilsonPartition4D G s β N := rfl
  rw [hy, Real.log_div hI.ne' hZ.ne']
  ring

/-- **`SVC4`
    (`stapled_integratedSlice_secondDifference_le_mean_sub_sharp_var_of_transMove`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W`, THE FINE FIELD MOVED BY
    THE TRANSPORTED MOVE, WITH THE SHARP CONSTANT: at most the fibre means of the two first
    differences minus `(1 / 2 - δ)` times their fibre variances, when the two first differences
    are at most `δ ≤ 1 / 2` in absolute value. -/
theorem stapled_integratedSlice_secondDifference_le_mean_sub_sharp_var_of_transMove
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hp : ∀ U, |transFirstDiff R hNf a β σ₀ W V U| ≤ δ)
    (hm : ∀ U, |transFirstDiff R hNf a β σ₀ W⁻¹ V U| ≤ δ) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W V) +
        softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W⁻¹ V) -
        (1 / 2 - δ) * (softFibreVar G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W V) +
          softFibreVar G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W⁻¹ V)) := by
  have hs := continuous_charPlaq G R
  have hκc : ∀ V' : Link4D Nc → G, Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V' := fun V' ↦
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V'
  have hκpos : ∀ (V' : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V' :=
    fun V' U ↦ stapledBlockKer_pos G hs a U V'
  have hWt : ∀ V' : Link4D Nc → G, ∃ m M : ℝ, Measure.Weight
      (fun U : Link4D Nf → G ↦ wilsonBoltzmann4D (charPlaq G R) β U *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V') m M := fun V' ↦
    exists_weight_of_continuous_pos ((continuous_wilsonBoltzmann4D G hs β).mul (hκc V'))
      (fun U ↦ mul_pos (wilsonBoltzmann4D_pos (charPlaq G R) β U) (hκpos V' U))
  obtain ⟨m, M, hW⟩ := hWt V
  obtain ⟨mp, Mp, hWp⟩ := hWt (V * W)
  obtain ⟨mm, Mm, hWm⟩ := hWt (V * W⁻¹)
  have h := neg_log_integral_secondDifference_le_gibbs_sub_sharp_of_measurePreserving
    (probHaar G) hW hWp hWm (measurePreserving_transMove_linkHaar4D G hNf σ₀ W)
    (measurePreserving_transMove_linkHaar4D G hNf σ₀ W⁻¹) hδ0 hδ hp hm
  rw [neg_log_ymExpect4D_eq G hs β (hκc (V * W)) (hκpos (V * W)),
    neg_log_ymExpect4D_eq G hs β (hκc (V * W⁻¹)) (hκpos (V * W⁻¹)),
    neg_log_ymExpect4D_eq G hs β (hκc V) (hκpos V),
    softFibreMean_eq_gibbs G hs β, softFibreMean_eq_gibbs G hs β,
    softFibreVar_eq_gibbsVar G hs β (hκc V) (hκpos V)
      (continuous_transFirstDiff R hNf a β σ₀ W V),
    softFibreVar_eq_gibbsVar G hs β (hκc V) (hκpos V)
      (continuous_transFirstDiff R hNf a β σ₀ W⁻¹ V)]
  have h' : -Real.log (∫ U, wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W)
            ∂(Measure.conf (probHaar G))) +
        -Real.log (∫ U, wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹)
            ∂(Measure.conf (probHaar G))) -
        2 * -Real.log (∫ U, wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V
            ∂(Measure.conf (probHaar G))) ≤
      Measure.gibbs (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W V) +
        Measure.gibbs (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W⁻¹ V) -
        (1 / 2 - δ) * (gibbsVar (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W V) +
          gibbsVar (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W⁻¹ V)) := h
  linarith

end OneRung

end

end Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D
