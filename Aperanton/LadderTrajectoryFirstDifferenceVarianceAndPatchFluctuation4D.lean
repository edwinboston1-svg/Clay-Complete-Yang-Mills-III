/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

/-!
# The second difference of the ladder's effective action at every depth, with the variance kept

## What it binds

The ladder of `r` rungs over a coarsest box: its trajectory space `TrajLink4D Nc r → G` with the
product Haar measure `trajHaar4D`, its joint weight `iterTrajBoltzmann` (Wilson's weight of the
finest level times the stapled kernels of every rung), its partition `iterTrajPartition`, which
is the effective weight `iterStapledBoltzmann4D` of the coarsest field, and its mean
`iterTrajExpect`, which is the pinned block of root 970. The Gibbs mean `Measure.gibbs`, the
Gibbs variance `gibbsVar` and the conditional mean over a patch `condExpSub` of the heat-bath
modules. The fibre mean `softFibreMean` and the first difference `transFirstDiff` of root 1025.

## What it proves

* `LTV1` (`gibbsVar_eq_gibbs_sq_sub_sq`, `neg_log_gibbs_exp_neg_le_gibbs_sub_gibbsVar`). THE
  CUMULANT WITH THE VARIANCE KEPT, UNDER ANY GIBBS WEIGHT ON ANY FINITE PRODUCT: for a measurable
  `D` with `|D| ≤ 1`, `-log E[exp (-D)] ≤ E[D] - Var(D) / 5`.
* `LTV2` (`integral_eq_mul_gibbs_ratio_of_measurePreserving`,
  `neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving`,
  `neg_log_integral_secondDifference_le_gibbs_sub_gibbsVar_of_measurePreserving`). ONE MOVE AND
  TWO MOVES: for weights `W`, `W'` and a measure-preserving map `T` of the product space, the
  integral of `W'` is the integral of `W` times the Gibbs mean of `W' ∘ T / W`; so the first
  difference of `-log ∫` is at most the mean of `D = log W - log (W' ∘ T)` minus a fifth of its
  variance, and the second difference along two moves is at most the two means minus a fifth of
  the two variances.
* `LTV3` (`gibbsVar_ge_gibbs_patch_fluctuation`). THE PATCH FLOOR OF THE VARIANCE: the Gibbs
  variance of an observable is at least the Gibbs mean of its squared distance from its
  conditional mean over ANY patch of coordinates (the law of total variance of the heat-bath
  modules, its second term dropped).
* `LTV4` (`trajFirstDiff`, `trajVar`, `iterTrajExpect_eq_gibbs`, `trajVar_eq_gibbsVar`,
  `neg_log_iterTrajPartition_sub_le_mean_sub_var`,
  `neg_log_iterTrajPartition_secondDifference_le_mean_sub_var`,
  `neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var`). THE LADDER AT EVERY DEPTH:
  for every number of rungs, every sharpness sequence, every coupling and every three coarsest
  fields `V`, `Vp`, `Vm`, along ANY two measure-preserving moves of the WHOLE trajectory whose
  first differences `trajFirstDiff` are at most `1` in absolute value, the second difference of
  `-log` of the effective weight of the coarsest field is at most the two trajectory means of
  the first differences minus a fifth of their two trajectory variances.
* `LTV5` (`trajVar_ge_patch_fluctuation`,
  `neg_log_iterTrajPartition_secondDifference_le_mean_sub_patch_fluctuation`). THE PATCH FLOOR
  ON THE LADDER: the trajectory variance is at least the mean squared fluctuation inside any
  patch of links of any levels; so the softening in `LTV4` is at least a fifth of the mean
  squared fluctuations of the two first differences inside any two patches.
* `LTV6` (`softFibreMean_eq_gibbs`, `softFibreVar_eq_gibbsVar`,
  `softFibreVar_ge_patch_fluctuation`,
  `stapled_integratedSlice_secondDifference_le_mean_sub_patch_fluctuation_of_transMove`). ONE
  RUNG: the fibre mean and the fibre variance of roots 984 to 1025 ARE the Gibbs mean and the
  Gibbs variance of the weight `wilsonBoltzmann4D * κ`; so the fibre variance has the patch
  floor, and the second difference of root 1025 (`CMV4`) is at most the two fibre means minus a
  fifth of the mean squared fluctuations of the two first differences inside any two patches of
  fine links.

## How it meets the other roots

Root 1025 keeps the variance of the first difference at ONE rung, where the weight above the
fine level is Wilson's. At the second rung the weight above is itself an integrated slice, and
its first difference is not a local function. The reading of 2026-12-10 (the operator's paste,
its Seam 3) asks the whole ladder as ONE integral: `iterStapledWeight_eq_traj_integral` gives
it, the weight `iterTrajBoltzmann` is a product of local factors on the trajectory, and `LTV4`
is root 1025's inequality on that integral, for moves of every level at once. The trajectory
space is a finite product with a product measure, the same shape as the configuration space of
the heat-bath modules; `LTV3` and `LTV5` carry their law of total variance to it, level by
level: a patch may hold the links of one cell of one level. With the identity moves `LTV4` is
the finite-turn form of root 984's value (the kernel's contact minus the variance of the block
variable) at every depth. The count read from root 961 stays seven.

## Its strength

No statement here takes a named hypothesis; `LTV2`, `LTV4` to `LTV6` take the bound `1` of the
first differences, which holds for turns close to the unit. The moves of the trajectory are any
measure-preserving maps: the inequality is as strong as the move one puts in. The composite of
the transported moves of every level, with its first difference written class by class as in
root 1007, is the move the two-wall argument asks; it is not built here.

## The domain of the theorems

`LTV1` to `LTV3`: every finite index set, every measurable space with a probability measure,
every weight between two positive bounds. `LTV4`, `LTV5`: every compact second countable
Hausdorff group with its Haar probability, every continuous plaquette function, every sharpness
sequence, every coupling, every coarsest box, every number of rungs. `LTV6`: the same groups,
every doubled torus, every continuous positive fibre weight; its last statement the character of
a continuous unitary representation.
-/

set_option autoImplicit false

namespace Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

noncomputable section

/-! ## Sections 1 to 3 (`LTV1` to `LTV3`). Any Gibbs weight on any finite product -/

section Abstract

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]

/-- **`LTV1` (`gibbsVar_eq_gibbs_sq_sub_sq`).** The Gibbs variance is the Gibbs mean of the
    square minus the square of the Gibbs mean. -/
theorem gibbsVar_eq_gibbs_sq_sub_sq {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K) :
    gibbsVar μ W f = Measure.gibbs μ W (fun ω ↦ f ω ^ 2) - Measure.gibbs μ W f ^ 2 := by
  unfold gibbsVar
  set c : ℝ := Measure.gibbs μ W f with hc
  have hsq : (fun ω : S → G ↦ (f ω - c) ^ 2) =
      fun ω ↦ f ω ^ 2 + (-(2 * c) * f ω + c ^ 2) := by
    funext ω
    ring
  rw [hsq, gibbs_add hW (obs_sq hf)
      (obs_add (obs_smul (-(2 * c)) hf) (obs_const (S := S) (G := G) (c ^ 2))),
    gibbs_add hW (obs_smul (-(2 * c)) hf) (obs_const (S := S) (G := G) (c ^ 2)),
    gibbs_smul (μ := μ) (-(2 * c)) W f, gibbs_const μ hW (c ^ 2), ← hc]
  ring

/-- **`LTV1` (`neg_log_gibbs_exp_neg_le_gibbs_sub_gibbsVar`).** THE CUMULANT WITH THE VARIANCE
    KEPT, UNDER ANY GIBBS WEIGHT: for a measurable `D` bounded by `1` in absolute value,
    `-log E[exp (-D)] ≤ E[D] - Var(D) / 5`. -/
theorem neg_log_gibbs_exp_neg_le_gibbs_sub_gibbsVar {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Measure.Weight W m M) {D : (S → G) → ℝ} (hDm : Measurable D)
    (hD1 : ∀ ω, |D ω| ≤ 1) :
    -Real.log (Measure.gibbs μ W (fun ω ↦ Real.exp (-D ω))) ≤
      Measure.gibbs μ W D - gibbsVar μ W D / 5 := by
  classical
  have hD : Measure.Obs D 1 := ⟨hDm, hD1⟩
  have hD2 : Measure.Obs (fun ω ↦ D ω ^ 2) (1 * 1) := obs_sq hD
  have hE : Measure.Obs (fun ω ↦ Real.exp (-D ω)) (Real.exp 1) :=
    ⟨Real.measurable_exp.comp hDm.neg, fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD1 ω)).1])⟩
  have hvar := gibbsVar_eq_gibbs_sq_sub_sq μ hW hD
  have hvar_nn : 0 ≤ gibbsVar μ W D := by
    unfold gibbsVar
    exact gibbs_nonneg hW
      (obs_sq (obs_sub hD (obs_const (S := S) (G := G) (Measure.gibbs μ W D))))
      fun _ ↦ sq_nonneg _
  set mD : ℝ := Measure.gibbs μ W D with hmD
  set q : ℝ := Measure.gibbs μ W (fun ω ↦ D ω ^ 2) with hq
  set A : ℝ := Measure.gibbs μ W (fun ω ↦ Real.exp (-D ω)) with hA
  have hm1 : |mD| ≤ 1 := Measure.abs_gibbs_le (μ := μ) hW hD 1 hD1
  have hq1 : q ≤ 1 := Measure.gibbs_le_of_le (μ := μ) hW hD2 1 fun ω ↦ by
    have h := abs_le.mp (hD1 ω)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - D ω) (by linarith : (0 : ℝ) ≤ 1 + D ω)]
  have hP : Measure.Obs
      (fun ω : S → G ↦ (1 + mD / 2) ^ 2 + (-(1 + mD / 2) * D ω + 1 / 4 * D ω ^ 2)) _ :=
    obs_add (obs_const (S := S) (G := G) ((1 + mD / 2) ^ 2))
      (obs_add (obs_smul (-(1 + mD / 2)) hD) (obs_smul (1 / 4) hD2))
  have hR : Measure.Obs (fun ω : S → G ↦ Real.exp mD * Real.exp (-D ω)) _ :=
    obs_smul (Real.exp mD) hE
  have hpt : ∀ ω : S → G, 0 ≤ Real.exp mD * Real.exp (-D ω) -
      ((1 + mD / 2) ^ 2 + (-(1 + mD / 2) * D ω + 1 / 4 * D ω ^ 2)) := fun ω ↦ by
    have hx : D ω - mD ≤ 2 := by
      have h1 := (abs_le.mp (hD1 ω)).2
      have h2 := (abs_le.mp hm1).1
      linarith
    have hnn : 0 ≤ 1 - (D ω - mD) / 2 := by linarith
    have hle : 1 - (D ω - mD) / 2 ≤ Real.exp (-((D ω - mD) / 2)) := by
      have h := Real.add_one_le_exp (-((D ω - mD) / 2))
      linarith
    have hsq : (1 - (D ω - mD) / 2) ^ 2 ≤ Real.exp (-((D ω - mD) / 2)) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    have hexp : Real.exp (-((D ω - mD) / 2)) ^ 2 = Real.exp mD * Real.exp (-D ω) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hpoly : (1 + mD / 2) ^ 2 + (-(1 + mD / 2) * D ω + 1 / 4 * D ω ^ 2) =
        (1 - (D ω - mD) / 2) ^ 2 := by ring
    rw [hpoly, ← hexp]
    linarith
  have hmono : Measure.gibbs μ W
        (fun ω ↦ (1 + mD / 2) ^ 2 + (-(1 + mD / 2) * D ω + 1 / 4 * D ω ^ 2)) ≤
      Measure.gibbs μ W (fun ω ↦ Real.exp mD * Real.exp (-D ω)) := by
    have h := gibbs_nonneg (μ := μ) hW (obs_sub hR hP) hpt
    rw [Measure.gibbs_sub (μ := μ) hW hR hP] at h
    linarith
  have e1 : Measure.gibbs μ W
        (fun ω ↦ (1 + mD / 2) ^ 2 + (-(1 + mD / 2) * D ω + 1 / 4 * D ω ^ 2)) =
      (1 + mD / 2) ^ 2 + (-(1 + mD / 2) * mD + 1 / 4 * q) := by
    rw [gibbs_add hW (obs_const (S := S) (G := G) ((1 + mD / 2) ^ 2))
        (obs_add (obs_smul (-(1 + mD / 2)) hD) (obs_smul (1 / 4) hD2)),
      gibbs_add hW (obs_smul (-(1 + mD / 2)) hD) (obs_smul (1 / 4) hD2),
      gibbs_const μ hW ((1 + mD / 2) ^ 2), gibbs_smul (μ := μ) (-(1 + mD / 2)) W D,
      gibbs_smul (μ := μ) (1 / 4) W (fun ω ↦ D ω ^ 2)]
  have e2 : Measure.gibbs μ W (fun ω ↦ Real.exp mD * Real.exp (-D ω)) = Real.exp mD * A :=
    gibbs_smul (μ := μ) (Real.exp mD) W (fun ω ↦ Real.exp (-D ω))
  rw [e1, e2] at hmono
  have hvar' : gibbsVar μ W D = q - mD ^ 2 := hvar
  set y : ℝ := (q - mD ^ 2) / 4 with hy
  have hmean' : 1 + y ≤ Real.exp mD * A := by
    have hrw : (1 + mD / 2) ^ 2 + (-(1 + mD / 2) * mD + 1 / 4 * q) = 1 + y := by
      rw [hy]
      ring
    rw [hrw] at hmono
    exact hmono
  have hy0 : 0 ≤ y := by
    rw [hy, ← hvar']
    exact div_nonneg hvar_nn (by norm_num)
  have hy4 : y ≤ 1 / 4 := by
    have hsq := sq_nonneg mD
    rw [hy]
    linarith
  have h1y : 0 < 1 + y := by linarith
  have hA_pos : 0 < A := by
    by_contra hA0
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos mD).le (not_lt.mp hA0)
    linarith
  have hlog1 : Real.log (1 + y) ≤ mD + Real.log A := by
    have h := Real.log_le_log h1y hmean'
    rw [Real.log_mul (Real.exp_pos mD).ne' hA_pos.ne', Real.log_exp] at h
    exact h
  have hlog2 : 4 / 5 * y ≤ Real.log (1 + y) := by
    have h := Real.one_sub_inv_le_log_of_pos h1y
    have hz : (1 + y)⁻¹ * (1 + y) = 1 := inv_mul_cancel₀ h1y.ne'
    have hz_le : (1 + y)⁻¹ ≤ 1 - 4 / 5 * y := by
      refine le_of_mul_le_mul_right ?_ h1y
      rw [hz]
      nlinarith [mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 1 - 4 * y)]
    linarith
  have hfifth : gibbsVar μ W D / 5 = 4 / 5 * y := by
    rw [hvar', hy]
    ring
  rw [hfifth]
  linarith

/-- **`LTV2` (`integral_eq_mul_gibbs_ratio_of_measurePreserving`).** The integral of a weight
    `W'` is the integral of `W` times the Gibbs mean under `W` of the ratio `W' ∘ T / W`, for a
    measure-preserving map `T` of the product space. -/
theorem integral_eq_mul_gibbs_ratio_of_measurePreserving {W W' : (S → G) → ℝ}
    {m M m' M' : ℝ} (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    {T : (S → G) → (S → G)}
    (hT : MeasurePreserving T (Measure.conf μ) (Measure.conf μ)) :
    ∫ ω, W' ω ∂(Measure.conf μ) =
      (∫ ω, W ω ∂(Measure.conf μ)) * Measure.gibbs μ W (fun ω ↦ W' (T ω) / W ω) := by
  classical
  have hZ := Measure.integral_W_pos (μ := μ) hW
  have h1 : ∫ ω, W' (T ω) ∂(Measure.conf μ) = ∫ ω, W' ω ∂(Measure.conf μ) := by
    have h := MeasureTheory.integral_map hT.measurable.aemeasurable (f := W')
      (by rw [hT.map_eq]; exact hW'.meas.aestronglyMeasurable)
    rw [hT.map_eq] at h
    exact h.symm
  have hpt : (fun ω : S → G ↦ W ω * (W' (T ω) / W ω)) = fun ω ↦ W' (T ω) := by
    funext ω
    have hne := (hW.pos ω).ne'
    field_simp
  unfold Measure.gibbs
  rw [hpt, h1]
  field_simp

/-- **`LTV2` (`neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving`).** ONE MOVE,
    WITH THE VARIANCE: when the first difference `log W - log (W' ∘ T)` is at most `1` in
    absolute value, the first difference of `-log ∫` is at most its Gibbs mean minus a fifth of
    its Gibbs variance. -/
theorem neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving {W W' : (S → G) → ℝ}
    {m M m' M' : ℝ} (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    {T : (S → G) → (S → G)}
    (hT : MeasurePreserving T (Measure.conf μ) (Measure.conf μ))
    (hD1 : ∀ ω, |Real.log (W ω) - Real.log (W' (T ω))| ≤ 1) :
    -Real.log (∫ ω, W' ω ∂(Measure.conf μ)) - -Real.log (∫ ω, W ω ∂(Measure.conf μ)) ≤
      Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (W' (T ω))) -
        gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (W' (T ω))) / 5 := by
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
  have hcum := neg_log_gibbs_exp_neg_le_gibbs_sub_gibbsVar μ hW hDm hD1
  linarith

/-- **`LTV2` (`neg_log_integral_secondDifference_le_gibbs_sub_gibbsVar_of_measurePreserving`).**
    TWO MOVES: the second difference of `-log ∫` at three weights is at most the Gibbs means
    of the two first differences minus a fifth of their Gibbs variances. -/
theorem neg_log_integral_secondDifference_le_gibbs_sub_gibbsVar_of_measurePreserving
    {W Wp Wm : (S → G) → ℝ} {m M mp Mp mm Mm : ℝ} (hW : Measure.Weight W m M)
    (hWp : Measure.Weight Wp mp Mp) (hWm : Measure.Weight Wm mm Mm)
    {Tp Tm : (S → G) → (S → G)}
    (hTp : MeasurePreserving Tp (Measure.conf μ) (Measure.conf μ))
    (hTm : MeasurePreserving Tm (Measure.conf μ) (Measure.conf μ))
    (hp1 : ∀ ω, |Real.log (W ω) - Real.log (Wp (Tp ω))| ≤ 1)
    (hm1 : ∀ ω, |Real.log (W ω) - Real.log (Wm (Tm ω))| ≤ 1) :
    -Real.log (∫ ω, Wp ω ∂(Measure.conf μ)) + -Real.log (∫ ω, Wm ω ∂(Measure.conf μ)) -
        2 * -Real.log (∫ ω, W ω ∂(Measure.conf μ)) ≤
      Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (Wp (Tp ω))) +
        Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (Wm (Tm ω))) -
        (gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (Wp (Tp ω))) +
          gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (Wm (Tm ω)))) / 5 := by
  have h1 := neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving μ hW hWp hTp hp1
  have h2 := neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving μ hW hWm hTm hm1
  linarith

/-- **`LTV3` (`gibbsVar_ge_gibbs_patch_fluctuation`).** THE PATCH FLOOR OF THE VARIANCE: the
    Gibbs variance of an observable is at least the Gibbs mean of its squared distance from its
    conditional mean over any patch of coordinates. -/
theorem gibbsVar_ge_gibbs_patch_fluctuation [DecidableEq S] {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Measure.Weight W m M) (B : Finset S) {f : (S → G) → ℝ} {K : ℝ}
    (hf : Measure.Obs f K) :
    Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W B f ω) ^ 2) ≤ gibbsVar μ W f := by
  have h := gibbsVar_eq_condFluct_add_gibbsVar_condExpSub μ hW B hf
  have hces := obs_condExpSub_export μ hW B hf
  have hnn : 0 ≤ gibbsVar μ W (condExpSub μ W B f) := by
    unfold gibbsVar
    exact gibbs_nonneg hW
      (obs_sq (obs_sub hces
        (obs_const (S := S) (G := G) (Measure.gibbs μ W (condExpSub μ W B f)))))
      fun _ ↦ sq_nonneg _
  linarith

end Abstract

/-! ## Section 0. Continuous positive functions on a compact product are weights -/

section Compact

variable {S : Type*} [Finite S] {G : Type*} [TopologicalSpace G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Nonempty G]

/-- A continuous positive function on a finite product of a compact space is a weight. -/
theorem exists_weight_of_continuous_pos {W : (S → G) → ℝ} (hWc : Continuous W)
    (hpos : ∀ ω, 0 < W ω) : ∃ m M : ℝ, Measure.Weight W m M := by
  obtain ⟨ω₁, -, hmin⟩ := (isCompact_univ : IsCompact (Set.univ : Set (S → G))).exists_isMinOn
    Set.univ_nonempty hWc.continuousOn
  obtain ⟨ω₂, -, hmax⟩ := (isCompact_univ : IsCompact (Set.univ : Set (S → G))).exists_isMaxOn
    Set.univ_nonempty hWc.continuousOn
  exact ⟨W ω₁, W ω₂, hWc.measurable, hpos ω₁,
    fun ω ↦ isMinOn_iff.mp hmin ω (Set.mem_univ ω),
    fun ω ↦ isMaxOn_iff.mp hmax ω (Set.mem_univ ω)⟩

omit [Nonempty G] in
/-- A continuous function on a finite product of a compact space is an observable. -/
theorem exists_obs_of_continuous {f : (S → G) → ℝ} (hf : Continuous f) :
    ∃ K : ℝ, Measure.Obs f K := by
  have hcpt : IsCompact (Set.univ : Set (S → G)) := isCompact_univ
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨K, hf.measurable, fun ω ↦ by
    have h := hK ω (Set.mem_univ ω)
    rwa [Real.norm_eq_abs] at h⟩

end Compact

/-! ## Sections 4 and 5 (`LTV4`, `LTV5`). The ladder at every depth -/

section Ladder

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **`LTV4` (`trajFirstDiff`).** THE FIRST DIFFERENCE OF THE WHOLE EXPONENT OF THE LADDER along
    a move `T` of the trajectory, from the coarsest field `V` to the coarsest field `V'`: the
    logarithm of the joint weight at `(V, ω)` minus its logarithm at `(V', T ω)`. -/
def trajFirstDiff (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (T : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)) (V V' : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) : ℝ :=
  Real.log (iterTrajBoltzmann G s aSeq β Nc r V ω) -
    Real.log (iterTrajBoltzmann G s aSeq β Nc r V' (T ω))

/-- **`LTV4` (`trajVar`).** The variance of a function of the trajectory under the ladder's law
    at the coarsest field `V`. -/
def trajVar (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (V : Link4D Nc → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) : ℝ :=
  iterTrajExpect G s aSeq β Nc r V
    (fun ω ↦ (Ψ ω - iterTrajExpect G s aSeq β Nc r V Ψ) ^ 2)

omit [T2Space G] [SecondCountableTopology G] in
/-- **`LTV4` (`iterTrajExpect_eq_gibbs`).** The ladder's mean is the Gibbs mean of its joint
    weight on the trajectory space. -/
theorem iterTrajExpect_eq_gibbs (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) :
    iterTrajExpect G s aSeq β Nc r V Ψ =
      Measure.gibbs (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) Ψ := rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- **`LTV4` (`trajVar_eq_gibbsVar`).** The ladder's variance is the Gibbs variance of its joint
    weight on the trajectory space. -/
theorem trajVar_eq_gibbsVar (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) (Ψ : (TrajLink4D Nc r → G) → ℝ) :
    trajVar G s aSeq β Nc r V Ψ =
      gibbsVar (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) Ψ := rfl

/-- **`LTV4` (`neg_log_iterTrajPartition_sub_le_mean_sub_var`).** ONE MOVE OF THE WHOLE
    TRAJECTORY: when the first difference of the ladder's exponent along a measure-preserving
    move is at most `1` in absolute value, the first difference of `-log` of the ladder's
    partition is at most its trajectory mean minus a fifth of its trajectory variance. -/
theorem neg_log_iterTrajPartition_sub_le_mean_sub_var {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V V' : Link4D Nc → G) {T : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hT : MeasurePreserving T (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hD1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r T V V' ω| ≤ 1) :
    -Real.log (iterTrajPartition G s aSeq β Nc r V') -
        -Real.log (iterTrajPartition G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r T V V') -
        trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r T V V') / 5 := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V) (iterTrajBoltzmann_pos G hs aSeq β Nc r V)
  obtain ⟨m', M', hW'⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V')
    (iterTrajBoltzmann_pos G hs aSeq β Nc r V')
  exact neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving (probHaar G) hW hW' hT
    hD1

/-- **`LTV4` (`neg_log_iterTrajPartition_secondDifference_le_mean_sub_var`).** THE SECOND
    DIFFERENCE OF THE LADDER'S PARTITION AT EVERY DEPTH, WITH THE VARIANCES KEPT: for three
    coarsest fields `V`, `Vp`, `Vm` and any two measure-preserving moves of the whole trajectory
    whose first differences are at most `1` in absolute value. -/
theorem neg_log_iterTrajPartition_secondDifference_le_mean_sub_var {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V Vp Vm : Link4D Nc → G) {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tm V Vm ω| ≤ 1) :
    -Real.log (iterTrajPartition G s aSeq β Nc r Vp) +
          -Real.log (iterTrajPartition G s aSeq β Nc r Vm) -
        2 * -Real.log (iterTrajPartition G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm) -
        (trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm)) / 5 := by
  have h1 := neg_log_iterTrajPartition_sub_le_mean_sub_var G hs aSeq β Nc r V Vp hTp hp1
  have h2 := neg_log_iterTrajPartition_sub_le_mean_sub_var G hs aSeq β Nc r V Vm hTm hm1
  linarith

/-- **`LTV4` (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var`).** THE SAME FOR
    THE EFFECTIVE WEIGHT OF THE COARSEST FIELD after `r` rungs. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V Vp Vm : Link4D Nc → G) {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tm V Vm ω| ≤ 1) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r Vp) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r Vm) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm) -
        (trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm)) / 5 := by
  rw [← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r Vp,
    ← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r Vm,
    ← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r V]
  exact neg_log_iterTrajPartition_secondDifference_le_mean_sub_var G hs aSeq β Nc r V Vp Vm
    hTp hTm hp1 hm1

/-- **`LTV5` (`trajVar_ge_patch_fluctuation`).** THE PATCH FLOOR ON THE LADDER: the trajectory
    variance of a measurable bounded function is at least the trajectory mean of its squared
    distance from its conditional mean over any patch of links of any levels. -/
theorem trajVar_ge_patch_fluctuation {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (B : Finset (TrajLink4D Nc r)) {Ψ : (TrajLink4D Nc r → G) → ℝ} {K : ℝ}
    (hΨm : Measurable Ψ) (hΨb : ∀ ω, |Ψ ω| ≤ K) :
    iterTrajExpect G s aSeq β Nc r V (fun ω ↦ (Ψ ω -
        condExpSub (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) B Ψ ω) ^ 2) ≤
      trajVar G s aSeq β Nc r V Ψ := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V) (iterTrajBoltzmann_pos G hs aSeq β Nc r V)
  exact gibbsVar_ge_gibbs_patch_fluctuation (probHaar G) hW B ⟨hΨm, hΨb⟩

/-- **`LTV5`
    (`neg_log_iterTrajPartition_secondDifference_le_mean_sub_patch_fluctuation`).** THE
    SOFTENING OF THE LADDER'S EFFECTIVE ACTION IS AT LEAST A FIFTH OF THE MEAN SQUARED
    FLUCTUATIONS OF THE TWO FIRST DIFFERENCES INSIDE ANY TWO PATCHES OF TRAJECTORY LINKS. -/
theorem neg_log_iterTrajPartition_secondDifference_le_mean_sub_patch_fluctuation {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V Vp Vm : Link4D Nc → G) {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tp V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tm V Vm ω| ≤ 1)
    (Bp Bm : Finset (TrajLink4D Nc r)) :
    -Real.log (iterTrajPartition G s aSeq β Nc r Vp) +
          -Real.log (iterTrajPartition G s aSeq β Nc r Vm) -
        2 * -Real.log (iterTrajPartition G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm) -
        (iterTrajExpect G s aSeq β Nc r V (fun ω ↦ (trajFirstDiff G s aSeq β Nc r Tp V Vp ω -
              condExpSub (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) Bp
                (trajFirstDiff G s aSeq β Nc r Tp V Vp) ω) ^ 2) +
          iterTrajExpect G s aSeq β Nc r V (fun ω ↦ (trajFirstDiff G s aSeq β Nc r Tm V Vm ω -
              condExpSub (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) Bm
                (trajFirstDiff G s aSeq β Nc r Tm V Vm) ω) ^ 2)) / 5 := by
  have hmeas : ∀ (V' : Link4D Nc → G) {T : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)},
      Measurable T → Measurable (trajFirstDiff G s aSeq β Nc r T V V') := fun V' T hTm' ↦
    (Real.measurable_log.comp (continuous_iterTrajBoltzmann G hs aSeq β Nc r V).measurable).sub
      ((Real.measurable_log.comp
        (continuous_iterTrajBoltzmann G hs aSeq β Nc r V').measurable).comp hTm')
  have h0 := neg_log_iterTrajPartition_secondDifference_le_mean_sub_var G hs aSeq β Nc r V Vp
    Vm hTp hTm hp1 hm1
  have hp := trajVar_ge_patch_fluctuation G hs aSeq β Nc r V Bp (hmeas Vp hTp.measurable) hp1
  have hm := trajVar_ge_patch_fluctuation G hs aSeq β Nc r V Bm (hmeas Vm hTm.measurable) hm1
  linarith

end Ladder

/-! ## Section 6 (`LTV6`). One rung: the fibre law is a Gibbs law -/

section OneRung

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **`LTV6` (`softFibreMean_eq_gibbs`).** The fibre mean under a weight `κ` is the Gibbs mean
    of the weight `wilsonBoltzmann4D * κ`. -/
theorem softFibreMean_eq_gibbs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (κ F : (Link4D N → G) → ℝ) :
    softFibreMean G s β κ F =
      Measure.gibbs (probHaar G) (fun U ↦ wilsonBoltzmann4D s β U * κ U) F := by
  have hZ : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  unfold softFibreMean ymExpect4D Measure.gibbs
  rw [div_div_div_cancel_right₀ hZ]
  simp only [mul_assoc]
  rfl

/-- **`LTV6` (`softFibreVar_eq_gibbsVar`).** The fibre variance under a continuous positive
    weight is the Gibbs variance of the weight `wilsonBoltzmann4D * κ`. -/
theorem softFibreVar_eq_gibbsVar {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ p : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hp : Continuous p) :
    softFibreVar G s β κ p =
      gibbsVar (probHaar G) (fun U ↦ wilsonBoltzmann4D s β U * κ U) p := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (W := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * κ U)
    ((continuous_wilsonBoltzmann4D G hs β).mul hκ)
    (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))
  obtain ⟨K, hK⟩ := exists_obs_of_continuous hp
  rw [gibbsVar_eq_gibbs_sq_sub_sq (probHaar G) hW hK, ← softFibreMean_eq_gibbs G hs β κ,
    ← softFibreMean_eq_gibbs G hs β κ]
  rfl

/-- **`LTV6` (`softFibreVar_ge_patch_fluctuation`).** THE PATCH FLOOR OF THE FIBRE VARIANCE: the
    fibre variance of a continuous function is at least the fibre mean of its squared distance
    from its conditional mean over any patch of fine links. -/
theorem softFibreVar_ge_patch_fluctuation {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ p : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hp : Continuous p) (B : Finset (Link4D N)) :
    softFibreMean G s β κ (fun U ↦ (p U -
        condExpSub (probHaar G) (fun U ↦ wilsonBoltzmann4D s β U * κ U) B p U) ^ 2) ≤
      softFibreVar G s β κ p := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (W := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * κ U)
    ((continuous_wilsonBoltzmann4D G hs β).mul hκ)
    (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))
  obtain ⟨K, hK⟩ := exists_obs_of_continuous hp
  rw [softFibreVar_eq_gibbsVar G hs β hκ hκpos hp, softFibreMean_eq_gibbs G hs β κ]
  exact gibbsVar_ge_gibbs_patch_fluctuation (probHaar G) hW B hK

/-- **`LTV6`
    (`stapled_integratedSlice_secondDifference_le_mean_sub_patch_fluctuation_of_transMove`).**
    THE SOFTENING OF THE INTEGRATED SLICE IS AT LEAST A FIFTH OF THE MEAN SQUARED FLUCTUATIONS
    OF THE TWO FIRST DIFFERENCES INSIDE ANY TWO PATCHES OF FINE LINKS: root 1025's inequality
    with the fibre variances replaced by their patch floors. -/
theorem stapled_integratedSlice_secondDifference_le_mean_sub_patch_fluctuation_of_transMove
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G)
    (hp1 : ∀ U, |transFirstDiff R hNf a β σ₀ W V U| ≤ 1)
    (hm1 : ∀ U, |transFirstDiff R hNf a β σ₀ W⁻¹ V U| ≤ 1) (Bp Bm : Finset (Link4D Nf)) :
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
        (softFibreMean G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (fun U ↦ (transFirstDiff R hNf a β σ₀ W V U -
              condExpSub (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
                stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V) Bp
                (transFirstDiff R hNf a β σ₀ W V) U) ^ 2) +
          softFibreMean G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (fun U ↦ (transFirstDiff R hNf a β σ₀ W⁻¹ V U -
              condExpSub (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
                stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V) Bm
                (transFirstDiff R hNf a β σ₀ W⁻¹ V) U) ^ 2)) / 5 := by
  have hs := continuous_charPlaq G R
  have hκ := continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have h0 := stapled_integratedSlice_secondDifference_le_mean_sub_var_of_transMove G R hNf a β
    σ₀ W V hp1 hm1
  have hp := softFibreVar_ge_patch_fluctuation G hs β hκ hκpos
    (continuous_transFirstDiff R hNf a β σ₀ W V) Bp
  have hm := softFibreVar_ge_patch_fluctuation G hs β hκ hκpos
    (continuous_transFirstDiff R hNf a β σ₀ W⁻¹ V) Bm
  linarith

end OneRung

end

end Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
