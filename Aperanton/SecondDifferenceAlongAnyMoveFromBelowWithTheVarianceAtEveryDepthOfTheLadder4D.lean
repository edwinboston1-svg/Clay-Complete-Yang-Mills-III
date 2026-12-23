/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D
import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D
/-!
# The second difference along any move from below, with the variance, at every depth of the ladder

Namespace
`Aperanton.SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The Gibbs mean `Measure.gibbs` and the Gibbs variance `gibbsVar` of a weight on a finite
product; the ladder's partition `iterTrajPartition`, its effective weight
`iterStapledBoltzmann4D`, its mean `iterTrajExpect`, its variance `trajVar`, its first
difference `trajFirstDiff` and its composite transported move `ladderMove` (roots 1026, 1027);
the fibre mean and variance `softFibreMean`, `softFibreVar`, the stapled kernel and the first
difference `transFirstDiff` of one rung (root 1025); the upper side with the sharp constant
(root 1028); `exp_le_one_add_id_add_half_sq_exp_abs` (root 729).

## What it proves

1. `gibbs_sub_half_exp_mul_gibbsVar_le_neg_log_gibbs_exp_neg`: THE CUMULANT FROM BELOW. For a
   measurable `D` with `|D| ≤ δ`, under any Gibbs weight on any finite product:
   `E[D] - (exp (2 δ) / 2) Var(D) ≤ -log E[exp (-D)]`.
2. `gibbs_sub_var_le_neg_log_integral_sub_of_measurePreserving`,
   `gibbs_sub_var_le_neg_log_integral_secondDifference_of_measurePreserving`: ONE MOVE AND TWO
   MOVES of a finite product, from below: when the first difference `log W - log (W' ∘ T)` is
   at most `δ` in absolute value, the first difference of `-log ∫` is at least its Gibbs mean
   minus `exp (2 δ) / 2` times its Gibbs variance; the second difference along two moves is at
   least the two means minus `exp (2 δ) / 2` times the two variances.
3. `mean_sub_var_le_neg_log_iterTrajPartition_secondDifference`: THE LADDER AT EVERY DEPTH,
   FROM BELOW: for every number of rungs, every sharpness sequence, every coupling, three
   coarsest fields and any two measure-preserving moves of the whole trajectory whose first
   differences are at most `δ` in absolute value, the second difference of `-log` of the
   ladder's partition is at least the two trajectory means of the first differences minus
   `exp (2 δ) / 2` times their two trajectory variances.
4. `mean_sub_var_le_neg_log_iterStapledBoltzmann4D_secondDifference_of_ladderMove`: the same
   for the effective weight of the coarsest field along a coarse field `W₀`, the whole ladder
   co-moving.
5. `neg_log_iterStapledBoltzmann4D_secondDifference_two_sided_of_ladderMove`: THE TWO SIDES
   TOGETHER: for `δ ≤ 1 / 2` the second difference of the effective action of the coarsest
   field along `W₀` lies between the two trajectory means minus `exp (2 δ) / 2` times the two
   trajectory variances and the two trajectory means minus `(1 / 2 - δ)` times them.
6. `mean_sub_var_le_stapled_integratedSlice_secondDifference_of_transMove`: ONE RUNG, FROM
   BELOW: the second difference of the integrated slice along a coarse field, the fine field
   moved by the transported move, is at least the fibre means of the two first differences
   minus `exp (2 δ) / 2` times their fibre variances.

## The row

Roots 1025 to 1028 hold the second difference of the integrated slice and of the ladder's
effective action along measure-preserving moves from ABOVE, with the variance of the first
difference kept (`≤ E[D_+] + E[D_-] - (1 / 2 - δ) (Var(D_+) + Var(D_-))`). Here it is held
from BELOW with the constant `exp (2 δ) / 2`. The ladder of every depth is ONE integral over
the trajectory (root 1026), so the two sides hold at every depth with no induction on the
levels: no factor and no additive term of a level enters. As the turn tends to the unit both
constants tend to `1 / 2`, and the two sides read the mean of the second derivative of the
whole exponent along the move minus the variance of its first derivative (root 995's value at
one rung), with no derivative taken. What a bound from below of the stiffness of the effective
action of a depth takes after this: a bound from below of the trajectory mean of the two first
differences, and a bound from above of their two trajectory variances.

## The field it works towards

The lower half of part (d1) of the rung theorem at every rung (the plan of the seven
statements, section 3): the stiffness from below of the effective weight of every level, which
the fields `hrung`, `hpos`, `hneg` of root 2215 ask at the rungs below the top (the moment
clause of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem,
root 1594).

## The constant at the values its hypotheses force

`exp (2 δ) / 2` reads `1.3591` at `δ = 1 / 2`, `0.6107` at `δ = 1 / 10` and `0.5101` at
`δ = 1 / 100`; the constant of the upper side reads `0`, `0.4`, `0.49` there. The hypothesis
bounds the first difference of the whole exponent at every point of the trajectory space: it
is a sum over the moved links of every level, so on a fixed box it holds for turns near the
unit, and the two sides are statements on the second difference at such turns.

## The controls

For a constant `D` both sides of 1 are equal. Desk computation, not in the kernel: for the
law with `D = -1 / 2` at the weight `1 / 10` and `D = 1 / 18` at the weight `9 / 10` (mean
zero, variance `1 / 36`), `-log E[exp (-D)] = -0.01611`, below `-Var(D) / 2 = -0.01389` and
above `-(exp 1 / 2) Var(D) = -0.03775`: the statement 1 with the constant `1 / 2` fails.

## The names it supplies

`gibbs_sub_half_exp_mul_gibbsVar_le_neg_log_gibbs_exp_neg`;
`gibbs_sub_var_le_neg_log_integral_sub_of_measurePreserving`;
`gibbs_sub_var_le_neg_log_integral_secondDifference_of_measurePreserving`;
`mean_sub_var_le_neg_log_iterTrajPartition_secondDifference`;
`mean_sub_var_le_neg_log_iterStapledBoltzmann4D_secondDifference_of_ladderMove`;
`neg_log_iterStapledBoltzmann4D_secondDifference_two_sided_of_ladderMove`;
`mean_sub_var_le_stapled_integratedSlice_secondDifference_of_transMove`.

## The domain of the statements

1, 2: every finite index set, every probability measure, every weight between two positive
bounds, every `δ`. 3 to 5: every compact second countable Hausdorff group, every continuous
plaquette function, every sharpness sequence, every coupling, every coarsest box, every depth.
6: the character of a continuous unitary representation on every doubled torus.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D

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
open Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

noncomputable section

/-! ## Section 1 (`SVB1`). The cumulant from below, under any Gibbs weight -/

section Abstract

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]

/-- **`SVB1` (`gibbs_sub_half_exp_mul_gibbsVar_le_neg_log_gibbs_exp_neg`).** THE CUMULANT FROM
    BELOW: for a measurable `D` with `|D| ≤ δ`, under any Gibbs weight,
    `E[D] - (exp (2 δ) / 2) Var(D) ≤ -log E[exp (-D)]`. -/
theorem gibbs_sub_half_exp_mul_gibbsVar_le_neg_log_gibbs_exp_neg {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Measure.Weight W m M) {D : (S → G) → ℝ} (hDm : Measurable D) {δ : ℝ}
    (hD : ∀ ω, |D ω| ≤ δ) :
    Measure.gibbs μ W D - Real.exp (2 * δ) / 2 * gibbsVar μ W D ≤
      -Real.log (Measure.gibbs μ W (fun ω ↦ Real.exp (-D ω))) := by
  classical
  have hDo : Measure.Obs D δ := ⟨hDm, hD⟩
  have hE : Measure.Obs (fun ω ↦ Real.exp (-D ω)) (Real.exp δ) :=
    ⟨Real.measurable_exp.comp hDm.neg, fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD ω)).1])⟩
  have hv_def : gibbsVar μ W D =
      Measure.gibbs μ W (fun ω ↦ (D ω - Measure.gibbs μ W D) ^ 2) := rfl
  have hc0 : 0 ≤ Real.exp (2 * δ) / 2 := by positivity
  set mD : ℝ := Measure.gibbs μ W D with hmD
  set A : ℝ := Measure.gibbs μ W (fun ω ↦ Real.exp (-D ω)) with hA
  set v : ℝ := gibbsVar μ W D with hv
  set c : ℝ := Real.exp (2 * δ) / 2 with hc
  have hm1 : |mD| ≤ δ := Measure.abs_gibbs_le (μ := μ) hW hDo δ hD
  have hXo : Measure.Obs (fun ω : S → G ↦ (D ω - mD) ^ 2) _ :=
    obs_sq (obs_sub hDo (obs_const (S := S) (G := G) mD))
  have hX : ∀ ω : S → G, |D ω - mD| ≤ 2 * δ := fun ω ↦ by
    have h1 := abs_le.mp (hD ω)
    have h2 := abs_le.mp hm1
    rw [abs_le]
    constructor <;> linarith
  have hP : Measure.Obs (fun ω : S → G ↦
      1 + mD + (-1 * D ω + c * (D ω - mD) ^ 2)) _ :=
    obs_add (obs_const (S := S) (G := G) (1 + mD))
      (obs_add (obs_smul (-1) hDo) (obs_smul c hXo))
  have hR : Measure.Obs (fun ω : S → G ↦ Real.exp mD * Real.exp (-D ω)) _ :=
    obs_smul (Real.exp mD) hE
  have hpt : ∀ ω : S → G, 0 ≤ (1 + mD + (-1 * D ω + c * (D ω - mD) ^ 2)) -
      Real.exp mD * Real.exp (-D ω) := fun ω ↦ by
    have hb := exp_le_one_add_id_add_half_sq_exp_abs (-(D ω - mD))
    have hexp : Real.exp (-(D ω - mD)) = Real.exp mD * Real.exp (-D ω) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have habs : Real.exp |-(D ω - mD)| ≤ Real.exp (2 * δ) := by
      rw [abs_neg]
      exact Real.exp_le_exp.mpr (hX ω)
    have hsq : (-(D ω - mD)) ^ 2 / 2 * Real.exp |-(D ω - mD)| ≤ c * (D ω - mD) ^ 2 := by
      have h1 : (-(D ω - mD)) ^ 2 / 2 * Real.exp |-(D ω - mD)| ≤
          (-(D ω - mD)) ^ 2 / 2 * Real.exp (2 * δ) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      have h2 : (-(D ω - mD)) ^ 2 / 2 * Real.exp (2 * δ) = c * (D ω - mD) ^ 2 := by
        rw [hc]
        ring
      linarith
    rw [← hexp]
    linarith
  have hmono : Measure.gibbs μ W (fun ω ↦ Real.exp mD * Real.exp (-D ω)) ≤
      Measure.gibbs μ W (fun ω ↦ 1 + mD + (-1 * D ω + c * (D ω - mD) ^ 2)) := by
    have h := gibbs_nonneg (μ := μ) hW (obs_sub hP hR) hpt
    rw [Measure.gibbs_sub (μ := μ) hW hP hR] at h
    linarith
  have e1 : Measure.gibbs μ W (fun ω ↦ 1 + mD + (-1 * D ω + c * (D ω - mD) ^ 2)) =
      1 + mD + (-1 * mD + c * v) := by
    rw [gibbs_add hW (obs_const (S := S) (G := G) (1 + mD))
        (obs_add (obs_smul (-1) hDo) (obs_smul c hXo)),
      gibbs_add hW (obs_smul (-1) hDo) (obs_smul c hXo),
      gibbs_const μ hW (1 + mD), gibbs_smul (μ := μ) (-1) W D,
      gibbs_smul (μ := μ) c W (fun ω ↦ (D ω - mD) ^ 2)]
    rfl
  have e2 : Measure.gibbs μ W (fun ω ↦ Real.exp mD * Real.exp (-D ω)) = Real.exp mD * A :=
    gibbs_smul (μ := μ) (Real.exp mD) W (fun ω ↦ Real.exp (-D ω))
  rw [e1, e2] at hmono
  have hA_pos : 0 < A :=
    lt_of_lt_of_le (Real.exp_pos (-δ))
      (Measure.le_gibbs_of_le (μ := μ) hW hE (Real.exp (-δ)) fun ω ↦
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD ω)).2]))
  have hle : Real.exp mD * A ≤ Real.exp (c * v) := by
    have h := Real.add_one_le_exp (c * v)
    linarith
  have hlog : mD + Real.log A ≤ c * v := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos mD) hA_pos) hle
    rw [Real.log_mul (Real.exp_pos mD).ne' hA_pos.ne', Real.log_exp, Real.log_exp] at h
    exact h
  linarith

/-- **`SVB2` (`gibbs_sub_var_le_neg_log_integral_sub_of_measurePreserving`).** ONE MOVE, FROM
    BELOW: when the first difference `log W - log (W' ∘ T)` is at most `δ` in absolute value,
    the first difference of `-log ∫` is at least its Gibbs mean minus `exp (2 δ) / 2` times its
    Gibbs variance. -/
theorem gibbs_sub_var_le_neg_log_integral_sub_of_measurePreserving {W W' : (S → G) → ℝ}
    {m M m' M' : ℝ} (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    {T : (S → G) → (S → G)}
    (hT : MeasurePreserving T (Measure.conf μ) (Measure.conf μ)) {δ : ℝ}
    (hD : ∀ ω, |Real.log (W ω) - Real.log (W' (T ω))| ≤ δ) :
    Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (W' (T ω))) -
        Real.exp (2 * δ) / 2 *
          gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (W' (T ω))) ≤
      -Real.log (∫ ω, W' ω ∂(Measure.conf μ)) - -Real.log (∫ ω, W ω ∂(Measure.conf μ)) := by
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
  have hcum := gibbs_sub_half_exp_mul_gibbsVar_le_neg_log_gibbs_exp_neg μ hW hDm hD
  linarith

/-- **`SVB2` (`gibbs_sub_var_le_neg_log_integral_secondDifference_of_measurePreserving`).** TWO
    MOVES, FROM BELOW. -/
theorem gibbs_sub_var_le_neg_log_integral_secondDifference_of_measurePreserving
    {W Wp Wm : (S → G) → ℝ} {m M mp Mp mm Mm : ℝ} (hW : Measure.Weight W m M)
    (hWp : Measure.Weight Wp mp Mp) (hWm : Measure.Weight Wm mm Mm)
    {Tp Tm : (S → G) → (S → G)}
    (hTp : MeasurePreserving Tp (Measure.conf μ) (Measure.conf μ))
    (hTm : MeasurePreserving Tm (Measure.conf μ) (Measure.conf μ)) {δ : ℝ}
    (hp : ∀ ω, |Real.log (W ω) - Real.log (Wp (Tp ω))| ≤ δ)
    (hm : ∀ ω, |Real.log (W ω) - Real.log (Wm (Tm ω))| ≤ δ) :
    Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (Wp (Tp ω))) +
        Measure.gibbs μ W (fun ω ↦ Real.log (W ω) - Real.log (Wm (Tm ω))) -
        Real.exp (2 * δ) / 2 *
          (gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (Wp (Tp ω))) +
            gibbsVar μ W (fun ω ↦ Real.log (W ω) - Real.log (Wm (Tm ω)))) ≤
      -Real.log (∫ ω, Wp ω ∂(Measure.conf μ)) + -Real.log (∫ ω, Wm ω ∂(Measure.conf μ)) -
        2 * -Real.log (∫ ω, W ω ∂(Measure.conf μ)) := by
  have h1 := gibbs_sub_var_le_neg_log_integral_sub_of_measurePreserving μ hW hWp hTp hp
  have h2 := gibbs_sub_var_le_neg_log_integral_sub_of_measurePreserving μ hW hWm hTm hm
  linarith

end Abstract

/-! ## Section 2 (`SVB3`). The ladder at every depth -/

section Ladder

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **`SVB3` (`mean_sub_var_le_neg_log_iterTrajPartition_secondDifference`).** THE SECOND
    DIFFERENCE OF THE LADDER'S PARTITION AT EVERY DEPTH, FROM BELOW: for three coarsest fields
    and any two measure-preserving moves of the whole trajectory whose first differences are at
    most `δ` in absolute value. -/
theorem mean_sub_var_le_neg_log_iterTrajPartition_secondDifference {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V Vp Vm : Link4D Nc → G) {Tp Tm : (TrajLink4D Nc r → G) → (TrajLink4D Nc r → G)}
    (hTp : MeasurePreserving Tp (trajHaar4D G Nc r) (trajHaar4D G Nc r))
    (hTm : MeasurePreserving Tm (trajHaar4D G Nc r) (trajHaar4D G Nc r)) {δ : ℝ}
    (hp : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tp V Vp ω| ≤ δ)
    (hm : ∀ ω, |trajFirstDiff G s aSeq β Nc r Tm V Vm ω| ≤ δ) :
    iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
          iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm) -
        Real.exp (2 * δ) / 2 *
          (trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tp V Vp) +
            trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r Tm V Vm)) ≤
      -Real.log (iterTrajPartition G s aSeq β Nc r Vp) +
          -Real.log (iterTrajPartition G s aSeq β Nc r Vm) -
        2 * -Real.log (iterTrajPartition G s aSeq β Nc r V) := by
  obtain ⟨m, M, hW⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V) (iterTrajBoltzmann_pos G hs aSeq β Nc r V)
  obtain ⟨mp, Mp, hWp⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r Vp)
    (iterTrajBoltzmann_pos G hs aSeq β Nc r Vp)
  obtain ⟨mm, Mm, hWm⟩ := exists_weight_of_continuous_pos
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r Vm)
    (iterTrajBoltzmann_pos G hs aSeq β Nc r Vm)
  exact gibbs_sub_var_le_neg_log_integral_secondDifference_of_measurePreserving (probHaar G)
    hW hWp hWm hTp hTm hp hm

/-- **`SVB3` (`mean_sub_var_le_neg_log_iterStapledBoltzmann4D_secondDifference_of_ladderMove`).**
    THE SECOND DIFFERENCE OF THE EFFECTIVE ACTION OF THE COARSEST FIELD ALONG A COARSE FIELD
    `W₀`, AT EVERY DEPTH, THE WHOLE LADDER CO-MOVING, FROM BELOW. -/
theorem mean_sub_var_le_neg_log_iterStapledBoltzmann4D_secondDifference_of_ladderMove
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4)) (W₀ V : Link4D Nc → G) {δ : ℝ}
    (hp : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω| ≤ δ)
    (hm : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω| ≤ δ) :
    iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) -
        Real.exp (2 * δ) / 2 * (trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹))) ≤
      -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀)) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀⁻¹)) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) := by
  have h := mean_sub_var_le_neg_log_iterTrajPartition_secondDifference G hs aSeq β Nc r
    V (V * W₀) (V * W₀⁻¹) (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀)
    (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀⁻¹) hp hm
  rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r (V * W₀),
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r (V * W₀⁻¹),
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r V] at h
  exact h

/-- **`SVB3` (`neg_log_iterStapledBoltzmann4D_secondDifference_two_sided_of_ladderMove`).** THE
    TWO SIDES TOGETHER, AT EVERY DEPTH: with first differences at most `δ ≤ 1 / 2`, the second
    difference of the effective action of the coarsest field along `W₀` lies between the two
    trajectory means minus `exp (2 δ) / 2` times the two trajectory variances and the two
    trajectory means minus `(1 / 2 - δ)` times the two trajectory variances. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_two_sided_of_ladderMove
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4)) (W₀ V : Link4D Nc → G) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hp : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω| ≤ δ)
    (hm : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω| ≤ δ) :
    iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) -
        Real.exp (2 * δ) / 2 * (trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹))) ≤
      -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀)) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀⁻¹)) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) ∧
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
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹))) :=
  ⟨mean_sub_var_le_neg_log_iterStapledBoltzmann4D_secondDifference_of_ladderMove G hs aSeq β Nc r
      σ₀ W₀ V hp hm,
    neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_var_of_ladderMove G hs aSeq
      β Nc r σ₀ W₀ V hδ0 hδ hp hm⟩

end Ladder

/-! ## Section 3 (`SVB4`). One rung -/

section OneRung

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- `-log` of Wilson's mean of a positive continuous weight is `-log` of the integral of the
    weight times Wilson's weight, plus the logarithm of the partition function. -/
private lemma neg_log_ymExpect4D_eq_integral {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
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

/-- **`SVB4` (`mean_sub_var_le_stapled_integratedSlice_secondDifference_of_transMove`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W`, THE FINE FIELD MOVED BY
    THE TRANSPORTED MOVE, FROM BELOW: at least the fibre means of the two first differences
    minus `exp (2 δ) / 2` times their fibre variances, when the two first differences are at
    most `δ` in absolute value. -/
theorem mean_sub_var_le_stapled_integratedSlice_secondDifference_of_transMove
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) {δ : ℝ}
    (hp : ∀ U, |transFirstDiff R hNf a β σ₀ W V U| ≤ δ)
    (hm : ∀ U, |transFirstDiff R hNf a β σ₀ W⁻¹ V U| ≤ δ) :
    softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W V) +
        softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W⁻¹ V) -
        Real.exp (2 * δ) / 2 * (softFibreVar G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W V) +
          softFibreVar G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W⁻¹ V)) ≤
      -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) := by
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
  have h := gibbs_sub_var_le_neg_log_integral_secondDifference_of_measurePreserving
    (probHaar G) hW hWp hWm (measurePreserving_transMove_linkHaar4D G hNf σ₀ W)
    (measurePreserving_transMove_linkHaar4D G hNf σ₀ W⁻¹) hp hm
  rw [neg_log_ymExpect4D_eq_integral G hs β (hκc (V * W)) (hκpos (V * W)),
    neg_log_ymExpect4D_eq_integral G hs β (hκc (V * W⁻¹)) (hκpos (V * W⁻¹)),
    neg_log_ymExpect4D_eq_integral G hs β (hκc V) (hκpos V),
    softFibreMean_eq_gibbs G hs β, softFibreMean_eq_gibbs G hs β,
    softFibreVar_eq_gibbsVar G hs β (hκc V) (hκpos V)
      (continuous_transFirstDiff R hNf a β σ₀ W V),
    softFibreVar_eq_gibbsVar G hs β (hκc V) (hκpos V)
      (continuous_transFirstDiff R hNf a β σ₀ W⁻¹ V)]
  have h' : Measure.gibbs (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W V) +
        Measure.gibbs (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W⁻¹ V) -
        Real.exp (2 * δ) / 2 *
          (gibbsVar (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W V) +
          gibbsVar (probHaar G) (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W⁻¹ V)) ≤
      -Real.log (∫ U, wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W)
            ∂(Measure.conf (probHaar G))) +
        -Real.log (∫ U, wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹)
            ∂(Measure.conf (probHaar G))) -
        2 * -Real.log (∫ U, wilsonBoltzmann4D (charPlaq G R) β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V
            ∂(Measure.conf (probHaar G))) := h
  linarith

end OneRung

end

end Aperanton.SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D
