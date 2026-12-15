/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogBlock
import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
import Aperanton.DressedBlockedTheory4D

/-!
# One blocking step of the stapled weight: the logarithm of the integrated fibre to second order

Namespace `Aperanton.WilsonStepControl`.

## What it proves
For a continuous unitary representation `R`, a stiffness `a`, a continuous positive weight `W`
on the fine fields and coarse fields `V`, `V'`, with `fibre R a W V` the stapled kernel at `V`
times `W`, `pushLog R a W V` the logarithm of its integral, `score R a V V'` the change of the
stapled link actions from `V` to `V'`, `size R a v w = |a| ‖1‖ ‖ρ (v⁻¹ w) - 1‖` and
`budget R a V V' = ∑ e, size R a (V e) (V' e)`:
* `fibre_weight`, `score_obs`, `tilt_score`: the fibre is a weight; the score is an observable
  bounded by the budget; the fibre at `V'` is the fibre at `V` tilted by the score.
* `pushLog_taylor`:
  `|pushLog R a W V' - pushLog R a W V - prediction R a W V V'| ≤ (budget R a V V') ^ 3 / 2`,
  where `prediction` is the mean of the score plus half its variance under the fibre at `V`.
* `pushLog_mixed`, `iterated_mixed`: for two different coarse links `e ≠ l` and group
  elements `g`, `h`, the mixed difference of `pushLog`, and of the logarithm of the iterated
  stapled weight at every depth `r + 1`, over the changes `V e ↦ g` and `V l ↦ h` is at most
  `size R a (V e) g * size R a (V l) h` in absolute value.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.Measure
namespace Aperanton.WilsonStepControl
noncomputable section

open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.DressedBlockedTheory4D
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable {Nf Nc : Fin 4 → ℕ} [∀ i, NeZero (Nf i)] [∀ i, NeZero (Nc i)]
variable (R : ContUnitaryRep G d) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
  (V V' : Link4D Nc → G)

def fibre (U : Link4D Nf → G) : ℝ :=
  stapledBlockKer G (charPlaq G R) a U V * W U

def pushLog (V : Link4D Nc → G) : ℝ :=
  Real.log (stepStapledWeight G (charPlaq G R) a W V)

def score (U : Link4D Nf → G) : ℝ :=
  ∑ e, (stapledLinkAct (charPlaq G R) a U e (V' e) - stapledLinkAct (charPlaq G R) a U e (V e))

def size (v w : G) :=
  |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ (v⁻¹ * w) - 1))

def budget := ∑ e, size R a (V e) (V' e)

theorem fibre_weight (hw : Continuous W) (hp : ∀ U, 0 < W U) :
    ∃ m M, Weight (fibre R a W V) m M :=
  weight_of_continuous_pos
    ((continuous_stapledBlockKer_left G (continuous_charPlaq G R) a V).mul hw)
    (fun U ↦ mul_pos (stapledBlockKer_pos G (continuous_charPlaq G R) a U V) (hp U))

lemma act_size (e : Link4D Nc) (v w : G) (U : Link4D Nf → G) :
    |stapledLinkAct (charPlaq G R) a U e w - stapledLinkAct (charPlaq G R) a U e v| ≤
      size R a v w := by
  apply abs_stapledLinkAct_sub_le
  intro h
  have hh := abs_charPlaq_mul_sub_le_frobNorm R (h*v) (v⁻¹*w)
  rwa [mul_assoc h, mul_inv_cancel_left] at hh

theorem score_obs : Obs (score (Nf := Nf) R a V V') (budget R a V V') := by
  have hc : Continuous (score (Nf := Nf) R a V V') :=
    continuous_finsetSum _ fun e _ ↦
      (continuous_stapledLinkAct_fineField (continuous_charPlaq G R) a e (V' e)).sub
      (continuous_stapledLinkAct_fineField (continuous_charPlaq G R) a e (V e))
  exact ⟨hc.measurable, fun U ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e _ ↦ act_size R a e (V e) (V' e) U)⟩

theorem tilt_score :
    tiltW (fibre R a W V) (score R a V V') 1 = fibre R a W V' := by
  funext U
  unfold tiltW fibre score
  rw [stapledBlockKer_eq_mul_exp_sum_at G (continuous_charPlaq G R) a U V V', one_mul]
  ring

def prediction :=
  Aperanton.Measure.gibbs (probHaar G) (fibre R a W V) (score R a V V') +
    (1/2:ℝ) * cov (probHaar G) (fibre R a W V) (score R a V V') (score R a V V')

theorem pushLog_taylor (hw : Continuous W) (hp : ∀ U, 0 < W U) :
    |pushLog R a W V' - pushLog R a W V - prediction R a W V V'| ≤ (budget R a V V')^3/2 := by
  obtain ⟨m,M,hm⟩ := fibre_weight R a W V hw hp
  have h := logZ_taylor (probHaar G) hm (score_obs R a V V')
  rw [tilt_score] at h
  unfold prediction
  rw [← sub_sub]
  exact h

def jump (e : Link4D Nc) (v w : G) (U : Link4D Nf → G) :=
  stapledLinkAct (charPlaq G R) a U e w - stapledLinkAct (charPlaq G R) a U e v

theorem jump_obs (e : Link4D Nc) (v w : G) :
    Obs (jump (Nf := Nf) R a e v w) (size R a v w) :=
  ⟨((continuous_stapledLinkAct_fineField (continuous_charPlaq G R) a e w).sub
    (continuous_stapledLinkAct_fineField (continuous_charPlaq G R) a e v)).measurable,
    act_size R a e v w⟩

lemma tilt_jump (e : Link4D Nc) (g : G) :
    tiltW (fibre R a W V) (jump R a e (V e) g) 1 =
      fibre R a W (Function.update V e g) := by
  funext U
  unfold tiltW fibre jump
  rw [stapledBlockKer_update G (continuous_charPlaq G R) a,
    linkKerRatio_eq_exp_sub G (continuous_charPlaq G R), one_mul]
  ring

theorem pushLog_mixed (hw : Continuous W) (hp : ∀ U, 0 < W U)
    {e l : Link4D Nc} (hne : l ≠ e) (g h : G) :
    |(pushLog R a W (Function.update (Function.update V e g) l h) -
      pushLog R a W (Function.update V l h)) -
      (pushLog R a W (Function.update V e g) - pushLog R a W V)| ≤
      size R a (V e) g * size R a (V l) h := by
  obtain ⟨m,M,hm⟩ := fibre_weight R a W V hw hp
  have hh := logZ_rectangle (probHaar G) hm (jump_obs R a e (V e) g) (jump_obs R a l (V l) h)
  have h2 := tilt_jump R a W (Function.update V e g) l h
  rw [Function.update_of_ne hne] at h2
  rw [tilt_jump, h2, tilt_jump] at hh
  exact hh

theorem iterated_mixed (aSeq : ℕ → ℝ) (β : ℝ) (r : ℕ)
    {e l : Link4D Nc} (hne : l ≠ e) (g h : G) :
    let E := fun Y ↦ Real.log (iterStapledBoltzmann4D G (charPlaq G R) aSeq β Nc (r+1) Y)
    |(E (Function.update (Function.update V e g) l h) - E (Function.update V l h)) -
      (E (Function.update V e g) - E V)| ≤
      size R (aSeq 0) (V e) g * size R (aSeq 0) (V l) h := by
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G (charPlaq G R) aSeq β Nc r]
  exact pushLog_mixed R (aSeq 0) _ V
    (continuous_ladderUpperWeight G (continuous_charPlaq G R) aSeq β Nc r)
    (fun U ↦ ladderUpperWeight_pos G (continuous_charPlaq G R) aSeq β Nc r U) hne g h

end
end Aperanton.WilsonStepControl
