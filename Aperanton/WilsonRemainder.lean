/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonBlock
import Aperanton.SquareDeficitThirdOrderAndFrames4D
import Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D

/-!
# The top remainder of a ladder under a change of the coarse field

Namespace `Aperanton.WilsonStepControl`.

## What it proves
* `action_taylor`: for a faithful carrier `F`, coarse fields `V`, `V'` whose unitary fields
  are related by a right exponential of a skew-Hermitian field `X`,
  `|S_β (V') - S_β (V) + β ∑ p, plaqTaylor F V X p| ≤ |β| ∑ p, plaqError X p`, with `S_β` the
  Wilson action, `plaqTaylor` the first order and half the three second-order channels of
  root 1332, and `plaqError X p = (√d / 6) (∑ k, ‖X (e_k)‖)³` the bound of root 1345.
* `top_step`: with `T` the top remainder `topRungRemainder` at the rung `r`,
  `|T V' - T V - (topPrediction … V V' - (S_βc (V') - S_βc (V)))| ≤ (budget R (aSeq r) V V')³ / 2`.
* `top_step_curved`: under the relation of `action_taylor`,
  `|T V' - T V - (topPrediction … V V' + βc ∑ p, plaqTaylor F V X p)|` is at most
  `(budget …)³ / 2 + |βc| ∑ p, plaqError X p`.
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

open scoped Matrix
open Matrix
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.SquareDeficitThirdOrderAndFrames4D
open Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (F : FaithfulGaugeCarrier G d)

lemma trace_plaquette (V : Link4D N → G) (p : Plaquette4D N) :
    (Matrix.trace (plaquetteHolonomy4D (carrierLinkUnitary F V) p).1).re =
      charPlaq G F.rep (plaquetteHolonomy4D V p) := by
  change _ = (F.rep.ρ (plaquetteHolonomy4D V p)).trace.re
  simp only [plaquetteHolonomy4D, F.rep.ρ_mul, ρ_inv_eq_conjTranspose]
  rfl

def plaqTaylor (V : Link4D N → G) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :=
  let U := carrierLinkUnitary F V
  frobInner (plaqCovCurlExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1) +
    (1/2:ℝ) * (wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p + wilsonPlaqQuadPara U X p)

def plaqError (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :=
  (Real.sqrt (d : ℝ) / 6) * (∑ k : Fin 4, frobNorm (X (plaqFourLinks4D p k))) ^ 3

theorem action_taylor (β : ℝ) (V V' : Link4D N → G)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    (hm : carrierLinkUnitary F V' = rightExpLinkField (carrierLinkUnitary F V) X hX 1) :
    |wilsonAction4D (charPlaq G F.rep) β V' - wilsonAction4D (charPlaq G F.rep) β V +
      β * ∑ p, plaqTaylor F V X p| ≤ |β| * ∑ p, plaqError X p := by
  have hz : rightExpLinkField (carrierLinkUnitary F V) X hX 0 = carrierLinkUnitary F V := by
    funext e
    have he : expUnitary ((0:ℝ) • X e) (skew_real_smul 0 (hX e)) = 1 := by
      apply Subtype.ext
      change NormedSpace.exp ((0:ℝ) • X e) = (1 : Matrix (Fin d) (Fin d) ℂ)
      rw [zero_smul, NormedSpace.exp_zero]
    simp only [rightExpLinkField, he, mul_one]
  unfold wilsonAction4D
  rw [← mul_sub, ← mul_add, abs_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (abs_nonneg _)
  intro p _
  have h := wilsonPlaqDeficit_cubic_remainder_le (carrierLinkUnitary F V) X hX p
  unfold wilsonPlaqDeficitCurve at h
  rw [← hm, hz, trace_plaquette, trace_plaquette] at h
  dsimp only [plaqTaylor, plaqError]
  rw [← abs_neg]
  convert h using 2
  ring

variable (aSeq : ℕ → ℝ) (βf βc : ℝ) (Nc : Fin 4 → ℕ) [∀ i, NeZero (Nc i)] (r : ℕ)
  (V V' : Link4D (scaleBox4D r Nc) → G)

def topPrediction (R : ContUnitaryRep G d) (aSeq : ℕ → ℝ) (βf : ℝ)
    (Nc : Fin 4 → ℕ) [∀ i, NeZero (Nc i)] (r : ℕ)
    (V V' : Link4D (scaleBox4D r Nc) → G) :=
  prediction (Nf := scaleBox4D (r+1) Nc) R (aSeq r)
    (wilsonBoltzmann4D (charPlaq G R) βf) V V'

theorem top_step (R : ContUnitaryRep G d) :
    let s := charPlaq G R
    let T := topRungRemainder s aSeq βf βc Nc r
    |T V' - T V - (topPrediction R aSeq βf Nc r V V' -
      (wilsonAction4D s βc V' - wilsonAction4D s βc V))| ≤
      (budget R (aSeq r) V V')^3/2 := by
  simp only [topRungRemainder, wilsonBoltzmann4D, Real.log_exp]
  rw [show ∀ x y z w t : ℝ, x - y - (z - w) - (t - (y - w)) = x - z - t by intros; ring]
  exact pushLog_taylor (Nf := scaleBox4D (r+1) Nc) R (aSeq r)
    (wilsonBoltzmann4D (charPlaq G R) βf) V V'
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G R) βf)
    (fun U ↦ Real.exp_pos _)

/-- All fine fields are integrated. The endpoint relation only specifies the coarse move. -/
theorem top_step_curved (X : Link4D (scaleBox4D r Nc) → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ e, (X e)ᴴ = -X e)
    (hm : carrierLinkUnitary F V' = rightExpLinkField (carrierLinkUnitary F V) X hX 1) :
    let T := topRungRemainder (charPlaq G F.rep) aSeq βf βc Nc r
    |T V' - T V - (topPrediction F.rep aSeq βf Nc r V V' + βc * ∑ p, plaqTaylor F V X p)| ≤
      (budget F.rep (aSeq r) V V')^3/2 + |βc| * ∑ p, plaqError X p := by
  have h := top_step aSeq βf βc Nc r V V' F.rep
  have k := action_taylor F βc V V' X hX hm
  dsimp only at h ⊢
  refine le_trans ?_ (add_le_add h k)
  refine le_trans ?_ (abs_sub _ _)
  exact le_of_eq (congrArg abs (by ring))

end
end Aperanton.WilsonStepControl
