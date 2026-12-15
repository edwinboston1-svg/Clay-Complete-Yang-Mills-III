/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonRemainder
import Aperanton.SecondStatementInTheTheoryOwnMean4D

/-!
# The logarithm of a mean of an exponential as a sum of moments along tilts

Namespace `Aperanton.WilsonStepControl`.

## What it proves
With `moment μ W f = gibbs μ W f + (1/2) cov μ W f f` and
`momentSum μ W f k = ∑ i < k, moment μ (tiltW W (f/k) i) (f/k)`:
* `tilt_sum`: for `Weight W m M`, `Obs f A` and `k > 0`,
  `|logZ μ (tiltW W f 1) - logZ μ W - momentSum μ W f k| ≤ A ^ 3 / (2 k²)`.
* `tilt_center`: for a constant `c` and `Obs (T - c) A`,
  `|log (gibbs μ W (exp ∘ T)) - (c + momentSum μ W (T - c) k)| ≤ A ^ 3 / (2 k²)`.
* `radius_le`, `boxSum_error`: for the top remainder `T` of a ladder at the rung `r` on a box,
  with `radius` the largest `|T V - T 1|` and `boxSum … k = T 1 + momentSum` of `T - T 1` under
  the Wilson weight at `βc`: the radius is bounded through `top_step`, and
  `|log (ymExpect4D … (exp ∘ T)) - boxSum … k| ≤ radius ^ 3 / (2 k²)`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! The tilt variable interpolates the actual top remainder. Refining its partition
reduces only the Taylor error. The signed difference of the moment sums still matters. -/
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

open Aperanton.SecondStatementInTheTheoryOwnMean4D
open Aperanton.TwoLadderBaseLogRatioIsATiltedPinnedBlockOfTheTopRungRemainder4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Peristrophe
section General
variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W f : (S → G) → ℝ} {m M A : ℝ}

def moment (W f : (S → G) → ℝ) :=
  Aperanton.Measure.gibbs μ W f + (1/2:ℝ) * cov μ W f f

def momentSum (W f : (S → G) → ℝ) (k : ℕ) :=
  let g := fun x ↦ f x / (k:ℝ)
  ∑ i ∈ Finset.range k, moment μ (tiltW W g i) g

theorem tilt_sum (hW : Weight W m M) (hf : Obs f A) (k : ℕ) (hk : 0 < k) :
    |logZ μ (tiltW W f 1) - logZ μ W - momentSum μ W f k| ≤ A^3 / (2 * (k:ℝ)^2) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let g := fun x ↦ f x / (k:ℝ)
  have hg : Obs g (A/(k:ℝ)) :=
    ⟨hf.meas.div_const _, fun x ↦ by
      unfold g
      rw [abs_div, abs_of_pos hk']
      exact div_le_div_of_nonneg_right (hf.bd x) hk'.le⟩
  let L := fun i : ℕ ↦ logZ μ (tiltW W g i)
  have hstep (i : ℕ) :
      |L (i+1) - L i - moment μ (tiltW W g i) g| ≤ (A/(k:ℝ))^3/2 := by
    have h := logZ_taylor μ (weight_tiltW hW hg i) hg
    have e : tiltW (tiltW W g i) g 1 = tiltW W g ((i+1:ℕ):ℝ) := by
      funext x
      unfold tiltW
      rw [mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one, add_mul]
    rw [e, sub_sub (logZ μ _ - logZ μ _) _ _] at h
    exact h
  have hsum := (Finset.abs_sum_le_sum_abs (fun i ↦
    L (i+1) - L i - moment μ (tiltW W g i) g) (Finset.range k)).trans
      (Finset.sum_le_sum fun i _ ↦ hstep i)
  have hend : tiltW W g k = tiltW W f 1 := by
    funext x
    unfold tiltW g
    rw [one_mul, mul_div_cancel₀ _ hk'.ne']
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  simp only [L, Nat.cast_zero, tiltW_zero, hend] at hsum
  exact hsum.trans (le_of_eq (by field_simp))

/-- Move the additive constant out of the exponential exactly. -/
theorem tilt_center (hW : Weight W m M) {T : (S → G) → ℝ} (c : ℝ)
    (hf : Obs (fun x ↦ T x - c) A) (k : ℕ) (hk : 0 < k) :
    |Real.log (Aperanton.Measure.gibbs μ W (fun x ↦ Real.exp (T x))) -
      (c + momentSum μ W (fun x ↦ T x - c) k)| ≤ A^3 / (2*(k:ℝ)^2) := by
  let f := fun x ↦ T x - c
  have h := tilt_sum μ hW hf k hk
  have he : (fun x ↦ W x * Real.exp (T x)) = fun x ↦ Real.exp c * tiltW W f 1 x := by
    funext x
    unfold tiltW f
    rw [one_mul, mul_left_comm, ← Real.exp_add, show c + (T x - c) = T x by ring]
  have hp := Aperanton.Measure.integral_W_pos (μ := μ) (weight_tiltW hW hf 1)
  have hw := Aperanton.Measure.integral_W_pos (μ := μ) hW
  unfold Aperanton.Measure.gibbs
  rw [he, integral_const_mul, Real.log_div (mul_pos (Real.exp_pos c) hp).ne' hw.ne',
    Real.log_mul (Real.exp_pos c).ne' hp.ne', Real.log_exp]
  change |c + logZ μ (tiltW W f 1) - logZ μ W - (c + momentSum μ W f k)| ≤ _
  rw [show ∀ a b d : ℝ, c + a - b - (c + d) = a - b - d by intros; ring]
  exact h
end General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (R : ContUnitaryRep G d) (aSeq : ℕ → ℝ) (βf βc : ℝ)
  (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (r : ℕ)

def residual := topRungRemainder (charPlaq G R) aSeq βf βc N r

lemma peak_exists :
    ∃ V : Link4D (scaleBox4D r N) → G, ∀ U,
      |residual R aSeq βf βc N r U - residual R aSeq βf βc N r 1| ≤
      |residual R aSeq βf βc N r V - residual R aSeq βf βc N r 1| := by
  have hc : Continuous (residual R aSeq βf βc N r) :=
    continuous_topRungRemainder (continuous_charPlaq G R) aSeq βf βc N r
  obtain ⟨V, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hc.sub (continuous_const (y := residual R aSeq βf βc N r 1))).abs.continuousOn
  exact ⟨V, fun U ↦ h (Set.mem_univ U)⟩

def radius :=
  let T := residual R aSeq βf βc N r
  |T (peak_exists R aSeq βf βc N r).choose - T 1|

theorem radius_le :
    ∃ V : Link4D (scaleBox4D r N) → G,
      radius R aSeq βf βc N r ≤
        |topPrediction R aSeq βf N r 1 V - (wilsonAction4D (charPlaq G R) βc V -
          wilsonAction4D (charPlaq G R) βc (1 : Link4D (scaleBox4D r N) → G))| +
        (budget R (aSeq r) 1 V)^3/2 := by
  let V := (peak_exists R aSeq βf βc N r).choose
  refine ⟨V, ?_⟩
  have h := top_step aSeq βf βc N r 1 V R
  dsimp only at h
  refine le_trans ?_ (add_le_add le_rfl h)
  refine le_trans ?_ (abs_add_le _ _)
  rw [add_comm, sub_add_cancel]
  exact le_rfl

def boxSum (k : ℕ) :=
  let T := residual R aSeq βf βc N r
  T 1 + momentSum (probHaar G) (wilsonBoltzmann4D (charPlaq G R) βc) (fun x ↦ T x - T 1) k

theorem boxSum_error (k : ℕ) (hk : 0 < k) :
    let s := charPlaq G R
    |Real.log (ymExpect4D G s βc (scaleBox4D r N)
      (fun U ↦ Real.exp (topRungRemainder s aSeq βf βc N r U))) -
        boxSum R aSeq βf βc N r k| ≤ (radius R aSeq βf βc N r)^3 / (2*(k:ℝ)^2) := by
  let T := residual R aSeq βf βc N r
  have hc : Continuous T := continuous_topRungRemainder (continuous_charPlaq G R) aSeq βf βc N r
  obtain ⟨m,M,hw⟩ := weight_of_continuous_pos
    (continuous_wilsonBoltzmann4D G (N := scaleBox4D r N) (continuous_charPlaq G R) βc)
    (fun U ↦ Real.exp_pos _)
  have ht : Obs (fun x ↦ T x - T 1) (radius R aSeq βf βc N r) :=
    ⟨(hc.sub continuous_const).measurable, (peak_exists R aSeq βf βc N r).choose_spec⟩
  exact tilt_center (probHaar G) hw (T := T) (T 1) ht k hk

end
end Aperanton.WilsonStepControl
