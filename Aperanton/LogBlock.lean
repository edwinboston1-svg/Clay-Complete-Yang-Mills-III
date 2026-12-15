/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
import Aperanton.Section5ToIntegralBridge4D

/-!
# The logarithm of an integrated weight under a tilt: two orders, and a mixed difference

Namespace `Aperanton.WilsonStepControl`.

## What it proves
For a weight `W` with `Weight W m M` on the configurations of a finite set of sites, with
`logZ μ W = log ∫ W` under the product measure `conf μ`, `gibbs μ W f` the mean under the
normalized weight, `cov μ W f g` its covariance, and observables with `Obs f A`, `Obs g B`:
* `bound_cov`: `|cov μ W f g| ≤ A * B`.
* `logZ_taylor`:
  `|logZ μ (tiltW W f 1) - logZ μ W - gibbs μ W f - (1/2) cov μ W f f| ≤ A ^ 3 / 2`.
* `logZ_rectangle`: the mixed difference
  `(logZ μ (tiltW (tiltW W f 1) g 1) - logZ μ (tiltW W g 1)) - (logZ μ (tiltW W f 1) - logZ μ W)`
  is at most `A * B` in absolute value.
The constants hold neither the number of sites nor a lower bound of the weight.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! A uniform Taylor estimate and a rectangular mixed estimate for log integrals.
The constants do not contain the size or the lower bound of the starting weight. -/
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

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W f g : (S → G) → ℝ} {m M A B : ℝ}

def logZ (W : (S → G) → ℝ) := Real.log (∫ x, W x ∂conf μ)
def cov (W f g : (S → G) → ℝ) :=
  Aperanton.Measure.gibbs μ W (fun x ↦ f x * g x) - Aperanton.Measure.gibbs μ W f * Aperanton.Measure.gibbs μ W g

lemma bound_abs (hW : Weight W m M) (hf : Obs f A) : |Aperanton.Measure.gibbs μ W f| ≤ A :=
  Aperanton.Measure.abs_gibbs_le (μ := μ) hW hf A hf.bd

lemma bound_cov (hW : Weight W m M) (hf : Obs f A) (hg : Obs g B) :
    |cov μ W f g| ≤ A * B := by
  have hA := (abs_nonneg _).trans (bound_abs μ hW hf)
  have hB := (abs_nonneg _).trans (bound_abs μ hW hg)
  have hf' := obs_sub_of_obs hf (obs_const_fun (S := S) (G := G) (Aperanton.Measure.gibbs μ W f))
  have hg' := obs_sub_of_obs hg (obs_const_fun (S := S) (G := G) (Aperanton.Measure.gibbs μ W g))
  have hvf := gibbs_sq_dev_le_of_bounds (μ := μ) hW hf
    (fun x ↦ (abs_le.mp (hf.bd x)).1) (fun x ↦ (abs_le.mp (hf.bd x)).2)
  have hvg := gibbs_sq_dev_le_of_bounds (μ := μ) hW hg
    (fun x ↦ (abs_le.mp (hg.bd x)).1) (fun x ↦ (abs_le.mp (hg.bd x)).2)
  rw [show (A - -A)/2 = A by ring] at hvf
  rw [show (B - -B)/2 = B by ring] at hvg
  have h0 := Aperanton.Measure.le_gibbs_of_le (μ := μ) hW (obs_sq_of_obs hg') 0 (fun x ↦ sq_nonneg _)
  have hc := (sq_gibbs_mul_le (μ := μ) hW hf' hg').trans (mul_le_mul hvf hvg h0 (sq_nonneg _))
  rw [gibbs_centred_mul hW hf hg, ← mul_pow] at hc
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hc) (mul_nonneg hA hB)

lemma logZ_deriv (hW : Weight W m M) (hf : Obs f A) (t : ℝ) :
    HasDerivAt (fun u ↦ logZ μ (tiltW W f u)) (Aperanton.Measure.gibbs μ (tiltW W f t) f) t := by
  have hd := hasDerivAt_integral_tiltW_mul (μ := μ) hW hf
    (obs_const_fun (S := S) (G := G) 1) t
  simp only [mul_one, one_mul] at hd
  exact hd.log (Aperanton.Measure.integral_W_pos (μ := μ) (weight_tiltW hW hf t)).ne'

theorem logZ_taylor (hW : Weight W m M) (hf : Obs f A) :
    |logZ μ (tiltW W f 1) - logZ μ W - Aperanton.Measure.gibbs μ W f - (1/2:ℝ) * cov μ W f f| ≤ A^3 / 2 := by
  let U := tiltW W f
  let v := fun t ↦ Aperanton.Measure.gibbs μ (U t) f
  let V := fun t ↦ cov μ (U t) f f
  let third := fun t ↦ cov μ (U t) (fun x ↦ f x * f x) f - (V t * v t + v t * V t)
  have h1 : ∀ t, HasDerivAt (fun u ↦ logZ μ (U u)) (v t) t := logZ_deriv μ hW hf
  have h2 : ∀ t, HasDerivAt v (V t) t := hasDerivAt_gibbs_tiltW (μ := μ) hW hf hf
  have h3 : ∀ t, HasDerivAt V (third t) t :=
    fun t ↦ (hasDerivAt_gibbs_tiltW (μ := μ) hW hf (obs_mul_of_obs hf hf) t).sub
      ((h2 t).mul (h2 t))
  have ht : ∀ t ∈ Icc (0:ℝ) 1, |third t| ≤ 3*A^3 := by
    intro t _
    have hu := weight_tiltW hW hf t
    have hv : |v t| ≤ A := bound_abs μ hu hf
    have hV : |V t| ≤ A*A := bound_cov μ hu hf hf
    have hb := bound_cov μ hu (obs_mul_of_obs hf hf) hf
    have hA := (abs_nonneg _).trans hv
    unfold third
    apply (abs_sub _ _).trans
    apply (add_le_add hb (abs_add_le _ _)).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add le_rfl (add_le_add
      (mul_le_mul hV hv (abs_nonneg _) (mul_nonneg hA hA))
      (mul_le_mul hv hV (abs_nonneg _) hA))).trans (le_of_eq (by ring))
  have h := Section5ToIntegralBridge4D.abs_taylor_cubic_remainder_le h1 h2 h3 ht
  simp only [V, v, U, tiltW_zero] at h
  exact h.trans (le_of_eq (by ring))

private lemma unit_mvt {u v : ℝ → ℝ} {C : ℝ}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, |v t| ≤ C) : |u 1 - u 0| ≤ C := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := v) (fun t _ ↦ (hu t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hv t)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa using h

theorem logZ_rectangle (hW : Weight W m M) (hf : Obs f A) (hg : Obs g B) :
    |(logZ μ (tiltW (tiltW W f 1) g 1) - logZ μ (tiltW W g 1)) -
      (logZ μ (tiltW W f 1) - logZ μ W)| ≤ A*B := by
  let u := fun t ↦ logZ μ (tiltW (tiltW W f 1) g t) - logZ μ (tiltW W g t)
  let v := fun t ↦ Aperanton.Measure.gibbs μ (tiltW (tiltW W f 1) g t) g - Aperanton.Measure.gibbs μ (tiltW W g t) g
  have hu : ∀ t, HasDerivAt u (v t) t := fun t ↦
    (logZ_deriv μ (weight_tiltW hW hf 1) hg t).sub (logZ_deriv μ hW hg t)
  have hv : ∀ t, |v t| ≤ A*B := by
    intro t
    have hswap : tiltW (tiltW W f 1) g t = tiltW (tiltW W g t) f 1 := by
      funext x; unfold tiltW; ring
    have hw := weight_tiltW hW hg t
    have h := unit_mvt (u := fun x ↦ Aperanton.Measure.gibbs μ (tiltW (tiltW W g t) f x) g)
      (v := fun x ↦ cov μ (tiltW (tiltW W g t) f x) g f)
      (hasDerivAt_gibbs_tiltW (μ := μ) hw hf hg)
      (fun x ↦ bound_cov μ (weight_tiltW hw hf x) hg hf)
    rw [tiltW_zero, mul_comm B A] at h
    unfold v
    rwa [hswap]
  simpa only [u, tiltW_zero] using unit_mvt hu hv

end
end Aperanton.WilsonStepControl
