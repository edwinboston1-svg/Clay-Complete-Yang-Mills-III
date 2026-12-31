/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
import Aperanton.SwapDefectTraceRung4D
import Mathlib.Analysis.Convex.Deriv

/-!
# Curvature of the Wilson defect from the polynomial transfer traces

For positive c the change t = b + log(y)/(2c) turns f″ ≤ c²(f+d) into concavity
of exp(log(y)/2) (f(t)+d). Concavity passes to the pointwise limit by its
three-point inequality. Only the limiting function is differentiated at the end.
The Wilson application uses the logarithmic coupling t ↦ β exp(t).
-/

namespace Aperanton.WilsonLimit

noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric

section RealLimit

private def arg (b c y : ℝ) : ℝ := b + Real.log y / (2 * c)

private def lift (b c d : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (Real.log y / 2) * (f (arg b c y) + d)

private def first (b c d : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (Real.log y / 2) / (2 * c * y) *
    (deriv f (arg b c y) + c * (f (arg b c y) + d))

private def second (b c d : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (Real.log y / 2) / (4 * c ^ 2 * y ^ 2) *
    (deriv (deriv f) (arg b c y) - c ^ 2 * (f (arg b c y) + d))

variable {b c d y : ℝ} {f : ℝ → ℝ}

private theorem darg (b c : ℝ) (hy : 0 < y) :
    HasDerivAt (arg b c) (y⁻¹ / (2 * c)) y :=
  ((Real.hasDerivAt_log hy.ne').div_const (2 * c)).const_add b

private theorem dlift (hc : 0 < c) (hy : 0 < y) (hf : DifferentiableAt ℝ f (arg b c y)) :
    HasDerivAt (lift b c d f) (first b c d f y) y := by
  have h := ((Real.hasDerivAt_log hy.ne').div_const 2).exp
  have hg := (hf.hasDerivAt.comp y (darg b c hy)).add_const d
  refine (h.mul hg).congr_deriv ?_
  simp only [first, Function.comp_apply]
  field_simp
  ring

private theorem dfirst (hc : 0 < c) (hy : 0 < y) (hf : DifferentiableAt ℝ f (arg b c y))
    (hf' : DifferentiableAt ℝ (deriv f) (arg b c y)) :
    HasDerivAt (first b c d f) (second b c d f y) y := by
  have h := ((Real.hasDerivAt_log hy.ne').div_const 2).exp
  have he := h.fun_div ((hasDerivAt_id' y).const_mul (2 * c)) (by change 2 * c * y ≠ 0; positivity)
  have hg := (hf.hasDerivAt.comp y (darg b c hy)).add_const d
  have hs := (hf'.hasDerivAt.comp y (darg b c hy)).add (hg.const_mul c)
  refine (he.mul hs).congr_deriv ?_
  simp only [second, Pi.add_apply, Function.comp_apply]
  field_simp
  ring

/-- A common pointwise differential bound on a neighbourhood passes to the limit. The limit
needs a first derivative nearby and a differentiable first derivative only at the centre. -/
theorem curvature_limit {g : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hc : 0 < c)
    (hlim : ∀ᶠ t in 𝓝 b, Tendsto (fun k ↦ g k t) atTop (𝓝 (F t)))
    (hbound : ∀ᶠ t in 𝓝 b, ∀ k, ∃ v w : ℝ, HasDerivAt (g k) v t ∧
      HasDerivAt (deriv (g k)) w t ∧ w ≤ c ^ 2 * (g k t + d))
    (hF : ∀ᶠ t in 𝓝 b, DifferentiableAt ℝ F t)
    (hF' : DifferentiableAt ℝ (deriv F) b) :
    deriv (deriv F) b ≤ c ^ 2 * (F b + d) := by
  have h1 : arg b c 1 = b := by simp [arg]
  have ha : Tendsto (arg b c) (𝓝 1) (𝓝 b) := by
    simpa only [h1] using (darg b c (y := 1) one_pos).continuousAt.tendsto
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_gt_nhds (show (0 : ℝ) < 1 from one_pos)).and
      (ha.eventually (hlim.and (hbound.and hF))))
  let D := ball (1 : ℝ) r
  have hD : Convex ℝ D := convex_ball _ _
  have hcvg (z : ℝ) (hz : z ∈ D) :
      Tendsto (fun k ↦ lift b c d (g k) z) atTop (𝓝 (lift b c d F z)) :=
    ((hs z hz).2.1.add_const d).const_mul _
  have hg (k : ℕ) (z : ℝ) (hz : z ∈ D) :
      HasDerivAt (lift b c d (g k)) (first b c d (g k) z) z ∧
      HasDerivAt (first b c d (g k)) (second b c d (g k) z) z ∧
      second b c d (g k) z ≤ 0 := by
    obtain ⟨hz0,_,hb,_⟩ := hs z hz
    obtain ⟨v,w,hv,hw,he⟩ := hb k
    refine ⟨dlift hc hz0 hv.differentiableAt,
      dfirst hc hz0 hv.differentiableAt hw.differentiableAt, ?_⟩
    unfold second
    rw [hw.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)
  have hconc (k : ℕ) : ConcaveOn ℝ D (lift b c d (g k)) :=
    concaveOn_of_hasDerivWithinAt2_nonpos hD (f' := first b c d (g k))
      (f'' := second b c d (g k))
      (fun z hz ↦ (hg k z hz).1.continuousAt.continuousWithinAt)
      (fun z hz ↦ (hg k z (interior_subset hz)).1.hasDerivWithinAt)
      (fun z hz ↦ (hg k z (interior_subset hz)).2.1.hasDerivWithinAt)
      (fun z hz ↦ (hg k z (interior_subset hz)).2.2)
  have h : ConcaveOn ℝ D (lift b c d F) := by
    refine ⟨hD, ?_⟩
    intro x hx z hz u v hu hv huv
    exact le_of_tendsto_of_tendsto
      (((hcvg x hx).const_mul u).add ((hcvg z hz).const_mul v))
      (hcvg _ (hD hx hz hu hv huv))
      (Eventually.of_forall fun k ↦ (hconc k).2 hx hz hu hv huv)
  have hd (z : ℝ) (hz : z ∈ D) :
      HasDerivAt (lift b c d F) (first b c d F z) z :=
    dlift hc (hs z hz).1 (hs z hz).2.2.2
  have hanti : AntitoneOn (first b c d F) D := by
    intro x hx z hz hxz
    rw [← (hd x hx).deriv, ← (hd z hz).deriv]
    exact h.antitoneOn_deriv (fun t ht ↦ (hd t ht).differentiableAt) hx hz hxz
  have hb : D ∈ 𝓝 (1 : ℝ) := ball_mem_nhds _ hr
  have hh := hanti.derivWithin_nonpos (x := 1)
  rw [derivWithin_of_mem_nhds hb,
    (dfirst (b := b) (f := F) (d := d) hc one_pos (by rw [h1]; exact hF.self_of_nhds)
      (by rw [h1]; exact hF')).deriv] at hh
  unfold second at hh
  rw [h1] at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (by positivity))

end RealLimit

section Wilson

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

/-- The polynomial defect on the two Wilson time circles, at a logarithmic displacement. -/
def polyLog (N : ℕ) [NeZero N] (β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  polyAxis0Defect SU2Group su2FundRep (β * Real.exp t) k (2 * N) (slice4 N)

/-- The exact logarithmic second derivative contains both the signed covariance and the
first derivative. Only pointwise convergence of the polynomial defects enters. -/
theorem su2_log_curvature (N : ℕ) [NeZero N] {β c d : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, ∃ v w : ℝ, HasDerivAt (polyLog N β k) v t ∧
      HasDerivAt (deriv (polyLog N β k)) w t ∧ w ≤ c ^ 2 * (polyLog N β k t + d)) :
    β ^ 2 * weightedShift N β + β * slope N β ≤ c ^ 2 * (A β (2 * N) + d) := by
  let u : ℝ → ℝ := fun t ↦ β * Real.exp t
  let F : ℝ → ℝ := fun t ↦ A (u t) (2 * N)
  have hu (t : ℝ) : 0 < u t := mul_pos hβ (Real.exp_pos _)
  have h0 : u 0 = β := by simp [u]
  have hlim (t : ℝ) : Tendsto (fun k ↦ polyLog N β k t) atTop (𝓝 (F t)) := by
    have he : F t = exactAxis0Defect SU2Group su2FundRep (u t) (2 * N) (slice4 N) :=
      (kernel_box_facts SU2Group su2FundRep (hu t).le N).1
    rw [he]
    exact tendsto_polyAxis0Defect SU2Group su2FundRep (hu t).le (2 * N) (slice4 N)
  have hd (t : ℝ) : HasDerivAt u (u t) t := (Real.hasDerivAt_exp t).const_mul β
  have hF (t : ℝ) : HasDerivAt F (slope N (u t) * u t) t := by
    have ha : HasDerivAt (fun x ↦ A x (2 * N)) (slope N (u t)) (u t) :=
      Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq (hu t) (NeZero.pos _)
    exact ha.comp t (hd t)
  have hF' : HasDerivAt (deriv F)
      (β ^ 2 * weightedShift N β + β * slope N β) 0 := by
    rw [show deriv F = fun t ↦ slope N (u t) * u t from funext fun t ↦ (hF t).deriv]
    refine (((derivative N (u 0)).comp 0 (hd 0)).mul (hd 0)).congr_deriv ?_
    simp only [Function.comp_apply, h0]
    ring
  have h := curvature_limit hc (Eventually.of_forall hlim) hbound
    (Eventually.of_forall fun t ↦ (hF t).differentiableAt) hF'.differentiableAt
  rwa [hF'.deriv, show F 0 = A β (2 * N) by unfold F; rw [h0]] at h

end Wilson

end

end Aperanton.WilsonLimit
