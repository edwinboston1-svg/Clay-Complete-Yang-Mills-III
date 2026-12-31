/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PositiveExponentialSumsForThePolynomialWilsonPartition4D
import Aperanton.CurvatureLimitFromThePolynomialWilsonTransferTraces4D

/-!
# First and second derivatives of the polynomial Wilson comparisons

The shifted partition sums have increasing first and second derivatives in
logarithmic coupling. Secants on either side of a point squeeze the first
derivative, then the same argument applied to these derivatives gives the
second. Take the logarithm only after passing both derivatives to the limit.
-/

namespace Aperanton.WilsonJet

noncomputable section
set_option autoImplicit false
open Filter Topology Set

private theorem secants {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)))
    (dg : ∀ k, Differentiable ℝ (g k)) (mg : ∀ k, Monotone (deriv (g k)))
    (df : Differentiable ℝ f) (x : ℝ) :
    Tendsto (fun k ↦ deriv (g k) x) atTop (𝓝 (deriv f x)) := by
  have bound (k : ℕ) {a b : ℝ} (hab : a < b) :
      deriv (g k) a ≤ slope (g k) a b ∧ slope (g k) a b ≤ deriv (g k) b := by
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (g k) (deriv (g k)) hab
      (dg k).continuous.continuousOn (fun t _ ↦ (dg k t).hasDerivAt)
    rw [slope_def_field, ← he]
    exact ⟨mg k hy.1.le, mg k hy.2.le⟩
  have point (a b : ℝ) :
      Tendsto (fun k ↦ slope (g k) a b) atTop (𝓝 (slope f a b)) := by
    simp only [slope_def_field]
    exact ((h b).sub (h a)).div_const _
  have ds := hasDerivAt_iff_tendsto_slope.mp (df x).hasDerivAt
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hl := (ds.mono_left (nhdsLT_le_nhdsNE x)).eventually_const_lt hb
    obtain ⟨a,hab,ha⟩ := (hl.and (show ∀ᶠ a in 𝓝[<] x, a < x from self_mem_nhdsWithin)).exists
    rw [slope_comm] at hab
    filter_upwards [(point a x).eventually_const_lt hab] with k hk
    exact hk.trans_le (bound k ha).2
  · have hr := (ds.mono_left (nhdsGT_le_nhdsNE x)).eventually_lt_const hb
    obtain ⟨a,hab,ha⟩ := (hr.and (show ∀ᶠ a in 𝓝[>] x, x < a from self_mem_nhdsWithin)).exists
    filter_upwards [(point x a).eventually_lt_const hab] with k hk
    exact (bound k ha).1.trans_lt hk

private def Twice (f : ℝ → ℝ) : Prop := Differentiable ℝ f ∧ Differentiable ℝ (deriv f)

private theorem increasing {I : Type} [Fintype I] (c d : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {f : ℝ → ℝ} (hf : ∀ t, f t = ∑ i, c i * Real.exp (d i * t)) :
    Twice f ∧ Monotone (deriv f) ∧ Monotone (deriv (deriv f)) := by
  let g (a : I → ℝ) (t : ℝ) := ∑ i, a i * Real.exp (d i * t)
  let step (a : I → ℝ) (i : I) := a i * d i
  have diff (a : I → ℝ) (t : ℝ) : HasDerivAt (g a) (g (step a) t) t := by
    unfold g
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine ((((hasDerivAt_id' t).const_mul (d i)).exp).const_mul (a i)).congr_deriv ?_
    unfold step
    ring
  have eq (a : I → ℝ) : deriv (g a) = g (step a) := funext fun t ↦ (diff a t).deriv
  have mono (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : Monotone (g (step a)) := by
    intro x y hxy
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (hd i))) (mul_nonneg (ha i) (hd i))
  rw [show f = g c from funext hf, Twice, eq, eq]
  exact ⟨⟨fun t ↦ (diff _ t).differentiableAt, fun t ↦ (diff _ t).differentiableAt⟩,
    mono c hc, mono _ fun i ↦ mul_nonneg (hc i) (hd i)⟩

private structure Limit (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  cuts : ∀ k, Twice (g k)
  exactFn : Twice f
  value : ∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x))
  first : ∀ x, Tendsto (fun k ↦ deriv (g k) x) atTop (𝓝 (deriv f x))
  second : ∀ x, Tendsto (fun k ↦ deriv (deriv (g k)) x) atTop (𝓝 (deriv (deriv f) x))

private theorem log_derivs {f : ℝ → ℝ} (df : Twice f) (hf : ∀ x, 0 < f x) :
    Twice (fun t ↦ Real.log (f t)) ∧
    deriv (fun t ↦ Real.log (f t)) = (fun t ↦ deriv f t / f t) ∧
    deriv (deriv (fun t ↦ Real.log (f t))) =
      (fun t ↦ (deriv (deriv f) t * f t - deriv f t * deriv f t) / f t ^ 2) := by
  have h (t : ℝ) := (df.1 t).hasDerivAt.log (hf t).ne'
  have h' (t : ℝ) := (df.2 t).hasDerivAt.fun_div (df.1 t).hasDerivAt (hf t).ne'
  have he := funext fun t ↦ (h t).deriv
  refine ⟨⟨fun t ↦ (h t).differentiableAt, ?_⟩, he, ?_⟩
  · rw [he]
    exact fun t ↦ (h' t).differentiableAt
  · rw [he]
    exact funext fun t ↦ (h' t).deriv

private theorem Limit.log {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (h : Limit g f)
    (hg : ∀ k x, 0 < g k x) (hf : ∀ x, 0 < f x) :
    Limit (fun k t ↦ Real.log (g k t)) (fun t ↦ Real.log (f t)) := by
  have a (k : ℕ) := log_derivs (h.cuts k) (hg k)
  have b := log_derivs h.exactFn hf
  refine ⟨fun k ↦ (a k).1, b.1, fun x ↦ (h.value x).log (hf x).ne', ?_, ?_⟩
  · intro x
    simp only [fun k ↦ (a k).2.1, b.2.1]
    exact (h.first x).div (h.value x) (hf x).ne'
  · intro x
    simp only [fun k ↦ (a k).2.2, b.2.2]
    exact (((h.second x).mul (h.value x)).sub ((h.first x).mul (h.first x))).div
      ((h.value x).pow 2) (pow_ne_zero _ (hf x).ne')

private theorem combine {f g : ℝ → ℝ} (hf : Twice f) (hg : Twice g) :
    Twice (fun t ↦ 2 * f t - g t) ∧
    deriv (fun t ↦ 2 * f t - g t) = (fun t ↦ 2 * deriv f t - deriv g t) ∧
    deriv (deriv (fun t ↦ 2 * f t - g t)) =
      (fun t ↦ 2 * deriv (deriv f) t - deriv (deriv g) t) := by
  have h (x : ℝ) := ((hf.1 x).hasDerivAt.const_mul 2).sub (hg.1 x).hasDerivAt
  have h' (x : ℝ) := ((hf.2 x).hasDerivAt.const_mul 2).sub (hg.2 x).hasDerivAt
  have he : deriv (fun t ↦ 2 * f t - g t) = _ := funext fun t ↦ (h t).deriv
  refine ⟨⟨fun t ↦ (h t).differentiableAt, ?_⟩, he, ?_⟩
  · rw [he]
    exact fun t ↦ (h' t).differentiableAt
  · rw [he]
    exact funext fun t ↦ (h' t).deriv

private theorem Limit.combine {g h : ℕ → ℝ → ℝ} {f e : ℝ → ℝ}
    (a : Limit g f) (b : Limit h e) :
    Limit (fun k t ↦ 2 * g k t - h k t) (fun t ↦ 2 * f t - e t) := by
  have u (k : ℕ) := WilsonJet.combine (a.cuts k) (b.cuts k)
  have v := WilsonJet.combine a.exactFn b.exactFn
  refine ⟨fun k ↦ (u k).1, v.1, fun x ↦ ((a.value x).const_mul 2).sub (b.value x), ?_, ?_⟩
  · intro x
    simp only [fun k ↦ (u k).2.1, v.2.1]
    exact ((a.first x).const_mul 2).sub (b.first x)
  · intro x
    simp only [fun k ↦ (u k).2.2, v.2.2]
    exact ((a.second x).const_mul 2).sub (b.second x)

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift derivative)
open Aperanton.WilsonLimit (polyLog)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "χ" => charPlaq SU2Group su2FundRep

private theorem circle (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] {β : ℝ} (hb : 0 < β) :
    ∃ f : ℝ → ℝ, Limit (fun k t ↦ Real.log
      (polyPartition4D SU2Group su2FundRep (β * Real.exp t) k M)) f := by
  let u (t : ℝ) := β * Real.exp t
  let g (k : ℕ) (t : ℝ) := polyPartition4D SU2Group su2FundRep (u t) k M
  let v (t : ℝ) := (Fintype.card (Plaquette4D M) : ℝ) * (u t * ((2 : ℕ) + 1 : ℝ))
  let Z (t : ℝ) := wilsonPartition4D SU2Group χ (u t) M
  let F (t : ℝ) := Real.exp (v t) * Z t
  let E (t : ℝ) := ymExpect4D SU2Group χ (u t) M (Klitys.plaqSum χ)
  have hc := continuous_charPlaq SU2Group su2FundRep
  have hu (t : ℝ) : 0 < u t := mul_pos hb (Real.exp_pos _)
  have hz (t : ℝ) : 0 < Z t := wilsonPartition4D_pos SU2Group hc (u t) M
  have hf (t : ℝ) : 0 < F t := mul_pos (Real.exp_pos _) (hz t)
  have hg (k : ℕ) (t : ℝ) : 0 < g k t :=
    one_pos.trans_le (one_le_polyPartition4D SU2Group su2FundRep (hu t).le M)
  have du (t : ℝ) : HasDerivAt u (u t) t := (Real.hasDerivAt_exp t).const_mul β
  have dv (t : ℝ) : HasDerivAt v (v t) t := ((du t).mul_const _).const_mul _
  have de (t : ℝ) : HasDerivAt E (Klitys.actionVariance χ (u t) M * u t) t :=
    (Klitys.hasDerivAt_ymExpect4D_plaqSum hc (u t) M).comp t (du t)
  have df (t : ℝ) : HasDerivAt F (F t * (v t + E t * u t)) t := by
    have h : HasDerivAt (fun x ↦ Real.log (Z x)) (E t * u t) t :=
      (Klitys.hasDerivAt_log_wilsonPartition4D hc (u t) M).comp t (du t)
    have he : (fun x ↦ Real.exp (v x + Real.log (Z x))) = F := by
      funext x
      rw [Real.exp_add, Real.exp_log (hz x)]
    have p : HasDerivAt (fun x ↦ Real.exp (v x + Real.log (Z x)))
        (Real.exp (v t + Real.log (Z t)) * (v t + E t * u t)) t := ((dv t).add h).exp
    rw [he, Real.exp_add, Real.exp_log (hz t)] at p
    exact p
  have dF : Twice F := by
    refine ⟨fun t ↦ (df t).differentiableAt, ?_⟩
    rw [show deriv F = _ from funext fun t ↦ (df t).deriv]
    exact fun t ↦ ((df t).mul ((dv t).add ((de t).mul (du t)))).differentiableAt
  have lim (t : ℝ) : Tendsto (fun k ↦ g k t) atTop (𝓝 (F t)) :=
    tendsto_polyPartition4D SU2Group su2FundRep (hu t).le M
  have pos (k : ℕ) : Twice (g k) ∧ Monotone (deriv (g k)) ∧ Monotone (deriv (deriv (g k))) := by
    obtain ⟨I,inst,c,d,hc',hd,he⟩ := WilsonExpansion.partition SU2Group su2FundRep hb k M
    exact increasing c d hc' hd he
  have dlim := secants lim (fun k ↦ (pos k).1.1) (fun k ↦ (pos k).2.1) dF.1
  have d2lim := secants dlim (fun k ↦ (pos k).1.2) (fun k ↦ (pos k).2.2) dF.2
  have l : Limit g F := ⟨fun k ↦ (pos k).1, dF, lim, dlim, d2lim⟩
  exact ⟨_, l.log hg hf⟩

/-- At every fixed positive coupling and every fixed box the first two
logarithmic derivatives converge, including the first-order chain rule term. -/
theorem su2 (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k ↦ deriv (polyLog N β k) 0) atTop (𝓝 (β * slope N β)) ∧
    Tendsto (fun k ↦ deriv (deriv (polyLog N β k)) 0) atTop
      (𝓝 (β ^ 2 * weightedShift N β + β * slope N β)) := by
  let u (t : ℝ) := β * Real.exp t
  let F (t : ℝ) := A (u t) (2 * N)
  have hu (t : ℝ) : 0 < u t := mul_pos hβ (Real.exp_pos _)
  have h0 : u 0 = β := by simp [u]
  obtain ⟨f,hf⟩ := circle (cons4 (2 * N) (slice4 N)) hβ
  obtain ⟨g,hg⟩ := circle (cons4 (2 * (2 * N)) (slice4 N)) hβ
  have l : Limit (polyLog N β) (fun t ↦ 2 * f t - g t) := hf.combine hg
  have he : (fun t ↦ 2 * f t - g t) = F := by
    funext t
    have eq : F t = exactAxis0Defect SU2Group su2FundRep (u t) (2 * N) (slice4 N) :=
      (kernel_box_facts SU2Group su2FundRep (hu t).le N).1
    rw [eq]
    exact tendsto_nhds_unique (l.value t)
      (tendsto_polyAxis0Defect SU2Group su2FundRep (hu t).le (2 * N) (slice4 N))
  rw [he] at l
  have du (t : ℝ) : HasDerivAt u (u t) t := (Real.hasDerivAt_exp t).const_mul β
  have dF (t : ℝ) : HasDerivAt F (slope N (u t) * u t) t := by
    have ha : HasDerivAt (fun x ↦ A x (2 * N)) (slope N (u t)) (u t) :=
      Klitys.hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq (hu t) (NeZero.pos _)
    exact ha.comp t (du t)
  have d1 : deriv F 0 = β * slope N β := by rw [(dF 0).deriv, h0, mul_comm]
  have d2 : HasDerivAt (deriv F) (β ^ 2 * weightedShift N β + β * slope N β) 0 := by
    rw [show deriv F = fun t ↦ slope N (u t) * u t from funext fun t ↦ (dF t).deriv]
    refine (((derivative N (u 0)).comp 0 (du 0)).mul (du 0)).congr_deriv ?_
    simp only [Function.comp_apply, h0]
    ring
  exact ⟨d1 ▸ l.first 0, d2.deriv ▸ l.second 0⟩

end

end Aperanton.WilsonJet

