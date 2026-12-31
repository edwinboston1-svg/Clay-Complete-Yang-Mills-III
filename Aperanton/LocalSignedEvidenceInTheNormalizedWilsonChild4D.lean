/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

/-!
# Local signed evidence in the normalized Wilson child

FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D, equations (5) to (9).
The measure μ is the ordinary wall probability at the actual trial. One
scalar score f is used in both children. The second density is V divided
by its own mass N. The site observable is d + e, where d is the sum of
local relative evidence changes. The product error is v. All orders of
simultaneous support are retained.

The product identity for the Wilson conditional inside the wall and the
physical tail estimates are separate inputs. No independence of wall
variables under μ or decay of a predictive signal is assumed here.
-/

namespace Aperanton.LocalSignedEvidenceInTheNormalizedWilsonChild4D

open MeasureTheory
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)

set_option autoImplicit false
noncomputable section

def nonlinear {ι : Type*} (s : Finset ι) (d : ι → ℝ) :=
  (∏ j ∈ s, (1 + d j)) - 1 - ∑ j ∈ s, d j

theorem insert_change {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {j : ι} (hj : j ∉ s) (d : ι → ℝ) :
    nonlinear (insert j s) d =
      nonlinear s d + d j * (nonlinear s d + ∑ k ∈ s, d k) := by
  unfold nonlinear
  rw [Finset.prod_insert hj, Finset.sum_insert hj]
  ring

/-- Majorize the terms of degree at least two, with no cardinality loss
on the linear term. No condition is imposed on the signs of d. -/
theorem nonlinear_le {ι : Type*} (s : Finset ι) {d a : ι → ℝ}
    (ha : ∀ j, |d j| ≤ a j) : |nonlinear s d| ≤ nonlinear s a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nonlinear]
  | @insert j s hj ih =>
    have hsum : |∑ k ∈ s, d k| ≤ ∑ k ∈ s, a k :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ha k))
    rw [insert_change hj, insert_change hj]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul]
    exact mul_le_mul (ha j) ((abs_add_le _ _).trans (add_le_add ih hsum))
      (abs_nonneg _) ((abs_nonneg _).trans (ha j))

theorem excess_le {ι : Type*} (s : Finset ι) {d a b : ι → ℝ}
    (ha : ∀ j, |d j| ≤ a j + b j) (hb : ∀ j, 0 ≤ b j) :
    |nonlinear s d| ≤ nonlinear s a +
      ((∏ j ∈ s, (1 + (a j + b j))) - ∏ j ∈ s, (1 + a j)) := by
  refine (nonlinear_le s (a := fun j ↦ a j + b j) ha).trans ?_
  unfold nonlinear
  rw [Finset.sum_add_distrib]
  linarith only [Finset.sum_nonneg (s := s) (fun j _ ↦ hb j)]

def correction (D B : ℝ) := (B + (D + B)*D)/(1-(D + B))

/-- The denominator error is retained even for the terms of degree one. -/
theorem scalar_change {N x y K D B : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (h : D + B < 1) (hn : |N - 1| ≤ D + B) (hx : |x| ≤ K * D) (hy : |y| ≤ K * B) :
    |(x+y)/N - x| ≤ K * correction D B := by
  have hlo : 1-(D + B) ≤ N := by linarith only [(abs_le.mp hn).1]
  have hpos : 0 < N := (sub_pos.mpr h).trans_le hlo
  have hnum : |y-(N-1)*x| ≤ K*(B+(D + B)*D) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hy (mul_le_mul hn hx (abs_nonneg _) (by positivity))).trans_eq
      (by ring)
  rw [show (x+y)/N - x = (y-(N-1)*x)/N by field_simp; ring,
    abs_div, abs_of_pos hpos, correction, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) hnum (sub_pos.mpr h) hlo

section Wall

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]

def likelihood (f V : Y → ℝ) :=
  (∫ y, f y * V y ∂μ) / (∫ y, V y ∂μ) - ∫ y, f y ∂μ

def current (f m : Y → ℝ) :=
  (∫ y, f y * m y ∂μ) - (∫ y, f y ∂μ) * ∫ y, m y ∂μ

theorem centered {f m : Y → ℝ} (hf : Continuous f) (hm : Continuous m) :
    current μ f m = ∫ y, (f y - ∫ u, f u ∂μ) * m y ∂μ := by
  simp only [sub_mul]
  erw [integral_sub (intC (hf.mul hm)) (intC (continuous_const.mul hm)),
    integral_const_mul, current]
  rfl

theorem current_bound {f m : Y → ℝ} {K D : ℝ}
    (hf : Continuous f) (hm : Continuous m) (hk : 0 ≤ K)
    (hb : ∀ y, |f y| ≤ K) (hd : (∫ y, |m y| ∂μ) ≤ D) :
    |current μ f m| ≤ 2*K*D := by
  have hmean : |∫ y, f y ∂μ| ≤ K := by
    refine abs_integral_le_integral_abs.trans ?_
    have hu := integral_mono (μ := μ) (intC hf.abs) (integrable_const K) hb
    simpa only [integral_const, probReal_univ, one_smul] using hu
  rw [centered μ hf hm]
  refine abs_integral_le_integral_abs.trans ?_
  have hu : (∫ y, |(f y - ∫ u, f u ∂μ) * m y| ∂μ) ≤ ∫ y, 2*K*|m y| ∂μ := by
    refine integral_mono (intC (((hf.sub continuous_const).mul hm).abs))
      (intC (continuous_const.mul hm.abs)) ?_
    intro y
    change |(f y - ∫ u, f u ∂μ) * m y| ≤ 2*K*|m y|
    rw [abs_mul, two_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb y) hmean))
      (abs_nonneg _)
  rw [integral_const_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hd (by positivity))

theorem add_current {f d v : Y → ℝ} (hf : Continuous f) (hd : Continuous d)
    (hv : Continuous v) : current μ f (fun y ↦ d y + v y) =
      current μ f d + current μ f v := by
  simp only [current, mul_add]
  erw [integral_add (intC (hf.mul hd)) (intC (hf.mul hv)),
    integral_add (intC hd) (intC hv)]
  simp only [Pi.mul_apply]
  ring

theorem evidence_mass {d v V : Y → ℝ} (hd : Continuous d) (hv : Continuous v)
    (hV : ∀ y, V y = 1 + (d y + v y)) :
    (∫ y, V y ∂μ) = 1 + ((∫ y, d y ∂μ) + ∫ y, v y ∂μ) := by
  simp_rw [hV]
  erw [integral_add (integrable_const 1) (intC (hd.add hv)),
    integral_add (intC hd) (intC hv), integral_const, probReal_univ, one_smul]

theorem likelihood_identity {f d v V : Y → ℝ}
    (hf : Continuous f) (hd : Continuous d) (hv : Continuous v)
    (hV : ∀ y, V y = 1 + (d y + v y)) (hp : (∫ y, V y ∂μ) ≠ 0) :
    likelihood μ f V = (current μ f d + current μ f v) / (∫ y, V y ∂μ) := by
  have he : current μ f V = current μ f d + current μ f v := by
    rw [← add_current μ hf hd hv, current, evidence_mass μ hd hv hV]
    have hl (y) : f y * V y = f y + f y * (d y + v y) := by rw [hV]; ring
    simp_rw [hl]
    erw [integral_add (intC hf) (intC (hf.mul (hd.add hv))), current,
      integral_add (intC hd) (intC hv)]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  rw [← he, likelihood, current, sub_div, mul_div_cancel_right₀ _ hp]

/-- One ordinary probability at the trial, two prices with a shared
normalization error. The bound for e prices the signed linear response. -/
theorem signed {f d v V e : Y → ℝ} {β D B I : ℝ}
    (hf : Continuous f) (hd : Continuous d) (hv : Continuous v) (he : Continuous e)
    (hV : ∀ y, V y = 1 + (d y + v y)) (hb : 0 ≤ β) (hk : ∀ y, |f y| ≤ 12 * β)
    (ha : (∫ y, |d y| ∂μ) ≤ D) (hr : (∫ y, |v y| ∂μ) ≤ B)
    (hi : (∫ y, |e y| ∂μ) ≤ I) (hs : D + B < 1) :
    0 < (∫ y, V y ∂μ) ∧
    |likelihood μ f V| ≤ 24*β*(D + correction D B) ∧
    |current μ f (fun y ↦ d y + e y) - likelihood μ f V| ≤
      24*β*(I + correction D B) := by
  have hd' : |∫ y, d y ∂μ| ≤ D := abs_integral_le_integral_abs.trans ha
  have hv' : |∫ y, v y ∂μ| ≤ B := abs_integral_le_integral_abs.trans hr
  have hn : |(∫ y, V y ∂μ) - 1| ≤ D + B := by
    rw [evidence_mass μ hd hv hV, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (add_le_add hd' hv')
  have hp : 0 < ∫ y, V y ∂μ := by linarith only [(abs_le.mp hn).1, hs]
  have h₁ := current_bound μ hf hd (by positivity) hk ha
  have h₂ := current_bound μ hf hv (by positivity) hk hr
  have h₃ := current_bound μ hf he (by positivity) hk hi
  have hc : |likelihood μ f V - current μ f d| ≤ 2*(12 * β)*correction D B := by
    rw [likelihood_identity μ hf hd hv hV hp.ne']
    exact scalar_change (by positivity) ((abs_nonneg _).trans hd')
      ((abs_nonneg _).trans hv') hs hn h₁ h₂
  refine ⟨hp, ?_, ?_⟩
  · have hu := (abs_add_le _ _).trans (add_le_add hc h₁)
    rw [sub_add_cancel] at hu
    exact hu.trans_eq (by ring)
  rw [add_current μ hf hd he,
    show current μ f d + current μ f e - likelihood μ f V =
      current μ f e - (likelihood μ f V - current μ f d) by ring]
  exact ((abs_sub _ _).trans (add_le_add h₃ hc)).trans_eq (by ring)

end Wall

section Stopping

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The ordinary maximal estimate for a single fixed terminal wall
observable Z. The filtration may already be stopped. The exceptional event
does not select a sign, a box or an angular argument. -/
theorem ordinary_max {Z : Ω → ℝ} (hZ : Integrable Z μ) (hz : ∀ x, 0 ≤ Z x)
    {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (hm : ∀ i, F i ≤ m₀)
    {b : ℝ} (hb : 0 < b) (k : ℕ) :
    μ.real {x | ∃ i < k, b ≤ (μ[Z | F i]) x} ≤ (∫ x, Z x ∂μ) / b := by
  classical
  let A (i : ℕ) := {x | b ≤ (μ[Z | F i]) x}
  let S (i : ℕ) := A i \ ⋃ j ∈ Finset.range i, A j
  have ha (i : ℕ) : MeasurableSet[F i] (A i) :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hs (i : ℕ) : MeasurableSet[F i] (S i) := by
    refine (ha i).diff ((Finset.range i).measurableSet_biUnion ?_)
    intro j hj
    exact hF (Nat.le_of_lt (Finset.mem_range.mp hj)) _ (ha j)
  have hd {i j : ℕ} (h : i < j) : Disjoint (S i) (S j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact hy.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr h, hx.1⟩)
  have he : {x | ∃ i < k, b ≤ (μ[Z | F i]) x} = ⋃ i ∈ Finset.range k, S i := by
    ext x
    change (∃ i, i < k ∧ x ∈ A i) ↔ _
    constructor
    · intro h
      let i := Nat.find h
      obtain ⟨hi,hx⟩ := Nat.find_spec h
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hx, ?_⟩
      intro hh
      obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hh
      have hj' : j < i := Finset.mem_range.mp hj
      exact Nat.find_min h hj' ⟨lt_trans hj' hi, hxj⟩
    · intro hx
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨i, Finset.mem_range.mp hi, hx.1⟩
  have splitInt (g : Ω → ℝ) (hg : Integrable g μ) :
      (∫ x in ⋃ i ∈ Finset.range k, S i, g x ∂μ) =
        ∑ i ∈ Finset.range k, ∫ x in S i, g x ∂μ := by
    refine integral_biUnion_finset _ (fun i _ ↦ hm i _ (hs i)) ?_
      (fun _ _ ↦ hg.integrableOn)
    intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ hd h) (fun h ↦ (hd h).symm)
  rw [he, le_div_iff₀ hb, ← smul_eq_mul, ← setIntegral_const]
  refine le_trans ?_ (setIntegral_le_integral (s := ⋃ i ∈ Finset.range k, S i)
    hZ (Filter.Eventually.of_forall hz))
  rw [splitInt (fun _ ↦ b) (integrable_const _), splitInt Z hZ]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [← setIntegral_condExp (hm i) hZ (hs i)]
  exact setIntegral_mono_on (integrable_const b).integrableOn
    integrable_condExp.integrableOn (hm i _ (hs i)) (fun _ hx ↦ hx.1)

end Stopping

end
end Aperanton.LocalSignedEvidenceInTheNormalizedWilsonChild4D
