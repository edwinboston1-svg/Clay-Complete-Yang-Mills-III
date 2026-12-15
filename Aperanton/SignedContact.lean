/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-!
# A function that starts at most `1/160` and ends above `1/80` touches a parabola

Namespace `Aperanton.SignedWilson`. The module is proved from Mathlib alone.

## What it proves
* `min_deriv2`: at a local minimum `x` of `f`, with `f' = p` near `x` and `p' (x) = q`:
  `p x = 0` and `0 ≤ q`.
* `contact`: let `f` have derivative `p` and `p` derivative `q` on `[-2, 1]`, with
  `0 ≤ f (-2)`, `f 0 ≤ 1/160` and `1/80 < f 1`. Then there is a `t` in `(-2, 1)` with
  `f t < 1/80`, `f t ≤ (t + 2) (t + 3) / 960`, `p t = (2 t + 5) / 960` and `1/480 ≤ q t`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! A quadratic comparison localizes any failure to a point strictly below the bar.
The first and second derivative information is at the same point. -/
set_option autoImplicit false
open Set Filter Topology
namespace Aperanton.SignedWilson
noncomputable section

lemma min_deriv2 {f p : ℝ → ℝ} {q x : ℝ}
    (hm : IsLocalMin f x) (hp : ∀ᶠ t in 𝓝 x, HasDerivAt f (p t) t)
    (hq : HasDerivAt p q x) : p x = 0 ∧ 0 ≤ q := by
  have hd := hp.self_of_nhds
  have hz := hm.hasDerivAt_eq_zero hd
  refine ⟨hz, ?_⟩
  have he : deriv f =ᶠ[𝓝 x] p := hp.mono fun t ht ↦ ht.deriv
  have hq' : deriv (deriv f) x = q := he.deriv_eq.trans hq.deriv
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg (f := f) (hq'.trans_lt hn)
    (hd.deriv.trans hz) hd.continuousAt
  have hc : f =ᶠ[𝓝 x] (fun _ ↦ f x) := by
    filter_upwards [hm, hmax] with t h₁ h₂ using le_antisymm h₂ h₁
  have h0 := hc.deriv.deriv_eq
  simp only [deriv_const', hq'] at h0
  exact hn.ne h0

/-- The defect, its slope and curvature are in coordinates scaled to the step. -/
theorem contact {f p q : ℝ → ℝ} (hf : ∀ t ∈ Icc (-2:ℝ) 1, HasDerivAt f (p t) t)
    (hp : ∀ t ∈ Icc (-2:ℝ) 1, HasDerivAt p (q t) t)
    (ha : 0 ≤ f (-2)) (h0 : f 0 ≤ 1/160) (h1 : 1/80 < f 1) :
    ∃ t ∈ Ioo (-2:ℝ) 1, f t < 1/80 ∧
      f t ≤ (t+2)*(t+3)/960 ∧ p t = (2*t+5)/960 ∧ 1/480 ≤ q t := by
  let B := fun t : ℝ ↦ (t+2)*(t+3)/960
  let P := fun t : ℝ ↦ (2*t+5)/960
  let u := fun t ↦ f t - B t
  let v := fun t ↦ p t - P t
  have hu (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 1) : HasDerivAt u (v t) t := by
    have hB : HasDerivAt B (P t) t := by
      convert (((hasDerivAt_id' t).add_const 2).mul
        ((hasDerivAt_id' t).add_const 3)).div_const 960 using 1
      unfold P
      ring
    exact (hf t ht).sub hB
  have hv (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 1) : HasDerivAt v (q t - 1/480) t := by
    have hP : HasDerivAt P (1/480) t := by
      convert (((hasDerivAt_id' t).const_mul 2).add_const 5).div_const 960 using 1
      norm_num
    exact (hp t ht).sub hP
  have hc : ContinuousOn u (Icc (-2:ℝ) 1) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-2:ℝ) 1).Nonempty from ⟨0, by constructor <;> norm_num⟩) hc
  have ht0 : u t ≤ 0 := (hm (show (0:ℝ) ∈ Icc (-2:ℝ) 1 by constructor <;> norm_num)).trans
    (by unfold u B; linarith)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    rw [he] at ht0
    unfold u B at ht0
    linarith)
  by_cases hleft : t = -2
  · subst t
    have hzero : IsMinOn u (Icc (-2:ℝ) 1) 0 := by
      intro x hx
      exact le_trans (show u 0 ≤ u (-2) by unfold u B; linarith) (hm hx)
    have hmem : (0:ℝ) ∈ Icc (-2:ℝ) 1 := by constructor <;> norm_num
    have hn : Icc (-2:ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    obtain ⟨hsl,hcu⟩ := min_deriv2 (hzero.isLocalMin hn)
      (Filter.eventually_of_mem hn hu) (hv 0 hmem)
    unfold v P at hsl
    exact ⟨0, by constructor <;> norm_num, by linarith, by linarith, by linarith, sub_nonneg.mp hcu⟩
  have hl := lt_of_le_of_ne ht.1 (Ne.symm hleft)
  have hn := Icc_mem_nhds hl ht1
  obtain ⟨hsl,hcu⟩ := min_deriv2 (hm.isLocalMin hn)
    (Filter.eventually_of_mem hn hu) (hv t ht)
  unfold v P at hsl
  have htB : f t ≤ (t+2)*(t+3)/960 := sub_nonpos.mp ht0
  exact ⟨t, ⟨hl,ht1⟩, by nlinarith [(show 0 < (1-t)*(t+6) from
    mul_pos (by linarith) (by linarith))], htB, sub_eq_zero.mp hsl, sub_nonneg.mp hcu⟩

end
end Aperanton.SignedWilson
