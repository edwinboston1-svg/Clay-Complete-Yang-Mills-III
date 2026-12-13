/-
  Aperanton.BoxTestGrowthAtFixedSizeFromTheConstantModes4D
  At fixed size the box test grows like a power of the coupling, and the power counts the
  constant modes that two half boxes hold beyond one full box: one such mode gives the square
  root of the coupling.
-/
import Aperanton.LastColdCouplingMovesBoundedlyPerOctave4D

set_option linter.style.header false

/-!
# The growth of the box test at fixed size from the constant modes

At fixed size and large coupling `β`, each mode of a box that is not constant contributes
`-(1/2) log β` to the logarithm of the partition function. Write `mh` and `mf` for the numbers of
such modes of the half box and of the full box: `log Z_half = ch - (mh / 2) log β + o(1)` and
`log Z_full = cf - (mf / 2) log β + o(1)`. The full box has twice the variables of the half box,
so `mf - 2 mh` is the number of constant modes that two half boxes hold beyond one full box.

* `boxTest_sub_log_tendsto`: `(2 log Z_half - log Z_full) - ((mf - 2 mh) / 2) log β → 2 ch - cf`.
* `boxTest_tendsto_atTop`: if `2 mh < mf`, the box test `2 log Z_half - log Z_full` tends to
  infinity with `β` at fixed size.
* `exp_boxTest_div_rpow_tendsto`: `exp (box test) / β ^ ((mf - 2 mh) / 2) → exp (2 ch - cf)`.
* `exp_boxTest_div_sqrt_tendsto`: with one constant mode more, `exp (box test) / √β` has a finite
  positive limit: the exponential of the box test grows like the square root of the coupling.

The statements are about two real functions with the stated logarithmic asymptotes; no model
enters.
-/

namespace Aperanton.BoxTestGrowthAtFixedSizeFromTheConstantModes4D

open Filter Topology

/-- **The mode count of the box test.** If `log Z_half + (mh / 2) log β → ch` and
`log Z_full + (mf / 2) log β → cf`, then
`(2 log Z_half - log Z_full) - ((mf - 2 mh) / 2) log β → 2 ch - cf`. -/
theorem boxTest_sub_log_tendsto {logZh logZf : ℝ → ℝ} {mh mf ch cf : ℝ}
    (hh : Tendsto (fun β => logZh β + mh / 2 * Real.log β) atTop (𝓝 ch))
    (hf : Tendsto (fun β => logZf β + mf / 2 * Real.log β) atTop (𝓝 cf)) :
    Tendsto (fun β => (2 * logZh β - logZf β) - (mf - 2 * mh) / 2 * Real.log β) atTop
      (𝓝 (2 * ch - cf)) := by
  refine Tendsto.congr (fun β => ?_) ((hh.const_mul 2).sub hf)
  ring

/-- **The box test is unbounded at fixed size.** With more constant modes in two half boxes than in
one full box (`2 mh < mf`), the box test tends to infinity with the coupling. -/
theorem boxTest_tendsto_atTop {logZh logZf : ℝ → ℝ} {mh mf ch cf : ℝ} (hz : 2 * mh < mf)
    (hh : Tendsto (fun β => logZh β + mh / 2 * Real.log β) atTop (𝓝 ch))
    (hf : Tendsto (fun β => logZf β + mf / 2 * Real.log β) atTop (𝓝 cf)) :
    Tendsto (fun β => 2 * logZh β - logZf β) atTop atTop := by
  have h := boxTest_sub_log_tendsto hh hf
  have hlog : Tendsto (fun β : ℝ => (mf - 2 * mh) / 2 * Real.log β) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by linarith)
  refine Tendsto.congr (fun β => ?_) (h.add_atTop hlog)
  ring

/-- **The power law.** `exp (2 log Z_half - log Z_full) / β ^ ((mf - 2 mh) / 2)` tends to
`exp (2 ch - cf)`. -/
theorem exp_boxTest_div_rpow_tendsto {logZh logZf : ℝ → ℝ} {mh mf ch cf : ℝ}
    (hh : Tendsto (fun β => logZh β + mh / 2 * Real.log β) atTop (𝓝 ch))
    (hf : Tendsto (fun β => logZf β + mf / 2 * Real.log β) atTop (𝓝 cf)) :
    Tendsto (fun β => Real.exp (2 * logZh β - logZf β) / β ^ ((mf - 2 * mh) / 2)) atTop
      (𝓝 (Real.exp (2 * ch - cf))) := by
  have h := (Real.continuous_exp.tendsto (2 * ch - cf)).comp (boxTest_sub_log_tendsto hh hf)
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [Function.comp_apply]
  rw [Real.exp_sub, Real.rpow_def_of_pos hβ, mul_comm (Real.log β)]

/-- **The square root.** With exactly one constant mode more in two half boxes than in one full box,
`exp (box test) / √β` tends to `exp (2 ch - cf)`, a positive number. -/
theorem exp_boxTest_div_sqrt_tendsto {logZh logZf : ℝ → ℝ} {mh mf ch cf : ℝ}
    (hone : mf - 2 * mh = 1)
    (hh : Tendsto (fun β => logZh β + mh / 2 * Real.log β) atTop (𝓝 ch))
    (hf : Tendsto (fun β => logZf β + mf / 2 * Real.log β) atTop (𝓝 cf)) :
    Tendsto (fun β => Real.exp (2 * logZh β - logZf β) / Real.sqrt β) atTop
      (𝓝 (Real.exp (2 * ch - cf))) ∧ 0 < Real.exp (2 * ch - cf) := by
  refine ⟨?_, Real.exp_pos _⟩
  have h := exp_boxTest_div_rpow_tendsto hh hf
  rw [hone] at h
  refine Tendsto.congr (fun β => ?_) h
  rw [Real.sqrt_eq_rpow]

end Aperanton.BoxTestGrowthAtFixedSizeFromTheConstantModes4D
