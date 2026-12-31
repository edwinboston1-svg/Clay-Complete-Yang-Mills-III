/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D

/-!
# Control `Forged3` for `Aperanton.IntraBlockHessianDecay4D`

The variance bound on an interval (`brascampLieb_interval_var_le`, row `HD6`, the probe's `K5`)
with one bent piece: `∀ x, 0 ≤ u'' x` is supplied where the theorem asks for
`∀ x, c_bl ≤ u'' x`. The claim is false for `u = 0`, `f x = x` on `[0, 1]` once `c_bl > 12`: the
variance is `1 / 12`. Lean must refuse the argument `hconv_bad` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockHessianDecay4DForged3

open Filter Set Topology MeasureTheory
open Aperanton.IntraBlockHessianDecay4D

theorem forged3_variance_bound_without_the_convexity_floor
    {a_lo b_hi c_bl : ℝ} (hab : a_lo < b_hi) (hc_bl : 0 < c_bl)
    {u u' u'' f f' : ℝ → ℝ}
    (hu : Continuous u) (hu' : Continuous u') (hu'' : Continuous u'')
    (hf : Continuous f) (hf' : Continuous f')
    (hdu : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hdu' : ∀ x : ℝ, HasDerivAt u' (u'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hconv_bad : ∀ x : ℝ, 0 ≤ u'' x) :
    let Z := ∫ x in a_lo..b_hi, Real.exp (-u x)
    let μ := (∫ x in a_lo..b_hi, f x * Real.exp (-u x)) / Z
    0 < Z ∧
    (∫ x in a_lo..b_hi, (f x - μ) ^ 2 * Real.exp (-u x)) / Z ≤
      (1 / c_bl) * ((∫ x in a_lo..b_hi, (f' x) ^ 2 * Real.exp (-u x)) / Z) :=
  brascampLieb_interval_var_le hab hc_bl hu hu' hu'' hf hf' hdu hdu' hdf hconv_bad

end Aperanton.IntraBlockHessianDecay4DForged3
