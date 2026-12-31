/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# Control `Forged2` (Odd Observable vs Even `1 / (2 * c_min)` Control) for
# `Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D`

Drops the evenness hypothesis `∀ x, f (-x) = f x` in
`even_cube_rotation_variance_and_mgf_half_constant` to trivial `∀ x, f x = f x` (mathematically
falsified by Part 4 of `CCBL3` on `[-2, 2]` at `c_min = 1`, where `f_odd(x) = x` has
`Var(f_odd) > 1 / 2`). Lean must refuse `hf_bad` with `LEAN_RC=1` and zero metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged2

open MeasureTheory
open scoped BigOperators
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

theorem forged2_odd_observable_in_clr_half_variance
    {Ω₀ : Type} [iM : MeasurableSpace Ω₀] (μ : Measure Ω₀) [iP : IsProbabilityMeasure μ]
    (neg : Ω₀ → Ω₀) (hmeas : Measurable neg) (hinv : ∀ x : Ω₀, neg (neg x) = x)
    (hmp : MeasurePreserving neg μ μ)
    (f : Ω₀ → ℝ) (g : Fin 1 → Ω₀ → ℝ)
    (hf_L2 : MemLp f 2 μ) (hg_L2 : ∀ i : Fin 1, MemLp (g i) 2 μ)
    (hf_bad : ∀ x : Ω₀, f x = f x)
    (hg_odd : ∀ (i : Fin 1) (x : Ω₀), g i (neg x) = -g i x)
    (hrot : ∫ x, (∫ y, (f x - f y) ^ 2 ∂μ) ∂μ ≤
      (1 / (1 : ℝ)) * ∫ x, (∫ y,
        (∑ i : Fin 1, ((g i x + g i y) / Real.sqrt 2) ^ 2) ∂μ) ∂μ) :
    ∫ x, (f x - ∫ z, f z ∂μ) ^ 2 ∂μ ≤
      (1 / (2 * (1 : ℝ))) * ∫ x, (∑ i : Fin 1, (g i x) ^ 2) ∂μ :=
  (@even_cube_rotation_variance_and_mgf_half_constant.2.2.1 Ω₀ iM μ iP 1 (1 : ℝ) one_pos
    neg hmeas hinv hmp f g hf_L2 hg_L2 hf_bad hg_odd hrot).2

end Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged2
