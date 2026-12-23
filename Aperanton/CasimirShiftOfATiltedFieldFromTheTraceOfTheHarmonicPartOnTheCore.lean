/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable

/-!
# The Casimir shift of a tilted field from the trace of the harmonic part on the core

Namespace `Aperanton.CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The covariance `pinnedCov Λ P` of the field with the action `Λ` on the range of a projection `P`
and the bound of the excess variance by the shift `casimirShift` (the module
`GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable`); the Gaussian law
`multivariateGaussian` of Mathlib and the observables `quadObs` of root 2305.

## What it proves

1. `tilt_sub_posSemidef`, `tilt_posDef`, `tilt_mul_mul_sub_posSemidef`: for a projection `U` and
   numbers `μ ≤ β`, `μ ≤ β - a`, the tilted unit action `β - a U` is at least `μ`, and so is
   `β - a W P W` for two projections `W`, `P`.
2. `trace_mul_sub_le`: THE TRACE OF THE HARMONIC PART ON THE CORE UNDER THE TILT. For projections
   `P`, `Q` with nested ranges, projections `W`, `W'` with `W W' = 0` and `P W' = 0`, and the action
   `Λ = β - a (W + W')` with `0 < μ ≤ β`, `μ ≤ β - a`:
   `μ ^ 3 * tr (W (T - D)) ≤ β ^ 2 * tr (W (Q - P))`, where `T` and `D` are the covariances on the
   ranges of `Q` and of `P`. The right side does not hold the tilt.
3. `neg_trace_le_excessVariance`: THE EXCESS VARIANCE FROM ONE TRACE AT THE TILT ZERO. For the
   action `β / 2 * |x| ^ 2` on the range of `Q`, tilted by `a` times the sum of the observables
   `1 / 2 * |A t x| ^ 2` of pairwise orthogonal projections `A t`, the copies of `A o` under
   symmetries, `|a| < β`, with the field pinned to the range of `P` not fluctuating in the other
   copies: if `tr (A o (Q - P)) ≤ e`, then at every boundary field the variance under the pinned
   law less the variance for one tile under the free law is at least
   `-(3 / 2 * β ^ 2 * e / μ ^ 4 + 1 / 2 * (β ^ 2 * e / μ ^ 3) ^ 2)` with `μ = β - |a|`.

## The row

The module before this one bounds the excess variance by the Casimir shift under the tilt, a trace
of the difference of two covariances of the tilted action. Here that trace is bounded by the trace
of the difference of the two projections on the core: a number of the two ranges alone, with no
tilt and no coupling in it.

## The constants

At `a = 0` and `μ = β` statement 2 reads `β * tr (W (T - D)) ≤ tr (W (Q - P))`, an equality: the
covariances are `Q / β` and `P / β`. For `|a| ≤ β / 2` the factor `β ^ 2 / μ ^ 3` is at most
`8 / β`.

## The controls

Without `P W' = 0` the equation `P Λ (T - D) = 0` holds the product `P W'` and statement 2 fails
in the form given: the pinned field then fluctuates in the other copies. For `μ` above `β - a` the
tilted action is not at least `μ` on the range of `W`.

## The field it works towards

The excess conditional variance of roots 2298, 2302 and 2314 for the free lattice field: the
reference law of the first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of
root 1594) and of the joint moment clause in the third premise of root 1594.

## The proofs

Statement 2: with `Δ = T - D`, `Δ Λ Δ = Δ`, `Δ ≤ 1 / μ` and `P Λ Δ = 0`; the last equation gives
`(β - a W P W) W Δ = β W (Q - P) Δ`, the matrix `N = β - a W P W` is at least `μ`, and
`μ ^ 2 tr (W Δ W) ≤ tr (N W Δ W N) = β ^ 2 tr (W (Q - P) Δ (Q - P) W) ≤ (β ^ 2 / μ) tr (W (Q - P))`.
Statement 3: statement 2 for `W = A o` and `W'` the sum of the other copies, in the bound of the
module before this one.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator
open Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift
open Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable
open Aperanton.WilsonCrossDirection (trace_product_nn)

namespace Aperanton.CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Section 1. The tilted unit action -/

/-- The unit action times `β`, tilted by `a` times a projection, is at least `μ` for every `μ` at
    most `β` and at most `β - a`. -/
theorem tilt_sub_posSemidef {U : Matrix ι ι ℝ} (hU : IsStarProjection U) {β a μ : ℝ}
    (hμβ : μ ≤ β) (hμa : μ ≤ β - a) :
    (β • (1 : Matrix ι ι ℝ) - a • U - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := PosSemidef.one
  rcases le_or_gt a 0 with ha | ha
  · have e : β • (1 : Matrix ι ι ℝ) - a • U - μ • (1 : Matrix ι ι ℝ) =
        (β - μ) • (1 : Matrix ι ι ℝ) + (-a) • U := by module
    rw [e]
    exact (h1.smul (sub_nonneg.mpr hμβ)).add ((proj_posSemidef hU).smul (neg_nonneg.mpr ha))
  · have e : β • (1 : Matrix ι ι ℝ) - a • U - μ • (1 : Matrix ι ι ℝ) =
        (β - a - μ) • (1 : Matrix ι ι ℝ) + a • (1 - U) := by module
    rw [e]
    exact (h1.smul (sub_nonneg.mpr hμa)).add ((proj_posSemidef hU.one_sub).smul ha.le)

theorem tilt_posDef {U : Matrix ι ι ℝ} (hU : IsStarProjection U) {β a μ : ℝ} (hμ : 0 < μ)
    (hμβ : μ ≤ β) (hμa : μ ≤ β - a) : (β • (1 : Matrix ι ι ℝ) - a • U).PosDef := by
  have h := (PosDef.one.smul hμ : (μ • (1 : Matrix ι ι ℝ)).PosDef).add_posSemidef
    (tilt_sub_posSemidef hU hμβ hμa)
  rwa [add_sub_cancel] at h

/-- The product of a projection, a projection and the first one is at most the first one. -/
theorem proj_mul_mul_isStarProjection_le {W P : Matrix ι ι ℝ} (hW : IsStarProjection W)
    (hP : IsStarProjection P) :
    (W * P * W).PosSemidef ∧ (1 - W * P * W).PosSemidef := by
  have hWh := proj_isHermitian hW
  have h1 := (proj_posSemidef hP).conjTranspose_mul_mul_same W
  have h2 := (proj_posSemidef hP.one_sub).conjTranspose_mul_mul_same W
  rw [hWh.eq] at h1 h2
  refine ⟨h1, ?_⟩
  have e : 1 - W * P * W = (1 - W) + W * (1 - P) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, proj_mul_self hW]
    abel
  rw [e]
  exact (proj_posSemidef hW.one_sub).add h2

/-- `β - a W P W` is at least `μ`. -/
theorem tilt_mul_mul_sub_posSemidef {W P : Matrix ι ι ℝ} (hW : IsStarProjection W)
    (hP : IsStarProjection P) {β a μ : ℝ} (hμβ : μ ≤ β) (hμa : μ ≤ β - a) :
    (β • (1 : Matrix ι ι ℝ) - a • (W * P * W) - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  obtain ⟨h0, h1⟩ := proj_mul_mul_isStarProjection_le hW hP
  have hone : (1 : Matrix ι ι ℝ).PosSemidef := PosSemidef.one
  rcases le_or_gt a 0 with ha | ha
  · have e : β • (1 : Matrix ι ι ℝ) - a • (W * P * W) - μ • (1 : Matrix ι ι ℝ) =
        (β - μ) • (1 : Matrix ι ι ℝ) + (-a) • (W * P * W) := by module
    rw [e]
    exact (hone.smul (sub_nonneg.mpr hμβ)).add (h0.smul (neg_nonneg.mpr ha))
  · have e : β • (1 : Matrix ι ι ℝ) - a • (W * P * W) - μ • (1 : Matrix ι ι ℝ) =
        (β - a - μ) • (1 : Matrix ι ι ℝ) + a • (1 - W * P * W) := by module
    rw [e]
    exact (hone.smul (sub_nonneg.mpr hμa)).add (h1.smul ha.le)

/-! ## Section 2. The trace of the harmonic part under the tilt -/

/-- **THE TRACE OF THE HARMONIC PART ON THE CORE UNDER THE TILT.** Let `P`, `Q` be projections with
    nested ranges, `W` and `W'` projections with `W W' = 0` and `P W' = 0`, and let the action be
    `β - a (W + W')` with `0 < μ`, `μ ≤ β`, `μ ≤ β - a`. The trace on `W` of the covariance on the
    range of `Q` less that on the range of `P` is at most `β ^ 2 / μ ^ 3` times the trace on `W` of
    `Q - P`. -/
theorem trace_mul_sub_le {P Q W W' : Matrix ι ι ℝ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = P) (hW : IsStarProjection W)
    (hW' : IsStarProjection W') (hWW : W * W' = 0) (hPW : P * W' = 0) {β a μ : ℝ} (hμ : 0 < μ)
    (hμβ : μ ≤ β) (hμa : μ ≤ β - a) {Λ : Matrix ι ι ℝ}
    (hΛ : Λ = β • (1 : Matrix ι ι ℝ) - a • (W + W')) :
    μ ^ 3 * (W * (pinnedCov Λ Q - pinnedCov Λ P)).trace ≤ β ^ 2 * (W * (Q - P)).trace := by
  have hU : IsStarProjection (W + W') := hW.add hW' hWW
  have hge : (Λ - μ • (1 : Matrix ι ι ℝ)).PosSemidef := hΛ ▸ tilt_sub_posSemidef hU hμβ hμa
  have hpd : Λ.PosDef := hΛ ▸ tilt_posDef hU hμ hμβ hμa
  have hWh := proj_isHermitian hW
  have hPh := proj_isHermitian hP
  have hQP := proj_mul_of_mul hP hQ hPQ
  have hWs := proj_mul_self hW
  obtain ⟨T, hT⟩ : ∃ X, X = pinnedCov Λ Q := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ X, X = pinnedCov Λ P := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ X, X = T - D := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ X, X = Q - P := ⟨_, rfl⟩
  have hΔ' : pinnedCov Λ Q - pinnedCov Λ P = Δ := by rw [hΔ, hT, hD]
  have hΔp : Δ.PosSemidef := by
    rw [← hΔ']
    exact pinnedCov_sub_posSemidef hpd hP hQ hPQ
  have hΔh := hΔp.isHermitian
  have hΔΔ : Δ * Λ * Δ = Δ := by
    rw [← hΔ']
    exact sub_mul_mul_sub hpd hP hQ hPQ
  rw [hΔ', ← hE]
  -- the difference of the covariances is at most `1 / μ`
  have hle : (μ⁻¹ • (1 : Matrix ι ι ℝ) - Δ).PosSemidef := by
    have h1 := inv_smul_sub_mul_mul_posSemidef hpd hQ PosSemidef.one hμ hge
    rw [Matrix.one_mul, Matrix.mul_one] at h1
    have h2 := h1.add (pinnedCov_posSemidef hpd hP)
    have e : μ⁻¹ • (1 : Matrix ι ι ℝ) - pinnedCov Λ Q + pinnedCov Λ P = μ⁻¹ • 1 - Δ := by
      rw [← hΔ']
      abel
    rwa [e] at h2
  -- the difference solves the equation of the action on the range of `P`
  have hPT : P * Λ * T = P := by
    calc P * Λ * T = P * (Q * Λ * T) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ]
      _ = P := by rw [hT, proj_mul_mul_pinnedCov hpd hQ, hPQ]
  have hPΔ : P * Λ * Δ = 0 := by
    rw [hΔ, Matrix.mul_sub, hPT, hD, proj_mul_mul_pinnedCov hpd hP, sub_self]
  have hPΛ : P * Λ = β • P - a • (P * W) := by
    rw [hΛ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_add,
      hPW, add_zero]
  have heq : β • (P * Δ) = a • (P * W * Δ) := by
    rw [hPΛ, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul] at hPΔ
    exact sub_eq_zero.mp hPΔ
  have hQΔ : Q * Δ = Δ := by
    have h1 : Q * T = T := by rw [hT, proj_mul_pinnedCov Λ hQ]
    have h2 : Q * D = D := by
      rw [hD, ← proj_mul_pinnedCov Λ hP, ← Matrix.mul_assoc, hQP]
    rw [hΔ, Matrix.mul_sub, h1, h2]
  -- the equation on the core
  obtain ⟨N, hN⟩ : ∃ X, X = β • (1 : Matrix ι ι ℝ) - a • (W * P * W) := ⟨_, rfl⟩
  have hNW : N * (W * Δ) = β • (W * E * Δ) := by
    have e1 : W * P * W * (W * Δ) = W * (P * W * Δ) := by
      calc W * P * W * (W * Δ) = W * P * (W * W) * Δ := by simp only [Matrix.mul_assoc]
        _ = W * (P * W * Δ) := by rw [hWs]; simp only [Matrix.mul_assoc]
    have e2 : W * E * Δ = W * Δ - W * (P * Δ) := by
      rw [hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hQΔ, Matrix.mul_assoc]
    have e3 : a • (W * (P * W * Δ)) = β • (W * (P * Δ)) := by
      rw [← Matrix.mul_smul, ← heq, Matrix.mul_smul]
    rw [hN, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, e1, e2, e3, smul_sub]
  have hNh : N.IsHermitian := by
    have h1 : (W * P * W).IsHermitian := (proj_mul_mul_isStarProjection_le hW hP).1.isHermitian
    change Nᴴ = N
    rw [hN, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, h1.eq,
      star_trivial, star_trivial]
  have hNμ : (N - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    rw [hN]
    exact tilt_mul_mul_sub_posSemidef hW hP hμβ hμa
  have hNN : (N * N - (μ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef := by
    have h1 := posSemidef_conjTranspose_mul_self (N - μ • (1 : Matrix ι ι ℝ))
    rw [hNμ.isHermitian.eq] at h1
    have h2 := h1.add (hNμ.smul (by positivity : (0 : ℝ) ≤ 2 * μ))
    have e : (N - μ • (1 : Matrix ι ι ℝ)) * (N - μ • (1 : Matrix ι ι ℝ)) +
        (2 * μ) • (N - μ • (1 : Matrix ι ι ℝ)) = N * N - (μ ^ 2) • (1 : Matrix ι ι ℝ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      module
    rwa [e] at h2
  -- the two traces
  have hXp : (W * Δ * W).PosSemidef := by
    have h1 := hΔp.conjTranspose_mul_mul_same W
    rwa [hWh.eq] at h1
  have hXt : (W * Δ * W).trace = (W * Δ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWs]
  have hEE : E * E = E := by
    rw [hE, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, proj_mul_self hQ, hQP, hPQ,
      proj_mul_self hP, sub_self, sub_zero]
  have hEh : E.IsHermitian := by
    rw [hE]
    exact (proj_isHermitian hQ).sub hPh
  have hNX : N * (W * Δ * W) * N = (β ^ 2) • (W * E * Δ * E * W) := by
    have hNW' : Δ * W * N = β • (Δ * E * W) := by
      have h1 := congrArg conjTranspose hNW
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_mul, hΔh.eq, hWh.eq, hNh.eq, hEh.eq, star_trivial, ← Matrix.mul_assoc] at h1
      exact h1
    calc N * (W * Δ * W) * N = N * (W * (Δ * Λ * Δ) * W) * N := by rw [hΔΔ]
      _ = N * (W * Δ) * Λ * (Δ * W * N) := by simp only [Matrix.mul_assoc]
      _ = (β ^ 2) • (W * E * (Δ * Λ * Δ) * E * W) := by
          rw [hNW, hNW', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
          simp only [Matrix.mul_assoc]
      _ = (β ^ 2) • (W * E * Δ * E * W) := by rw [hΔΔ]
  have h1 : μ ^ 2 * (W * Δ).trace ≤ (N * (W * Δ * W) * N).trace := by
    have h2 := trace_product_nn hNN hXp
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, hXt] at h2
    have h3 : (N * N * (W * Δ * W)).trace = (N * (W * Δ * W) * N).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    linarith
  have h2 : (W * E * Δ * E * W).trace ≤ μ⁻¹ * (W * E).trace := by
    have h3 := (hle.conjTranspose_mul_mul_same (E * W)).trace_nonneg
    have e1 : (E * W)ᴴ * (μ⁻¹ • (1 : Matrix ι ι ℝ) - Δ) * (E * W) =
        μ⁻¹ • (W * E * W) - W * E * Δ * E * W := by
      rw [conjTranspose_mul, hWh.eq, hEh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
      congr 1
      · rw [← Matrix.mul_assoc, Matrix.mul_assoc W E E, hEE]
      · simp only [Matrix.mul_assoc]
    have e2 : (W * E * W).trace = (W * E).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWs]
    rw [e1, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, e2] at h3
    linarith
  rw [hNX, Matrix.trace_smul, smul_eq_mul] at h1
  have h3 : μ ^ 2 * (W * Δ).trace ≤ β ^ 2 * (μ⁻¹ * (W * E).trace) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg β))
  have h4 := mul_le_mul_of_nonneg_left h3 hμ.le
  have e1 : μ * (μ ^ 2 * (W * Δ).trace) = μ ^ 3 * (W * Δ).trace := by ring
  have e2 : μ * (β ^ 2 * (μ⁻¹ * (W * E).trace)) = β ^ 2 * (W * E).trace := by
    field_simp
  rwa [e1, e2] at h4

/-! ## Section 3. The excess variance from one trace at the tilt zero -/

section Copies

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [DecidableEq ι] [Fintype T] [DecidableEq T] in
/-- A sum of pairwise orthogonal projections is a projection. -/
theorem isStarProjection_sum {A : T → Matrix ι ι ℝ} (hA : ∀ t, IsStarProjection (A t))
    (hAA : ∀ s t, s ≠ t → A s * A t = 0) (B : Finset T) :
    IsStarProjection (∑ t ∈ B, A t) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsStarProjection.zero _
  | insert t B ht ih =>
    rw [Finset.sum_insert ht]
    refine (hA t).add ih ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun s hs ↦ hAA t s fun e ↦ ht (e ▸ hs)

omit [DecidableEq T] in
/-- **THE EXCESS VARIANCE FROM ONE TRACE AT THE TILT ZERO.** The field with the action
    `β / 2 * |x| ^ 2` on the range of `Q`, tilted by `a` times the sum of the observables
    `1 / 2 * |A t x| ^ 2`, `|a| < β`, for pairwise orthogonal projections `A t`, the copies of
    `A o` under the symmetries `R t`; the field pinned to the range of `P` does not fluctuate in
    the other copies. If the trace of `A o * (Q - P)` is at most `e`, then at every boundary field
    `h` the variance of the observable under the pinned law, less the variance for one tile of the
    sum of the copies under the free law, both under the tilt, is at least
    `-(3 / 2 * β ^ 2 * e / μ ^ 4 + 1 / 2 * β ^ 4 * e ^ 2 / μ ^ 6)` with `μ = β - |a|`. -/
theorem neg_trace_le_excessVariance {P Q : Matrix ι ι ℝ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = P) (o : T) {A R : T → Matrix ι ι ℝ}
    (hA : ∀ t, IsStarProjection (A t)) (hAA : ∀ s t, s ≠ t → A s * A t = 0)
    (hPA : ∀ t, t ≠ o → P * A t = 0) (hRR : ∀ t, (R t)ᵀ * R t = 1)
    (hRQ : ∀ t, R t * Q = Q * R t) (hAR : ∀ t, A t = (R t)ᵀ * A o * R t)
    (hsum : ∀ t, (R t)ᵀ * (∑ t', A t') * R t = ∑ t', A t') {e : ℝ}
    (he : (A o * (Q - P)).trace ≤ e) {β a μ : ℝ} (ha : |a| < β) (hμ : μ = β - |a|)
    (h : EuclideanSpace ℝ ι) (Λa : Matrix ι ι ℝ)
    (hΛa : Λa = β • (1 : Matrix ι ι ℝ) - a • ∑ t, A t) :
    -(3 / 2 * (β ^ 2 * e / μ ^ 4) + 1 / 2 * (β ^ 2 * e / μ ^ 3) ^ 2) ≤
      Var[quadObs (A o); multivariateGaussian h (pinnedCov Λa P)] -
        (Fintype.card T : ℝ)⁻¹ *
          Var[quadObs (∑ t, A t); multivariateGaussian 0 (pinnedCov Λa Q)] := by
  classical
  have hβ : 0 < β := (abs_nonneg a).trans_lt ha
  have hμ0 : 0 < μ := hμ ▸ sub_pos.mpr ha
  have hμβ : μ ≤ β := by rw [hμ]; exact sub_le_self _ (abs_nonneg a)
  have hμa : μ ≤ β - a := by rw [hμ]; exact sub_le_sub_left (le_abs_self a) β
  have hU : IsStarProjection (∑ t, A t) := isStarProjection_sum hA hAA Finset.univ
  have hU' : IsStarProjection (∑ t ∈ Finset.univ.erase o, A t) := isStarProjection_sum hA hAA _
  have hΛ : (β • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hβ
  have hβΛ : (β • (1 : Matrix ι ι ℝ) - β • ∑ t, A t).PosSemidef := by
    rw [← smul_sub]
    exact (proj_posSemidef hU.one_sub).smul hβ.le
  have hRΛ : ∀ t, (R t)ᵀ * (β • (1 : Matrix ι ι ℝ)) * R t = β • 1 := fun t ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR t]
  have h1 := neg_casimirShift_le_excessVariance_tilted hΛ hP hQ hPQ o
    (fun t ↦ proj_posSemidef (hA t)) hPA hβΛ ha hRR hRQ hRΛ hAR hsum h Λa hΛa
  rw [← hμ] at h1
  have hsplit : ∑ t, A t = A o + ∑ t ∈ Finset.univ.erase o, A t :=
    (Finset.add_sum_erase Finset.univ A (Finset.mem_univ o)).symm
  have hAo : A o * ∑ t ∈ Finset.univ.erase o, A t = 0 := by
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun t ht ↦ hAA o t (Finset.ne_of_mem_erase ht).symm
  have hPA' : P * ∑ t ∈ Finset.univ.erase o, A t = 0 := by
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun t ht ↦ hPA t (Finset.ne_of_mem_erase ht)
  have hpd : Λa.PosDef := hΛa ▸ tilt_posDef hU hμ0 hμβ hμa
  have h2 := trace_mul_sub_le hP hQ hPQ (hA o) hU' hAo hPA' hμ0 hμβ hμa
    (hΛa.trans (by rw [hsplit]))
  set c := casimirShift (A o) (pinnedCov Λa P) (pinnedCov Λa Q - pinnedCov Λa P) with hc
  have hc1 : c = 1 / 2 * (A o * (pinnedCov Λa Q - pinnedCov Λa P)).trace :=
    casimirShift_eq (proj_isHermitian (hA o)) (pinnedCov_posSemidef hpd hP)
      (pinnedCov_sub_posSemidef hpd hP hQ hPQ)
  have hc0 : 0 ≤ c := casimirShift_nonneg (proj_posSemidef (hA o)) (pinnedCov_posSemidef hpd hP)
    (pinnedCov_sub_posSemidef hpd hP hQ hPQ)
  have hc2 : c ≤ 1 / 2 * (β ^ 2 * e / μ ^ 3) := by
    have h3 : (A o * (pinnedCov Λa Q - pinnedCov Λa P)).trace ≤ β ^ 2 * e / μ ^ 3 := by
      rw [le_div_iff₀ (pow_pos hμ0 3), mul_comm]
      exact h2.trans (mul_le_mul_of_nonneg_left he (sq_nonneg β))
    linarith
  have h4 : 3 * μ⁻¹ * c ≤ 3 / 2 * (β ^ 2 * e / μ ^ 4) := by
    have h5 := mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 3 * μ⁻¹)
    have e1 : 3 * μ⁻¹ * (1 / 2 * (β ^ 2 * e / μ ^ 3)) = 3 / 2 * (β ^ 2 * e / μ ^ 4) := by
      field_simp
    rwa [e1] at h5
  have h5 : 2 * c ^ 2 ≤ 1 / 2 * (β ^ 2 * e / μ ^ 3) ^ 2 := by
    have h6 := pow_le_pow_left₀ hc0 hc2 2
    nlinarith
  linarith

end Copies

end

end Aperanton.CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore
