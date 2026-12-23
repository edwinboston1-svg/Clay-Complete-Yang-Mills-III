/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
import Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D
/-!
# One step of the ladder in the split form with errors proportional to the norms

Namespace
`Aperanton.LadderStepInTheSplitFormWithErrorsProportionalToTheNormsOfTheDisplacements4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`MidpointCoercive` (root 851); the step with a joint penalty
`midpointCoercive_boxMarginal_of_joint_penalty_step` (root 862); `splitThrough`,
`splitThrough_step`, `splitThrough_nonneg` (root 2284); `boxMarginalNegLog` (root 848).

## What it proves

1. `step_coercivity_with_errors`: THE COERCIVITY OF THE STEP WITH ERRORS PROPORTIONAL TO THE
   NORMS. With the hypotheses of `splitThrough_step`: if the defect of the fine weight at
   the fine displacement `Z` is at least the split form less `εΨ * Nf Z`, the defect of the
   kernel at the pair `(Z, Y)` is at least `α * Nc (Y - B Z)` less
   `ε₁ * Nf Z + ε₂ * Nc Y`, and the inequality of the chart
   `Nf Z ≤ Kp * (split form at Z) + Kw * (α * Nc (Y - B Z)) + Ky * Nc Y` holds, then with
   `τ ≥ (εΨ + ε₁) * max Kp Kw`, `τ ≤ 1`, the sum of the two defects is at least

       (1 - τ) * splitThrough (B ∘ T) C Nc c (α / (1 + γ b2)) Y - ((εΨ + ε₁) * Ky + ε₂) * Nc Y.

2. `massErrorSeq`, `massErrorSeq_nonneg`, `massErrorSeq_ge_pow`,
   `massErrorSeq_le_of_le_one`: the coefficient of the norm in the defect after `k` steps,
   `e (k + 1) = (e k + ε₁) * Ky + ε₂`: it is at least `Ky ^ k` times the first one, and for
   `Ky ≤ 1` at most the first one plus `k (ε₁ + ε₂)`.
3. `midpointCoercive_boxMarginal_of_splitThrough_step`: ONE STEP OF THE LADDER. A fine weight
   with the statement `MidpointCoercive` on a set that holds the box, a joint penalty with
   a joint midpoint defect and a bound of its first differences in the coarse variable, and
   the three inequalities of item 1 at every pair of displacements: the effective potential
   `y ↦ -log ∫ exp (-(Ψ x + P x y)) dx` over the box has the statement on the coarse set with
   the defect of item 1 and the force of the penalty.

## The row

Root 862 holds the step with a joint penalty and realises it on two levels with scalar
constants, a factor at each level. Root 2284 holds the coercivity in the split form, the
same coefficient of the form at every level, with errors that are numbers. On the lattice
the errors of the chart are multiples of the squared norms of the displacements (root 852:
`96 β (285 d r + 8 r_plaq)` times the squared norm for Wilson's part; root 2320 for the
kernel at three pairs). Here such errors are carried through one step: the part in the fine
displacement is paid by the inequality of the chart with the factor `1 - τ` on the split
form, and what is left is a multiple of the squared norm of the coarse displacement, the
error `εΨ` of the next step.

## The constants at the values the hypotheses force

The error of the next step is `(εΨ + ε₁) Ky + ε₂`. In a chart with the tree links fixed the
squared norm of a block rotation is the sum of the squares of its wires, so `Ky ≥ 1` there,
and `Ky = 3` from the inequality `S_H ≤ 896 S_P + (3/2) S_W` of root 852 with
`|w|² ≤ 2 |w - y|² + 2 |y|²`. By item 2 the coefficient after `k` steps is at least `Ky ^ k`
times the first one: with `Ky = 3` it is `3 ^ k`, `59049` at ten steps. The statement serves
a number of steps that is fixed; along a ladder whose number of steps grows with the radius
the error of the mass kind is not carried in this form.

## The controls

`εΨ = ε₁ = ε₂ = 0`, `τ = 0`: the statement is `step_coercivity_of_splitThrough` of root 2284
with no error. `Ky = 0`: the error of the next step is `ε₂` alone.

## The field it works towards

The input `hcoer` of the step of roots 851 and 862 at a rung below the top, with the errors
of the lattice's charts: the lower half of part (d1) of the rung theorem (the plan of the
seven statements, section 3) at the first rungs below the top, which the fields `hrung`,
`hpos`, `hneg` of root 2215 ask (the moment clause of `CoverSpanningCutSetLayer2AHyp`, root
626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`step_coercivity_with_errors`; `massErrorSeq`; `massErrorSeq_nonneg`; `massErrorSeq_ge_pow`;
`massErrorSeq_le_of_le_one`; `midpointCoercive_boxMarginal_of_splitThrough_step`.

## The domain of the statements

1: additive maps between additive commutative groups, nonnegative functions `C`, `Nf`, `Nc`
with the inequality of a squared seminorm for `Nc`, reals. 2: reals. 3: every box with
`a < b`, every dimension of the fine and of the coarse chart.
-/

set_option autoImplicit false

namespace Aperanton.LadderStepInTheSplitFormWithErrorsProportionalToTheNormsOfTheDisplacements4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D

noncomputable section

/-! ## Section 1. The coercivity of the step with errors proportional to the norms -/

/-- **THE COERCIVITY OF THE STEP WITH ERRORS PROPORTIONAL TO THE NORMS.** With the hypotheses
    of `splitThrough_step` on `T`, `B`, `C`, `Nf`, `Nc`: if the defect `qΨ` of the fine weight
    at the fine displacement `Z` is at least the split form of the fine level less
    `εΨ * Nf Z`, the defect `qP` of the kernel at the pair `(Z, Y)` is at least
    `α * Nc (Y - B Z)` less `ε₁ * Nf Z + ε₂ * Nc Y`, and the inequality of the chart
    `Nf Z ≤ Kp * (split form at Z) + Kw * (α * Nc (Y - B Z)) + Ky * Nc Y` holds, then with
    `(εΨ + ε₁) * Kp ≤ τ`, `(εΨ + ε₁) * Kw ≤ τ`, `τ ≤ 1`:

        (1 - τ) * splitThrough (B ∘ T) C Nc c (α / (1 + γ b2)) Y
            - ((εΨ + ε₁) * Ky + ε₂) * Nc Y ≤ qΨ + qP. -/
theorem step_coercivity_with_errors {E₀ Ef Ec : Type*} [AddCommGroup E₀] [AddCommGroup Ef]
    [AddCommGroup Ec] [Nonempty E₀]
    (T : E₀ → Ef) (B : Ef → Ec) {C : E₀ → ℝ} {Nf : Ef → ℝ} {Nc : Ec → ℝ}
    (hT : ∀ z w, T (z + w) = T z + T w) (hB : ∀ u v, B (u + v) = B u + B v)
    (hC : ∀ z, 0 ≤ C z) (hNf : ∀ ρ, 0 ≤ Nf ρ) (hNc : ∀ ρ, 0 ≤ Nc ρ)
    (hpar : ∀ (u v : Ec) (θ : ℝ), 0 < θ →
      Nc (u + v) ≤ (1 + θ) * Nc u + (1 + 1 / θ) * Nc v)
    {b2 : ℝ} (hb2 : 0 < b2)
    (hK2 : ∀ ρ : Ef, ∃ w : E₀, (∀ z, C (z + w) = C z) ∧ Nc (B ρ - B (T w)) ≤ b2 * Nf ρ)
    {c α γ : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hγ : 0 < γ) (Z : Ef) (Y : Ec)
    {qΨ qP εΨ ε₁ ε₂ Kp Kw Ky τ : ℝ} (hεΨ : 0 ≤ εΨ) (hε₁ : 0 ≤ ε₁)
    (hτK : (εΨ + ε₁) * Kp ≤ τ) (hτW : (εΨ + ε₁) * Kw ≤ τ) (hτ1 : τ ≤ 1)
    (hΨ : splitThrough T C Nf c (α / γ) Z - εΨ * Nf Z ≤ qΨ)
    (hP : α * Nc (Y - B Z) - ε₁ * Nf Z - ε₂ * Nc Y ≤ qP)
    (hchart : Nf Z ≤ Kp * splitThrough T C Nf c (α / γ) Z + Kw * (α * Nc (Y - B Z)) +
      Ky * Nc Y) :
    (1 - τ) * splitThrough (fun z ↦ B (T z)) C Nc c (α / (1 + γ * b2)) Y -
        ((εΨ + ε₁) * Ky + ε₂) * Nc Y ≤ qΨ + qP := by
  have hstep := splitThrough_step T B hT hB hC hNc hpar hb2 hK2 hc hα hγ Z Y
  have hsf : 0 ≤ splitThrough T C Nf c (α / γ) Z :=
    splitThrough_nonneg T hC hNf hc (div_nonneg hα hγ.le) Z
  have hk : 0 ≤ α * Nc (Y - B Z) := mul_nonneg hα (hNc _)
  have he : 0 ≤ εΨ + ε₁ := add_nonneg hεΨ hε₁
  have h1 := mul_le_mul_of_nonneg_left hchart he
  have h2 := mul_le_mul_of_nonneg_right hτK hsf
  have h3 := mul_le_mul_of_nonneg_right hτW hk
  have h4 := mul_le_mul_of_nonneg_left hstep (by linarith only [hτ1] : (0 : ℝ) ≤ 1 - τ)
  nlinarith only [h1, h2, h3, h4, hΨ, hP]

/-- The error of the mass kind after `k` steps: the recursion
    `e (k + 1) = (e k + ε₁) * Ky + ε₂` of the coefficient of the norm of the displacement in
    the defect of the weight. -/
def massErrorSeq (ε₁ ε₂ Ky e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | k + 1 => (massErrorSeq ε₁ ε₂ Ky e₀ k + ε₁) * Ky + ε₂

/-- The error of the mass kind is nonnegative. -/
theorem massErrorSeq_nonneg {ε₁ ε₂ Ky e₀ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hKy : 0 ≤ Ky)
    (he₀ : 0 ≤ e₀) : ∀ k, 0 ≤ massErrorSeq ε₁ ε₂ Ky e₀ k
  | 0 => he₀
  | k + 1 =>
    add_nonneg (mul_nonneg (add_nonneg (massErrorSeq_nonneg hε₁ hε₂ hKy he₀ k) hε₁) hKy) hε₂

/-- **THE ERROR OF THE MASS KIND GROWS LIKE THE POWERS OF `Ky`.** After `k` steps it is at
    least `Ky ^ k` times the first error. -/
theorem massErrorSeq_ge_pow {ε₁ ε₂ Ky e₀ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hKy : 0 ≤ Ky)
    (he₀ : 0 ≤ e₀) : ∀ k, Ky ^ k * e₀ ≤ massErrorSeq ε₁ ε₂ Ky e₀ k
  | 0 => by
    change Ky ^ 0 * e₀ ≤ e₀
    rw [pow_zero, one_mul]
  | k + 1 => by
    have h := massErrorSeq_ge_pow hε₁ hε₂ hKy he₀ k
    have h1 := mul_le_mul_of_nonneg_right h hKy
    change Ky ^ (k + 1) * e₀ ≤ (massErrorSeq ε₁ ε₂ Ky e₀ k + ε₁) * Ky + ε₂
    have h2 : Ky ^ (k + 1) * e₀ = Ky ^ k * e₀ * Ky := by ring
    have h3 : 0 ≤ ε₁ * Ky := mul_nonneg hε₁ hKy
    rw [h2]
    linarith only [h1, h3, hε₂]

/-- **THE ERROR OF THE MASS KIND FOR `Ky ≤ 1`.** After `k` steps it is at most the first error
    plus `k (ε₁ + ε₂)`. -/
theorem massErrorSeq_le_of_le_one {ε₁ ε₂ Ky e₀ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hKy : 0 ≤ Ky) (hKy1 : Ky ≤ 1) (he₀ : 0 ≤ e₀) :
    ∀ k : ℕ, massErrorSeq ε₁ ε₂ Ky e₀ k ≤ e₀ + k * (ε₁ + ε₂)
  | 0 => by
    change e₀ ≤ e₀ + ((0 : ℕ) : ℝ) * (ε₁ + ε₂)
    rw [Nat.cast_zero, zero_mul, add_zero]
  | k + 1 => by
    have h := massErrorSeq_le_of_le_one hε₁ hε₂ hKy hKy1 he₀ k
    have h0 := massErrorSeq_nonneg hε₁ hε₂ hKy he₀ k
    have h1 : (massErrorSeq ε₁ ε₂ Ky e₀ k + ε₁) * Ky ≤
        (massErrorSeq ε₁ ε₂ Ky e₀ k + ε₁) * 1 :=
      mul_le_mul_of_nonneg_left hKy1 (add_nonneg h0 hε₁)
    change (massErrorSeq ε₁ ε₂ Ky e₀ k + ε₁) * Ky + ε₂ ≤ e₀ + ((k + 1 : ℕ) : ℝ) * (ε₁ + ε₂)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h, h1]

/-! ## Section 2. One step of the ladder on boxes -/

/-- **ONE STEP OF THE LADDER IN THE SPLIT FORM WITH ERRORS PROPORTIONAL TO THE NORMS.** A
    fine weight `Ψ` with the statement `MidpointCoercive` on a set that holds the box, a joint
    penalty `P x y` with the joint midpoint defect `qP` and a bound `G_P * N₂` of its first
    differences in `y`; the defect of the fine weight at least the split form through `T`
    less `εΨ * Nf`, the defect of the penalty at least `α * Nc (dy - B dx)` less
    `ε₁ * Nf dx + ε₂ * Nc dy`, and the inequality of the chart of
    `step_coercivity_with_errors`. Then the effective potential
    `y ↦ -log ∫ exp (-(Ψ x + P x y)) dx` over the box has the statement on the coarse set with
    the defect

        (1 - τ) * splitThrough (B ∘ T) C Nc c (α / (1 + γ b2)) dy
            - ((εΨ + ε₁) * Ky + ε₂) * Nc dy

    and the force `G_P`. -/
theorem midpointCoercive_boxMarginal_of_splitThrough_step
    {a b : ℝ} (hlt : a < b) (D₁ D₂ : ℕ) {E₀ : Type*} [AddCommGroup E₀] [Nonempty E₀]
    {Ψ : (Fin D₁ → ℝ) → ℝ} {Cset : Set (Fin D₁ → ℝ)} {qΨ : (Fin D₁ → ℝ) → ℝ} {G : ℝ}
    (hG : 0 ≤ G) {N : (Fin D₁ → ℝ) → ℝ} (hN0 : N (fun _ ↦ 0) ≤ 0)
    (hTΨ : MidpointCoercive Ψ Cset qΨ G N)
    (hbox : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → x ∈ Cset)
    {P qP : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ} {S : Set (Fin D₂ → ℝ)}
    {G_P : ℝ} {N₂ : (Fin D₂ → ℝ) → ℝ}
    (hcont : ∀ y : Fin D₂ → ℝ, Continuous fun x ↦ Ψ x + P x y)
    (hPmid : ∀ x x' : Fin D₁ → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ∀ y ∈ S, ∀ y' ∈ S,
        P (fun i ↦ (x i + x' i) / 2) (fun j ↦ (y j + y' j) / 2) ≤
          (P x y + P x' y') / 2 - qP (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) / 8)
    (hlipP : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ y ∈ S, ∀ y' ∈ S,
      |P x y - P x y'| ≤ G_P * N₂ (fun j ↦ y j - y' j))
    (T : E₀ → (Fin D₁ → ℝ)) (B : (Fin D₁ → ℝ) → (Fin D₂ → ℝ)) {C : E₀ → ℝ}
    {Nf : (Fin D₁ → ℝ) → ℝ} {Nc : (Fin D₂ → ℝ) → ℝ}
    (hT : ∀ z w, T (z + w) = T z + T w) (hB : ∀ u v, B (u + v) = B u + B v)
    (hC : ∀ z, 0 ≤ C z) (hNf : ∀ ρ, 0 ≤ Nf ρ) (hNc : ∀ ρ, 0 ≤ Nc ρ)
    (hpar : ∀ (u v : Fin D₂ → ℝ) (θ : ℝ), 0 < θ →
      Nc (u + v) ≤ (1 + θ) * Nc u + (1 + 1 / θ) * Nc v)
    {b2 : ℝ} (hb2 : 0 < b2)
    (hK2 : ∀ ρ : Fin D₁ → ℝ, ∃ w : E₀,
      (∀ z, C (z + w) = C z) ∧ Nc (B ρ - B (T w)) ≤ b2 * Nf ρ)
    {c α γ : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hγ : 0 < γ)
    {εΨ ε₁ ε₂ Kp Kw Ky τ : ℝ} (hεΨ : 0 ≤ εΨ) (hε₁ : 0 ≤ ε₁)
    (hτK : (εΨ + ε₁) * Kp ≤ τ) (hτW : (εΨ + ε₁) * Kw ≤ τ) (hτ1 : τ ≤ 1)
    (hΨq : ∀ dx : Fin D₁ → ℝ, splitThrough T C Nf c (α / γ) dx - εΨ * Nf dx ≤ qΨ dx)
    (hPq : ∀ (dx : Fin D₁ → ℝ) (dy : Fin D₂ → ℝ),
      α * Nc (dy - B dx) - ε₁ * Nf dx - ε₂ * Nc dy ≤ qP dx dy)
    (hchart : ∀ (dx : Fin D₁ → ℝ) (dy : Fin D₂ → ℝ),
      Nf dx ≤ Kp * splitThrough T C Nf c (α / γ) dx + Kw * (α * Nc (dy - B dx)) +
        Ky * Nc dy) :
    MidpointCoercive (boxMarginalNegLog D₁ a b (fun x y ↦ Ψ x + P x y)) S
      (fun dy ↦ (1 - τ) * splitThrough (fun z ↦ B (T z)) C Nc c (α / (1 + γ * b2)) dy -
        ((εΨ + ε₁) * Ky + ε₂) * Nc dy) G_P N₂ := by
  have hmidbox : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      (∀ i, x' i ∈ Set.Icc a b) → ∀ i, (x i + x' i) / 2 ∈ Set.Icc a b :=
    fun x x' hx hx' i ↦ by
      have h1 := hx i
      have h2 := hx' i
      exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have h := midpointCoercive_boxMarginal_of_joint_penalty_step hlt D₁ D₂ D₁ hG hTΨ
    (φ := fun x _ ↦ x) (P := P) (qP := qP) (r := fun _ _ ↦ 0)
    (qS := fun dy ↦ (1 - τ) * splitThrough (fun z ↦ B (T z)) C Nc c (α / (1 + γ * b2)) dy -
      ((εΨ + ε₁) * Ky + ε₂) * Nc dy) (S := S) (G'_Ψ := 0) (G_P := G_P) (N₂ := N₂)
    hcont (fun x hx _ _ ↦ hbox x hx)
    (fun x x' hx hx' y _ y' _ ↦ ⟨hbox _ (hmidbox x x' hx hx'), hbox _ (hmidbox x x' hx hx'), by
      change N (fun k ↦ (x k + x' k) / 2 - (x k + x' k) / 2) ≤ 0 / 8
      have e : (fun k ↦ (x k + x' k) / 2 - (x k + x' k) / 2) = fun _ : Fin D₁ ↦ (0 : ℝ) := by
        funext k
        ring
      rw [e]
      linarith only [hN0]⟩)
    hPmid
    (fun x x' _ _ y _ y' _ ↦ by
      have h := step_coercivity_with_errors T B hT hB hC hNf hNc hpar hb2 hK2 hc hα hγ
        (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) hεΨ hε₁ hτK hτW hτ1
        (hΨq _) (hPq _ _) (hchart _ _)
      change (1 - τ) * splitThrough (fun z ↦ B (T z)) C Nc c (α / (1 + γ * b2))
          (fun j ↦ y j - y' j) - ((εΨ + ε₁) * Ky + ε₂) * Nc (fun j ↦ y j - y' j) ≤
        qΨ (fun k ↦ x k - x' k) + qP (fun i ↦ x i - x' i) (fun j ↦ y j - y' j) - G * 0
      linarith only [h])
    (fun x _ y _ y' _ ↦ by
      rw [sub_self, abs_zero, zero_mul])
    hlipP
  rw [zero_add] at h
  exact h

end

end Aperanton.LadderStepInTheSplitFormWithErrorsProportionalToTheNormsOfTheDisplacements4D
