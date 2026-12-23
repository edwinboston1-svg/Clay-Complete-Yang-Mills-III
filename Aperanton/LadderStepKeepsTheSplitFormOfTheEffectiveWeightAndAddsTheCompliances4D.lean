/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
/-!
# The step of the ladder keeps the split form of the effective weight and adds the compliances

Namespace
`Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`MidpointCoercive` and the step `midpointCoercive_boxMarginal_of_ladder_step` of root 851 (the
statement carried along the ladder of block steps: midpoint convexity with a defect `q`, any
function of the displacement, and a bound of the first differences; the step takes the block
coercivity `qS (y - y') ≤ qΨ (φ x y - φ x' y') + qP (x - x') - G r` as its input `hcoer`), and
its form with a joint penalty, `midpointCoercive_boxMarginal_of_joint_penalty_step` (root 862).

## What it proves

1. `splitValues`, `splitThrough`: THE SPLIT FORM THROUGH A MAP `T`: the infimum over the pairs
   `(z, ρ)` with `T z + ρ = Z` of `c * C z + κ * N ρ`. `splitThrough_le` (at most the value of
   every split), `le_splitThrough` (a number below every value is below it),
   `splitThrough_nonneg`, `splitValues_nonempty`, `splitValues_bddBelow`.
2. `splitThrough_step`: THE STEP KEEPS THE SPLIT FORM AND ADDS THE COMPLIANCES. `T` additive
   from the source of the form `C` into the fine level, `B` additive from the fine level into
   the coarse level, `Nc` with `Nc (u + v) ≤ (1 + θ) Nc u + (1 + 1/θ) Nc v`, and the
   contraction of the remainder `hK2`: for every fine `ρ` there is a `w` in the source that
   does not change `C` with `Nc (B ρ - B (T w)) ≤ b2 * Nf ρ`. Then for every fine `Z` and
   coarse `Y`:

       splitThrough (B ∘ T) C Nc c (a / (1 + γ b2)) Y
         ≤ splitThrough T C Nf c (a / γ) Z + a * Nc (Y - B Z).

   `splitThrough_step_of_contraction`: the same from `Nc (B ρ) ≤ b2 * Nf ρ`.
3. `stepCompliance`, `stepCompliance_pos`, `stepCompliance_le`: the factors
   `γ (k + 1) = 1 + γ k * b2`; for `b2 < 1` every one is at most `max γ₀ (1 / (1 - b2))`.
4. `norm_le_splitThrough_add_kernel`: THE MODULUS AT A LEVEL. With the curl form `Cc` of the
   level (`Cc (u + v) ≤ 2 Cc u + 2 Cc v`, `Cc ρ ≤ m N ρ`), `Cc (T z) ≤ KU * C z`, and at `Z`
   the inequality of the chart `N Z ≤ Kp * Cc Z + Kw * K' Z`:

       N Z ≤ max (2 Kp KU / c) (2 Kp m / κ) * splitThrough T C N c κ Z + Kw * K' Z.

5. `midpointCoercive_of_defect_le`: `MidpointCoercive` holds with every smaller defect.
   `step_coercivity_of_splitThrough`: the input `hcoer` of the step of root 851 with the defect
   `splitThrough (B ∘ T) C Nc c (a / (1 + γ b2)) - (eΨ + eP + R)`, from a fine defect at least
   the split form of the fine level less `eΨ` and a kernel defect at least
   `a * Nc (Y - B Z)` less `eP`.

## The row

Root 862 realises the step of root 851 on two levels with scalar constants: the curl defect of
the level below carries the factor `min (1/73776, a_0/144)` and the modulus the factor
`a_1 / 2048`, a factor at each level. Here the defect of every level is the split form through
the iterated block average `T = B_k ∘ … ∘ B_1` of a field of the FINEST level: the part of the
displacement that is the image of a finest field `z` is paid by the finest form `c * C z`, with
the same `c` at every level, and the remainder by `(a / γ) N`. The step is exact for this
class: given a split `Z = T z + ρ` of the fine displacement, the coarse displacement splits as
`Y = B (T z) + ((Y - B Z) + B ρ)`, and the squared norm of the sum of the kernel's residual and
the image of the fine remainder is at most `(1 + γ b2)` times the first plus
`(1 + 1 / (γ b2))` times the second. The compliance `γ / a` of the remainder becomes
`(1 + γ b2) / a`: one over the sharpness of the kernel is added to `b2` times the compliance
above, as for two springs in a row.

## The constants at the values the hypotheses force

`b2` is the square of the norm of the block average on the remainders, modulo the directions
of the source that `C` does not see (the gauge directions). On link fields that do not vary
inside a block the block average of two links over sixteen parallel lines has `b2 = 1/4`, and
then every factor is at most `max γ₀ (4/3)`: the remainder keeps at least three quarters of
the sharpness of one kernel at every level. At `b2 = 1` the factors are `γ₀ + k`: the modulus
falls like one over the number of the levels. The modulus of 4 is one over
`max (2 Kp KU / c) (2 Kp m / κ)` with `κ = a / γ`; it holds no number of levels when `KU` and
`γ` hold none.

## The controls

`T` the identity, `C` and `N` the square of a norm: the split form is the parallel sum
`c κ / (c + κ)` times the square (root 848's two-block Gaussian). `a = 0`: the step reads
`0 ≤ splitThrough …`, the nonnegativity.

## The field it works towards

The input `hcoer` of the step of root 851 at every level below the top: the midpoint
convexity of the effective weight of every level with a modulus free of the number of the
levels, the lower half of part (d1) of the rung theorem (the plan of the seven statements,
section 3), which the fields `hrung`, `hpos`, `hneg` of root 2215 ask at the rungs below the
top (the moment clause of root 626, the premise `h2A` of root 1594). The two hypotheses of
the block average that the statements take: the contraction `hK2` of the remainder with
`b2 < 1`, and the bound `Cc (T z) ≤ KU * C z` of the curl form of the iterated block average
of a finest field by the finest curl form.

## The names it supplies

`splitValues`; `splitThrough`; `splitValues_nonempty`; `splitValues_bddBelow`;
`splitThrough_le`; `le_splitThrough`; `splitThrough_nonneg`; `splitThrough_step`;
`splitThrough_step_of_contraction`; `stepCompliance`; `stepCompliance_pos`;
`stepCompliance_le`; `norm_le_splitThrough_add_kernel`; `midpointCoercive_of_defect_le`;
`step_coercivity_of_splitThrough`.
-/

set_option autoImplicit false

namespace Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D

noncomputable section

/-! ## Section 1. The split form through a map -/

/-- The values of the splits of `Z` through `T`: the numbers `c * C z + κ * N ρ` over the
    pairs `(z, ρ)` with `T z + ρ = Z`. -/
def splitValues {E₀ E : Type*} [Add E] (T : E₀ → E) (C : E₀ → ℝ) (N : E → ℝ) (c κ : ℝ)
    (Z : E) : Set ℝ :=
  {t : ℝ | ∃ (z : E₀) (ρ : E), T z + ρ = Z ∧ t = c * C z + κ * N ρ}

/-- **THE SPLIT FORM THROUGH A MAP.** The infimum over the pairs `(z, ρ)` with `T z + ρ = Z`
    of `c * C z + κ * N ρ`: the part `T z` of `Z` is paid by the form `C` at its source, the
    remainder `ρ` by `κ * N`. -/
def splitThrough {E₀ E : Type*} [Add E] (T : E₀ → E) (C : E₀ → ℝ) (N : E → ℝ) (c κ : ℝ)
    (Z : E) : ℝ :=
  sInf (splitValues T C N c κ Z)

/-- Every `Z` has a split. -/
theorem splitValues_nonempty {E₀ E : Type*} [AddCommGroup E] [Nonempty E₀] (T : E₀ → E)
    (C : E₀ → ℝ) (N : E → ℝ) (c κ : ℝ) (Z : E) : (splitValues T C N c κ Z).Nonempty := by
  obtain ⟨z⟩ := (inferInstance : Nonempty E₀)
  exact ⟨c * C z + κ * N (Z - T z), z, Z - T z, add_sub_cancel (T z) Z, rfl⟩

/-- The values of the splits are bounded below by zero. -/
theorem splitValues_bddBelow {E₀ E : Type*} [Add E] (T : E₀ → E) {C : E₀ → ℝ} {N : E → ℝ}
    (hC : ∀ z, 0 ≤ C z) (hN : ∀ ρ, 0 ≤ N ρ) {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ) (Z : E) :
    BddBelow (splitValues T C N c κ Z) := by
  refine ⟨0, ?_⟩
  rintro t ⟨z, ρ, -, rfl⟩
  exact add_nonneg (mul_nonneg hc (hC z)) (mul_nonneg hκ (hN ρ))

/-- The split form is at most the value of every split. -/
theorem splitThrough_le {E₀ E : Type*} [Add E] (T : E₀ → E) {C : E₀ → ℝ} {N : E → ℝ}
    (hC : ∀ z, 0 ≤ C z) (hN : ∀ ρ, 0 ≤ N ρ) {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    {Z : E} {z : E₀} {ρ : E} (h : T z + ρ = Z) :
    splitThrough T C N c κ Z ≤ c * C z + κ * N ρ :=
  csInf_le (splitValues_bddBelow T hC hN hc hκ Z) ⟨z, ρ, h, rfl⟩

/-- A number below the value of every split is below the split form. -/
theorem le_splitThrough {E₀ E : Type*} [AddCommGroup E] [Nonempty E₀] (T : E₀ → E)
    (C : E₀ → ℝ) (N : E → ℝ) (c κ : ℝ) {Z : E} {m : ℝ}
    (h : ∀ (z : E₀) (ρ : E), T z + ρ = Z → m ≤ c * C z + κ * N ρ) :
    m ≤ splitThrough T C N c κ Z := by
  refine le_csInf (splitValues_nonempty T C N c κ Z) ?_
  rintro t ⟨z, ρ, hz, rfl⟩
  exact h z ρ hz

/-- The split form is nonnegative. -/
theorem splitThrough_nonneg {E₀ E : Type*} [AddCommGroup E] [Nonempty E₀] (T : E₀ → E)
    {C : E₀ → ℝ} {N : E → ℝ} (hC : ∀ z, 0 ≤ C z) (hN : ∀ ρ, 0 ≤ N ρ) {c κ : ℝ}
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (Z : E) : 0 ≤ splitThrough T C N c κ Z :=
  le_splitThrough T C N c κ fun z ρ _ ↦
    add_nonneg (mul_nonneg hc (hC z)) (mul_nonneg hκ (hN ρ))

/-! ## Section 2. The step -/

/-- **THE STEP KEEPS THE SPLIT FORM AND ADDS THE COMPLIANCES.** `T` an additive map from the
    source of the form `C` into the fine level, `B` an additive map of the fine level into the
    coarse level, `Nf` and `Nc` nonnegative functions with
    `Nc (u + v) ≤ (1 + θ) Nc u + (1 + 1/θ) Nc v` for `θ > 0` (the square of a seminorm), and
    THE CONTRACTION OF THE REMAINDER: for every fine `ρ` there is a `w` in the source that
    does not change `C` with `Nc (B ρ - B (T w)) ≤ b2 * Nf ρ`. Then for every fine `Z` and
    every coarse `Y`

        splitThrough (B ∘ T) C Nc c (a / (1 + γ b2)) Y
          ≤ splitThrough T C Nf c (a / γ) Z + a * Nc (Y - B Z).

    The coefficient `c` of the form `C` is the same on the two sides; the compliance
    `γ / a` of the remainder becomes `(1 + γ b2) / a`. -/
theorem splitThrough_step {E₀ Ef Ec : Type*} [AddCommGroup E₀] [AddCommGroup Ef]
    [AddCommGroup Ec] [Nonempty E₀]
    (T : E₀ → Ef) (B : Ef → Ec) {C : E₀ → ℝ} {Nf : Ef → ℝ} {Nc : Ec → ℝ}
    (hT : ∀ z w, T (z + w) = T z + T w) (hB : ∀ u v, B (u + v) = B u + B v)
    (hC : ∀ z, 0 ≤ C z) (hNc : ∀ ρ, 0 ≤ Nc ρ)
    (hpar : ∀ (u v : Ec) (θ : ℝ), 0 < θ →
      Nc (u + v) ≤ (1 + θ) * Nc u + (1 + 1 / θ) * Nc v)
    {b2 : ℝ} (hb2 : 0 < b2)
    (hK2 : ∀ ρ : Ef, ∃ w : E₀, (∀ z, C (z + w) = C z) ∧ Nc (B ρ - B (T w)) ≤ b2 * Nf ρ)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ) (Z : Ef) (Y : Ec) :
    splitThrough (fun z ↦ B (T z)) C Nc c (a / (1 + γ * b2)) Y ≤
      splitThrough T C Nf c (a / γ) Z + a * Nc (Y - B Z) := by
  have hγb : 0 < γ * b2 := mul_pos hγ hb2
  have hγ' : 0 < 1 + γ * b2 := by linarith
  have hκ' : 0 ≤ a / (1 + γ * b2) := div_nonneg ha hγ'.le
  have key : ∀ (z : E₀) (ρ : Ef), T z + ρ = Z →
      splitThrough (fun z ↦ B (T z)) C Nc c (a / (1 + γ * b2)) Y - a * Nc (Y - B Z) ≤
        c * C z + a / γ * Nf ρ := by
    intro z ρ hZ
    obtain ⟨w, hw, hwN⟩ := hK2 ρ
    have hsplit : (fun z ↦ B (T z)) (z + w) + (Y - B (T (z + w))) = Y :=
      add_sub_cancel (B (T (z + w))) Y
    have h1 := splitThrough_le (fun z ↦ B (T z)) hC hNc hc hκ' hsplit
    rw [hw z] at h1
    have hdecomp : Y - B (T (z + w)) = (Y - B Z) + (B ρ - B (T w)) := by
      rw [hT z w, hB (T z) (T w), ← hZ, hB (T z) ρ]
      abel
    have h2 := hpar (Y - B Z) (B ρ - B (T w)) (γ * b2) hγb
    rw [← hdecomp] at h2
    have hone : (0 : ℝ) ≤ 1 + 1 / (γ * b2) := by
      have : 0 ≤ 1 / (γ * b2) := div_nonneg zero_le_one hγb.le
      linarith
    have h3 : Nc (Y - B (T (z + w))) ≤
        (1 + γ * b2) * Nc (Y - B Z) + (1 + 1 / (γ * b2)) * (b2 * Nf ρ) :=
      h2.trans (by linarith [mul_le_mul_of_nonneg_left hwN hone])
    have h4 := mul_le_mul_of_nonneg_left h3 hκ'
    have hE : a / (1 + γ * b2) *
        ((1 + γ * b2) * Nc (Y - B Z) + (1 + 1 / (γ * b2)) * (b2 * Nf ρ)) =
        a * Nc (Y - B Z) + a / γ * Nf ρ := by
      have hγne : γ ≠ 0 := hγ.ne'
      have hb2ne : b2 ≠ 0 := hb2.ne'
      have hγ'ne : 1 + γ * b2 ≠ 0 := hγ'.ne'
      field_simp
      ring
    rw [hE] at h4
    linarith
  have hfin := le_splitThrough T C Nf c (a / γ) key
  linarith

/-- The step with the plain contraction `Nc (B ρ) ≤ b2 * Nf ρ` of the remainder. -/
theorem splitThrough_step_of_contraction {E₀ Ef Ec : Type*} [AddCommGroup E₀]
    [AddCommGroup Ef] [AddCommGroup Ec] [Nonempty E₀]
    (T : E₀ → Ef) (B : Ef → Ec) {C : E₀ → ℝ} {Nf : Ef → ℝ} {Nc : Ec → ℝ}
    (hT : ∀ z w, T (z + w) = T z + T w) (hB : ∀ u v, B (u + v) = B u + B v)
    (hC : ∀ z, 0 ≤ C z) (hNc : ∀ ρ, 0 ≤ Nc ρ)
    (hpar : ∀ (u v : Ec) (θ : ℝ), 0 < θ →
      Nc (u + v) ≤ (1 + θ) * Nc u + (1 + 1 / θ) * Nc v)
    {b2 : ℝ} (hb2 : 0 < b2) (hK2 : ∀ ρ : Ef, Nc (B ρ) ≤ b2 * Nf ρ)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ) (Z : Ef) (Y : Ec) :
    splitThrough (fun z ↦ B (T z)) C Nc c (a / (1 + γ * b2)) Y ≤
      splitThrough T C Nf c (a / γ) Z + a * Nc (Y - B Z) := by
  have hT0 : T 0 = 0 := by
    have h := hT 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hB0 : B 0 = 0 := by
    have h := hB 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  refine splitThrough_step T B hT hB hC hNc hpar hb2 (fun ρ ↦ ⟨0, fun z ↦ ?_, ?_⟩) hc ha hγ Z Y
  · rw [add_zero]
  · rw [hT0, hB0, sub_zero]
    exact hK2 ρ

/-! ## Section 3. The compliances of a ladder of steps -/

/-- The compliance factor after `k` steps with the contraction `b2`, from `γ₀`:
    `γ (k + 1) = 1 + γ k * b2`. -/
def stepCompliance (b2 γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 => 1 + stepCompliance b2 γ₀ k * b2

/-- The compliance factors are positive. -/
theorem stepCompliance_pos {b2 γ₀ : ℝ} (hb2 : 0 ≤ b2) (hγ₀ : 0 < γ₀) :
    ∀ k : ℕ, 0 < stepCompliance b2 γ₀ k
  | 0 => hγ₀
  | k + 1 => by
      have h := stepCompliance_pos hb2 hγ₀ k
      change 0 < 1 + stepCompliance b2 γ₀ k * b2
      have : 0 ≤ stepCompliance b2 γ₀ k * b2 := mul_nonneg h.le hb2
      linarith

/-- **THE COMPLIANCES DO NOT GROW.** For a contraction `b2 < 1` the compliance factor after
    any number of steps is at most `max γ₀ (1 / (1 - b2))`. -/
theorem stepCompliance_le {b2 γ₀ : ℝ} (hb2 : 0 ≤ b2) (hb21 : b2 < 1) (hγ₀ : 0 < γ₀) :
    ∀ k : ℕ, stepCompliance b2 γ₀ k ≤ max γ₀ (1 / (1 - b2))
  | 0 => le_max_left _ _
  | k + 1 => by
      have h := stepCompliance_le hb2 hb21 hγ₀ k
      have h1b : 0 < 1 - b2 := by linarith
      have hM : 1 / (1 - b2) ≤ max γ₀ (1 / (1 - b2)) := le_max_right _ _
      have hM1 : 1 ≤ max γ₀ (1 / (1 - b2)) * (1 - b2) := by
        have h2 := mul_le_mul_of_nonneg_right hM h1b.le
        have e : 1 / (1 - b2) * (1 - b2) = 1 := by
          have h1bne : 1 - b2 ≠ 0 := h1b.ne'
          field_simp
        rw [e] at h2
        exact h2
      change 1 + stepCompliance b2 γ₀ k * b2 ≤ max γ₀ (1 / (1 - b2))
      have h3 := mul_le_mul_of_nonneg_right h hb2
      nlinarith

/-! ## Section 4. The split form with the kernel of the next step is coercive -/

/-- **THE MODULUS AT A LEVEL.** On a level with the squared norm `N`, the curl form `Cc`
    (`Cc (u + v) ≤ 2 Cc u + 2 Cc v`, `Cc ρ ≤ m N ρ`), the bound `Cc (T z) ≤ KU * C z` of the
    curl form of the images by the form at the source, and at the point `Z` the inequality of
    the chart `N Z ≤ Kp * Cc Z + Kw * K' Z` (`K' Z` the form of the kernel of the next step at
    a fixed field of the level below): then

        N Z ≤ max (2 Kp KU / c) (2 Kp m / κ) * splitThrough T C N c κ Z + Kw * K' Z. -/
theorem norm_le_splitThrough_add_kernel {E₀ E : Type*} [AddCommGroup E] [Nonempty E₀]
    (T : E₀ → E) {C : E₀ → ℝ} {N Cc K' : E → ℝ}
    (hC : ∀ z, 0 ≤ C z) (hN : ∀ ρ, 0 ≤ N ρ)
    (hCc2 : ∀ u v, Cc (u + v) ≤ 2 * Cc u + 2 * Cc v)
    {m KU Kp Kw c κ : ℝ} (hCcN : ∀ ρ, Cc ρ ≤ m * N ρ) (hU : ∀ z, Cc (T z) ≤ KU * C z)
    (hKU : 0 ≤ KU) (hKp : 0 ≤ Kp) (hc : 0 < c) (hκ : 0 < κ)
    {Z : E} (hchart : N Z ≤ Kp * Cc Z + Kw * K' Z) :
    N Z ≤ max (2 * Kp * KU / c) (2 * Kp * m / κ) * splitThrough T C N c κ Z +
      Kw * K' Z := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max (2 * Kp * KU / c) (2 * Kp * m / κ) := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 2 * Kp * KU / c ≤ A := by
    rw [hA]
    exact le_max_left _ _
  have hA2 : 2 * Kp * m / κ ≤ A := by
    rw [hA]
    exact le_max_right _ _
  have hA0 : 0 ≤ A :=
    le_trans (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hKp) hKU) hc.le) hA1
  have key : ∀ (z : E₀) (ρ : E), T z + ρ = Z →
      N Z - Kw * K' Z ≤ A * (c * C z + κ * N ρ) := by
    intro z ρ hZ
    have h1 : Cc Z ≤ 2 * Cc (T z) + 2 * Cc ρ := by
      rw [← hZ]
      exact hCc2 (T z) ρ
    have h2 := hU z
    have h3 := hCcN ρ
    have h4 : Kp * Cc Z ≤ Kp * (2 * (KU * C z) + 2 * (m * N ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKp
    have h5 : 2 * Kp * KU * C z ≤ A * (c * C z) := by
      have h6 := mul_le_mul_of_nonneg_right hA1 (mul_nonneg hc.le (hC z))
      have e : 2 * Kp * KU / c * (c * C z) = 2 * Kp * KU * C z := by
        field_simp
      rw [e] at h6
      exact h6
    have h7 : 2 * Kp * m * N ρ ≤ A * (κ * N ρ) := by
      have h8 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg hκ.le (hN ρ))
      have e : 2 * Kp * m / κ * (κ * N ρ) = 2 * Kp * m * N ρ := by
        field_simp
      rw [e] at h8
      exact h8
    nlinarith
  rcases hA0.eq_or_lt with hA00 | hApos
  · obtain ⟨z⟩ := (inferInstance : Nonempty E₀)
    have h := key z (Z - T z) (add_sub_cancel (T z) Z)
    rw [← hA00] at h ⊢
    linarith
  · have h9 : (N Z - Kw * K' Z) / A ≤ splitThrough T C N c κ Z :=
      le_splitThrough T C N c κ fun z ρ hZ ↦ by
        rw [div_le_iff₀ hApos]
        have := key z ρ hZ
        linarith
    rw [div_le_iff₀ hApos] at h9
    linarith

/-! ## Section 5. The statement carried along the ladder, with a smaller defect -/

/-- The statement `MidpointCoercive` holds with every defect below its defect. -/
theorem midpointCoercive_of_defect_le {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    {q q' : (Fin n → ℝ) → ℝ} {G : ℝ} {N : (Fin n → ℝ) → ℝ}
    (h : MidpointCoercive Ψ S q G N) (hq : ∀ u, q' u ≤ q u) :
    MidpointCoercive Ψ S q' G N :=
  ⟨fun u hu u' hu' hm ↦ by
    have h1 := h.mid u hu u' hu' hm
    have h2 := hq (fun i ↦ u i - u' i)
    linarith, h.lip⟩

/-- **THE COERCIVITY INPUT OF THE STEP FROM THE SPLIT FORMS.** If the defect of the fine weight
    at the fine displacement `Z` is at least the split form of the fine level less `eΨ`, and
    the defect of the kernel at the pair is at least `a * Nc (Y - B Z)` less `eP`, then the
    split form of the coarse level at `Y` less `eΨ + eP + R` is at most
    `qΨ + qP - R`: the hypothesis `hcoer` of the step of root 851 with the defect
    `splitThrough (B ∘ T) C Nc c (a / (1 + γ b2)) - (eΨ + eP + R)`. -/
theorem step_coercivity_of_splitThrough {E₀ Ef Ec : Type*} [AddCommGroup E₀]
    [AddCommGroup Ef] [AddCommGroup Ec] [Nonempty E₀]
    (T : E₀ → Ef) (B : Ef → Ec) {C : E₀ → ℝ} {Nf : Ef → ℝ} {Nc : Ec → ℝ}
    (hT : ∀ z w, T (z + w) = T z + T w) (hB : ∀ u v, B (u + v) = B u + B v)
    (hC : ∀ z, 0 ≤ C z) (hNc : ∀ ρ, 0 ≤ Nc ρ)
    (hpar : ∀ (u v : Ec) (θ : ℝ), 0 < θ →
      Nc (u + v) ≤ (1 + θ) * Nc u + (1 + 1 / θ) * Nc v)
    {b2 : ℝ} (hb2 : 0 < b2)
    (hK2 : ∀ ρ : Ef, ∃ w : E₀, (∀ z, C (z + w) = C z) ∧ Nc (B ρ - B (T w)) ≤ b2 * Nf ρ)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ) (Z : Ef) (Y : Ec)
    {qΨ qP eΨ eP R : ℝ} (hΨ : splitThrough T C Nf c (a / γ) Z - eΨ ≤ qΨ)
    (hP : a * Nc (Y - B Z) - eP ≤ qP) :
    splitThrough (fun z ↦ B (T z)) C Nc c (a / (1 + γ * b2)) Y - (eΨ + eP + R) ≤
      qΨ + qP - R := by
  have h := splitThrough_step T B hT hB hC hNc hpar hb2 hK2 hc ha hγ Z Y
  linarith

end

end Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
