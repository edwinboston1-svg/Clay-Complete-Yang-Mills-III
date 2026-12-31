/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D

/-!
# The covariance along a chain of means with a cutoff at every level, against weights of the levels

Namespace `Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D`.

## What it binds

`IsMean E`: a functional of the functions on a measurable space that is additive, homogeneous and
monotone on the bounded measurable ones (`BddMeas`, root 2680) and one at the function one.
`MeanChain r mean step`: a mean at each of the levels `0, …, r` and, for each step `i < r`, a mean
of the functions of the level `i + 1` at every point of the level `i`, with
`mean (i + 1) f = mean i (step i f)`. `CutChain r step A B T χ`: the blocks `A i`, `B i` of two
functions `A r` and `B r ≥ 0` of the last level (`A i = step i A (i + 1)`), a cutoff `χ i` with
values in `[0, 1]` at every level, and THE CUT BLOCKS `T r = B r`,
`T i = step i (χ (i + 1) T (i + 1))`.

## What it proves

1. THE COVARIANCE UNDER ONE MEAN (`IsMean.cov_le`, `IsMean.cov_le_const`, `IsMean.cov_split_le`),
   and `IsMean.cov_cut_le`: if the covariance of `P`, `|P| ≤ C`, and a cut function `T ≤ B` is
   bounded across a ring with the number `K` and the cutoff `χ`, it is at most
   `C (K + E (1 - χ)) E B + 2 C E ((1 - χ) B)`.
2. WHAT THE CUTOFFS TAKE AWAY (`CutChain.mean_sub_le`):
   `mean i (B i - T i) ≤ Σ_(i < l ≤ r) mean l ((1 - χ l) B l)`.
3. THE PAIRING (`CutChain.pairing_le`): let `P 0 = 0`, `|P i| ≤ CP i`, and at every step `j < r`, at
   the points where `χ j` is not zero, let the covariance of `P (j + 1)` and `T (j + 1)` be bounded
   across a ring with the number `K j`. Then

       |mean r (A r B r)| ≤
         Σ_(l ≤ r) mean l ((|A l - P l| + 2 (Σ_(i ≤ l) CP (i + 1)) (1 - χ l)) B l) +
         Σ_(l < r) mean l ((step l |A (l + 1) - P (l + 1)| +
           CP (l + 1) (K l + step l (1 - χ (l + 1)))) B l) .

## The proof

The mean of `A (j + 1) B (j + 1)` less that of `A j B j` is the mean of the level `j` of the
covariance of the step. The covariance is that of `A - P` against `B`, of `P` against the cut block
and of `P` against the block less the cut block; where the cutoff of the level `j` vanishes the
second is at most `2 CP B`, which is `2 CP (1 - χ j) B`. The third is a sum over the levels behind,
and the double sum over steps and levels is read level by level.

## The row

Roots 2656 to 2671 pair the centred conditional mean of a cell field with functions of the outside
against weights of the levels, under a mixing of every step at all fields off an exceptional set;
the exceptional sets enter as one number times a power of the bound of the conditional mean. Here
every place where a cutoff fails is a weight of its own level against the block of that level, so
that in the moment of the order `n` it is counted with the `n`-th root of its probability at that
level, and no other term is left.

## The constants at the values the hypotheses force

With `CP i` growing like `16 ^ i` the sum `Σ_(i ≤ l) CP (i + 1)` is at most `16 / 15` times its last
term. AGAINST THE QUANTITY IT STANDS BESIDE: for `|A r| ≤ CP r` the trivial bound of the left side
is `CP r mean r (B r)`; the weights are smaller than `CP r` when `K l CP (l + 1)` and the means of
`1 - χ l` are.

## The controls

With `r = 0` the statement is `|mean 0 (A 0 B 0)| ≤ mean 0 ((|A 0| + 2 CP 1 (1 - χ 0)) B 0)`. With
the cutoffs one, `T i = B i` and every term with `1 - χ` is zero. The forged claim leaves the levels
behind the first one out of the statement 2.

## The field it works towards

The first clause of the statement on annulus orders (root 2371), the second premise of the end
theorem of SU(2) (root 2769): the levels are the fields of a ladder of block steps, `A r` the cell
field less its mean, `B r` a function of the links outside a ball, and the bound across a ring is
the one of a block step whose density has a four-point inequality.

## The names it supplies

`IsMean`; `bddMeas_abs`; `bddMeas_sub`; `IsMean.sub`; `IsMean.const`; `IsMean.nonneg`;
`IsMean.le_const`; `IsMean.abs_le`; `IsMean.cov_le`; `IsMean.cov_le_const`; `IsMean.cov_cut_le`;
`IsMean.cov_split_le`; `MeanChain`; `CutChain`; `CutChain.bounds`; `CutChain.nonneg`;
`CutChain.mean_sub_le`; `upWeight`; `downWeight`; `bddMeas_upWeight`; `bddMeas_downWeight`;
`CutChain.step_term`; `sum_steps_le_sum_levels`; `CutChain.pairing_le`.

## The domain of the statements

Every sequence of measurable spaces; no topology, no group and no lattice enters.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D

noncomputable section

open MeasureTheory Finset
open scoped BigOperators
open Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
  (BddMeas bddMeas_const bddMeas_mul bddMeas_add bddMeas_const_mul)

/-! ## Section 1. A mean, and the covariance under it -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A MEAN**: additive, homogeneous and monotone on the bounded measurable functions, with the
    value one at the function one. -/
structure IsMean (E : (Ω → ℝ) → ℝ) : Prop where
  add : ∀ f g : Ω → ℝ, BddMeas f → BddMeas g → E (fun x ↦ f x + g x) = E f + E g
  smul : ∀ (c : ℝ) (f : Ω → ℝ), E (fun x ↦ c * f x) = c * E f
  mono : ∀ f g : Ω → ℝ, BddMeas f → BddMeas g → (∀ x, f x ≤ g x) → E f ≤ E g
  one : E (fun _ ↦ 1) = 1

theorem bddMeas_abs {f : Ω → ℝ} (hf : BddMeas f) : BddMeas fun x ↦ |f x| := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.abs, C, fun x ↦ by rw [abs_abs]; exact hC x⟩

theorem bddMeas_sub {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas fun x ↦ f x - g x := by
  have h := bddMeas_add hf (bddMeas_const_mul (-1) hg)
  have e : (fun x ↦ f x - g x) = fun x ↦ f x + -1 * g x := funext fun x ↦ by ring
  rw [e]
  exact h

variable {E : (Ω → ℝ) → ℝ}

theorem IsMean.sub (h : IsMean E) {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    E (fun x ↦ f x - g x) = E f - E g := by
  have e : (fun x ↦ f x - g x) = fun x ↦ f x + -1 * g x := funext fun x ↦ by ring
  rw [e, h.add f _ hf (bddMeas_const_mul (-1) hg), h.smul]
  ring

theorem IsMean.const (h : IsMean E) (c : ℝ) : E (fun _ ↦ c) = c := by
  have k := h.smul c fun _ ↦ 1
  simp only [mul_one] at k
  rw [k, h.one, mul_one]

theorem IsMean.nonneg (h : IsMean E) {f : Ω → ℝ} (hf : BddMeas f) (hf0 : ∀ x, 0 ≤ f x) :
    0 ≤ E f := by
  have k := h.mono (fun _ ↦ 0) f (bddMeas_const 0) hf hf0
  rwa [h.const] at k

theorem IsMean.le_const (h : IsMean E) {f : Ω → ℝ} (hf : BddMeas f) {C : ℝ}
    (hC : ∀ x, f x ≤ C) : E f ≤ C := by
  have k := h.mono f (fun _ ↦ C) hf (bddMeas_const C) hC
  rwa [h.const] at k

theorem IsMean.abs_le (h : IsMean E) {f : Ω → ℝ} (hf : BddMeas f) : |E f| ≤ E fun x ↦ |f x| := by
  have hn := h.mono (fun x ↦ -1 * f x) _ (bddMeas_const_mul (-1) hf) (bddMeas_abs hf) fun x ↦ by
    rw [neg_one_mul]
    exact neg_le_abs (f x)
  rw [h.smul] at hn
  rw [_root_.abs_le]
  constructor
  · linarith
  · exact h.mono f _ hf (bddMeas_abs hf) fun x ↦ le_abs_self (f x)

/-- The covariance of a function and a nonnegative one is at most the mean of the modulus of the
    first times the second plus the product of the two means. -/
theorem IsMean.cov_le (h : IsMean E) {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g)
    (hg0 : ∀ x, 0 ≤ g x) :
    |E (fun x ↦ f x * g x) - E f * E g| ≤
      E (fun x ↦ |f x| * g x) + E (fun x ↦ |f x|) * E g := by
  have h1 : |E fun x ↦ f x * g x| ≤ E fun x ↦ |f x| * g x := by
    refine (h.abs_le (bddMeas_mul hf hg)).trans (le_of_eq (congrArg E (funext fun x ↦ ?_)))
    rw [abs_mul, abs_of_nonneg (hg0 x)]
  have h2 : |E f * E g| ≤ E (fun x ↦ |f x|) * E g := by
    rw [abs_mul, abs_of_nonneg (h.nonneg hg hg0)]
    exact mul_le_mul_of_nonneg_right (h.abs_le hf) (h.nonneg hg hg0)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The covariance of a function bounded by `C` and a nonnegative one. -/
theorem IsMean.cov_le_const (h : IsMean E) {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |E (fun x ↦ f x * g x) - E f * E g| ≤ 2 * C * E g := by
  have h1 : E (fun x ↦ |f x| * g x) ≤ C * E g := by
    rw [← h.smul]
    exact h.mono _ _ (bddMeas_mul (bddMeas_abs hf) hg) (bddMeas_const_mul C hg)
      fun x ↦ mul_le_mul_of_nonneg_right (hC x) (hg0 x)
  have h2 : E (fun x ↦ |f x|) * E g ≤ C * E g :=
    mul_le_mul_of_nonneg_right (h.le_const (bddMeas_abs hf) hC) (h.nonneg hg hg0)
  have h3 := h.cov_le hf hg hg0
  linarith

/-- **THE COVARIANCE WITH A CUTOFF, IN MEANS OF THE SECOND FUNCTION ALONE**: from the bound of the
    covariance of a function `P` bounded by `C` and a cut function `T` across a ring, with the
    number `K` and the cutoff `χ`, for a function `B ≥ T`. -/
theorem IsMean.cov_cut_le (h : IsMean E) {P T B χ : Ω → ℝ} (hP : BddMeas P) (hT : BddMeas T)
    (hB : BddMeas B) (hχ : BddMeas χ) (hT0 : ∀ x, 0 ≤ T x) (hTB : ∀ x, T x ≤ B x)
    (hχ1 : ∀ x, χ x ≤ 1) {C K : ℝ} (hK : 0 ≤ K) (hC : ∀ x, |P x| ≤ C)
    (hcov : |E (fun x ↦ P x * T x) - E P * E T| ≤ K * (E (fun x ↦ |P x|) * E T) +
      E (fun x ↦ (1 - χ x) * (|P x| * T x)) +
      (E (fun x ↦ (1 - χ x) * |P x|) * E T + E (fun x ↦ |P x|) * E fun x ↦ (1 - χ x) * T x)) :
    |E (fun x ↦ P x * T x) - E P * E T| ≤
      C * (K + E fun x ↦ 1 - χ x) * E B + 2 * C * E fun x ↦ (1 - χ x) * B x := by
  have hω : BddMeas fun x ↦ 1 - χ x := bddMeas_sub (bddMeas_const 1) hχ
  have hω0 : ∀ x, 0 ≤ 1 - χ x := fun x ↦ by linarith [hχ1 x]
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (hT0 x).trans (hTB x)
  have hPa := bddMeas_abs hP
  have hT1 : E T ≤ E B := h.mono _ _ hT hB hTB
  have hT2 := h.nonneg hT hT0
  have hP1 : E (fun x ↦ |P x|) ≤ C := h.le_const hPa hC
  have hP2 : 0 ≤ E fun x ↦ |P x| := h.nonneg hPa fun x ↦ abs_nonneg _
  have hC0 : 0 ≤ C := hP2.trans hP1
  have hW : E (fun x ↦ (1 - χ x) * T x) ≤ E fun x ↦ (1 - χ x) * B x :=
    h.mono _ _ (bddMeas_mul hω hT) (bddMeas_mul hω hB)
      fun x ↦ mul_le_mul_of_nonneg_left (hTB x) (hω0 x)
  have hW0 : 0 ≤ E fun x ↦ (1 - χ x) * T x :=
    h.nonneg (bddMeas_mul hω hT) fun x ↦ mul_nonneg (hω0 x) (hT0 x)
  have k1 : K * (E (fun x ↦ |P x|) * E T) ≤ C * K * E B := by
    calc K * (E (fun x ↦ |P x|) * E T) ≤ K * (C * E B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP1 hT1 hT2 hC0) hK
      _ = C * K * E B := by ring
  have k2 : E (fun x ↦ (1 - χ x) * (|P x| * T x)) ≤ C * E fun x ↦ (1 - χ x) * B x := by
    rw [← h.smul]
    refine h.mono _ _ (bddMeas_mul hω (bddMeas_mul hPa hT))
      (bddMeas_const_mul C (bddMeas_mul hω hB)) fun x ↦ ?_
    calc (1 - χ x) * (|P x| * T x) ≤ (1 - χ x) * (C * B x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hC x) (hTB x) (hT0 x) hC0) (hω0 x)
      _ = C * ((1 - χ x) * B x) := by ring
  have k3 : E (fun x ↦ (1 - χ x) * |P x|) * E T ≤ C * (E fun x ↦ 1 - χ x) * E B := by
    have a1 : E (fun x ↦ (1 - χ x) * |P x|) ≤ C * E fun x ↦ 1 - χ x := by
      rw [← h.smul]
      refine h.mono _ _ (bddMeas_mul hω hPa) (bddMeas_const_mul C hω) fun x ↦ ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (hω0 x)
    exact mul_le_mul a1 hT1 hT2 (mul_nonneg hC0 (h.nonneg hω hω0))
  have k4 : E (fun x ↦ |P x|) * E (fun x ↦ (1 - χ x) * T x) ≤ C * E fun x ↦ (1 - χ x) * B x :=
    mul_le_mul hP1 hW hW0 hC0
  calc |E (fun x ↦ P x * T x) - E P * E T| ≤ _ := hcov
    _ ≤ C * K * E B + C * E (fun x ↦ (1 - χ x) * B x) +
        (C * (E fun x ↦ 1 - χ x) * E B + C * E fun x ↦ (1 - χ x) * B x) :=
      add_le_add (add_le_add k1 k2) (add_le_add k3 k4)
    _ = C * (K + E fun x ↦ 1 - χ x) * E B + 2 * C * E fun x ↦ (1 - χ x) * B x := by ring

/-- **THE COVARIANCE OF TWO FUNCTIONS IN THREE PARTS**: the one of `A - P` against `B`, the one of
    `P` against the cut function `T`, and the one of `P` against `B - T`. -/
theorem IsMean.cov_split_le (h : IsMean E) {A P T B : Ω → ℝ} (hA : BddMeas A) (hP : BddMeas P)
    (hT : BddMeas T) (hB : BddMeas B) (hT0 : ∀ x, 0 ≤ T x) (hTB : ∀ x, T x ≤ B x) {C D : ℝ}
    (hC : ∀ x, |P x| ≤ C) (hcut : |E (fun x ↦ P x * T x) - E P * E T| ≤ D) :
    |E (fun x ↦ A x * B x) - E A * E B| ≤
      E (fun x ↦ |A x - P x| * B x) + E (fun x ↦ |A x - P x|) * E B + D +
        2 * C * E fun x ↦ B x - T x := by
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ (hT0 x).trans (hTB x)
  have hAP := bddMeas_sub hA hP
  have hBT := bddMeas_sub hB hT
  have c1 := h.cov_le hAP hB hB0
  have c2 := h.cov_le_const hP hBT (fun x ↦ sub_nonneg.mpr (hTB x)) hC
  have e1 : E (fun x ↦ (A x - P x) * B x) = E (fun x ↦ A x * B x) - E fun x ↦ P x * B x := by
    rw [← h.sub (bddMeas_mul hA hB) (bddMeas_mul hP hB)]
    exact congrArg E (funext fun x ↦ by ring)
  have e2 : E (fun x ↦ P x * (B x - T x)) = E (fun x ↦ P x * B x) - E fun x ↦ P x * T x := by
    rw [← h.sub (bddMeas_mul hP hB) (bddMeas_mul hP hT)]
    exact congrArg E (funext fun x ↦ by ring)
  rw [e1, h.sub hA hP] at c1
  rw [e2, h.sub hB hT] at c2
  rw [h.sub hB hT]
  have e3 : E (fun x ↦ A x * B x) - E A * E B =
      (E (fun x ↦ A x * B x) - E (fun x ↦ P x * B x) - (E A - E P) * E B) +
        (E (fun x ↦ P x * T x) - E P * E T) +
        (E (fun x ↦ P x * B x) - E (fun x ↦ P x * T x) - E P * (E B - E T)) := by ring
  rw [e3]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add c1 hcut)) c2)

end Mean

/-! ## Section 2. A chain of means with a cutoff at every level -/

section Chain

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **A CHAIN OF MEANS** with `r` steps: a mean at every level `i ≤ r`, and for each step `i < r` a
    mean of the functions of the level `i + 1` at every point of the level `i`, with the tower
    property `mean (i + 1) f = mean i (step i f)`. -/
structure MeanChain (r : ℕ) (mean : (i : ℕ) → (Ω i → ℝ) → ℝ)
    (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) : Prop where
  mean_isMean : ∀ i ≤ r, IsMean (mean i)
  step_isMean : ∀ i < r, ∀ x : Ω i, IsMean fun f ↦ step i f x
  step_meas : ∀ i < r, ∀ f : Ω (i + 1) → ℝ, BddMeas f → BddMeas (step i f)
  tower : ∀ i < r, ∀ f : Ω (i + 1) → ℝ, BddMeas f → mean (i + 1) f = mean i (step i f)

/-- **THE BLOCKS OF TWO FUNCTIONS OF THE LAST LEVEL AND THE CUT BLOCKS OF THE SECOND**: `A i` and
    `B i` are the blocks of `A r` and of `B r ≥ 0`; `χ i` is a cutoff of the level `i`; the cut
    blocks `T i` start at `B r`, and `T i` is the mean of the step `i` of `χ (i + 1) T (i + 1)`. -/
structure CutChain (r : ℕ) (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ)
    (A B T χ : (i : ℕ) → Ω i → ℝ) : Prop where
  A_meas : ∀ i ≤ r, BddMeas (A i)
  B_meas : ∀ i ≤ r, BddMeas (B i)
  T_meas : ∀ i ≤ r, BddMeas (T i)
  χ_meas : ∀ i ≤ r, BddMeas (χ i)
  χ_nonneg : ∀ i ≤ r, ∀ x, 0 ≤ χ i x
  χ_le : ∀ i ≤ r, ∀ x, χ i x ≤ 1
  B_nonneg : ∀ x, 0 ≤ B r x
  T_top : ∀ x, T r x = B r x
  A_step : ∀ i < r, ∀ x, A i x = step i (A (i + 1)) x
  B_step : ∀ i < r, ∀ x, B i x = step i (B (i + 1)) x
  T_step : ∀ i < r, ∀ x, T i x = step i (fun y ↦ χ (i + 1) y * T (i + 1) y) x

variable {r : ℕ} {mean : (i : ℕ) → (Ω i → ℝ) → ℝ} {step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ}
  {A B T χ P : (i : ℕ) → Ω i → ℝ}

/-- The cut blocks lie between zero and the blocks. -/
theorem CutChain.bounds (hM : MeanChain r mean step) (h : CutChain r step A B T χ) :
    ∀ d i : ℕ, i + d = r → ∀ x : Ω i, 0 ≤ T i x ∧ T i x ≤ B i x := by
  intro d
  induction d with
  | zero =>
    intro i hi x
    obtain rfl : i = r := by omega
    exact ⟨by rw [h.T_top x]; exact h.B_nonneg x, (h.T_top x).le⟩
  | succ d ih =>
    intro i hi x
    have hir : i < r := by omega
    have ih' := ih (i + 1) (by omega)
    have hE := hM.step_isMean i hir x
    have hm := bddMeas_mul (h.χ_meas (i + 1) hir) (h.T_meas (i + 1) hir)
    rw [h.T_step i hir x, h.B_step i hir x]
    exact ⟨hE.nonneg hm fun y ↦ mul_nonneg (h.χ_nonneg (i + 1) hir y) (ih' y).1,
      hE.mono _ _ hm (h.B_meas (i + 1) hir) fun y ↦
        (mul_le_of_le_one_left (ih' y).1 (h.χ_le (i + 1) hir y)).trans (ih' y).2⟩

theorem CutChain.nonneg (hM : MeanChain r mean step) (h : CutChain r step A B T χ) {i : ℕ}
    (hi : i ≤ r) (x : Ω i) : 0 ≤ B i x :=
  have k := h.bounds hM (r - i) i (by omega) x
  k.1.trans k.2

/-- **WHAT THE CUTOFFS TAKE AWAY FROM A BLOCK**: the mean of the block less the cut block is at most
    the sum over the levels behind it of the means of `(1 - χ) B`. -/
theorem CutChain.mean_sub_le (hM : MeanChain r mean step) (h : CutChain r step A B T χ) :
    ∀ d i : ℕ, i + d = r → mean i (fun x ↦ B i x - T i x) ≤
      ∑ l ∈ Finset.Ico (i + 1) (r + 1), mean l fun x ↦ (1 - χ l x) * B l x := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = r := by omega
    have e : (fun x ↦ B i x - T i x) = fun _ ↦ 0 := funext fun x ↦ by rw [h.T_top x, sub_self]
    rw [e, (hM.mean_isMean i le_rfl).const, Finset.Ico_self, Finset.sum_empty]
  | succ d ih =>
    intro i hi
    have hir : i < r := by omega
    have ih' := ih (i + 1) (by omega)
    have b' := h.bounds hM d (i + 1) (by omega)
    have mB := h.B_meas (i + 1) hir
    have mT := h.T_meas (i + 1) hir
    have mχ := h.χ_meas (i + 1) hir
    have mω : BddMeas fun y ↦ 1 - χ (i + 1) y := bddMeas_sub (bddMeas_const 1) mχ
    have e : (fun x ↦ B i x - T i x) =
        step i fun y ↦ B (i + 1) y - χ (i + 1) y * T (i + 1) y := funext fun x ↦ by
      rw [h.B_step i hir x, h.T_step i hir x]
      exact ((hM.step_isMean i hir x).sub mB (bddMeas_mul mχ mT)).symm
    have e2 : (fun y ↦ B (i + 1) y - χ (i + 1) y * T (i + 1) y) =
        fun y ↦ (B (i + 1) y - T (i + 1) y) + (1 - χ (i + 1) y) * T (i + 1) y :=
      funext fun y ↦ by ring
    have hE := hM.mean_isMean (i + 1) hir
    have k : mean (i + 1) (fun y ↦ (1 - χ (i + 1) y) * T (i + 1) y) ≤
        mean (i + 1) fun y ↦ (1 - χ (i + 1) y) * B (i + 1) y :=
      hE.mono _ _ (bddMeas_mul mω mT) (bddMeas_mul mω mB) fun y ↦
        mul_le_mul_of_nonneg_left (b' y).2 (by linarith [h.χ_le (i + 1) hir y])
    rw [e, ← hM.tower i hir _ (bddMeas_sub mB (bddMeas_mul mχ mT)), e2,
      hE.add _ _ (bddMeas_sub mB mT) (bddMeas_mul mω mT),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < r + 1)]
    linarith

/-- The weight of a level from the distance of the block of `A` to `P` and from the place where the
    cutoff of the level fails. -/
def upWeight (A P χ : (i : ℕ) → Ω i → ℝ) (Cs : ℕ → ℝ) (i : ℕ) (x : Ω i) : ℝ :=
  |A i x - P i x| + 2 * Cs i * (1 - χ i x)

/-- The weight of a level from the step behind it: the mean of the step of the distance, and the
    bound `CP (i + 1)` of `P` times the number `K i` of the step plus the mean of the step of the
    place where the next cutoff fails. -/
def downWeight (step : (i : ℕ) → (Ω (i + 1) → ℝ) → Ω i → ℝ) (A P χ : (i : ℕ) → Ω i → ℝ)
    (CP K : ℕ → ℝ) (i : ℕ) (x : Ω i) : ℝ :=
  step i (fun y ↦ |A (i + 1) y - P (i + 1) y|) x +
    CP (i + 1) * (K i + step i (fun y ↦ 1 - χ (i + 1) y) x)

theorem bddMeas_upWeight (h : CutChain r step A B T χ) (hP : ∀ i ≤ r, BddMeas (P i)) (Cs : ℕ → ℝ)
    {i : ℕ} (hi : i ≤ r) : BddMeas (upWeight A P χ Cs i) :=
  bddMeas_add (bddMeas_abs (bddMeas_sub (h.A_meas i hi) (hP i hi)))
    (bddMeas_const_mul _ (bddMeas_sub (bddMeas_const 1) (h.χ_meas i hi)))

theorem bddMeas_downWeight (hM : MeanChain r mean step) (h : CutChain r step A B T χ)
    (hP : ∀ i ≤ r, BddMeas (P i)) (CP K : ℕ → ℝ) {i : ℕ} (hi : i < r) :
    BddMeas (downWeight step A P χ CP K i) :=
  bddMeas_add (hM.step_meas i hi _ (bddMeas_abs (bddMeas_sub (h.A_meas (i + 1) hi)
    (hP (i + 1) hi)))) (bddMeas_const_mul _ (bddMeas_add (bddMeas_const _)
      (hM.step_meas i hi _ (bddMeas_sub (bddMeas_const 1) (h.χ_meas (i + 1) hi)))))

/-- **THE COVARIANCE OF ONE STEP UNDER THE MEAN OF ITS LEVEL.** At the points where the cutoff of
    the level is not zero the covariance of `P (i + 1)` and the cut block is bounded across a ring
    with the number `K i`; at the others nothing is asked. -/
theorem CutChain.step_term (hM : MeanChain r mean step) (h : CutChain r step A B T χ)
    (hP : ∀ i ≤ r, BddMeas (P i)) {CP K : ℕ → ℝ} (hCP : ∀ i ≤ r, ∀ x, |P i x| ≤ CP i) {j : ℕ}
    (hj : j < r) (hCP0 : 0 ≤ CP (j + 1)) (hK : 0 ≤ K j)
    (hcov : ∀ x : Ω j, χ j x ≠ 0 →
      |step j (fun y ↦ P (j + 1) y * T (j + 1) y) x - step j (P (j + 1)) x * step j (T (j + 1)) x| ≤
        K j * (step j (fun y ↦ |P (j + 1) y|) x * step j (T (j + 1)) x) +
          step j (fun y ↦ (1 - χ (j + 1) y) * (|P (j + 1) y| * T (j + 1) y)) x +
          (step j (fun y ↦ (1 - χ (j + 1) y) * |P (j + 1) y|) x * step j (T (j + 1)) x +
            step j (fun y ↦ |P (j + 1) y|) x *
              step j (fun y ↦ (1 - χ (j + 1) y) * T (j + 1) y) x)) :
    |mean (j + 1) (fun y ↦ A (j + 1) y * B (j + 1) y) - mean j fun x ↦ A j x * B j x| ≤
      mean (j + 1) (fun y ↦ |A (j + 1) y - P (j + 1) y| * B (j + 1) y) +
        mean j (fun x ↦ downWeight step A P χ CP K j x * B j x) +
        2 * CP (j + 1) *
          ∑ l ∈ Finset.Ico j (r + 1), mean l fun x ↦ (1 - χ l x) * B l x := by
  have b' := h.bounds hM (r - (j + 1)) (j + 1) (by omega)
  have mA := h.A_meas (j + 1) hj
  have mB := h.B_meas (j + 1) hj
  have mT := h.T_meas (j + 1) hj
  have mP := hP (j + 1) hj
  have mχ := h.χ_meas (j + 1) hj
  have mω : BddMeas fun y ↦ 1 - χ (j + 1) y := bddMeas_sub (bddMeas_const 1) mχ
  have mAj := h.A_meas j hj.le
  have mBj := h.B_meas j hj.le
  have mωj : BddMeas fun x ↦ 1 - χ j x := bddMeas_sub (bddMeas_const 1) (h.χ_meas j hj.le)
  have mD := bddMeas_abs (bddMeas_sub mA mP)
  have hB0 := fun x ↦ h.nonneg hM hj.le x
  have hE := hM.mean_isMean j hj.le
  -- the bound at a point
  have point : ∀ x : Ω j,
      |step j (fun y ↦ A (j + 1) y * B (j + 1) y) x - A j x * B j x| ≤
        step j (fun y ↦ |A (j + 1) y - P (j + 1) y| * B (j + 1) y) x +
          downWeight step A P χ CP K j x * B j x +
          2 * CP (j + 1) * ((1 - χ j x) * B j x +
            (step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x +
              step j (fun y ↦ B (j + 1) y - T (j + 1) y) x)) := fun x ↦ by
    have hs := hM.step_isMean j hj x
    have hω1 : 0 ≤ 1 - χ j x := by linarith [h.χ_le j hj.le x]
    have w0 : 0 ≤ step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x :=
      hs.nonneg (bddMeas_mul mω mB) fun y ↦
        mul_nonneg (by linarith [h.χ_le (j + 1) hj y]) ((b' y).1.trans (b' y).2)
    have w1 : 0 ≤ step j (fun y ↦ 1 - χ (j + 1) y) x :=
      hs.nonneg mω fun y ↦ by linarith [h.χ_le (j + 1) hj y]
    have eB := h.B_step j hj x
    have cut : |step j (fun y ↦ P (j + 1) y * T (j + 1) y) x -
        step j (P (j + 1)) x * step j (T (j + 1)) x| ≤
          CP (j + 1) * (K j + step j (fun y ↦ 1 - χ (j + 1) y) x) * B j x +
            2 * CP (j + 1) * ((1 - χ j x) * B j x +
              step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x) := by
      by_cases hx : χ j x = 0
      · have k := hs.cov_le_const mP mT (fun y ↦ (b' y).1) (hCP (j + 1) hj)
        have k2 : step j (T (j + 1)) x ≤ B j x := by
          rw [eB]
          exact hs.mono _ _ mT mB fun y ↦ (b' y).2
        have k3 : 0 ≤ CP (j + 1) * (K j + step j (fun y ↦ 1 - χ (j + 1) y) x) * B j x :=
          mul_nonneg (mul_nonneg hCP0 (add_nonneg hK w1)) (hB0 x)
        have k4 : 2 * CP (j + 1) * step j (T (j + 1)) x ≤
            2 * CP (j + 1) * ((1 - χ j x) * B j x +
              step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hCP0)
          rw [hx, sub_zero, one_mul]
          linarith
        exact (k.trans k4).trans (le_add_of_nonneg_left k3)
      · have k := hs.cov_cut_le mP mT mB mχ (fun y ↦ (b' y).1) (fun y ↦ (b' y).2)
          (h.χ_le (j + 1) hj) hK (hCP (j + 1) hj) (hcov x hx)
        have k3 : 0 ≤ 2 * CP (j + 1) * ((1 - χ j x) * B j x) :=
          mul_nonneg (mul_nonneg zero_le_two hCP0) (mul_nonneg hω1 (hB0 x))
        rw [eB] at k3 ⊢
        refine k.trans ?_
        rw [mul_add (2 * CP (j + 1))]
        linarith
    have main := hs.cov_split_le mA mP mT mB (fun y ↦ (b' y).1) (fun y ↦ (b' y).2)
      (hCP (j + 1) hj) cut
    rw [h.A_step j hj x]
    have eB' : step j (B (j + 1)) x = B j x := eB.symm
    rw [eB'] at main
    refine main.trans (le_of_eq ?_)
    unfold downWeight
    ring
  -- the mean of the bound
  have m1 := hM.step_meas j hj _ (bddMeas_mul mD mB)
  have m2 := bddMeas_mul (bddMeas_downWeight hM h hP CP K hj) mBj
  have m3 := bddMeas_mul mωj mBj
  have m4 := hM.step_meas j hj _ (bddMeas_mul mω mB)
  have m5 := hM.step_meas j hj _ (bddMeas_sub mB mT)
  have m45 := bddMeas_add m4 m5
  have m345 := bddMeas_const_mul (2 * CP (j + 1)) (bddMeas_add m3 m45)
  have mAB := hM.step_meas j hj _ (bddMeas_mul mA mB)
  have e0 : mean (j + 1) (fun y ↦ A (j + 1) y * B (j + 1) y) - mean j (fun x ↦ A j x * B j x) =
      mean j fun x ↦ step j (fun y ↦ A (j + 1) y * B (j + 1) y) x - A j x * B j x := by
    rw [hM.tower j hj _ (bddMeas_mul mA mB), hE.sub mAB (bddMeas_mul mAj mBj)]
  rw [e0]
  refine (hE.abs_le (bddMeas_sub mAB (bddMeas_mul mAj mBj))).trans ((hE.mono _ _
    (bddMeas_abs (bddMeas_sub mAB (bddMeas_mul mAj mBj)))
    (bddMeas_add (bddMeas_add m1 m2) m345) point).trans ?_)
  have s1 := hE.add _ _ (bddMeas_add m1 m2) m345
  have s2 := hE.add _ _ m1 m2
  have s3 := hE.smul (2 * CP (j + 1)) fun x ↦ (1 - χ j x) * B j x +
    (step j (fun y ↦ (1 - χ (j + 1) y) * B (j + 1) y) x +
      step j (fun y ↦ B (j + 1) y - T (j + 1) y) x)
  have s4 := hE.add _ _ m3 m45
  have s5 := hE.add _ _ m4 m5
  have t1 := hM.tower j hj _ (bddMeas_mul mD mB)
  have t4 := hM.tower j hj _ (bddMeas_mul mω mB)
  have t5 := hM.tower j hj _ (bddMeas_sub mB mT)
  have q := h.mean_sub_le hM (r - (j + 1)) (j + 1) (by omega)
  have sum : ∑ l ∈ Finset.Ico j (r + 1), mean l (fun x ↦ (1 - χ l x) * B l x) =
      mean j (fun x ↦ (1 - χ j x) * B j x) +
        (mean (j + 1) (fun x ↦ (1 - χ (j + 1) x) * B (j + 1) x) +
          ∑ l ∈ Finset.Ico (j + 1 + 1) (r + 1), mean l fun x ↦ (1 - χ l x) * B l x) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < r + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : j + 1 < r + 1)]
  rw [s1, s2, s3, s4, s5, sum, ← t1, ← t4, ← t5]
  have q' := mul_le_mul_of_nonneg_left q (mul_nonneg zero_le_two hCP0)
  linarith

/-- A double sum over the steps `j < r` and the levels `l ≥ j`, read level by level. -/
theorem sum_steps_le_sum_levels {c x : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (hx : ∀ i ≤ r, 0 ≤ x i) :
    ∑ j ∈ Finset.range r, c j * ∑ l ∈ Finset.Ico j (r + 1), x l ≤
      ∑ l ∈ Finset.range (r + 1), (∑ j ∈ Finset.range (l + 1), c j) * x l := by
  have e : ∑ j ∈ Finset.range r, c j * ∑ l ∈ Finset.Ico j (r + 1), x l =
      ∑ l ∈ Finset.range (r + 1), ∑ j ∈ (Finset.range r).filter (· ≤ l), c j * x l := by
    simp only [Finset.mul_sum]
    refine Finset.sum_comm' fun j l ↦ ?_
    simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_filter]
    omega
  rw [e]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
    mul_nonneg (hc j) (hx l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
  rw [Finset.mem_filter] at hj
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)

/-- **THE PAIRING OF TWO FUNCTIONS OF THE LAST LEVEL AGAINST WEIGHTS OF THE LEVELS.** Let `P 0 = 0`,
    `|P i| ≤ CP i`, and at every step `j < r`, at the points where the cutoff `χ j` is not zero, let
    the covariance of `P (j + 1)` and the cut block `T (j + 1)` be bounded across a ring with the
    number `K j`. Then
    `|mean r (A r B r)| ≤ Σ_(l ≤ r) mean l (upWeight l B l) + Σ_(l < r) mean l (downWeight l B l)`
    with `Cs l = Σ_(i ≤ l) CP (i + 1)`: every place where a cutoff fails is a weight of its own
    level against the block `B` of that level. -/
theorem CutChain.pairing_le (hM : MeanChain r mean step) (h : CutChain r step A B T χ)
    (hP : ∀ i ≤ r, BddMeas (P i)) (hP0 : ∀ x, P 0 x = 0) {CP K : ℕ → ℝ} (hCP0 : ∀ i, 0 ≤ CP i)
    (hCP : ∀ i ≤ r, ∀ x, |P i x| ≤ CP i) (hK : ∀ j < r, 0 ≤ K j)
    (hcov : ∀ j < r, ∀ x : Ω j, χ j x ≠ 0 →
      |step j (fun y ↦ P (j + 1) y * T (j + 1) y) x - step j (P (j + 1)) x * step j (T (j + 1)) x| ≤
        K j * (step j (fun y ↦ |P (j + 1) y|) x * step j (T (j + 1)) x) +
          step j (fun y ↦ (1 - χ (j + 1) y) * (|P (j + 1) y| * T (j + 1) y)) x +
          (step j (fun y ↦ (1 - χ (j + 1) y) * |P (j + 1) y|) x * step j (T (j + 1)) x +
            step j (fun y ↦ |P (j + 1) y|) x *
              step j (fun y ↦ (1 - χ (j + 1) y) * T (j + 1) y) x)) :
    |mean r fun x ↦ A r x * B r x| ≤
      ∑ l ∈ Finset.range (r + 1), mean l (fun x ↦
          upWeight A P χ (fun l ↦ ∑ i ∈ Finset.range (l + 1), CP (i + 1)) l x * B l x) +
        ∑ l ∈ Finset.range r, mean l fun x ↦ downWeight step A P χ CP K l x * B l x := by
  have mD : ∀ l ≤ r, BddMeas fun x ↦ |A l x - P l x| * B l x := fun l hl ↦
    bddMeas_mul (bddMeas_abs (bddMeas_sub (h.A_meas l hl) (hP l hl))) (h.B_meas l hl)
  have mW : ∀ l ≤ r, BddMeas fun x ↦ (1 - χ l x) * B l x := fun l hl ↦
    bddMeas_mul (bddMeas_sub (bddMeas_const 1) (h.χ_meas l hl)) (h.B_meas l hl)
  -- the level zero
  have h0 : |mean 0 fun x ↦ A 0 x * B 0 x| ≤ mean 0 fun x ↦ |A 0 x - P 0 x| * B 0 x := by
    refine ((hM.mean_isMean 0 (Nat.zero_le r)).abs_le (bddMeas_mul (h.A_meas 0 (Nat.zero_le r))
      (h.B_meas 0 (Nat.zero_le r)))).trans (le_of_eq (congrArg _ (funext fun x ↦ ?_)))
    rw [hP0, sub_zero, abs_mul, abs_of_nonneg (h.nonneg hM (Nat.zero_le r) x)]
  -- the steps
  have tele : (mean r fun x ↦ A r x * B r x) = (mean 0 fun x ↦ A 0 x * B 0 x) +
      ∑ j ∈ Finset.range r, ((mean (j + 1) fun x ↦ A (j + 1) x * B (j + 1) x) -
        mean j fun x ↦ A j x * B j x) := by
    rw [Finset.sum_range_sub fun j ↦ mean j fun x ↦ A j x * B j x]
    ring
  have steps := Finset.sum_le_sum fun j (hj : j ∈ Finset.range r) ↦
    h.step_term hM hP hCP (Finset.mem_range.mp hj) (hCP0 (j + 1)) (hK j (Finset.mem_range.mp hj))
      (hcov j (Finset.mem_range.mp hj))
  have dbl := sum_steps_le_sum_levels (r := r) (c := fun j ↦ 2 * CP (j + 1))
    (x := fun l ↦ mean l fun x ↦ (1 - χ l x) * B l x)
    (fun i ↦ mul_nonneg zero_le_two (hCP0 (i + 1))) fun l hl ↦
      (hM.mean_isMean l hl).nonneg (mW l hl) fun x ↦
        mul_nonneg (by linarith [h.χ_le l hl x]) (h.nonneg hM hl x)
  have up : ∑ l ∈ Finset.range (r + 1), mean l (fun x ↦
      upWeight A P χ (fun l ↦ ∑ i ∈ Finset.range (l + 1), CP (i + 1)) l x * B l x) =
      (∑ j ∈ Finset.range r, mean (j + 1) fun x ↦ |A (j + 1) x - P (j + 1) x| * B (j + 1) x) +
        (mean 0 fun x ↦ |A 0 x - P 0 x| * B 0 x) +
        ∑ l ∈ Finset.range (r + 1), (∑ j ∈ Finset.range (l + 1), 2 * CP (j + 1)) *
          mean l fun x ↦ (1 - χ l x) * B l x := by
    rw [← Finset.sum_range_succ' fun l ↦ mean l fun x ↦ |A l x - P l x| * B l x,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hE := hM.mean_isMean l hl'
    rw [← Finset.mul_sum, ← hE.smul, ← hE.add _ _ (mD l hl') (bddMeas_const_mul _ (mW l hl'))]
    refine congrArg _ (funext fun x ↦ ?_)
    unfold upWeight
    ring
  rw [tele, up]
  refine (abs_add_le _ _).trans ?_
  have hs := (Finset.abs_sum_le_sum_abs (fun j ↦ (mean (j + 1) fun x ↦ A (j + 1) x * B (j + 1) x) -
    mean j fun x ↦ A j x * B j x) (Finset.range r)).trans steps
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  linarith

end Chain

end

end Aperanton.CovarianceAlongAChainOfMeansWithACutoffAtEveryLevel4D
