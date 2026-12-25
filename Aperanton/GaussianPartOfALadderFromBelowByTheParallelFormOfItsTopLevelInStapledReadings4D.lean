/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
import Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
import Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
import Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
/-!
# The Gaussian part of a ladder from below by the parallel form of its top level

Namespace
`Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`splitThrough`, `splitThrough_le`, `le_splitThrough` of root 2284; `coarseCurlForm` and
`mul_linkNormSq_add_le` of root 2466; `coarseCurlForm_add_latticeGrad` of root 2469; `seqAvg`,
`seqAvg_curl_le` of root 2474; `stapAvg`, `StapContracts`, `seqStap`,
`seqStap_sub_seqAvg_modulo_grad`, `splitThrough_step_seqStap` of root 2477; the contraction
`17/36` on Euclidean fields of root 2482; `linkNormSq` of root 2417.

## What it proves

1. `parallel_arith_gen`, `splitThrough_mono_coeff`: the arithmetic of two split forms with a
   constant `M`; the split form does not fall when its two coefficients rise.
2. `splitThrough_seqStap_ge_parallel`: THE SPLIT FORM THROUGH THE STAPLED READINGS OF A LEVEL
   FROM BELOW BY THE PARALLEL FORM OF THE LEVEL, WITH ONE ADDITIVE LOSS: for `0 ≤ κ`, `0 < t`,
   `Mc κ / t ≤ c` and a field `Y` of a level `j ≤ K`:
   `splitThrough id curl |·|² (c - Mc κ / t) (κ / (1 + t)) Y
      ≤ splitThrough (seqStap Ns j) curl |·|² c κ Y`.
3. `chainKappa b a κ₀`: the coefficient of the remainder along a ladder with the sharpnesses
   `a`, `1 / κ (j + 1) = 1 / a j + b / κ j`; `chainKappa_pos`; `chainKappa_ge`: it stays above
   `amin (1 - b)` when the sharpnesses are at least `amin`; `chainKappa_le`: it is at most
   `amax` when they are at most `amax`.
4. `splitThrough_seqStap_le_chain`: THE GAUSSIAN PART OF THE EXPONENT OF A LADDER FROM BELOW
   BY THE SPLIT FORM OF ITS TOP LEVEL: for fields `Y i` of the levels `i ≤ k ≤ K`:
   `splitThrough (seqStap Ns k) curl |·|² c (chainKappa b a κ₀ k) (Y k)
      ≤ c · curl (Y 0) + Σ_{i < k} a i · |Y (i + 1) - stapAvg (Y i)|²`.
5. `ladder_gaussian_ge_parallel`: THE SAME FROM BELOW BY THE PARALLEL FORM OF THE TOP LEVEL
   WITH NO NUMBER OF LEVELS IN THE CONSTANTS: with sharpnesses in `[amin, amax]`, `0 < t` and
   `Mc amax / t ≤ c`:
   `splitThrough id curl |·|² (c - Mc amax / t) (amin (1 - b) / (1 + t)) (Y k)
      ≤ c · curl (Y 0) + Σ_{i < k} a i · |Y (i + 1) - stapAvg (Y i)|²`.
6. `ladder_gaussian_ge_parallel_euclidean`: for fields with values in a Euclidean space, with
   no hypothesis on the reading: the coefficients `c - 10533 amax / t` and
   `(19/36) amin / (1 + t)`.

## The row

Root 2477 bounds the curl form of the stapled reading of a level by `2 + 48 Mc` times the
finest curl form, and its modulus divides the coefficient `c` of the curl form by that
constant. The split form itself is carried through the levels by `splitThrough_step_seqStap`
with its coefficient `c` unchanged, and the readings of a finest field through the stapled
averages and through the sixteen-offset averages differ at a level, up to a gradient, by a
field of squared norm at most `Mc` times the finest curl form, where the sixteen-offset
reading has the curl bound with the constant ONE (root 2474). So the split form of a level is
at least the parallel form of the level with the coefficient `c - Mc κ / t`: the loss is ONE
additive term, of the order of the coefficient `κ` of the remainder, at the level where the
form is read, and no factor of a level. Statement 4 is the chain of the steps from the finest
level: the curl form of the finest field at the coefficient `c` plus the squared distances of
every field to the stapled average of the field below it, at the sharpnesses of the levels,
is at least the split form of the top field. Statement 5 joins the two with the bounds of
the coefficient of the remainder.

## The constants at the values the hypotheses force

At `b = 17/36`, `θ = 1/2`, `Mc = 10533` (statement 6), `t = 1`: the coefficients are
`c - 10533 amax` and `(19/72) amin`. For the sharpness `a_ker β` at every level and
`c = (β/2)(1 - θ') σ` (the setting of root 2445): the condition reads
`a_ker ≤ (1 - θ') σ / 21066`, and the loss is the share `21066 a_ker / ((1 - θ') σ)` of `c`;
at `a_ker = 10⁻¹⁷` it is below `10⁻¹¹` for `(1 - θ') σ ≥ 1/40`.

## The controls

At the desk. `k = 0`: statement 5 reads `splitThrough id … (Y 0) ≤ c · curl (Y 0)`, which
holds at the pair `(Y 0, 0)`. Exact readings `Y (i + 1) = stapAvg (Y i)`: the sum is zero
and statement 4 reads the split form of `seqStap Ns k (Y 0)` at most `c · curl (Y 0)`, the
pair `(Y 0, 0)` again. `Mc = 0` is not admitted by `hfix`.

## The field it works towards

The lower half of part (d1) of the rung theorem at every rung below the top with constants
free of the number of the rungs, the Gaussian part with the first coefficient kept: the
lower bound of the split form that `step_coercivity_of_splitThrough` (root 2284) and
`midpointCoercive_boxMarginal_of_splitThrough_step` (root 2331) carry, the input `hcoer` of
the step of root 851. The statements it is on the way to: `hrung` and `hmom` of
`annulus_moment_of_rung_contractions_and_level_differences` (root 2455) at the levels below
the top, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)

/-! ## Section 1. The arithmetic of the parallel form, and the split form in its coefficients -/

/-- The arithmetic of the comparison of two split forms, with a constant `M`. -/
theorem parallel_arith_gen {c κ t M Cc Cf Nr Ne Ny : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (hc : M * κ / t ≤ c) (hA : Cc ≤ Cf) (hB : Ne ≤ M * Cf)
    (hQ : t * Ny ≤ t * (1 + t) * Nr + (1 + t) * Ne) :
    (c - M * κ / t) * Cc + κ / (1 + t) * Ny ≤ c * Cf + κ * Nr := by
  have h1t : 0 < 1 + t := by linarith
  have ha0 : 0 ≤ κ / (1 + t) := div_nonneg hκ h1t.le
  have hb0 : 0 ≤ κ / t := div_nonneg hκ ht.le
  have hc0 : 0 ≤ c - M * κ / t := sub_nonneg.mpr hc
  have ha : κ / (1 + t) * (1 + t) = κ := div_mul_cancel₀ κ (ne_of_gt h1t)
  have hb : κ / t * t = κ := div_mul_cancel₀ κ (ne_of_gt ht)
  have h3a := mul_le_mul_of_nonneg_left hQ ha0
  have e1 : κ / (1 + t) * (t * (1 + t) * Nr + (1 + t) * Ne) =
      t * (κ * Nr + κ / t * Ne) := by
    linear_combination (t * Nr + Ne) * ha - Ne * hb
  have h3 : t * (κ / (1 + t) * Ny) ≤ t * (κ * Nr + κ / t * Ne) := by
    linarith [h3a, e1]
  have h4 := le_of_mul_le_mul_left h3 ht
  have h5 := mul_le_mul_of_nonneg_left hB hb0
  have h6 := mul_le_mul_of_nonneg_left hA hc0
  have hcb : M * κ / t = M * (κ / t) := mul_div_assoc M κ t
  rw [hcb] at h6 ⊢
  have e2 : (c - M * (κ / t)) * Cf + (κ * Nr + κ / t * (M * Cf)) = c * Cf + κ * Nr := by ring
  linarith [h4, h5, h6, e2]

/-- The split form does not fall when its two coefficients rise. -/
theorem splitThrough_mono_coeff {E₀ E : Type*} [AddCommGroup E] [Nonempty E₀] (T : E₀ → E)
    {C : E₀ → ℝ} {N : E → ℝ} (hC : ∀ z, 0 ≤ C z) (hN : ∀ ρ, 0 ≤ N ρ) {c c' κ κ' : ℝ}
    (hc' : 0 ≤ c') (hκ' : 0 ≤ κ') (hc : c' ≤ c) (hκ : κ' ≤ κ) (Y : E) :
    splitThrough T C N c' κ' Y ≤ splitThrough T C N c κ Y := by
  refine le_splitThrough _ _ _ _ _ fun z ρ hzρ ↦ ?_
  have h := splitThrough_le T hC hN hc' hκ' hzρ
  have h1 := mul_le_mul_of_nonneg_right hc (hC z)
  have h2 := mul_le_mul_of_nonneg_right hκ (hN ρ)
  linarith [h, h1, h2]

/-! ## Section 2. The split form of a level from below by the parallel form of the level -/

/-- **THE SPLIT FORM THROUGH THE STAPLED READINGS OF A LEVEL FROM BELOW BY THE PARALLEL FORM OF
    THE LEVEL, WITH ONE ADDITIVE LOSS.** Under the contraction `b` of the stapled average at
    every level and `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`: for `0 ≤ κ`, `0 < t`, `Mc κ / t ≤ c`
    and every field `Y` of a level `j ≤ K`:

        splitThrough id curl |·|² (c - Mc κ / t) (κ / (1 + t)) Y
          ≤ splitThrough (seqStap Ns j) curl |·|² c κ Y. -/
theorem splitThrough_seqStap_ge_parallel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b θ Mc : ℝ} (hb : 0 ≤ b)
    (hθ : 0 < θ) (hMc : 0 ≤ Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b) {j : ℕ} (hj : j ≤ K)
    {c κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) (hc : Mc * κ / t ≤ c) (Y : Link4D (Ns j) → E) :
    splitThrough (fun Z : Link4D (Ns j) → E ↦ Z) coarseCurlForm linkNormSq
        (c - Mc * κ / t) (κ / (1 + t)) Y ≤
      splitThrough (seqStap Ns j) coarseCurlForm linkNormSq c κ Y := by
  have h1t : 0 < 1 + t := by linarith
  refine le_splitThrough _ _ _ _ _ fun z ρ hzρ ↦ ?_
  obtain ⟨ψ, hψ⟩ := seqStap_sub_seqAvg_modulo_grad Ns hNs hb hθ hMc hfix hcon j hj z
  have hsplit : (seqAvg Ns j z + latticeGrad4D ψ) +
      (Y - (seqAvg Ns j z + latticeGrad4D ψ)) = Y := add_sub_cancel _ _
  have h0 := splitThrough_le (fun Z : Link4D (Ns j) → E ↦ Z)
    (C := coarseCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hc) (div_nonneg hκ h1t.le) hsplit
  have hA : coarseCurlForm (seqAvg Ns j z + latticeGrad4D ψ) ≤ coarseCurlForm z := by
    rw [coarseCurlForm_add_latticeGrad]
    exact seqAvg_curl_le Ns hNs j hj z
  have hY : Y - (seqAvg Ns j z + latticeGrad4D ψ) =
      ρ + (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ) := by
    rw [← hzρ]
    abel
  have hQ := mul_linkNormSq_add_le ht.le ρ
    (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ)
  rw [← hY] at hQ
  exact le_trans h0 (parallel_arith_gen hκ ht hc hA hψ hQ)

/-! ## Section 3. The coefficient of the remainder along a ladder -/

/-- The coefficient of the remainder at the level `j` of a ladder with the sharpnesses `a` and
    the contraction `b`: `1 / κ (j + 1) = 1 / a j + b / κ j`. -/
def chainKappa (b : ℝ) (a : ℕ → ℝ) (κ₀ : ℝ) : ℕ → ℝ
  | 0 => κ₀
  | j + 1 => a j / (1 + a j / chainKappa b a κ₀ j * b)

theorem chainKappa_succ (b : ℝ) (a : ℕ → ℝ) (κ₀ : ℝ) (j : ℕ) :
    chainKappa b a κ₀ (j + 1) = a j / (1 + a j / chainKappa b a κ₀ j * b) := rfl

/-- The coefficient is positive at every level below `K` when the sharpnesses are. -/
theorem chainKappa_pos {b : ℝ} (hb : 0 < b) (a : ℕ → ℝ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {K : ℕ}
    (ha : ∀ j < K, 0 < a j) : ∀ k ≤ K, 0 < chainKappa b a κ₀ k
  | 0, _ => hκ₀
  | k + 1, hk => by
      have hk' : k < K := Nat.lt_of_succ_le hk
      have ih := chainKappa_pos hb a hκ₀ ha k hk'.le
      have hak := ha k hk'
      have h1 : 0 < 1 + a k / chainKappa b a κ₀ k * b := by
        have := mul_pos (div_pos hak ih) hb
        linarith
      rw [chainKappa_succ]
      exact div_pos hak h1

/-- The coefficient stays above `amin (1 - b)` when the sharpnesses are at least `amin`. -/
theorem chainKappa_ge {b amin : ℝ} (hb : 0 < b) (hb1 : b < 1) (hamin : 0 < amin)
    (a : ℕ → ℝ) {κ₀ : ℝ} (hκ₀ : amin * (1 - b) ≤ κ₀) {K : ℕ} (ha : ∀ j < K, amin ≤ a j) :
    ∀ k ≤ K, amin * (1 - b) ≤ chainKappa b a κ₀ k
  | 0, _ => hκ₀
  | k + 1, hk => by
      have hk' : k < K := Nat.lt_of_succ_le hk
      have ih := chainKappa_ge hb hb1 hamin a hκ₀ ha k hk'.le
      have hm : 0 < amin * (1 - b) := mul_pos hamin (by linarith)
      have hκk : 0 < chainKappa b a κ₀ k := lt_of_lt_of_le hm ih
      have hak : amin ≤ a k := ha k hk'
      have hak0 : 0 < a k := lt_of_lt_of_le hamin hak
      have h1 : 0 < 1 + a k / chainKappa b a κ₀ k * b := by
        have := mul_pos (div_pos hak0 hκk) hb
        linarith
      have h2 : amin * (1 - b) * (a k / chainKappa b a κ₀ k) ≤ a k := by
        rw [mul_div_assoc', div_le_iff₀ hκk]
        nlinarith [mul_le_mul_of_nonneg_left ih hak0.le]
      rw [chainKappa_succ, le_div_iff₀ h1]
      have h3 := mul_le_mul_of_nonneg_right h2 hb.le
      have h4 : amin * (1 - b) ≤ a k * (1 - b) :=
        mul_le_mul_of_nonneg_right hak (by linarith)
      nlinarith [h3, h4]

/-- The coefficient is at most the largest sharpness below the level, or its first value. -/
theorem chainKappa_le {b amax : ℝ} (hb : 0 < b) (a : ℕ → ℝ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ₀' : κ₀ ≤ amax) {K : ℕ} (ha : ∀ j < K, 0 < a j) (ha' : ∀ j < K, a j ≤ amax) :
    ∀ k ≤ K, chainKappa b a κ₀ k ≤ amax
  | 0, _ => hκ₀'
  | k + 1, hk => by
      have hk' : k < K := Nat.lt_of_succ_le hk
      have hκk := chainKappa_pos hb a hκ₀ ha k hk'.le
      have hak := ha k hk'
      have h0 : 0 ≤ a k / chainKappa b a κ₀ k * b := (mul_pos (div_pos hak hκk) hb).le
      rw [chainKappa_succ]
      exact (div_le_self hak.le (by linarith)).trans (ha' k hk')

/-! ## Section 4. The Gaussian part of the exponent of a ladder -/

/-- The squared norm of the zero field is zero. -/
theorem linkNormSq_zero {E : Type*} [NormedAddCommGroup E] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] : linkNormSq (0 : Link4D Nc → E) = 0 := by
  unfold linkNormSq
  simp

/-- **THE GAUSSIAN PART OF THE EXPONENT OF A LADDER FROM BELOW BY THE SPLIT FORM OF ITS TOP
    LEVEL.** For fields `Y i` of the levels `i ≤ k` of a ladder with the sharpnesses `a i > 0`
    and the contraction `b` of the stapled average at every level:

        splitThrough (seqStap Ns k) curl |·|² c (chainKappa b a κ₀ k) (Y k)
          ≤ c · curl (Y 0) + Σ_{i < k} a i · |Y (i + 1) - stapAvg (Y i)|². -/
theorem splitThrough_seqStap_le_chain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b : ℝ} (hb : 0 < b)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b) {c : ℝ} (hc : 0 ≤ c)
    (a : ℕ → ℝ) (ha : ∀ j < K, 0 < a j) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (Y : (j : ℕ) → Link4D (Ns j) → E) :
    ∀ k ≤ K, splitThrough (seqStap Ns k) coarseCurlForm linkNormSq c (chainKappa b a κ₀ k)
        (Y k) ≤
      c * coarseCurlForm (Y 0) + ∑ i ∈ Finset.range k,
        a i * linkNormSq (Y (i + 1) - stapAvg (Nc := Ns (i + 1)) (Y i))
  | 0, _ => by
      have h := splitThrough_le (seqStap (E := E) Ns 0) (C := coarseCurlForm)
        (N := linkNormSq) (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc hκ₀.le
        (show seqStap Ns 0 (Y 0) + 0 = Y 0 from add_zero _)
      rw [linkNormSq_zero, mul_zero, add_zero] at h
      rw [Finset.sum_range_zero, add_zero]
      exact h
  | k + 1, hk => by
      have hk' : k < K := Nat.lt_of_succ_le hk
      have ih := splitThrough_seqStap_le_chain Ns hNs hb hcon hc a ha hκ₀ Y k hk'.le
      have hκk := chainKappa_pos hb a hκ₀ ha k hk'.le
      have hak := ha k hk'
      have hγ : 0 < a k / chainKappa b a κ₀ k := div_pos hak hκk
      have hstep := splitThrough_step_seqStap Ns hNs hk' hb (hcon k hk') hc hak.le hγ
        (Y k) (Y (k + 1))
      have e1 : a k / (a k / chainKappa b a κ₀ k) = chainKappa b a κ₀ k := by
        have hak0 : a k ≠ 0 := hak.ne'
        have hκ0 : chainKappa b a κ₀ k ≠ 0 := hκk.ne'
        field_simp
      rw [e1, ← chainKappa_succ b a κ₀ k] at hstep
      rw [Finset.sum_range_succ]
      linarith [hstep, ih]

/-- **THE GAUSSIAN PART OF THE EXPONENT OF A LADDER FROM BELOW BY THE PARALLEL FORM OF ITS TOP
    LEVEL, WITH NO NUMBER OF LEVELS IN THE CONSTANTS.** With sharpnesses in `[amin, amax]`, the
    contraction `b < 1` at every level and `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`: for `0 < t`,
    `Mc amax / t ≤ c` and fields `Y i` of the levels `i ≤ k ≤ K`:

        splitThrough id curl |·|² (c - Mc amax / t) (amin (1 - b) / (1 + t)) (Y k)
          ≤ c · curl (Y 0) + Σ_{i < k} a i · |Y (i + 1) - stapAvg (Y i)|². -/
theorem ladder_gaussian_ge_parallel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b θ Mc : ℝ} (hb : 0 < b)
    (hb1 : b < 1) (hθ : 0 < θ) (hMc : 0 ≤ Mc)
    (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b) {c amin amax t : ℝ}
    (hamin : 0 < amin) (hmm : amin ≤ amax) (a : ℕ → ℝ) (ha : ∀ j < K, amin ≤ a j)
    (ha' : ∀ j < K, a j ≤ amax) (ht : 0 < t) (hc : Mc * amax / t ≤ c)
    (Y : (j : ℕ) → Link4D (Ns j) → E) {k : ℕ} (hk : k ≤ K) :
    splitThrough (fun Z : Link4D (Ns k) → E ↦ Z) coarseCurlForm linkNormSq
        (c - Mc * amax / t) (amin * (1 - b) / (1 + t)) (Y k) ≤
      c * coarseCurlForm (Y 0) + ∑ i ∈ Finset.range k,
        a i * linkNormSq (Y (i + 1) - stapAvg (Nc := Ns (i + 1)) (Y i)) := by
  have h1b : 0 < 1 - b := by linarith
  have hκ₀ : 0 < amin * (1 - b) := mul_pos hamin h1b
  have hκ₀' : amin * (1 - b) ≤ amax := by nlinarith [mul_pos hamin hb, hmm]
  have ha0 : ∀ j < K, 0 < a j := fun j hj ↦ lt_of_lt_of_le hamin (ha j hj)
  have h1t : 0 < 1 + t := by linarith
  have hc0 : 0 ≤ c := by
    have h : 0 ≤ Mc * amax / t :=
      div_nonneg (mul_nonneg hMc (hamin.le.trans hmm)) ht.le
    linarith
  have hlo := chainKappa_ge hb hb1 hamin a (le_refl (amin * (1 - b))) ha k hk
  have hhi := chainKappa_le hb a hκ₀ hκ₀' ha0 ha' k hk
  have hκpos := chainKappa_pos hb a hκ₀ ha0 k hk
  have hck0 : Mc * chainKappa b a (amin * (1 - b)) k / t ≤ Mc * amax / t :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hMc) ht.le
  have hck : Mc * chainKappa b a (amin * (1 - b)) k / t ≤ c := hck0.trans hc
  have hchain := splitThrough_seqStap_le_chain Ns hNs hb hcon hc0 a ha0 hκ₀ Y k hk
  have hpar := splitThrough_seqStap_ge_parallel Ns hNs hb.le hθ hMc hfix hcon hk hκpos.le ht
    hck (Y k)
  have hmono := splitThrough_mono_coeff (fun Z : Link4D (Ns k) → E ↦ Z)
    (C := coarseCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hc) (div_nonneg hκ₀.le h1t.le)
    (sub_le_sub_left hck0 c)
    (div_le_div_of_nonneg_right hlo h1t.le) (Y k)
  exact hmono.trans (hpar.trans hchain)

/-! ## Section 5. Fields with values in a Euclidean space: no hypothesis on the reading -/

/-- **THE GAUSSIAN PART OF THE EXPONENT OF A LADDER, FOR FIELDS WITH VALUES IN A EUCLIDEAN
    SPACE.** With sharpnesses in `[amin, amax]`, `0 < t` and `10533 amax / t ≤ c`:

        splitThrough id curl |·|² (c - 10533 amax / t) ((19/36) amin / (1 + t)) (Y k)
          ≤ c · curl (Y 0) + Σ_{i < k} a i · |Y (i + 1) - stapAvg (Y i)|². -/
theorem ladder_gaussian_ge_parallel_euclidean {ι : Type*} [Fintype ι] (Ns : ℕ → Fin 4 → ℕ)
    [∀ j μ, NeZero (Ns j μ)] {K : ℕ} (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    {c amin amax t : ℝ} (hamin : 0 < amin) (hmm : amin ≤ amax) (a : ℕ → ℝ)
    (ha : ∀ j < K, amin ≤ a j) (ha' : ∀ j < K, a j ≤ amax) (ht : 0 < t)
    (hc : 10533 * amax / t ≤ c) (Y : (j : ℕ) → Link4D (Ns j) → EuclideanSpace ℝ ι) {k : ℕ}
    (hk : k ≤ K) :
    splitThrough (fun Z : Link4D (Ns k) → EuclideanSpace ℝ ι ↦ Z) coarseCurlForm linkNormSq
        (c - 10533 * amax / t) (19 / 36 * amin / (1 + t)) (Y k) ≤
      c * coarseCurlForm (Y 0) + ∑ i ∈ Finset.range k,
        a i * linkNormSq (Y (i + 1) - stapAvg (Nc := Ns (i + 1)) (Y i)) := by
  have h := ladder_gaussian_ge_parallel Ns hNs (b := 17 / 36) (θ := 1 / 2) (Mc := 10533)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj ↦ stapContracts_euclidean (stapContracts_real (hNs j hj))) hamin hmm a ha ha' ht
    hc Y hk
  have e : amin * (1 - 17 / 36) / (1 + t) = 19 / 36 * amin / (1 + t) := by ring
  rw [e] at h
  exact h

end

end Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D
