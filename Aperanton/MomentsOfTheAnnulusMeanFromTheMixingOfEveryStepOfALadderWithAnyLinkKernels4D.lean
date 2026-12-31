/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
import Aperanton.MomentsOfTheAnnulusMeanFromTheRelativeMixingOfEveryStepOfALadder4D

/-!
# The moments of the annulus mean along a ladder with any link kernels and any costs

Namespace
`Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D`.

## What it binds

`LadderSteps`, `LadderReads`, `LadderLaws`, `ladWeight`, `ladFine`, `ladMean`, `ladStep`, `ladBack`,
`ladBlock`, `ladCov`, `KerMixing` (root 2840): a kernel with link factors and a cost for each step
of a ladder, the weights of its levels, the fine weight of a step, the means of the levels and of
the steps, the blocks of a function of the finest field, and the relative mixing of a step;
`annulusCondCentred`, `ballCondExpect`, `fieldMean`: the conditional mean of a cell field given the
links outside a ball, less its mean; `mixingErr` (root 2671).

## What it proves

THE DATA OF A LADDER OF `r` STEPS, one kernel and one cost for each: for each level `i ≤ r` a set
`T i` of links of the level (the hole of the level) and a continuous function `P i` of the field of
the level, with `P 0 = 0`; for each `i < r` a region `ΛF i` of the level `i` that holds the blocks
read by the link factor of every link of `T i`, a measurable set `E i` of fields of the level `i`, a
number `δ i ≥ 0` and a bound `CP i` of `|P (i + 1)|`; the step `i` has the relative mixing
`KerMixing` at its fine weight between the region `ΛF i` and the set `T (i + 1)` with the number
`δ i` at every field of the level `i` off `E i`, and `P (i + 1)` reads the tree gauge on `ΛF i`.

1. THE UPWARD MEANS. Jensen's inequality for the mean of a function of the field of a level given
   the field of the level above (`ladBack_pow_succ_le`), the transposition
   (`ladMean_mul_ladStep_eq_ladBack`), and A WEIGHT OF A LEVEL CARRIED TO THE FINEST FIELD with its
   moments (`exists_weight_on_the_finest_field`). THE MOMENTS OF THE CONDITIONAL MEAN FROM A WEIGHT
   AT EACH LEVEL (`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights`,
   `ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights`).
2. THE BLOCK OF A FUNCTION OF THE OUTSIDE IS CONSTANT ALONG THE HOLE OF EVERY LEVEL, up to the
   relative error `exp (2 Σ δ) - 1` and the weights of the sets `E`
   (`exists_function_constant_along_the_hole`).
3. THE COVARIANCE OF A LEVEL AGAINST WEIGHTS AT ITS TWO LEVELS from the mixing of its step
   (`ladCov_le_of_mixing_weighted`), and the pairing summed over the levels
   (`ymExpect4D_mul_le_sum_ladMixWeight`).
4. THE MOMENTS OF THE ANNULUS MEAN
   (`ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing`): on a cube that is the finest box
   of the ladder, with every link of `T r` in the ball of the radius `R` about `z`, `F` the cell
   field at `z` less its mean, `θ i > 0` with the sum one and `S` a bound of the centred conditional
   mean, for every `n`:

       E |annulusCondCentred R ψ z| ^ (n + 2) ≤
         Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ ladMean i (ladMixWeight i ^ (n + 2)) +
           (n + 2) ladExceptTotal S ^ (n + 1) ,

   `ladMixWeight i` the weight of the level: the distance of the block of `F` to `P i` and the
   mixing error times `|P i|`, with the one-step mean of the same at the level above;
   `ladExceptTotal` the weights of the sets `E i` with their factors.

## The proof

That of roots 2656, 2663, 2666 and 2671, with the mean of a step with a kernel in the place of the
mean of a stapled step. The costs enter through the fine weight of a step alone: a factor of the
coarse field cancels in the mean of the fine field, and the mean of a function of the coarse field
given the fine one is taken with the kernel times the cost over its mass, a density.

## The row

Root 2671 has the moments for the tower of stapled steps. Here the averages are free, and so are the
costs: the ladder whose averages are the means over the sixteen reflections keeps the 384 symmetries
of the lattice at every level (root 2799), and a cost of the rough plaquettes at every step leaves
the means of the finest field unchanged.

## The constants at the values the hypotheses force

As in root 2671: with `Σ δ ≤ 1/4` the error at every level is at most `4 Σ_(i ≤ l < r) δ l`; with
`θ i = 2 ^ (-(i + 1))` for `i < r` and `θ r = 2 ^ (-r)` a weight of the level `i` whose `(n + 2)`-th
moment is at most `(C 16 ^ (-i)) ^ (n + 2)` contributes
`C ^ (n + 2) 2 ^ (n + 1) 2 ^ (-i (3 n + 7))`, summable over the levels.

## The controls

For `r = 0` the ladder has one level and the weight is `|F|`. With every `P (i + 1) = 0`, `CP i = 0`
and `E i` the whole space no mixing is asked. The forged claim states that the upward mean doubles
the mean of a level; at the function one the two sides are `1` and `2`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371) and of
`CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp` (root 2565), the second premise of the
end theorem of SU(2) (root 2769): its left side is the left side of statement 4 at the cell field.

## The names it supplies

`continuous_ladBack`; `ladBack_nonneg`; `ladBack_pow_succ_le`; `ladMean_mul_ladStep_eq_ladBack`;
`ladMean_ladBack_eq`; `exists_weight_on_the_finest_field`; `ladMean_sum_range`;
`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights`; `ladMean_zero`;
`ladStep_add_of_measurable`; `ladStep_sub_of_measurable`; `ladStep_mono_of_measurable`;
`abs_ladStep_le_ladStep_abs`; `continuous_ladStep_of_measurable`; `ladMean_succ_of_measurable`;
`abs_ladBlock_le_ladBlock_abs`; `abs_ladBlock_le_of_abs_le`;
`exists_function_constant_along_the_hole`; `ladMean_add_of_measurable`;
`ladMean_mono_of_measurable`; `ladStep_cov_le_weighted`; `ladMean_step_cov_le_weighted`;
`ladCov_le_of_mixing_weighted`; `ladMixUp`; `ladMixDown`; `ladMixWeight`; `ladExceptTerm`;
`ladExceptTotal`; `ladMixWeight_nonneg`; `continuous_ladMixUp`; `continuous_ladMixDown`;
`continuous_ladMixWeight`; `ymExpect4D_mul_le_sum_ladMixWeight`;
`ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing`.

## The domain of the statements

Every compact second countable Hausdorff group with a continuous class function, every coupling,
every family of kernels and costs with the laws of a ladder, every ladder whose finest box is a
cube, every radius `R ≥ 1` and every order `n + 2`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.UVCompositeOperatorLocalization4D (ballCondExpect ballLinkPred annulusCondCentred)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  (castCfg continuous_castCfg castCfg_symm_castCfg ymExpect4D_castCfg castLink
    castCfg_agree_of_agree)
open Aperanton.ClaySpecLatticeVariance4D (fieldMean)
open Aperanton.BallConditionalJensenAndAllOrderMoments4D (ymExpect4D_abs_pow_annulusCondCentred_le)
open Aperanton.MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D
  (ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings)
open Aperanton.MomentsOfTheAnnulusMeanFromAWeightAtEachLevelOfALadderByTheUpwardMeans4D
  (pow_succ_tangent_le sum_pow_succ_le_sum_weight)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
  (integrable_of_measurable_of_abs_le)
open Aperanton.RegionConditionalExpectation4D (regionCondExpect regionCondExpect_congr_exterior)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_neg)
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (density_mean_add)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.MomentsOfTheAnnulusMeanFromTheRelativeMixingOfEveryStepOfALadder4D
  (mixingErr mixingErr_nonneg mixingErr_step)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D

noncomputable section

/-! ## Section 1. The upward mean of a step, and the moments from a weight at every level -/

/-- A continuous function on a compact space is bounded. -/
private lemma exists_bound_of_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {f : Ω → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x ↦ by simpa only [Real.norm_eq_abs] using hC x (Set.mem_univ x)⟩

/-- The indicator of a set with the value `1` is bounded by `1` in absolute value. -/
private lemma abs_indicator_one_le {Ω : Type*} (A : Set Ω) (x : Ω) :
    |A.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, abs_one, le_refl]
  · simp only [Set.indicator_of_notMem h, abs_zero, zero_le_one]

private lemma weighted_cov_arith {a1 p1 dA mP t0 e0 CP Hb ε x ind T1 T2 T3 : ℝ}
    (he0 : 0 ≤ e0) (hmP : mP ≤ CP) (hHb : 0 ≤ Hb) (hx : 1 ≤ x)
    (h1 : T1 ≤ (x - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) + 2 * (CP * Hb) * ind)
    (h2 : T2 ≤ a1 + dA * t0)
    (h3 : T3 ≤ ε * p1 + 2 * Hb * CP * e0 + mP * (ε * t0 + 2 * Hb * e0)) :
    T1 + T2 + T3 ≤ a1 + ε * p1 + (dA + (x * (1 + ε) - 1) * mP) * t0 +
      (2 * Hb * CP * (1 + x) * e0 + 2 * (CP * Hb) * ind) := by
  have hpos : 0 ≤ 2 * Hb * e0 * x * (CP - mP) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hHb) he0) (by linarith))
      (sub_nonneg.mpr hmP)
  linarith [hpos, h1, h2, h3]

/-- **`continuous_ladBack`.** The upward mean of a continuous function is continuous in
    the field of the upper level. -/
theorem continuous_ladBack
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd)
    (j : ℕ) {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g) :
    Continuous (fun U ↦ ladBack Nc Kr j g U) :=
  continuous_integral_compact (linkHaar4D G (scaleBox4D j Nc))
    (fun (U : Link4D (scaleBox4D (j + 1) Nc) → G) (V : Link4D (scaleBox4D j Nc) → G) ↦
      facKer G (Kr.ker j) (Kr.cost j) U V * g V)
    (((hKr.step j).continuous_facKer (hKr.cost_cont j) (hKr.cost_pos j)).mul
      (hg.comp continuous_snd))

/-- **`ladBack_nonneg`.** The upward mean of a nonnegative function is nonnegative. -/
theorem ladBack_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd)
    (j : ℕ) {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg0 : ∀ V, 0 ≤ g V)
    (U : Link4D (scaleBox4D (j + 1) Nc) → G) : 0 ≤ ladBack Nc Kr j g U := by
  unfold ladBack
  exact integral_nonneg fun V ↦ mul_nonneg
    ((hKr.step j).facKer_pos (hKr.cost_cont j) (hKr.cost_pos j) U V).le (hg0 V)

/-- **`ladBack_pow_succ_le`.** JENSEN FOR THE UPWARD MEAN: for a continuous `g ≥ 0`,
    `(ladBack g U) ^ (p + 1) ≤ ladBack (g ^ (p + 1)) U`. -/
theorem ladBack_pow_succ_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd)
    (j : ℕ) {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    (hg0 : ∀ V, 0 ≤ g V) (p : ℕ) (U : Link4D (scaleBox4D (j + 1) Nc) → G) :
    ladBack Nc Kr j g U ^ (p + 1) ≤ ladBack Nc Kr j (fun V ↦ g V ^ (p + 1)) U := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ladBack Nc Kr j g U := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact ladBack_nonneg Nc hKr j hg0 U
  let K : (Link4D (scaleBox4D j Nc) → G) → ℝ := fun V ↦
    facKer G (Kr.ker j) (Kr.cost j) U V
  have hKc : Continuous K :=
    ((hKr.step j).continuous_facKer (hKr.cost_cont j) (hKr.cost_pos j)).comp
      (continuous_const.prodMk continuous_id)
  have hK0 : ∀ V, 0 ≤ K V := fun V ↦
    ((hKr.step j).facKer_pos (hKr.cost_cont j) (hKr.cost_pos j) U V).le
  have hK1 : ∫ V, K V ∂(linkHaar4D G (scaleBox4D j Nc)) = 1 :=
    (hKr.step j).integral_facKer (hKr.cost_cont j) (hKr.cost_pos j) U
  have hKg : ∫ V, K V * g V ∂(linkHaar4D G (scaleBox4D j Nc)) = x := hx.symm
  have hi1 : Integrable (fun V ↦ x ^ (p + 1) * K V) (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hKc)
  have hi2 : Integrable (fun V ↦ ((p : ℝ) + 1) * x ^ p * (K V * g V))
      (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hKc.mul hg))
  have hi3 : Integrable (fun V ↦ ((p : ℝ) + 1) * x ^ p * x * K V)
      (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hKc)
  have hi12 : Integrable (fun V ↦ x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V))
      (linkHaar4D G (scaleBox4D j Nc)) := hi1.add hi2
  have hiL : Integrable
      (fun V ↦ x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
        ((p : ℝ) + 1) * x ^ p * x * K V) (linkHaar4D G (scaleBox4D j Nc)) := hi12.sub hi3
  have hi4 : Integrable (fun V ↦ K V * g V ^ (p + 1)) (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_continuous_linkHaar4D G (hKc.mul (hg.pow (p + 1)))
  have hpt : ∀ V, x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
      ((p : ℝ) + 1) * x ^ p * x * K V ≤ K V * g V ^ (p + 1) := by
    intro V
    have ht := pow_succ_tangent_le hx0 (hg0 V) p
    calc x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
          ((p : ℝ) + 1) * x ^ p * x * K V
        = K V * (x ^ (p + 1) + ((p : ℝ) + 1) * x ^ p * (g V - x)) := by ring
      _ ≤ K V * g V ^ (p + 1) := mul_le_mul_of_nonneg_left ht (hK0 V)
  have I1 : ∫ V, x ^ (p + 1) * K V ∂(linkHaar4D G (scaleBox4D j Nc)) = x ^ (p + 1) := by
    rw [integral_const_mul, hK1, mul_one]
  have I2 : ∫ V, ((p : ℝ) + 1) * x ^ p * (K V * g V) ∂(linkHaar4D G (scaleBox4D j Nc)) =
      ((p : ℝ) + 1) * x ^ p * x := by
    rw [integral_const_mul, hKg]
  have I3 : ∫ V, ((p : ℝ) + 1) * x ^ p * x * K V ∂(linkHaar4D G (scaleBox4D j Nc)) =
      ((p : ℝ) + 1) * x ^ p * x := by
    rw [integral_const_mul, hK1, mul_one]
  have hL : ∫ V, (x ^ (p + 1) * K V + ((p : ℝ) + 1) * x ^ p * (K V * g V) -
      ((p : ℝ) + 1) * x ^ p * x * K V) ∂(linkHaar4D G (scaleBox4D j Nc)) = x ^ (p + 1) := by
    rw [integral_sub hi12 hi3, integral_add hi1 hi2, I1, I2, I3]
    ring
  have hm := integral_mono hiL hi4 hpt
  rw [hL] at hm
  rw [← hx]
  exact hm

/-- **`ladMean_mul_ladStep_eq_ladBack`.** THE TRANSPOSITION: for `j < r`, a
    continuous `g` of the field of the level `j` and a continuous `P` of the field of the level
    `j + 1`, the mean at the level `j` of `g` times the one-step mean of `P` is the mean at the
    level `j + 1` of the upward mean of `g` times `P`. -/
theorem ladMean_mul_ladStep_eq_ladBack
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) :
    ladMean s β₀ Nc Kr r j (fun V ↦ g V * ladStep s β₀ Nc Kr r j P V) =
      ladMean s β₀ Nc Kr r (j + 1) (fun U ↦ ladBack Nc Kr j g U * P U) :=
  ladMean_mul_ladStep_of_integrable hs β₀ Nc hKr hj (integrable_continuous_linkHaar4D G
    ((ladWeight_props G hs β₀ Nc hKr r (j + 1)).1.mul hP)) hg

/-- **`ladMean_ladBack_eq`.** For `j < r` the mean at the level `j + 1` of the upward
    mean of a continuous `g` is the mean at the level `j` of `g`. -/
theorem ladMean_ladBack_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g) :
    ladMean s β₀ Nc Kr r (j + 1) (fun U ↦ ladBack Nc Kr j g U) =
      ladMean s β₀ Nc Kr r j g := by
  have h := ladMean_mul_ladStep_eq_ladBack hs β₀ Nc hKr hj hg (P := fun _ ↦ 1) continuous_const
  have e : ∀ V : Link4D (scaleBox4D j Nc) → G, ladStep s β₀ Nc Kr r j (fun _ ↦ 1) V = 1 :=
    fun V ↦ by
      obtain ⟨hFc, hFpos⟩ := ladFine_props G hs β₀ Nc hKr r j
      rw [ladStep_eq_quot s β₀ Nc Kr r j (fun _ ↦ 1) V]
      simp only [mul_one]
      exact div_self ((hKr.step j).link.kerStepWeight_pos G hFc hFpos V).ne'
  simp only [e, mul_one] at h
  exact h.symm

/-- **`exists_weight_on_the_finest_field`.** A WEIGHT OF A LEVEL CARRIED TO THE FINEST
    FIELD: for a continuous `g ≥ 0` of the field of a level `j` with `j + d = r` there is a
    continuous `Gf ≥ 0` of the finest field with: the mean at the level `j` of `g` times the
    block of any continuous `F` is the mean at the level `r` of `Gf F`, and the mean of
    `Gf ^ (p + 1)` is at most the mean at the level `j` of `g ^ (p + 1)`. -/
theorem exists_weight_on_the_finest_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) :
    ∀ (d j : ℕ), j + d = r → ∀ {g : (Link4D (scaleBox4D j Nc) → G) → ℝ}, Continuous g →
      (∀ V, 0 ≤ g V) →
      ∃ Gf : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous Gf ∧ (∀ U, 0 ≤ Gf U) ∧
        (∀ F : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous F →
          ladMean s β₀ Nc Kr r j (fun V ↦ g V * ladBlock s β₀ Nc Kr r F j V) =
            ladMean s β₀ Nc Kr r r (fun U ↦ Gf U * F U)) ∧
        (∀ p : ℕ, ladMean s β₀ Nc Kr r r (fun U ↦ Gf U ^ (p + 1)) ≤
          ladMean s β₀ Nc Kr r j (fun V ↦ g V ^ (p + 1))) := by
  intro d
  induction d with
  | zero =>
    intro j hjr g hg hg0
    obtain rfl : j = r := by omega
    refine ⟨g, hg, hg0, fun F _ ↦ ?_, fun p ↦ le_rfl⟩
    rw [ladBlock_top]
  | succ d ih =>
    intro j hjr g hg hg0
    have hj : j < r := by omega
    have hjr' : j + 1 + d = r := by omega
    have hbc : Continuous (fun U ↦ ladBack Nc Kr j g U) :=
      continuous_ladBack Nc hKr j hg
    have hb0 : ∀ U, 0 ≤ ladBack Nc Kr j g U := fun U ↦
      ladBack_nonneg Nc hKr j hg0 U
    obtain ⟨Gf, hGc, hG0, hGpair, hGmom⟩ := ih (j + 1) hjr' hbc hb0
    refine ⟨Gf, hGc, hG0, fun F hF ↦ ?_, fun p ↦ ?_⟩
    · have hBc := continuous_ladBlock hs β₀ Nc hKr r hF (j + 1) hj
      have e : (fun V ↦ g V * ladBlock s β₀ Nc Kr r F j V) =
          fun V ↦ g V * ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r F (j + 1)) V := by
        rw [ladBlock_step s β₀ Nc Kr hj F]
      rw [e]
      exact (ladMean_mul_ladStep_eq_ladBack hs β₀ Nc hKr hj hg hBc).trans
        (hGpair F hF)
    · have hJ : ∀ U, ladBack Nc Kr j g U ^ (p + 1) ≤
          ladBack Nc Kr j (fun V ↦ g V ^ (p + 1)) U := fun U ↦
        ladBack_pow_succ_le Nc hKr j hg hg0 p U
      have hmono : ladMean s β₀ Nc Kr r (j + 1)
            (fun U ↦ ladBack Nc Kr j g U ^ (p + 1)) ≤
          ladMean s β₀ Nc Kr r (j + 1)
            (fun U ↦ ladBack Nc Kr j (fun V ↦ g V ^ (p + 1)) U) :=
        ladMean_mono hs β₀ Nc hKr r (j + 1) (hbc.pow (p + 1))
          (continuous_ladBack Nc hKr j (hg.pow (p + 1))) hJ
      exact (hGmom p).trans (hmono.trans
        (ladMean_ladBack_eq hs β₀ Nc hKr hj (hg.pow (p + 1))).le)

/-- **`ladMean_sum_range`.** The mean of a level of a finite sum of continuous functions
    is the sum of the means. -/
theorem ladMean_sum_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k m : ℕ) {f : ℕ → (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : ∀ i < m, Continuous (f i)) :
    ladMean s β₀ Nc Kr r k (fun X ↦ ∑ i ∈ Finset.range m, f i X) =
      ∑ i ∈ Finset.range m, ladMean s β₀ Nc Kr r k (f i) := by
  induction m with
  | zero =>
    have h0 := ladMean_const_mul s β₀ Nc Kr r k 0 (fun _ ↦ (0 : ℝ))
    simp only [zero_mul] at h0
    simpa only [Finset.range_zero, Finset.sum_empty] using h0
  | succ m ih =>
    have hc : Continuous (fun X : Link4D (scaleBox4D k Nc) → G ↦
        ∑ i ∈ Finset.range m, f i X) :=
      continuous_finsetSum _ fun i hi ↦ hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have e : (fun X : Link4D (scaleBox4D k Nc) → G ↦ ∑ i ∈ Finset.range (m + 1), f i X) =
        fun X ↦ (∑ i ∈ Finset.range m, f i X) + f m X := by
      funext X
      exact Finset.sum_range_succ (fun i ↦ f i X) m
    calc ladMean s β₀ Nc Kr r k (fun X ↦ ∑ i ∈ Finset.range (m + 1), f i X)
        = ladMean s β₀ Nc Kr r k (fun X ↦ (∑ i ∈ Finset.range m, f i X) + f m X) := by
          rw [e]
      _ = ladMean s β₀ Nc Kr r k (fun X ↦ ∑ i ∈ Finset.range m, f i X) +
            ladMean s β₀ Nc Kr r k (f m) :=
          ladMean_add hs β₀ Nc hKr r k hc (hf m (Nat.lt_succ_self m))
      _ = ∑ i ∈ Finset.range m, ladMean s β₀ Nc Kr r k (f i) +
            ladMean s β₀ Nc Kr r k (f m) := by
          rw [ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)]
      _ = ∑ i ∈ Finset.range (m + 1), ladMean s β₀ Nc Kr r k (f i) :=
          (Finset.sum_range_succ (fun i ↦ ladMean s β₀ Nc Kr r k (f i)) m).symm

/-- **`ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights`.** THE MOMENTS OF THE
    CONDITIONAL MEAN FROM A WEIGHT AT EACH LEVEL. Let `g i ≥ 0` be continuous of the field of
    the level `i` for `i ≤ r`, and `θ i > 0` with `Σ_i θ i = 1`. If the pairing of `Φ - c` with
    every continuous `H` of the links outside the ball is at most the sum over the levels of
    the mean at the level `i` of `g i` times the block of `|H|`, plus `δ` times a bound of
    `|H|`, then Wilson's mean of `|Y| ^ (n + 2)` is at most
    `Σ_i (θ i ^ (n + 1))⁻¹ ladMean i (g i ^ (n + 2)) + (n + 2) δ S ^ (n + 1)`, `S` a bound of
    `|Y|`. -/
theorem ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r M' ρ : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (z : Site4D (cube4 M'))
    {Φ : (Link4D (cube4 M') → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ)
    {g : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hgc : ∀ i < r + 1, Continuous (g i)) (hg0 : ∀ i < r + 1, ∀ V, 0 ≤ g i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {δ S : ℝ} (hS : ∀ U, |ballCondExpect G s β₀ M' ρ z Φ U - c| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c)) ≤
          ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
            (fun V ↦ g i V *
              ladBlock s β₀ Nc Kr r (fun U ↦ |H (castCfg h U)|) i V) + δ * Hb)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (n + 2)) +
        ((n : ℝ) + 2) * (δ * S ^ (n + 1)) := by
  have hex : ∀ i, i < r + 1 → ∃ Gf : (Link4D (scaleBox4D r Nc) → G) → ℝ,
      Continuous Gf ∧ (∀ U, 0 ≤ Gf U) ∧
      (∀ F : (Link4D (scaleBox4D r Nc) → G) → ℝ, Continuous F →
        ladMean s β₀ Nc Kr r i (fun V ↦ g i V * ladBlock s β₀ Nc Kr r F i V) =
          ladMean s β₀ Nc Kr r r (fun U ↦ Gf U * F U)) ∧
      (∀ p : ℕ, ladMean s β₀ Nc Kr r r (fun U ↦ Gf U ^ (p + 1)) ≤
        ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (p + 1))) :=
    fun i hi ↦ exists_weight_on_the_finest_field hs β₀ Nc hKr r (r - i) i (by omega)
      (hgc i hi) (hg0 i hi)
  choose! Gf hGc hG0 hGpair hGmom using hex
  have hGtc : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦
      ∑ i ∈ Finset.range (r + 1), Gf i U) :=
    continuous_finsetSum _ fun i hi ↦ hGc i (Finset.mem_range.mp hi)
  have hGt0 : ∀ U : Link4D (scaleBox4D r Nc) → G, 0 ≤ ∑ i ∈ Finset.range (r + 1), Gf i U :=
    fun U ↦ Finset.sum_nonneg fun i hi ↦ hG0 i (Finset.mem_range.mp hi) U
  have hGfc : Continuous (fun U' : Link4D (cube4 M') → G ↦
      ∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U')) :=
    hGtc.comp (continuous_castCfg (G := G) h.symm)
  have hGf0 : ∀ U' : Link4D (cube4 M') → G,
      0 ≤ ∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U') := fun U' ↦ hGt0 _
  -- the weighted pairing with the one weight on the finest field
  have hpair' : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M') (fun U ↦ H U * (Φ U - c)) ≤
          ymExpect4D G s β₀ (cube4 M')
            (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) * |H U|) +
          δ * Hb := by
    intro H hH hHext Hb hHb
    have hAc : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ |H (castCfg h U)|) :=
      (hH.comp (continuous_castCfg (G := G) h)).abs
    have h2 : ladMean s β₀ Nc Kr r r
          (fun U ↦ ∑ i ∈ Finset.range (r + 1), Gf i U * |H (castCfg h U)|) =
        ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r r
          (fun U ↦ Gf i U * |H (castCfg h U)|) :=
      ladMean_sum_range hs β₀ Nc hKr r r (r + 1)
        (f := fun i U ↦ Gf i U * |H (castCfg h U)|) (fun i hi ↦ (hGc i hi).mul hAc)
    have h3 : (fun U : Link4D (scaleBox4D r Nc) → G ↦
          ∑ i ∈ Finset.range (r + 1), Gf i U * |H (castCfg h U)|) =
        fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) *
          |H (castCfg h U)| := by
      funext U
      rw [castCfg_symm_castCfg h U]
      exact (Finset.sum_mul (Finset.range (r + 1)) (fun i ↦ Gf i U) _).symm
    have hsum : ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
          (fun V ↦ g i V * ladBlock s β₀ Nc Kr r (fun U ↦ |H (castCfg h U)|) i V) =
        ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) * |H U|) := by
      calc ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
            (fun V ↦ g i V * ladBlock s β₀ Nc Kr r (fun U ↦ |H (castCfg h U)|) i V)
          = ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r r
              (fun U ↦ Gf i U * |H (castCfg h U)|) :=
            Finset.sum_congr rfl fun i hi ↦ hGpair i (Finset.mem_range.mp hi) _ hAc
        _ = ladMean s β₀ Nc Kr r r
              (fun U ↦ ∑ i ∈ Finset.range (r + 1), Gf i U * |H (castCfg h U)|) := h2.symm
        _ = ladMean s β₀ Nc Kr r r
              (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) *
                |H (castCfg h U)|) := by rw [h3]
        _ = ymExpect4D G s β₀ (scaleBox4D r Nc)
              (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) *
                |H (castCfg h U)|) := ladMean_top s β₀ Nc Kr r _
        _ = ymExpect4D G s β₀ (cube4 M')
              (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) * |H U|) :=
            ymExpect4D_castCfg G s β₀ h
              (fun U' ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U')) * |H U'|)
    rw [← hsum]
    exact hpair H hH hHext Hb hHb
  -- the moments from the one weight (root 2511)
  have hmain : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |ballCondExpect G s β₀ M' ρ z Φ U - c| ^ (n + 2)) ≤
      ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2)) +
        ((n : ℝ) + 2) * (δ * S ^ (n + 1)) :=
    ymExpect4D_abs_pow_ballCondExpect_sub_le_of_weighted_pairings hs β₀ z hΦ c hGfc hGf0 hS
      hpair' n
  -- the power of the sum of the carried weights
  have hpow : ∀ U : Link4D (scaleBox4D r Nc) → G,
      (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2) ≤
        ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2) := fun U ↦
    sum_pow_succ_le_sum_weight (Finset.range (r + 1)) (θ := θ) (a := fun i ↦ Gf i U)
      (fun i hi ↦ hθ i (Finset.mem_range.mp hi)) hθ1
      (fun i hi ↦ hG0 i (Finset.mem_range.mp hi) U) (n + 1)
  have hgc2 : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) :=
    continuous_finsetSum _ fun i hi ↦
      continuous_const.mul ((hGc i (Finset.mem_range.mp hi)).pow (n + 2))
  have e3 : (fun U : Link4D (scaleBox4D r Nc) → G ↦
        (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm (castCfg h U))) ^ (n + 2)) =
      fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2) := by
    funext U
    rw [castCfg_symm_castCfg h U]
  have e0 : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2)) =
      ladMean s β₀ Nc Kr r r
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) := by
    calc ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2))
        = ymExpect4D G s β₀ (scaleBox4D r Nc)
            (fun U ↦ (∑ i ∈ Finset.range (r + 1),
              Gf i (castCfg h.symm (castCfg h U))) ^ (n + 2)) :=
          (ymExpect4D_castCfg G s β₀ h
            (fun U' ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U')) ^ (n + 2))).symm
      _ = ymExpect4D G s β₀ (scaleBox4D r Nc)
            (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) := by rw [e3]
      _ = ladMean s β₀ Nc Kr r r
            (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) :=
          (ladMean_top s β₀ Nc Kr r _).symm
  have hm1 : ladMean s β₀ Nc Kr r r
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i U) ^ (n + 2)) ≤
      ladMean s β₀ Nc Kr r r
        (fun U ↦ ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) :=
    ladMean_mono hs β₀ Nc hKr r r (hGtc.pow (n + 2)) hgc2 hpow
  have hs2 : ladMean s β₀ Nc Kr r r
        (fun U ↦ ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) =
      ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r r
        (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) :=
    ladMean_sum_range hs β₀ Nc hKr r r (r + 1)
      (f := fun i U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2))
      (fun i hi ↦ continuous_const.mul ((hGc i hi).pow (n + 2)))
  have hterm : ∀ i ∈ Finset.range (r + 1),
      ladMean s β₀ Nc Kr r r (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2)) ≤
        (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (n + 2)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    calc ladMean s β₀ Nc Kr r r (fun U ↦ (θ i ^ (n + 1))⁻¹ * Gf i U ^ (n + 2))
        = (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r r (fun U ↦ Gf i U ^ (n + 2)) :=
          ladMean_const_mul s β₀ Nc Kr r r ((θ i ^ (n + 1))⁻¹) (fun U ↦ Gf i U ^ (n + 2))
      _ ≤ (θ i ^ (n + 1))⁻¹ * ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hGmom i hi' (n + 1))
            (inv_nonneg.mpr (pow_nonneg (hθ i hi').le _))
  have hC : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ (∑ i ∈ Finset.range (r + 1), Gf i (castCfg h.symm U)) ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
        ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (n + 2)) := by
    rw [e0]
    exact hm1.trans (hs2.le.trans (Finset.sum_le_sum hterm))
  linarith

/-- **`ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights`.** THE LEFT SIDE OF THE
    MOMENT CLAUSE FROM A WEIGHT AT EACH LEVEL. For a field `ψ` with `ψ z` continuous and
    `1 ≤ R`: under the hypothesis of the statement before at the ball of the radius `R`, with
    `ψ z` and its mean, Wilson's mean of `|annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)` is
    at most `Σ_i (θ i ^ (n + 1))⁻¹ ladMean i (g i ^ (n + 2)) + (n + 2) δ S ^ (n + 1)`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r M' R : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    {g : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hgc : ∀ i < r + 1, Continuous (g i)) (hg0 : ∀ i < r + 1, ∀ V, 0 ≤ g i V)
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {δ S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β₀ M' R z (ψ z) U - fieldMean s β₀ (cube4 M') ψ| ≤ S)
    (hpair : ∀ H : (Link4D (cube4 M') → G) → ℝ, Continuous H →
      (∀ U₁ U₂ : Link4D (cube4 M') → G,
        (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z e → U₁ e = U₂ e) → H U₁ = H U₂) →
      ∀ Hb : ℝ, (∀ U, |H U| ≤ Hb) →
        ymExpect4D G s β₀ (cube4 M')
            (fun U ↦ H U * (ψ z U - fieldMean s β₀ (cube4 M') ψ)) ≤
          ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
            (fun V ↦ g i V *
              ladBlock s β₀ Nc Kr r (fun U ↦ |H (castCfg h U)|) i V) + δ * Hb)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          ladMean s β₀ Nc Kr r i (fun V ↦ g i V ^ (n + 2)) +
        ((n : ℝ) + 2) * (δ * S ^ (n + 1)) :=
  (ymExpect4D_abs_pow_annulusCondCentred_le G hs β₀ hR z hψ (n + 2)).trans
    (ymExpect4D_abs_pow_ballCondExpect_sub_le_of_level_weights hs β₀ hKr h z hψ
      (fieldMean s β₀ (cube4 M') ψ) hgc hg0 hθ hθ1 hS hpair n)

/-! ## Section 2. A block of a function of the outside is constant along a hole at every level -/

/-- **`ladMean_zero`.** The mean of a level of the zero function is zero. -/
theorem ladMean_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r k : ℕ) :
    ladMean s β₀ Nc Kr r k (fun _ ↦ (0 : ℝ)) = 0 := by
  simp only [ladMean, mul_zero, integral_zero, zero_div]

/-- **`ladStep_add_of_measurable`.** The mean of one step of a sum of two bounded
    measurable functions is the sum of the means. -/
theorem ladStep_add_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ) {f g : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ U, |f U| ≤ Cf)
    (hgb : ∀ U, |g U| ≤ Cg) (X : Link4D (scaleBox4D j Nc) → G) :
    ladStep s β₀ Nc Kr r j (fun U ↦ f U + g U) X =
      ladStep s β₀ Nc Kr r j f X + ladStep s β₀ Nc Kr r j g X := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have h := integral_add
    (integrable_kerLaw_of_bounded (hKr.step j).link hW1c hW1pos X hf hfb)
    (integrable_kerLaw_of_bounded (hKr.step j).link hW1c hW1pos X hg hgb)
  rw [integral_kerLaw (hKr.step j).link hW1c hW1pos X f,
    integral_kerLaw (hKr.step j).link hW1c hW1pos X g,
    integral_kerLaw (hKr.step j).link hW1c hW1pos X (fun U ↦ f U + g U)] at h
  exact h

/-- **`ladStep_sub_of_measurable`.** The mean of one step of a difference of two bounded
    measurable functions is the difference of the means. -/
theorem ladStep_sub_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ) {f g : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ U, |f U| ≤ Cf)
    (hgb : ∀ U, |g U| ≤ Cg) (X : Link4D (scaleBox4D j Nc) → G) :
    ladStep s β₀ Nc Kr r j (fun U ↦ f U - g U) X =
      ladStep s β₀ Nc Kr r j f X - ladStep s β₀ Nc Kr r j g X := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have h := integral_sub
    (integrable_kerLaw_of_bounded (hKr.step j).link hW1c hW1pos X hf hfb)
    (integrable_kerLaw_of_bounded (hKr.step j).link hW1c hW1pos X hg hgb)
  rw [integral_kerLaw (hKr.step j).link hW1c hW1pos X f,
    integral_kerLaw (hKr.step j).link hW1c hW1pos X g,
    integral_kerLaw (hKr.step j).link hW1c hW1pos X (fun U ↦ f U - g U)] at h
  exact h

/-- **`ladStep_mono_of_measurable`.** The mean of one step is monotone on bounded
    measurable functions. -/
theorem ladStep_mono_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ) {f g : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ U, |f U| ≤ Cf)
    (hgb : ∀ U, |g U| ≤ Cg) (hfg : ∀ U, f U ≤ g U) (X : Link4D (scaleBox4D j Nc) → G) :
    ladStep s β₀ Nc Kr r j f X ≤ ladStep s β₀ Nc Kr r j g X := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have h := integral_mono
    (integrable_kerLaw_of_bounded (hKr.step j).link hW1c hW1pos X hf hfb)
    (integrable_kerLaw_of_bounded (hKr.step j).link hW1c hW1pos X hg hgb) hfg
  rw [integral_kerLaw (hKr.step j).link hW1c hW1pos X f,
    integral_kerLaw (hKr.step j).link hW1c hW1pos X g] at h
  exact h

/-- **`abs_ladStep_le_ladStep_abs`.** The absolute value of the mean of one step is at
    most the mean of one step of the absolute value. -/
theorem abs_ladStep_le_ladStep_abs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ) (f : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D j Nc) → G) :
    |ladStep s β₀ Nc Kr r j f X| ≤ ladStep s β₀ Nc Kr r j (fun U ↦ |f U|) X := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have h := abs_integral_le_integral_abs
    (μ := kerLaw (Kr.ker j) (ladFine G s β₀ Nc Kr r j) X) (f := f)
  rw [integral_kerLaw (hKr.step j).link hW1c hW1pos X f,
    integral_kerLaw (hKr.step j).link hW1c hW1pos X (fun U ↦ |f U|)] at h
  exact h

/-- A continuous weight times a bounded measurable function is integrable. -/
private lemma integrable_weight_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {W : (Link4D N → G) → ℝ} (hWc : Continuous W) {f : (Link4D N → G) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfb : ∀ U, |f U| ≤ C) :
    Integrable (fun U ↦ W U * f U) (linkHaar4D G N) := by
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
  refine integrable_of_measurable_of_abs_le _ (hWc.measurable.mul hf) (C := C1 * C)
    (fun U ↦ ?_)
  have h1 : |W U| ≤ C1 := by
    simpa only [Real.norm_eq_abs] using hC1 U (Set.mem_univ U)
  calc |W U * f U| = |W U| * |f U| := abs_mul _ _
    _ ≤ C1 * C := mul_le_mul h1 (hfb U) (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- **`continuous_ladStep_of_measurable`.** The mean of one step of a bounded measurable
    function is continuous in the field of the lower level. -/
theorem continuous_ladStep_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ) {f : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfb : ∀ U, |f U| ≤ C) :
    Continuous (fun X ↦ ladStep s β₀ Nc Kr r j f X) := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  have hnum : Continuous (kerStepWeight G (Kr.ker j)
      (fun U ↦ ladFine G s β₀ Nc Kr r j U * f U)) :=
    (hKr.step j).continuous_weight_of_integrable (integrable_weight_mul hW1c hf hfb)
  simp only [ladStep_eq_quot]
  exact hnum.div ((hKr.step j).continuous_weight hW1c)
    fun X ↦ ((hKr.step j).link.kerStepWeight_pos G hW1c hW1pos X).ne'

/-- **`ladMean_succ_of_measurable`.** ONE STEP FOR A BOUNDED MEASURABLE FUNCTION: for
    `j < r` the mean at the level `j + 1` of `f` is the mean at the level `j` of its one-step
    mean. -/
theorem ladMean_succ_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    {f : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ U, |f U| ≤ C) :
    ladMean s β₀ Nc Kr r (j + 1) f =
      ladMean s β₀ Nc Kr r j (fun X ↦ ladStep s β₀ Nc Kr r j f X) :=
  ladMean_succ_of_integrable hs β₀ Nc hKr hj
    (integrable_weight_mul (ladWeight_props G hs β₀ Nc hKr r (j + 1)).1 hf hfb)

/-- **`abs_ladBlock_le_ladBlock_abs`.** JENSEN FOR THE BLOCKS: for a continuous `H` of
    the finest field and every level `k` with `k + d = r`, the absolute value of the block of
    `H` is at most the block of `|H|`. -/
theorem abs_ladBlock_le_ladBlock_abs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) :
    ∀ d k : ℕ, k + d = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      |ladBlock s β₀ Nc Kr r H k V| ≤ ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) k V := by
  intro d
  induction d with
  | zero =>
    intro k hk
    obtain rfl : r = k := by omega
    intro V
    exact le_of_eq (by rw [ladBlock_top, ladBlock_top])
  | succ d ih =>
    intro k hk V
    have hkr : k < r := by omega
    have ih' := ih (k + 1) (by omega)
    have hBc := continuous_ladBlock hs β₀ Nc hKr r hH (k + 1) hkr
    have hB'c := continuous_ladBlock hs β₀ Nc hKr r hH.abs (k + 1) hkr
    obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.abs.continuousOn
    obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hB'c.continuousOn
    have h1 := abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r k
      (ladBlock s β₀ Nc Kr r H (k + 1)) V
    have h2 := ladStep_mono_of_measurable hs β₀ Nc hKr r k hBc.abs.measurable
      hB'c.measurable (Cf := C1) (Cg := C2)
      (fun U ↦ by simpa only [Real.norm_eq_abs] using hC1 U (Set.mem_univ U))
      (fun U ↦ by simpa only [Real.norm_eq_abs] using hC2 U (Set.mem_univ U)) ih' V
    have e1 : ladBlock s β₀ Nc Kr r H k V =
        ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r H (k + 1)) V :=
      congrFun (ladBlock_step s β₀ Nc Kr hkr H) V
    have e2 : ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) k V =
        ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (k + 1)) V :=
      congrFun (ladBlock_step s β₀ Nc Kr hkr (fun U ↦ |H U|)) V
    rw [e1, e2]
    exact h1.trans h2

/-- **`abs_ladBlock_le_of_abs_le`.** A bound of `|H|` is a bound of every block of
    `H`. -/
theorem abs_ladBlock_le_of_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) {Hb : ℝ} (hHb : ∀ U, |H U| ≤ Hb) :
    ∀ d k : ℕ, k + d = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      |ladBlock s β₀ Nc Kr r H k V| ≤ Hb := by
  intro d
  induction d with
  | zero =>
    intro k hk
    obtain rfl : r = k := by omega
    intro V
    rw [ladBlock_top]
    exact hHb V
  | succ d ih =>
    intro k hk V
    have hkr : k < r := by omega
    have ih' := ih (k + 1) (by omega)
    obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r k
    have hBc := continuous_ladBlock hs β₀ Nc hKr r hH (k + 1) hkr
    have e1 : ladBlock s β₀ Nc Kr r H k V =
        ladStep s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r H (k + 1)) V :=
      congrFun (ladBlock_step s β₀ Nc Kr hkr H) V
    rw [e1]
    exact abs_kerStepMean_le_of_abs_le (hKr.step k).link hW1c hW1pos hBc.measurable
      ih' V

/-- **`exists_function_constant_along_the_hole`.** THE BLOCK OF A FUNCTION OF THE OUTSIDE
    AT EVERY LEVEL IS, UP TO A RELATIVE ERROR, CONSTANT ALONG THE HOLE OF THE LEVEL. Under the
    relative mixing of every step `i < r` between the region `ΛF i` and the set `T (i + 1)`,
    with the number `δ i`, at the fields of the level `i` off `E i`, and with the links of
    `T i` inside `ΛF i`: for a continuous `H` of the finest field with `|H| ≤ Hb`, constant
    along the links of `T r`, at every level `i` with `i + d = r` there are a continuous `Q`
    with `|Q| ≤ Hb`, constant along the links of `T i`, and a measurable bounded `η ≥ 0` whose
    mean at the level `i` is at most `exp (2 Σ δ)` times the sum of the weights of the sets
    `E l`, `i ≤ l < r`, with
    `|ladBlock H i - Q| ≤ (exp (2 Σ δ) - 1) ladBlock |H| i + 2 Hb η` pointwise. -/
theorem exists_function_constant_along_the_hole
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ)
    {T : (i : ℕ) → Link4D (scaleBox4D i Nc) → Prop} [∀ i, DecidablePred (T i)]
    {ΛF : (i : ℕ) → Finset (Site4D (scaleBox4D i Nc))}
    {E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {δ : ℕ → ℝ}
    (hT : ∀ i, i < r → ∀ ℓ : Link4D (scaleBox4D i Nc), T i ℓ →
      Rd i ℓ ⊆ ΛF i)
    (hδ : ∀ i, i < r → 0 ≤ δ i) (hE : ∀ i, i < r → MeasurableSet (E i))
    (hrel : ∀ i, i < r → ∀ V : Link4D (scaleBox4D i Nc) → G, V ∉ E i →
      KerMixing G (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (Kr.ker i)
        (ladFine G s β₀ Nc Kr r i) (ΛF i) (T (i + 1)) (δ i) V)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) {Hb : ℝ}
    (hHb : ∀ U, |H U| ≤ Hb)
    (hH_off : ∀ (U : Link4D (scaleBox4D r Nc) → G) (u : Subtype (T r) → G),
      H (patchLinks (T r) u U) = H U) :
    ∀ d i : ℕ, i + d = r →
      ∃ Q : (Link4D (scaleBox4D i Nc) → G) → ℝ, Continuous Q ∧ (∀ V, |Q V| ≤ Hb) ∧
        (∀ (V : Link4D (scaleBox4D i Nc) → G) (u : Subtype (T i) → G),
          Q (patchLinks (T i) u V) = Q V) ∧
        ∃ η : (Link4D (scaleBox4D i Nc) → G) → ℝ, Measurable η ∧ (∀ V, 0 ≤ η V) ∧
          (∃ C : ℝ, ∀ V, η V ≤ C) ∧
          ladMean s β₀ Nc Kr r i η ≤
            Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) *
              ∑ l ∈ Finset.Ico i r,
                ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ)) ∧
          ∀ V, |ladBlock s β₀ Nc Kr r H i V - Q V| ≤
            (Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) - 1) *
                ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V + 2 * Hb * η V := by
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hHb fun _ ↦ 1)
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : r = i := by omega
    refine ⟨H, hH, hHb, hH_off, fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl,
      ⟨0, fun _ ↦ le_rfl⟩, ?_, fun V ↦ ?_⟩
    · simp only [ladMean_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, le_refl]
    · rw [ladBlock_top, ladBlock_top]
      simp only [sub_self, abs_zero, Finset.Ico_self, Finset.sum_empty, mul_zero,
        Real.exp_zero, zero_mul, add_zero, le_refl]
  | succ d ih =>
    intro i hi
    have hir : i < r := by omega
    obtain ⟨Q₁, hQ₁c, hQ₁b, hQ₁off, η₁, hη₁m, hη₁0, ⟨C₁, hη₁C⟩, hη₁mean, hQ₁⟩ :=
      ih (i + 1) (by omega)
    obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r i
    obtain ⟨hW0c, _⟩ := ladWeight_props G hs β₀ Nc hKr r i
    -- the numbers of the step
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (2 * δ i) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (2 * ∑ l ∈ Finset.Ico (i + 1) r, δ l) := ⟨_, rfl⟩
    have hx1 : 1 ≤ x := by
      rw [hx]
      exact Real.one_le_exp (mul_nonneg zero_le_two (hδ i hir))
    have hy1 : 1 ≤ y := by
      rw [hy]
      exact Real.one_le_exp (mul_nonneg zero_le_two
        (Finset.sum_nonneg fun l hl ↦ hδ l (Finset.mem_Ico.mp hl).2))
    have hxy : Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) = x * y := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hir δ, mul_add, Real.exp_add, hx, hy]
    have hxy1 : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx1 hy1
    -- the blocks one level up
    have hH'c : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ |H U|) := hH.abs
    have hH'b : ∀ U, |(fun U : Link4D (scaleBox4D r Nc) → G ↦ |H U|) U| ≤ Hb := fun U ↦
      (abs_abs (H U)).le.trans (hHb U)
    have hBc := continuous_ladBlock hs β₀ Nc hKr r hH (i + 1) hir
    have hB'c := continuous_ladBlock hs β₀ Nc hKr r hH'c (i + 1) hir
    have hBb := abs_ladBlock_le_of_abs_le hs β₀ Nc hKr r hH hHb d (i + 1)
      (by omega)
    have hB'b := abs_ladBlock_le_of_abs_le hs β₀ Nc hKr r hH'c hH'b d (i + 1)
      (by omega)
    have hJ := abs_ladBlock_le_ladBlock_abs hs β₀ Nc hKr r hH d (i + 1)
      (by omega)
    have hB'0 : ∀ U, 0 ≤ ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U := fun U ↦
      (abs_nonneg _).trans (hJ U)
    have hη₁b : ∀ U, |η₁ U| ≤ C₁ := fun U ↦ abs_le.mpr
      ⟨(neg_nonpos.mpr ((hη₁0 U).trans (hη₁C U))).trans (hη₁0 U), hη₁C U⟩
    -- the error function one level up
    obtain ⟨D₁, hD₁⟩ : ∃ D₁ : (Link4D (scaleBox4D (i + 1) Nc) → G) → ℝ,
        D₁ = fun U ↦ (y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U +
          2 * Hb * η₁ U := ⟨_, rfl⟩
    have hD₁app : ∀ U, D₁ U = (y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U +
        2 * Hb * η₁ U := fun U ↦ by rw [hD₁]
    have hD₁m : Measurable D₁ := by
      rw [hD₁]
      exact (hB'c.measurable.const_mul (y - 1)).add (hη₁m.const_mul (2 * Hb))
    have hD₁0 : ∀ U, 0 ≤ D₁ U := fun U ↦ by
      rw [hD₁app U]
      exact add_nonneg (mul_nonneg (by linarith) (hB'0 U))
        (mul_nonneg (mul_nonneg zero_le_two hHb0) (hη₁0 U))
    have hD₁b : ∀ U, |D₁ U| ≤ (y - 1) * Hb + 2 * Hb * C₁ := fun U ↦ by
      rw [abs_of_nonneg (hD₁0 U), hD₁app U]
      have h1 := (le_abs_self _).trans (hB'b U)
      have h2 : (y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U ≤
          (y - 1) * Hb := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 2 * Hb * η₁ U ≤ 2 * Hb * C₁ :=
        mul_le_mul_of_nonneg_left (hη₁C U) (mul_nonneg zero_le_two hHb0)
      linarith
    have hQ₁D : ∀ U, |ladBlock s β₀ Nc Kr r H (i + 1) U - Q₁ U| ≤ D₁ U := fun U ↦ by
      rw [hD₁app U, hy]
      exact hQ₁ U
    -- the new function, the Haar mean over the hole of the one-step mean
    obtain ⟨Q, hQ⟩ : ∃ Q : (Link4D (scaleBox4D i Nc) → G) → ℝ,
        Q = fun V ↦ regionCondExpect G s 0 (T i)
          (fun V' ↦ ladStep s β₀ Nc Kr r i Q₁ V') V := ⟨_, rfl⟩
    have hQapp : ∀ V, Q V = regionCondExpect G s 0 (T i)
        (fun V' ↦ ladStep s β₀ Nc Kr r i Q₁ V') V := fun V ↦ by rw [hQ]
    have hQc : Continuous Q := by
      rw [hQ]
      exact continuous_haarMean_ladStep hs β₀ Nc hKr r i hQ₁c (T i)
    have hQb : ∀ V, |Q V| ≤ Hb := fun V ↦ by
      rw [hQapp V]
      exact abs_haarMean_ladStep_le hs β₀ Nc hKr r i hQ₁c hQ₁b (T i) V
    have hQoff : ∀ (V : Link4D (scaleBox4D i Nc) → G) (u : Subtype (T i) → G),
        Q (patchLinks (T i) u V) = Q V := fun V u ↦ by
      rw [hQapp V, hQapp (patchLinks (T i) u V)]
      exact regionCondExpect_congr_exterior G s 0 (T i)
        (fun V' ↦ ladStep s β₀ Nc Kr r i Q₁ V')
        (fun e he ↦ patchLinks_of_neg (T i) u V he)
    -- the new exceptional function
    have hmη₁c := continuous_ladStep_of_measurable hs β₀ Nc hKr r i hη₁m hη₁b
    obtain ⟨η, hη⟩ : ∃ η : (Link4D (scaleBox4D i Nc) → G) → ℝ,
        η = fun V ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) V +
          x * ladStep s β₀ Nc Kr r i η₁ V := ⟨_, rfl⟩
    have hηapp : ∀ V, η V = (E i).indicator (fun _ ↦ (1 : ℝ)) V +
        x * ladStep s β₀ Nc Kr r i η₁ V := fun V ↦ by rw [hη]
    have hmη₁0 : ∀ V, 0 ≤ ladStep s β₀ Nc Kr r i η₁ V := fun V ↦
      kerStepMean_nonneg_of_nonneg (hKr.step i).link hW1c hW1pos hη₁0 V
    have hmη₁C : ∀ V, ladStep s β₀ Nc Kr r i η₁ V ≤ C₁ := fun V ↦
      (abs_le.mp (abs_kerStepMean_le_of_abs_le (hKr.step i).link hW1c hW1pos hη₁m
        hη₁b V)).2
    have hηm : Measurable η := by
      rw [hη]
      exact (measurable_const.indicator (hE i hir)).add (hmη₁c.measurable.const_mul x)
    have hη0 : ∀ V, 0 ≤ η V := fun V ↦ by
      rw [hηapp V]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)
        (mul_nonneg (by linarith) (hmη₁0 V))
    have hηC : ∀ V, η V ≤ 1 + x * C₁ := fun V ↦ by
      rw [hηapp V]
      have h1 := (abs_le.mp (abs_indicator_one_le (E i) V)).2
      have h2 := mul_le_mul_of_nonneg_left (hmη₁C V) (by linarith : (0 : ℝ) ≤ x)
      linarith
    -- the mean of the new exceptional function
    have hw0 : 0 ≤ ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) :=
      ladMean_nonneg hs β₀ Nc hKr r i
        (fun V ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)
    have hW₁0 : 0 ≤ ∑ l ∈ Finset.Ico (i + 1) r,
        ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ)) :=
      Finset.sum_nonneg fun l _ ↦ ladMean_nonneg hs β₀ Nc hKr r l
        (fun V ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)
    have hηmean : ladMean s β₀ Nc Kr r i η ≤
        Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) *
          ∑ l ∈ Finset.Ico i r,
            ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ)) := by
      have hDP := integrable_weight_mul hW0c
        (measurable_const.indicator (hE i hir)) (abs_indicator_one_le (E i))
      have hDQ : Integrable (fun V ↦ ladWeight G s β₀ Nc Kr r i V *
          (x * ladStep s β₀ Nc Kr r i η₁ V)) (linkHaar4D G (scaleBox4D i Nc)) :=
        integrable_continuous_linkHaar4D G (hW0c.mul (continuous_const.mul hmη₁c))
      have hadd : ladMean s β₀ Nc Kr r i
            (fun V ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) V +
              x * ladStep s β₀ Nc Kr r i η₁ V) =
          ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            ladMean s β₀ Nc Kr r i (fun V ↦ x * ladStep s β₀ Nc Kr r i η₁ V) :=
        density_mean_add (linkHaar4D G (scaleBox4D i Nc)) hDP hDQ
      have hcm : ladMean s β₀ Nc Kr r i (fun V ↦ x * ladStep s β₀ Nc Kr r i η₁ V) =
          x * ladMean s β₀ Nc Kr r i (fun V ↦ ladStep s β₀ Nc Kr r i η₁ V) :=
        ladMean_const_mul s β₀ Nc Kr r i x (fun V ↦ ladStep s β₀ Nc Kr r i η₁ V)
      have hsucc := ladMean_succ_of_measurable hs β₀ Nc hKr hir hη₁m hη₁b
      have hsum : ∑ l ∈ Finset.Ico i r,
            ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ)) =
          ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            ∑ l ∈ Finset.Ico (i + 1) r,
              ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ)) :=
        Finset.sum_eq_sum_Ico_succ_bot hir
          (fun l ↦ ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ)))
      rw [hη, hadd, hcm, ← hsucc, hxy, hsum]
      rw [← hy] at hη₁mean
      have h1 := mul_le_mul_of_nonneg_left hη₁mean (by linarith : (0 : ℝ) ≤ x)
      have h2 : ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) ≤
          x * y * ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) :=
        le_mul_of_one_le_left hw0 hxy1
      have e : x * y * (ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            ∑ l ∈ Finset.Ico (i + 1) r,
              ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ))) =
          x * y * ladMean s β₀ Nc Kr r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            x * (y * ∑ l ∈ Finset.Ico (i + 1) r,
              ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ))) := by ring
      rw [e]
      linarith
    refine ⟨Q, hQc, hQb, hQoff, η, hηm, hη0, ⟨1 + x * C₁, hηC⟩, hηmean, fun V ↦ ?_⟩
    -- the pointwise bound at the level `i`
    have e1 : ladBlock s β₀ Nc Kr r H i V =
        ladStep s β₀ Nc Kr r i (ladBlock s β₀ Nc Kr r H (i + 1)) V :=
      congrFun (ladBlock_step s β₀ Nc Kr hir H) V
    have e2 : ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V =
        ladStep s β₀ Nc Kr r i (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1)) V :=
      congrFun (ladBlock_step s β₀ Nc Kr hir (fun U ↦ |H U|)) V
    have hb0 : 0 ≤ ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V := by
      rw [e2]
      exact kerStepMean_nonneg_of_nonneg (hKr.step i).link hW1c hW1pos hB'0 V
    rw [hxy]
    by_cases hV : V ∈ E i
    · -- on the exceptional set the two functions are bounded by `Hb`
      have hBi : |ladBlock s β₀ Nc Kr r H i V| ≤ Hb :=
        abs_ladBlock_le_of_abs_le hs β₀ Nc hKr r hH hHb (d + 1) i hi V
      have h1 : |ladBlock s β₀ Nc Kr r H i V - Q V| ≤ Hb + Hb :=
        (abs_sub _ _).trans (add_le_add hBi (hQb V))
      have h2 : 0 ≤ (x * y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V :=
        mul_nonneg (by linarith) hb0
      have h3 : 1 ≤ η V := by
        rw [hηapp V]
        simp only [Set.indicator_of_mem hV]
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ x) (hmη₁0 V)
        linarith
      have h4 : 2 * Hb * 1 ≤ 2 * Hb * η V :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hHb0)
      linarith
    · -- off the exceptional set the step has its relative mixing
      have hmD : ladStep s β₀ Nc Kr r i D₁ V =
          (y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V +
            2 * Hb * ladStep s β₀ Nc Kr r i η₁ V := by
        have ha := ladStep_add_of_measurable hs β₀ Nc hKr r i
          (f := fun U ↦ (y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U)
          (g := fun U ↦ 2 * Hb * η₁ U) (hB'c.measurable.const_mul (y - 1))
          (hη₁m.const_mul (2 * Hb)) (Cf := |y - 1| * Hb) (Cg := |2 * Hb| * C₁)
          (fun U ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hB'b U) (abs_nonneg _))
          (fun U ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hη₁b U) (abs_nonneg _)) V
        have hc1 := ladStep_const_mul s β₀ Nc Kr r i (y - 1)
          (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1)) V
        have hc2 := ladStep_const_mul s β₀ Nc Kr r i (2 * Hb) η₁ V
        rw [hD₁, ha, hc1, hc2, ← e2]
      have hS4 : |ladStep s β₀ Nc Kr r i (ladBlock s β₀ Nc Kr r H (i + 1)) V -
          ladStep s β₀ Nc Kr r i Q₁ V| ≤ ladStep s β₀ Nc Kr r i D₁ V := by
        have hsub := ladStep_sub_of_measurable hs β₀ Nc hKr r i hBc.measurable
          hQ₁c.measurable hBb hQ₁b V
        have habs := abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r i
          (fun U ↦ ladBlock s β₀ Nc Kr r H (i + 1) U - Q₁ U) V
        have hmono := ladStep_mono_of_measurable hs β₀ Nc hKr r i
          (f := fun U ↦ |ladBlock s β₀ Nc Kr r H (i + 1) U - Q₁ U|) (g := D₁)
          (hBc.sub hQ₁c).abs.measurable hD₁m (Cf := Hb + Hb)
          (fun U ↦ (abs_abs _).le.trans
            ((abs_sub _ _).trans (add_le_add (hBb U) (hQ₁b U))))
          hD₁b hQ₁D V
        rw [← hsub]
        exact habs.trans hmono
      have hS5 : ladStep s β₀ Nc Kr r i (fun U ↦ |Q₁ U|) V ≤
          ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V +
            ladStep s β₀ Nc Kr r i D₁ V := by
        have hpt : ∀ U, |Q₁ U| ≤
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U + D₁ U := fun U ↦ by
          have h1 : |Q₁ U| ≤ |ladBlock s β₀ Nc Kr r H (i + 1) U| +
              |ladBlock s β₀ Nc Kr r H (i + 1) U - Q₁ U| := by
            have h := abs_sub (ladBlock s β₀ Nc Kr r H (i + 1) U)
              (ladBlock s β₀ Nc Kr r H (i + 1) U - Q₁ U)
            rw [sub_sub_cancel] at h
            exact h
          linarith [hJ U, hQ₁D U]
        have hmono := ladStep_mono_of_measurable hs β₀ Nc hKr r i
          (f := fun U ↦ |Q₁ U|)
          (g := fun U ↦ ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (i + 1) U + D₁ U)
          hQ₁c.abs.measurable (hB'c.measurable.add hD₁m) (Cf := Hb)
          (Cg := Hb + ((y - 1) * Hb + 2 * Hb * C₁))
          (fun U ↦ (abs_abs _).le.trans (hQ₁b U))
          (fun U ↦ (abs_add_le _ _).trans (add_le_add (hB'b U) (hD₁b U))) hpt V
        have hadd := ladStep_add_of_measurable hs β₀ Nc hKr r i hB'c.measurable
          hD₁m hB'b hD₁b V
        rw [hadd, ← e2] at hmono
        exact hmono
      have hS6 : |Q V - ladStep s β₀ Nc Kr r i Q₁ V| ≤
          (x - 1) * ladStep s β₀ Nc Kr r i (fun U ↦ |Q₁ U|) V := by
        rw [hQapp V, hx]
        exact abs_insideMean_kerStepMean_sub_le (hKr.step i) s hW1c hW1pos (hδ i hir)
          hQ₁c hQ₁b hQ₁off (T i) (hT i hir) V (hrel i hir V hV)
      have hηV : η V = x * ladStep s β₀ Nc Kr r i η₁ V := by
        rw [hηapp V]
        simp only [Set.indicator_of_notMem hV, zero_add]
      have h1 : |ladBlock s β₀ Nc Kr r H i V - Q V| ≤
          ladStep s β₀ Nc Kr r i D₁ V +
            (x - 1) * (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V +
              ladStep s β₀ Nc Kr r i D₁ V) := by
        have ht : ladBlock s β₀ Nc Kr r H i V - Q V =
            (ladStep s β₀ Nc Kr r i (ladBlock s β₀ Nc Kr r H (i + 1)) V -
              ladStep s β₀ Nc Kr r i Q₁ V) -
            (Q V - ladStep s β₀ Nc Kr r i Q₁ V) := by
          rw [e1]
          ring
        rw [ht]
        have h5 := mul_le_mul_of_nonneg_left hS5 (by linarith : (0 : ℝ) ≤ x - 1)
        exact (abs_sub _ _).trans (add_le_add hS4 (hS6.trans h5))
      have e3 : ladStep s β₀ Nc Kr r i D₁ V +
            (x - 1) * (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V +
              ladStep s β₀ Nc Kr r i D₁ V) =
          (x * y - 1) * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V +
            2 * Hb * (x * ladStep s β₀ Nc Kr r i η₁ V) := by
        rw [hmD]
        ring
      rw [hηV, ← e3]
      exact h1

/-! ## Section 3. The covariance of a level against weights, and the moments from the mixing -/

/-- **`ladMean_add_of_measurable`.** The mean of a level of a sum of two bounded
    measurable functions is the sum of the means. -/
theorem ladMean_add_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ X, |f X| ≤ Cf)
    (hgb : ∀ X, |g X| ≤ Cg) :
    ladMean s β₀ Nc Kr r k (fun X ↦ f X + g X) =
      ladMean s β₀ Nc Kr r k f + ladMean s β₀ Nc Kr r k g := by
  have h1 := integrable_weight_mul (ladWeight_props G hs β₀ Nc hKr r k).1 hf hfb
  have h2 := integrable_weight_mul (ladWeight_props G hs β₀ Nc hKr r k).1 hg hgb
  unfold ladMean
  exact density_mean_add (linkHaar4D G (scaleBox4D k Nc)) h1 h2

/-- **`ladMean_mono_of_measurable`.** The mean of a level is monotone on bounded
    measurable functions. -/
theorem ladMean_mono_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ X, |f X| ≤ Cf)
    (hgb : ∀ X, |g X| ≤ Cg) (hfg : ∀ X, f X ≤ g X) :
    ladMean s β₀ Nc Kr r k f ≤ ladMean s β₀ Nc Kr r k g := by
  obtain ⟨_, hWpos⟩ := ladWeight_props G hs β₀ Nc hKr r k
  have h1 := integrable_weight_mul (ladWeight_props G hs β₀ Nc hKr r k).1 hf hfb
  have h2 := integrable_weight_mul (ladWeight_props G hs β₀ Nc hKr r k).1 hg hgb
  have hZ0 : 0 ≤ ∫ X : Link4D (scaleBox4D k Nc) → G,
      ladWeight G s β₀ Nc Kr r k X ∂(linkHaar4D G (scaleBox4D k Nc)) :=
    integral_nonneg fun X ↦ (hWpos X).le
  have hint : (∫ X : Link4D (scaleBox4D k Nc) → G,
        ladWeight G s β₀ Nc Kr r k X * f X ∂(linkHaar4D G (scaleBox4D k Nc))) ≤
      ∫ X : Link4D (scaleBox4D k Nc) → G,
        ladWeight G s β₀ Nc Kr r k X * g X ∂(linkHaar4D G (scaleBox4D k Nc)) :=
    integral_mono h1 h2 fun X ↦ mul_le_mul_of_nonneg_left (hfg X) (hWpos X).le
  unfold ladMean
  exact div_le_div_of_nonneg_right hint hZ0

/-- A continuous function bounded by the sum of three continuous functions and one bounded
    measurable function has its mean of the level bounded by the sum of the four means. -/
private lemma ladMean_le_of_four
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r k : ℕ)
    {fL f1 f2 f3 f4 : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (cL : Continuous fL) (c1 : Continuous f1) (c2 : Continuous f2) (c3 : Continuous f3)
    (m4 : Measurable f4) {C4 : ℝ} (hb4 : ∀ X, |f4 X| ≤ C4)
    (hpt : ∀ X, fL X ≤ f1 X + f2 X + f3 X + f4 X) :
    ladMean s β₀ Nc Kr r k fL ≤
      ladMean s β₀ Nc Kr r k f1 + ladMean s β₀ Nc Kr r k f2 +
        ladMean s β₀ Nc Kr r k f3 + ladMean s β₀ Nc Kr r k f4 := by
  obtain ⟨CL, hCL⟩ := exists_bound_of_continuous cL
  have c123 : Continuous (fun X ↦ f1 X + f2 X + f3 X) := (c1.add c2).add c3
  obtain ⟨C123, hC123⟩ := exists_bound_of_continuous c123
  have hmono := ladMean_mono_of_measurable hs β₀ Nc hKr r k
    (f := fL) (g := fun X ↦ f1 X + f2 X + f3 X + f4 X) cL.measurable
    (c123.measurable.add m4) (Cf := CL) (Cg := C123 + C4) hCL
    (fun X ↦ (abs_add_le _ _).trans (add_le_add (hC123 X) (hb4 X))) hpt
  have e1 : ladMean s β₀ Nc Kr r k (fun X ↦ f1 X + f2 X + f3 X + f4 X) =
      ladMean s β₀ Nc Kr r k (fun X ↦ f1 X + f2 X + f3 X) +
        ladMean s β₀ Nc Kr r k f4 :=
    ladMean_add_of_measurable hs β₀ Nc hKr r k
      (f := fun X ↦ f1 X + f2 X + f3 X) (g := f4) c123.measurable m4 hC123 hb4
  have e2 : ladMean s β₀ Nc Kr r k (fun X ↦ f1 X + f2 X + f3 X) =
      ladMean s β₀ Nc Kr r k (fun X ↦ f1 X + f2 X) + ladMean s β₀ Nc Kr r k f3 :=
    ladMean_add hs β₀ Nc hKr r k (g₁ := fun X ↦ f1 X + f2 X) (g₂ := f3)
      (c1.add c2) c3
  have e3 : ladMean s β₀ Nc Kr r k (fun X ↦ f1 X + f2 X) =
      ladMean s β₀ Nc Kr r k f1 + ladMean s β₀ Nc Kr r k f2 :=
    ladMean_add hs β₀ Nc hKr r k c1 c2
  linarith [hmono, e1, e2, e3]

/-- **`ladStep_cov_le_weighted`.** THE COVARIANCE OF ONE STEP AGAINST WEIGHTS: at a field
    `X` of the level `j` that has the relative mixing `KerMixing` with the number `δ` unless it
    lies in `E`, for continuous `A`, `B`, `P`, `Q`, `tB` with `|B| ≤ tB ≤ Hb`, `|P| ≤ CP`,
    `|Q| ≤ Hb`, `P` reading the tree gauge on the region, `Q` constant along the set, and
    `|B - Q| ≤ ε tB + 2 Hb η` with `η ≥ 0` bounded measurable: the covariance of `A`, `B`
    under the step at `X` is at most
    `m ((|A - P| + ε |P|) tB) + (m |A - P| + (exp (2 δ) (1 + ε) - 1) m |P|) m tB +
      2 Hb CP (1 + exp (2 δ)) m η + 2 CP Hb 1_E (X)`. -/
theorem ladStep_cov_le_weighted
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {A B P Q tB η : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (htB : Continuous tB) (hη : Measurable η)
    {CA CP Hb Cη : ℝ} (hAb : ∀ U, |A U| ≤ CA) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ Hb) (hBt : ∀ U, |B U| ≤ tB U) (htBb : ∀ U, tB U ≤ Hb)
    (hη0 : ∀ U, 0 ≤ η U) (hηb : ∀ U, η U ≤ Cη)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBQ : ∀ U, |B U - Q U| ≤ ε * tB U + 2 * Hb * η U)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    (E : Set (Link4D (scaleBox4D j Nc) → G)) (X : Link4D (scaleBox4D j Nc) → G)
    (hrel : X ∉ E →
      KerMixing G hNf (Kr.ker j) (ladFine G s β₀ Nc Kr r j) Λ_F T δ X) :
    ladStep s β₀ Nc Kr r j (fun U ↦ A U * B U) X -
        ladStep s β₀ Nc Kr r j A X * ladStep s β₀ Nc Kr r j B X ≤
      ladStep s β₀ Nc Kr r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X +
          (ladStep s β₀ Nc Kr r j (fun U ↦ |A U - P U|) X +
              (Real.exp (2 * δ) * (1 + ε) - 1) *
                ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) X) *
            ladStep s β₀ Nc Kr r j tB X +
        (2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladStep s β₀ Nc Kr r j η X +
          2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X) := by
  obtain ⟨hW1c, hW1pos⟩ := ladFine_props G hs β₀ Nc hKr r j
  obtain ⟨U₀⟩ : Nonempty (Link4D (scaleBox4D (j + 1) Nc) → G) := ⟨fun _ ↦ 1⟩
  have hCP0 : 0 ≤ CP := (abs_nonneg _).trans (hPb U₀)
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hQb U₀)
  have h2Hb0 : 0 ≤ 2 * Hb := mul_nonneg zero_le_two hHb0
  have htB0 : ∀ U, 0 ≤ tB U := fun U ↦ (abs_nonneg _).trans (hBt U)
  have hBb : ∀ U, |B U| ≤ Hb := fun U ↦ (hBt U).trans (htBb U)
  have htBabs : ∀ U, |tB U| ≤ Hb := fun U ↦ by
    rw [abs_of_nonneg (htB0 U)]
    exact htBb U
  have hηabs : ∀ U, |η U| ≤ Cη := fun U ↦ by
    rw [abs_of_nonneg (hη0 U)]
    exact hηb U
  have hAPb : ∀ U, |A U - P U| ≤ CA + CP := fun U ↦
    (abs_sub _ _).trans (add_le_add (hAb U) (hPb U))
  have hCAP0 : 0 ≤ CA + CP := (abs_nonneg _).trans (hAPb U₀)
  have hE1 : (1 : ℝ) ≤ Real.exp (2 * δ) := Real.one_le_exp (mul_nonneg zero_le_two hδ)
  have hx0 : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr hE1
  -- the split of the covariance
  have key : ladStep s β₀ Nc Kr r j (fun U ↦ A U * B U) X -
        ladStep s β₀ Nc Kr r j A X * ladStep s β₀ Nc Kr r j B X =
      (ladStep s β₀ Nc Kr r j (fun U ↦ P U * Q U) X -
            ladStep s β₀ Nc Kr r j P X * ladStep s β₀ Nc Kr r j Q X) +
          (ladStep s β₀ Nc Kr r j (fun U ↦ (A U - P U) * B U) X -
            ladStep s β₀ Nc Kr r j (fun U ↦ A U - P U) X *
              ladStep s β₀ Nc Kr r j B X) +
        (ladStep s β₀ Nc Kr r j (fun U ↦ P U * (B U - Q U)) X -
          ladStep s β₀ Nc Kr r j P X *
            ladStep s β₀ Nc Kr r j (fun U ↦ B U - Q U) X) :=
    kerStepMean_cov_split (hKr.step j).link hW1c hW1pos hA.measurable hB.measurable
      hP.measurable hQ.measurable hAb hBb
      hPb hQb X
  -- the letters of the six means
  set dA : ℝ := ladStep s β₀ Nc Kr r j (fun U ↦ |A U - P U|) X
  set mP : ℝ := ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) X
  set t0 : ℝ := ladStep s β₀ Nc Kr r j tB X
  set e0 : ℝ := ladStep s β₀ Nc Kr r j η X
  set a1 : ℝ := ladStep s β₀ Nc Kr r j (fun U ↦ |A U - P U| * tB U) X
  set p1 : ℝ := ladStep s β₀ Nc Kr r j (fun U ↦ |P U| * tB U) X
  have hdA0 : 0 ≤ dA :=
    ladStep_nonneg hs β₀ Nc hKr r j (P := fun U ↦ |A U - P U|)
      (fun U ↦ abs_nonneg _) X
  have hmP0 : 0 ≤ mP :=
    ladStep_nonneg hs β₀ Nc hKr r j (P := fun U ↦ |P U|) (fun U ↦ abs_nonneg _) X
  have ht00 : 0 ≤ t0 := ladStep_nonneg hs β₀ Nc hKr r j htB0 X
  have he00 : 0 ≤ e0 := ladStep_nonneg hs β₀ Nc hKr r j hη0 X
  have hmPle : mP ≤ CP :=
    (le_abs_self _).trans
      (abs_kerStepMean_le_of_abs_le (hKr.step j).link hW1c hW1pos hP.abs.measurable (C := CP)
        (fun U ↦ (abs_abs _).le.trans (hPb U)) X)
  -- the bounds of the functions that enter
  have hb1 : ∀ c : ℝ, 0 ≤ c → ∀ U, |c * tB U| ≤ c * Hb := fun c hc U ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (htBabs U) hc
  have hb2 : ∀ c : ℝ, 0 ≤ c → ∀ U, |c * η U| ≤ c * Cη := fun c hc U ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hηabs U) hc
  have hPtB : ∀ U, |(|P U| * tB U)| ≤ CP * Hb := fun U ↦ by
    rw [abs_mul, abs_abs]
    exact mul_le_mul (hPb U) (htBabs U) (abs_nonneg _) hCP0
  have hb3 : ∀ U, |ε * (|P U| * tB U)| ≤ ε * (CP * Hb) := fun U ↦ by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (hPtB U) hε
  have hb5 : ∀ U, |(|A U - P U| * tB U)| ≤ (CA + CP) * Hb := fun U ↦ by
    rw [abs_mul, abs_abs]
    exact mul_le_mul (hAPb U) (htBabs U) (abs_nonneg _) hCAP0
  -- the mean of one step of `c tB + c' η`
  have hlin : ∀ c c' : ℝ, 0 ≤ c → 0 ≤ c' →
      ladStep s β₀ Nc Kr r j (fun U ↦ c * tB U + c' * η U) X = c * t0 + c' * e0 :=
    fun c c' hc hc' ↦
      (ladStep_add_of_measurable hs β₀ Nc hKr r j
          (f := fun U ↦ c * tB U) (g := fun U ↦ c' * η U)
          (htB.measurable.const_mul c) (hη.const_mul c')
          (Cf := c * Hb) (Cg := c' * Cη) (hb1 c hc) (hb2 c' hc') X).trans
        (congrArg₂ (· + ·) (ladStep_const_mul s β₀ Nc Kr r j c tB X)
          (ladStep_const_mul s β₀ Nc Kr r j c' η X))
  -- the part of `A - P` against `B`
  have F1 : |ladStep s β₀ Nc Kr r j (fun U ↦ (A U - P U) * B U) X| ≤ a1 :=
    (abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r j
      (fun U ↦ (A U - P U) * B U) X).trans
      (ladStep_mono_of_measurable hs β₀ Nc hKr r j
        (f := fun U ↦ |(A U - P U) * B U|) (g := fun U ↦ |A U - P U| * tB U)
        ((hA.sub hP).mul hB).abs.measurable ((hA.sub hP).abs.mul htB).measurable
        (Cf := (CA + CP) * Hb) (Cg := (CA + CP) * Hb)
        (fun U ↦ (abs_abs _).le.trans ((abs_mul _ _).le.trans
          (mul_le_mul (hAPb U) (hBb U) (abs_nonneg _) hCAP0)))
        hb5
        (fun U ↦ (abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (hBt U) (abs_nonneg _))) X)
  have F2 : |ladStep s β₀ Nc Kr r j (fun U ↦ A U - P U) X| ≤ dA :=
    abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r j (fun U ↦ A U - P U) X
  have F3 : |ladStep s β₀ Nc Kr r j B X| ≤ t0 :=
    (abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r j B X).trans
      (ladStep_mono_of_measurable hs β₀ Nc hKr r j (f := fun U ↦ |B U|) (g := tB)
        hB.abs.measurable htB.measurable (Cf := Hb) (Cg := Hb)
        (fun U ↦ (abs_abs _).le.trans (hBb U)) htBabs hBt X)
  have h2 : ladStep s β₀ Nc Kr r j (fun U ↦ (A U - P U) * B U) X -
      ladStep s β₀ Nc Kr r j (fun U ↦ A U - P U) X *
        ladStep s β₀ Nc Kr r j B X ≤ a1 + dA * t0 := by
    have hm : |ladStep s β₀ Nc Kr r j (fun U ↦ A U - P U) X *
        ladStep s β₀ Nc Kr r j B X| ≤ dA * t0 := by
      rw [abs_mul]
      exact mul_le_mul F2 F3 (abs_nonneg _) hdA0
    linarith [le_abs_self (ladStep s β₀ Nc Kr r j (fun U ↦ (A U - P U) * B U) X),
      neg_le_abs (ladStep s β₀ Nc Kr r j (fun U ↦ A U - P U) X *
        ladStep s β₀ Nc Kr r j B X), F1, hm]
  -- the part of `P` against `B - Q`
  have hPBQ : ∀ U, |P U * (B U - Q U)| ≤ ε * (|P U| * tB U) + 2 * Hb * CP * η U := fun U ↦ by
    rw [abs_mul]
    have h1 : |P U| * |B U - Q U| ≤ |P U| * (ε * tB U + 2 * Hb * η U) :=
      mul_le_mul_of_nonneg_left (hBQ U) (abs_nonneg _)
    have h2' : 2 * Hb * |P U| * η U ≤ 2 * Hb * CP * η U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPb U) h2Hb0) (hη0 U)
    calc |P U| * |B U - Q U| ≤ |P U| * (ε * tB U + 2 * Hb * η U) := h1
      _ = ε * (|P U| * tB U) + 2 * Hb * |P U| * η U := by ring
      _ ≤ ε * (|P U| * tB U) + 2 * Hb * CP * η U := by linarith [h2']
  have h2HbCP0 : 0 ≤ 2 * Hb * CP := mul_nonneg h2Hb0 hCP0
  have hlinP : ladStep s β₀ Nc Kr r j
      (fun U ↦ ε * (|P U| * tB U) + 2 * Hb * CP * η U) X = ε * p1 + 2 * Hb * CP * e0 :=
    (ladStep_add_of_measurable hs β₀ Nc hKr r j
        (f := fun U ↦ ε * (|P U| * tB U)) (g := fun U ↦ 2 * Hb * CP * η U)
        ((hP.abs.mul htB).measurable.const_mul ε) (hη.const_mul (2 * Hb * CP))
        (Cf := ε * (CP * Hb)) (Cg := 2 * Hb * CP * Cη) hb3 (hb2 (2 * Hb * CP) h2HbCP0)
        X).trans
      (congrArg₂ (· + ·)
        (ladStep_const_mul s β₀ Nc Kr r j ε (fun U ↦ |P U| * tB U) X)
        (ladStep_const_mul s β₀ Nc Kr r j (2 * Hb * CP) η X))
  have F4 : |ladStep s β₀ Nc Kr r j (fun U ↦ P U * (B U - Q U)) X| ≤
      ε * p1 + 2 * Hb * CP * e0 :=
    ((abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r j
        (fun U ↦ P U * (B U - Q U)) X).trans
      (ladStep_mono_of_measurable hs β₀ Nc hKr r j
        (f := fun U ↦ |P U * (B U - Q U)|)
        (g := fun U ↦ ε * (|P U| * tB U) + 2 * Hb * CP * η U)
        (hP.mul (hB.sub hQ)).abs.measurable
        (((hP.abs.mul htB).measurable.const_mul ε).add (hη.const_mul (2 * Hb * CP)))
        (Cf := CP * (Hb + Hb)) (Cg := ε * (CP * Hb) + 2 * Hb * CP * Cη)
        (fun U ↦ (abs_abs _).le.trans ((abs_mul _ _).le.trans
          (mul_le_mul (hPb U) ((abs_sub _ _).trans (add_le_add (hBb U) (hQb U)))
            (abs_nonneg _) hCP0)))
        (fun U ↦ (abs_add_le _ _).trans
          (add_le_add (hb3 U) (hb2 (2 * Hb * CP) h2HbCP0 U))) hPBQ X)).trans hlinP.le
  have F5 : |ladStep s β₀ Nc Kr r j P X| ≤ mP :=
    abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r j P X
  have F6 : |ladStep s β₀ Nc Kr r j (fun U ↦ B U - Q U) X| ≤ ε * t0 + 2 * Hb * e0 :=
    ((abs_ladStep_le_ladStep_abs hs β₀ Nc hKr r j (fun U ↦ B U - Q U) X).trans
      (ladStep_mono_of_measurable hs β₀ Nc hKr r j
        (f := fun U ↦ |B U - Q U|) (g := fun U ↦ ε * tB U + 2 * Hb * η U)
        (hB.sub hQ).abs.measurable
        ((htB.measurable.const_mul ε).add (hη.const_mul (2 * Hb)))
        (Cf := Hb + Hb) (Cg := ε * Hb + 2 * Hb * Cη)
        (fun U ↦ (abs_abs _).le.trans ((abs_sub _ _).trans (add_le_add (hBb U) (hQb U))))
        (fun U ↦ (abs_add_le _ _).trans (add_le_add (hb1 ε hε U) (hb2 (2 * Hb) h2Hb0 U)))
        hBQ X)).trans (hlin ε (2 * Hb) hε h2Hb0).le
  have h3 : ladStep s β₀ Nc Kr r j (fun U ↦ P U * (B U - Q U)) X -
      ladStep s β₀ Nc Kr r j P X *
        ladStep s β₀ Nc Kr r j (fun U ↦ B U - Q U) X ≤
      ε * p1 + 2 * Hb * CP * e0 + mP * (ε * t0 + 2 * Hb * e0) := by
    have hm : |ladStep s β₀ Nc Kr r j P X *
        ladStep s β₀ Nc Kr r j (fun U ↦ B U - Q U) X| ≤
        mP * (ε * t0 + 2 * Hb * e0) := by
      rw [abs_mul]
      exact mul_le_mul F5 F6 (abs_nonneg _) hmP0
    linarith [le_abs_self (ladStep s β₀ Nc Kr r j (fun U ↦ P U * (B U - Q U)) X),
      neg_le_abs (ladStep s β₀ Nc Kr r j P X *
        ladStep s β₀ Nc Kr r j (fun U ↦ B U - Q U) X), F4, hm]
  -- the part of `P` against `Q`
  have hQpt : ∀ U, |Q U| ≤ (1 + ε) * tB U + 2 * Hb * η U := fun U ↦ by
    have h1 : |Q U| ≤ |B U| + |B U - Q U| := by
      have h := abs_sub (B U) (B U - Q U)
      rw [sub_sub_cancel] at h
      exact h
    have h5 : (1 + ε) * tB U = tB U + ε * tB U := by ring
    linarith [hBt U, hBQ U, h1, h5]
  have h1ε0 : 0 ≤ 1 + ε := by linarith
  have F7 : ladStep s β₀ Nc Kr r j (fun U ↦ |Q U|) X ≤ (1 + ε) * t0 + 2 * Hb * e0 :=
    (ladStep_mono_of_measurable hs β₀ Nc hKr r j
      (f := fun U ↦ |Q U|) (g := fun U ↦ (1 + ε) * tB U + 2 * Hb * η U)
      hQ.abs.measurable ((htB.measurable.const_mul (1 + ε)).add (hη.const_mul (2 * Hb)))
      (Cf := Hb) (Cg := (1 + ε) * Hb + 2 * Hb * Cη)
      (fun U ↦ (abs_abs _).le.trans (hQb U))
      (fun U ↦ (abs_add_le _ _).trans
        (add_le_add (hb1 (1 + ε) h1ε0 U) (hb2 (2 * Hb) h2Hb0 U)))
      hQpt X).trans (hlin (1 + ε) (2 * Hb) h1ε0 h2Hb0).le
  have hsum0 : 0 ≤ (1 + ε) * t0 + 2 * Hb * e0 :=
    add_nonneg (mul_nonneg h1ε0 ht00) (mul_nonneg h2Hb0 he00)
  have hgood0 : 0 ≤ (Real.exp (2 * δ) - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) :=
    mul_nonneg hx0 (mul_nonneg hmP0 hsum0)
  have h1 : ladStep s β₀ Nc Kr r j (fun U ↦ P U * Q U) X -
      ladStep s β₀ Nc Kr r j P X * ladStep s β₀ Nc Kr r j Q X ≤
      (Real.exp (2 * δ) - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) +
        2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X := by
    by_cases hX : X ∈ E
    · simp only [Set.indicator_of_mem hX]
      have hpq : |ladStep s β₀ Nc Kr r j (fun U ↦ P U * Q U) X| ≤ CP * Hb :=
        abs_kerStepMean_le_of_abs_le (hKr.step j).link hW1c hW1pos (hP.mul hQ).measurable
          (C := CP * Hb)
          (fun U ↦ (abs_mul _ _).le.trans
            (mul_le_mul (hPb U) (hQb U) (abs_nonneg _) hCP0)) X
      have hp : |ladStep s β₀ Nc Kr r j P X| ≤ CP :=
        abs_kerStepMean_le_of_abs_le (hKr.step j).link hW1c hW1pos hP.measurable hPb X
      have hq : |ladStep s β₀ Nc Kr r j Q X| ≤ Hb :=
        abs_kerStepMean_le_of_abs_le (hKr.step j).link hW1c hW1pos hQ.measurable hQb X
      have hm : |ladStep s β₀ Nc Kr r j P X * ladStep s β₀ Nc Kr r j Q X| ≤
          CP * Hb := by
        rw [abs_mul]
        exact mul_le_mul hp hq (abs_nonneg _) hCP0
      linarith [le_abs_self (ladStep s β₀ Nc Kr r j (fun U ↦ P U * Q U) X),
        neg_le_abs (ladStep s β₀ Nc Kr r j P X * ladStep s β₀ Nc Kr r j Q X),
        hpq, hm, hgood0]
    · simp only [Set.indicator_of_notMem hX]
      have hc : |ladStep s β₀ Nc Kr r j (fun U ↦ P U * Q U) X -
          ladStep s β₀ Nc Kr r j P X * ladStep s β₀ Nc Kr r j Q X| ≤
          (Real.exp (2 * δ) - 1) * (mP * ladStep s β₀ Nc Kr r j (fun U ↦ |Q U|) X) :=
        (hrel hX).abs_cov_step_le (hKr.step j).link hW1c hW1pos hδ hP.measurable hPb hP_reads
          hQ.measurable hQb hQ_off
      have hm : (Real.exp (2 * δ) - 1) *
          (mP * ladStep s β₀ Nc Kr r j (fun U ↦ |Q U|) X) ≤
          (Real.exp (2 * δ) - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F7 hmP0) hx0
      linarith [le_abs_self (ladStep s β₀ Nc Kr r j (fun U ↦ P U * Q U) X -
        ladStep s β₀ Nc Kr r j P X * ladStep s β₀ Nc Kr r j Q X), hc, hm]
  -- the sum of the three parts
  have hfin := weighted_cov_arith he00 hmPle hHb0 hE1 h1 h2 h3
  have ecomb : ladStep s β₀ Nc Kr r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X =
      a1 + ε * p1 := by
    have e1 : (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) =
        fun U ↦ |A U - P U| * tB U + ε * (|P U| * tB U) := funext fun U ↦ by ring
    rw [e1]
    exact (ladStep_add_of_measurable hs β₀ Nc hKr r j
        (f := fun U ↦ |A U - P U| * tB U) (g := fun U ↦ ε * (|P U| * tB U))
        ((hA.sub hP).abs.mul htB).measurable ((hP.abs.mul htB).measurable.const_mul ε)
        (Cf := (CA + CP) * Hb) (Cg := ε * (CP * Hb)) hb5 hb3 X).trans
      (congrArg (a1 + ·) (ladStep_const_mul s β₀ Nc Kr r j ε (fun U ↦ |P U| * tB U) X))
  linarith [key, hfin, ecomb]

/-- **`ladMean_step_cov_le_weighted`.** THE COVARIANCE OF ONE STEP UNDER THE MEAN OF THE
    LEVEL, AGAINST WEIGHTS: for `j < r`, under the hypotheses of statement 2 at every field of
    the level `j`, with `E` measurable:
    `ladMean (j + 1) (A B) - ladMean j (m A m B) ≤
      ladMean (j + 1) ((|A - P| + ε |P|) tB) +
      ladMean j ((m |A - P| + (exp (2 δ) (1 + ε) - 1) m |P|) m tB) +
      2 Hb CP (1 + exp (2 δ)) ladMean (j + 1) η + 2 CP Hb ladMean j 1_E`. -/
theorem ladMean_step_cov_le_weighted
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {A B P Q tB η : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (htB : Continuous tB) (hη : Measurable η)
    {CA CP Hb Cη : ℝ} (hAb : ∀ U, |A U| ≤ CA) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ Hb) (hBt : ∀ U, |B U| ≤ tB U) (htBb : ∀ U, tB U ≤ Hb)
    (hη0 : ∀ U, 0 ≤ η U) (hηb : ∀ U, η U ≤ Cη)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBQ : ∀ U, |B U - Q U| ≤ ε * tB U + 2 * Hb * η U)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ X : Link4D (scaleBox4D j Nc) → G, X ∉ E →
      KerMixing G hNf (Kr.ker j) (ladFine G s β₀ Nc Kr r j) Λ_F T δ X) :
    ladMean s β₀ Nc Kr r (j + 1) (fun U ↦ A U * B U) -
        ladMean s β₀ Nc Kr r j (fun X ↦ ladStep s β₀ Nc Kr r j A X *
          ladStep s β₀ Nc Kr r j B X) ≤
      ladMean s β₀ Nc Kr r (j + 1) (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) +
          ladMean s β₀ Nc Kr r j (fun X ↦
            (ladStep s β₀ Nc Kr r j (fun U ↦ |A U - P U|) X +
                (Real.exp (2 * δ) * (1 + ε) - 1) *
                  ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) X) *
              ladStep s β₀ Nc Kr r j tB X) +
        (2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladMean s β₀ Nc Kr r (j + 1) η +
          2 * (CP * Hb) * ladMean s β₀ Nc Kr r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  have hηabs : ∀ U, |η U| ≤ Cη := fun U ↦ by
    rw [abs_of_nonneg (hη0 U)]
    exact hηb U
  have hcomb : Continuous (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) :=
    ((hA.sub hP).abs.add (continuous_const.mul hP.abs)).mul htB
  -- the continuous functions of the field of the level `j`
  have hAB : Continuous (fun U ↦ A U * B U) := hA.mul hB
  have cAB := continuous_ladStep hs β₀ Nc hKr r j hAB
  have cA := continuous_ladStep hs β₀ Nc hKr r j hA
  have cB := continuous_ladStep hs β₀ Nc hKr r j hB
  have cAmB : Continuous (fun X ↦ ladStep s β₀ Nc Kr r j A X *
      ladStep s β₀ Nc Kr r j B X) := cA.mul cB
  have cg1 := continuous_ladStep hs β₀ Nc hKr r j hcomb
  have cdA := continuous_ladStep hs β₀ Nc hKr r j (hA.sub hP).abs
  have cmP := continuous_ladStep hs β₀ Nc hKr r j hP.abs
  have ct0 := continuous_ladStep hs β₀ Nc hKr r j htB
  have ce0 := continuous_ladStep_of_measurable hs β₀ Nc hKr r j hη hηabs
  -- the bound at every field of the level `j`
  have hpt : ∀ X : Link4D (scaleBox4D j Nc) → G,
      ladStep s β₀ Nc Kr r j (fun U ↦ A U * B U) X -
          ladStep s β₀ Nc Kr r j A X * ladStep s β₀ Nc Kr r j B X ≤
        ladStep s β₀ Nc Kr r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X +
            (ladStep s β₀ Nc Kr r j (fun U ↦ |A U - P U|) X +
                (Real.exp (2 * δ) * (1 + ε) - 1) *
                  ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) X) *
              ladStep s β₀ Nc Kr r j tB X +
          2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladStep s β₀ Nc Kr r j η X +
        2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X := fun X ↦ by
    have h := ladStep_cov_le_weighted hs β₀ Nc hKr r j hNf hA hB hP hQ htB hη hAb
      hPb hQb hBt htBb hη0 hηb hε hBQ Λ_F T hδ hP_reads hQ_off E X (hrel X)
    linarith [h]
  have hR4b : ∀ X : Link4D (scaleBox4D j Nc) → G,
      |2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X| ≤ |2 * (CP * Hb)| := fun X ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le E X)
  have h4 := ladMean_le_of_four hs β₀ Nc hKr r j
    (fL := fun X ↦ ladStep s β₀ Nc Kr r j (fun U ↦ A U * B U) X -
      ladStep s β₀ Nc Kr r j A X * ladStep s β₀ Nc Kr r j B X)
    (f1 := fun X ↦ ladStep s β₀ Nc Kr r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X)
    (f2 := fun X ↦
      (ladStep s β₀ Nc Kr r j (fun U ↦ |A U - P U|) X +
          (Real.exp (2 * δ) * (1 + ε) - 1) *
            ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) X) *
        ladStep s β₀ Nc Kr r j tB X)
    (f3 := fun X ↦ 2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladStep s β₀ Nc Kr r j η X)
    (f4 := fun X ↦ 2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X)
    (cAB.sub cAmB) cg1 ((cdA.add (continuous_const.mul cmP)).mul ct0)
    (continuous_const.mul ce0) ((measurable_const.indicator hE).const_mul (2 * (CP * Hb)))
    hR4b hpt
  have eL : ladMean s β₀ Nc Kr r j (fun X ↦
        ladStep s β₀ Nc Kr r j (fun U ↦ A U * B U) X -
          ladStep s β₀ Nc Kr r j A X * ladStep s β₀ Nc Kr r j B X) =
      ladMean s β₀ Nc Kr r (j + 1) (fun U ↦ A U * B U) -
        ladMean s β₀ Nc Kr r j (fun X ↦ ladStep s β₀ Nc Kr r j A X *
          ladStep s β₀ Nc Kr r j B X) := by
    rw [ladMean_succ hs β₀ Nc hKr hj hAB]
    exact ladMean_sub hs β₀ Nc hKr r j cAB cAmB
  have e1 : ladMean s β₀ Nc Kr r j (fun X ↦
        ladStep s β₀ Nc Kr r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X) =
      ladMean s β₀ Nc Kr r (j + 1) (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) :=
    (ladMean_succ hs β₀ Nc hKr hj hcomb).symm
  have e3 : ladMean s β₀ Nc Kr r j (fun X ↦
        2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladStep s β₀ Nc Kr r j η X) =
      2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladMean s β₀ Nc Kr r (j + 1) η := by
    rw [ladMean_succ_of_measurable hs β₀ Nc hKr hj hη hηabs]
    exact ladMean_const_mul s β₀ Nc Kr r j _ (fun X ↦ ladStep s β₀ Nc Kr r j η X)
  have e4 : ladMean s β₀ Nc Kr r j (fun X ↦
        2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X) =
      2 * (CP * Hb) * ladMean s β₀ Nc Kr r j (E.indicator fun _ ↦ (1 : ℝ)) :=
    ladMean_const_mul s β₀ Nc Kr r j _ _
  linarith [h4, eL, e1, e3, e4]

/-- **`ladCov_le_of_mixing_weighted`.** THE COVARIANCE OF A LEVEL AGAINST A WEIGHT AT
    EACH OF ITS TWO LEVELS: for `j < r` and continuous `H`, `F` of the finest field with
    `|H| ≤ Hb`, a continuous `P` with `|P| ≤ CP` that reads the tree gauge on a region, a
    continuous `Q` with `|Q| ≤ Hb` constant along the links of a set `T` with
    `|ladBlock H (j + 1) - Q| ≤ ε ladBlock |H| (j + 1) + 2 Hb η`, and a measurable set `E`
    of fields of the level `j` off which the step has the relative mixing `KerMixing` with the
    number `δ`:
    `ladCov H F j ≤
      ladMean (j + 1) ((|ladBlock F (j + 1) - P| + ε |P|) ladBlock |H| (j + 1)) +
      ladMean j ((m |ladBlock F (j + 1) - P| + (exp (2 δ) (1 + ε) - 1) m |P|)
        ladBlock |H| j) +
      2 Hb CP (1 + exp (2 δ)) ladMean (j + 1) η + 2 CP Hb ladMean j 1_E`. -/
theorem ladCov_le_of_mixing_weighted
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {P Q η : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hη : Measurable η)
    {CP Hb Cη : ℝ} (hHb : ∀ U, |H U| ≤ Hb) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ Hb) (hη0 : ∀ U, 0 ≤ η U) (hηb : ∀ U, η U ≤ Cη)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBQ : ∀ U, |ladBlock s β₀ Nc Kr r H (j + 1) U - Q U| ≤
      ε * ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (j + 1) U + 2 * Hb * η U)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ X : Link4D (scaleBox4D j Nc) → G, X ∉ E →
      KerMixing G hNf (Kr.ker j) (ladFine G s β₀ Nc Kr r j) Λ_F T δ X) :
    ladCov s β₀ Nc Kr r H F j ≤
      ladMean s β₀ Nc Kr r (j + 1)
          (fun U ↦ (|ladBlock s β₀ Nc Kr r F (j + 1) U - P U| + ε * |P U|) *
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (j + 1) U) +
          ladMean s β₀ Nc Kr r j (fun X ↦
            (ladStep s β₀ Nc Kr r j
                (fun U ↦ |ladBlock s β₀ Nc Kr r F (j + 1) U - P U|) X +
                (Real.exp (2 * δ) * (1 + ε) - 1) *
                  ladStep s β₀ Nc Kr r j (fun U ↦ |P U|) X) *
              ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) j X) +
        (2 * Hb * CP * (1 + Real.exp (2 * δ)) * ladMean s β₀ Nc Kr r (j + 1) η +
          2 * (CP * Hb) * ladMean s β₀ Nc Kr r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  have hAc := continuous_ladBlock hs β₀ Nc hKr r hF (j + 1) hj
  have hBc := continuous_ladBlock hs β₀ Nc hKr r hH (j + 1) hj
  have htBc := continuous_ladBlock hs β₀ Nc hKr r hH.abs (j + 1) hj
  obtain ⟨CA, hCA⟩ := exists_bound_of_continuous hAc
  have hBt : ∀ U, |ladBlock s β₀ Nc Kr r H (j + 1) U| ≤
      ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (j + 1) U :=
    abs_ladBlock_le_ladBlock_abs hs β₀ Nc hKr r hH (r - (j + 1)) (j + 1)
      (by omega)
  have htBb : ∀ U, ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (j + 1) U ≤ Hb := fun U ↦
    (le_abs_self _).trans
      (abs_ladBlock_le_of_abs_le hs β₀ Nc hKr r hH.abs
        (fun U ↦ (abs_abs _).le.trans (hHb U)) (r - (j + 1)) (j + 1) (by omega) U)
  have h3 := ladMean_step_cov_le_weighted hs β₀ Nc hKr hj hNf hAc hBc hP hQ htBc
    hη hCA hPb hQb hBt htBb hη0 hηb hε hBQ Λ_F T hδ hP_reads hQ_off hE hrel
  have eCov : ladCov s β₀ Nc Kr r H F j =
      ladMean s β₀ Nc Kr r (j + 1)
          (fun U ↦ ladBlock s β₀ Nc Kr r F (j + 1) U *
            ladBlock s β₀ Nc Kr r H (j + 1) U) -
        ladMean s β₀ Nc Kr r j (fun X ↦
          ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r F (j + 1)) X *
            ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r H (j + 1)) X) := by
    rw [ladCov_eq_sub hs β₀ Nc hKr hj hH hF]
    have e1 : (fun U ↦ ladBlock s β₀ Nc Kr r H (j + 1) U *
          ladBlock s β₀ Nc Kr r F (j + 1) U) =
        fun U ↦ ladBlock s β₀ Nc Kr r F (j + 1) U *
          ladBlock s β₀ Nc Kr r H (j + 1) U := funext fun U ↦ mul_comm _ _
    have e2 : (fun X ↦ ladBlock s β₀ Nc Kr r H j X * ladBlock s β₀ Nc Kr r F j X) =
        fun X ↦ ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r F (j + 1)) X *
          ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r H (j + 1)) X :=
      funext fun X ↦ by
        rw [congrFun (ladBlock_step s β₀ Nc Kr hj H) X,
          congrFun (ladBlock_step s β₀ Nc Kr hj F) X]
        exact mul_comm _ _
    rw [e1, e2]
  have key : ∀ X : Link4D (scaleBox4D j Nc) → G,
      ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) j X =
        ladStep s β₀ Nc Kr r j (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) (j + 1)) X :=
    fun X ↦ congrFun (ladBlock_step s β₀ Nc Kr hj (fun U ↦ |H U|)) X
  rw [eCov]
  simp only [key]
  exact h3

/-- **`ladMixUp`.** THE UPPER WEIGHT OF THE LEVEL `i`: the distance of the block of `F`
    to `P i` plus the relative error of the level times `|P i|`. -/
def ladMixUp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  |ladBlock s β₀ Nc Kr r F i V - P i V| + mixingErr δ r i * |P i V|

/-- **`ladMixDown`.** THE LOWER WEIGHT OF THE LEVEL `i`: the one-step mean of the
    distance of the block of `F` at the level `i + 1` to `P (i + 1)` plus the relative error of
    the level `i` times the one-step mean of `|P (i + 1)|`. -/
def ladMixDown {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  ladStep s β₀ Nc Kr r i
      (fun U ↦ |ladBlock s β₀ Nc Kr r F (i + 1) U - P (i + 1) U|) V +
    mixingErr δ r i * ladStep s β₀ Nc Kr r i (fun U ↦ |P (i + 1) U|) V

/-- **`ladMixWeight`.** THE WEIGHT OF THE LEVEL `i`: the upper weight plus, below the top,
    the lower weight. -/
def ladMixWeight {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) : ℝ :=
  ladMixUp s β₀ Nc Kr r δ F P i V +
    if i < r then ladMixDown s β₀ Nc Kr r δ F P i V else 0

/-- **`ladExceptTerm`.** THE EXCEPTIONAL TERM OF THE STEP `j`: the weights of the
    exceptional sets of the levels above `j` and of the level `j`, with the bound of
    `P (j + 1)`. -/
def ladExceptTerm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ CP : ℕ → ℝ) (E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)) (j : ℕ) : ℝ :=
  2 * CP j * (1 + Real.exp (2 * δ j)) *
      (Real.exp (2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l) *
        ∑ l ∈ Finset.Ico (j + 1) r,
          ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ))) +
    2 * CP j * ladMean s β₀ Nc Kr r j ((E j).indicator fun _ ↦ (1 : ℝ))

/-- **`ladExceptTotal`.** THE EXCEPTIONAL TOTAL OF THE LADDER: the sum of the
    exceptional terms of its steps. -/
def ladExceptTotal {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ CP : ℕ → ℝ) (E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)) : ℝ :=
  ∑ j ∈ Finset.range r, ladExceptTerm s β₀ Nc Kr r δ CP E j

/-- **`ladMixWeight_nonneg`.** The weight of a level is not negative. -/
theorem ladMixWeight_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) {δ : ℕ → ℝ} (hδ : ∀ i, i < r → 0 ≤ δ i)
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ) (i : ℕ)
    (V : Link4D (scaleBox4D i Nc) → G) :
    0 ≤ ladMixWeight s β₀ Nc Kr r δ F P i V := by
  have he := mixingErr_nonneg hδ i
  have hup : 0 ≤ ladMixUp s β₀ Nc Kr r δ F P i V := by
    unfold ladMixUp
    exact add_nonneg (abs_nonneg _) (mul_nonneg he (abs_nonneg _))
  have hdn : 0 ≤ ladMixDown s β₀ Nc Kr r δ F P i V := by
    unfold ladMixDown
    exact add_nonneg
      (ladStep_nonneg hs β₀ Nc hKr r i (fun U ↦ abs_nonneg _) V)
      (mul_nonneg he (ladStep_nonneg hs β₀ Nc hKr r i (fun U ↦ abs_nonneg _) V))
  unfold ladMixWeight
  by_cases hir : i < r
  · rw [ite_eq_left hir]
    exact add_nonneg hup hdn
  · rw [ite_eq_right hir, add_zero]
    exact hup

/-- **`continuous_ladMixUp`.** The upper weight of a level `i ≤ r` is continuous. -/
theorem continuous_ladMixUp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) (δ : ℕ → ℝ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (i : ℕ) (hi : i < r + 1) :
    Continuous (fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V) := by
  have cF := continuous_ladBlock hs β₀ Nc hKr r hF i (Nat.lt_succ_iff.mp hi)
  exact (cF.sub (hPc i hi)).abs.add (continuous_const.mul (hPc i hi).abs)

/-- **`continuous_ladMixDown`.** The lower weight of a level `i < r` is continuous. -/
theorem continuous_ladMixDown
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) (δ : ℕ → ℝ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (i : ℕ) (hi : i < r) :
    Continuous (fun V ↦ ladMixDown s β₀ Nc Kr r δ F P i V) := by
  have cF1 := continuous_ladBlock hs β₀ Nc hKr r hF (i + 1) hi
  have cP1 := hPc (i + 1) (Nat.succ_lt_succ hi)
  exact (continuous_ladStep hs β₀ Nc hKr r i (cF1.sub cP1).abs).add
    (continuous_const.mul (continuous_ladStep hs β₀ Nc hKr r i cP1.abs))

/-- **`continuous_ladMixWeight`.** The weight of a level `i ≤ r` is continuous. -/
theorem continuous_ladMixWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ) (δ : ℕ → ℝ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (i : ℕ) (hi : i < r + 1) :
    Continuous (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V) := by
  have cup := continuous_ladMixUp hs β₀ Nc hKr r δ hF hPc i hi
  by_cases hir : i < r
  · have e : (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V) =
        fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V +
          ladMixDown s β₀ Nc Kr r δ F P i V :=
      funext fun V ↦ by
        unfold ladMixWeight
        rw [ite_eq_left hir]
    rw [e]
    exact cup.add (continuous_ladMixDown hs β₀ Nc hKr r δ hF hPc i hir)
  · have e : (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V) =
        fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V :=
      funext fun V ↦ by
        unfold ladMixWeight
        rw [ite_eq_right hir, add_zero]
    rw [e]
    exact cup

/-- The mean of the level `i` of the upper weight against the block of `|H|`. -/
private def ladUpMean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) (i : ℕ) : ℝ :=
  ladMean s β₀ Nc Kr r i (fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V *
    ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V)

/-- The mean of the level `i` of the lower weight against the block of `|H|`. -/
private def ladDownMean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Kr : LadderSteps G Nc) (r : ℕ)
    (δ : ℕ → ℝ) (F : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ)
    (H : (Link4D (scaleBox4D r Nc) → G) → ℝ) (i : ℕ) : ℝ :=
  ladMean s β₀ Nc Kr r i (fun V ↦ ladMixDown s β₀ Nc Kr r δ F P i V *
    ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V)

/-- **`ymExpect4D_mul_le_sum_ladMixWeight`.** THE PAIRING FROM THE RELATIVE MIXING OF EVERY
    STEP: under the data of the ladder, for continuous `H`, `F` of the finest field with
    `|H| ≤ Hb` and `H` constant along the links of `T r`, Wilson's mean of `H F` is at most the
    sum over the levels of the mean of the level of its weight times the block of `|H|`, plus
    the exceptional total times `Hb`. -/
theorem ymExpect4D_mul_le_sum_ladMixWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) (r : ℕ)
    {T : (i : ℕ) → Link4D (scaleBox4D i Nc) → Prop} [∀ i, DecidablePred (T i)]
    {ΛF : (i : ℕ) → Finset (Site4D (scaleBox4D i Nc))}
    {E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {δ : ℕ → ℝ}
    (hT : ∀ i, i < r → ∀ ℓ : Link4D (scaleBox4D i Nc), T i ℓ →
      Rd i ℓ ⊆ ΛF i)
    (hδ : ∀ i, i < r → 0 ≤ δ i) (hE : ∀ i, i < r → MeasurableSet (E i))
    (hrel : ∀ i, i < r → ∀ V : Link4D (scaleBox4D i Nc) → G, V ∉ E i →
      KerMixing G (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (Kr.ker i)
        (ladFine G s β₀ Nc Kr r i) (ΛF i) (T (i + 1)) (δ i) V)
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {CP : ℕ → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (hP0 : ∀ V, P 0 V = 0)
    (hPb : ∀ i, i < r → ∀ U, |P (i + 1) U| ≤ CP i)
    (hP_reads : ∀ i, i < r →
      ReadsTreeGaugeOn (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        (ΛF i) (P (i + 1)))
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {Hb : ℝ} (hHb : ∀ U, |H U| ≤ Hb)
    (hH_off : ∀ (U : Link4D (scaleBox4D r Nc) → G) (u : Subtype (T r) → G),
      H (patchLinks (T r) u U) = H U) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ H U * F U) ≤
      ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
          (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V *
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V) +
        ladExceptTotal s β₀ Nc Kr r δ CP E * Hb := by
  obtain ⟨U₀⟩ : Nonempty (Link4D (scaleBox4D r Nc) → G) := ⟨fun _ ↦ 1⟩
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hHb U₀)
  have cH : ∀ k, k ≤ r → Continuous (ladBlock s β₀ Nc Kr r H k) := fun k hk ↦
    continuous_ladBlock hs β₀ Nc hKr r hH k hk
  have cF : ∀ k, k ≤ r → Continuous (ladBlock s β₀ Nc Kr r F k) := fun k hk ↦
    continuous_ladBlock hs β₀ Nc hKr r hF k hk
  have ctH : ∀ k, k ≤ r →
      Continuous (ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) k) := fun k hk ↦
    continuous_ladBlock hs β₀ Nc hKr r hH.abs k hk
  have cUp : ∀ i, i < r + 1 →
      Continuous (fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V) := fun i hi ↦
    continuous_ladMixUp hs β₀ Nc hKr r δ hF hPc i hi
  have cDn : ∀ j, j < r →
      Continuous (fun V ↦ ladMixDown s β₀ Nc Kr r δ F P j V) := fun j hj ↦
    continuous_ladMixDown hs β₀ Nc hKr r δ hF hPc j hj
  -- the covariance of each level
  have hlev : ∀ j, j < r →
      ladCov s β₀ Nc Kr r H F j ≤
        ladUpMean s β₀ Nc Kr r δ F P H (j + 1) + ladDownMean s β₀ Nc Kr r δ F P H j +
          ladExceptTerm s β₀ Nc Kr r δ CP E j * Hb := by
    intro j hj
    obtain ⟨Up⟩ : Nonempty (Link4D (scaleBox4D (j + 1) Nc) → G) := ⟨fun _ ↦ 1⟩
    have hCP0 : 0 ≤ CP j := (abs_nonneg _).trans (hPb j hj Up)
    obtain ⟨Q, hQc, hQb, hQoff, η, hηm, hη0, ⟨Cη, hηb⟩, hηmean, hBQ⟩ :=
      exists_function_constant_along_the_hole hs β₀ Nc hKr r hT hδ hE hrel hH hHb
        hH_off (r - (j + 1)) (j + 1) (by omega)
    have hε0 : 0 ≤ mixingErr δ r (j + 1) := mixingErr_nonneg hδ (j + 1)
    have h := ladCov_le_of_mixing_weighted hs β₀ Nc hKr hj (fun _ ↦ rfl) hH hF
      (hPc (j + 1) (Nat.succ_lt_succ hj)) hQc hηm hHb (hPb j hj) hQb hη0 hηb hε0 hBQ (ΛF j)
      (T (j + 1)) (hδ j hj) (hP_reads j hj) hQoff (hE j hj) (hrel j hj)
    rw [mixingErr_step δ hj] at h
    have hx : 2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
          ladMean s β₀ Nc Kr r (j + 1) η ≤
        2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
          (Real.exp (2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l) *
            ∑ l ∈ Finset.Ico (j + 1) r,
              ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hηmean
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hHb0) hCP0)
          (add_nonneg zero_le_one (Real.exp_pos _).le))
    have hexc : 2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
            ladMean s β₀ Nc Kr r (j + 1) η +
          2 * (CP j * Hb) * ladMean s β₀ Nc Kr r j ((E j).indicator fun _ ↦ (1 : ℝ)) ≤
        ladExceptTerm s β₀ Nc Kr r δ CP E j * Hb := by
      have e1 : ladExceptTerm s β₀ Nc Kr r δ CP E j * Hb =
          2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
              (Real.exp (2 * ∑ l ∈ Finset.Ico (j + 1) r, δ l) *
                ∑ l ∈ Finset.Ico (j + 1) r,
                  ladMean s β₀ Nc Kr r l ((E l).indicator fun _ ↦ (1 : ℝ))) +
            2 * (CP j * Hb) *
              ladMean s β₀ Nc Kr r j ((E j).indicator fun _ ↦ (1 : ℝ)) := by
        unfold ladExceptTerm
        ring
      rw [e1]
      linarith [hx]
    have h' : ladCov s β₀ Nc Kr r H F j ≤
        ladUpMean s β₀ Nc Kr r δ F P H (j + 1) +
            ladDownMean s β₀ Nc Kr r δ F P H j +
          (2 * Hb * CP j * (1 + Real.exp (2 * δ j)) *
              ladMean s β₀ Nc Kr r (j + 1) η +
            2 * (CP j * Hb) *
              ladMean s β₀ Nc Kr r j ((E j).indicator fun _ ↦ (1 : ℝ))) := h
    linarith [h', hexc]
  -- the mean of the coarsest level
  have hbase : ladMean s β₀ Nc Kr r 0
        (fun X ↦ ladBlock s β₀ Nc Kr r H 0 X * (ladBlock s β₀ Nc Kr r F 0 X - 0)) ≤
      ladUpMean s β₀ Nc Kr r δ F P H 0 := by
    have hpt0 : ∀ X : Link4D (scaleBox4D 0 Nc) → G,
        ladBlock s β₀ Nc Kr r H 0 X * (ladBlock s β₀ Nc Kr r F 0 X - 0) ≤
          ladMixUp s β₀ Nc Kr r δ F P 0 X *
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) 0 X := fun X ↦ by
      have h1 : |ladBlock s β₀ Nc Kr r H 0 X| ≤
          ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) 0 X :=
        abs_ladBlock_le_ladBlock_abs hs β₀ Nc hKr r hH r 0 (Nat.zero_add r) X
      have h2 : ladMixUp s β₀ Nc Kr r δ F P 0 X =
          |ladBlock s β₀ Nc Kr r F 0 X| := by
        unfold ladMixUp
        rw [hP0 X, sub_zero, abs_zero, mul_zero, add_zero]
      rw [h2, sub_zero]
      calc ladBlock s β₀ Nc Kr r H 0 X * ladBlock s β₀ Nc Kr r F 0 X
          ≤ |ladBlock s β₀ Nc Kr r H 0 X * ladBlock s β₀ Nc Kr r F 0 X| :=
            le_abs_self _
        _ = |ladBlock s β₀ Nc Kr r H 0 X| * |ladBlock s β₀ Nc Kr r F 0 X| :=
            abs_mul _ _
        _ ≤ ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) 0 X *
              |ladBlock s β₀ Nc Kr r F 0 X| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |ladBlock s β₀ Nc Kr r F 0 X| *
              ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) 0 X := mul_comm _ _
    exact ladMean_mono hs β₀ Nc hKr r 0
      (f := fun X ↦ ladBlock s β₀ Nc Kr r H 0 X * (ladBlock s β₀ Nc Kr r F 0 X - 0))
      (g := fun X ↦ ladMixUp s β₀ Nc Kr r δ F P 0 X *
        ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) 0 X)
      ((cH 0 (Nat.zero_le r)).mul ((cF 0 (Nat.zero_le r)).sub continuous_const))
      ((cUp 0 (Nat.succ_pos r)).mul (ctH 0 (Nat.zero_le r))) hpt0
  -- the weight of a level against the block of `|H|`
  have hw : ∀ i, i < r + 1 →
      ladMean s β₀ Nc Kr r i (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V *
          ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V) =
        ladUpMean s β₀ Nc Kr r δ F P H i +
          if i < r then ladDownMean s β₀ Nc Kr r δ F P H i else 0 := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.mp hi
    have hup : ladMean s β₀ Nc Kr r i (fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V *
          ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V) =
        ladUpMean s β₀ Nc Kr r δ F P H i := rfl
    by_cases hir : i < r
    · have e : (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V *
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V) =
          fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V *
              ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V +
            ladMixDown s β₀ Nc Kr r δ F P i V *
              ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V :=
        funext fun V ↦ by
          unfold ladMixWeight
          rw [ite_eq_left hir, add_mul]
      rw [e, ite_eq_left hir]
      exact ladMean_add hs β₀ Nc hKr r i ((cUp i hi).mul (ctH i hi'))
        ((cDn i hir).mul (ctH i hi'))
    · have e : (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V *
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V) =
          fun V ↦ ladMixUp s β₀ Nc Kr r δ F P i V *
            ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V :=
        funext fun V ↦ by
          unfold ladMixWeight
          rw [ite_eq_right hir, add_zero]
      rw [e, ite_eq_right hir, add_zero, hup]
  -- the sums over the levels
  have hsplit := ymExpect4D_mul_sub_eq_sum_ladCov hs β₀ Nc hKr r hH hF 0
  have e0 : (fun U ↦ H U * F U) = fun U ↦ H U * (F U - 0) :=
    funext fun U ↦ by rw [sub_zero]
  have h5 : ∑ j ∈ Finset.range r, ladCov s β₀ Nc Kr r H F j ≤
      ∑ j ∈ Finset.range r, (ladUpMean s β₀ Nc Kr r δ F P H (j + 1) +
        ladDownMean s β₀ Nc Kr r δ F P H j +
          ladExceptTerm s β₀ Nc Kr r δ CP E j * Hb) :=
    Finset.sum_le_sum fun j hj ↦ hlev j (Finset.mem_range.mp hj)
  have hexcT : ladExceptTotal s β₀ Nc Kr r δ CP E =
      ∑ j ∈ Finset.range r, ladExceptTerm s β₀ Nc Kr r δ CP E j := rfl
  have h6 : ∑ j ∈ Finset.range r, (ladUpMean s β₀ Nc Kr r δ F P H (j + 1) +
        ladDownMean s β₀ Nc Kr r δ F P H j +
          ladExceptTerm s β₀ Nc Kr r δ CP E j * Hb) =
      ∑ j ∈ Finset.range r, ladUpMean s β₀ Nc Kr r δ F P H (j + 1) +
          ∑ j ∈ Finset.range r, ladDownMean s β₀ Nc Kr r δ F P H j +
        ladExceptTotal s β₀ Nc Kr r δ CP E * Hb := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hexcT]
  have h1 : ∑ i ∈ Finset.range (r + 1), ladMean s β₀ Nc Kr r i
        (fun V ↦ ladMixWeight s β₀ Nc Kr r δ F P i V *
          ladBlock s β₀ Nc Kr r (fun U ↦ |H U|) i V) =
      ∑ i ∈ Finset.range (r + 1), (ladUpMean s β₀ Nc Kr r δ F P H i +
        if i < r then ladDownMean s β₀ Nc Kr r δ F P H i else 0) :=
    Finset.sum_congr rfl fun i hi ↦ hw i (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.range (r + 1), (ladUpMean s β₀ Nc Kr r δ F P H i +
        if i < r then ladDownMean s β₀ Nc Kr r δ F P H i else 0) =
      ∑ i ∈ Finset.range (r + 1), ladUpMean s β₀ Nc Kr r δ F P H i +
        ∑ i ∈ Finset.range (r + 1),
          (if i < r then ladDownMean s β₀ Nc Kr r δ F P H i else 0) :=
    Finset.sum_add_distrib
  have h3 : ∑ i ∈ Finset.range (r + 1), ladUpMean s β₀ Nc Kr r δ F P H i =
      ∑ j ∈ Finset.range r, ladUpMean s β₀ Nc Kr r δ F P H (j + 1) +
        ladUpMean s β₀ Nc Kr r δ F P H 0 :=
    Finset.sum_range_succ' (fun i ↦ ladUpMean s β₀ Nc Kr r δ F P H i) r
  have h4 : ∑ i ∈ Finset.range (r + 1),
        (if i < r then ladDownMean s β₀ Nc Kr r δ F P H i else 0) =
      ∑ j ∈ Finset.range r, ladDownMean s β₀ Nc Kr r δ F P H j := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl r), add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  rw [e0, hsplit, h1, h2, h3, h4]
  linarith [hbase, h5, h6]

/-- **`ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing`.** THE MOMENTS OF THE
    ANNULUS MEAN FROM THE RELATIVE MIXING OF EVERY STEP OF A LADDER: on a cube that is the
    finest box of the ladder, under the data of the ladder with every link of `T r` in the ball
    of the radius `R` about `z`, with `F` the cell field at `z` less its mean, `θ i > 0` with
    the sum one and `S` a bound of the centred conditional mean: Wilson's mean of the
    `(n + 2)`-th power of the centred annulus mean is at most
    `Σ_(i ≤ r) (θ i ^ (n + 1))⁻¹ ladMean i (ladMixWeight i ^ (n + 2)) +
      (n + 2) ladExceptTotal S ^ (n + 1)`. -/
theorem ymExpect4D_abs_pow_annulusCondCentred_le_of_relative_mixing
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β₀ : ℝ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
    (hKr : LadderLaws G Nc Kr Rd) {r M' R : ℕ} [NeZero M']
    (h : scaleBox4D r Nc = cube4 M') (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (z : Site4D (cube4 M'))
    (hψ : Continuous (ψ z))
    {T : (i : ℕ) → Link4D (scaleBox4D i Nc) → Prop} [∀ i, DecidablePred (T i)]
    {ΛF : (i : ℕ) → Finset (Site4D (scaleBox4D i Nc))}
    {E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {δ : ℕ → ℝ}
    (hT : ∀ i, i < r → ∀ ℓ : Link4D (scaleBox4D i Nc), T i ℓ →
      Rd i ℓ ⊆ ΛF i)
    (hδ : ∀ i, i < r → 0 ≤ δ i) (hE : ∀ i, i < r → MeasurableSet (E i))
    (hrel : ∀ i, i < r → ∀ V : Link4D (scaleBox4D i Nc) → G, V ∉ E i →
      KerMixing G (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (Kr.ker i)
        (ladFine G s β₀ Nc Kr r i) (ΛF i) (T (i + 1)) (δ i) V)
    (hTball : ∀ e : Link4D (scaleBox4D r Nc), T r e → ballLinkPred M' R z (castLink h e))
    {P : (i : ℕ) → (Link4D (scaleBox4D i Nc) → G) → ℝ} {CP : ℕ → ℝ}
    (hPc : ∀ i, i < r + 1 → Continuous (P i)) (hP0 : ∀ V, P 0 V = 0)
    (hPb : ∀ i, i < r → ∀ U, |P (i + 1) U| ≤ CP i)
    (hP_reads : ∀ i, i < r →
      ReadsTreeGaugeOn (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
        (ΛF i) (P (i + 1)))
    {θ : ℕ → ℝ} (hθ : ∀ i < r + 1, 0 < θ i) (hθ1 : ∑ i ∈ Finset.range (r + 1), θ i = 1)
    {S : ℝ}
    (hS : ∀ U, |ballCondExpect G s β₀ M' R z (ψ z) U - fieldMean s β₀ (cube4 M') ψ| ≤ S)
    (n : ℕ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ |annulusCondCentred G s β₀ M' R ψ z U| ^ (n + 2)) ≤
      ∑ i ∈ Finset.range (r + 1), (θ i ^ (n + 1))⁻¹ *
          ladMean s β₀ Nc Kr r i
            (fun V ↦ ladMixWeight s β₀ Nc Kr r δ
              (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P i V ^ (n + 2)) +
        ((n : ℝ) + 2) * (ladExceptTotal s β₀ Nc Kr r δ CP E * S ^ (n + 1)) := by
  have hF : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦
      ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) :=
    (hψ.comp (continuous_castCfg h)).sub continuous_const
  refine ymExpect4D_abs_pow_annulusCondCentred_le_of_level_weights hs β₀ hKr h hR z hψ
    (g := fun i V ↦ ladMixWeight s β₀ Nc Kr r δ
      (fun U ↦ ψ z (castCfg h U) - fieldMean s β₀ (cube4 M') ψ) P i V)
    (fun i hi ↦ continuous_ladMixWeight hs β₀ Nc hKr r δ hF hPc i hi)
    (fun i _ V ↦ ladMixWeight_nonneg hs β₀ Nc hKr r hδ _ P i V) hθ hθ1 hS ?_ n
  intro H hHc hHag Hb hHb
  have hH' : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ H (castCfg h U)) :=
    hHc.comp (continuous_castCfg h)
  have hoff : ∀ (U : Link4D (scaleBox4D r Nc) → G) (u : Subtype (T r) → G),
      H (castCfg h (patchLinks (T r) u U)) = H (castCfg h U) := fun U u ↦
    hHag _ _ (castCfg_agree_of_agree h (P := ballLinkPred M' R z) fun e he ↦
      patchLinks_of_neg (T r) u U fun hTe ↦ he (hTball e hTe))
  have hW1 := ymExpect4D_mul_le_sum_ladMixWeight hs β₀ Nc hKr r hT hδ hE hrel hPc
    hP0 hPb hP_reads hH' hF (fun U ↦ hHb (castCfg h U)) hoff
  exact (ymExpect4D_castCfg G s β₀ h
    (fun U' ↦ H U' * (ψ z U' - fieldMean s β₀ (cube4 M') ψ))).symm.le.trans hW1

end

end Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D
