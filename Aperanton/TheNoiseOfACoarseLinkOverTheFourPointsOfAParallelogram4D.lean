/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D
import Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
/-!
# The noise of a coarse link over the four points of a parallelogram

Namespace `Aperanton.TheNoiseOfACoarseLinkOverTheFourPointsOfAParallelogram4D`.

## What it binds

One coarse link `ℓ` of a framed block step of the side `L` in SU(2) on the four-dimensional torus.
`stepMean L (blockWeight L) U r ℓ` is the mean over the block of the first end of `ℓ` of the `L ^ 4`
straight lines of `L` fine links, each read in the frames of the two ends, and the noise of a value
`v` of the coarse link is the length of this mean less the real part of the mean times the conjugate
of `v`. Four pairs of a field and frames are given round a reference `P`, `ρ`: their links are
`W k P` and their frames `Z k ρ`, with letters `W k`, `Z k` whose exponents run over the four points
of parallelograms.

## What it proves

1. `abs_norm_expand_le`: THE LENGTH OF A QUATERNION NEAR ANOTHER ONE to the second order, by its
   part along the direction and the square of its part across it.
2. `cross_noise_ge`: THE NOISE OF A MEAN OF WORDS OVER THE FOUR POINTS. The alternating sum is at
   least the square across the direction of the mean of the linear part of the wide combination of
   the exponents, less that of the thin one, over four times the length of the mean, up to the
   distance of the value from this direction times the squares of the exponents.
3. `framedLine_eq_word`: A FRAMED LINE IS A WORD ROUND ITS VALUE AT THE REFERENCE, with `L + 2`
   letters that are the letters of its links and frames turned to the first end of the line.
4. `link_noise_ge`: THE NOISE OF A COARSE LINK OVER THE FOUR POINTS is at least `3 / 32` times the
   square of the flat mean of the wide combination, up to `3 σ` times its size, the size of the thin
   one and the third power of the exponents. The flat mean is the mean over the block of the sum of
   the exponents of the links along a line and of the difference of those of its two frames, and `σ`
   is the distance of the reference from the unit along the lines, in the mean of squares.

## The proof

The words are taken to the second order (set 1222uy). The first order of the noise in the mean is
the distance of the value from the direction of the mean, which is small for a reference near the
unit pair; it meets the second order of the words, which the squares of the exponents bound. The
second order of the length is the square of the part across the mean, a positive form in the linear
part of the words. The turns of the letters are near one along the line, so the linear part is near
the flat mean by the inequality of Cauchy and Schwarz over the block.

## The row

In the inequality between four values of the effective weight of a level every coarse link carries
the sharpness times its noise. The flat means of all coarse links are the second part of the flat
form of a framed step (`stepForm`, set 1222sv), whose coercivity pays for the errors.

## The constants at the values the hypotheses force

The third power stands with `56 (c + 2) ^ 3 ((L + 2) b) ^ 3` for exponents of at most `b`: for
`b = κ ^ (-1/2) L ^ C` and a sharpness of at most `κ` this is `κ ^ (-1/2)` times a power of the
side. The number `σ` is a power of the closeness of a clean pair.

## The controls

For equal pairs the wide and the thin combination vanish and both sides are the third power alone.
The forged claim leaves out that the mean is at least one half long: near
zero the length has a corner.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`sideForm`; `sideForm_apply`; `sideForm_self`; `sq_inner_le`; `sideForm_self_nonneg`;
`sideForm_self_le`; `abs_sideForm_le`; `abs_sideForm_sub_le`; `abs_norm_expand_le`; `linMean`;
`meanSq`; `meanSq_nonneg`; `linMean_cross`; `linMean_wide`; `linMean_thin`; `norm_linMean_le`;
`sq_mean_le`; `cross_noise_ge`; `between`; `between_zero`; `between_mid`; `between_last`;
`wordOf_between`; `sum_between`; `letter_between`; `turnBy`; `norm_turnBy`; `lineTurn`;
`norm_lineTurn`; `lineExp`; `lineLet`; `letter_lineLet`; `framedLine_eq_word`; `turnBy_add`;
`turnBy_smul`; `turnBy_zero`; `cross_turnBy`; `lineMap`; `lineExp_wide_thin`; `lineExp_cross`;
`sum_norm_lineExp`; `flatLine`; `flatMean`; `lineLen`; `lineSize`; `lineDev`; `lineLen_nonneg`;
`lineSize_nonneg`; `norm_mul_sub_one_le`; `norm_star_sub_one`; `norm_axisHol_sub_one_le`;
`reference_near`; `norm_turnBy_mul_sub_le`; `norm_lineExp_sum_sub_le`; `link_noise_ge`.

## The domain of the statements

SU(2); fine tori of `L` times the sides of the coarse torus; every coarse link, every reference near
the unit along its lines, every scale `l`, letters with a constant `c`, exponents with
`(c + 2) (L + 2) b` at most one quarter.
-/

set_option autoImplicit false

namespace Aperanton.TheNoiseOfACoarseLinkOverTheFourPointsOfAParallelogram4D



noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise
  stepMean)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.LeastFramesOnABox4D (star_mul_of_unit mul_star_of_unit)
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D (starts
  mem_starts)
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
  (sum_starts_weight)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)
open Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D

/-! ## Section 1. The length of a quaternion to the second order -/

section Length

/-- **THE PART OF A QUATERNION ACROSS A DIRECTION**, its square as a bilinear form. -/
def sideForm (e : ℍ) : ℍ →ₗ[ℝ] ℍ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, v⟫ - ⟪e, u⟫ * ⟪e, v⟫)
    (fun u u' v ↦ by
      rw [inner_add_left, inner_add_right]
      ring)
    (fun t u v ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
      ring)
    (fun u v v' ↦ by
      rw [inner_add_right, inner_add_right]
      ring)
    fun t u v ↦ by
      rw [real_inner_smul_right, real_inner_smul_right, smul_eq_mul]
      ring

theorem sideForm_apply (e u v : ℍ) : sideForm e u v = ⟪u, v⟫ - ⟪e, u⟫ * ⟪e, v⟫ := rfl

theorem sideForm_self (e u : ℍ) : sideForm e u u = ‖u‖ ^ 2 - ⟪e, u⟫ ^ 2 := by
  rw [sideForm_apply, real_inner_self_eq_norm_sq, sq ⟪e, u⟫]

theorem sq_inner_le {e : ℍ} (he : ‖e‖ ≤ 1) (u : ℍ) : ⟪e, u⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm e u
  have h2 := h1.trans (mul_le_of_le_one_left (norm_nonneg u) he)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rwa [sq_abs] at h3

theorem sideForm_self_nonneg {e : ℍ} (he : ‖e‖ ≤ 1) (u : ℍ) : 0 ≤ sideForm e u u := by
  rw [sideForm_self]
  exact sub_nonneg.mpr (sq_inner_le he u)

theorem sideForm_self_le (e u : ℍ) : sideForm e u u ≤ ‖u‖ ^ 2 := by
  rw [sideForm_self]
  linarith only [sq_nonneg ⟪e, u⟫]

theorem abs_sideForm_le {e : ℍ} (he : ‖e‖ ≤ 1) (u v : ℍ) :
    |sideForm e u v| ≤ 2 * (‖u‖ * ‖v‖) := by
  rw [sideForm_apply]
  have h1 := abs_real_inner_le_norm u v
  have h2 := (abs_real_inner_le_norm e u).trans (mul_le_of_le_one_left (norm_nonneg u) he)
  have h3 := (abs_real_inner_le_norm e v).trans (mul_le_of_le_one_left (norm_nonneg v) he)
  have h4 : |⟪e, u⟫ * ⟪e, v⟫| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg u)
  have h5 := abs_sub ⟪u, v⟫ (⟪e, u⟫ * ⟪e, v⟫)
  linarith only [h1, h4, h5]

/-- The form at two quaternions near each other. -/
theorem abs_sideForm_sub_le {e : ℍ} (he : ‖e‖ ≤ 1) (u v : ℍ) :
    |sideForm e u u - sideForm e v v| ≤ 2 * (‖u - v‖ * (‖u‖ + ‖v‖)) := by
  have h1 : sideForm e u u - sideForm e v v = sideForm e (u - v) u + sideForm e v (u - v) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [h1]
  have h2 := abs_add_le (sideForm e (u - v) u) (sideForm e v (u - v))
  have h3 := abs_sideForm_le he (u - v) u
  have h4 := abs_sideForm_le he v (u - v)
  linarith only [h2, h3, h4]

/-- **THE LENGTH OF A QUATERNION NEAR ANOTHER ONE** to the second order: the part along the
    direction, and the square of the part across it over twice the length. -/
theorem abs_norm_expand_le {m δ : ℍ} (hm : 1 / 2 ≤ ‖m‖) (hδ : ‖δ‖ ≤ 1 / 4) :
    |‖m + δ‖ - (‖m‖ + ⟪‖m‖⁻¹ • m, δ⟫ + sideForm (‖m‖⁻¹ • m) δ δ / (2 * ‖m‖))| ≤
      8 * ‖δ‖ ^ 3 := by
  obtain ⟨R, hR⟩ : ∃ R, R = ‖m‖ := ⟨_, rfl⟩
  rw [← hR] at hm ⊢
  have R0 : 0 < R := by linarith only [hm]
  obtain ⟨e, he⟩ : ∃ e, e = R⁻¹ • m := ⟨_, rfl⟩
  rw [← he]
  have e1 : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg R0.le, ← hR, inv_mul_cancel₀ R0.ne']
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪e, δ⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = sideForm e δ δ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ‖δ‖ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by
    rw [hx]
    exact norm_nonneg δ
  have β0 : 0 ≤ β := by
    rw [hβ]
    exact sideForm_self_nonneg e1 δ
  have β1 : β ≤ x ^ 2 := by
    rw [hβ, hx]
    exact sideForm_self_le e δ
  have α1 : |α| ≤ x := by
    rw [hα, hx]
    exact (abs_real_inner_le_norm e δ).trans (mul_le_of_le_one_left (norm_nonneg δ) e1)
  rw [← hx] at hδ
  have α2 := abs_le.mp α1
  obtain ⟨X, hX⟩ : ∃ X, X = ‖m + δ‖ - (R + α) := ⟨_, rfl⟩
  have h1 : ‖m + δ‖ ^ 2 = (R + α) ^ 2 + β := by
    have a1 : ⟪m, δ⟫ = R * α := by
      rw [hα, he, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ R0.ne', one_mul]
    have a2 := sideForm_self e δ
    rw [← hβ, ← hα] at a2
    rw [norm_add_sq_real, ← hR, a1, a2]
    ring
  have h2 : X * (X + 2 * (R + α)) = β := by
    rw [hX]
    linarith only [h1]
  have h3 : 0 ≤ X := by
    by_contra h
    have a1 := not_le.mp h
    have a2 := norm_nonneg (m + δ)
    have a3 : 0 < X + 2 * (R + α) := by
      rw [hX]
      linarith only [a2, hm, hδ, α2.1]
    have a4 := mul_neg_of_neg_of_pos a1 a3
    linarith only [a4, h2, β0]
  have h4 : X ≤ 2 * x ^ 2 := by
    have a1 : X * (1 / 2) ≤ X * (X + 2 * (R + α)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3, hm, hδ, α2.1]) h3
    linarith only [a1, h2, β1]
  have h5 : ‖m + δ‖ - (R + α + β / (2 * R)) = -(X * (2 * α + X)) / (2 * R) := by
    have a1 : β / (2 * R) = (X * (2 * α + X) + X * (2 * R)) / (2 * R) := by
      rw [← h2]
      congr 1
      ring
    rw [a1, add_div, mul_div_cancel_right₀ X (by positivity : 2 * R ≠ 0), neg_div]
    linarith only [hX]
  rw [← hα, ← hβ, h5, ← hx, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * R),
    div_le_iff₀ (by positivity : 0 < 2 * R), abs_mul, abs_of_nonneg h3]
  have h6 : |2 * α + X| ≤ 3 * x := by
    have a1 : 2 * x ^ 2 ≤ x := by
      have a2 := mul_le_mul_of_nonneg_left hδ x0
      linarith only [a2, x0]
    rw [abs_le]
    constructor
    · linarith only [α2.1, h3, x0]
    · linarith only [α2.2, h4, a1]
  have h7 : X * |2 * α + X| ≤ 2 * x ^ 2 * (3 * x) :=
    mul_le_mul h4 h6 (abs_nonneg _) (by positivity)
  have h8 : 0 ≤ x ^ 3 := pow_nonneg x0 3
  have h9 := mul_le_mul_of_nonneg_right hm h8
  linarith only [h7, h9, h8]

end Length

/-! ## Section 2. The noise of a mean of words over the four points of a parallelogram -/

section Mean

variable {ι : Type*} {s : Finset ι} {a : ι → ℝ} {g : ι → ℍ} {c S l : ℝ} {n : ℕ} {v : ℍ}

/-- The linear part of a mean of words. -/
def linMean (s : Finset ι) (a : ι → ℝ) (g : ι → ℍ) (n : ℕ) (p : ι → ℕ → ℍ) : ℍ :=
  ∑ i ∈ s, a i • ((∑ r ∈ range n, p i r) * g i)

/-- The squares of the exponents of a mean of words. -/
def meanSq (s : Finset ι) (a : ι → ℝ) (n : ℕ) (p : ι → ℕ → ℍ) : ℝ :=
  ∑ i ∈ s, a i * (∑ r ∈ range n, ‖p i r‖) ^ 2

theorem meanSq_nonneg (ha : ∀ i ∈ s, 0 ≤ a i) (n : ℕ) (p : ι → ℕ → ℍ) : 0 ≤ meanSq s a n p :=
  sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (sq_nonneg _)

/-- The linear part at four points. -/
theorem linMean_cross (p : Fin 4 → ι → ℕ → ℍ) :
    (cross fun k ↦ linMean s a g n (p k)) = linMean s a g n (cross p) := by
  unfold cross linMean
  simp only [Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, add_mul, sub_mul,
    smul_add, smul_sub]

theorem linMean_wide (l : ℝ) (p : Fin 4 → ι → ℕ → ℍ) :
    (wide l fun k ↦ linMean s a g n (p k)) = linMean s a g n (wide l p) := by
  unfold wide linMean
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, sum_add_distrib, sum_sub_distrib,
    add_mul, sub_mul, smul_add, smul_sub, ← smul_sum, smul_mul_assoc, smul_comm (a _)]

theorem linMean_thin (l : ℝ) (p : Fin 4 → ι → ℕ → ℍ) :
    (thin l fun k ↦ linMean s a g n (p k)) = linMean s a g n (thin l p) := by
  unfold thin linMean
  simp only [Pi.sub_apply, Pi.smul_apply, sum_sub_distrib,
    sub_mul, smul_sub, ← smul_sum, smul_mul_assoc, smul_comm (a _)]

/-- The size of the linear part of a mean. -/
theorem norm_linMean_le (ha : ∀ i ∈ s, 0 ≤ a i) (hg : ∀ i ∈ s, ‖g i‖ = 1) (p : ι → ℕ → ℍ) :
    ‖linMean s a g n p‖ ≤ ∑ i ∈ s, a i * ∑ r ∈ range n, ‖p i r‖ := by
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (ha i hi), norm_mul, hg i hi, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (ha i hi)

/-- The square of a mean against the mean of the squares. -/
theorem sq_mean_le (ha : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∑ i ∈ s, a i = 1) (f : ι → ℝ) :
    (∑ i ∈ s, a i * f i) ^ 2 ≤ ∑ i ∈ s, a i * f i ^ 2 := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i ↦ a i * f i) (f := a)
    (g := fun i ↦ a i * f i ^ 2) ha (fun i hi ↦ mul_nonneg (ha i hi) (sq_nonneg _))
    fun i _ ↦ le_of_eq (by ring)
  rwa [ha1, one_mul] at h1

/-- **THE NOISE OF A MEAN OF WORDS OVER THE FOUR POINTS OF A PARALLELOGRAM.** The exponents of the
    letters run over the four points of parallelograms round words with the values `g i`. Then the
    alternating sum of the noise of a unit quaternion `v` against the mean is at least the square of
    the linear part of the wide combination across the direction of the mean, less that of the thin
    one, over four times the length of the mean, up to the distance of `v` from the direction of the
    mean times the squares of the exponents and to the third power of the exponents. -/
theorem cross_noise_ge (hc : 0 ≤ c) (hl : l ≠ 0) (S0 : 0 ≤ S) (S1 : (c + 2) * S ≤ 1 / 4)
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∑ i ∈ s, a i = 1) (hg : ∀ i ∈ s, ‖g i‖ = 1) (hv : ‖v‖ = 1)
    {x u : Fin 4 → ι → ℕ → ℍ} (h : ∀ k, ∀ i ∈ s, ∀ r < n, Letter c (x k i r) (u k i r))
    (hx : ∀ i ∈ s, (cross fun k ↦ x k i) = 0)
    (hS : ∀ k, ∀ i ∈ s, ∑ r ∈ range n, ‖x k i r‖ ≤ S) {m : ℍ}
    (hm : m = ∑ i ∈ s, a i • g i) (hm1 : 1 / 2 ≤ ‖m‖) :
    (sideForm (‖m‖⁻¹ • m) (linMean s a g n (wide l x)) (linMean s a g n (wide l x)) -
        sideForm (‖m‖⁻¹ • m) (linMean s a g n (thin l x)) (linMean s a g n (thin l x))) /
          (4 * ‖m‖) -
      (1 / 2 * ‖‖m‖⁻¹ • m - v‖ * (meanSq s a n (wide l x) + meanSq s a n (thin l x)) +
        56 * ((c + 2) ^ 3 * S ^ 3)) ≤
      cross fun k ↦ noise (∑ i ∈ s, a i • (wordOf (u k i) n * g i)) v := by
  obtain ⟨R, hR⟩ : ∃ R, R = ‖m‖ := ⟨_, rfl⟩
  rw [← hR] at hm1 ⊢
  have R0 : 0 < R := by linarith only [hm1]
  obtain ⟨e, he⟩ : ∃ e, e = R⁻¹ • m := ⟨_, rfl⟩
  rw [← he]
  have e1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg R0.le, ← hR, inv_mul_cancel₀ R0.ne']
  have C0 : 0 ≤ c + 2 := by linarith only [hc]
  -- the change of the mean at every point
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 4 → ℍ, ∀ k, δ k = ∑ i ∈ s, a i • ((wordOf (u k i) n - 1) * g i) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin 4 → ℍ, ∀ k, Λ k = linMean s a g n (x k) := ⟨_, fun _ ↦ rfl⟩
  have mean : ∀ k, ∑ i ∈ s, a i • (wordOf (u k i) n * g i) = m + δ k := fun k ↦ by
    rw [hm, hδ, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, sub_mul, one_mul, add_sub_cancel]
  have bound : ∀ (f : ι → ℍ) (B : ℝ), (∀ i ∈ s, ‖f i‖ ≤ B) → ‖∑ i ∈ s, a i • (f i * g i)‖ ≤ B := by
    intro f B hf
    refine (norm_sum_le_of_le s (f := fun i ↦ a i • (f i * g i)) (n := fun i ↦ a i * B)
      fun i hi ↦ ?_).trans (le_of_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg (ha i hi), norm_mul, hg i hi, mul_one]
      exact mul_le_mul_of_nonneg_left (hf i hi) (ha i hi)
    · rw [← sum_mul, ha1, one_mul]
  have near := fun k i (hi : i ∈ s) ↦ word_near hc n (h k i hi)
  have X0 : ∀ k i, 0 ≤ ∑ r ∈ range n, ‖x k i r‖ := fun k i ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have δ1 : ∀ k, ‖δ k‖ ≤ (c + 2) * S := fun k ↦ by
    rw [hδ]
    exact bound _ _ fun i hi ↦ (near k i hi).1.trans (mul_le_mul_of_nonneg_left (hS k i hi) C0)
  have Λ1 : ∀ k, ‖Λ k‖ ≤ S := fun k ↦ by
    rw [hΛ]
    exact bound _ _ fun i hi ↦ (norm_sum_le _ _).trans (hS k i hi)
  have δ2 : ∀ k, ‖δ k - Λ k‖ ≤ (c + 2) * S ^ 2 := fun k ↦ by
    have a1 : δ k - Λ k =
        ∑ i ∈ s, a i • ((wordOf (u k i) n - 1 - ∑ r ∈ range n, x k i r) * g i) := by
      rw [hδ, hΛ]
      unfold linMean
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub, ← sub_mul]
    rw [a1]
    exact bound _ _ fun i hi ↦ (near k i hi).2.1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (X0 k i) (hS k i hi) 2) C0)
  -- the noise to the second order
  have expand : ∀ k, |noise (m + δ k) v - (noise m v + ⟪e - v, δ k⟫ +
      sideForm e (Λ k) (Λ k) / (2 * R))| ≤ 12 * ((c + 2) ^ 3 * S ^ 3) := fun k ↦ by
    have a1 := abs_norm_expand_le (m := m) (δ := δ k) (by rw [← hR]; exact hm1)
      ((δ1 k).trans S1)
    rw [← hR, ← he] at a1
    have a2 : ‖δ k‖ ^ 3 ≤ (c + 2) ^ 3 * S ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (δ1 k) 3
    have a3 := abs_sideForm_sub_le e1.le (δ k) (Λ k)
    have a4 : 2 * (‖δ k - Λ k‖ * (‖δ k‖ + ‖Λ k‖)) ≤ 4 * ((c + 2) ^ 3 * S ^ 3) := by
      have b1 : ‖δ k‖ + ‖Λ k‖ ≤ 2 * ((c + 2) * S) := by
        have b2 := mul_nonneg hc S0
        linarith only [δ1 k, Λ1 k, b2, S0]
      have b3 := mul_le_mul (δ2 k) b1 (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg C0 (sq_nonneg S))
      have b4 : (c + 2) ^ 2 * S ^ 3 ≤ (c + 2) ^ 3 * S ^ 3 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hc]) (by norm_num))
          (pow_nonneg S0 3)
      linarith only [b3, b4]
    have a5 : |sideForm e (δ k) (δ k) / (2 * R) - sideForm e (Λ k) (Λ k) / (2 * R)| ≤
        4 * ((c + 2) ^ 3 * S ^ 3) := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * R),
        div_le_iff₀ (by positivity : 0 < 2 * R)]
      have b1 : 0 ≤ 4 * ((c + 2) ^ 3 * S ^ 3) := by positivity
      have b2 := mul_le_mul_of_nonneg_left hm1 b1
      linarith only [a3, a4, b2]
    have a6 : noise (m + δ k) v - (noise m v + ⟪e - v, δ k⟫ + sideForm e (Λ k) (Λ k) / (2 * R)) =
        (‖m + δ k‖ - (R + ⟪e, δ k⟫ + sideForm e (δ k) (δ k) / (2 * R))) +
          (sideForm e (δ k) (δ k) / (2 * R) - sideForm e (Λ k) (Λ k) / (2 * R)) := by
      unfold noise
      rw [inner_sub_left, inner_add_left, ← hR, real_inner_comm (δ k) v]
      ring
    rw [a6]
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, a2, a5]
  -- the four points
  have cΛ : cross Λ = 0 := by
    have a1 : Λ = fun k ↦ linMean s a g n (x k) := funext hΛ
    rw [a1, linMean_cross]
    refine sum_eq_zero fun i hi ↦ ?_
    have a2 : ∑ r ∈ range n, cross x i r = 0 := sum_eq_zero fun r _ ↦ congrFun (hx i hi) r
    rw [a2, zero_mul, smul_zero]
  have cS := cross_bilinear (sideForm e) cΛ hl
  have wΛ : wide l Λ = linMean s a g n (wide l x) := by
    have a1 : Λ = fun k ↦ linMean s a g n (x k) := funext hΛ
    rw [a1, linMean_wide]
  have tΛ : thin l Λ = linMean s a g n (thin l x) := by
    have a1 : Λ = fun k ↦ linMean s a g n (x k) := funext hΛ
    rw [a1, linMean_thin]
  rw [wΛ, tΛ, smul_eq_mul] at cS
  have cδ : ‖cross δ‖ ≤ 1 / 2 * (meanSq s a n (wide l x) + meanSq s a n (thin l x)) +
      4 * ((c + 2) * S ^ 3) := by
    have a1 : cross δ = ∑ i ∈ s, a i • ((cross fun k ↦ wordOf (u k i) n) * g i) := by
      unfold cross
      rw [hδ, hδ, hδ, hδ, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub, ← smul_sub, ← smul_add, ← sub_mul, ← sub_mul, ← add_mul]
      congr 2
      abel
    rw [a1]
    have a2 : ∀ i ∈ s, ‖a i • ((cross fun k ↦ wordOf (u k i) n) * g i)‖ ≤
        1 / 2 * (a i * (∑ r ∈ range n, ‖wide l x i r‖) ^ 2) +
          1 / 2 * (a i * (∑ r ∈ range n, ‖thin l x i r‖) ^ 2) + a i * (4 * ((c + 2) * S ^ 3)) := by
      intro i hi
      have b1 := norm_cross_word_le (S := S) hc hl (x := fun k ↦ x k i) (u := fun k ↦ u k i)
        (fun k r hr ↦ h k i hi r hr) (hx i hi) fun k ↦ hS k i hi
      have b2 := norm_wordForm_le n (wide l x i) (wide l x i)
      have b3 := norm_wordForm_le n (thin l x i) (thin l x i)
      have b4 : ‖(1 / 2 : ℝ) • (wordForm n (wide l x i) (wide l x i) -
          wordForm n (thin l x i) (thin l x i))‖ ≤ 1 / 2 * ((∑ r ∈ range n, ‖wide l x i r‖) ^ 2 +
            (∑ r ∈ range n, ‖thin l x i r‖) ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by norm_num)
        linarith only [b2, b3]
      have b5 : ‖cross fun k ↦ wordOf (u k i) n‖ ≤ 4 * ((c + 2) * S ^ 3) +
          1 / 2 * ((∑ r ∈ range n, ‖wide l x i r‖) ^ 2 +
            (∑ r ∈ range n, ‖thin l x i r‖) ^ 2) := by
        have b6 := norm_add_le ((cross fun k ↦ wordOf (u k i) n) -
          (1 / 2 : ℝ) • (wordForm n (wide l x i) (wide l x i) -
            wordForm n (thin l x i) (thin l x i)))
              ((1 / 2 : ℝ) • (wordForm n (wide l x i) (wide l x i) -
                wordForm n (thin l x i) (thin l x i)))
        rw [sub_add_cancel] at b6
        exact b6.trans (add_le_add b1 b4)
      rw [norm_smul, Real.norm_of_nonneg (ha i hi), norm_mul, hg i hi, mul_one]
      have b7 := mul_le_mul_of_nonneg_left b5 (ha i hi)
      linarith only [b7]
    refine (norm_sum_le_of_le s a2).trans (le_of_eq ?_)
    unfold meanSq
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ha1, one_mul]
    ring
  have cI := abs_le.mp ((abs_real_inner_le_norm (e - v) (cross δ)).trans
    (mul_le_mul_of_nonneg_left cδ (norm_nonneg (e - v))))
  have ev : ‖e - v‖ ≤ 2 := by
    have a1 := norm_sub_le e v
    rw [e1, hv] at a1
    linarith only [a1]
  have a7 : ⟪e - v, cross δ⟫ = ⟪e - v, δ 0⟫ - ⟪e - v, δ 1⟫ - ⟪e - v, δ 2⟫ + ⟪e - v, δ 3⟫ := by
    unfold cross
    rw [inner_add_right, inner_sub_right, inner_sub_right]
  have a8 : ‖e - v‖ * (4 * ((c + 2) * S ^ 3)) ≤ 8 * ((c + 2) ^ 3 * S ^ 3) := by
    have b1 : (c + 2) * S ^ 3 ≤ (c + 2) ^ 3 * S ^ 3 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith only [hc]) (by norm_num))
        (pow_nonneg S0 3)
    have b2 : 0 ≤ 4 * ((c + 2) * S ^ 3) := by positivity
    have b3 := mul_le_mul_of_nonneg_right ev b2
    linarith only [b1, b3]
  have cS' : sideForm e (Λ 0) (Λ 0) / (2 * R) - sideForm e (Λ 1) (Λ 1) / (2 * R) -
      sideForm e (Λ 2) (Λ 2) / (2 * R) + sideForm e (Λ 3) (Λ 3) / (2 * R) =
        (sideForm e (linMean s a g n (wide l x)) (linMean s a g n (wide l x)) -
          sideForm e (linMean s a g n (thin l x)) (linMean s a g n (thin l x))) / (4 * R) := by
    have b1 : sideForm e (Λ 0) (Λ 0) - sideForm e (Λ 1) (Λ 1) - sideForm e (Λ 2) (Λ 2) +
        sideForm e (Λ 3) (Λ 3) = 1 / 2 * (sideForm e (linMean s a g n (wide l x))
          (linMean s a g n (wide l x)) - sideForm e (linMean s a g n (thin l x))
            (linMean s a g n (thin l x))) := cS
    rw [← sub_div, ← sub_div, ← add_div, b1]
    have b2 : (4 : ℝ) * R = 2 * (2 * R) := by ring
    rw [b2, ← div_div, ← div_div, div_right_comm]
    ring
  unfold cross
  beta_reduce
  rw [mean, mean, mean, mean, ← cS']
  have e0 := (abs_le.mp (expand 0)).1
  have e1' := (abs_le.mp (expand 1)).2
  have e2 := (abs_le.mp (expand 2)).2
  have e3 := (abs_le.mp (expand 3)).1
  linarith only [e0, e1', e2, e3, cI.1, a7, a8]

end Mean

/-! ## Section 3. The framed line of a coarse link as a word round its value at a reference -/

section Line

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ} {c : ℝ}

/-- A family of `L` quaternions with one before and one behind. -/
def between (L : ℕ) (a : ℍ) (f : ℕ → ℍ) (b : ℍ) : ℕ → ℍ :=
  fun m ↦ if m = 0 then a else if m ≤ L then f (m - 1) else b

theorem between_zero (L : ℕ) (a : ℍ) (f : ℕ → ℍ) (b : ℍ) : between L a f b 0 = a := by
  unfold between
  rw [ite_eq_left rfl]

theorem between_mid {L i : ℕ} (hi : i < L) (a : ℍ) (f : ℕ → ℍ) (b : ℍ) :
    between L a f b (i + 1) = f i := by
  unfold between
  rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi), Nat.add_sub_cancel]

theorem between_last (L : ℕ) (a : ℍ) (f : ℕ → ℍ) (b : ℍ) : between L a f b (L + 1) = b := by
  unfold between
  rw [ite_eq_right (Nat.succ_ne_zero L), ite_eq_right (Nat.not_succ_le_self L)]

/-- The word of such a family. -/
theorem wordOf_between (L : ℕ) (a : ℍ) (f : ℕ → ℍ) (b : ℍ) :
    wordOf (between L a f b) (L + 2) = a * wordOf f L * b := by
  have h1 : ∀ i ≤ L, wordOf (between L a f b) (i + 1) = a * wordOf f i := by
    intro i
    induction i with
    | zero =>
      intro _
      change 1 * between L a f b 0 = a * 1
      rw [between_zero, one_mul, mul_one]
    | succ i ih =>
      intro hi
      change wordOf (between L a f b) (i + 1) * between L a f b (i + 1) = a * (wordOf f i * f i)
      rw [ih (Nat.le_of_succ_le hi), between_mid hi, mul_assoc]
  change wordOf (between L a f b) (L + 1) * between L a f b (L + 1) = _
  rw [h1 L le_rfl, between_last]

/-- A sum over such a family. -/
theorem sum_between {E : Type*} [AddCommMonoid E] (F : ℍ → E) (L : ℕ) (a : ℍ) (f : ℕ → ℍ) (b : ℍ) :
    ∑ m ∈ range (L + 2), F (between L a f b m) = F a + ∑ i ∈ range L, F (f i) + F b := by
  rw [sum_range_succ, between_last, sum_range_succ', between_zero, add_comm (F a)]
  congr 2
  exact sum_congr rfl fun i hi ↦ by rw [between_mid (mem_range.mp hi)]

/-- A letter in every place. -/
theorem letter_between {a a' b b' : ℍ} {f f' : ℕ → ℍ} (ha : Letter c a a')
    (hf : ∀ i < L, Letter c (f i) (f' i)) (hb : Letter c b b') :
    ∀ m < L + 2, Letter c (between L a f b m) (between L a' f' b' m) := by
  intro m hm
  rcases m with _ | m
  · rw [between_zero, between_zero]
    exact ha
  · rcases Nat.lt_or_ge m L with h1 | h1
    · rw [between_mid h1, between_mid h1]
      exact hf m h1
    · have h2 : m = L := by omega
      rw [h2, between_last, between_last]
      exact hb

/-- The turn of a quaternion. -/
def turnBy (q x : ℍ) : ℍ := q * x * star q

theorem norm_turnBy {q : ℍ} (hq : ‖q‖ = 1) (x : ℍ) : ‖turnBy q x‖ = ‖x‖ := by
  unfold turnBy
  rw [norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]

/-- The turn at the letter `i` of the line: the frame at its first site and the line of the
    reference to there. -/
def lineTurn (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc)
    (z : Site4D Nf) (i : ℕ) : ℍ := star (quat (ρ (ℓ.1, z))) * quat (axisHol P z ℓ.2 i)

theorem norm_lineTurn (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (z : Site4D Nf) (i : ℕ) : ‖lineTurn P ρ ℓ z i‖ = 1 := by
  unfold lineTurn
  rw [norm_mul, Quaternion.norm_star, norm_quat, norm_quat, one_mul]

/-- **THE EXPONENTS OF A FRAMED LINE** round a reference `P`, `ρ`, for the exponents `w` of the
    links and `ζ` of the frames: each is turned to the first end of the line. -/
def lineExp (L : ℕ) (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (z : Site4D Nf) : ℕ → ℍ :=
  between L (turnBy (star (quat (ρ (ℓ.1, z)))) (-ζ (ℓ.1, z)))
    (fun i ↦ turnBy (lineTurn P ρ ℓ z i) (w (along z ℓ.2 i, ℓ.2)))
      (turnBy (lineTurn P ρ ℓ z L) (ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)))

/-- The letters of a framed line. -/
def lineLet (L : ℕ) (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (W : Link4D Nf → ℍ) (Z : Site4D Nc × Site4D Nf → ℍ) (z : Site4D Nf) : ℕ → ℍ :=
  between L (turnBy (star (quat (ρ (ℓ.1, z)))) (star (Z (ℓ.1, z))))
    (fun i ↦ turnBy (lineTurn P ρ ℓ z i) (W (along z ℓ.2 i, ℓ.2)))
      (turnBy (lineTurn P ρ ℓ z L) (Z (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)))

/-- The letters of a framed line are letters with its exponents. -/
theorem letter_lineLet (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) {w W : Link4D Nf → ℍ} {ζ Z : Site4D Nc × Site4D Nf → ℍ} (z : Site4D Nf)
    (hW : ∀ i < L, Letter c (w (along z ℓ.2 i, ℓ.2)) (W (along z ℓ.2 i, ℓ.2)))
    (hZ : Letter c (ζ (ℓ.1, z)) (Z (ℓ.1, z)))
    (hZ' : Letter c (ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))
      (Z (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))) :
    ∀ m < L + 2, Letter c (lineExp L P ρ ℓ w ζ z m) (lineLet L P ρ ℓ W Z z m) := by
  refine letter_between ?_ (fun i hi ↦ ?_) ?_
  · exact letter_turn (by rw [Quaternion.norm_star, norm_quat]) (letter_star hZ)
  · exact letter_turn (norm_lineTurn P ρ ℓ z i) (hW i hi)
  · exact letter_turn (norm_lineTurn P ρ ℓ z L) hZ'

/-- **A FRAMED LINE IS A WORD ROUND ITS VALUE AT THE REFERENCE.** -/
theorem framedLine_eq_word {U P : Link4D Nf → SU2Group} {r ρ : Site4D Nc × Site4D Nf → SU2Group}
    {W : Link4D Nf → ℍ} {Z : Site4D Nc × Site4D Nf → ℍ} (hU : ∀ e, quat (U e) = W e * quat (P e))
    (hr : ∀ p, quat (r p) = Z p * quat (ρ p)) (ℓ : Link4D Nc) (z : Site4D Nf) :
    quat (framedLine L U r ℓ z) =
      wordOf (lineLet L P ρ ℓ W Z z) (L + 2) * quat (framedLine L P ρ ℓ z) := by
  obtain ⟨a, ha⟩ : ∃ a, a = quat (ρ (ℓ.1, z)) := ⟨_, rfl⟩
  have a1 : ‖a‖ = 1 := by
    rw [ha]
    exact norm_quat _
  have aa : a * star a = 1 := mul_star_of_unit a1
  have aa' : star a * a = 1 := star_mul_of_unit a1
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℍ, ∀ i, A i = quat (axisHol P z ℓ.2 i) := ⟨_, fun _ ↦ rfl⟩
  have A1 : ∀ i, ‖A i‖ = 1 := fun i ↦ by
    rw [hA]
    exact norm_quat _
  have hT : ∀ i, lineTurn P ρ ℓ z i = star a * A i := fun i ↦ by
    rw [hA, ha]
    rfl
  have key : ∀ i, star a * quat (axisHol U z ℓ.2 i) =
      wordOf (fun i ↦ turnBy (lineTurn P ρ ℓ z i) (W (along z ℓ.2 i, ℓ.2))) i * (star a * A i) := by
    intro i
    induction i with
    | zero =>
      rw [hA, axisHol_zero, axisHol_zero]
      exact (one_mul _).symm
    | succ i ih =>
      have t1 : ‖lineTurn P ρ ℓ z i‖ = 1 := norm_lineTurn P ρ ℓ z i
      rw [axisHol_succ, quat_mul, ← mul_assoc, ih, hU]
      change _ = wordOf (fun i ↦ turnBy (lineTurn P ρ ℓ z i) (W (along z ℓ.2 i, ℓ.2))) i *
        turnBy (lineTurn P ρ ℓ z i) (W (along z ℓ.2 i, ℓ.2)) * (star a * A (i + 1))
      have h1 : A (i + 1) = A i * quat (P (along z ℓ.2 i, ℓ.2)) := by
        rw [hA, hA, axisHol_succ, quat_mul]
      rw [h1, ← mul_assoc (star a), ← hT]
      unfold turnBy
      have h3 : wordOf (fun i ↦ lineTurn P ρ ℓ z i * W (along z ℓ.2 i, ℓ.2) *
          star (lineTurn P ρ ℓ z i)) i * (lineTurn P ρ ℓ z i * W (along z ℓ.2 i, ℓ.2) *
            star (lineTurn P ρ ℓ z i)) * (lineTurn P ρ ℓ z i * quat (P (along z ℓ.2 i, ℓ.2))) =
          wordOf (fun i ↦ lineTurn P ρ ℓ z i * W (along z ℓ.2 i, ℓ.2) *
            star (lineTurn P ρ ℓ z i)) i * lineTurn P ρ ℓ z i * W (along z ℓ.2 i, ℓ.2) *
              (star (lineTurn P ρ ℓ z i) * lineTurn P ρ ℓ z i) *
                quat (P (along z ℓ.2 i, ℓ.2)) := by simp only [mul_assoc]
      rw [h3, star_mul_of_unit t1, mul_one]
      simp only [mul_assoc]
  have k1 := key L
  unfold lineLet
  rw [wordOf_between]
  obtain ⟨X, hX⟩ : ∃ X, X =
      wordOf (fun i ↦ turnBy (lineTurn P ρ ℓ z i) (W (along z ℓ.2 i, ℓ.2))) L := ⟨_, rfl⟩
  rw [← hX] at k1 ⊢
  have e1 : ∀ (V : Link4D Nf → SU2Group) (t : Site4D Nc × Site4D Nf → SU2Group),
      quat (framedLine L V t ℓ z) = star (quat (t (ℓ.1, z))) * quat (axisHol V z ℓ.2 L) *
        quat (t (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) := fun V t ↦ by
    unfold framedLine
    rw [quat_mul, quat_mul, quat_inv_star]
  rw [e1, e1, hr, hr, hT, ← ha, ← hA, star_mul]
  unfold turnBy
  rw [star_star]
  obtain ⟨ζ₁, hζ₁⟩ : ∃ t, t = star (Z (ℓ.1, z)) := ⟨_, rfl⟩
  obtain ⟨ζ₂, hζ₂⟩ : ∃ t, t = Z (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ t, t = quat (ρ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) := ⟨_, rfl⟩
  rw [← hζ₁, ← hζ₂, ← hb]
  have t1 : star (star a * A L) * (star a * A L) = 1 :=
    star_mul_of_unit (by rw [norm_mul, Quaternion.norm_star, a1, A1, one_mul])
  calc star a * ζ₁ * quat (axisHol U z ℓ.2 L) * (ζ₂ * b)
      = star a * ζ₁ * (a * star a) * quat (axisHol U z ℓ.2 L) * ζ₂ * b := by
        rw [aa, mul_one]
        simp only [mul_assoc]
    _ = star a * ζ₁ * a * (star a * quat (axisHol U z ℓ.2 L)) * ζ₂ * b := by simp only [mul_assoc]
    _ = star a * ζ₁ * a * (X * (star a * A L)) * ζ₂ * b := by rw [k1]
    _ = star a * ζ₁ * a * X * (star a * A L * ζ₂) * 1 * b := by
        rw [mul_one]
        simp only [mul_assoc]
    _ = star a * ζ₁ * a * X * (star a * A L * ζ₂) * (star (star a * A L) * (star a * A L)) * b := by
        rw [t1]
    _ = star a * ζ₁ * a * X * (star a * A L * ζ₂ * star (star a * A L)) * (star a * A L * b) := by
        simp only [mul_assoc]

/-- The turn as a linear map. -/
theorem turnBy_add (q x y : ℍ) : turnBy q (x + y) = turnBy q x + turnBy q y := by
  unfold turnBy
  rw [mul_add, add_mul]

theorem turnBy_smul (q : ℍ) (t : ℝ) (x : ℍ) : turnBy q (t • x) = t • turnBy q x := by
  unfold turnBy
  rw [mul_smul_comm, smul_mul_assoc]

theorem turnBy_zero (q : ℍ) : turnBy q 0 = 0 := by
  unfold turnBy
  rw [mul_zero, zero_mul]

/-- The four points of a parallelogram stay one under a turn. -/
theorem cross_turnBy (q : ℍ) (x : Fin 4 → ℍ) :
    (cross fun k ↦ turnBy q (x k)) = turnBy q (cross x) := by
  unfold cross turnBy
  simp only [mul_add, add_mul, mul_sub, sub_mul]

/-- **THE EXPONENTS OF A FRAMED LINE ARE LINEAR** in those of the links and of the frames. -/
def lineMap (L : ℕ) (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (z : Site4D Nf) :
    (Link4D Nf → ℍ) × (Site4D Nc × Site4D Nf → ℍ) →ₗ[ℝ] (ℕ → ℍ) where
  toFun q := lineExp L P ρ ℓ q.1 q.2 z
  map_add' q q' := by
    funext m
    rw [Pi.add_apply]
    unfold lineExp between
    split_ifs
    · rw [← turnBy_add]
      congr 1
      change -(q.2 (ℓ.1, z) + q'.2 (ℓ.1, z)) = _
      rw [neg_add]
    · exact turnBy_add _ _ _
    · exact turnBy_add _ _ _
  map_smul' t q := by
    funext m
    rw [Pi.smul_apply]
    unfold lineExp between
    split_ifs
    · rw [RingHom.id_apply, ← turnBy_smul]
      congr 1
      change -(t • q.2 (ℓ.1, z)) = _
      rw [smul_neg]
    · exact turnBy_smul _ _ _
    · exact turnBy_smul _ _ _

/-- The wide and the thin combination of the exponents of framed lines. -/
theorem lineExp_wide_thin (L : ℕ) (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (l : ℝ) (w : Fin 4 → Link4D Nf → ℍ) (ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ)
    (z : Site4D Nf) :
    (wide l fun k ↦ lineExp L P ρ ℓ (w k) (ζ k) z) = lineExp L P ρ ℓ (wide l w) (wide l ζ) z ∧
      (thin l fun k ↦ lineExp L P ρ ℓ (w k) (ζ k) z) =
        lineExp L P ρ ℓ (thin l w) (thin l ζ) z :=
  ⟨wide_map (lineMap L P ρ ℓ z) l fun k ↦ (w k, ζ k),
    thin_map (lineMap L P ρ ℓ z) l fun k ↦ (w k, ζ k)⟩

/-- The exponents of a framed line at the four points of parallelograms. -/
theorem lineExp_cross (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) {w : Fin 4 → Link4D Nf → ℍ} {ζ : Fin 4 → Site4D Nc × Site4D Nf → ℍ}
    (z : Site4D Nf) (pw : ∀ i < L, (cross fun k ↦ w k (along z ℓ.2 i, ℓ.2)) = 0)
    (pz : (cross fun k ↦ ζ k (ℓ.1, z)) = 0)
    (pz' : (cross fun k ↦ ζ k (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) = 0) :
    (cross fun k ↦ lineExp L P ρ ℓ (w k) (ζ k) z) = 0 := by
  funext m
  change (cross fun k ↦ lineExp L P ρ ℓ (w k) (ζ k) z m) = 0
  unfold lineExp between
  split_ifs with h1 h2
  · rw [cross_turnBy _ fun k ↦ -ζ k (ℓ.1, z)]
    have h3 : (cross fun k ↦ -ζ k (ℓ.1, z)) = -cross fun k ↦ ζ k (ℓ.1, z) := by
      unfold cross
      beta_reduce
      abel
    rw [h3, pz, neg_zero, turnBy_zero]
  · rw [cross_turnBy _ fun k ↦ w k (along z ℓ.2 (m - 1), ℓ.2), pw (m - 1) (by omega), turnBy_zero]
  · rw [cross_turnBy _ fun k ↦ ζ k (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L), pz', turnBy_zero]

/-- The lengths of the exponents of a framed line. -/
theorem sum_norm_lineExp (L : ℕ) (P : Link4D Nf → SU2Group)
    (ρ : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (w : Link4D Nf → ℍ)
    (ζ : Site4D Nc × Site4D Nf → ℍ) (z : Site4D Nf) :
    ∑ m ∈ range (L + 2), ‖lineExp L P ρ ℓ w ζ z m‖ = ‖ζ (ℓ.1, z)‖ +
      ∑ i ∈ range L, ‖w (along z ℓ.2 i, ℓ.2)‖ +
        ‖ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ := by
  unfold lineExp
  rw [sum_between (fun x ↦ ‖x‖), norm_turnBy (by rw [Quaternion.norm_star, norm_quat]), norm_neg,
    norm_turnBy (norm_lineTurn P ρ ℓ z L)]
  refine congrArg (fun t ↦ ‖ζ (ℓ.1, z)‖ + t + ‖ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖) ?_
  exact sum_congr rfl fun i _ ↦ norm_turnBy (norm_lineTurn P ρ ℓ z i) _

end Line

/-! ## Section 4. The noise of one coarse link over the four points of a parallelogram -/

section Step

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L : ℕ} {c b l σ : ℝ}
  {P : Link4D Nf → SU2Group} {ρ : Site4D Nc × Site4D Nf → SU2Group} {ℓ : Link4D Nc}

/-- **THE FLAT DIFFERENCE OF A FRAMED LINE**: its links and the frame at its last site, less the
    frame at its first one. -/
def flatLine (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc)
    (z : Site4D Nf) : ℍ :=
  -ζ (ℓ.1, z) + ∑ i ∈ range L, w (along z ℓ.2 i, ℓ.2) +
    ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)

/-- **THE FLAT MEAN OF A COARSE LINK.** -/
def flatMean (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc) : ℍ :=
  ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ z • flatLine L w ζ ℓ z

/-- The length of the exponents along one framed line. -/
def lineLen (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc)
    (z : Site4D Nf) : ℝ :=
  ‖ζ (ℓ.1, z)‖ + ∑ i ∈ range L, ‖w (along z ℓ.2 i, ℓ.2)‖ +
    ‖ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖

/-- **THE SIZE OF A FLUCTUATION AT A COARSE LINK**: the mean of the squares of the lengths of its
    lines. -/
def lineSize (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ) (ℓ : Link4D Nc) : ℝ :=
  ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ z * lineLen L w ζ ℓ z ^ 2

/-- The distance of a reference from the unit along one framed line. -/
def lineDev (L : ℕ) (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (z : Site4D Nf) : ℝ :=
  lineLen L (fun e ↦ quat (P e) - 1) (fun p ↦ quat (ρ p) - 1) ℓ z

omit [∀ μ, NeZero (Nf μ)] in
theorem lineLen_nonneg (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ)
    (ℓ : Link4D Nc) (z : Site4D Nf) : 0 ≤ lineLen L w ζ ℓ z :=
  add_nonneg (add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)

theorem lineSize_nonneg (L : ℕ) (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ)
    (ℓ : Link4D Nc) : 0 ≤ lineSize L w ζ ℓ :=
  sum_nonneg fun z _ ↦ mul_nonneg (blockWeight_nonneg L ℓ z) (sq_nonneg _)

/-- A product of two unit quaternions near one. -/
theorem norm_mul_sub_one_le {a b' : ℍ} (ha : ‖a‖ = 1) : ‖a * b' - 1‖ ≤ ‖a - 1‖ + ‖b' - 1‖ := by
  have h1 : a * b' - 1 = a * (b' - 1) + (a - 1) := by
    rw [mul_sub, mul_one]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ha, one_mul, add_comm]

/-- The star of a quaternion is as near one. -/
theorem norm_star_sub_one (a : ℍ) : ‖star a - 1‖ = ‖a - 1‖ := by
  have h1 : star a - 1 = star (a - 1) := by rw [star_sub, star_one]
  rw [h1, Quaternion.norm_star]

omit [∀ μ, NeZero (Nf μ)] in
/-- The line of a reference is as near one as the sum of its links. -/
theorem norm_axisHol_sub_one_le (P : Link4D Nf → SU2Group) (z : Site4D Nf) (ν : Fin 4) (n : ℕ) :
    ‖quat (axisHol P z ν n) - 1‖ ≤ ∑ i ∈ range n, ‖quat (P (along z ν i, ν)) - 1‖ := by
  induction n with
  | zero =>
    rw [axisHol_zero, quat_one, sub_self, norm_zero, sum_range_zero]
  | succ n ih =>
    rw [axisHol_succ, quat_mul, sum_range_succ]
    exact (norm_mul_sub_one_le (norm_quat _)).trans (add_le_add ih le_rfl)

omit [∀ μ, NeZero (Nf μ)] in
/-- The values of the reference along a line. -/
theorem reference_near (P : Link4D Nf → SU2Group) (ρ : Site4D Nc × Site4D Nf → SU2Group)
    (ℓ : Link4D Nc) (z : Site4D Nf) : (∀ i ≤ L, ‖lineTurn P ρ ℓ z i - 1‖ ≤ lineDev L P ρ ℓ z) ∧
      ‖star (quat (ρ (ℓ.1, z))) - 1‖ ≤ lineDev L P ρ ℓ z ∧
        ‖quat (framedLine L P ρ ℓ z) - 1‖ ≤ lineDev L P ρ ℓ z := by
  have a1 : ‖star (quat (ρ (ℓ.1, z)))‖ = 1 := by rw [Quaternion.norm_star, norm_quat]
  have a2 := norm_star_sub_one (quat (ρ (ℓ.1, z)))
  have a3 : ∀ i ≤ L, ‖lineTurn P ρ ℓ z i - 1‖ ≤ ‖quat (ρ (ℓ.1, z)) - 1‖ +
      ∑ i ∈ range L, ‖quat (P (along z ℓ.2 i, ℓ.2)) - 1‖ := fun i hi ↦ by
    have b1 := norm_mul_sub_one_le (b' := quat (axisHol P z ℓ.2 i)) a1
    rw [a2] at b1
    refine b1.trans (add_le_add le_rfl ((norm_axisHol_sub_one_le P z ℓ.2 i).trans ?_))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ ↦ norm_nonneg _
  have a4 := norm_nonneg (quat (ρ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) - 1)
  have a5 : 0 ≤ ∑ i ∈ range L, ‖quat (P (along z ℓ.2 i, ℓ.2)) - 1‖ :=
    sum_nonneg fun _ _ ↦ norm_nonneg _
  unfold lineDev lineLen
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · linarith only [a3 i hi, a4]
  · linarith only [a2, a4, a5]
  · have b1 : quat (framedLine L P ρ ℓ z) =
        lineTurn P ρ ℓ z L * quat (ρ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) := by
      unfold framedLine lineTurn
      rw [quat_mul, quat_mul, quat_inv_star]
    rw [b1]
    have b2 := norm_mul_sub_one_le (b' := quat (ρ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)))
      (norm_lineTurn P ρ ℓ z L)
    linarith only [b2, a3 L le_rfl]

/-- A turned quaternion beside a value near one. -/
theorem norm_turnBy_mul_sub_le {q g : ℍ} (hq : ‖q‖ = 1) (x : ℍ) {D : ℝ} (h1 : ‖q - 1‖ ≤ D)
    (h2 : ‖g - 1‖ ≤ D) : ‖turnBy q x * g - x‖ ≤ 3 * (D * ‖x‖) := by
  have e1 : turnBy q x * g - x = turnBy q x * (g - 1) + (q * x * star q - x) := by
    unfold turnBy
    rw [mul_sub, mul_one]
    abel
  have e2 : q * x * star q - x = ((q - 1) * x - x * (q - 1)) * star q := by
    have b1 : x * q * star q = x := by rw [mul_assoc, mul_star_of_unit hq, mul_one]
    calc q * x * star q - x = q * x * star q - x * q * star q := by rw [b1]
      _ = ((q - 1) * x - x * (q - 1)) * star q := by noncomm_ring
  have e3 : ‖q * x * star q - x‖ ≤ 2 * (‖q - 1‖ * ‖x‖) := by
    rw [e2, norm_mul, Quaternion.norm_star, hq, mul_one]
    have b1 := norm_sub_le ((q - 1) * x) (x * (q - 1))
    rw [norm_mul, norm_mul] at b1
    linarith only [b1]
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_turnBy hq]
  have a1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
  linarith only [e3, a1, a2]

omit [∀ μ, NeZero (Nf μ)] in
/-- **THE LINEAR PART OF A FRAMED LINE IS NEAR ITS FLAT DIFFERENCE**, up to the distance of the
    reference from the unit along the line. -/
theorem norm_lineExp_sum_sub_le (w : Link4D Nf → ℍ) (ζ : Site4D Nc × Site4D Nf → ℍ)
    (z : Site4D Nf) : ‖(∑ m ∈ range (L + 2), lineExp L P ρ ℓ w ζ z m) *
      quat (framedLine L P ρ ℓ z) - flatLine L w ζ ℓ z‖ ≤
        3 * (lineDev L P ρ ℓ z * lineLen L w ζ ℓ z) := by
  obtain ⟨r1, r2, r3⟩ := reference_near (L := L) P ρ ℓ z
  obtain ⟨g, hg⟩ : ∃ g, g = quat (framedLine L P ρ ℓ z) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = lineDev L P ρ ℓ z := ⟨_, rfl⟩
  rw [← hg] at r3 ⊢
  rw [← hD] at r1 r2 r3 ⊢
  unfold lineExp flatLine lineLen
  rw [sum_between fun x ↦ x]
  have u1 : ‖star (quat (ρ (ℓ.1, z)))‖ = 1 := by rw [Quaternion.norm_star, norm_quat]
  have a1 := norm_turnBy_mul_sub_le (g := g) u1 (-ζ (ℓ.1, z)) r2 r3
  have a2 : ∀ i ∈ range L, ‖turnBy (lineTurn P ρ ℓ z i) (w (along z ℓ.2 i, ℓ.2)) * g -
      w (along z ℓ.2 i, ℓ.2)‖ ≤ 3 * (D * ‖w (along z ℓ.2 i, ℓ.2)‖) := fun i hi ↦
    norm_turnBy_mul_sub_le (norm_lineTurn P ρ ℓ z i) _ (r1 i (mem_range.mp hi).le) r3
  have a3 := norm_turnBy_mul_sub_le (g := g) (norm_lineTurn P ρ ℓ z L)
    (ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) (r1 L le_rfl) r3
  have a4 := norm_sum_le_of_le _ a2
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at a4
  rw [norm_neg] at a1
  obtain ⟨A, hA⟩ : ∃ A, A = turnBy (star (quat (ρ (ℓ.1, z)))) (-ζ (ℓ.1, z)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i ∈ range L, turnBy (lineTurn P ρ ℓ z i) (w (along z ℓ.2 i, ℓ.2)) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = turnBy (lineTurn P ρ ℓ z L)
      (ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) := ⟨_, rfl⟩
  rw [← hA] at a1 ⊢
  rw [← hB] at a4 ⊢
  rw [← hC] at a3 ⊢
  have e1 : (A + B + C) * g - (-ζ (ℓ.1, z) + ∑ i ∈ range L, w (along z ℓ.2 i, ℓ.2) +
      ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) = (A * g - -ζ (ℓ.1, z)) +
        (B * g - ∑ i ∈ range L, w (along z ℓ.2 i, ℓ.2)) +
          (C * g - ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) := by
    rw [add_mul, add_mul]
    abel
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [a1, a3, a4]

variable [∀ μ, NeZero (Nc μ)]

/-- **THE NOISE OF A COARSE LINK OVER THE FOUR POINTS OF A PARALLELOGRAM.** The links and the frames
    along the lines of a coarse link run over four points round a reference that is near the unit
    along these lines. Then the alternating sum of the noise of the value of the link is at least
    `3 / 32` times the square of the flat mean of the wide combination, up to `3 σ` times its size,
    the size of the thin combination and the third power of the exponents. -/
theorem link_noise_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hc : 0 ≤ c) (hl : l ≠ 0)
    (b0 : 0 ≤ b) (small : (c + 2) * (((L : ℝ) + 2) * b) ≤ 1 / 4) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1 / 8)
    {U : Fin 4 → Link4D Nf → SU2Group} {r : Fin 4 → Site4D Nc × Site4D Nf → SU2Group}
    {w W : Fin 4 → Link4D Nf → ℍ} {ζ Z : Fin 4 → Site4D Nc × Site4D Nf → ℍ}
    (hU : ∀ k e, quat (U k e) = W k e * quat (P e))
    (hr : ∀ k p, quat (r k p) = Z k p * quat (ρ p))
    (hW : ∀ k, ∀ z ∈ starts (blockWeight L) ℓ, ∀ i < L,
      Letter c (w k (along z ℓ.2 i, ℓ.2)) (W k (along z ℓ.2 i, ℓ.2)))
    (hZ : ∀ k, ∀ z ∈ starts (blockWeight L) ℓ, Letter c (ζ k (ℓ.1, z)) (Z k (ℓ.1, z)))
    (hZ' : ∀ k, ∀ z ∈ starts (blockWeight L) ℓ,
      Letter c (ζ k (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))
        (Z k (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)))
    (pw : ∀ z ∈ starts (blockWeight L) ℓ, ∀ i < L, (cross fun k ↦ w k (along z ℓ.2 i, ℓ.2)) = 0)
    (pz : ∀ z ∈ starts (blockWeight L) ℓ, (cross fun k ↦ ζ k (ℓ.1, z)) = 0)
    (pz' : ∀ z ∈ starts (blockWeight L) ℓ,
      (cross fun k ↦ ζ k (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) = 0)
    (bw : ∀ k, ∀ z ∈ starts (blockWeight L) ℓ, ∀ i < L, ‖w k (along z ℓ.2 i, ℓ.2)‖ ≤ b)
    (bz : ∀ k, ∀ z ∈ starts (blockWeight L) ℓ, ‖ζ k (ℓ.1, z)‖ ≤ b)
    (bz' : ∀ k, ∀ z ∈ starts (blockWeight L) ℓ,
      ‖ζ k (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)‖ ≤ b)
    (hdev : ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ z * lineDev L P ρ ℓ z ^ 2 ≤ σ ^ 2)
    {v : ℍ} (hv : ‖v‖ = 1) (hv1 : ‖v - 1‖ ≤ σ) :
    3 / 32 * ‖flatMean L (wide l w) (wide l ζ) ℓ‖ ^ 2 -
        (3 * σ * lineSize L (wide l w) (wide l ζ) ℓ + lineSize L (thin l w) (thin l ζ) ℓ +
          56 * ((c + 2) ^ 3 * (((L : ℝ) + 2) * b) ^ 3)) ≤
      cross fun k ↦ noise (stepMean L (blockWeight L) (U k) (r k) ℓ) v := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Site4D Nf), s = starts (blockWeight L) ℓ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Site4D Nf → ℝ, a = blockWeight L ℓ := ⟨_, rfl⟩
  have a0 : ∀ z ∈ s, 0 ≤ a z := fun z _ ↦ by
    rw [ha]
    exact blockWeight_nonneg L ℓ z
  have a1 : ∑ z ∈ s, a z = 1 := by
    rw [hs, ha]
    exact sum_starts_weight hL hNf ℓ
  obtain ⟨g, hg⟩ : ∃ g : Site4D Nf → ℍ, ∀ z, g z = quat (framedLine L P ρ ℓ z) := ⟨_, fun _ ↦ rfl⟩
  have g1 : ∀ z ∈ s, ‖g z‖ = 1 := fun z _ ↦ by
    rw [hg]
    exact norm_quat _
  obtain ⟨B, hB⟩ : ∃ B, B = ((L : ℝ) + 2) * b := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by
    rw [hB]
    positivity
  rw [← hB] at small ⊢
  simp only [← hs] at hW hZ hZ' pw pz pz' bw bz bz' hdev
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → Site4D Nf → ℕ → ℍ, ∀ k z, x k z =
      lineExp L P ρ ℓ (w k) (ζ k) z := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → Site4D Nf → ℕ → ℍ, ∀ k z, u k z =
      lineLet L P ρ ℓ (W k) (Z k) z := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ z ∈ s, a z • g z := ⟨_, rfl⟩
  -- the mean of the reference
  have dev : ∑ z ∈ s, a z * lineDev L P ρ ℓ z ≤ σ := by
    refine le_of_sq_le_sq ((sq_mean_le a0 a1 fun z ↦ lineDev L P ρ ℓ z).trans ?_) σ0
    rw [ha]
    exact hdev
  have m1 : ‖m - 1‖ ≤ σ := by
    have b1 : m - 1 = ∑ z ∈ s, a z • (g z - 1) := by
      simp only [smul_sub, sum_sub_distrib]
      rw [← sum_smul, a1, one_smul, hm]
    rw [b1]
    refine (norm_sum_le_of_le s fun z hz ↦ ?_).trans dev
    rw [norm_smul, Real.norm_of_nonneg (a0 z hz), hg]
    exact mul_le_mul_of_nonneg_left (reference_near P ρ ℓ z).2.2 (a0 z hz)
  have m2 : ‖m‖ ≤ 1 := by
    rw [hm]
    refine (norm_sum_le_of_le s fun z hz ↦ ?_).trans (le_of_eq a1)
    rw [norm_smul, Real.norm_of_nonneg (a0 z hz), g1 z hz, mul_one]
  have m3 : 1 - σ ≤ ‖m‖ := by
    have b1 := norm_sub_norm_le (1 : ℍ) m
    rw [norm_one, norm_sub_rev] at b1
    linarith only [b1, m1]
  have m4 : 1 / 2 ≤ ‖m‖ := by linarith only [m3, σ1]
  have m0 : 0 < ‖m‖ := by linarith only [m4]
  obtain ⟨e, he⟩ : ∃ e, e = ‖m‖⁻¹ • m := ⟨_, rfl⟩
  have e1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg m0.le, inv_mul_cancel₀ m0.ne']
  have e2 : ‖e - 1‖ ≤ 2 * σ := by
    have b1 : ‖e - m‖ ≤ σ := by
      have b2 : e - m = (‖m‖⁻¹ - 1) • m := by rw [he, sub_smul, one_smul]
      have b3 : 0 ≤ ‖m‖⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ m0).mpr m2)
      rw [b2, norm_smul, Real.norm_of_nonneg b3, sub_mul, one_mul, inv_mul_cancel₀ m0.ne']
      linarith only [m3]
    have b4 := norm_sub_le_norm_sub_add_norm_sub e m 1
    linarith only [b1, b4, m1]
  have e3 : ‖e - v‖ ≤ 3 * σ := by
    have b1 := norm_sub_le_norm_sub_add_norm_sub e 1 v
    rw [norm_sub_rev 1 v] at b1
    linarith only [b1, e2, hv1]
  -- the word theorem
  have len : ∀ k, ∀ z ∈ s, ∑ q ∈ range (L + 2), ‖x k z q‖ ≤ B := fun k z hz ↦ by
    rw [hx, sum_norm_lineExp, hB]
    have b1 := sum_le_sum fun i hi ↦ bw k z hz i (mem_range.mp hi)
    rw [sum_const, card_range, nsmul_eq_mul] at b1
    linarith only [b1, bz k z hz, bz' k z hz]
  have main := cross_noise_ge (n := L + 2) (S := B) (s := s) (a := a) (g := g) (v := v) (x := x)
    (u := u) hc hl B0 small a0 a1 g1 hv
    (fun k z hz q hq ↦ by
      rw [hx, hu]
      exact letter_lineLet P ρ ℓ z (hW k z hz) (hZ k z hz) (hZ' k z hz) q hq)
    (fun z hz ↦ by
      simp only [hx]
      exact lineExp_cross P ρ ℓ z (pw z hz) (pz z hz) (pz' z hz))
    len hm m4
  rw [← he] at main
  have means : ∀ k, ∑ z ∈ s, a z • (wordOf (u k z) (L + 2) * g z) =
      stepMean L (blockWeight L) (U k) (r k) ℓ := fun k ↦ by
    unfold stepMean
    rw [hs, ha]
    have b1 : ∑ z, blockWeight L ℓ z • quat (framedLine L (U k) (r k) ℓ z) =
        ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ z •
          quat (framedLine L (U k) (r k) ℓ z) := by
      refine (sum_subset (subset_univ _) fun z _ hz ↦ ?_).symm
      rw [mem_starts, not_not] at hz
      rw [hz, zero_smul]
    rw [b1]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [hu, hg, framedLine_eq_word (hU k) (hr k)]
  simp only [means] at main
  refine le_trans ?_ main
  -- the sizes and the linear parts
  have xw : wide l x = fun z ↦ lineExp L P ρ ℓ (wide l w) (wide l ζ) z := by
    funext z
    rw [← (lineExp_wide_thin L P ρ ℓ l w ζ z).1]
    change (wide l fun k ↦ x k z) = _
    simp only [hx]
  have xt : thin l x = fun z ↦ lineExp L P ρ ℓ (thin l w) (thin l ζ) z := by
    funext z
    rw [← (lineExp_wide_thin L P ρ ℓ l w ζ z).2]
    change (thin l fun k ↦ x k z) = _
    simp only [hx]
  have sz : ∀ (w' : Link4D Nf → ℍ) (ζ' : Site4D Nc × Site4D Nf → ℍ),
      meanSq s a (L + 2) (fun z ↦ lineExp L P ρ ℓ w' ζ' z) = lineSize L w' ζ' ℓ := fun w' ζ' ↦ by
    unfold meanSq lineSize
    rw [hs, ha]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_norm_lineExp]
    rfl
  rw [xw, xt, sz, sz]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = linMean s a g (L + 2) fun z ↦
      lineExp L P ρ ℓ (wide l w) (wide l ζ) z := ⟨_, rfl⟩
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = linMean s a g (L + 2) fun z ↦
      lineExp L P ρ ℓ (thin l w) (thin l ζ) z := ⟨_, rfl⟩
  rw [← hΛ, ← hΛ']
  obtain ⟨F, hF⟩ : ∃ F, F = flatMean L (wide l w) (wide l ζ) ℓ := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = lineSize L (wide l w) (wide l ζ) ℓ := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = lineSize L (thin l w) (thin l ζ) ℓ := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by
    rw [hQ]
    exact lineSize_nonneg L _ _ ℓ
  have Q0' : 0 ≤ Q' := by
    rw [hQ']
    exact lineSize_nonneg L _ _ ℓ
  rw [← hQ, ← hQ']
  -- the linear part of the wide combination is near the flat mean
  have n1 : ‖Λ - F‖ ^ 2 ≤ 9 * σ ^ 2 * Q := by
    have b1 : ‖Λ - F‖ ≤ 3 * ∑ z ∈ s, a z *
        (lineDev L P ρ ℓ z * lineLen L (wide l w) (wide l ζ) ℓ z) := by
      have b2 : Λ - F = ∑ z ∈ s, a z • ((∑ q ∈ range (L + 2),
          lineExp L P ρ ℓ (wide l w) (wide l ζ) z q) * g z -
            flatLine L (wide l w) (wide l ζ) ℓ z) := by
        simp only [smul_sub, sum_sub_distrib]
        rw [hΛ, hF, ha, hs]
        rfl
      rw [b2, mul_sum]
      refine norm_sum_le_of_le s fun z hz ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (a0 z hz), hg]
      have b3 := mul_le_mul_of_nonneg_left (norm_lineExp_sum_sub_le (L := L) (P := P) (ρ := ρ)
        (ℓ := ℓ) (wide l w) (wide l ζ) z) (a0 z hz)
      linarith only [b3]
    have b4 := sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun z ↦ a z * (lineDev L P ρ ℓ z * lineLen L (wide l w) (wide l ζ) ℓ z))
      (f := fun z ↦ a z * lineDev L P ρ ℓ z ^ 2)
      (g := fun z ↦ a z * lineLen L (wide l w) (wide l ζ) ℓ z ^ 2)
      (fun z hz ↦ mul_nonneg (a0 z hz) (sq_nonneg _))
      (fun z hz ↦ mul_nonneg (a0 z hz) (sq_nonneg _)) fun z _ ↦ le_of_eq (by ring)
    have b5 : ∑ z ∈ s, a z * lineLen L (wide l w) (wide l ζ) ℓ z ^ 2 = Q := by
      rw [hQ, hs, ha]
      rfl
    have b6 : ∑ z ∈ s, a z * lineDev L P ρ ℓ z ^ 2 ≤ σ ^ 2 := by
      rw [ha]
      exact hdev
    rw [b5] at b4
    have b7 := mul_le_mul_of_nonneg_right b6 Q0
    have b8 := pow_le_pow_left₀ (norm_nonneg _) b1 2
    linarith only [b4, b7, b8]
  have n2 : ‖Λ'‖ ^ 2 ≤ Q' := by
    have b1 := norm_linMean_le (n := L + 2) a0 g1 fun z ↦ lineExp L P ρ ℓ (thin l w) (thin l ζ) z
    rw [← hΛ'] at b1
    have b2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
    refine b2.trans ((sq_mean_le a0 a1 _).trans (le_of_eq ?_))
    rw [hQ', ← sz]
    rfl
  -- the flat mean is imaginary
  have n3 : F.re = 0 := by
    have b0 : ∀ p : Fin 4 → ℍ, (∀ k, (p k).re = 0) → (wide l p).re = 0 := fun p hp ↦ by
      unfold wide
      rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, Quaternion.re_sub,
        Quaternion.re_sub, hp, hp, hp, sub_zero, smul_zero, smul_zero, add_zero]
    refine Quaternion.star_eq_neg.mp ?_
    rw [hF]
    unfold flatMean
    rw [star_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun z hz ↦ ?_
    rw [← hs] at hz
    rw [Quaternion.star_smul, ← smul_neg]
    congr 1
    unfold flatLine
    have b1 : star (wide l ζ (ℓ.1, z)) = -wide l ζ (ℓ.1, z) :=
      Quaternion.star_eq_neg.mpr (b0 _ fun k ↦ (hZ k z hz).re)
    have b2 : star (wide l ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) =
        -wide l ζ (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) :=
      Quaternion.star_eq_neg.mpr (b0 _ fun k ↦ (hZ' k z hz).re)
    have b3 : ∑ i ∈ range L, star (wide l w (along z ℓ.2 i, ℓ.2)) =
        -∑ i ∈ range L, wide l w (along z ℓ.2 i, ℓ.2) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi ↦
        Quaternion.star_eq_neg.mpr (b0 _ fun k ↦ (hW k z hz i (mem_range.mp hi)).re)
    rw [star_add, star_add, star_neg, star_sum, b1, b2, b3]
    abel
  have n4 : 15 / 16 * ‖F‖ ^ 2 ≤ sideForm e F F := by
    rw [sideForm_self]
    have b1 : ⟪e, F⟫ = ⟪e - 1, F⟫ := by
      have b2 : ⟪(1 : ℍ), F⟫ = 0 := by
        rw [Quaternion.inner_def, one_mul, Quaternion.re_star, n3]
      rw [inner_sub_left, b2, sub_zero]
    have b3 : |⟪e, F⟫| ≤ 1 / 4 * ‖F‖ := by
      rw [b1]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg F))
      linarith only [e2, σ1]
    have b4 := pow_le_pow_left₀ (abs_nonneg _) b3 2
    rw [sq_abs] at b4
    linarith only [b4]
  have n5 : sideForm e F F ≤ 2 * sideForm e Λ Λ + 2 * ‖Λ - F‖ ^ 2 := by
    have b1 := sideForm_self_nonneg e1.le (Λ + (Λ - F))
    have b2 := sideForm_self_le e (Λ - F)
    have b3 : sideForm e F F + sideForm e (Λ + (Λ - F)) (Λ + (Λ - F)) =
        2 * sideForm e Λ Λ + 2 * sideForm e (Λ - F) (Λ - F) := by
      have b4 : F = Λ - (Λ - F) := by rw [sub_sub_cancel]
      have b5 : sideForm e F F = sideForm e (Λ - (Λ - F)) (Λ - (Λ - F)) := by rw [← b4]
      rw [b5]
      generalize Λ - F = Δ
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      ring
    linarith only [b1, b2, b3]
  have n6 := sideForm_self_le e Λ'
  have n7 := sideForm_self_nonneg e1.le Λ
  have n8 : sideForm e Λ Λ / 4 - Q' / 2 ≤ (sideForm e Λ Λ - sideForm e Λ' Λ') / (4 * ‖m‖) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * ‖m‖)]
    have b1 := mul_le_mul_of_nonneg_left m2 n7
    have b2 := mul_le_mul_of_nonneg_left m4 Q0'
    linarith only [b1, b2, n6, n2]
  have n9 : 1 / 2 * ‖e - v‖ * (Q + Q') ≤ 3 / 2 * σ * (Q + Q') :=
    mul_le_mul_of_nonneg_right (by linarith only [e3]) (add_nonneg Q0 Q0')
  have n10 := mul_le_mul_of_nonneg_right σ1 (mul_nonneg σ0 Q0)
  have n11 := mul_le_mul_of_nonneg_right σ1 Q0'
  have n12 := mul_nonneg σ0 Q0
  have n13 := sq_nonneg ‖F‖
  linarith only [n1, n4, n5, n8, n9, n10, n11, n12, n13, Q0']

end Step

end

end Aperanton.TheNoiseOfACoarseLinkOverTheFourPointsOfAParallelogram4D
