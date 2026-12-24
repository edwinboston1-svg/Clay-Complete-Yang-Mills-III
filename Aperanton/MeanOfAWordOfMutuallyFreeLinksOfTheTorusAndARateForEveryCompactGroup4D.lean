/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourColouringOfTheLinksOfTheEvenTorusAndTheMeanOverOneLinkUnderASquareWeight4D
import Aperanton.MeanOfAWordOfMutuallyFreeLinksUnderTheLawOfTheSliceOneLinkAtATime4D
import Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

/-!
# The mean of a word of mutually free links of the torus, and a rate for every compact group

Namespace `Aperanton.MeanOfAWordOfMutuallyFreeLinksOfTheTorusAndARateForEveryCompactGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

`plaqW4`, `condLink4`, `integral_condLink4`, `condLink4_update_of_ne`, `MutuallyFree4`,
`starSet4` of the module of the four colours of the torus (the product of the weights of the
squares of the torus of four dimensions and the mean over one link); `wilsonBoltzmann4D`,
`linkHaar4D` of `Aperanton.LatticeGaugeModel4D`; `ContUnitaryRep`, `probHaar` of
`Aperanton.CompactHaarPeterWeyl`; the operator norm of matrices of Mathlib with
`norm_entry_le_opNorm`, `opNorm_one_le`, `opNorm_le_of_sum_normSq_le` of the module of the
operator norm as a level norm.

## What it holds

1. THE WORD OF MEANS, FOUR DIMENSIONS (`linkMean4`, `condLink4_trace_sandwich`, `wordProd4`,
   `meanProd4`, `integral_wordProd4_eq_integral_meanProd4`, `norm_integral_wordProd4_le`). Root
   1979 holds these on the slice. For different links of a mutually free set `T` of the torus,
   and `A`, the matrices between the links and `Φ` free of the links of `T`: the integral
   against the product of the weights of the squares of `tr (A word) Φ` is the integral of
   `tr (A word of means) Φ`.
2. THE OPERATOR NORM OF THE WORD OF MEANS (`opNorm_meanProd4_le`,
   `norm_integral_wordProd4_le_prod`). If the one-link mean at the link `e` has the operator
   norm at most `lam e` and `A` and the matrices between the links have the operator norm at
   most one, the integral of `tr (A word) Φ` is at most `d` times the product of the `lam e`
   over the links of the word times the integral of `‖Φ‖`, both against the weight. No shape
   of the mean is asked: the statement is for every group and every representation.
3. AN AVERAGE OF UNITARY MATRICES (`sum_normSq_rho_mul`, `norm_sum_conj_mul_le`,
   `sum_normSq_integral_le`, `avgMat`, `opNorm_avgMat_le`). For a continuous `h ≥ 0` on a
   compact group and a continuous unitary representation, the matrix of the integrals of the
   entries of `ρ` against `h` has the operator norm at most the integral of `h`.
4. THE RATE OF EVERY COMPACT GROUP (`tiltMat`, `opNorm_tiltMat_le`, `linkMean4_eq_tiltMat`,
   `opNorm_linkMean4_le`, `opNorm_linkMean4_wilson_le`). If the Haar integral of every entry of
   `ρ` is zero, the mean of `ρ` under a weight `σ ≥ m > 0` on the group has the operator norm
   at most `1 - m / ∫ σ`. So under a weight `w` of a square with `a ≤ w ≤ b`, `a > 0`, the
   one-link mean at the link `e` of the torus has the operator norm at most
   `1 - (a / b) ^ n`, `n` the number of the squares at `e`; under Wilson's weight `exp (β s)`
   with `|s| ≤ S` and `β ≥ 0` at most `1 - exp (-(2 β S)) ^ n`.
   `integral_rho_eq_zero_of_irreducible`: the Haar integral of every entry vanishes for a
   representation of dimension at least two with no invariant subspace.
5. TWO WORDS (`matFree4_meanProd4`, `integral_two_wordProd4_eq`,
   `norm_integral_two_wordProd4_le_prod`). For two words whose links are different links of
   `T`: the integral of the product of the two traces times `Φ` is the integral with both
   words replaced by their words of means, and it is at most `d²` times the product of the
   `lam e` over the links of the two words times the integral of `‖Φ‖`.
6. SIX SQUARES AT A LINK (`shiftSite4D_injective`, `card_starSet4_le_six`,
   `opNorm_linkMean4_wilson_le_six`). At most six squares of the torus hold a given link, so
   under Wilson's weight the one-link mean has the operator norm at most `1 - exp (-(12 β S))`.

## From which hypotheses

The four sides of the torus are even; the weight of a square is continuous and positive; the
matrix functions of a word are continuous, the matrices between the links do not see the links
of `T`; `Φ` is continuous and does not see the links of `T`. For 4: the Haar integral of every
entry of the representation is zero.

## The constants at the values their hypotheses force

For Wilson's weight of SU(2) with the trace of the fundamental representation (`S = 2`) at
`β = 1`: `1 - exp (-24)`, a number below one by `3.8 · 10⁻¹¹`. The rate is below one at every
coupling and for every compact group; it is not the rate of a given group (for SU(2) the
one-link mean is a ratio of two Bessel functions, root 1998).

## The domain of the theorems

Every compact group with a second countable Hausdorff topology and every continuous unitary
representation of it; every torus of four even sides.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator

namespace Aperanton.MeanOfAWordOfMutuallyFreeLinksOfTheTorusAndARateForEveryCompactGroup4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FourColouringOfTheLinksOfTheEvenTorusAndTheMeanOverOneLinkUnderASquareWeight4D
open Aperanton.WordOfMutuallyFreeLinks4D (trace_sandwich)
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
  (norm_entry_le_opNorm opNorm_one_le opNorm_le_of_sum_normSq_le)

noncomputable section

/-! ## Section 1. Matrix functions of the field -/

section Matrices

variable {G : Type*} [TopologicalSpace G] {N : Fin 4 → ℕ} {d : ℕ}

/-- A matrix of continuous functions of the field. -/
def MatCont4 (B : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, Continuous fun V : Link4D N → G ↦ B V i j

/-- A matrix function of the field that does not see the links of `T`. -/
def MatFree4 (T : Finset (Link4D N)) (B : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G), B (Function.update V e x) = B V

theorem matCont4_mul {A B : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont4 A)
    (hB : MatCont4 B) : MatCont4 fun V ↦ A V * B V := fun i j ↦ by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦ (hA i k).mul (hB k j)

theorem matCont4_trace {B : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hB : MatCont4 B) :
    Continuous fun V : Link4D N → G ↦ (B V).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum _ fun i _ ↦ hB i i

theorem matCont4_link {ρ : G → Matrix (Fin d) (Fin d) ℂ}
    (hρ : ∀ i j, Continuous fun g : G ↦ ρ g i j) (e : Link4D N) :
    MatCont4 fun V : Link4D N → G ↦ ρ (V e) := fun i j ↦ (hρ i j).comp (continuous_apply e)

theorem matCont4_one :
    MatCont4 fun _ : Link4D N → G ↦ (1 : Matrix (Fin d) (Fin d) ℂ) := fun _ _ ↦
  continuous_const

end Matrices

/-! ## Section 2. The operator norm of a trace and of a unitary matrix -/

section OpNorm

variable {d : ℕ}

/-- The trace of a matrix is at most the dimension times its operator norm in size. -/
theorem norm_trace_le_card_mul_opNorm (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.trace‖ ≤ d * ‖A‖ := by
  calc ‖A.trace‖ = ‖∑ i, A i i‖ := rfl
    _ ≤ ∑ i, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖A‖ := Finset.sum_le_sum fun i _ ↦ norm_entry_le_opNorm A i i
    _ = d * ‖A‖ := by simp

/-- A matrix with `U Uᴴ = 1` has the operator norm at most one. -/
theorem opNorm_le_one_of_mul_conjTranspose {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1) :
    ‖U‖ ≤ 1 := by
  have h : ‖Uᴴ‖ * ‖Uᴴ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_conjTranspose, hU]
    exact opNorm_one_le
  rw [Matrix.l2_opNorm_conjTranspose] at h
  nlinarith [norm_nonneg U]

/-- For two vectors and `t > 0`: the sum of the products of the conjugates of the one with the
other is at most half of `t` times the squared length of the one plus the squared length of the
other over `t`. -/
theorem norm_sum_conj_mul_le (a g : Fin d → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖∑ i, (starRingEnd ℂ) (a i) * g i‖ ≤
      (t * ∑ i, Complex.normSq (a i) + t⁻¹ * ∑ i, Complex.normSq (g i)) / 2 := by
  have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hterm : ∀ i, ‖(starRingEnd ℂ) (a i) * g i‖ ≤
      (t * Complex.normSq (a i) + t⁻¹ * Complex.normSq (g i)) / 2 := by
    intro i
    rw [norm_mul, RCLike.norm_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h1 : 0 ≤ (t * ‖a i‖ - ‖g i‖) ^ 2 * t⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr ht.le)
    have h2 : (t * ‖a i‖ - ‖g i‖) ^ 2 * t⁻¹ =
        t * ‖a i‖ ^ 2 * (t * t⁻¹) - 2 * (‖a i‖ * ‖g i‖) * (t * t⁻¹) + t⁻¹ * ‖g i‖ ^ 2 := by
      ring
    rw [h2, ht', mul_one, mul_one] at h1
    linarith
  calc ‖∑ i, (starRingEnd ℂ) (a i) * g i‖
      ≤ ∑ i, ‖(starRingEnd ℂ) (a i) * g i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (t * Complex.normSq (a i) + t⁻¹ * Complex.normSq (g i)) / 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (t * ∑ i, Complex.normSq (a i) + t⁻¹ * ∑ i, Complex.normSq (g i)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end OpNorm

/-! ## Section 3. A unitary representation keeps the length of a vector -/

section Unitary

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- The matrix of an element of the group in a unitary representation has the operator norm at
most one. -/
theorem opNorm_rho_le_one (R : ContUnitaryRep G d) (g : G) : ‖R.ρ g‖ ≤ 1 :=
  opNorm_le_one_of_mul_conjTranspose (R.ρ_unitary g)

/-- A unitary representation keeps the squared length of a vector. -/
theorem sum_normSq_rho_mul (R : ContUnitaryRep G d) (g : G) (v : Fin d → ℂ) :
    ∑ i, Complex.normSq (∑ j, R.ρ g i j * v j) = ∑ j, Complex.normSq (v j) := by
  have hU : ∀ j k, ∑ i, (starRingEnd ℂ) (R.ρ g i j) * R.ρ g i k = if j = k then 1 else 0 := by
    intro j k
    have h := congrFun (congrFun (R.ρ_conjTranspose_mul g) j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.conjTranspose_apply, Complex.star_def]
  have hC : (∑ i, ((Complex.normSq (∑ j, R.ρ g i j * v j) : ℝ) : ℂ)) =
      ∑ j, ((Complex.normSq (v j) : ℝ) : ℂ) := by
    calc (∑ i, ((Complex.normSq (∑ j, R.ρ g i j * v j) : ℝ) : ℂ))
        = ∑ i, ∑ j, ∑ k, ((starRingEnd ℂ) (R.ρ g i j) * (starRingEnd ℂ) (v j)) *
            (R.ρ g i k * v k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, map_mul]
      _ = ∑ j, ∑ k, ((starRingEnd ℂ) (v j) * v k) *
            ∑ i, (starRingEnd ℂ) (R.ρ g i j) * R.ρ g i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ j, ((Complex.normSq (v j) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
          rw [← Complex.mul_conj]
          exact mul_comm _ _
  exact_mod_cast hC

end Unitary

/-! ## Section 4. An average of unitary matrices, and the mean under a weight on the group -/

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- For vectors `g x` of one squared length `Wn` and a continuous `h ≥ 0`: the squared length of
the vector of the integrals of `g x` against `h` is at most the square of the integral of `h`
times `Wn`. -/
theorem sum_normSq_integral_le (g : G → Fin d → ℂ) (hg : ∀ i, Continuous fun x ↦ g x i)
    {h : G → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) {Wn : ℝ}
    (hW : ∀ x, ∑ i, Complex.normSq (g x i) = Wn) :
    ∑ i, Complex.normSq (∫ x, g x i * ((h x : ℝ) : ℂ) ∂(probHaar G)) ≤
      (∫ x, h x ∂(probHaar G)) ^ 2 * Wn := by
  have hhc : Continuous fun x : G ↦ ((h x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hc
  have hH0 : 0 ≤ ∫ x, h x ∂(probHaar G) := integral_nonneg h0
  obtain ⟨a, ha⟩ : ∃ a : Fin d → ℂ, ∀ i, a i = ∫ x, g x i * ((h x : ℝ) : ℂ) ∂(probHaar G) :=
    ⟨fun i ↦ ∫ x, g x i * ((h x : ℝ) : ℂ) ∂(probHaar G), fun _ ↦ rfl⟩
  simp only [← ha]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ i, Complex.normSq (a i) := ⟨_, rfl⟩
  rw [← hP]
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∫ x, h x ∂(probHaar G) := ⟨_, rfl⟩
  rw [← hH] at hH0 ⊢
  have hA : ((P : ℝ) : ℂ) =
      ∫ x, (∑ i, (starRingEnd ℂ) (a i) * g x i) * ((h x : ℝ) : ℂ) ∂(probHaar G) := by
    have hterm : ∀ i, Integrable
        (fun x : G ↦ (starRingEnd ℂ) (a i) * (g x i * ((h x : ℝ) : ℂ))) (probHaar G) := fun i ↦
      continuous_integrable_probHaar (continuous_const.mul ((hg i).mul hhc))
    calc ((P : ℝ) : ℂ) = ∑ i, (starRingEnd ℂ) (a i) * a i := by
          rw [hP, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.mul_conj]
          exact mul_comm _ _
      _ = ∑ i, ∫ x, (starRingEnd ℂ) (a i) * (g x i * ((h x : ℝ) : ℂ)) ∂(probHaar G) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, ← ha i]
      _ = ∫ x, ∑ i, (starRingEnd ℂ) (a i) * (g x i * ((h x : ℝ) : ℂ)) ∂(probHaar G) :=
          (integral_finsetSum _ fun i _ ↦ hterm i).symm
      _ = ∫ x, (∑ i, (starRingEnd ℂ) (a i) * g x i) * ((h x : ℝ) : ℂ) ∂(probHaar G) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ∑ i, (starRingEnd ℂ) (a i) * (g x i * ((h x : ℝ) : ℂ)) =
            (∑ i, (starRingEnd ℂ) (a i) * g x i) * ((h x : ℝ) : ℂ)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hB : P ≤ ∫ x, ‖∑ i, (starRingEnd ℂ) (a i) * g x i‖ * h x ∂(probHaar G) := by
    calc P = ‖((P : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hP0]
      _ = ‖∫ x, (∑ i, (starRingEnd ℂ) (a i) * g x i) * ((h x : ℝ) : ℂ) ∂(probHaar G)‖ := by
          rw [hA]
      _ ≤ ∫ x, ‖(∑ i, (starRingEnd ℂ) (a i) * g x i) * ((h x : ℝ) : ℂ)‖ ∂(probHaar G) :=
          norm_integral_le_integral_norm _
      _ = ∫ x, ‖∑ i, (starRingEnd ℂ) (a i) * g x i‖ * h x ∂(probHaar G) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ‖(∑ i, (starRingEnd ℂ) (a i) * g x i) * ((h x : ℝ) : ℂ)‖ =
            ‖∑ i, (starRingEnd ℂ) (a i) * g x i‖ * h x
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
  have hCt : ∀ t : ℝ, 0 < t → P ≤ (t * P + t⁻¹ * Wn) / 2 * H := by
    intro t ht
    have hpt : ∀ x, ‖∑ i, (starRingEnd ℂ) (a i) * g x i‖ * h x ≤
        (t * P + t⁻¹ * Wn) / 2 * h x := by
      intro x
      refine mul_le_mul_of_nonneg_right ?_ (h0 x)
      have h1 := norm_sum_conj_mul_le a (g x) ht
      rw [← hP, hW x] at h1
      exact h1
    calc P ≤ ∫ x, ‖∑ i, (starRingEnd ℂ) (a i) * g x i‖ * h x ∂(probHaar G) := hB
      _ ≤ ∫ x, (t * P + t⁻¹ * Wn) / 2 * h x ∂(probHaar G) :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (h0 x))
            (continuous_integrable_probHaar (continuous_const.mul hc))
            (Filter.Eventually.of_forall hpt)
      _ = (t * P + t⁻¹ * Wn) / 2 * H := by rw [integral_const_mul, hH]
  rcases hH0.eq_or_lt with hz | hpos
  · have h1 := hCt 1 one_pos
    rw [← hz, mul_zero] at h1
    have h2 : (0 : ℝ) ^ 2 * Wn = 0 := by norm_num
    rw [← hz, h2]
    exact h1
  · have h1 := hCt H⁻¹ (inv_pos.mpr hpos)
    rw [inv_inv] at h1
    have hHH : H⁻¹ * H = 1 := inv_mul_cancel₀ hpos.ne'
    have h2 : (H⁻¹ * P + H * Wn) / 2 * H = P / 2 * (H⁻¹ * H) + H ^ 2 * Wn / 2 := by ring
    rw [h2, hHH] at h1
    linarith

/-- The matrix of the integrals of the entries of `ρ` against a function on the group. -/
def avgMat (R : ContUnitaryRep G d) (h : G → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ ∫ x, R.ρ x i j * ((h x : ℝ) : ℂ) ∂(probHaar G)

/-- **An average of unitary matrices.** For a continuous `h ≥ 0`, the matrix of the integrals
of the entries of `ρ` against `h` has the operator norm at most the integral of `h`. -/
theorem opNorm_avgMat_le (R : ContUnitaryRep G d) {h : G → ℝ} (hc : Continuous h)
    (h0 : ∀ x, 0 ≤ h x) : ‖avgMat R h‖ ≤ ∫ x, h x ∂(probHaar G) := by
  refine opNorm_le_of_sum_normSq_le _ (integral_nonneg h0) fun v ↦ ?_
  have hhc : Continuous fun x : G ↦ ((h x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hc
  have hint : ∀ i j, Integrable (fun x : G ↦ R.ρ x i j * ((h x : ℝ) : ℂ)) (probHaar G) :=
    fun i j ↦ continuous_integrable_probHaar ((R.ρ_cont i j).mul hhc)
  have ha : ∀ i, ∑ j, avgMat R h i j * v j =
      ∫ x, (∑ j, R.ρ x i j * v j) * ((h x : ℝ) : ℂ) ∂(probHaar G) := by
    intro i
    calc ∑ j, avgMat R h i j * v j
        = ∑ j, ∫ x, R.ρ x i j * ((h x : ℝ) : ℂ) * v j ∂(probHaar G) :=
          Finset.sum_congr rfl fun j _ ↦ (integral_mul_const (v j) _).symm
      _ = ∫ x, ∑ j, R.ρ x i j * ((h x : ℝ) : ℂ) * v j ∂(probHaar G) :=
          (integral_finsetSum _ fun j _ ↦ (hint i j).mul_const (v j)).symm
      _ = ∫ x, (∑ j, R.ρ x i j * v j) * ((h x : ℝ) : ℂ) ∂(probHaar G) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ∑ j, R.ρ x i j * ((h x : ℝ) : ℂ) * v j =
            (∑ j, R.ρ x i j * v j) * ((h x : ℝ) : ℂ)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [ha]
  exact sum_normSq_integral_le (fun x i ↦ ∑ j, R.ρ x i j * v j)
    (fun i ↦ continuous_finsetSum _ fun j _ ↦ (R.ρ_cont i j).mul continuous_const) hc h0
    (fun x ↦ sum_normSq_rho_mul R x v)

/-- The mean of the matrices of `ρ` under a weight on the group. -/
def tiltMat (R : ContUnitaryRep G d) (σ : G → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ (∫ x, R.ρ x i j * ((σ x : ℝ) : ℂ) ∂(probHaar G)) /
    ((∫ x, σ x ∂(probHaar G) : ℝ) : ℂ)

/-- **The rate under a weight on the group.** If the Haar integral of every entry of `ρ` is
zero and the continuous weight `σ` is at least `m > 0`, the mean of `ρ` under `σ` has the
operator norm at most `1 - m / ∫ σ`. -/
theorem opNorm_tiltMat_le (R : ContUnitaryRep G d)
    (hρ0 : ∀ i j, ∫ x, R.ρ x i j ∂(probHaar G) = 0) {σ : G → ℝ} (hσ : Continuous σ)
    {m : ℝ} (hm : 0 < m) (hlo : ∀ x, m ≤ σ x) :
    ‖tiltMat R σ‖ ≤ 1 - m / ∫ x, σ x ∂(probHaar G) := by
  have hσi : Integrable σ (probHaar G) := continuous_integrable_probHaar hσ
  have hc1 : ∫ _x : G, m ∂(probHaar G) = m := by simp
  have hZm : m ≤ ∫ x, σ x ∂(probHaar G) := by
    calc m = ∫ _x : G, m ∂(probHaar G) := hc1.symm
      _ ≤ ∫ x, σ x ∂(probHaar G) := integral_mono (integrable_const m) hσi hlo
  have hZ : 0 < ∫ x, σ x ∂(probHaar G) := hm.trans_le hZm
  have hmat : tiltMat R σ = avgMat R (fun x ↦ (σ x - m) / ∫ y, σ y ∂(probHaar G)) := by
    ext i j
    have h1 : Integrable (fun x : G ↦ R.ρ x i j * ((σ x : ℝ) : ℂ)) (probHaar G) :=
      continuous_integrable_probHaar ((R.ρ_cont i j).mul (Complex.continuous_ofReal.comp hσ))
    have h2 : Integrable (fun x : G ↦ R.ρ x i j) (probHaar G) :=
      continuous_integrable_probHaar (R.ρ_cont i j)
    symm
    calc avgMat R (fun x ↦ (σ x - m) / ∫ y, σ y ∂(probHaar G)) i j
        = ∫ x, (R.ρ x i j * ((σ x : ℝ) : ℂ) - (m : ℂ) * R.ρ x i j) /
            ((∫ y, σ y ∂(probHaar G) : ℝ) : ℂ) ∂(probHaar G) := by
          change ∫ x, R.ρ x i j * (((σ x - m) / ∫ y, σ y ∂(probHaar G) : ℝ) : ℂ)
            ∂(probHaar G) = _
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change R.ρ x i j * (((σ x - m) / ∫ y, σ y ∂(probHaar G) : ℝ) : ℂ) =
            (R.ρ x i j * ((σ x : ℝ) : ℂ) - (m : ℂ) * R.ρ x i j) /
              ((∫ y, σ y ∂(probHaar G) : ℝ) : ℂ)
          rw [Complex.ofReal_div, Complex.ofReal_sub]
          ring
      _ = ((∫ x, R.ρ x i j * ((σ x : ℝ) : ℂ) ∂(probHaar G)) -
            (m : ℂ) * ∫ x, R.ρ x i j ∂(probHaar G)) /
              ((∫ y, σ y ∂(probHaar G) : ℝ) : ℂ) := by
          rw [integral_div, integral_sub h1 (h2.const_mul _), integral_const_mul]
      _ = tiltMat R σ i j := by
          rw [hρ0 i j, mul_zero, sub_zero]
          rfl
  rw [hmat]
  have hfc : Continuous fun x : G ↦ (σ x - m) / ∫ y, σ y ∂(probHaar G) :=
    (hσ.sub continuous_const).div_const _
  have hf0 : ∀ x, 0 ≤ (σ x - m) / ∫ y, σ y ∂(probHaar G) := fun x ↦
    div_nonneg (sub_nonneg.mpr (hlo x)) hZ.le
  refine (opNorm_avgMat_le R hfc hf0).trans (le_of_eq ?_)
  rw [integral_div, integral_sub hσi (integrable_const m), hc1, sub_div, div_self hZ.ne']

/-- The Haar integral of every entry of a representation of dimension at least two with no
invariant subspace is zero. -/
theorem integral_rho_eq_zero_of_irreducible (hd2 : 2 ≤ d) (R : ContUnitaryRep G d)
    (hR : IsSubspaceIrreducible R) (i j : Fin d) :
    ∫ x, R.ρ x i j ∂(probHaar G) = 0 := by
  have hnequiv : ¬ IsEquivRep R (trivialContUnitaryRep G) := by
    rintro ⟨e_lin, _⟩
    have hcard := LinearEquiv.finrank_eq e_lin
    simp only [Module.finrank_fin_fun] at hcard
    omega
  have h := schur_matrix_coeff_orthog R (trivialContUnitaryRep G)
    (schur_first_lemma_intertwiner_zero R (trivialContUnitaryRep G) hR
      (trivialContUnitaryRep_isSubspaceIrreducible G) hnequiv) i j 0 0
  simpa [trivialContUnitaryRep] using h

end Average

/-! ## Section 5. The mean of the matrix of a link, and words of links -/

section Chain

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)] {d : ℕ}

/-- The mean of the matrix `ρ` of the link `e`, the other links given. -/
def linkMean4 (w : G → ℝ) (ρ : G → Matrix (Fin d) (Fin d) ℂ) (e : Link4D N)
    (V : Link4D N → G) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ condLink4 G w e (fun V ↦ ρ (V e) i j) V

theorem matCont4_linkMean4 {w : G → ℝ} (hw : Continuous w) (hpos : ∀ g, 0 < w g)
    {ρ : G → Matrix (Fin d) (Fin d) ℂ} (hρ : ∀ i j, Continuous fun g : G ↦ ρ g i j)
    (e : Link4D N) : MatCont4 (linkMean4 G w ρ e) := fun i j ↦
  continuous_condLink4 G hw hpos e ((hρ i j).comp (continuous_apply e))

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of the matrix of a link of a mutually free set does not see the links of the
set. -/
theorem matFree4_linkMean4 (w : G → ℝ) {T : Finset (Link4D N)} (hT : MutuallyFree4 T)
    {e : Link4D N} (he : e ∈ T) (ρ : G → Matrix (Fin d) (Fin d) ℂ) :
    MatFree4 T (linkMean4 G w ρ e) := by
  intro e' he' V x
  ext i j
  by_cases h : e' = e
  · subst h
    exact condLink4_update_self G w e' _ V x
  · exact condLink4_update_of_ne G w hT he he' h
      (fun V y ↦ by simp only [Function.update_of_ne (Ne.symm h)]) V x

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean over a link of the trace of `A ρ(V e) B`** is the trace of `A` times the mean
of the matrix of the link times `B`, when `A` and `B` do not see the link. -/
theorem condLink4_trace_sandwich {w : G → ℝ} (hw : Continuous w)
    (e : Link4D N) {A B : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont4 A)
    (hB : MatCont4 B) (hAe : ∀ V x, A (Function.update V e x) = A V)
    (hBe : ∀ V x, B (Function.update V e x) = B V) {ρ : G → Matrix (Fin d) (Fin d) ℂ}
    (hρ : ∀ i j, Continuous fun g : G ↦ ρ g i j) (V : Link4D N → G) :
    condLink4 G w e (fun V ↦ (A V * ρ (V e) * B V).trace) V =
      (A V * linkMean4 G w ρ e V * B V).trace := by
  have hterm : ∀ i k j, Continuous fun V : Link4D N → G ↦ A V i j * B V k i * ρ (V e) j k :=
    fun i k j ↦ ((hA i j).mul (hB k i)).mul ((hρ j k).comp (continuous_apply e))
  calc condLink4 G w e (fun V ↦ (A V * ρ (V e) * B V).trace) V
      = condLink4 G w e (fun V ↦ ∑ i, ∑ k, ∑ j, A V i j * B V k i * ρ (V e) j k) V := by
        simp only [trace_sandwich]
    _ = ∑ i, condLink4 G w e (fun V ↦ ∑ k, ∑ j, A V i j * B V k i * ρ (V e) j k) V :=
        condLink4_sum G hw e Finset.univ (fun i ↦ continuous_finsetSum _ fun k _ ↦
          continuous_finsetSum _ fun j _ ↦ hterm i k j) V
    _ = ∑ i, ∑ k, condLink4 G w e (fun V ↦ ∑ j, A V i j * B V k i * ρ (V e) j k) V :=
        Finset.sum_congr rfl fun i _ ↦ condLink4_sum G hw e Finset.univ
          (fun k ↦ continuous_finsetSum _ fun j _ ↦ hterm i k j) V
    _ = ∑ i, ∑ k, ∑ j, condLink4 G w e (fun V ↦ A V i j * B V k i * ρ (V e) j k) V :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
          condLink4_sum G hw e Finset.univ (fun j ↦ hterm i k j) V
    _ = ∑ i, ∑ k, ∑ j, A V i j * B V k i * linkMean4 G w ρ e V j k :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun j _ ↦
            condLink4_indep_mul G w e (c := fun V ↦ A V i j * B V k i)
              (fun V x ↦ by simp only [hAe, hBe]) (fun V ↦ ρ (V e) j k) V
    _ = (A V * linkMean4 G w ρ e V * B V).trace := (trace_sandwich _ _ _).symm

/-- A slot of a word: a link, the matrix function of the link, and the matrix that follows. -/
abbrev Slot4 (G : Type*) (N : Fin 4 → ℕ) (d : ℕ) : Type _ :=
  Link4D N × (G → Matrix (Fin d) (Fin d) ℂ) × ((Link4D N → G) → Matrix (Fin d) (Fin d) ℂ)

/-- The product along a list of slots: `ρ₁(V e₁) W₁(V) ρ₂(V e₂) W₂(V) ⋯`. -/
def wordProd4 : List (Slot4 G N d) → (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ
  | [], _ => 1
  | s :: l, V => s.2.1 (V s.1) * s.2.2 V * wordProd4 l V

/-- The same product with the matrix of every link replaced by its mean over the link. -/
def meanProd4 (w : G → ℝ) :
    List (Slot4 G N d) → (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ
  | [], _ => 1
  | s :: l, V => linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 w l V

/-- The slots lie over `T`: every link is in `T`, the matrix function of every link is
continuous, and every matrix that follows is continuous and does not see the links of `T`. -/
def SlotsOver4 (T : Finset (Link4D N)) (l : List (Slot4 G N d)) : Prop :=
  ∀ s ∈ l, s.1 ∈ T ∧ (∀ i j, Continuous fun g : G ↦ s.2.1 g i j) ∧ MatCont4 s.2.2 ∧
    MatFree4 T s.2.2

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (N a)] in
theorem wordProd4_update_of_not_mem {T : Finset (Link4D N)} {l : List (Slot4 G N d)}
    (hl : SlotsOver4 G T l) {e : Link4D N} (he : e ∈ T) (hnot : e ∉ l.map Prod.fst)
    (V : Link4D N → G) (x : G) :
    wordProd4 G l (Function.update V e x) = wordProd4 G l V := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      have hne : s.1 ≠ e := fun h ↦ hnot (by
        rw [List.map_cons]
        exact List.mem_cons.mpr (Or.inl h.symm))
      have hnot' : e ∉ l.map Prod.fst := fun h ↦ hnot (by
        rw [List.map_cons]
        exact List.mem_cons.mpr (Or.inr h))
      change s.2.1 (Function.update V e x s.1) * s.2.2 (Function.update V e x) *
          wordProd4 G l (Function.update V e x) = s.2.1 (V s.1) * s.2.2 V * wordProd4 G l V
      rw [Function.update_of_ne hne, hs.2.2.2 e he V x,
        ih (fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) hnot']

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (N a)] in
theorem matCont4_wordProd4 {T : Finset (Link4D N)} {l : List (Slot4 G N d)}
    (hl : SlotsOver4 G T l) : MatCont4 (wordProd4 G l) := by
  induction l with
  | nil => exact matCont4_one
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      intro i j
      exact matCont4_mul (matCont4_mul (matCont4_link hs.2.1 s.1) hs.2.2.1)
        (ih fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) i j

theorem matCont4_meanProd4 {w : G → ℝ} (hw : Continuous w) (hpos : ∀ g, 0 < w g)
    {T : Finset (Link4D N)} {l : List (Slot4 G N d)}
    (hl : SlotsOver4 G T l) : MatCont4 (meanProd4 G w l) := by
  induction l with
  | nil => exact matCont4_one
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      intro i j
      exact matCont4_mul (matCont4_mul (matCont4_linkMean4 G hw hpos hs.2.1 s.1) hs.2.2.1)
        (ih fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) i j

omit [T2Space G] [SecondCountableTopology G] in
/-- The word of means of slots over a mutually free set does not see the links of the set. -/
theorem matFree4_meanProd4 (w : G → ℝ) {T : Finset (Link4D N)} (hT : MutuallyFree4 T)
    {l : List (Slot4 G N d)} (hl : SlotsOver4 G T l) : MatFree4 T (meanProd4 G w l) := by
  induction l with
  | nil => exact fun _ _ _ _ ↦ rfl
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      intro e' he' V x
      change linkMean4 G w s.2.1 s.1 (Function.update V e' x) * s.2.2 (Function.update V e' x) *
          meanProd4 G w l (Function.update V e' x) =
        linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 G w l V
      rw [matFree4_linkMean4 G w hT hs.1 s.2.1 e' he' V x, hs.2.2.2 e' he' V x,
        ih (fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) e' he' V x]

/-- **The equality of the word and the word of means.** For different links of a mutually free
set `T`, and `A`, the matrices between the links and `Φ` free of the links of `T`: the integral
against the weight of the torus of `tr (A word) Φ` is the integral of `tr (A word of means) Φ`. -/
theorem integral_wordProd4_eq_integral_meanProd4 (hN : ∀ a, 2 ∣ N a) {w : G → ℝ}
    (hw : Continuous w) (hpos : ∀ g, 0 < w g) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {Φ : (Link4D N → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l : List (Slot4 G N d)) (hnd : (l.map Prod.fst).Nodup) (hl : SlotsOver4 G T l)
    {A : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont4 A) (hAf : MatFree4 T A) :
    ∫ V, (A V * wordProd4 G l V).trace * Φ V * ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) =
      ∫ V, (A V * meanProd4 G w l V).trace * Φ V * ((plaqW4 w V : ℝ) : ℂ)
        ∂(linkHaar4D G N) := by
  induction l generalizing A with
  | nil => rfl
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      have hl' : SlotsOver4 G T l := fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))
      rw [List.map_cons, List.nodup_cons] at hnd
      have he : s.1 ∈ T := hs.1
      have hBc : MatCont4 fun V : Link4D N → G ↦ s.2.2 V * wordProd4 G l V :=
        matCont4_mul hs.2.2.1 (matCont4_wordProd4 G hl')
      have hBe : ∀ (V : Link4D N → G) (x : G),
          s.2.2 (Function.update V s.1 x) * wordProd4 G l (Function.update V s.1 x) =
            s.2.2 V * wordProd4 G l V := fun V x ↦ by
        rw [hs.2.2.2 s.1 he V x, wordProd4_update_of_not_mem G hl' he hnd.1 V x]
      have hXc : Continuous fun V : Link4D N → G ↦
          (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd4 G l V)).trace :=
        matCont4_trace (matCont4_mul (matCont4_mul hA (matCont4_link hs.2.1 s.1)) hBc)
      have h1 := integral_condLink4 G hN hw hpos s.1 hXc hΦc (hΦ s.1 he)
      have h2 : ∀ V : Link4D N → G,
          condLink4 G w s.1
              (fun V ↦ (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd4 G l V)).trace) V =
            (A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V * wordProd4 G l V).trace := fun V ↦ by
        rw [condLink4_trace_sandwich G hw s.1 hA hBc (hAf s.1 he) hBe hs.2.1 V,
          ← Matrix.mul_assoc]
      have hA' : MatCont4 fun V : Link4D N → G ↦ A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V :=
        matCont4_mul (matCont4_mul hA (matCont4_linkMean4 G hw hpos hs.2.1 s.1)) hs.2.2.1
      have hAf' : MatFree4 T fun V : Link4D N → G ↦
          A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V := fun e' he' V x ↦ by
        change A (Function.update V e' x) * linkMean4 G w s.2.1 s.1 (Function.update V e' x) *
            s.2.2 (Function.update V e' x) = A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V
        rw [hAf e' he' V x, matFree4_linkMean4 G w hT he s.2.1 e' he' V x, hs.2.2.2 e' he' V x]
      have h3 := ih hnd.2 hl' hA' hAf'
      calc ∫ V, (A V * wordProd4 G (s :: l) V).trace * Φ V * ((plaqW4 w V : ℝ) : ℂ)
            ∂(linkHaar4D G N)
          = ∫ V, (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd4 G l V)).trace * Φ V *
              ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
            change (A V * (s.2.1 (V s.1) * s.2.2 V * wordProd4 G l V)).trace * Φ V *
                ((plaqW4 w V : ℝ) : ℂ) =
              (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd4 G l V)).trace * Φ V *
                ((plaqW4 w V : ℝ) : ℂ)
            simp only [Matrix.mul_assoc]
        _ = ∫ V, condLink4 G w s.1
              (fun V ↦ (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd4 G l V)).trace) V * Φ V *
              ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := h1
        _ = ∫ V, (A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V * wordProd4 G l V).trace * Φ V *
              ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
            change condLink4 G w s.1
                (fun V ↦ (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd4 G l V)).trace) V * Φ V *
                ((plaqW4 w V : ℝ) : ℂ) =
              (A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V * wordProd4 G l V).trace * Φ V *
                ((plaqW4 w V : ℝ) : ℂ)
            rw [h2 V]
        _ = ∫ V, (A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 G w l V).trace * Φ V *
              ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := h3
        _ = ∫ V, (A V * meanProd4 G w (s :: l) V).trace * Φ V * ((plaqW4 w V : ℝ) : ℂ)
              ∂(linkHaar4D G N) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
            change (A V * linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 G w l V).trace * Φ V *
                ((plaqW4 w V : ℝ) : ℂ) =
              (A V * (linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 G w l V)).trace * Φ V *
                ((plaqW4 w V : ℝ) : ℂ)
            simp only [Matrix.mul_assoc]

omit [T2Space G] in
/-- If `X` is at most `C` in size at every field, the integral of `X Φ` against the weight of
the torus is at most `C` times the integral of `‖Φ‖` against the weight. -/
theorem norm_integral_mul_le_of_bound {w : G → ℝ} (hw : Continuous w) (hpos : ∀ g, 0 < w g)
    {X Φ : (Link4D N → G) → ℂ} (hΦc : Continuous Φ) {C : ℝ}
    (hC : ∀ V : Link4D N → G, ‖X V‖ ≤ C) :
    ‖∫ V, X V * Φ V * ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N)‖ ≤
      C * ∫ V, ‖Φ V‖ * plaqW4 w V ∂(linkHaar4D G N) := by
  have hs0 : ∀ V : Link4D N → G, 0 ≤ plaqW4 w V := fun V ↦ by
    unfold plaqW4
    exact Finset.prod_nonneg fun p _ ↦ (hpos _).le
  have hcR : Continuous fun V : Link4D N → G ↦ ‖Φ V‖ * plaqW4 w V :=
    hΦc.norm.mul (continuous_plaqW4 G hw)
  calc ‖∫ V, X V * Φ V * ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N)‖
      ≤ ∫ V, ‖X V * Φ V * ((plaqW4 w V : ℝ) : ℂ)‖ ∂(linkHaar4D G N) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ V, C * (‖Φ V‖ * plaqW4 w V) ∂(linkHaar4D G N) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V ↦ norm_nonneg _)
          ((continuous_const.mul hcR).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun V ↦ ?_)
        change ‖X V * Φ V * ((plaqW4 w V : ℝ) : ℂ)‖ ≤ C * (‖Φ V‖ * plaqW4 w V)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 V), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC V) (mul_nonneg (norm_nonneg _) (hs0 V))
    _ = C * ∫ V, ‖Φ V‖ * plaqW4 w V ∂(linkHaar4D G N) := integral_const_mul _ _

/-- **The bound from the word of means.** If the trace of `A` times the word of means is at
most `C` in size at every field, the integral of `tr (A word) Φ` against the weight of the
torus is at most `C` times the integral of `‖Φ‖` against the weight. -/
theorem norm_integral_wordProd4_le (hN : ∀ a, 2 ∣ N a) {w : G → ℝ}
    (hw : Continuous w) (hpos : ∀ g, 0 < w g) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {Φ : (Link4D N → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l : List (Slot4 G N d)) (hnd : (l.map Prod.fst).Nodup) (hl : SlotsOver4 G T l)
    {A : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont4 A) (hAf : MatFree4 T A)
    {C : ℝ} (hC : ∀ V : Link4D N → G, ‖(A V * meanProd4 G w l V).trace‖ ≤ C) :
    ‖∫ V, (A V * wordProd4 G l V).trace * Φ V * ((plaqW4 w V : ℝ) : ℂ)
        ∂(linkHaar4D G N)‖ ≤
      C * ∫ V, ‖Φ V‖ * plaqW4 w V ∂(linkHaar4D G N) := by
  rw [integral_wordProd4_eq_integral_meanProd4 G hN hw hpos hT hΦc hΦ l hnd hl hA hAf]
  exact norm_integral_mul_le_of_bound G hw hpos hΦc hC

end Chain

/-! ## Section 6. The operator norm of the word of means, and the rate of every group -/

section Norms

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)] {d : ℕ}

/-- **The operator norm of the word of means.** If the one-link mean at the link of every slot
has the operator norm at most `lam` of the link, and every matrix that follows has the operator
norm at most one, the word of means has the operator norm at most the product of the `lam`. -/
theorem opNorm_meanProd4_le (w : G → ℝ) (l : List (Slot4 G N d)) (V : Link4D N → G)
    {lam : Link4D N → ℝ} (hlam0 : ∀ s ∈ l, 0 ≤ lam s.1)
    (hlam : ∀ s ∈ l, ‖linkMean4 G w s.2.1 s.1 V‖ ≤ lam s.1)
    (hW : ∀ s ∈ l, ‖s.2.2 V‖ ≤ 1) :
    ‖meanProd4 G w l V‖ ≤ (l.map fun s ↦ lam s.1).prod := by
  induction l with
  | nil =>
      change ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1
      exact opNorm_one_le
  | cons s l ih =>
      have h1 := hlam s (List.mem_cons.mpr (Or.inl rfl))
      have h0 := hlam0 s (List.mem_cons.mpr (Or.inl rfl))
      have h2 := hW s (List.mem_cons.mpr (Or.inl rfl))
      have h3 := ih (fun t ht ↦ hlam0 t (List.mem_cons.mpr (Or.inr ht)))
        (fun t ht ↦ hlam t (List.mem_cons.mpr (Or.inr ht)))
        (fun t ht ↦ hW t (List.mem_cons.mpr (Or.inr ht)))
      rw [List.map_cons, List.prod_cons]
      change ‖linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 G w l V‖ ≤ _
      calc ‖linkMean4 G w s.2.1 s.1 V * s.2.2 V * meanProd4 G w l V‖
          ≤ ‖linkMean4 G w s.2.1 s.1 V * s.2.2 V‖ * ‖meanProd4 G w l V‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖linkMean4 G w s.2.1 s.1 V‖ * ‖s.2.2 V‖) * ‖meanProd4 G w l V‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (lam s.1 * 1) * (l.map fun s ↦ lam s.1).prod :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) h0) h3 (norm_nonneg _)
              (mul_nonneg h0 zero_le_one)
        _ = lam s.1 * (l.map fun s ↦ lam s.1).prod := by rw [mul_one]

/-- The one-link mean of a representation is its mean under the weight of the link. -/
theorem linkMean4_eq_tiltMat (w : G → ℝ) (R : ContUnitaryRep G d) (e : Link4D N)
    (V : Link4D N → G) :
    linkMean4 G w R.ρ e V = tiltMat R (fun x ↦ starW4 w (Function.update V e x) e) := by
  ext i j
  change (∫ x, R.ρ (Function.update V e x e) i j *
      ((starW4 w (Function.update V e x) e : ℝ) : ℂ) ∂(probHaar G)) /
      ((linkTotal4 G w e V : ℝ) : ℂ) = _
  simp only [Function.update_self]
  rfl

/-- **The rate of every compact group.** If the Haar integral of every entry of `ρ` is zero and
the continuous weight of a square lies between `a > 0` and `b`, the one-link mean at the link
`e` has the operator norm at most `1 - (a / b) ^ n`, `n` the number of the squares at `e`. -/
theorem opNorm_linkMean4_le {w : G → ℝ} (hw : Continuous w) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ g, a ≤ w g) (hb : ∀ g, w g ≤ b) (R : ContUnitaryRep G d)
    (hρ0 : ∀ i j, ∫ x, R.ρ x i j ∂(probHaar G) = 0) (e : Link4D N) (V : Link4D N → G) :
    ‖linkMean4 G w R.ρ e V‖ ≤ 1 - (a / b) ^ (starSet4 e).card := by
  rw [linkMean4_eq_tiltMat]
  have hσc : Continuous fun x : G ↦ starW4 w (Function.update V e x) e :=
    (continuous_starW4_update G hw e).comp (continuous_const.prodMk continuous_id)
  have hlo : ∀ x, a ^ (starSet4 e).card ≤ starW4 w (Function.update V e x) e := fun x ↦ by
    unfold starW4
    rw [← Finset.prod_const]
    exact prod_le_prod_real _ _ _ (fun _ _ ↦ ha.le) fun p _ ↦ hab _
  have hhi : ∀ x, starW4 w (Function.update V e x) e ≤ b ^ (starSet4 e).card := fun x ↦ by
    unfold starW4
    rw [← Finset.prod_const]
    exact prod_le_prod_real _ _ _ (fun p _ ↦ ha.le.trans (hab _)) fun p _ ↦ hb _
  have hb0 : 0 < b := ha.trans_le ((hab 1).trans (hb 1))
  have hm : 0 < a ^ (starSet4 e).card := pow_pos ha _
  have hMx : 0 < b ^ (starSet4 e).card := pow_pos hb0 _
  have hσi : Integrable (fun x : G ↦ starW4 w (Function.update V e x) e) (probHaar G) :=
    continuous_integrable_probHaar hσc
  have hc1 : ∀ c : ℝ, ∫ _x : G, c ∂(probHaar G) = c := fun c ↦ by simp
  have hZlo : a ^ (starSet4 e).card ≤
      ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G) := by
    calc a ^ (starSet4 e).card = ∫ _x : G, a ^ (starSet4 e).card ∂(probHaar G) := (hc1 _).symm
      _ ≤ ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G) :=
          integral_mono (integrable_const _) hσi hlo
  have hZhi : ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G) ≤
      b ^ (starSet4 e).card := by
    calc ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G)
        ≤ ∫ _x : G, b ^ (starSet4 e).card ∂(probHaar G) :=
          integral_mono hσi (integrable_const _) hhi
      _ = b ^ (starSet4 e).card := hc1 _
  have hZpos : 0 < ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G) := hm.trans_le hZlo
  refine (opNorm_tiltMat_le R hρ0 hσc hm hlo).trans ?_
  rw [div_pow]
  have h2 : a ^ (starSet4 e).card / b ^ (starSet4 e).card ≤
      a ^ (starSet4 e).card / ∫ x, starW4 w (Function.update V e x) e ∂(probHaar G) := by
    rw [div_le_iff₀ hMx, div_mul_eq_mul_div, le_div_iff₀ hZpos]
    exact mul_le_mul_of_nonneg_left hZhi hm.le
  linarith

/-- **The rate under Wilson's weight.** For `β ≥ 0` and `|s| ≤ S`: the one-link mean at the
link `e` under the weight `exp (β s)` of a square has the operator norm at most
`1 - exp (-(2 β S)) ^ n`, `n` the number of the squares at `e`. -/
theorem opNorm_linkMean4_wilson_le {s : G → ℝ} (hs : Continuous s) {β S : ℝ} (hβ : 0 ≤ β)
    (hS : ∀ g, |s g| ≤ S) (R : ContUnitaryRep G d)
    (hρ0 : ∀ i j, ∫ x, R.ρ x i j ∂(probHaar G) = 0) (e : Link4D N) (V : Link4D N → G) :
    ‖linkMean4 G (fun g ↦ Real.exp (β * s g)) R.ρ e V‖ ≤
      1 - Real.exp (-(2 * β * S)) ^ (starSet4 e).card := by
  have h := opNorm_linkMean4_le G (w := fun g ↦ Real.exp (β * s g))
    (Real.continuous_exp.comp (continuous_const.mul hs))
    (a := Real.exp (-(β * S))) (b := Real.exp (β * S)) (Real.exp_pos _)
    (fun g ↦ Real.exp_le_exp.mpr (by
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hS g)).1 hβ
      linarith))
    (fun g ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hS g)).2 hβ))
    R hρ0 e V
  have hab : Real.exp (-(β * S)) / Real.exp (β * S) = Real.exp (-(2 * β * S)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [hab] at h

end Norms

/-! ## Section 7. The bound of one word and of two words -/

section Bound

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)] {d : ℕ}

/-- **The bound of a word.** If the one-link mean at the link of every slot has the operator
norm at most `lam` of the link at every field, and `A` and the matrices between the links have
the operator norm at most one, the integral of `tr (A word) Φ` against the weight of the torus
is at most `d` times the product of the `lam` times the integral of `‖Φ‖` against the weight. -/
theorem norm_integral_wordProd4_le_prod (hN : ∀ a, 2 ∣ N a) {w : G → ℝ}
    (hw : Continuous w) (hpos : ∀ g, 0 < w g) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {Φ : (Link4D N → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l : List (Slot4 G N d)) (hnd : (l.map Prod.fst).Nodup) (hl : SlotsOver4 G T l)
    {A : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont4 A) (hAf : MatFree4 T A)
    (hA1 : ∀ V, ‖A V‖ ≤ 1) {lam : Link4D N → ℝ} (hlam0 : ∀ s ∈ l, 0 ≤ lam s.1)
    (hlam : ∀ s ∈ l, ∀ V, ‖linkMean4 G w s.2.1 s.1 V‖ ≤ lam s.1)
    (hW : ∀ s ∈ l, ∀ V, ‖s.2.2 V‖ ≤ 1) :
    ‖∫ V, (A V * wordProd4 G l V).trace * Φ V * ((plaqW4 w V : ℝ) : ℂ)
        ∂(linkHaar4D G N)‖ ≤
      d * (l.map fun s ↦ lam s.1).prod * ∫ V, ‖Φ V‖ * plaqW4 w V ∂(linkHaar4D G N) :=
  norm_integral_wordProd4_le G hN hw hpos hT hΦc hΦ l hnd hl hA hAf fun V ↦ by
    calc ‖(A V * meanProd4 G w l V).trace‖
        ≤ d * ‖A V * meanProd4 G w l V‖ := norm_trace_le_card_mul_opNorm _
      _ ≤ d * (‖A V‖ * ‖meanProd4 G w l V‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Nat.cast_nonneg d)
      _ ≤ d * (1 * (l.map fun s ↦ lam s.1).prod) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hA1 V)
              (opNorm_meanProd4_le G w l V hlam0 (fun s hs ↦ hlam s hs V)
                (fun s hs ↦ hW s hs V)) (norm_nonneg _) zero_le_one) (Nat.cast_nonneg d)
      _ = d * (l.map fun s ↦ lam s.1).prod := by rw [one_mul]

/-- **Two words: the equality.** For two words whose links are different links of a mutually
free set `T`: the integral of the product of the two traces times `Φ` against the weight of the
torus is the integral with both words replaced by their words of means. -/
theorem integral_two_wordProd4_eq (hN : ∀ a, 2 ∣ N a) {w : G → ℝ}
    (hw : Continuous w) (hpos : ∀ g, 0 < w g) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {Φ : (Link4D N → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l₁ l₂ : List (Slot4 G N d)) (hnd : ((l₁ ++ l₂).map Prod.fst).Nodup)
    (hl₁ : SlotsOver4 G T l₁) (hl₂ : SlotsOver4 G T l₂)
    {A₁ A₂ : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA₁ : MatCont4 A₁)
    (hAf₁ : MatFree4 T A₁) (hA₂ : MatCont4 A₂) (hAf₂ : MatFree4 T A₂) :
    ∫ V, (A₁ V * wordProd4 G l₁ V).trace * (A₂ V * wordProd4 G l₂ V).trace * Φ V *
        ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) =
      ∫ V, (A₁ V * meanProd4 G w l₁ V).trace * (A₂ V * meanProd4 G w l₂ V).trace * Φ V *
        ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
  classical
  rw [List.map_append, List.nodup_append] at hnd
  obtain ⟨hnd₁, hnd₂, hdisj⟩ := hnd
  -- the links of the first word, as a mutually free set
  have hT₁ : MutuallyFree4 (l₁.map Prod.fst).toFinset :=
    hT.mono fun e he ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact (hl₁ s hs).1
  have hsub : ∀ e ∈ (l₁.map Prod.fst).toFinset, e ∈ T := fun e he ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact (hl₁ s hs).1
  have hl₁' : SlotsOver4 G (l₁.map Prod.fst).toFinset l₁ := fun s hs ↦
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩), (hl₁ s hs).2.1, (hl₁ s hs).2.2.1,
      fun e he ↦ (hl₁ s hs).2.2.2 e (hsub e he)⟩
  have hAf₁' : MatFree4 (l₁.map Prod.fst).toFinset A₁ := fun e he ↦ hAf₁ e (hsub e he)
  -- the second trace times `Φ` does not see the links of the first word
  have hΦ₁c : Continuous fun V : Link4D N → G ↦ (A₂ V * wordProd4 G l₂ V).trace * Φ V :=
    (matCont4_trace (matCont4_mul hA₂ (matCont4_wordProd4 G hl₂))).mul hΦc
  have hΦ₁ : ∀ e ∈ (l₁.map Prod.fst).toFinset, ∀ (V : Link4D N → G) (x : G),
      (A₂ (Function.update V e x) * wordProd4 G l₂ (Function.update V e x)).trace *
        Φ (Function.update V e x) = (A₂ V * wordProd4 G l₂ V).trace * Φ V := by
    intro e he V x
    have heT := hsub e he
    have hnot : e ∉ l₂.map Prod.fst := fun h ↦
      hdisj e (List.mem_toFinset.mp he) e h rfl
    rw [hAf₂ e heT V x, wordProd4_update_of_not_mem G hl₂ heT hnot V x, hΦ e heT V x]
  have h1 := integral_wordProd4_eq_integral_meanProd4 G hN hw hpos hT₁ hΦ₁c hΦ₁ l₁ hnd₁ hl₁'
    hA₁ hAf₁'
  -- the first trace of means times `Φ` does not see the links of `T`
  have hΦ₂c : Continuous fun V : Link4D N → G ↦ (A₁ V * meanProd4 G w l₁ V).trace * Φ V :=
    (matCont4_trace (matCont4_mul hA₁ (matCont4_meanProd4 G hw hpos hl₁))).mul hΦc
  have hΦ₂ : ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G),
      (A₁ (Function.update V e x) * meanProd4 G w l₁ (Function.update V e x)).trace *
        Φ (Function.update V e x) = (A₁ V * meanProd4 G w l₁ V).trace * Φ V := by
    intro e he V x
    rw [hAf₁ e he V x, matFree4_meanProd4 G w hT hl₁ e he V x, hΦ e he V x]
  have h2 := integral_wordProd4_eq_integral_meanProd4 G hN hw hpos hT hΦ₂c hΦ₂ l₂ hnd₂ hl₂
    hA₂ hAf₂
  calc ∫ V, (A₁ V * wordProd4 G l₁ V).trace * (A₂ V * wordProd4 G l₂ V).trace * Φ V *
        ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N)
      = ∫ V, (A₁ V * wordProd4 G l₁ V).trace * ((A₂ V * wordProd4 G l₂ V).trace * Φ V) *
          ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change (A₁ V * wordProd4 G l₁ V).trace * (A₂ V * wordProd4 G l₂ V).trace * Φ V *
            ((plaqW4 w V : ℝ) : ℂ) =
          (A₁ V * wordProd4 G l₁ V).trace * ((A₂ V * wordProd4 G l₂ V).trace * Φ V) *
            ((plaqW4 w V : ℝ) : ℂ)
        ring
    _ = ∫ V, (A₁ V * meanProd4 G w l₁ V).trace * ((A₂ V * wordProd4 G l₂ V).trace * Φ V) *
          ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := h1
    _ = ∫ V, (A₂ V * wordProd4 G l₂ V).trace * ((A₁ V * meanProd4 G w l₁ V).trace * Φ V) *
          ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change (A₁ V * meanProd4 G w l₁ V).trace * ((A₂ V * wordProd4 G l₂ V).trace * Φ V) *
            ((plaqW4 w V : ℝ) : ℂ) =
          (A₂ V * wordProd4 G l₂ V).trace * ((A₁ V * meanProd4 G w l₁ V).trace * Φ V) *
            ((plaqW4 w V : ℝ) : ℂ)
        ring
    _ = ∫ V, (A₂ V * meanProd4 G w l₂ V).trace * ((A₁ V * meanProd4 G w l₁ V).trace * Φ V) *
          ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := h2
    _ = ∫ V, (A₁ V * meanProd4 G w l₁ V).trace * (A₂ V * meanProd4 G w l₂ V).trace * Φ V *
          ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change (A₂ V * meanProd4 G w l₂ V).trace * ((A₁ V * meanProd4 G w l₁ V).trace * Φ V) *
            ((plaqW4 w V : ℝ) : ℂ) =
          (A₁ V * meanProd4 G w l₁ V).trace * (A₂ V * meanProd4 G w l₂ V).trace * Φ V *
            ((plaqW4 w V : ℝ) : ℂ)
        ring

/-- **Two words: the bound.** With the operator norms of the one-link means at most `lam`, and
of `A₁`, `A₂` and of the matrices between the links at most one: the integral of the product of
the traces of two words on different links of `T` times `Φ` is at most `d²` times the product
of the `lam` over the links of the two words times the integral of `‖Φ‖` against the weight. -/
theorem norm_integral_two_wordProd4_le_prod (hN : ∀ a, 2 ∣ N a) {w : G → ℝ}
    (hw : Continuous w) (hpos : ∀ g, 0 < w g) {T : Finset (Link4D N)}
    (hT : MutuallyFree4 T) {Φ : (Link4D N → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link4D N → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l₁ l₂ : List (Slot4 G N d)) (hnd : ((l₁ ++ l₂).map Prod.fst).Nodup)
    (hl₁ : SlotsOver4 G T l₁) (hl₂ : SlotsOver4 G T l₂)
    {A₁ A₂ : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ} (hA₁ : MatCont4 A₁)
    (hAf₁ : MatFree4 T A₁) (hA₂ : MatCont4 A₂) (hAf₂ : MatFree4 T A₂)
    (hA₁1 : ∀ V, ‖A₁ V‖ ≤ 1) (hA₂1 : ∀ V, ‖A₂ V‖ ≤ 1) {lam : Link4D N → ℝ}
    (hlam0 : ∀ s ∈ l₁ ++ l₂, 0 ≤ lam s.1)
    (hlam : ∀ s ∈ l₁ ++ l₂, ∀ V, ‖linkMean4 G w s.2.1 s.1 V‖ ≤ lam s.1)
    (hW : ∀ s ∈ l₁ ++ l₂, ∀ V, ‖s.2.2 V‖ ≤ 1) :
    ‖∫ V, (A₁ V * wordProd4 G l₁ V).trace * (A₂ V * wordProd4 G l₂ V).trace * Φ V *
        ((plaqW4 w V : ℝ) : ℂ) ∂(linkHaar4D G N)‖ ≤
      (d : ℝ) ^ 2 * ((l₁ ++ l₂).map fun s ↦ lam s.1).prod *
        ∫ V, ‖Φ V‖ * plaqW4 w V ∂(linkHaar4D G N) := by
  rw [integral_two_wordProd4_eq G hN hw hpos hT hΦc hΦ l₁ l₂ hnd hl₁ hl₂ hA₁ hAf₁ hA₂ hAf₂]
  have hp₁ : 0 ≤ (l₁.map fun s ↦ lam s.1).prod :=
    List.prod_nonneg fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hlam0 t (List.mem_append.mpr (Or.inl ht))
  have hone : ∀ (l : List (Slot4 G N d)) (A : (Link4D N → G) → Matrix (Fin d) (Fin d) ℂ),
      (∀ V, ‖A V‖ ≤ 1) → (∀ s ∈ l, s ∈ l₁ ++ l₂) → ∀ V,
      ‖(A V * meanProd4 G w l V).trace‖ ≤ d * (l.map fun s ↦ lam s.1).prod := by
    intro l A hA1 hsub V
    calc ‖(A V * meanProd4 G w l V).trace‖
        ≤ d * ‖A V * meanProd4 G w l V‖ := norm_trace_le_card_mul_opNorm _
      _ ≤ d * (‖A V‖ * ‖meanProd4 G w l V‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Nat.cast_nonneg d)
      _ ≤ d * (1 * (l.map fun s ↦ lam s.1).prod) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hA1 V)
              (opNorm_meanProd4_le G w l V (fun s hs ↦ hlam0 s (hsub s hs))
                (fun s hs ↦ hlam s (hsub s hs) V) (fun s hs ↦ hW s (hsub s hs) V))
              (norm_nonneg _) zero_le_one) (Nat.cast_nonneg d)
      _ = d * (l.map fun s ↦ lam s.1).prod := by rw [one_mul]
  refine norm_integral_mul_le_of_bound G hw hpos hΦc
    (X := fun V ↦ (A₁ V * meanProd4 G w l₁ V).trace * (A₂ V * meanProd4 G w l₂ V).trace)
    fun V ↦ ?_
  have h1 := hone l₁ A₁ hA₁1 (fun s hs ↦ List.mem_append.mpr (Or.inl hs)) V
  have h2 := hone l₂ A₂ hA₂1 (fun s hs ↦ List.mem_append.mpr (Or.inr hs)) V
  change ‖(A₁ V * meanProd4 G w l₁ V).trace * (A₂ V * meanProd4 G w l₂ V).trace‖ ≤ _
  rw [norm_mul, List.map_append, List.prod_append]
  calc ‖(A₁ V * meanProd4 G w l₁ V).trace‖ * ‖(A₂ V * meanProd4 G w l₂ V).trace‖
      ≤ (d * (l₁.map fun s ↦ lam s.1).prod) * (d * (l₂.map fun s ↦ lam s.1).prod) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) hp₁)
    _ = (d : ℝ) ^ 2 * ((l₁.map fun s ↦ lam s.1).prod * (l₂.map fun s ↦ lam s.1).prod) := by
        ring

end Bound

/-! ## Section 8. Six squares at a link -/

section Count

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)]

omit [∀ a, NeZero (N a)] in
/-- A step of the torus is injective. -/
theorem shiftSite4D_injective (ν : Fin 4) :
    Function.Injective fun s : Site4D N ↦ shiftSite4D s ν := by
  intro s s' h
  funext k
  have hk := congrFun h k
  by_cases hkν : k = ν
  · subst hkν
    change Function.update s k (s k + 1) k = Function.update s' k (s' k + 1) k at hk
    rw [Function.update_self, Function.update_self] at hk
    exact add_right_cancel hk
  · change Function.update s ν (s ν + 1) k = Function.update s' ν (s' ν + 1) k at hk
    rw [Function.update_of_ne hkν, Function.update_of_ne hkν] at hk
    exact hk

/-- **At most six squares hold a given link.** -/
theorem card_starSet4_le_six (e : Link4D N) : (starSet4 e).card ≤ 6 := by
  classical
  obtain ⟨x, μ⟩ := e
  have key : ∀ p : Plaquette4D N, p ∈ starSet4 (x, μ) →
      (p.2.1.1 = μ ∧ (p.1 = x ∨ shiftSite4D p.1 p.2.1.2 = x)) ∨
      (p.2.1.2 = μ ∧ (p.1 = x ∨ shiftSite4D p.1 p.2.1.1 = x)) := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_starSet4.mp hp
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    fin_cases i
    · exact Or.inl ⟨h2, Or.inl h1⟩
    · exact Or.inr ⟨h2, Or.inr h1⟩
    · exact Or.inl ⟨h2, Or.inr h1⟩
    · exact Or.inr ⟨h2, Or.inl h1⟩
  obtain ⟨c, hc⟩ : ∃ c : Plaquette4D N → Fin 4 × Bool, ∀ p, c p =
      (if p.2.1.1 = μ then p.2.1.2 else p.2.1.1, decide (p.1 = x)) := ⟨_, fun _ ↦ rfl⟩
  have hmaps : ∀ p ∈ starSet4 (x, μ),
      c p ∈ (Finset.univ.erase μ) ×ˢ (Finset.univ : Finset Bool) := by
    intro p _
    refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_univ _⟩
    rw [hc p]
    change (if p.2.1.1 = μ then p.2.1.2 else p.2.1.1) ≠ μ
    have hlt : p.2.1.1 < p.2.1.2 := p.2.2
    by_cases h : p.2.1.1 = μ
    · rw [ite_eq_left h]
      exact fun h' ↦ hlt.ne (h.trans h'.symm)
    · rw [ite_eq_right h]
      exact h
  have hinj : Set.InjOn c (starSet4 (x, μ) : Set (Plaquette4D N)) := by
    intro p hp q hq hcpq
    have hp' := key p (Finset.mem_coe.mp hp)
    have hq' := key q (Finset.mem_coe.mp hq)
    rw [hc p, hc q] at hcpq
    have hc1 : (if p.2.1.1 = μ then p.2.1.2 else p.2.1.1) =
        (if q.2.1.1 = μ then q.2.1.2 else q.2.1.1) := congrArg Prod.fst hcpq
    have hc2 : decide (p.1 = x) = decide (q.1 = x) := congrArg Prod.snd hcpq
    have hpl : p.2.1.1 < p.2.1.2 := p.2.2
    have hql : q.2.1.1 < q.2.1.2 := q.2.2
    -- the planes of the two squares agree, and the two squares lie on one side of the link
    have hplane : p.2.1.1 = q.2.1.1 ∧ p.2.1.2 = q.2.1.2 ∧
        (p.1 = q.1 ∨ (p.1 ≠ x ∧ q.1 ≠ x ∧
          ∃ ν : Fin 4, shiftSite4D p.1 ν = x ∧ shiftSite4D q.1 ν = x)) := by
      have hside : p.1 = q.1 ∨ (p.1 ≠ x ∧ q.1 ≠ x) := by
        by_cases hpx : p.1 = x
        · left
          have hqx : q.1 = x := by
            have h3 : decide (q.1 = x) = true := by rw [← hc2]; exact decide_eq_true hpx
            exact of_decide_eq_true h3
          exact hpx.trans hqx.symm
        · right
          refine ⟨hpx, fun hqx ↦ hpx ?_⟩
          have h3 : decide (p.1 = x) = true := by rw [hc2]; exact decide_eq_true hqx
          exact of_decide_eq_true h3
      rcases hp' with ⟨ha, hpa⟩ | ⟨hb, hpb⟩ <;> rcases hq' with ⟨ha', hqa⟩ | ⟨hb', hqb⟩
      · rw [ite_eq_left ha, ite_eq_left ha'] at hc1
        refine ⟨ha.trans ha'.symm, hc1, ?_⟩
        rcases hside with h | ⟨hpx, hqx⟩
        · exact Or.inl h
        · refine Or.inr ⟨hpx, hqx, p.2.1.2, hpa.resolve_left hpx, ?_⟩
          rw [hc1]
          exact hqa.resolve_left hqx
      · have hne : q.2.1.1 ≠ μ := fun h ↦ hql.ne (h.trans hb'.symm)
        rw [ite_eq_left ha, ite_eq_right hne] at hc1
        exact absurd (lt_of_lt_of_eq hpl hc1)
          (lt_asymm (lt_of_lt_of_eq hql (hb'.trans ha.symm)))
      · have hne : p.2.1.1 ≠ μ := fun h ↦ hpl.ne (h.trans hb.symm)
        rw [ite_eq_right hne, ite_eq_left ha'] at hc1
        exact absurd (lt_of_lt_of_eq hql hc1.symm)
          (lt_asymm (lt_of_lt_of_eq hpl (hb.trans ha'.symm)))
      · have hne : p.2.1.1 ≠ μ := fun h ↦ hpl.ne (h.trans hb.symm)
        have hne' : q.2.1.1 ≠ μ := fun h ↦ hql.ne (h.trans hb'.symm)
        rw [ite_eq_right hne, ite_eq_right hne'] at hc1
        refine ⟨hc1, hb.trans hb'.symm, ?_⟩
        rcases hside with h | ⟨hpx, hqx⟩
        · exact Or.inl h
        · refine Or.inr ⟨hpx, hqx, p.2.1.1, hpb.resolve_left hpx, ?_⟩
          rw [hc1]
          exact hqb.resolve_left hqx
    obtain ⟨h1, h2, h3⟩ := hplane
    have hsite : p.1 = q.1 := by
      rcases h3 with h | ⟨-, -, ν, hpν, hqν⟩
      · exact h
      · exact shiftSite4D_injective ν (hpν.trans hqν.symm)
    exact Prod.ext hsite (Subtype.ext (Prod.ext h1 h2))
  calc (starSet4 (x, μ)).card
      ≤ ((Finset.univ.erase μ) ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card_of_injOn c hmaps hinj
    _ = (4 - 1) * 2 := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
          Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
    _ = 6 := by norm_num

end Count

/-! ## Section 9. The rate under Wilson's weight with the six squares -/

section Six

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ a, NeZero (N a)] {d : ℕ}

/-- **The rate under Wilson's weight.** For `β ≥ 0`, `S ≥ 0` and `|s| ≤ S`: the one-link mean
under the weight `exp (β s)` of a square has the operator norm at most `1 - exp (-(12 β S))`,
when the Haar integral of every entry of `ρ` is zero. -/
theorem opNorm_linkMean4_wilson_le_six {s : G → ℝ} (hs : Continuous s) {β S : ℝ} (hβ : 0 ≤ β)
    (hS0 : 0 ≤ S) (hS : ∀ g, |s g| ≤ S) (R : ContUnitaryRep G d)
    (hρ0 : ∀ i j, ∫ x, R.ρ x i j ∂(probHaar G) = 0) (e : Link4D N) (V : Link4D N → G) :
    ‖linkMean4 G (fun g ↦ Real.exp (β * s g)) R.ρ e V‖ ≤ 1 - Real.exp (-(12 * β * S)) := by
  have h := opNorm_linkMean4_wilson_le G hs hβ hS R hρ0 e V
  have hx0 : 0 ≤ Real.exp (-(2 * β * S)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(2 * β * S)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ hS0])
  have h6 : Real.exp (-(2 * β * S)) ^ 6 ≤ Real.exp (-(2 * β * S)) ^ (starSet4 e).card :=
    pow_le_pow_of_le_one hx0 hx1 (card_starSet4_le_six e)
  have h12 : Real.exp (-(2 * β * S)) ^ 6 = Real.exp (-(12 * β * S)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h12] at h6
  linarith

end Six

end
end Aperanton.MeanOfAWordOfMutuallyFreeLinksOfTheTorusAndARateForEveryCompactGroup4D
