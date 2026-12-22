/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D

/-!
# A trial vector bounds the excited trace of the Gram slice at the time two

Namespace `Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D`.

`T` is the Gram slice of a truncation (the transfer matrix of the slice `M` at the degree `K`),
`Λ` its largest eigenvalue, and `normTrace G M R β K 2 = (∑ λ_i²) / Λ²` is one plus the excited
trace at the time two. For a vector `v` of mode space with `q = v · T v > 0` put `t = T v` and

  `T_v = T - t tᵀ / q`,

the Gram slice with the trial vector projected out (`T_v v = 0`). In the text `deflate T v` is
`T_v`, `deflatedSq T v = tr (T²) - 2 (t · T t) / q + ((t · t) / q)²` is `tr (T_v²)`, the sum of
the squares of the entries of `T_v`, and `trialBound T v = tr (T_v²) (q / (t · t))²`.

* `form_le_of_eigenvalues_le`, `mulVec_sq_le_of_eigenvalues`: for a real symmetric matrix `A`
  with no eigenvalue above `b`, `v · A v ≤ b (v · v)`; with every eigenvalue in `[0, b]`,
  `(A v) · (A v) ≤ b (v · A v)`.
* `sum_sq_sub_sq_le_deflatedSq`: THE DEFLATION AT THE TIME TWO. For a real symmetric matrix with
  no eigenvalue above `b` and a vector `v` with `v · A v > 0`:
  `∑ λ_i² - b² ≤ tr (A_v²)`. The proof uses no ordering of the eigenvalues:
  `2 (t · A t) / q - ((t · t) / q)² ≤ 2 b a - a² ≤ b²` with `a = (t · t) / q`.
* `sum_sq_deflate`, `deflatedSq_nonneg`: `tr (A_v²)` is the sum of the squares of the entries of
  `A_v`.
* `exists_unit_eigenvector`, `trialBound_of_eigenvector`: at a unit eigenvector of the eigenvalue
  `b > 0`, `trialBound A v = (tr (A²) - b²) / b²`.
* `mulVec_sq_le_gramTopEig_mul`: THE TOP EIGENVALUE FROM A TRIAL VECTOR,
  `(T v) · (T v) ≤ Λ (v · T v)`.
* `normTrace_two_sub_one_le_trialBound`: THE EXCITED TRACE AT THE TIME TWO FROM A TRIAL VECTOR.
  For every group, representation, coupling `β ≥ 0`, slice, truncation and every `v` with
  `v · T v > 0`: `normTrace 2 - 1 ≤ tr (T_v²) (q / (t · t))²`.
* `normTrace_two_le_polyPartition4D_mul_sq`: `normTrace 2 ≤ Z_K(2 × M) (q / (t · t))²`, with
  `Z_K(2 × M)` the truncated partition function of the time two over the slice.
* `exists_trialBound_eq_excited_trace`: THE BOUND IS ATTAINED. Some `v` with `v · T v > 0` has
  `trialBound T v = normTrace 2 - 1`.
* `swapDefect4D_two_le_of_eventually_trialBound_le`,
  `eventually_exists_trialBound_le_of_swapDefect4D_two_le`: THE BOX OF THE SIDE TWO AND THE
  TRIAL VECTORS OF THE SLICE `4³`. If for every large truncation some trial vector has
  `trialBound ≤ ε`, the box of the side two reads at most `2 ε`; if the box of the side two
  reads at most `a`, then for every `ε > 0` and every large truncation some trial vector has
  `trialBound ≤ exp (a + ε) - 1`.
* `su2_first_rung_of_trial_vectors`: THE FIRST RUNG OF SU(2) FROM TRIAL VECTORS OF THE SLICE
  `4³`. For `0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`: if for every large truncation
  some trial vector has `trialBound ≤ exp (1 / 90) - 1` at `x₁`, the coupling `x₁` has a cold box
  and for every large `M`, `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700` with `A(x₀; M) ≤ 1 / 700`.

The field it supplies: `hev` of `su2_first_rung_of_normTrace`, hence `h2` of
`su2_first_rung_of_side_two`.
-/

set_option autoImplicit false

open Filter Matrix

namespace Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.TraceRung

noncomputable section

section Mat

variable {I : Type*} [Fintype I]

/-! ## Section 1. A real symmetric matrix and a trial vector -/

/-- The spectral coordinates `w = Uᵀ v` of a vector: its square, its form and the square of its
image as sums over the eigenvalues. -/
private lemma spectral_forms [DecidableEq I] {A : Matrix I I ℝ} (h : A.IsHermitian)
    (v : I → ℝ) :
    ∃ w : I → ℝ, v ⬝ᵥ v = ∑ i, w i ^ 2 ∧
      v ⬝ᵥ A *ᵥ v = ∑ i, h.eigenvalues i * w i ^ 2 ∧
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ∑ i, h.eigenvalues i ^ 2 * w i ^ 2 := by
  let U : Matrix I I ℝ := h.eigenvectorUnitary.1
  have he : A = U * diagonal h.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      h.spectral_theorem
  have hu : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.eigenvectorUnitary.2).2
  have hu' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.eigenvectorUnitary.2).1
  have hAv : A *ᵥ v = U *ᵥ (diagonal h.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
    conv_lhs => rw [he]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨Uᵀ *ᵥ v, ?_, ?_, ?_⟩
  · have hn : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu,
        one_mulVec]
    rw [← hn]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [hAv, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [hAv, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu', one_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For a real symmetric matrix with no eigenvalue above `b`: `v · A v ≤ b (v · v)`. -/
theorem form_le_of_eigenvalues_le [DecidableEq I] {A : Matrix I I ℝ} (h : A.IsHermitian)
    {b : ℝ} (hmax : ∀ i, h.eigenvalues i ≤ b) (v : I → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ b * (v ⬝ᵥ v) := by
  obtain ⟨w, h0, h1, -⟩ := spectral_forms h v
  rw [h0, h1, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (w i))

/-- For a real symmetric matrix with every eigenvalue in `[0, b]`:
`(A v) · (A v) ≤ b (v · A v)`. -/
theorem mulVec_sq_le_of_eigenvalues [DecidableEq I] {A : Matrix I I ℝ} (h : A.IsHermitian)
    {b : ℝ} (h0 : ∀ i, 0 ≤ h.eigenvalues i) (hmax : ∀ i, h.eigenvalues i ≤ b) (v : I → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ b * (v ⬝ᵥ A *ᵥ v) := by
  obtain ⟨w, -, h1, h2⟩ := spectral_forms h v
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h3 : h.eigenvalues i * h.eigenvalues i ≤ b * h.eigenvalues i :=
    mul_le_mul_of_nonneg_right (hmax i) (h0 i)
  calc h.eigenvalues i ^ 2 * w i ^ 2 = h.eigenvalues i * h.eigenvalues i * w i ^ 2 := by ring
    _ ≤ b * h.eigenvalues i * w i ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (w i))
    _ = b * (h.eigenvalues i * w i ^ 2) := by ring

/-- If the form of `v` is positive, the image `A v` is not zero. -/
theorem dotProduct_mulVec_self_pos {A : Matrix I I ℝ} {v : I → ℝ} (hq : 0 < v ⬝ᵥ A *ᵥ v) :
    0 < (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  generalize A *ᵥ v = t at hq ⊢
  have h0 : 0 ≤ ∑ i, t i * t i := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (t i)
  rcases h0.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hti : ∀ i, t i = 0 := fun i ↦
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg (t j))).mp heq.symm i (Finset.mem_univ i))
    have hq0 : ∑ i, v i * t i = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hti i, mul_zero]
    have hq' : 0 < ∑ i, v i * t i := hq
    rw [hq0] at hq'
    exact lt_irrefl _ hq'

/-- The matrix with the trial vector projected out: `A_v = A - (A v)(A v)ᵀ / (v · A v)`. -/
def deflate (A : Matrix I I ℝ) (v : I → ℝ) : Matrix I I ℝ :=
  fun i j ↦ A i j - (A *ᵥ v) i * (A *ᵥ v) j / (v ⬝ᵥ A *ᵥ v)

/-- `tr (A_v²)` in the trial vector: `tr (A²) - 2 (t · A t) / q + ((t · t) / q)²`,
`t = A v`, `q = v · A v`. -/
def deflatedSq (A : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  (A * A).trace - 2 * ((A *ᵥ v) ⬝ᵥ A *ᵥ (A *ᵥ v)) / (v ⬝ᵥ A *ᵥ v) +
    ((A *ᵥ v) ⬝ᵥ (A *ᵥ v) / (v ⬝ᵥ A *ᵥ v)) ^ 2

/-- The bound of the excited trace at the time two from the trial vector `v`:
`tr (A_v²) (q / (t · t))²`. -/
def trialBound (A : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  deflatedSq A v * ((v ⬝ᵥ A *ᵥ v) / ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))) ^ 2

/-- **`tr (A_v²)` is the sum of the squares of the entries of `A_v`.** -/
theorem sum_sq_deflate {A : Matrix I I ℝ} (h : A.IsHermitian) (v : I → ℝ) :
    ∑ i, ∑ j, deflate A v i j ^ 2 = deflatedSq A v := by
  have hsym : ∀ i j, A j i = A i j := fun i j ↦ by
    have h1 := h.apply i j
    simpa using h1
  have L1 : (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym i j, sq]
  have L2 : ∀ t : I → ℝ, t ⬝ᵥ A *ᵥ t = ∑ i, ∑ j, A i j * (t i * t j) := by
    intro t
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have L3 : ∀ t : I → ℝ, (t ⬝ᵥ t) ^ 2 = ∑ i, ∑ j, (t i * t j) ^ 2 := by
    intro t
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ i j, deflate A v i j ^ 2 =
      A i j ^ 2 - 2 * (v ⬝ᵥ A *ᵥ v)⁻¹ * (A i j * ((A *ᵥ v) i * (A *ᵥ v) j)) +
        (v ⬝ᵥ A *ᵥ v)⁻¹ ^ 2 * ((A *ᵥ v) i * (A *ᵥ v) j) ^ 2 := by
    intro i j
    change (A i j - (A *ᵥ v) i * (A *ᵥ v) j / (v ⬝ᵥ A *ᵥ v)) ^ 2 = _
    rw [div_eq_mul_inv]
    ring
  calc ∑ i, ∑ j, deflate A v i j ^ 2
      = ∑ i, ∑ j, (A i j ^ 2 -
          2 * (v ⬝ᵥ A *ᵥ v)⁻¹ * (A i j * ((A *ᵥ v) i * (A *ᵥ v) j)) +
          (v ⬝ᵥ A *ᵥ v)⁻¹ ^ 2 * ((A *ᵥ v) i * (A *ᵥ v) j) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = (∑ i, ∑ j, A i j ^ 2) -
          2 * (v ⬝ᵥ A *ᵥ v)⁻¹ * (∑ i, ∑ j, A i j * ((A *ᵥ v) i * (A *ᵥ v) j)) +
          (v ⬝ᵥ A *ᵥ v)⁻¹ ^ 2 * ∑ i, ∑ j, ((A *ᵥ v) i * (A *ᵥ v) j) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = deflatedSq A v := by
        rw [← L1, ← L2 (A *ᵥ v), ← L3 (A *ᵥ v)]
        unfold deflatedSq
        simp only [div_eq_mul_inv]
        ring

/-- `tr (A_v²)` is not negative. -/
theorem deflatedSq_nonneg {A : Matrix I I ℝ} (h : A.IsHermitian) (v : I → ℝ) :
    0 ≤ deflatedSq A v := by
  rw [← sum_sq_deflate h v]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- **The deflation at the time two.** For a real symmetric matrix with no eigenvalue above `b`
and a vector `v` with `v · A v > 0`: `∑ λ_i² - b² ≤ tr (A_v²)`. -/
theorem sum_sq_sub_sq_le_deflatedSq [DecidableEq I] {A : Matrix I I ℝ} (h : A.IsHermitian)
    {b : ℝ} (hmax : ∀ i, h.eigenvalues i ≤ b) (v : I → ℝ) (hq : 0 < v ⬝ᵥ A *ᵥ v) :
    (∑ i, h.eigenvalues i ^ 2) - b ^ 2 ≤ deflatedSq A v := by
  have htr : (A * A).trace = ∑ i, h.eigenvalues i ^ 2 := by
    have h2 := Aperanton.trace_pow_eq_sum_eigenvalues_pow A h 2
    rw [sq] at h2
    exact h2
  have h3 : (A *ᵥ v) ⬝ᵥ A *ᵥ (A *ᵥ v) ≤ b * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) :=
    form_le_of_eigenvalues_le h hmax (A *ᵥ v)
  have key : ∀ S q tt c B : ℝ, 0 < q → c ≤ B * tt →
      S - B ^ 2 ≤ S - 2 * c / q + (tt / q) ^ 2 := by
    intro S q tt c B hq' hc
    have h1 : c / q ≤ B * (tt / q) := by
      have h2 := mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hq'.le)
      calc c / q = c * q⁻¹ := div_eq_mul_inv c q
        _ ≤ B * tt * q⁻¹ := h2
        _ = B * (tt / q) := by rw [div_eq_mul_inv, mul_assoc]
    have e : 2 * c / q = 2 * (c / q) := mul_div_assoc 2 c q
    rw [e]
    nlinarith [sq_nonneg (B - tt / q)]
  unfold deflatedSq
  rw [htr]
  exact key _ _ _ _ _ hq h3

/-- A unit eigenvector of each eigenvalue of a real symmetric matrix. -/
theorem exists_unit_eigenvector [DecidableEq I] {A : Matrix I I ℝ} (h : A.IsHermitian)
    (i₀ : I) : ∃ v : I → ℝ, A *ᵥ v = h.eigenvalues i₀ • v ∧ v ⬝ᵥ v = 1 := by
  let U : Matrix I I ℝ := h.eigenvectorUnitary.1
  have hu' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.eigenvectorUnitary.2).1
  refine ⟨fun j ↦ U j i₀, h.mulVec_eigenvectorBasis i₀, ?_⟩
  have h1 := congrFun (congrFun hu' i₀) i₀
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
  exact h1

/-- **At a unit eigenvector of the eigenvalue `b > 0` the trial bound is
`(tr (A²) - b²) / b²`.** -/
theorem trialBound_of_eigenvector {A : Matrix I I ℝ} {b : ℝ} (hb : 0 < b) {v : I → ℝ}
    (hv : A *ᵥ v = b • v) (hn : v ⬝ᵥ v = 1) :
    0 < v ⬝ᵥ A *ᵥ v ∧ trialBound A v = ((A * A).trace - b ^ 2) / b ^ 2 := by
  have h1 : v ⬝ᵥ A *ᵥ v = b := by
    rw [hv, dotProduct_smul, hn, smul_eq_mul, mul_one]
  have h2 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = b ^ 2 := by
    rw [hv, dotProduct_smul, smul_dotProduct, hn]
    simp only [smul_eq_mul]
    ring
  have h3 : (A *ᵥ v) ⬝ᵥ A *ᵥ (A *ᵥ v) = b ^ 3 := by
    rw [hv, mulVec_smul, hv, dotProduct_smul, dotProduct_smul, smul_dotProduct, hn]
    simp only [smul_eq_mul]
    ring
  refine ⟨by rw [h1]; exact hb, ?_⟩
  have hb' : b ≠ 0 := hb.ne'
  unfold trialBound deflatedSq
  rw [h1, h2, h3]
  field_simp
  ring

end Mat

/-- Real arithmetic of the two bounds: `(1 / Λ)² ≤ (q / tt)²` from `tt ≤ Λ q`. -/
private lemma inv_sq_le_ratio_sq {Λ q tt : ℝ} (hΛ : 0 < Λ) (htt : 0 < tt) (ha : tt ≤ Λ * q) :
    (1 / Λ) ^ 2 ≤ (q / tt) ^ 2 := by
  have h3 : 1 / Λ ≤ q / tt := by
    rw [le_div_iff₀ htt, one_div, inv_mul_eq_div, div_le_iff₀ hΛ]
    calc tt ≤ Λ * q := ha
      _ = q * Λ := mul_comm _ _
  exact pow_le_pow_left₀ (by positivity) h3 2

/-- Real arithmetic of the excited trace: from `S - Λ² ≤ D` and `tt ≤ Λ q`. -/
private lemma excited_le_of_reals {S Λ D q tt : ℝ} (hΛ : 0 < Λ) (htt : 0 < tt)
    (hnn : 0 ≤ S / Λ ^ 2 - 1) (hb : S - Λ ^ 2 ≤ D) (ha : tt ≤ Λ * q) :
    S / Λ ^ 2 - 1 ≤ D * (q / tt) ^ 2 := by
  have hΛ2 : 0 < Λ ^ 2 := pow_pos hΛ 2
  have h1 : S / Λ ^ 2 - 1 = (S - Λ ^ 2) / Λ ^ 2 := by rw [sub_div, div_self hΛ2.ne']
  have h2 : Λ ^ 2 ≤ S := (one_le_div hΛ2).mp (by linarith)
  have hD0 : 0 ≤ D := by linarith
  have h4 := inv_sq_le_ratio_sq hΛ htt ha
  calc S / Λ ^ 2 - 1 = (S - Λ ^ 2) / Λ ^ 2 := h1
    _ = (S - Λ ^ 2) * (1 / Λ) ^ 2 := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ D * (1 / Λ) ^ 2 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ D * (q / tt) ^ 2 := mul_le_mul_of_nonneg_left h4 hD0

section Slice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The Gram slice of a truncation -/

/-- **The top eigenvalue from a trial vector**: `(T v) · (T v) ≤ Λ (v · T v)`. -/
theorem mulVec_sq_le_gramTopEig_mul (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (v : SliceMode M d K → ℝ) :
    (gramSlice G M R β (K := K) *ᵥ v) ⬝ᵥ (gramSlice G M R β (K := K) *ᵥ v) ≤
      gramTopEig G M R β K * (v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  exact mulVec_sq_le_of_eigenvalues (gramSlice_isHermitian G M R β (K := K))
    (fun i ↦ gramEig_nonneg G M R β K i) (fun i ↦ gramEig_le_top G M R β K i) v

omit [T2Space G] [SecondCountableTopology G] in
/-- The trace of the square of the Gram slice is the sum of the squares of its eigenvalues. -/
theorem trace_mul_self_eq_sum_gramEig_sq (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    (gramSlice G M R β (K := K) * gramSlice G M R β (K := K)).trace =
      ∑ i, gramEig G M R β K i ^ 2 := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  have h2 := Aperanton.trace_pow_eq_sum_eigenvalues_pow _
    (gramSlice_isHermitian G M R β (K := K)) 2
  rw [sq] at h2
  exact h2

/-- **The excited trace at the time two from a trial vector.** For a coupling `β ≥ 0`, a slice,
a truncation and a vector `v` of mode space with `v · T v > 0`:
`normTrace 2 - 1 ≤ tr (T_v²) (q / (t · t))²`. -/
theorem normTrace_two_sub_one_le_trialBound {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (v : SliceMode M d K → ℝ)
    (hq : 0 < v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) :
    normTrace G M R β K 2 - 1 ≤ trialBound (gramSlice G M R β (K := K)) v := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hlam := gramTopEig_pos G R hβ M K
  have hnn := (normTrace_facts G R hβ M K 2).1
  have hb : (∑ i, gramEig G M R β K i ^ 2) - gramTopEig G M R β K ^ 2 ≤
      deflatedSq (gramSlice G M R β (K := K)) v :=
    sum_sq_sub_sq_le_deflatedSq (gramSlice_isHermitian G M R β (K := K))
      (fun i ↦ gramEig_le_top G M R β K i) v hq
  have ha := mulVec_sq_le_gramTopEig_mul G M R β K v
  have htt := dotProduct_mulVec_self_pos hq
  have hnt : normTrace G M R β K 2 =
      (∑ i, gramEig G M R β K i ^ 2) / gramTopEig G M R β K ^ 2 := rfl
  rw [hnt] at hnn ⊢
  unfold trialBound
  exact excited_le_of_reals hlam htt hnn hb ha

/-- **The normalised trace at the time two from the truncated partition function of the time
two.** `normTrace 2 ≤ Z_K(2 × M) (q / (t · t))²`. -/
theorem normTrace_two_le_polyPartition4D_mul_sq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (v : SliceMode M d K → ℝ)
    (hq : 0 < v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) :
    normTrace G M R β K 2 ≤
      polyPartition4D G R β K (cons4 2 M) *
        ((v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) /
          ((gramSlice G M R β (K := K) *ᵥ v) ⬝ᵥ (gramSlice G M R β (K := K) *ᵥ v))) ^ 2 := by
  have hlam := gramTopEig_pos G R hβ M K
  have ha := mulVec_sq_le_gramTopEig_mul G M R β K v
  have htt := dotProduct_mulVec_self_pos hq
  have hZ : polyPartition4D G R β K (cons4 2 M) = ∑ i, gramEig G M R β K i ^ 2 :=
    polyPartition4D_eq_sum_gramEig G R (K := K) hβ M 2 two_pos
  have hS : 0 ≤ ∑ i, gramEig G M R β K i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h4 := inv_sq_le_ratio_sq hlam htt ha
  have hnt : normTrace G M R β K 2 =
      (∑ i, gramEig G M R β K i ^ 2) / gramTopEig G M R β K ^ 2 := rfl
  rw [hnt, hZ]
  calc (∑ i, gramEig G M R β K i ^ 2) / gramTopEig G M R β K ^ 2
      = (∑ i, gramEig G M R β K i ^ 2) * (1 / gramTopEig G M R β K) ^ 2 := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hS

/-- **The bound is attained.** Some vector `v` of mode space with `v · T v > 0` has
`trialBound T v = normTrace 2 - 1`: a unit eigenvector of the largest eigenvalue. -/
theorem exists_trialBound_eq_excited_trace {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    ∃ v : SliceMode M d K → ℝ, 0 < v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v ∧
      trialBound (gramSlice G M R β (K := K)) v = normTrace G M R β K 2 - 1 := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  obtain ⟨v, hv, hn⟩ := exists_unit_eigenvector (gramSlice_isHermitian G M R β (K := K)) i₀
  have hv' : gramSlice G M R β (K := K) *ᵥ v = gramTopEig G M R β K • v := by
    rw [hv]
    exact congrArg (· • v) hi₀
  obtain ⟨hq, he⟩ := trialBound_of_eigenvector hlam hv' hn
  refine ⟨v, hq, ?_⟩
  have hnt : normTrace G M R β K 2 =
      (∑ i, gramEig G M R β K i ^ 2) / gramTopEig G M R β K ^ 2 := rfl
  rw [he, trace_mul_self_eq_sum_gramEig_sq G M R β K, hnt, sub_div,
    div_self (pow_pos hlam 2).ne']

/-! ## Section 3. The box of the side two and the first rung -/

/-- **The box of the side two from trial vectors of the slice `4³`.** For the plaquette function
of a representation and a coupling `β ≥ 0`: if for every large truncation some vector `v` of the
mode space of the slice `4³` with `v · T v > 0` has `trialBound T v ≤ ε`, the box of the side two
reads at most `2 ε`. -/
theorem swapDefect4D_two_le_of_eventually_trialBound_le {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ}
    (hev : ∀ᶠ K : ℕ in atTop, ∃ v : SliceMode (fun _ : Fin 3 ↦ 2 * 2) d K → ℝ,
      0 < v ⬝ᵥ gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K) *ᵥ v ∧
        trialBound (gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K)) v ≤ ε) :
    swapDefect4D G (charPlaq G R) β 2 ≤ 2 * ε := by
  refine swapDefect4D_le_two_mul_of_eventually_excited_le G R hβ 2 ?_
  filter_upwards [hev] with K hK
  obtain ⟨v, hq, hle⟩ := hK
  exact le_trans
    (normTrace_two_sub_one_le_trialBound G R hβ (fun _ : Fin 3 ↦ 2 * 2) K v hq) hle

/-- **The converse with a margin.** If the box of the side two reads at most `a` at a coupling
`β ≥ 0`, then for every `ε > 0` and every large truncation some vector `v` of the mode space of
the slice `4³` with `v · T v > 0` has `trialBound T v ≤ exp (a + ε) - 1`. -/
theorem eventually_exists_trialBound_le_of_swapDefect4D_two_le {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {a ε : ℝ} (hε : 0 < ε)
    (hA : swapDefect4D G (charPlaq G R) β 2 ≤ a) :
    ∀ᶠ K : ℕ in atTop, ∃ v : SliceMode (fun _ : Fin 3 ↦ 2 * 2) d K → ℝ,
      0 < v ⬝ᵥ gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K) *ᵥ v ∧
        trialBound (gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K)) v ≤
          Real.exp (a + ε) - 1 := by
  filter_upwards [eventually_normTrace_le_exp_of_swapDefect4D_le G R hβ 2 hε hA] with K hK
  obtain ⟨v, hq, he⟩ :=
    exists_trialBound_eq_excited_trace G R hβ (fun _ : Fin 3 ↦ 2 * 2) K
  refine ⟨v, hq, ?_⟩
  rw [he]
  linarith

end Slice

/-- **The first rung of SU(2) from trial vectors of the slice `4³`.** For `0 < x₀ ≤ 241 / 2000`
and `x₁ = carrierTwoLoopStep x₀`: if for every large truncation some vector `v` of the mode space
of the slice `4³` with `v · T v > 0` has `trialBound T v ≤ exp (1 / 90) - 1` at `x₁`, the coupling
`x₁` has a cold box, and there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the
side `M` at `x₀` reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_trial_vectors {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hev : ∀ᶠ K : ℕ in atTop, ∃ v,
      0 < v ⬝ᵥ gramSlice SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (K := K) *ᵥ v ∧
        trialBound (gramSlice SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (K := K)) v ≤
          Real.exp (1 / 90) - 1) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  refine su2_first_rung_of_normTrace hx₀ hx₀' ?_
  filter_upwards [hev] with K hK
  obtain ⟨v, hq, hle⟩ := hK
  have h := normTrace_two_sub_one_le_trialBound SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) K v hq
  linarith

end

end Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D
