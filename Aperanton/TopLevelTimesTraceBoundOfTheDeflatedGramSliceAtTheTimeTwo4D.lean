/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D

/-!
# The top level times the trace of the deflated Gram slice at the time two

Namespace `Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D`.

`T` is the Gram slice of a truncation, `v` a vector of mode space with `q = v · T v > 0`,
`t = T v` and `T_v = T - t tᵀ / q` (`deflate T v` of root 1967). For a vector `w` of mode space
its lifted wave is `F_w = ∑ w_Γ φ_Γ`, with `φ_Γ` the features of the slice (`avgSliceFeat`).

* `dotProduct_deflate_mulVec`, `trace_deflate`, `deflate_isHermitian`: for every matrix,
  `w · T_v w = w · T w - (w · T v)² / q` and `tr T_v = tr T - (t · t) / q`; `T_v` is symmetric
  with `T`.
* `deflate_form_nonneg`: THE DEFLATED FORM IS NOT NEGATIVE. For a symmetric matrix with a form
  that is not negative and `q > 0`: `0 ≤ w · T_v w`, the Cauchy-Schwarz inequality of the form.
* `sum_sq_le_top_mul_trace`, `deflatedSq_le_top_mul_trace`: THE SUM OF THE SQUARES OF THE
  ENTRIES IS AT MOST THE TOP LEVEL TIMES THE TRACE. For a symmetric matrix `B` with
  `0 ≤ w · B w ≤ ρ (w · w)` for every `w`: `∑ B_ij² ≤ ρ tr B`; hence
  `tr (T_v²) ≤ ρ (tr T - (t · t) / q)` when `w · T_v w ≤ ρ (w · w)` for every `w`.
* `dotProduct_gramSlice_mulVec`, `gramSlice_form_nonneg`, `deflate_form_eq_integral`: THE
  READING IN INTEGRALS. `w · T w' = ∫ F_w F_w'` over the slice, so `0 ≤ w · T w` and

    `w · T_v w = ∫ F_w² - (∫ F_w F_v)² / ∫ F_v²`,

  the squared distance, in the square mean of the slice, from the wave `F_w` to the line of the
  trial wave `F_v`.
* `trace_gramSlice_eq_polyPartition4D`: `tr T = Z_K(1 × M)`, the truncated partition function
  of the time one over the slice.
* `normTrace_two_sub_one_le_topTraceBound`: THE EXCITED TRACE AT THE TIME TWO. For every group,
  representation, coupling `β ≥ 0`, slice, truncation, every `v` with `v · T v > 0` and every
  `ρ` with `w · T_v w ≤ ρ (w · w)` for every `w`:
  `normTrace 2 - 1 ≤ ρ (Z_K(1 × M) - (t · t) / q) (q / (t · t))²` (`topTraceBound`).
* `deflate_form_le_of_layer_bound`: FROM THE SLICE TO MODE SPACE. If every continuous function
  `f` of the slice with `∫ f F_v = 0` has `∑_Γ (∫ φ_Γ f)² ≤ ρ ∫ f²`, then
  `w · T_v w ≤ ρ (w · w)` for every `w`. The sum is `∫∫ f(x) L(x, y) f(y)` with
  `L = ∑_Γ φ_Γ ⊗ φ_Γ` the kernel of the layer between two slices: `ρ` is the top level of the
  layer on the waves orthogonal to the trial wave.
* `zeroModeVec`, `liftWave_zeroModeVec`, `gramSlice_mulVec_zeroModeVec`, `zeroModeVec_form_pos`:
  THE ZERO MODE. Its lifted wave is `h`, the square root of the weight of the slice
  (`halfSpat3D`); `q = ∫ h² ≥ 1`, and `(T e₀)_Γ = ∫ φ_Γ h`.
* `normTrace_two_sub_one_le_of_layer_bound`: with the zero mode, the excited trace at the time
  two from a bound of the layer on the waves orthogonal to `h`.
* `swapDefect4D_two_le_of_eventually_topTraceBound_le`, `su2_first_rung_of_top_and_trace`,
  `su2_first_rung_of_layer_bound`: the box of the side two reads at most `2 ε` when, for every
  large truncation, some `v` and `ρ` of the slice `4³` have `topTraceBound ≤ ε`; for SU(2),
  `0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`, with `ε = exp (1 / 90) - 1` at `x₁`,
  the coupling `x₁` has a cold box and for every large `M`, `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`
  with `A(x₀; M) ≤ 1 / 700`; the same from a bound of the layer on the waves orthogonal to `h`.

The field it supplies: `hev` of `su2_first_rung_of_trial_vectors` (root 1967).
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D
open Aperanton.TraceRung

noncomputable section

section Mat

variable {I : Type*} [Fintype I]

/-! ## Section 1. The deflated matrix: its form, its trace, its entries -/

private lemma rankOne_mulVec (A : Matrix I I ℝ) (t : I → ℝ) (c : ℝ) (w : I → ℝ) (i : I) :
    ((fun i j ↦ A i j - t i * t j * c : Matrix I I ℝ) *ᵥ w) i =
      (A *ᵥ w) i - t i * c * (t ⬝ᵥ w) := by
  simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rankOne_form (A : Matrix I I ℝ) (t : I → ℝ) (c : ℝ) (w : I → ℝ) :
    w ⬝ᵥ (fun i j ↦ A i j - t i * t j * c : Matrix I I ℝ) *ᵥ w =
      w ⬝ᵥ A *ᵥ w - (w ⬝ᵥ t) ^ 2 * c := by
  have h1 : (fun i j ↦ A i j - t i * t j * c : Matrix I I ℝ) *ᵥ w =
      A *ᵥ w - (c * (t ⬝ᵥ w)) • t := by
    funext i
    rw [rankOne_mulVec A t c w i]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm t w]
  ring

private lemma rankOne_trace (A : Matrix I I ℝ) (t : I → ℝ) (c : ℝ) :
    Matrix.trace (fun i j ↦ A i j - t i * t j * c : Matrix I I ℝ) = A.trace - t ⬝ᵥ t * c := by
  change ∑ i, (A i i - t i * t i * c) = ∑ i, A i i - (∑ i, t i * t i) * c
  rw [Finset.sum_sub_distrib, Finset.sum_mul]

private lemma deflate_eq (A : Matrix I I ℝ) (v : I → ℝ) :
    deflate A v =
      fun i j ↦ A i j - (A *ᵥ v) i * (A *ᵥ v) j * (v ⬝ᵥ A *ᵥ v)⁻¹ := by
  funext i j
  change A i j - (A *ᵥ v) i * (A *ᵥ v) j / (v ⬝ᵥ A *ᵥ v) = _
  rw [div_eq_mul_inv]

/-- The form of the deflated matrix: `w · A_v w = w · A w - (w · A v)² / (v · A v)`. -/
theorem dotProduct_deflate_mulVec (A : Matrix I I ℝ) (v w : I → ℝ) :
    w ⬝ᵥ deflate A v *ᵥ w = w ⬝ᵥ A *ᵥ w - (w ⬝ᵥ A *ᵥ v) ^ 2 / (v ⬝ᵥ A *ᵥ v) := by
  rw [deflate_eq, rankOne_form, div_eq_mul_inv]

/-- The trace of the deflated matrix: `tr A_v = tr A - (A v) · (A v) / (v · A v)`. -/
theorem trace_deflate (A : Matrix I I ℝ) (v : I → ℝ) :
    (deflate A v).trace = A.trace - (A *ᵥ v) ⬝ᵥ (A *ᵥ v) / (v ⬝ᵥ A *ᵥ v) := by
  rw [deflate_eq, rankOne_trace, div_eq_mul_inv]

/-- The deflated matrix of a symmetric matrix is symmetric. -/
theorem deflate_isHermitian {A : Matrix I I ℝ} (h : A.IsHermitian) (v : I → ℝ) :
    (deflate A v).IsHermitian := by
  ext i j
  have hji : A j i = A i j := by
    have h1 := h.apply i j
    simpa using h1
  simp only [conjTranspose_apply, star_trivial]
  change A j i - (A *ᵥ v) j * (A *ᵥ v) i / (v ⬝ᵥ A *ᵥ v) =
    A i j - (A *ᵥ v) i * (A *ᵥ v) j / (v ⬝ᵥ A *ᵥ v)
  rw [hji, mul_comm ((A *ᵥ v) j)]

/-- **The deflated form is not negative.** For a symmetric matrix whose form is not negative and
a vector `v` with `v · A v > 0`: `0 ≤ w · A_v w` for every `w`; it is the form of `A` at
`w - s v` with `s = (w · A v) / (v · A v)`. -/
theorem deflate_form_nonneg {A : Matrix I I ℝ} (h : A.IsHermitian)
    (hpos : ∀ u : I → ℝ, 0 ≤ u ⬝ᵥ A *ᵥ u) {v : I → ℝ} (hq : 0 < v ⬝ᵥ A *ᵥ v) (w : I → ℝ) :
    0 ≤ w ⬝ᵥ deflate A v *ᵥ w := by
  have hT : Aᵀ = A := by
    have h1 := h.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hsymm : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hq' : v ⬝ᵥ A *ᵥ v ≠ 0 := hq.ne'
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (v ⬝ᵥ A *ᵥ v) = w ⬝ᵥ A *ᵥ v :=
    ⟨w ⬝ᵥ A *ᵥ v / (v ⬝ᵥ A *ᵥ v), div_mul_cancel₀ _ hq'⟩
  have h0 := hpos (w - s • v)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsymm] at h0
  have h3 : s * (s * (v ⬝ᵥ A *ᵥ v)) = s * (w ⬝ᵥ A *ᵥ v) := by rw [hs]
  have e : (w ⬝ᵥ A *ᵥ v) ^ 2 / (v ⬝ᵥ A *ᵥ v) = s * (w ⬝ᵥ A *ᵥ v) := by
    rw [div_eq_iff hq', ← hs]
    ring
  rw [dotProduct_deflate_mulVec, e]
  linarith [h0, h3]

/-- **The sum of the squares of the entries is at most the top level times the trace.** For a
real symmetric matrix `B` with `0 ≤ w · B w ≤ ρ (w · w)` for every `w`: `∑ B_ij² ≤ ρ tr B`. -/
theorem sum_sq_le_top_mul_trace {B : Matrix I I ℝ} (hB : B.IsHermitian)
    (hpos : ∀ w : I → ℝ, 0 ≤ w ⬝ᵥ B *ᵥ w) {ρ : ℝ}
    (hρ : ∀ w : I → ℝ, w ⬝ᵥ B *ᵥ w ≤ ρ * (w ⬝ᵥ w)) :
    ∑ i, ∑ j, B i j ^ 2 ≤ ρ * B.trace := by
  classical
  have hsym : ∀ i j, B j i = B i j := fun i j ↦ by
    have h1 := hB.apply i j
    simpa using h1
  have L1 : (B * B).trace = ∑ i, ∑ j, B i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym i j, sq]
  have h2 := Aperanton.trace_pow_eq_sum_eigenvalues_pow B hB 2
  rw [sq] at h2
  have h1 := Aperanton.trace_pow_eq_sum_eigenvalues_pow B hB 1
  simp only [pow_one] at h1
  have hμ : ∀ i, 0 ≤ hB.eigenvalues i ∧ hB.eigenvalues i ≤ ρ := by
    intro i
    obtain ⟨u, hu, hn⟩ := exists_unit_eigenvector hB i
    have e : u ⬝ᵥ B *ᵥ u = hB.eigenvalues i := by
      rw [hu, dotProduct_smul, hn, smul_eq_mul, mul_one]
    constructor
    · rw [← e]
      exact hpos u
    · have h3 := hρ u
      rw [e, hn, mul_one] at h3
      exact h3
  rw [← L1, h2, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc hB.eigenvalues i ^ 2 = hB.eigenvalues i * hB.eigenvalues i := sq _
    _ ≤ ρ * hB.eigenvalues i := mul_le_mul_of_nonneg_right (hμ i).2 (hμ i).1

/-- **`tr (A_v²)` is at most the top level of `A_v` times its trace.** For a symmetric matrix
whose form is not negative, a vector `v` with `v · A v > 0` and a number `ρ` with
`w · A_v w ≤ ρ (w · w)` for every `w`: `tr (A_v²) ≤ ρ (tr A - (A v) · (A v) / (v · A v))`. -/
theorem deflatedSq_le_top_mul_trace {A : Matrix I I ℝ} (h : A.IsHermitian)
    (hpos : ∀ u : I → ℝ, 0 ≤ u ⬝ᵥ A *ᵥ u) {v : I → ℝ} (hq : 0 < v ⬝ᵥ A *ᵥ v) {ρ : ℝ}
    (hρ : ∀ w : I → ℝ, w ⬝ᵥ deflate A v *ᵥ w ≤ ρ * (w ⬝ᵥ w)) :
    deflatedSq A v ≤ ρ * (A.trace - (A *ᵥ v) ⬝ᵥ (A *ᵥ v) / (v ⬝ᵥ A *ᵥ v)) := by
  rw [← sum_sq_deflate h v, ← trace_deflate]
  exact sum_sq_le_top_mul_trace (deflate_isHermitian h v) (deflate_form_nonneg h hpos hq) hρ

/-- The bound of the excited trace at the time two from a trial vector `v`, a top level `ρ` of
the deflated matrix and the trace `τ`: `ρ (τ - (t · t) / q) (q / (t · t))²`. -/
def topTraceBound (A : Matrix I I ℝ) (v : I → ℝ) (ρ τ : ℝ) : ℝ :=
  ρ * (τ - (A *ᵥ v) ⬝ᵥ (A *ᵥ v) / (v ⬝ᵥ A *ᵥ v)) *
    ((v ⬝ᵥ A *ᵥ v) / ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))) ^ 2

end Mat

section Slice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The Gram slice: its form in integrals, its trace, the excited trace -/

/-- The lifted wave of a vector of mode space: `F_w = ∑ w_Γ φ_Γ`. -/
def liftWave (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (w : SliceMode M d K → ℝ) (V : Link3D M → G) : ℝ :=
  ∑ Γ, w Γ * avgSliceFeat G R β Γ V

/-- **The form of the Gram slice in integrals**: `w · T w' = ∫ F_w F_w'` over the slice. -/
theorem dotProduct_gramSlice_mulVec (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (w w' : SliceMode M d K → ℝ) :
    w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ w' =
      ∫ V, liftWave G M R β w V * liftWave G M R β w' V ∂(sliceHaar3D G M) := by
  have hc : ∀ Γ Δ : SliceMode M d K, Continuous fun V : Link3D M → G ↦
      w Γ * w' Δ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) := fun Γ Δ ↦
    continuous_const.mul
      ((continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Δ))
  have hi : ∀ Γ Δ : SliceMode M d K, Integrable (fun V : Link3D M → G ↦
      w Γ * w' Δ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V)) (sliceHaar3D G M) :=
    fun Γ Δ ↦ (hc Γ Δ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : ∀ Γ : SliceMode M d K, Integrable (fun V : Link3D M → G ↦
      ∑ Δ, w Γ * w' Δ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V))
      (sliceHaar3D G M) := fun Γ ↦
    (continuous_finsetSum _ fun Δ _ ↦ hc Γ Δ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ w'
      = ∑ Γ, ∑ Δ, w Γ * w' Δ * gramSlice G M R β (K := K) Γ Δ := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Δ _ ↦ by ring
    _ = ∑ Γ, ∑ Δ, ∫ V, w Γ * w' Δ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V)
          ∂(sliceHaar3D G M) := by
        refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Δ _ ↦ ?_
        rw [integral_const_mul]
        rfl
    _ = ∫ V, ∑ Γ, ∑ Δ, w Γ * w' Δ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V)
          ∂(sliceHaar3D G M) := by
        rw [integral_finsetSum _ fun Γ _ ↦ hi2 Γ]
        exact Finset.sum_congr rfl fun Γ _ ↦ (integral_finsetSum _ fun Δ _ ↦ hi Γ Δ).symm
    _ = ∫ V, liftWave G M R β w V * liftWave G M R β w' V ∂(sliceHaar3D G M) := by
        refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
        simp only [liftWave, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Δ _ ↦ by ring

/-- The form of the Gram slice is not negative. -/
theorem gramSlice_form_nonneg (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (u : SliceMode M d K → ℝ) :
    0 ≤ u ⬝ᵥ gramSlice G M R β (K := K) *ᵥ u := by
  rw [dotProduct_gramSlice_mulVec]
  exact integral_nonneg fun V ↦ mul_self_nonneg _

/-- **The deflated form in integrals**: `w · T_v w = ∫ F_w² - (∫ F_w F_v)² / ∫ F_v²`, the squared
distance, in the square mean of the slice, from the wave `F_w` to the line of the trial wave
`F_v`. -/
theorem deflate_form_eq_integral (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (v w : SliceMode M d K → ℝ) :
    w ⬝ᵥ deflate (gramSlice G M R β (K := K)) v *ᵥ w =
      (∫ V, liftWave G M R β w V * liftWave G M R β w V ∂(sliceHaar3D G M)) -
        (∫ V, liftWave G M R β w V * liftWave G M R β v V ∂(sliceHaar3D G M)) ^ 2 /
          ∫ V, liftWave G M R β v V * liftWave G M R β v V ∂(sliceHaar3D G M) := by
  rw [dotProduct_deflate_mulVec, dotProduct_gramSlice_mulVec, dotProduct_gramSlice_mulVec,
    dotProduct_gramSlice_mulVec]

/-- **The trace of the Gram slice is the truncated partition function of the time one over the
slice.** -/
theorem trace_gramSlice_eq_polyPartition4D {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    (gramSlice G M R β (K := K)).trace = polyPartition4D G R β K (cons4 1 M) := by
  let _inst : DecidableEq (SliceMode M d K) := Classical.decEq _
  have h1 := Aperanton.trace_pow_eq_sum_eigenvalues_pow _
    (gramSlice_isHermitian G M R β (K := K)) 1
  rw [pow_one] at h1
  rw [h1]
  exact (polyPartition4D_eq_sum_gramEig G R (K := K) hβ M 1 one_pos).symm

/-- **The excited trace at the time two from a trial vector, a top level of the deflated Gram
slice and the total of the time one.** For a coupling `β ≥ 0`, a slice, a truncation, a vector
`v` of mode space with `v · T v > 0` and a number `ρ` with `w · T_v w ≤ ρ (w · w)` for every `w`:
`normTrace 2 - 1 ≤ ρ (Z_K(1 × M) - (t · t) / q) (q / (t · t))²`. -/
theorem normTrace_two_sub_one_le_topTraceBound {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (v : SliceMode M d K → ℝ)
    (hq : 0 < v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) {ρ : ℝ}
    (hρ : ∀ w : SliceMode M d K → ℝ,
      w ⬝ᵥ deflate (gramSlice G M R β (K := K)) v *ᵥ w ≤ ρ * (w ⬝ᵥ w)) :
    normTrace G M R β K 2 - 1 ≤
      topTraceBound (gramSlice G M R β (K := K)) v ρ
        (polyPartition4D G R β K (cons4 1 M)) := by
  have h1 := normTrace_two_sub_one_le_trialBound G R hβ M K v hq
  have h2 := deflatedSq_le_top_mul_trace (gramSlice_isHermitian G M R β (K := K))
    (gramSlice_form_nonneg G M R β) hq hρ
  rw [trace_gramSlice_eq_polyPartition4D G R hβ M K] at h2
  refine le_trans h1 ?_
  unfold trialBound topTraceBound
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-! ## Section 3. From the slice to mode space, and the zero mode -/

omit [T2Space G] in
/-- The lifted wave is continuous. -/
theorem continuous_liftWave (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (w : SliceMode M d K → ℝ) :
    Continuous (liftWave G M R β w) := by
  unfold liftWave
  exact continuous_finsetSum _ fun Γ _ ↦
    continuous_const.mul (continuous_avgSliceFeat G R β Γ)

/-- The integral of a continuous function of the slice against a lifted wave. -/
theorem integral_mul_liftWave (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (w : SliceMode M d K → ℝ)
    {f : (Link3D M → G) → ℝ} (hf : Continuous f) :
    ∫ V, f V * liftWave G M R β w V ∂(sliceHaar3D G M) =
      ∑ Γ, w Γ * ∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M) := by
  have hi : ∀ Γ : SliceMode M d K, Integrable (fun V : Link3D M → G ↦
      w Γ * (avgSliceFeat G R β Γ V * f V)) (sliceHaar3D G M) := fun Γ ↦
    (continuous_const.mul
      ((continuous_avgSliceFeat G R β Γ).mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ V, f V * liftWave G M R β w V ∂(sliceHaar3D G M)
      = ∫ V, ∑ Γ, w Γ * (avgSliceFeat G R β Γ V * f V) ∂(sliceHaar3D G M) := by
        refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
        simp only [liftWave, Finset.mul_sum]
        exact Finset.sum_congr rfl fun Γ _ ↦ by ring
    _ = ∑ Γ, ∫ V, w Γ * (avgSliceFeat G R β Γ V * f V) ∂(sliceHaar3D G M) :=
        integral_finsetSum _ fun Γ _ ↦ hi Γ
    _ = ∑ Γ, w Γ * ∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M) :=
        Finset.sum_congr rfl fun Γ _ ↦ integral_const_mul _ _

private lemma le_of_cs {D P S2 Tt ρ : ℝ} (hP : D = P) (hcs : P ^ 2 ≤ S2 * Tt)
    (h1 : Tt ≤ ρ * D) (hS : 0 ≤ S2) (hρ0 : 0 ≤ ρ) : D ≤ ρ * S2 := by
  by_contra h
  have hlt : ρ * S2 < D := not_le.mp h
  have hDpos : 0 < D := lt_of_le_of_lt (mul_nonneg hρ0 hS) hlt
  have h4 : D * D ≤ ρ * S2 * D := by
    calc D * D = P ^ 2 := by rw [hP]; ring
      _ ≤ S2 * Tt := hcs
      _ ≤ S2 * (ρ * D) := mul_le_mul_of_nonneg_left h1 hS
      _ = ρ * S2 * D := by ring
  exact h (le_of_mul_le_mul_right h4 hDpos)

/-- **A bound of the layer on the waves orthogonal to the trial wave bounds the deflated form.**
Let `v` be a vector of mode space with `v · T v > 0` and `ρ ≥ 0`. If every continuous function
`f` of the slice with `∫ f F_v = 0` has `∑_Γ (∫ φ_Γ f)² ≤ ρ ∫ f²`, then `w · T_v w ≤ ρ (w · w)`
for every vector `w` of mode space. The sum `∑_Γ (∫ φ_Γ f)²` is `∫∫ f(x) L(x, y) f(y)`, with
`L = ∑_Γ φ_Γ ⊗ φ_Γ` the kernel of the layer between two slices. -/
theorem deflate_form_le_of_layer_bound (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {v : SliceMode M d K → ℝ}
    (hq : 0 < v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hL : ∀ f : (Link3D M → G) → ℝ, Continuous f →
      ∫ V, f V * liftWave G M R β v V ∂(sliceHaar3D G M) = 0 →
      ∑ Γ : SliceMode M d K, (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
        ρ * ∫ V, f V * f V ∂(sliceHaar3D G M))
    (w : SliceMode M d K → ℝ) :
    w ⬝ᵥ deflate (gramSlice G M R β (K := K)) v *ᵥ w ≤ ρ * (w ⬝ᵥ w) := by
  have hT : (gramSlice G M R β (K := K))ᵀ = gramSlice G M R β (K := K) := by
    have h1 := (gramSlice_isHermitian G M R β (K := K)).eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hsymm : v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ w =
      w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hq' : v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v ≠ 0 := hq.ne'
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) =
      w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v :=
    ⟨w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v / (v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v),
      div_mul_cancel₀ _ hq'⟩
  have huv : (w - s • v) ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hs, sub_self]
  have huw : (w - s • v) ⬝ᵥ gramSlice G M R β (K := K) *ᵥ w =
      w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ w -
        s * (w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hsymm]
  have huu : (w - s • v) ⬝ᵥ gramSlice G M R β (K := K) *ᵥ (w - s • v) =
      w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ w -
        s * (w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, huw, huv,
      mul_zero, sub_zero]
  have cf := continuous_liftWave G M R β (w - s • v)
  have h0 : ∫ V, liftWave G M R β (w - s • v) V * liftWave G M R β v V
      ∂(sliceHaar3D G M) = 0 := by
    rw [← dotProduct_gramSlice_mulVec, huv]
  have h1 := hL _ cf h0
  rw [← dotProduct_gramSlice_mulVec, huu] at h1
  have h2 := integral_mul_liftWave G M R β w cf
  rw [← dotProduct_gramSlice_mulVec, huw] at h2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SliceMode M d K)) w
    (fun Γ ↦ ∫ V, avgSliceFeat G R β Γ V * liftWave G M R β (w - s • v) V
      ∂(sliceHaar3D G M))
  have hww : w ⬝ᵥ w = ∑ Γ, w Γ ^ 2 := by
    simp only [dotProduct, sq]
  have e : (w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) ^ 2 /
      (v ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) =
      s * (w ⬝ᵥ gramSlice G M R β (K := K) *ᵥ v) := by
    rw [div_eq_iff hq', ← hs]
    ring
  rw [dotProduct_deflate_mulVec, e, hww]
  exact le_of_cs h2 hcs h1 (Finset.sum_nonneg fun Γ _ ↦ sq_nonneg _) hρ0

open Classical in
/-- The vector of the zero mode: one at the mode of degree zero on every link, zero at every
other mode. Its lifted wave is the square root of the weight of the slice. -/
def zeroModeVec (M : Fin 3 → ℕ) (d K : ℕ) : SliceMode M d K → ℝ :=
  fun Γ ↦ if Γ = fun _ ↦ default then 1 else 0

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The mode function of the degree zero is one. -/
theorem polyModeFn_default {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (g : G) :
    polyModeFn G R β (default : PolyMode d K) g = 1 := by
  change Real.sqrt (β ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ)) *
    ∏ r : Fin 0, baseModeFn G R (Fin.elim0 r) g = 1
  simp

omit [T2Space G] [SecondCountableTopology G] in
/-- The feature of the zero mode is the square root of the weight of the slice. -/
theorem avgSliceFeat_default (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (V : Link3D M → G) :
    avgSliceFeat G R β (fun _ ↦ (default : PolyMode d K)) V = halfSpat3D G R β K V := by
  have hraw : ∀ U : Link3D M → G,
      rawSliceFeat G R β (fun _ ↦ (default : PolyMode d K)) U = halfSpat3D G R β K U := by
    intro U
    unfold rawSliceFeat
    simp only [polyModeFn_default, Finset.prod_const_one, mul_one]
  unfold avgSliceFeat
  simp only [hraw, halfSpat3D_gauge3D]
  simp

omit [T2Space G] [SecondCountableTopology G] in
/-- The lifted wave of the zero mode is the square root of the weight of the slice. -/
theorem liftWave_zeroModeVec (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (V : Link3D M → G) :
    liftWave G M R β (zeroModeVec M d K) V = halfSpat3D G R β K V := by
  unfold liftWave zeroModeVec
  rw [Finset.sum_eq_single (fun _ ↦ (default : PolyMode d K))]
  · rw [ite_eq_left rfl, one_mul, avgSliceFeat_default]
  · intro Γ _ hne
    rw [ite_eq_right hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [T2Space G] [SecondCountableTopology G] in
/-- The image of the zero mode under the Gram slice: the integrals of the features against the
square root of the weight of the slice. -/
theorem gramSlice_mulVec_zeroModeVec (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) :
    (gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K) Γ =
      ∫ V, avgSliceFeat G R β Γ V * halfSpat3D G R β K V ∂(sliceHaar3D G M) := by
  unfold zeroModeVec
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (fun _ ↦ (default : PolyMode d K))]
  · rw [ite_eq_left rfl, mul_one]
    unfold gramSlice
    simp only [avgSliceFeat_default]
  · intro Δ _ hne
    rw [ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The form of the Gram slice at the zero mode is the integral of the weight of the slice; it is
at least one. -/
theorem zeroModeVec_form_pos {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    0 < zeroModeVec M d K ⬝ᵥ gramSlice G M R β (K := K) *ᵥ zeroModeVec M d K := by
  rw [dotProduct_gramSlice_mulVec]
  have h1 : ∀ V : Link3D M → G, (1 : ℝ) ≤
      liftWave G M R β (zeroModeVec M d K) V * liftWave G M R β (zeroModeVec M d K) V := by
    intro V
    rw [liftWave_zeroModeVec, halfSpat3D_sq G R hβ K V]
    unfold spatWeight3D
    calc (1 : ℝ) = ∏ _p : Plaquette3D M, (1 : ℝ) := by simp
      _ ≤ ∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p) :=
          prod_le_prod_real Finset.univ (fun _ ↦ 1)
            (fun p ↦ wPoly G R β K (plaquetteHolonomy3D V p)) (fun _ _ ↦ zero_le_one)
            (fun p _ ↦ (wPoly_bounds G R hβ K _).1)
  have hc : Continuous fun V : Link3D M → G ↦
      liftWave G M R β (zeroModeVec M d K) V * liftWave G M R β (zeroModeVec M d K) V :=
    (continuous_liftWave G M R β _).mul (continuous_liftWave G M R β _)
  have hI : Integrable (fun V : Link3D M → G ↦
      liftWave G M R β (zeroModeVec M d K) V * liftWave G M R β (zeroModeVec M d K) V)
      (sliceHaar3D G M) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : (1 : ℝ) ≤ ∫ V, liftWave G M R β (zeroModeVec M d K) V *
      liftWave G M R β (zeroModeVec M d K) V ∂(sliceHaar3D G M) := by
    calc (1 : ℝ) = ∫ _V : Link3D M → G, (1 : ℝ) ∂(sliceHaar3D G M) := by simp
      _ ≤ _ := integral_mono (integrable_const 1) hI h1
  linarith

/-- **The excited trace at the time two from a bound of the layer on the waves orthogonal to the
square root of the weight of the slice.** For a coupling `β ≥ 0`, a slice, a truncation and
`ρ ≥ 0`: if every continuous function `f` of the slice with `∫ f h = 0`, `h` the square root of
the weight of the slice, has `∑_Γ (∫ φ_Γ f)² ≤ ρ ∫ f²`, then
`normTrace 2 - 1 ≤ topTraceBound T e₀ ρ Z_K(1 × M)` with `e₀` the zero mode. -/
theorem normTrace_two_sub_one_le_of_layer_bound {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hL : ∀ f : (Link3D M → G) → ℝ, Continuous f →
      ∫ V, f V * halfSpat3D G R β K V ∂(sliceHaar3D G M) = 0 →
      ∑ Γ : SliceMode M d K, (∫ V, avgSliceFeat G R β Γ V * f V ∂(sliceHaar3D G M)) ^ 2 ≤
        ρ * ∫ V, f V * f V ∂(sliceHaar3D G M)) :
    normTrace G M R β K 2 - 1 ≤
      topTraceBound (gramSlice G M R β (K := K)) (zeroModeVec M d K) ρ
        (polyPartition4D G R β K (cons4 1 M)) := by
  have hq := zeroModeVec_form_pos G R hβ M K
  have hfun : liftWave G M R β (zeroModeVec M d K) = halfSpat3D G R β K :=
    funext (liftWave_zeroModeVec G M R β)
  refine normTrace_two_sub_one_le_topTraceBound G R hβ M K _ hq
    (deflate_form_le_of_layer_bound G M R β hq hρ0 fun f hf h0 ↦ hL f hf ?_)
  rw [hfun] at h0
  exact h0

/-! ## Section 4. The box of the side two and the first rung -/

/-- **The box of the side two from a top level and a trace of the slice `4³`.** For the plaquette
function of a representation and a coupling `β ≥ 0`: if for every large truncation some vector
`v` of the mode space of the slice `4³` with `v · T v > 0` and some number `ρ` with
`w · T_v w ≤ ρ (w · w)` for every `w` have `topTraceBound ≤ ε`, the box of the side two reads at
most `2 ε`. -/
theorem swapDefect4D_two_le_of_eventually_topTraceBound_le {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ}
    (hev : ∀ᶠ K : ℕ in atTop, ∃ (v : SliceMode (fun _ : Fin 3 ↦ 2 * 2) d K → ℝ) (ρ : ℝ),
      0 < v ⬝ᵥ gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K) *ᵥ v ∧
        (∀ w : SliceMode (fun _ : Fin 3 ↦ 2 * 2) d K → ℝ,
          w ⬝ᵥ deflate (gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K)) v *ᵥ w ≤
            ρ * (w ⬝ᵥ w)) ∧
        topTraceBound (gramSlice G (fun _ : Fin 3 ↦ 2 * 2) R β (K := K)) v ρ
          (polyPartition4D G R β K (cons4 1 (fun _ : Fin 3 ↦ 2 * 2))) ≤ ε) :
    swapDefect4D G (charPlaq G R) β 2 ≤ 2 * ε := by
  refine swapDefect4D_le_two_mul_of_eventually_excited_le G R hβ 2 ?_
  filter_upwards [hev] with K hK
  obtain ⟨v, ρ, hq, hρ, hle⟩ := hK
  exact le_trans
    (normTrace_two_sub_one_le_topTraceBound G R hβ (fun _ : Fin 3 ↦ 2 * 2) K v hq hρ) hle

end Slice

/-- **The first rung of SU(2) from a top level and a trace of the slice `4³`.** For
`0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`: if for every large truncation some vector
`v` of the mode space of the slice `4³` with `v · T v > 0` and some number `ρ` with
`w · T_v w ≤ ρ (w · w)` for every `w` have `topTraceBound ≤ exp (1 / 90) - 1` at `x₁`, the
coupling `x₁` has a cold box, and there is a base side `M₁ > 0` such that for every `M ≥ M₁` the
box of the side `M` at `x₀` reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_top_and_trace {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hev : ∀ᶠ K : ℕ in atTop, ∃ v, ∃ ρ : ℝ,
      0 < v ⬝ᵥ gramSlice SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (K := K) *ᵥ v ∧
        (∀ w, w ⬝ᵥ deflate (gramSlice SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (K := K)) v *ᵥ w ≤
            ρ * (w ⬝ᵥ w)) ∧
        topTraceBound (gramSlice SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (K := K)) v ρ
          (polyPartition4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).rep
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) K
            (cons4 1 (fun _ : Fin 3 ↦ 2 * 2))) ≤ Real.exp (1 / 90) - 1) :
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
  refine su2_first_rung_of_trial_vectors hx₀ hx₀' ?_
  filter_upwards [hev] with K hK
  obtain ⟨v, ρ, hq, hρ, hle⟩ := hK
  refine ⟨v, hq, ?_⟩
  have h2 := deflatedSq_le_top_mul_trace (gramSlice_isHermitian SU2Group
      (fun _ : Fin 3 ↦ 2 * 2) _ _ (K := K)) (gramSlice_form_nonneg SU2Group _ _ _) hq hρ
  rw [trace_gramSlice_eq_polyPartition4D SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) K] at h2
  refine le_trans ?_ hle
  unfold trialBound topTraceBound
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- **The first rung of SU(2) from the layer on the slice `4³`.** For `0 < x₀ ≤ 241 / 2000` and
`x₁ = carrierTwoLoopStep x₀`: if for every large truncation there is a number `ρ ≥ 0` such that
at `x₁` every continuous function `f` of the slice `4³` with `∫ f h = 0`, `h` the square root of
the weight of the slice, has `∑_Γ (∫ φ_Γ f)² ≤ ρ ∫ f²`, and `topTraceBound T e₀ ρ Z_K(1 × 4³)` is
at most `exp (1 / 90) - 1`, with `e₀` the zero mode, then the coupling `x₁` has a cold box, and
there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `x₀` reads
at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_layer_bound {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hev : ∀ᶠ K : ℕ in atTop, ∃ ρ : ℝ, 0 ≤ ρ ∧
      (∀ f : (Link3D (fun _ : Fin 3 ↦ 2 * 2) → SU2Group) → ℝ, Continuous f →
        ∫ V, f V * halfSpat3D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).rep
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) K V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) = 0 →
        ∑ Γ : SliceMode (fun _ : Fin 3 ↦ 2 * 2) _ K,
          (∫ V, avgSliceFeat SU2Group
              (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
                su2_carrier_faithful).rep
              (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
                su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) Γ V * f V
            ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 2 ≤
          ρ * ∫ V, f V * f V ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ∧
      topTraceBound (gramSlice SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (K := K))
        (zeroModeVec (fun _ : Fin 3 ↦ 2 * 2) _ K) ρ
        (polyPartition4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) K
          (cons4 1 (fun _ : Fin 3 ↦ 2 * 2))) ≤ Real.exp (1 / 90) - 1) :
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
  obtain ⟨ρ, hρ0, hL, hle⟩ := hK
  have h := normTrace_two_sub_one_le_of_layer_bound SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) K
    hρ0 hL
  linarith

end

end Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D
