/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoSliceUniformDensity4D
import Aperanton.SlabTwoSliceReduction4D
import Aperanton.SwapDefectTraceRung4D

/-!
# The shift of the mean of a function of two slices between two long circles

Namespace `Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D`.

For a continuous function `Φ` of TWO time slices that is gauge invariant in each and has
`|Φ| ≤ C`, read on the slices `p` and `p + n + 1` of a circle: the Wilson means of `Φ` on ANY two
circles of lengths `L₁`, `L₂` with `N + n + 1 ≤ L₁` and `N + n + 1 ≤ L₂` (the same spatial sides)
differ by at most `3 C (exp A - 1)`, `A = exactAxis0Defect G R β N Ms` the comparison of the
circles `N` and `2N`. The bound is LINEAR in `exp A - 1`, its constant is the supremum of the
function, no sign of `Φ` and no parity of a circle is asked. A function of the links of a closed
time slab is of this kind through its conditional mean on the two boundary slices.

* `abs_div_sub_div_le`: two quotients `(q + E) / (1 + ρ)` with `|q| ≤ c`, `|E| ≤ c η`,
  `0 ≤ ρ ≤ η` differ by at most `3 c η`.
* `q0_4d_le_mul`: for `0 ≤ A ≤ 1/40` the box functions of the walk over the four directions
  are linear in `A`: `q1_3d A ≤ 11 A` and `q0_4d A ≤ 43 A`.
* `sum_diag_eq`, `abs_excited_le`, `abs_frame_mean_sub_le`: with weights `0 ≤ x i ≤ 1`, one of
  them equal to one, and numbers `|q i| ≤ c x i`: the quotients
  `(∑ q i x i ^ s) / (∑ x i ^ (w + 1 + s))` at two exponents `s₁`, `s₂ ≥ N - 1` differ by at
  most `3 c η`, `η` a bound of the sum of `x i ^ N` off the top index.
* `mean_shift_of_frame`, `mean_shift_block`: for a real symmetric `G` with nonnegative
  eigenvalues and positive trace, `tr (G ^ N) ^ 2 ≤ (1 + η) tr (G ^ (2N))`, and a block `B` with
  `GBound G B (C l ^ w)` at every Rayleigh bound `l` of `G`:
  `|tr (B G ^ s₂) / tr (G ^ (w + 1 + s₂)) - tr (B G ^ s₁) / tr (G ^ (w + 1 + s₁))| ≤ 3 C η`.
* `pairAt`, `continuous_pairAt`, `abs_pairAt_le`, `abs_pairAt_sub_le`, `slabFn_meanList_at`,
  `pairAt_tensorSum`: a function of two slices read on the slices `p` and `p + n + 1`.
* `integral_poly_pairAt`, `polyExpect_pairAt`: for a sum of products of slice functions, its
  mean in the polynomial model is `tr (twoBlock * G ^ s) / tr (G ^ L)`, `n + 2 + s = L`, at
  every slice `p`.
* `poly_twoSlice_mean_shift`, `wilson_twoSlice_mean_shift`: the statement for a sum of products
  at every truncation and at Wilson's measure of `charPlaq G R`.
* `wilson_twoSliceFn_mean_shift`: the statement for every continuous function of two slices
  that is gauge invariant in each.
* `wilson_sliceFn_mean_shift`: for a continuous gauge-invariant function of ONE slice with
  `|o| ≤ C`, of either sign, on any two circles `L₁`, `L₂ ≥ N + 1`.
* `quarterBox_twoSliceFn_mean_shift`: at the side `2N` with the slice `slice4 N`, where
  `cons4 (2N) (slice4 N)` is the half box and `cons4 (4N) (slice4 N)` the full box, for
  `n + 1 ≤ N`, with `exactAxis0Defect G R β N (slice4 N)`.
* `box_twoSliceFn_mean_shift`, `box_twoSliceFn_mean_shift_of_le`: the same with the comparison
  of the box of the side `N`: the bound `3 C (exp (q0_4d (swapDefect4D … β N)) - 1)` where
  `q1_3d (swapDefect4D … β N) ≤ log 2`, and `3 C (exp (43 a) - 1)` where
  `swapDefect4D … β N ≤ a ≤ 1/40`.
* `wilson_twoSliceFn_family_mean_shift`: for a finite family of such functions with suprema
  `C i`, each read at two places of the circle `L₂` and at one place of the circle `L₁`: the sum
  of the means on `L₂` less twice the sum of the means on `L₁` is at most
  `6 (∑ C i) (exp A - 1)` in absolute value.
* `ymExpect4D_slab_eq_pairAt`: the mean of a continuous function of the links of the closed
  slab of the slices `a, …, a + n + 1` is the mean of its function of the two boundary slices.
* `wilson_slab_term_mean_shift`: two continuous functions of closed slabs of one width on two
  circles, the first gauge invariant and bounded by `C`, with ONE function of the boundary
  slices (`slabTwoSliceFn`): their means differ by at most `3 C (exp A - 1)`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.WilsonSlabCluster4D
open Aperanton.TwoSliceKernelGramBound Aperanton.TwoSliceVarianceCluster4D
open Aperanton.TwoSliceUniformDensity4D Aperanton.SlabTwoSliceReduction4D
open Aperanton.TraceRung (slice4 kernel_box_facts B_sharp_le_self)

noncomputable section

/-! ## Part 0. Two facts about real numbers -/

/-- **The box functions of the walk over the four directions are linear near zero.** For
    `0 ≤ A ≤ 1/40`: `q1_3d A ≤ 11 A` and `q0_4d A ≤ 43 A` (the sharp doubling map is under its
    argument up to `2/5`). -/
theorem q0_4d_le_mul {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 40) :
    SwapDefectChain.q1_3d A ≤ 11 * A ∧ SwapDefectChain.q0_4d A ≤ 43 * A := by
  have hB : SwapDefectSpine.B_sharp A ≤ A := B_sharp_le_self hA0 (by linarith)
  have hB0 := SwapDefectSpine.B_sharp_nonneg A
  have hq2_0 : 0 ≤ SwapDefectChain.q2_2d A := by
    unfold SwapDefectChain.q2_2d
    linarith
  have hq2 : SwapDefectChain.q2_2d A ≤ 3 * A := by
    unfold SwapDefectChain.q2_2d
    linarith
  have hB2 : SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) ≤ SwapDefectChain.q2_2d A :=
    B_sharp_le_self hq2_0 (by linarith)
  have hB2_0 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A)
  have hF2_0 : 0 ≤ SwapDefectChain.F_2d_sharp A := by
    unfold SwapDefectChain.F_2d_sharp
    linarith
  have hF2 : SwapDefectChain.F_2d_sharp A ≤ 5 * A := by
    unfold SwapDefectChain.F_2d_sharp
    linarith
  have hq1_0 : 0 ≤ SwapDefectChain.q1_3d A := by
    unfold SwapDefectChain.q1_3d
    linarith
  have hq1 : SwapDefectChain.q1_3d A ≤ 11 * A := by
    unfold SwapDefectChain.q1_3d
    linarith
  have hB3 : SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d A) ≤ SwapDefectChain.q1_3d A :=
    B_sharp_le_self hq1_0 (by linarith)
  refine ⟨hq1, ?_⟩
  unfold SwapDefectChain.q0_4d SwapDefectChain.F_3d_sharp
  linarith

/-- Two quotients with numerators near `q` and denominators near one. -/
lemma abs_div_sub_div_le {q E₁ E₂ ρ₁ ρ₂ c η : ℝ} (hq : |q| ≤ c)
    (hE₁ : |E₁| ≤ c * η) (hE₂ : |E₂| ≤ c * η) (hρ₁0 : 0 ≤ ρ₁) (hρ₁ : ρ₁ ≤ η)
    (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ ≤ η) :
    |(q + E₂) / (1 + ρ₂) - (q + E₁) / (1 + ρ₁)| ≤ 3 * (c * η) := by
  have hc : 0 ≤ c := le_trans (abs_nonneg _) hq
  have hd₁ : 0 < 1 + ρ₁ := by linarith
  have hd₂ : 0 < 1 + ρ₂ := by linarith
  have e : (q + E₂) / (1 + ρ₂) - (q + E₁) / (1 + ρ₁) =
      E₂ / (1 + ρ₂) - E₁ / (1 + ρ₁) + q * ((ρ₁ - ρ₂) / ((1 + ρ₁) * (1 + ρ₂))) := by
    field_simp
    ring
  have t₁ : |E₁ / (1 + ρ₁)| ≤ c * η := by
    rw [abs_div, abs_of_pos hd₁]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hE₁
  have t₂ : |E₂ / (1 + ρ₂)| ≤ c * η := by
    rw [abs_div, abs_of_pos hd₂]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hE₂
  have t₃ : |q * ((ρ₁ - ρ₂) / ((1 + ρ₁) * (1 + ρ₂)))| ≤ c * η := by
    have hden : 1 ≤ (1 + ρ₁) * (1 + ρ₂) := by nlinarith
    have hnum : |ρ₁ - ρ₂| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hd₁ hd₂)]
    have h1 : |ρ₁ - ρ₂| / ((1 + ρ₁) * (1 + ρ₂)) ≤ η :=
      (div_le_self (abs_nonneg _) hden).trans hnum
    exact mul_le_mul hq h1 (div_nonneg (abs_nonneg _) (mul_pos hd₁ hd₂).le) hc
  have h₁ := abs_le.mp t₁
  have h₂ := abs_le.mp t₂
  have h₃ := abs_le.mp t₃
  rw [e]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Part 1. The shift in an eigenframe, and for a block against a Gram matrix -/

section Frame

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A weighted sum over the levels: the top level and the excited part. -/
lemma sum_diag_eq (x q : I → ℝ) (i₀ : I) (hi₀ : x i₀ = 1) (s : ℕ) :
    ∑ i, q i * x i ^ s = q i₀ + ∑ i ∈ Finset.univ.erase i₀, q i * x i ^ s := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ q i * x i ^ s) (Finset.mem_univ i₀), hi₀,
    one_pow, mul_one]

/-- The excited part of a weighted sum is at most the bound times the excited sum, one power
    up. -/
lemma abs_excited_le {x q : I → ℝ} {c : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hq : ∀ i, |q i| ≤ c * x i) (i₀ : I) (s : ℕ) :
    |∑ i ∈ Finset.univ.erase i₀, q i * x i ^ s| ≤ c * rsum x i₀ (s + 1) := by
  unfold rsum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (hx0 i) s), pow_succ]
  calc |q i| * x i ^ s ≤ c * x i * x i ^ s :=
        mul_le_mul_of_nonneg_right (hq i) (pow_nonneg (hx0 i) s)
    _ = c * (x i ^ s * x i) := by ring

/-- **The shift in the frame.** With weights `0 ≤ x i ≤ 1`, the top one equal to one, numbers
    `|q i| ≤ c x i`, and the excited sum at the power `N` at most `η`: the normalised weighted
    sums at two exponents `s₁`, `s₂` with `N ≤ s + 1` differ by at most `3 c η`. -/
theorem abs_frame_mean_sub_le {x q : I → ℝ} {c η : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i ≤ 1) (i₀ : I) (hi₀ : x i₀ = 1) (hq : ∀ i, |q i| ≤ c * x i)
    {N : ℕ} (hrN : rsum x i₀ N ≤ η) (w s₁ s₂ : ℕ) (h₁ : N ≤ s₁ + 1) (h₂ : N ≤ s₂ + 1) :
    |(∑ i, q i * x i ^ s₂) / (∑ i, x i ^ (w + 1 + s₂)) -
        (∑ i, q i * x i ^ s₁) / (∑ i, x i ^ (w + 1 + s₁))| ≤ 3 * (c * η) := by
  have hq0 : |q i₀| ≤ c := by
    have h := hq i₀
    rwa [hi₀, mul_one] at h
  have hc : 0 ≤ c := le_trans (abs_nonneg _) hq0
  rw [sum_diag_eq x q i₀ hi₀ s₂, sum_diag_eq x q i₀ hi₀ s₁,
    sum_pow_eq_one_add_rsum i₀ hi₀ (w + 1 + s₂), sum_pow_eq_one_add_rsum i₀ hi₀ (w + 1 + s₁)]
  have hE : ∀ s : ℕ, N ≤ s + 1 →
      |∑ i ∈ Finset.univ.erase i₀, q i * x i ^ s| ≤ c * η := fun s hs ↦
    (abs_excited_le hx0 hq i₀ s).trans
      (mul_le_mul_of_nonneg_left ((rsum_anti hx0 hx1 i₀ hs).trans hrN) hc)
  have hρ : ∀ s : ℕ, N ≤ s + 1 → rsum x i₀ (w + 1 + s) ≤ η := fun s hs ↦
    (rsum_anti hx0 hx1 i₀ (by omega)).trans hrN
  exact abs_div_sub_div_le hq0 (hE s₁ h₁) (hE s₂ h₂) (rsum_nonneg hx0 i₀ _) (hρ s₁ h₁)
    (rsum_nonneg hx0 i₀ _) (hρ s₂ h₂)

/-- **The shift of a normalised block trace, in a given eigenframe.** -/
theorem mean_shift_of_frame {G U : Matrix I I ℝ} {lam : I → ℝ}
    (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hlam : ∀ i, 0 ≤ lam i) (i₀ : I) (hmax : ∀ i, lam i ≤ lam i₀) (hpos : 0 < lam i₀)
    {N : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hdef : (G ^ N).trace ^ 2 ≤ (1 + η) * (G ^ (2 * N)).trace)
    (B : Matrix I I ℝ) {C : ℝ} (w : ℕ)
    (hB : ∀ l : ℝ, 0 ≤ l → (∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ l * (p ⬝ᵥ p)) → GBound G B (C * l ^ w))
    (s₁ s₂ : ℕ) (h₁ : N ≤ s₁ + 1) (h₂ : N ≤ s₂ + 1) :
    |(B * G ^ s₂).trace / (G ^ (w + 1 + s₂)).trace -
        (B * G ^ s₁).trace / (G ^ (w + 1 + s₁)).trace| ≤ 3 * (C * η) := by
  set lam0 := lam i₀ with hlam0def
  have hlam0ne : lam0 ≠ 0 := hpos.ne'
  set x : I → ℝ := fun i ↦ lam i / lam0 with hxdef
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ div_nonneg (hlam i) hpos.le
  have hx1 : ∀ i, x i ≤ 1 := fun i ↦ (div_le_one hpos).mpr (hmax i)
  have hxi₀ : x i₀ = 1 := div_self hlam0ne
  set D : Matrix I I ℝ := Matrix.diagonal x with hDdef
  have hD : hatn U lam0 G = D := hatn_gram hspec hUtU lam0
  have hDpow : ∀ k : ℕ, D ^ k = Matrix.diagonal (fun i ↦ x i ^ k) := by
    intro k
    rw [hDdef, Matrix.diagonal_pow]
    rfl
  -- the Rayleigh bound at the top eigenvalue
  have hRay : ∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ lam0 * (p ⬝ᵥ p) := by
    intro p
    set q : I → ℝ := Uᵀ *ᵥ p with hq
    have hUq : U *ᵥ q = p := by
      rw [hq, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have h1 := dot_gram hspec hUtU q
    rw [hUq] at h1
    have h2 : q ⬝ᵥ q = p ⬝ᵥ p := by
      have e : p ᵥ* U = q := by
        rw [hq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      calc q ⬝ᵥ q = p ᵥ* U ⬝ᵥ Uᵀ *ᵥ p := by rw [e]
        _ = p ⬝ᵥ U *ᵥ (Uᵀ *ᵥ p) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = p ⬝ᵥ p := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    rw [h1, ← h2]
    change ∑ i, lam i * q i ^ 2 ≤ lam0 * ∑ i, q i * q i
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (q i))
    calc lam i * q i ^ 2 ≤ lam i₀ * q i ^ 2 := this
      _ = lam0 * (q i * q i) := by rw [hlam0def]; ring
  -- the hatted block and its diagonal
  set H : Matrix I I ℝ := hatn U lam0 B with hH
  have hWH : WB x H (C * lam0 ^ w) := WB_hatn hspec hUtU hpos (hB lam0 hpos.le hRay)
  have hq : ∀ i, |H i i| ≤ C * lam0 ^ w * x i := fun i ↦ by
    have h := hWH.entry i i
    have e : (C * lam0 ^ w) ^ 2 * x i * x i = (C * lam0 ^ w * x i) ^ 2 := by ring
    rw [e] at h
    exact abs_le_of_sq_le_sq h (mul_nonneg hWH.1 (hx0 i))
  -- traces of powers of `G`
  have hGpow : ∀ k : ℕ, (G ^ k).trace = lam0 ^ k * ∑ i, x i ^ k := by
    intro k
    have h := trace_listProd hUUt hUtU hlam0ne (List.replicate k G)
    rw [List.prod_replicate, List.length_replicate, List.map_replicate, List.prod_replicate,
      hD, hDpow, Matrix.trace_diagonal] at h
    exact h
  -- the excited sum at `N` is at most `η`
  have hrN : rsum x i₀ N ≤ η := by
    have h1 := hGpow N
    have h2 := hGpow (2 * N)
    rw [sum_pow_eq_one_add_rsum i₀ hxi₀] at h1 h2
    rw [h1, h2] at hdef
    have hr1 := rsum_nonneg hx0 i₀ N
    have hr2 := rsum_nonneg hx0 i₀ (2 * N)
    have hanti : rsum x i₀ (2 * N) ≤ rsum x i₀ N := rsum_anti hx0 hx1 i₀ (by omega)
    have hpowpos : 0 < lam0 ^ (2 * N) := pow_pos hpos _
    have e : (lam0 ^ N * (1 + rsum x i₀ N)) ^ 2 = lam0 ^ (2 * N) * (1 + rsum x i₀ N) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm N 2]
    rw [e] at hdef
    have h3 : lam0 ^ (2 * N) * (1 + rsum x i₀ N) ^ 2 ≤
        lam0 ^ (2 * N) * ((1 + η) * (1 + rsum x i₀ (2 * N))) := by linarith
    have h4 : (1 + rsum x i₀ N) ^ 2 ≤ (1 + η) * (1 + rsum x i₀ (2 * N)) :=
      le_of_mul_le_mul_left h3 hpowpos
    have h5 : (1 + η) * (1 + rsum x i₀ (2 * N)) ≤ (1 + η) * (1 + rsum x i₀ N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : (1 + rsum x i₀ N) * (1 + rsum x i₀ N) ≤ (1 + η) * (1 + rsum x i₀ N) := by
      nlinarith
    have h7 : 1 + rsum x i₀ N ≤ 1 + η := le_of_mul_le_mul_right h6 (by linarith)
    linarith
  -- the one-block trace, in the frame
  have hT1 : ∀ s : ℕ, (B * G ^ s).trace = lam0 ^ (s + 1) * ∑ i, H i i * x i ^ s := by
    intro s
    have h1 := trace_listProd hUUt hUtU hlam0ne ([B] ++ List.replicate s G)
    simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
      List.length_append, List.length_replicate, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.length_cons, List.length_nil, hD, hDpow] at h1
    rw [h1, trace_one_diag]
    have hexp : 0 + 1 + s = s + 1 := by omega
    rw [hexp]
  have hlw : 0 < lam0 ^ w := pow_pos hpos w
  have key : ∀ s : ℕ, (B * G ^ s).trace / (G ^ (w + 1 + s)).trace =
      (lam0 ^ w)⁻¹ * ((∑ i, H i i * x i ^ s) / (∑ i, x i ^ (w + 1 + s))) := by
    intro s
    have hp : lam0 ^ (w + 1 + s) = lam0 ^ w * lam0 ^ (s + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hZne : (∑ i, x i ^ (w + 1 + s)) ≠ 0 := by
      rw [sum_pow_eq_one_add_rsum i₀ hxi₀]
      have := rsum_nonneg hx0 i₀ (w + 1 + s)
      linarith
    have hs1 : lam0 ^ (s + 1) ≠ 0 := pow_ne_zero _ hlam0ne
    rw [hT1 s, hGpow (w + 1 + s), hp]
    field_simp
  have hcore := abs_frame_mean_sub_le hx0 hx1 i₀ hxi₀ hq hrN w s₁ s₂ h₁ h₂
  have hinv : 0 < (lam0 ^ w)⁻¹ := inv_pos.mpr hlw
  rw [key s₂, key s₁, ← mul_sub, abs_mul, abs_of_pos hinv]
  have hfin : (lam0 ^ w)⁻¹ * (3 * (C * lam0 ^ w * η)) = 3 * (C * η) := by
    field_simp
  rw [← hfin]
  exact mul_le_mul_of_nonneg_left hcore hinv.le

/-- **The shift of a normalised block trace against a Gram matrix.** `G` real symmetric with
    nonnegative eigenvalues and positive trace, `tr (G ^ N) ^ 2 ≤ (1 + η) tr (G ^ (2N))`, and a
    block `B` with `GBound G B (C l ^ w)` at every Rayleigh bound `l` of `G`: the normalised
    traces of `B` against `s₁` and against `s₂` further steps, `N ≤ s + 1`, differ by at most
    `3 C η`. -/
theorem mean_shift_block (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (hpsd : ∀ i, 0 ≤ hG.eigenvalues i) (htr : 0 < G.trace)
    {N : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hdef : (G ^ N).trace ^ 2 ≤ (1 + η) * (G ^ (2 * N)).trace)
    (B : Matrix I I ℝ) {C : ℝ} (w : ℕ)
    (hB : ∀ l : ℝ, 0 ≤ l → (∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ l * (p ⬝ᵥ p)) → GBound G B (C * l ^ w))
    (s₁ s₂ : ℕ) (h₁ : N ≤ s₁ + 1) (h₂ : N ≤ s₂ + 1) :
    |(B * G ^ s₂).trace / (G ^ (w + 1 + s₂)).trace -
        (B * G ^ s₁).trace / (G ^ (w + 1 + s₁)).trace| ≤ 3 * (C * η) := by
  set U : Matrix I I ℝ := hG.eigenvectorUnitary.1 with hUdef
  have hspecH : G = U * Matrix.diagonal hG.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hG.spectral_theorem
  have hUUH : Uᴴ * U = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).1
  have hUUH' : U * Uᴴ = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).2
  have hT : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  rw [hT] at hspecH hUUH hUUH'
  have htrace : G.trace = ∑ i, hG.eigenvalues i := by
    have h2 : (Uᵀ * G * U).trace = G.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUH', Matrix.one_mul]
    have e0 : Uᵀ * G * U = Matrix.diagonal hG.eigenvalues := by
      conv_lhs => rw [hspecH]
      calc Uᵀ * (U * Matrix.diagonal hG.eigenvalues * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal hG.eigenvalues * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hG.eigenvalues := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
    rw [← h2, e0, Matrix.trace_diagonal]
  have hne : Nonempty I := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [htrace] at htr
    simp at htr
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ hG.eigenvalues
    (Finset.univ_nonempty)
  have hpos : 0 < hG.eigenvalues i₀ := by
    by_contra hle
    rw [not_lt] at hle
    have : ∑ i, hG.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hmax i (Finset.mem_univ i)) hle
    rw [htrace] at htr
    linarith
  exact mean_shift_of_frame hspecH hUUH hUUH' hpsd i₀
    (fun i ↦ hmax i (Finset.mem_univ i)) hpos hη0 hdef B w hB s₁ s₂ h₁ h₂

end Frame

/-! ## Part 2. A function of two slices at a place of a circle -/

/-- A function of two slices read on the slices `p` and `p + n + 1` of a circle. -/
def pairAt {G : Type*} {Ms : Fin 3 → ℕ} {L : ℕ}
    (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (n : ℕ) (p : ZMod L)
    (U : Link4D (cons4 L Ms) → G) : ℝ :=
  Φ (sliceAt p U) (sliceAt (p + ((n + 1 : ℕ) : ZMod L)) U)

lemma continuous_pairAt {G : Type*} [TopologicalSpace G] {Ms : Fin 3 → ℕ} {L : ℕ}
    {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ}
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2)) (n : ℕ)
    (p : ZMod L) : Continuous (pairAt (L := L) Φ n p) :=
  hΦ.comp ((continuous_sliceAt p).prodMk
    (continuous_sliceAt (p + ((n + 1 : ℕ) : ZMod L))))

lemma abs_pairAt_le {G : Type*} {Ms : Fin 3 → ℕ} {L : ℕ}
    {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ} {C : ℝ}
    (hC : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C) (n : ℕ) (p : ZMod L)
    (U : Link4D (cons4 L Ms) → G) : |pairAt Φ n p U| ≤ C :=
  hC _ _

lemma abs_pairAt_sub_le {G : Type*} {Ms : Fin 3 → ℕ} {L : ℕ}
    {Φ Ψ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ} {δ : ℝ}
    (hΨ : ∀ Va Vb : Link3D Ms → G, |Ψ Va Vb - Φ Va Vb| ≤ δ) (n : ℕ) (p : ZMod L)
    (U : Link4D (cons4 L Ms) → G) : |pairAt Ψ n p U - pairAt Φ n p U| ≤ δ :=
  hΨ _ _

/-- The slab function of one term of a sum of products, started at the slice `p`. -/
lemma slabFn_meanList_at {G : Type*} [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ} {L : ℕ}
    {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i : ι) (s : ℕ) (p : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    slabFn p (meanList fa fb n i s) U =
      (fa i).toFun (sliceAt p U) *
        (fb i).toFun (sliceAt (p + ((n + 1 : ℕ) : ZMod L)) U) := by
  unfold meanList
  rw [slabFn_append, slabFn_replicate_one U s, mul_one, slabFn_twoList]

/-- A sum of products at the place `p` is the sum of the slab functions of its terms. -/
lemma pairAt_tensorSum {G : Type*} [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ} {L : ℕ}
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) (n s : ℕ) (p : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    pairAt (tensorSum fa fb) n p U = ∑ i, slabFn p (meanList fa fb n i s) U := by
  unfold pairAt tensorSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [slabFn_meanList_at]

/-! ## Part 3. The polynomial model and Wilson's measure -/

section Model

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The truncated integral of a sum of products on two slices, at the place `p`, is a trace. -/
lemma integral_poly_pairAt {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n s : ℕ) (hs : n + 2 + s = L) (p : ZMod L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * pairAt (tensorSum fa fb) n p U
          ∂(linkHaar4D G (cons4 L Ms))) =
      (twoBlock G Ms R β (K := K) fa fb n * gramSlice G Ms R β ^ s).trace := by
  have hpt : (fun U : Link4D (cons4 L Ms) → G ↦
      polyBoltzmann4D G R β K U * pairAt (tensorSum fa fb) n p U) =
      fun U ↦ ∑ i, polyBoltzmann4D G R β K U *
        slabFn p (meanList fa fb n i s) U := by
    funext U
    rw [pairAt_tensorSum fa fb n s p U, Finset.mul_sum]
  unfold twoBlock
  rw [trace_sum_mul, hpt]
  refine (integral_sum_of_continuous (linkHaar4D G (cons4 L Ms))
    (fun i (U : Link4D (cons4 L Ms) → G) ↦ polyBoltzmann4D G R β K U *
      slabFn p (meanList fa fb n i s) U)
    (fun i ↦ (continuous_polyBoltzmann4D G R β K).mul (continuous_slabFn _ p))).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poly_slab_trace G R hβ L Ms p _ ((meanList_length fa fb n i s).trans hs), meanList_prod]

/-- **The mean of a sum of products on two slices in the polynomial model**, at every place
    `p`: the block of the sum, then `s` steps of the transfer matrix, `n + 2 + s = L`. -/
lemma polyExpect_pairAt {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n s : ℕ) (hs : n + 2 + s = L) (p : ZMod L) :
    polyExpect G R β K (cons4 L Ms) (pairAt (tensorSum fa fb) n p) =
      (twoBlock G Ms R β (K := K) fa fb n * gramSlice G Ms R β ^ s).trace /
        (gramSlice G Ms R β (K := K) ^ L).trace := by
  unfold polyExpect
  rw [integral_poly_pairAt G R hβ L Ms fa fb n s hs p,
    polyPartition4D_eq_trace_pow' G R hβ L Ms]

/-- **The shift in the polynomial model.** For a sum of products of slice functions with any
    bound `C` of the sum, read on the slices `p` and `p + n + 1`: its means on two circles
    `L₁`, `L₂` with `N + n + 1 ≤ L₁`, `N + n + 1 ≤ L₂` differ by at most `3 C η`,
    `η = exp (polyAxis0Defect G R β K N Ms) - 1`. -/
theorem poly_twoSlice_mean_shift {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Va Vb : Link3D Ms → G, |tensorSum fa fb Va Vb| ≤ C) (n : ℕ)
    (h₁ : N + (n + 1) ≤ L₁) (h₂ : N + (n + 1) ≤ L₂) (p₁ : ZMod L₁) (p₂ : ZMod L₂) :
    |polyExpect G R β K (cons4 L₂ Ms) (pairAt (tensorSum fa fb) n p₂) -
        polyExpect G R β K (cons4 L₁ Ms) (pairAt (tensorSum fa fb) n p₁)| ≤
      3 * (C * (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) := by
  classical
  obtain ⟨htr, hη0, hdef⟩ := gram_defect_facts G R (K := K) hβ Ms N
  have hB : ∀ lam : ℝ, 0 ≤ lam →
      (∀ p : SliceMode Ms d K → ℝ,
        p ⬝ᵥ gramSlice G Ms R β (K := K) *ᵥ p ≤ lam * (p ⬝ᵥ p)) →
      GBound (gramSlice G Ms R β (K := K)) (twoBlock G Ms R β fa fb n)
        (C * lam ^ (n + 1)) := by
    intro lam hlam0 hlam
    unfold twoBlock blockOf insOf
    exact twoSlice_GBound (sliceHaar3D G Ms)
      (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ)
      (fun Γ ↦ continuous_avgSliceFeat G R β Γ) (kerD_avg_one_nonneg G R hβ)
      (fun i ↦ (fa i).toFun) (fun i ↦ (fb i).toFun) (fun i ↦ (fa i).cont)
      (fun i ↦ (fb i).cont) hC0 hC n hlam0 hlam
  have hNpos : 0 < N := NeZero.pos N
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℕ, n + 2 + s₁ = L₁ := ⟨L₁ - (n + 2), by omega⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℕ, n + 2 + s₂ = L₂ := ⟨L₂ - (n + 2), by omega⟩
  have hmain := mean_shift_block (gramSlice G Ms R β (K := K))
    (gramSlice_isHermitian G Ms R β) (fun i ↦ gramSlice_eigenvalues_nonneg G Ms R β i) htr
    hη0 hdef (twoBlock G Ms R β fa fb n) (n + 1) hB s₁ s₂ (by omega) (by omega)
  have e₁ : n + 1 + 1 + s₁ = L₁ := by omega
  have e₂ : n + 1 + 1 + s₂ = L₂ := by omega
  rw [e₁, e₂] at hmain
  rw [polyExpect_pairAt G R hβ L₂ Ms fa fb n s₂ hs₂ p₂,
    polyExpect_pairAt G R hβ L₁ Ms fa fb n s₁ hs₁ p₁]
  exact hmain

/-- **The shift at Wilson's measure, for a sum of products of slice functions on two
    slices**, with any bound `C` of the sum. -/
theorem wilson_twoSlice_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Va Vb : Link3D Ms → G, |tensorSum fa fb Va Vb| ≤ C) (n : ℕ)
    (h₁ : N + (n + 1) ≤ L₁) (h₂ : N + (n + 1) ≤ L₂) (p₁ : ZMod L₁) (p₂ : ZMod L₂) :
    |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (pairAt (tensorSum fa fb) n p₂) -
        ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) (pairAt (tensorSum fa fb) n p₁)| ≤
      3 * (C * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
  have hΦ := continuous_tensorSum fa fb
  have t₁ := tendsto_polyExpect G R hβ (cons4 L₁ Ms) (continuous_pairAt hΦ n p₁)
    (fun U ↦ abs_pairAt_le hC n p₁ U)
  have t₂ := tendsto_polyExpect G R hβ (cons4 L₂ Ms) (continuous_pairAt hΦ n p₂)
    (fun U ↦ abs_pairAt_le hC n p₂ U)
  have tη : Tendsto (fun K : ℕ ↦ Real.exp (polyAxis0Defect G R β K N Ms) - 1) atTop
      (𝓝 (Real.exp (exactAxis0Defect G R β N Ms) - 1)) :=
    ((Real.continuous_exp.tendsto _).comp (tendsto_polyAxis0Defect G R hβ N Ms)).sub_const 1
  refine le_of_tendsto_of_tendsto (t₂.sub t₁).abs ((tη.const_mul C).const_mul 3)
    (Filter.Eventually.of_forall fun K ↦ ?_)
  exact poly_twoSlice_mean_shift G R hβ Ms N L₁ L₂ fa fb hC0 hC n h₁ h₂ p₁ p₂

/-- **The shift of the mean of a function of two slices at Wilson's measure, linear in the
    comparison.** For a continuous function `Φ` of two slices that is gauge invariant in each,
    with `|Φ| ≤ C`, read on the slices `p` and `p + n + 1`: on any two circles `L₁`, `L₂` with
    `N + n + 1 ≤ L₁` and `N + n + 1 ≤ L₂`, every `β ≥ 0` and every spatial box, the two means
    differ by at most `3 C (exp A - 1)`, `A = exactAxis0Defect G R β N Ms`. -/
theorem wilson_twoSliceFn_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C) (n : ℕ)
    (h₁ : N + (n + 1) ≤ L₁) (h₂ : N + (n + 1) ≤ L₂) (p₁ : ZMod L₁) (p₂ : ZMod L₂) :
    |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (pairAt Φ n p₂) -
        ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) (pairAt Φ n p₁)| ≤
      3 * (C * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
  obtain ⟨δ, hδpos, tδ⟩ : ∃ δ : ℕ → ℝ, (∀ m, 0 < δ m) ∧ Tendsto δ atTop (𝓝 0) :=
    ⟨fun m ↦ 1 / ((m : ℝ) + 1), fun m ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ ↦ 1) (fun _ ↦ 1))
  have hex : ∀ m : ℕ, ∃ (ι : Type) (_ : Fintype ι) (fa fb : ι → SliceObs G Ms),
      ∀ Va Vb : Link3D Ms → G, |Φ Va Vb - tensorSum fa fb Va Vb| ≤ δ m := fun m ↦
    exists_tensorSum_near G Φ hΦ hΦl hΦr (hδpos m)
  choose ι hι fa fb hnear using hex
  have hnear' : ∀ (m : ℕ) (Va Vb : Link3D Ms → G),
      |tensorSum (fa m) (fb m) Va Vb - Φ Va Vb| ≤ δ m := fun m Va Vb ↦ by
    rw [abs_sub_comm]
    exact hnear m Va Vb
  have hCm : ∀ (m : ℕ) (Va Vb : Link3D Ms → G),
      |tensorSum (fa m) (fb m) Va Vb| ≤ C + δ m := fun m Va Vb ↦ by
    have h3 := abs_le.mp (hnear m Va Vb)
    have h4 := abs_le.mp (hC Va Vb)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hm : ∀ m : ℕ,
      |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms)
            (pairAt (tensorSum (fa m) (fb m)) n p₂) -
          ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms)
            (pairAt (tensorSum (fa m) (fb m)) n p₁)| ≤
        3 * ((C + δ m) * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := fun m ↦
    wilson_twoSlice_mean_shift G R hβ Ms N L₁ L₂ (fa m) (fb m)
      (add_nonneg hC0 (hδpos m).le) (hCm m) n h₁ h₂ p₁ p₂
  have tP : ∀ (L : ℕ) [NeZero L] (p : ZMod L),
      Tendsto (fun m : ℕ ↦ ymExpect4D G (charPlaq G R) β (cons4 L Ms)
        (pairAt (tensorSum (fa m) (fb m)) n p)) atTop
        (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairAt Φ n p))) := by
    intro L _ p
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun m ↦ dist_nonneg) (fun m ↦ ?_) tδ
    rw [Real.dist_eq]
    exact abs_ymExpect4D_sub_le G hs β (cons4 L Ms)
      (continuous_pairAt (continuous_tensorSum (fa m) (fb m)) n p) (continuous_pairAt hΦ n p)
      (fun U ↦ abs_pairAt_sub_le (hnear' m) n p U)
  have tC : Tendsto (fun m : ℕ ↦ C + δ m) atTop (𝓝 C) := by
    have h0 := tδ.const_add C
    rw [add_zero] at h0
    exact h0
  have tL := ((tP L₂ p₂).sub (tP L₁ p₁)).abs
  have tR := (tC.mul_const (Real.exp (exactAxis0Defect G R β N Ms) - 1)).const_mul 3
  exact le_of_tendsto_of_tendsto tL tR (Filter.Eventually.of_forall hm)

/-- **The shift of the mean of a function of one slice, of either sign, between any two
    circles.** For a continuous gauge-invariant function `o` of the links of one time slice
    with `|o| ≤ C`: on any two circles `L₁`, `L₂` with `N + 1 ≤ L₁` and `N + 1 ≤ L₂` its means
    differ by at most `3 C (exp A - 1)`, `A = exactAxis0Defect G R β N Ms`. -/
theorem wilson_sliceFn_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁]
    [NeZero L₂] {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V)
    {C : ℝ} (hC : ∀ V, |o V| ≤ C) (h₁ : N + 1 ≤ L₁) (h₂ : N + 1 ≤ L₂)
    (p₁ : ZMod L₁) (p₂ : ZMod L₂) :
    |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (fun U ↦ o (sliceAt p₂ U)) -
        ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) (fun U ↦ o (sliceAt p₁ U))| ≤
      3 * (C * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) :=
  wilson_twoSliceFn_mean_shift G R hβ Ms N L₁ L₂ (fun Va _ ↦ o Va)
    (ho.comp continuous_fst) (fun g Va _ ↦ hog g Va) (fun _ _ _ ↦ rfl) (fun Va _ ↦ hC Va) 0
    (by omega) (by omega) p₁ p₂

/-- **The shift between the half box and the full box of an even side, for a function of two
    slices.** At the side `2N`, with the slice `slice4 N`: `cons4 (2N) (slice4 N)` is the half
    box and `cons4 (4N) (slice4 N)` the full box of the side `2N`. For a continuous function of
    two slices that is gauge invariant in each, with `|Φ| ≤ C`, read on two slices `n + 1`
    steps apart, `n + 1 ≤ N`: its means on the full box and on the half box differ by at most
    `3 C (exp A₀ - 1)`, `A₀ = exactAxis0Defect G R β N (slice4 N)` the comparison of the circles
    `N` and `2N` over that slice. -/
theorem quarterBox_twoSliceFn_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (Φ : (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦
      Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D (slice4 N) → G, |Φ Va Vb| ≤ C) (n : ℕ) (hn : n + 1 ≤ N)
    (p : ZMod (2 * (2 * N))) (q : ZMod (2 * N)) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) (pairAt Φ n p) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (pairAt Φ n q)| ≤
      3 * (C * (Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1)) :=
  wilson_twoSliceFn_mean_shift G R hβ (slice4 N) N (2 * N) (2 * (2 * N)) Φ hΦ hΦl hΦr hC n
    (by omega) (by omega) q p

/-- **The same with the comparison of the box of the side `N`.** Where
    `q1_3d (swapDefect4D G (charPlaq G R) β N) ≤ log 2`, the comparison of the circles `N` and
    `2N` over the slice `slice4 N` is at most `q0_4d` of the comparison of the box of the side
    `N`, and the means on the full box and on the half box of the side `2N` differ by at most
    `3 C (exp (q0_4d (swapDefect4D G (charPlaq G R) β N)) - 1)`. -/
theorem box_twoSliceFn_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hq1 : SwapDefectChain.q1_3d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2)
    (Φ : (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦
      Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D (slice4 N) → G, |Φ Va Vb| ≤ C) (n : ℕ) (hn : n + 1 ≤ N)
    (p : ZMod (2 * (2 * N))) (q : ZMod (2 * N)) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) (pairAt Φ n p) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (pairAt Φ n q)| ≤
      3 * (C * (Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) - 1)) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ ↦ 1) (fun _ ↦ 1))
  have h := quarterBox_twoSliceFn_mean_shift G R hβ N Φ hΦ hΦl hΦr hC n hn p q
  have hA : exactAxis0Defect G R β N (slice4 N) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
    (kernel_box_facts G R hβ N).2.2 hq1
  have he := Real.exp_le_exp.mpr hA
  have hmul : C * (Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1) ≤
      C * (Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  linarith

/-- **The same where the box of the side `N` reads at most `a ≤ 1/40`.** The means on the full
    box and on the half box of the side `2N` differ by at most `3 C (exp (43 a) - 1)`. -/
theorem box_twoSliceFn_mean_shift_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {a : ℝ}
    (ha : swapDefect4D G (charPlaq G R) β N ≤ a) (ha40 : a ≤ 1 / 40)
    (Φ : (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦
      Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D (slice4 N) → G, |Φ Va Vb| ≤ C) (n : ℕ) (hn : n + 1 ≤ N)
    (p : ZMod (2 * (2 * N))) (q : ZMod (2 * N)) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) (pairAt Φ n p) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (pairAt Φ n q)| ≤
      3 * (C * (Real.exp (43 * a) - 1)) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ ↦ 1) (fun _ ↦ 1))
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_mul hA0 (ha.trans ha40)
  have hlog : (11 : ℝ) * swapDefect4D G (charPlaq G R) β N ≤ Real.log 2 := by
    have := SwapDefectChain.two_fifths_lt_log_two
    linarith
  have h := box_twoSliceFn_mean_shift G R hβ N (hq1.trans hlog) Φ hΦ hΦl hΦr hC n hn p q
  have he : Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) ≤
      Real.exp (43 * a) := Real.exp_le_exp.mpr (by linarith)
  have hmul : C * (Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) - 1) ≤
      C * (Real.exp (43 * a) - 1) := mul_le_mul_of_nonneg_left (by linarith) hC0
  linarith

/-- **A family of terms on two slices: (sum of the suprema) times the comparison.** For
    finitely many continuous functions `Φ i` of two slices, gauge invariant in each, with
    `|Φ i| ≤ C i`, each read at two places `p₂ i`, `p₂' i` of the circle `L₂` and at one place
    `p₁ i` of the circle `L₁`: the sum of the means on `L₂` less twice the sum of the means on
    `L₁` is at most `6 (∑ C i) (exp A - 1)` in absolute value. -/
theorem wilson_twoSliceFn_family_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    {κ : Type*} (S : Finset κ) (Φ : κ → (Link3D Ms → G) → (Link3D Ms → G) → ℝ)
    (hΦ : ∀ i ∈ S, Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ i p.1 p.2))
    (hΦl : ∀ i ∈ S, ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb)
    (hΦr : ∀ i ∈ S, ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb)
    (C : κ → ℝ) (hC : ∀ i ∈ S, ∀ Va Vb : Link3D Ms → G, |Φ i Va Vb| ≤ C i)
    (n : κ → ℕ) (h₁ : ∀ i ∈ S, N + (n i + 1) ≤ L₁) (h₂ : ∀ i ∈ S, N + (n i + 1) ≤ L₂)
    (p₁ : κ → ZMod L₁) (p₂ p₂' : κ → ZMod L₂) :
    |∑ i ∈ S, (ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (pairAt (Φ i) (n i) (p₂ i)) +
          ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (pairAt (Φ i) (n i) (p₂' i)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) (pairAt (Φ i) (n i) (p₁ i)))| ≤
      6 * ((∑ i ∈ S, C i) * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
  have hterm : ∀ i ∈ S,
      |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (pairAt (Φ i) (n i) (p₂ i)) +
          ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) (pairAt (Φ i) (n i) (p₂' i)) -
          2 * ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) (pairAt (Φ i) (n i) (p₁ i))| ≤
        6 * (C i * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
    intro i hi
    have a := abs_le.mp (wilson_twoSliceFn_mean_shift G R hβ Ms N L₁ L₂ (Φ i) (hΦ i hi)
      (hΦl i hi) (hΦr i hi) (hC i hi) (n i) (h₁ i hi) (h₂ i hi) (p₁ i) (p₂ i))
    have b := abs_le.mp (wilson_twoSliceFn_mean_shift G R hβ Ms N L₁ L₂ (Φ i) (hΦ i hi)
      (hΦl i hi) (hΦr i hi) (hC i hi) (n i) (h₁ i hi) (h₂ i hi) (p₁ i) (p₂' i))
    exact abs_le.mpr ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_mul, Finset.mul_sum]

/-- **The mean of a function of a closed time slab is the mean of its function of the two
    boundary slices.** For a continuous `F` that reads only the closed slab of the slices
    `a, …, a + n + 1` of the circle `L`, `n + 2 ≤ L`. -/
theorem ymExpect4D_slab_eq_pairAt {s : G → ℝ} (hs : Continuous s) (β : ℝ) {L : ℕ} [NeZero L]
    {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (a : ZMod L) {n : ℕ} (hnL : n + 1 + 1 ≤ L)
    {F : (Link4D (cons4 L Ms) → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ U₁ U₂ : Link4D (cons4 L Ms) → G,
      (∀ e : Link4D (cons4 L Ms), slabClosed a (n + 1) e → U₁ e = U₂ e) → F U₁ = F U₂) :
    ymExpect4D G s β (cons4 L Ms) F =
      ymExpect4D G s β (cons4 L Ms) (pairAt (slabTwoSliceFn G s β a (n + 1) F) n a) := by
  have h := ymExpect4D_mul_slab_eq G hs β a (w := n + 1) (by omega) hnL
    (H := fun _ ↦ 1) continuous_const hF (fun _ _ _ ↦ rfl) hF_loc
  simp only [one_mul] at h
  exact h

/-- **The shift of the mean of a term of a closed time slab between two long circles.** On
    the circles `L₁`, `L₂` with `N + n + 1 ≤ L₁`, `N + n + 1 ≤ L₂`: continuous functions `F₁`,
    `F₂` that read only the closed slabs of the slices `a₁, …, a₁ + n + 1` and
    `a₂, …, a₂ + n + 1`, `F₁` gauge invariant with `|F₁| ≤ C`, and with one function of the two
    boundary slices. Their Wilson means differ by at most `3 C (exp A - 1)`,
    `A = exactAxis0Defect G R β N Ms`. -/
theorem wilson_slab_term_mean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁]
    [NeZero L₂] (n : ℕ) (h₁ : N + (n + 1) ≤ L₁) (h₂ : N + (n + 1) ≤ L₂)
    (a₁ : ZMod L₁) (a₂ : ZMod L₂)
    {F₁ : (Link4D (cons4 L₁ Ms) → G) → ℝ} {F₂ : (Link4D (cons4 L₂ Ms) → G) → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hloc₁ : ∀ U₁ U₂ : Link4D (cons4 L₁ Ms) → G,
      (∀ e : Link4D (cons4 L₁ Ms), slabClosed a₁ (n + 1) e → U₁ e = U₂ e) → F₁ U₁ = F₁ U₂)
    (hloc₂ : ∀ U₁ U₂ : Link4D (cons4 L₂ Ms) → G,
      (∀ e : Link4D (cons4 L₂ Ms), slabClosed a₂ (n + 1) e → U₁ e = U₂ e) → F₂ U₁ = F₂ U₂)
    (hgauge₁ : ∀ (γ : Site4D (cons4 L₁ Ms) → G) (U : Link4D (cons4 L₁ Ms) → G),
      F₁ (gaugeTransform4D γ U) = F₁ U)
    {C : ℝ} (hC₁ : ∀ U, |F₁ U| ≤ C)
    (hsame : ∀ Va Vb : Link3D Ms → G,
      slabTwoSliceFn G (charPlaq G R) β a₂ (n + 1) F₂ Va Vb =
        slabTwoSliceFn G (charPlaq G R) β a₁ (n + 1) F₁ Va Vb) :
    |ymExpect4D G (charPlaq G R) β (cons4 L₂ Ms) F₂ -
        ymExpect4D G (charPlaq G R) β (cons4 L₁ Ms) F₁| ≤
      3 * (C * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
  have hNpos : 0 < N := NeZero.pos N
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hw₁ : n + 1 + 1 ≤ L₁ := by omega
  have hw₂ : n + 1 + 1 ≤ L₂ := by omega
  have hfun : slabTwoSliceFn G (charPlaq G R) β a₂ (n + 1) F₂ =
      slabTwoSliceFn G (charPlaq G R) β a₁ (n + 1) F₁ :=
    funext fun Va ↦ funext fun Vb ↦ hsame Va Vb
  rw [ymExpect4D_slab_eq_pairAt G hs β a₂ hw₂ hF₂ hloc₂,
    ymExpect4D_slab_eq_pairAt G hs β a₁ hw₁ hF₁ hloc₁, hfun]
  exact wilson_twoSliceFn_mean_shift G R hβ Ms N L₁ L₂
    (slabTwoSliceFn G (charPlaq G R) β a₁ (n + 1) F₁)
    (continuous_slabTwoSliceFn G hs β a₁ (n + 1) hF₁)
    (fun g Va Vb ↦ slabTwoSliceFn_gauge_left G hs (charPlaq_conj G R) β a₁ (by omega) hw₁
      hF₁ hloc₁ hgauge₁ g Va Vb)
    (fun g Va Vb ↦ slabTwoSliceFn_gauge_right G hs (charPlaq_conj G R) β a₁ (by omega) hw₁
      hF₁ hloc₁ hgauge₁ g Va Vb)
    (fun Va Vb ↦ abs_slabTwoSliceFn_le G hs β a₁ (n + 1) hF₁ hC₁ Va Vb) n h₁ h₂ a₁ a₂

end Model

end

end Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
