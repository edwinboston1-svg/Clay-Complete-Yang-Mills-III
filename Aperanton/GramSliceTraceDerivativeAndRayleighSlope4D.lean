/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectTraceRung4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Gram-Slice Trace Derivative, Bulk Vacuum Cancellation, and Single-Point Rayleigh Slope
(`Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D`, `GSTR1`–`GSTR4`)

Addresses two structural obstacles identified in `§9BB.1` (`7fdaa29e58`) and
`Aperanton.SliceTransferDeriv4D` (line 32):
1. Sorted eigenvalues (`SwapDefectTraceRung4D.gramEig`) of a Hermitian matrix family `T(β)` fail
   `HasDerivAt` across eigenvalue crossings, and passing an inequality between derivatives to
   `K → ∞` does not commute directly with `Tendsto`.
2. `Aperanton.SliceTransferDeriv4D` (`TD1`–`TD3`) differentiated `((M b) ^ n).trace` over `ℝ` and
   proved `levels_identity` under `∀ k, lam k ≠ 0`, while leaving open `[RCLike 𝕜]` Hermitian
   families with kernel modes (`λ_i = 0`), Rényi-`1/2` bounds on relative Rayleigh slope
   differences, `β`-differentiability of `gramSlice G M R b (K := K)` (whose modes carry square
   roots of powers of `β`), and finite-`K` interval stretch with `K → ∞` transfer.

We differentiate `(T b ^ n).trace` **before** diagonalizing, then diagonalize `T(β)` at the
**single fixed coupling `β`**, integrate at finite `K` via `sublevel_stretch_Icc`, and pass `K → ∞`
on the integrated defect inequality via `tendsto_polyAxis0Defect`.

## What this file proves

1. **`GSTR1` (`hasDerivAt_matrix_pow_trace_eq_nsmul`, `hermitian_pow_mul_trace_eq_sum_rayleigh`):**
   For `[RCLike 𝕜]`, finite `I`, `n : ℕ`, and `T : ℝ → Matrix I I 𝕜` with entrywise `HasDerivAt`,
   induction + cyclic trace (`Matrix.trace_mul_comm`, zero commutativity between `T β` and `T'`)
   gives `HasDerivAt (fun b ↦ (T b ^ n).trace) (n • (T β ^ (n - 1) * T').trace) β`. When
   `hT : (T β).IsHermitian`, diagonalizing `T β` at the single point `β` expresses
   `RCLike.re ((T β ^ (n - 1) * T').trace)` as `∑ i, (hT.eigenvalues i) ^ (n - 1) *
   rayleighDiag hT T' i`, with kernel modes (`hT.eigenvalues i = 0`) vanishing identically for
   `2 ≤ n`.
2. **`GSTR2` (`renyiHalf_weighted_log_le`, `hasDerivAt_log_trace_pow_and_vacuum_cancel`,
   `rayleigh_renyiHalf_defect_deriv_le_of_summed`, `rayleigh_renyiHalf_defect_deriv_le`):**
   Exact bulk vacuum cancellation (`4L * (μ_{i₀} / λ_0) - 4L * (μ_{i₀} / λ_0) = 0`) on
   `tracePowDefect (T b) (2 * L)` (`1 ≤ L`), combined with the elementary Rényi-`1/2` / KL bound
   `∑ t_i^2 log(1 / t_i^2) ≤ (1 + ∑ t_i^2) * (2 log(1 + ∑ t_i) - log(1 + ∑ t_i^2))` so that
   summed (eigenbasis-free) or level-wise Rayleigh relative rate bounds `(γ_dn, γ_up)` yield
   `rayleighDefectDeriv hT T' i₀ L ≤ 2 * γ_dn * tracePowDefect (T β) L +
   γ_up * tracePowDefect (T β) (2 * L)` with zero cardinality factor `|I|` and zero eigenvalue
   branch derivatives.
3. **`GSTR3` (`hasDerivAt_gramSlice_entry`, `gramSlice_hasDerivAt_polyAxis0Defect`,
   `polyAxis0Defect_interval_stretch_of_rayleigh`,
   `exactAxis0Defect_of_eventually_rayleigh_stretch`,
   `swapDefect4D_rung_of_eventually_rayleigh_stretch`):**
   Proves unconditional entrywise `HasDerivAt` of `gramSlice G M R b (K := K)` at every `0 < β`,
   binds `GSTR2` to `polyAxis0Defect G R b K (2 * L) M`, integrates across `Set.Icc β₀ β₁` via
   `sublevel_stretch_Icc`, sends `K → ∞` via `tendsto_polyAxis0Defect` to `exactAxis0Defect`, and
   welds the `1 / 45` bar into `swapDefect4D G (charPlaq G R) β₁ (32 * N) ≤ 1 / 80` via
   `OptimalFourDimSymBoxContraction4D.swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`.
4. **`GSTR4` (`crossing2x2_top_not_diff_and_smooth_defect`,
   `crossing3x3_excited_crossing_rayleigh_bound`, `su2_su3_gramSlice_concrete_checks`):**
   Concrete `2 × 2` (`diag(1 + b, 1 - b)`) and `3 × 3` (`diag(3, 1 + b, 1 - b)`) crossing families
   at `b = 0` where sorted eigenvalues fail `DifferentiableAt` while `GSTR1`–`GSTR2` hold smoothly
   right through `b = 0`, plus unconditional `SU(2)` and `SU(3)` checks at `β = 0`, `β > 0`, and
   `K = 0`.

## Attribution & Freshness (`W = 0` on classical tools)

Cyclic trace differentiation, fixed-point spectral decomposition, Gibbs/KL `log u ≤ u - 1`, and
compact-domain Leibniz integration are classical (`W = 0`). Real-matrix `TD1`–`TD3` with all
nonzero eigenvalues appeared in `Aperanton.SliceTransferDeriv4D`; new here are `[RCLike 𝕜]`
polymorphism with kernel vanishing, the card-free Rényi-`1/2` Rayleigh slope inequality,
unconditional `β > 0` differentiability of `gramSlice`, finite-`K` `Icc` stretch + `K → ∞` limit
transfer, and the eigenvalue-crossing foils.

## What this file does not prove

* Uniform-in-`(K, N)` single-point Rayleigh relative rate bounds `(γ_dn, γ_up)` on `gramSlice` for
  `K ≥ 1` are not proved here; they enter as explicit hypotheses in `GSTR3`.
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

open Filter Set Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 1 (`GSTR1`): `[RCLike 𝕜]` Matrix Power Trace Derivative & Fixed-Point Rayleigh Sum -/

/-- Directional derivative of `A ^ n` along `T'` over `[RCLike 𝕜]`:
    `∑ k ∈ Finset.range n, A ^ k * T' * A ^ (n - 1 - k)`. -/
def matrixPowDeriv {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    (A T' : Matrix I I 𝕜) (n : ℕ) : Matrix I I 𝕜 :=
  ∑ k ∈ Finset.range n, A ^ k * T' * A ^ (n - 1 - k)

/-- Single-point diagonal Rayleigh numerator of `T'` in the eigenbasis `hA.eigenvectorUnitary` of a
    Hermitian matrix `A` at a single fixed parameter:
    `μ_i = Re ((U* T' U)_{ii})`. Requires zero parameter-differentiability of `U`. -/
def rayleighDiag {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : A.IsHermitian) (T' : Matrix I I 𝕜) (i : I) : ℝ :=
  RCLike.re ((star (hA.eigenvectorUnitary : Matrix I I 𝕜) * T' *
    (hA.eigenvectorUnitary : Matrix I I 𝕜)) i i)

private lemma matrixPowDeriv_zero {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    (A T' : Matrix I I 𝕜) : matrixPowDeriv A T' 0 = 0 := by
  simp [matrixPowDeriv]

private lemma matrixPowDeriv_succ {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    (A T' : Matrix I I 𝕜) (n : ℕ) :
    matrixPowDeriv A T' (n + 1) = matrixPowDeriv A T' n * A + A ^ n * T' := by
  unfold matrixPowDeriv
  rw [Finset.sum_range_succ, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have heq : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
    rw [heq, pow_succ, ← Matrix.mul_assoc]
  · have heq : n + 1 - 1 - n = 0 := by omega
    rw [heq, pow_zero, Matrix.mul_one]

private lemma trace_matrixPowDeriv {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    (A T' : Matrix I I 𝕜) (n : ℕ) :
    (matrixPowDeriv A T' n).trace = n • (A ^ (n - 1) * T').trace := by
  unfold matrixPowDeriv
  rw [Matrix.trace_sum]
  have hterm : ∀ k ∈ Finset.range n,
      (A ^ k * T' * A ^ (n - 1 - k)).trace = (A ^ (n - 1) * T').trace := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have heq : n - 1 - k + k = n - 1 := by omega
    rw [Matrix.trace_mul_cycle, ← pow_add, heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

private lemma hasDerivAt_matrix_mul_entry {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I]
    {A B : ℝ → Matrix I I 𝕜} {A' B' : Matrix I I 𝕜} {β : ℝ}
    (hA : ∀ i j : I, HasDerivAt (fun b ↦ A b i j) (A' i j) β)
    (hB : ∀ i j : I, HasDerivAt (fun b ↦ B b i j) (B' i j) β) (i j : I) :
    HasDerivAt (fun b ↦ (A b * B b) i j) ((A' * B β + A β * B') i j) β := by
  have hsum : HasDerivAt (fun b ↦ ∑ k : I, A b i k * B b k j)
      (∑ k : I, (A' i k * B β k j + A β i k * B' k j)) β :=
    HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  have e1 : (fun b ↦ (A b * B b) i j) = fun b ↦ ∑ k : I, A b i k * B b k j := by
    funext b
    rw [Matrix.mul_apply]
  have e2 : (A' * B β + A β * B') i j = ∑ k : I, (A' i k * B β k j + A β i k * B' k j) := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [e1, e2]
  exact hsum

private lemma hasDerivAt_matrix_pow_entry {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hT : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β) (n : ℕ) :
    ∀ i j : I, HasDerivAt (fun b ↦ (T b ^ n) i j) (matrixPowDeriv (T β) T' n i j) β := by
  induction n with
  | zero =>
    intro i j
    have e : (fun b ↦ (T b ^ 0) i j) = fun _ ↦ (1 : Matrix I I 𝕜) i j := by
      funext b
      rw [pow_zero]
    rw [e, matrixPowDeriv_zero]
    exact hasDerivAt_const β _
  | succ n ih =>
    intro i j
    have h := hasDerivAt_matrix_mul_entry ih hT i j
    have e : (fun b ↦ (T b ^ (n + 1)) i j) = fun b ↦ (T b ^ n * T b) i j := by
      funext b
      rw [pow_succ]
    rw [e, matrixPowDeriv_succ]
    exact h

/-- **`GSTR1a` (`hasDerivAt_matrix_pow_trace_eq_nsmul`).**
    For any `[RCLike 𝕜]` (`ℝ` or `ℂ`), finite index type `I`, `n : ℕ`, and `T : ℝ → Matrix I I 𝕜`
    with entrywise `HasDerivAt` at `β`, `b ↦ (T b ^ n).trace` has derivative
    `n • (T β ^ (n - 1) * T').trace` at `β`, requiring zero commutativity between `T β` and `T'`
    and zero eigenvalue differentiability. -/
theorem hasDerivAt_matrix_pow_trace_eq_nsmul {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hderiv : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β) (n : ℕ) :
    HasDerivAt (fun b ↦ (T b ^ n).trace) (n • (T β ^ (n - 1) * T').trace) β := by
  have hsum : HasDerivAt (fun b ↦ ∑ i : I, (T b ^ n) i i)
      (∑ i : I, matrixPowDeriv (T β) T' n i i) β :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_matrix_pow_entry hderiv n i i
  have htr : ∑ i : I, matrixPowDeriv (T β) T' n i i = n • (T β ^ (n - 1) * T').trace :=
    trace_matrixPowDeriv (T β) T' n
  rw [← htr]
  exact hsum

private lemma unitary_conj_diag_pow {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I 𝕜) (hU_left : star U * U = 1) (hU_right : U * star U = 1)
    (d : I → 𝕜) (m : ℕ) :
    (U * Matrix.diagonal d * star U) ^ m = U * Matrix.diagonal (fun i ↦ (d i) ^ m) * star U := by
  induction m with
  | zero =>
    have hd : (Matrix.diagonal (fun i : I ↦ (d i) ^ 0) : Matrix I I 𝕜) = 1 := by
      simp only [pow_zero]
      exact Matrix.diagonal_one
    rw [pow_zero, hd, Matrix.mul_one, hU_right]
  | succ m ih =>
    rw [pow_succ, ih]
    calc U * Matrix.diagonal (fun i ↦ (d i) ^ m) * star U * (U * Matrix.diagonal d * star U)
        = U * Matrix.diagonal (fun i ↦ (d i) ^ m) * (star U * U) *
            Matrix.diagonal d * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (d i) ^ m) * Matrix.diagonal d) * star U := by
          rw [hU_left, Matrix.mul_one, Matrix.mul_assoc U]
      _ = U * Matrix.diagonal (fun i ↦ (d i) ^ (m + 1)) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]

private lemma ofReal_pow_rclike {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (m : ℕ) :
    (RCLike.ofReal r : 𝕜) ^ m = RCLike.ofReal (r ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ih, RCLike.ofReal_mul]

/-- **`GSTR1b` (`hermitian_pow_mul_trace_eq_sum_rayleigh`).**
    At a single fixed coupling `β` where `hT : (T β).IsHermitian`:
    1. `RCLike.re ((T β ^ n).trace) = ∑ i, (hT.eigenvalues i) ^ n`,
    2. `RCLike.re ((T β ^ (n - 1) * T').trace) = ∑ i, (hT.eigenvalues i) ^ (n - 1) *
       rayleighDiag hT T' i`,
    3. when `2 ≤ n`, kernel modes (`hT.eigenvalues i = 0`) vanish identically, and
    4. under entrywise `HasDerivAt`, `b ↦ RCLike.re ((T b ^ n).trace)` has derivative
       `(n : ℝ) * ∑ i, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i` at `β`. -/
theorem hermitian_pow_mul_trace_eq_sum_rayleigh {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hT : (T β).IsHermitian) (n : ℕ) :
    RCLike.re ((T β ^ n).trace) = ∑ i : I, (hT.eigenvalues i) ^ n ∧
    RCLike.re ((T β ^ (n - 1) * T').trace) =
      ∑ i : I, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i ∧
    (2 ≤ n →
      RCLike.re ((T β ^ (n - 1) * T').trace) =
        ∑ i ∈ Finset.univ.filter (fun i : I ↦ hT.eigenvalues i ≠ 0),
          (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i) ∧
    ((∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β) →
      HasDerivAt (fun b ↦ RCLike.re ((T b ^ n).trace))
        ((n : ℝ) * ∑ i : I, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i) β) := by
  set U : Matrix I I 𝕜 := (hT.eigenvectorUnitary : Matrix I I 𝕜)
  have hU_left : star U * U = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  have hU_right : U * star U = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).2
  have hspec : T β =
      U * Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ hT.eigenvalues) * star U := by
    have hs := hT.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hpow_tr : RCLike.re ((T β ^ n).trace) = ∑ i : I, (hT.eigenvalues i) ^ n := by
    have h1 : (T β ^ n).trace = ∑ i : I, (RCLike.ofReal (hT.eigenvalues i) : 𝕜) ^ n := by
      conv_lhs => rw [hspec]
      rw [unitary_conj_diag_pow U hU_left hU_right _ n, Matrix.trace_mul_cycle, hU_left,
        Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofReal_pow_rclike (𝕜 := 𝕜) (hT.eigenvalues i) n, RCLike.ofReal_re]
  have hray_tr : RCLike.re ((T β ^ (n - 1) * T').trace) =
      ∑ i : I, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i := by
    set B : Matrix I I 𝕜 := star U * T' * U
    have h2 : (T β ^ (n - 1) * T').trace =
        ∑ i : I, (RCLike.ofReal ((hT.eigenvalues i) ^ (n - 1)) : 𝕜) * B i i := by
      have hdiag : (fun i : I ↦ (((RCLike.ofReal : ℝ → 𝕜) ∘ hT.eigenvalues) i) ^ (n - 1)) =
          fun i : I ↦ (RCLike.ofReal ((hT.eigenvalues i) ^ (n - 1)) : 𝕜) := by
        funext i
        exact ofReal_pow_rclike (𝕜 := 𝕜) (hT.eigenvalues i) (n - 1)
      have hcyc : (T β ^ (n - 1) * T').trace =
          (Matrix.diagonal (fun i : I ↦
            RCLike.ofReal ((hT.eigenvalues i) ^ (n - 1))) * B).trace := by
        conv_lhs => rw [hspec]
        rw [unitary_conj_diag_pow U hU_left hU_right _ (n - 1), hdiag]
        have ha1 : U * Matrix.diagonal (fun i ↦ RCLike.ofReal ((hT.eigenvalues i) ^ (n - 1))) *
            star U * T' =
            U * (Matrix.diagonal (fun i ↦ RCLike.ofReal ((hT.eigenvalues i) ^ (n - 1))) *
              (star U * T')) := by
          simp only [Matrix.mul_assoc]
        rw [ha1, Matrix.trace_mul_comm]
        congr 1
        dsimp only [B]
        simp only [Matrix.mul_assoc]
      rw [hcyc]
      unfold Matrix.trace
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.diagonal_mul]
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
    rfl
  refine ⟨hpow_tr, hray_tr, fun hn2 ↦ ?_, fun hderiv ↦ ?_⟩
  · rw [hray_tr]
    have hne : n - 1 ≠ 0 := by omega
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not ↦ ?_
    have hz : hT.eigenvalues i = 0 := by
      by_contra hnz
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)
    rw [hz, zero_pow hne, zero_mul]
  · have hc := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt β
      (hasDerivAt_matrix_pow_trace_eq_nsmul hderiv n)
    have hval : RCLike.reCLM (n • (T β ^ (n - 1) * T').trace) =
        (n : ℝ) * ∑ i : I, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i := by
      rw [RCLike.reCLM_apply, map_nsmul, nsmul_eq_mul, hray_tr]
    rw [← hval]
    exact hc

/-! ## Section 2 (`GSTR2`): Exact Bulk Vacuum Cancellation & Rényi-`1/2` Rayleigh Defect Slope -/

/-- Strictly positive excited index set `{i ≠ i₀ | 0 < λ_i}` at a single point. -/
def excitedPosModes {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : A.IsHermitian) (i₀ : I) : Finset I :=
  (Finset.univ.erase i₀).filter (fun i ↦ 0 < hA.eigenvalues i)

/-- Normalized excited power sum `S_n = ∑_{i ∈ excitedPosModes} (λ_i / λ_{i₀}) ^ n`. -/
def excitedNormSum {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : A.IsHermitian) (i₀ : I) (n : ℕ) : ℝ :=
  ∑ i ∈ excitedPosModes hA i₀, (hA.eigenvalues i / hA.eigenvalues i₀) ^ n

/-- Matrix trace-power swap defect `D_m(A) = 2 log Re tr(A^m) - log Re tr(A^(2m))`. -/
def tracePowDefect {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I 𝕜) (m : ℕ) : ℝ :=
  2 * Real.log (RCLike.re ((A ^ m).trace)) - Real.log (RCLike.re ((A ^ (2 * m)).trace))

/-- Vacuum-cancelled Rayleigh derivative expression for `b ↦ tracePowDefect (T b) (2 * L)` at `β`,
    with `4L * (μ_{i₀} / λ_0)` cancelled identically to zero remainder. -/
def rayleighDefectDeriv {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : A.IsHermitian) (T' : Matrix I I 𝕜) (i₀ : I) (L : ℕ) : ℝ :=
  (4 * (L : ℝ) / (1 + excitedNormSum hA i₀ (2 * L))) *
      ∑ i ∈ excitedPosModes hA i₀,
        (hA.eigenvalues i / hA.eigenvalues i₀) ^ (2 * L) *
          (rayleighDiag hA T' i / hA.eigenvalues i -
            rayleighDiag hA T' i₀ / hA.eigenvalues i₀) -
    (4 * (L : ℝ) / (1 + excitedNormSum hA i₀ (4 * L))) *
      ∑ i ∈ excitedPosModes hA i₀,
        (hA.eigenvalues i / hA.eigenvalues i₀) ^ (4 * L) *
          (rayleighDiag hA T' i / hA.eigenvalues i -
            rayleighDiag hA T' i₀ / hA.eigenvalues i₀)

private lemma excitedNormSum_nonneg {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I 𝕜} (hA : A.IsHermitian) {i₀ : I} (hi₀ : 0 < hA.eigenvalues i₀) (n : ℕ) :
    0 ≤ excitedNormSum hA i₀ n := by
  refine Finset.sum_nonneg fun i hi ↦ pow_nonneg ?_ n
  exact div_nonneg (Finset.mem_filter.mp hi).2.le hi₀.le

private lemma re_trace_pow_eq_vacuum_mul_one_add {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {β : ℝ} (hT : (T β).IsHermitian)
    (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i) {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀)
    {n : ℕ} (hn : 1 ≤ n) :
    RCLike.re ((T β ^ n).trace) =
      (hT.eigenvalues i₀) ^ n * (1 + excitedNormSum hT i₀ n) := by
  have htr := (hermitian_pow_mul_trace_eq_sum_rayleigh (T' := 0) hT n).1
  rw [htr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hfilt : ∑ i ∈ Finset.univ.erase i₀, (hT.eigenvalues i) ^ n =
      ∑ i ∈ excitedPosModes hT i₀, (hT.eigenvalues i) ^ n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi_er hi_not ↦ ?_
    have hle : hT.eigenvalues i ≤ 0 := not_lt.mp fun hpos ↦
      hi_not (Finset.mem_filter.mpr ⟨hi_er, hpos⟩)
    have hz : hT.eigenvalues i = 0 := le_antisymm hle (hnn i)
    rw [hz, zero_pow (by omega)]
  rw [hfilt]
  unfold excitedNormSum
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hi₀.ne')]

private lemma log_trace_pow_deriv_vacuum_split {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hderiv : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β)
    (hT : (T β).IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀) {n : ℕ} (hn : 2 ≤ n) :
    HasDerivAt (fun b ↦ Real.log (RCLike.re ((T b ^ n).trace)))
      ((n : ℝ) * (rayleighDiag hT T' i₀ / hT.eigenvalues i₀) +
        ((n : ℝ) / (1 + excitedNormSum hT i₀ n)) *
          ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
              (rayleighDiag hT T' i / hT.eigenvalues i -
                rayleighDiag hT T' i₀ / hT.eigenvalues i₀)) β := by
  have hn1 : 1 ≤ n := by omega
  have hn_sub : n - 1 ≠ 0 := by omega
  have hZ := re_trace_pow_eq_vacuum_mul_one_add hT hnn hi₀ hn1
  have hS_nn := excitedNormSum_nonneg hT hi₀ n
  have h1S_pos : 0 < 1 + excitedNormSum hT i₀ n := by linarith
  have hZ_pos : 0 < RCLike.re ((T β ^ n).trace) := by
    rw [hZ]
    exact mul_pos (pow_pos hi₀ n) h1S_pos
  have hd_tr := (hermitian_pow_mul_trace_eq_sum_rayleigh (T' := T') hT n).2.2.2 hderiv
  have hd_log := hd_tr.log hZ_pos.ne'
  have hsum_split :
      ∑ i : I, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i =
        (hT.eigenvalues i₀) ^ n *
          (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ +
            ∑ i ∈ excitedPosModes hT i₀,
              (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
                (rayleighDiag hT T' i / hT.eigenvalues i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hfilt : ∑ i ∈ Finset.univ.erase i₀,
        (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i =
        ∑ i ∈ excitedPosModes hT i₀,
          (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi_er hi_not ↦ ?_
      have hle : hT.eigenvalues i ≤ 0 := not_lt.mp fun hpos ↦
        hi_not (Finset.mem_filter.mpr ⟨hi_er, hpos⟩)
      have hz : hT.eigenvalues i = 0 := le_antisymm hle (hnn i)
      rw [hz, zero_pow hn_sub, zero_mul]
    rw [hfilt, mul_add, Finset.mul_sum]
    have hpow0 : (hT.eigenvalues i₀) ^ n = (hT.eigenvalues i₀) ^ (n - 1) * hT.eigenvalues i₀ := by
      rw [← pow_succ]
      congr 1
      omega
    congr 1
    · rw [hpow0]
      have h0ne : hT.eigenvalues i₀ ≠ 0 := hi₀.ne'
      field_simp
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hipos : 0 < hT.eigenvalues i := (Finset.mem_filter.mp hi).2
      have hine : hT.eigenvalues i ≠ 0 := hipos.ne'
      have h0ne : hT.eigenvalues i₀ ≠ 0 := hi₀.ne'
      have hpowi : (hT.eigenvalues i) ^ n = (hT.eigenvalues i) ^ (n - 1) * hT.eigenvalues i := by
        rw [← pow_succ]
        congr 1
        omega
      rw [div_pow, hpowi]
      field_simp
  have hquot :
      ((n : ℝ) * ∑ i : I, (hT.eigenvalues i) ^ (n - 1) * rayleighDiag hT T' i) /
          RCLike.re ((T β ^ n).trace) =
        (n : ℝ) * (rayleighDiag hT T' i₀ / hT.eigenvalues i₀) +
          ((n : ℝ) / (1 + excitedNormSum hT i₀ n)) *
            ∑ i ∈ excitedPosModes hT i₀,
              (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
                (rayleighDiag hT T' i / hT.eigenvalues i -
                  rayleighDiag hT T' i₀ / hT.eigenvalues i₀) := by
    rw [hsum_split, hZ]
    set s0 : ℝ := rayleighDiag hT T' i₀ / hT.eigenvalues i₀
    have hdiff_sum :
        ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
              (rayleighDiag hT T' i / hT.eigenvalues i - s0) =
          (∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
              (rayleighDiag hT T' i / hT.eigenvalues i)) -
            excitedNormSum hT i₀ n * s0 := by
      have hsub : ∀ i ∈ excitedPosModes hT i₀,
          (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
            (rayleighDiag hT T' i / hT.eigenvalues i - s0) =
          (hT.eigenvalues i / hT.eigenvalues i₀) ^ n *
            (rayleighDiag hT T' i / hT.eigenvalues i) -
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ n * s0 := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    rw [hdiff_sum]
    have hp_ne : (hT.eigenvalues i₀) ^ n ≠ 0 := pow_ne_zero n hi₀.ne'
    have h1S_ne : 1 + excitedNormSum hT i₀ n ≠ 0 := h1S_pos.ne'
    field_simp
    ring
  rwa [hquot] at hd_log

/-- **`GSTR2a` (`hasDerivAt_log_trace_pow_and_vacuum_cancel`).**
    Exact bulk vacuum cancellation at `2 * L` vs `4 * L` (`1 ≤ L`):
    `4L * (μ_{i₀} / λ_0) - 4L * (μ_{i₀} / λ_0) = 0` cancels identically with zero remainder,
    expressing the derivative of `tracePowDefect (T b) (2 * L)` purely in terms of excited-to-ground
    relative Rayleigh differences `μ_i / λ_i - μ_{i₀} / λ_0`. -/
theorem hasDerivAt_log_trace_pow_and_vacuum_cancel {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hderiv : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β)
    (hT : (T β).IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀) {L : ℕ} (hL : 1 ≤ L) :
    RCLike.re ((T β ^ (2 * L)).trace) =
      (hT.eigenvalues i₀) ^ (2 * L) * (1 + excitedNormSum hT i₀ (2 * L)) ∧
    RCLike.re ((T β ^ (4 * L)).trace) =
      (hT.eigenvalues i₀) ^ (4 * L) * (1 + excitedNormSum hT i₀ (4 * L)) ∧
    tracePowDefect (T β) L =
      2 * Real.log (1 + excitedNormSum hT i₀ L) -
        Real.log (1 + excitedNormSum hT i₀ (2 * L)) ∧
    tracePowDefect (T β) (2 * L) =
      2 * Real.log (1 + excitedNormSum hT i₀ (2 * L)) -
        Real.log (1 + excitedNormSum hT i₀ (4 * L)) ∧
    HasDerivAt (fun b ↦ tracePowDefect (T b) (2 * L))
      (rayleighDefectDeriv hT T' i₀ L) β := by
  have h2L1 : 1 ≤ 2 * L := by omega
  have h4L1 : 1 ≤ 4 * L := by omega
  have h2L2 : 2 ≤ 2 * L := by omega
  have h4L2 : 2 ≤ 4 * L := by omega
  have hZ_L := re_trace_pow_eq_vacuum_mul_one_add hT hnn hi₀ hL
  have hZ_2L := re_trace_pow_eq_vacuum_mul_one_add hT hnn hi₀ h2L1
  have hZ_4L := re_trace_pow_eq_vacuum_mul_one_add hT hnn hi₀ h4L1
  have hdef_L : tracePowDefect (T β) L =
      2 * Real.log (1 + excitedNormSum hT i₀ L) -
        Real.log (1 + excitedNormSum hT i₀ (2 * L)) := by
    have h1 : 0 < 1 + excitedNormSum hT i₀ L := by linarith [excitedNormSum_nonneg hT hi₀ L]
    have h2 : 0 < 1 + excitedNormSum hT i₀ (2 * L) := by
      linarith [excitedNormSum_nonneg hT hi₀ (2 * L)]
    unfold tracePowDefect
    rw [hZ_L, hZ_2L, Real.log_mul (pow_pos hi₀ L).ne' h1.ne',
      Real.log_mul (pow_pos hi₀ (2 * L)).ne' h2.ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hdef_2L : tracePowDefect (T β) (2 * L) =
      2 * Real.log (1 + excitedNormSum hT i₀ (2 * L)) -
        Real.log (1 + excitedNormSum hT i₀ (4 * L)) := by
    have h2 : 0 < 1 + excitedNormSum hT i₀ (2 * L) := by
      linarith [excitedNormSum_nonneg hT hi₀ (2 * L)]
    have h4 : 0 < 1 + excitedNormSum hT i₀ (4 * L) := by
      linarith [excitedNormSum_nonneg hT hi₀ (4 * L)]
    have he4 : 2 * (2 * L) = 4 * L := by ring
    unfold tracePowDefect
    rw [he4, hZ_2L, hZ_4L, Real.log_mul (pow_pos hi₀ (2 * L)).ne' h2.ne',
      Real.log_mul (pow_pos hi₀ (4 * L)).ne' h4.ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hd1 := (log_trace_pow_deriv_vacuum_split hderiv hT hnn hi₀ h2L2).const_mul 2
  have hd2 := log_trace_pow_deriv_vacuum_split hderiv hT hnn hi₀ h4L2
  have hsub := hd1.sub hd2
  have heq_fn :
      ((fun y ↦ 2 * Real.log (RCLike.re ((T y ^ (2 * L)).trace))) -
        fun b ↦ Real.log (RCLike.re ((T b ^ (4 * L)).trace))) =
      fun b ↦ tracePowDefect (T b) (2 * L) := by
    funext b
    simp only [Pi.sub_apply, tracePowDefect]
    have he4 : 2 * (2 * L) = 4 * L := by ring
    rw [he4]
  have heq_val :
      2 * (((2 * L : ℕ) : ℝ) * (rayleighDiag hT T' i₀ / hT.eigenvalues i₀) +
          (((2 * L : ℕ) : ℝ) / (1 + excitedNormSum hT i₀ (2 * L))) *
            ∑ i ∈ excitedPosModes hT i₀,
              (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L) *
                (rayleighDiag hT T' i / hT.eigenvalues i -
                  rayleighDiag hT T' i₀ / hT.eigenvalues i₀)) -
        (((4 * L : ℕ) : ℝ) * (rayleighDiag hT T' i₀ / hT.eigenvalues i₀) +
          (((4 * L : ℕ) : ℝ) / (1 + excitedNormSum hT i₀ (4 * L))) *
            ∑ i ∈ excitedPosModes hT i₀,
              (hT.eigenvalues i / hT.eigenvalues i₀) ^ (4 * L) *
                (rayleighDiag hT T' i / hT.eigenvalues i -
                  rayleighDiag hT T' i₀ / hT.eigenvalues i₀)) =
        rayleighDefectDeriv hT T' i₀ L := by
    unfold rayleighDefectDeriv
    push_cast
    ring
  rw [heq_fn, heq_val] at hsub
  exact ⟨hZ_2L, hZ_4L, hdef_L, hdef_2L, hsub⟩

/-- **`GSTR2b_kl` (`renyiHalf_weighted_log_le`).**
    Dimension-free Rényi-`1/2` / KL inequality proved purely from `Real.log_le_sub_one_of_pos`:
    for any finite set `E` and `t : I → ℝ` with `∀ i ∈ E, 0 < t i`,
    `∑ i ∈ E, (t i)^2 * log(1 / (t i)^2) ≤ (1 + ∑ (t i)^2) * (2 log(1 + ∑ t i) -
    2 log(1 + ∑ (t i)^2)) ≤ (1 + ∑ (t i)^2) * (2 log(1 + ∑ t i) - log(1 + ∑ (t i)^2))`. -/
theorem renyiHalf_weighted_log_le {I : Type*} (E : Finset I) (t : I → ℝ)
    (ht : ∀ i ∈ E, 0 < t i) :
    (∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
      (1 + ∑ i ∈ E, (t i) ^ 2) *
        (2 * Real.log (1 + ∑ i ∈ E, t i) - 2 * Real.log (1 + ∑ i ∈ E, (t i) ^ 2))) ∧
    (∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
      (1 + ∑ i ∈ E, (t i) ^ 2) *
        (2 * Real.log (1 + ∑ i ∈ E, t i) - Real.log (1 + ∑ i ∈ E, (t i) ^ 2))) := by
  set S₁ : ℝ := ∑ i ∈ E, t i
  set S₂ : ℝ := ∑ i ∈ E, (t i) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i hi ↦ (ht i hi).le
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (t i)
  have h1S₁ : 0 < 1 + S₁ := by linarith
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have hterm : ∀ i ∈ E,
      (t i) ^ 2 * Real.log (1 / (t i) ^ 2) +
          2 * (t i) ^ 2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) ≤
        2 * t i * (1 + S₂) / (1 + S₁) - 2 * (t i) ^ 2 := by
    intro i hi
    have hti : 0 < t i := ht i hi
    have hy : 0 < (1 + S₂) / (t i * (1 + S₁)) :=
      div_pos h1S₂ (mul_pos hti h1S₁)
    have hlog := Real.log_le_sub_one_of_pos hy
    have hlog_eq : 2 * Real.log ((1 + S₂) / (t i * (1 + S₁))) =
        Real.log (1 / (t i) ^ 2) + 2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) := by
      rw [Real.log_div h1S₂.ne' (mul_pos hti h1S₁).ne',
        Real.log_mul hti.ne' h1S₁.ne', one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    have hmul := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (t i)))
    have hlhs : (2 * (t i) ^ 2) * Real.log ((1 + S₂) / (t i * (1 + S₁))) =
        (t i) ^ 2 * Real.log (1 / (t i) ^ 2) +
          2 * (t i) ^ 2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) := by
      calc (2 * (t i) ^ 2) * Real.log ((1 + S₂) / (t i * (1 + S₁)))
          = (t i) ^ 2 * (2 * Real.log ((1 + S₂) / (t i * (1 + S₁)))) := by ring
        _ = (t i) ^ 2 * Real.log (1 / (t i) ^ 2) +
              2 * (t i) ^ 2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) := by
            rw [hlog_eq]
            ring
    have hrhs : (2 * (t i) ^ 2) * ((1 + S₂) / (t i * (1 + S₁)) - 1) =
        2 * t i * (1 + S₂) / (1 + S₁) - 2 * (t i) ^ 2 := by
      have htne : t i ≠ 0 := hti.ne'
      have h1ne : 1 + S₁ ≠ 0 := h1S₁.ne'
      field_simp
    rwa [hlhs, hrhs] at hmul
  have h0_bound :
      2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) ≤
        2 * (1 + S₂) / (1 + S₁) - 2 := by
    have hy₀ : 0 < (1 + S₂) / (1 + S₁) := div_pos h1S₂ h1S₁
    have hlog₀ := Real.log_le_sub_one_of_pos hy₀
    rw [Real.log_div h1S₂.ne' h1S₁.ne'] at hlog₀
    linear_combination 2 * hlog₀
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_le
  have hlhs_sum :
      ∑ i ∈ E, 2 * (t i) ^ 2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) =
        2 * S₂ * (Real.log (1 + S₂) - Real.log (1 + S₁)) := by
    have he : ∀ i ∈ E, 2 * (t i) ^ 2 * (Real.log (1 + S₂) - Real.log (1 + S₁)) =
        (t i) ^ 2 * (2 * (Real.log (1 + S₂) - Real.log (1 + S₁))) := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
    ring
  have hrhs_sum :
      (∑ i ∈ E, 2 * t i * (1 + S₂) / (1 + S₁)) - ∑ i ∈ E, 2 * (t i) ^ 2 =
        2 * S₁ * (1 + S₂) / (1 + S₁) - 2 * S₂ := by
    have he1 : ∀ i ∈ E, 2 * t i * (1 + S₂) / (1 + S₁) =
        t i * (2 * (1 + S₂) / (1 + S₁)) := fun i _ ↦ by ring
    have he2 : ∀ i ∈ E, 2 * (t i) ^ 2 = (t i) ^ 2 * 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl he1, Finset.sum_congr rfl he2, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hlhs_sum, hrhs_sum] at hsum_le
  have htotal :
      (∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2)) +
          2 * (1 + S₂) * (Real.log (1 + S₂) - Real.log (1 + S₁)) ≤ 0 := by
    have hcancel :
        (2 * (1 + S₂) / (1 + S₁) - 2) + (2 * S₁ * (1 + S₂) / (1 + S₁) - 2 * S₂) = 0 := by
      have h1ne : 1 + S₁ ≠ 0 := h1S₁.ne'
      field_simp
      ring
    have hadd := add_le_add h0_bound hsum_le
    rw [hcancel] at hadd
    linear_combination hadd
  have hsharp :
      ∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
        (1 + S₂) * (2 * Real.log (1 + S₁) - 2 * Real.log (1 + S₂)) := by
    linarith
  have hlogS₂ : 0 ≤ Real.log (1 + S₂) := Real.log_nonneg (by linarith)
  have hextra : 0 ≤ (1 + S₂) * Real.log (1 + S₂) := mul_nonneg h1S₂.le hlogS₂
  exact ⟨hsharp, by linarith⟩

/-- **`GSTR2b_sum` (`rayleigh_renyiHalf_defect_deriv_le_of_summed`).**
    Summed (thermal-mean, eigenbasis-free on degenerate eigenspaces; `§9BI.3`) form of the
    Rényi-`1/2` Rayleigh defect slope bound: if the `q_i^(2L)`- and `q_i^(4L)`-weighted excited
    sums satisfy
    `∑ q_i^(2L) (μ_i/λ_i - μ_0/λ_0) ≤ γ_dn * ∑ q_i^(2L) log(λ_0/λ_i)` and
    `∑ q_i^(4L) (μ_0/λ_0 - μ_i/λ_i) ≤ γ_up * ∑ q_i^(4L) log(λ_0/λ_i)`, then
    `rayleighDefectDeriv hT T' i₀ L ≤ 2 * γ_dn * tracePowDefect (T β) L +
    γ_up * tracePowDefect (T β) (2 * L)`. -/
theorem rayleigh_renyiHalf_defect_deriv_le_of_summed {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hderiv : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β)
    (hT : (T β).IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀) (htop : ∀ i : I, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    {L : ℕ} (hL : 1 ≤ L) {γ_dn γ_up : ℝ} (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hdn_sum :
      ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L) *
          (rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀) ≤
      γ_dn * ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L) *
          Real.log (hT.eigenvalues i₀ / hT.eigenvalues i))
    (hup_sum :
      ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ (4 * L) *
          (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ - rayleighDiag hT T' i / hT.eigenvalues i) ≤
      γ_up * ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ (4 * L) *
          Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) :
    hT.eigenvalues i₀ = Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ hT.eigenvalues ∧
    HasDerivAt (fun b ↦ tracePowDefect (T b) (2 * L))
      (rayleighDefectDeriv hT T' i₀ L) β ∧
    rayleighDefectDeriv hT T' i₀ L ≤
      2 * γ_dn * tracePowDefect (T β) L + γ_up * tracePowDefect (T β) (2 * L) := by
  have hsup : hT.eigenvalues i₀ = Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ hT.eigenvalues :=
    le_antisymm (Finset.le_sup' hT.eigenvalues (Finset.mem_univ i₀))
      (Finset.sup'_le _ _ fun i _ ↦ htop i)
  obtain ⟨-, -, hdef_L, hdef_2L, hhd⟩ :=
    hasDerivAt_log_trace_pow_and_vacuum_cancel hderiv hT hnn hi₀ hL
  set E := excitedPosModes hT i₀
  set q : I → ℝ := fun i ↦ hT.eigenvalues i / hT.eigenvalues i₀
  have hq_pos : ∀ i ∈ E, 0 < q i := fun i hi ↦
    div_pos (Finset.mem_filter.mp hi).2 hi₀
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_scale : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ E,
      Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) =
        Real.log (1 / ((q i) ^ m) ^ 2) / (2 * (m : ℝ)) := by
    intro m hm i hi
    have hinv_eq : hT.eigenvalues i₀ / hT.eigenvalues i = (q i)⁻¹ := by
      dsimp [q]
      rw [inv_div]
    have hlhs : Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) = -Real.log (q i) := by
      rw [hinv_eq, Real.log_inv]
    have hrhs : Real.log (1 / ((q i) ^ m) ^ 2) = -(2 * (m : ℝ) * Real.log (q i)) := by
      rw [one_div, Real.log_inv, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    rw [hlhs, hrhs]
    field_simp
  have h1_2L_pos : 0 < 1 + excitedNormSum hT i₀ (2 * L) := by
    linarith [excitedNormSum_nonneg hT hi₀ (2 * L)]
  have hsum_dn :
      (4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (2 * L))) *
          ∑ i ∈ E, (q i) ^ (2 * L) *
            (rayleighDiag hT T' i / hT.eigenvalues i -
              rayleighDiag hT T' i₀ / hT.eigenvalues i₀) ≤
        2 * γ_dn * tracePowDefect (T β) L := by
    have hrw1 : γ_dn * ∑ i ∈ E, (q i) ^ (2 * L) * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) =
        (γ_dn / (2 * (L : ℝ))) * ∑ i ∈ E, ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2) := by
      have hcongr : ∑ i ∈ E, (q i) ^ (2 * L) * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) =
          ∑ i ∈ E, (((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2)) * (1 / (2 * (L : ℝ))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hlog_scale L hL i hi]
        have hp : (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := by ring
        rw [hp]
        ring
      rw [hcongr, ← Finset.sum_mul]
      ring
    have hsum1 : ∑ i ∈ E, (q i) ^ (2 * L) *
          (rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀) ≤
        (γ_dn / (2 * (L : ℝ))) * ∑ i ∈ E, ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2) :=
      hdn_sum.trans_eq hrw1
    have hkl := (renyiHalf_weighted_log_le E (fun i ↦ (q i) ^ L)
      (fun i hi ↦ pow_pos (hq_pos i hi) L)).2
    have hS_L : ∑ i ∈ E, (q i) ^ L = excitedNormSum hT i₀ L := rfl
    have hS_2L : ∑ i ∈ E, ((q i) ^ L) ^ 2 = excitedNormSum hT i₀ (2 * L) := by
      unfold excitedNormSum
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hS_L, hS_2L] at hkl
    have hc_nn : 0 ≤ 4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (2 * L)) :=
      div_nonneg (by positivity) h1_2L_pos.le
    have hc2_nn : 0 ≤ γ_dn / (2 * (L : ℝ)) := div_nonneg hγ_dn (by positivity)
    have hcomb := mul_le_mul_of_nonneg_left
      (hsum1.trans (mul_le_mul_of_nonneg_left hkl hc2_nn)) hc_nn
    have hsimp :
        (4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (2 * L))) *
            ((γ_dn / (2 * (L : ℝ))) *
              ((1 + excitedNormSum hT i₀ (2 * L)) *
                (2 * Real.log (1 + excitedNormSum hT i₀ L) -
                  Real.log (1 + excitedNormSum hT i₀ (2 * L))))) =
          2 * γ_dn * tracePowDefect (T β) L := by
      rw [hdef_L]
      have hLne : (L : ℝ) ≠ 0 := hLR_pos.ne'
      have h1ne : 1 + excitedNormSum hT i₀ (2 * L) ≠ 0 := h1_2L_pos.ne'
      field_simp
      ring
    rwa [hsimp] at hcomb
  have h1_4L_pos : 0 < 1 + excitedNormSum hT i₀ (4 * L) := by
    linarith [excitedNormSum_nonneg hT hi₀ (4 * L)]
  have hsum_up :
      -(4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (4 * L))) *
          ∑ i ∈ E, (q i) ^ (4 * L) *
            (rayleighDiag hT T' i / hT.eigenvalues i -
              rayleighDiag hT T' i₀ / hT.eigenvalues i₀) ≤
        γ_up * tracePowDefect (T β) (2 * L) := by
    have hflip :
        -(4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (4 * L))) *
            ∑ i ∈ E, (q i) ^ (4 * L) *
              (rayleighDiag hT T' i / hT.eigenvalues i -
                rayleighDiag hT T' i₀ / hT.eigenvalues i₀) =
          (4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (4 * L))) *
            ∑ i ∈ E, (q i) ^ (4 * L) *
              (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ -
                rayleighDiag hT T' i / hT.eigenvalues i) := by
      have hn : ∀ i ∈ E,
          (q i) ^ (4 * L) *
            (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ -
              rayleighDiag hT T' i / hT.eigenvalues i) =
          -((q i) ^ (4 * L) *
            (rayleighDiag hT T' i / hT.eigenvalues i -
              rayleighDiag hT T' i₀ / hT.eigenvalues i₀)) := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hn, Finset.sum_neg_distrib]
      ring
    rw [hflip]
    have h2L1 : 1 ≤ 2 * L := by omega
    have hrw2 : γ_up * ∑ i ∈ E, (q i) ^ (4 * L) * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) =
        (γ_up / (4 * (L : ℝ))) *
          ∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2 * Real.log (1 / ((q i) ^ (2 * L)) ^ 2) := by
      have hcongr : ∑ i ∈ E, (q i) ^ (4 * L) * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) =
          ∑ i ∈ E,
            (((q i) ^ (2 * L)) ^ 2 * Real.log (1 / ((q i) ^ (2 * L)) ^ 2)) *
              (1 / (4 * (L : ℝ))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hlog_scale (2 * L) h2L1 i hi]
        have hp : (q i) ^ (4 * L) = ((q i) ^ (2 * L)) ^ 2 := by ring
        have hc : (2 * ((2 * L : ℕ) : ℝ)) = 4 * (L : ℝ) := by push_cast; ring
        rw [hp, hc]
        ring
      rw [hcongr, ← Finset.sum_mul]
      ring
    have hsum2 : ∑ i ∈ E, (q i) ^ (4 * L) *
          (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ - rayleighDiag hT T' i / hT.eigenvalues i) ≤
        (γ_up / (4 * (L : ℝ))) *
          ∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2 * Real.log (1 / ((q i) ^ (2 * L)) ^ 2) :=
      hup_sum.trans_eq hrw2
    have hkl := (renyiHalf_weighted_log_le E (fun i ↦ (q i) ^ (2 * L))
      (fun i hi ↦ pow_pos (hq_pos i hi) (2 * L))).2
    have hS_2L : ∑ i ∈ E, (q i) ^ (2 * L) = excitedNormSum hT i₀ (2 * L) := rfl
    have hS_4L : ∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2 = excitedNormSum hT i₀ (4 * L) := by
      unfold excitedNormSum
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hS_2L, hS_4L] at hkl
    have hc_nn : 0 ≤ 4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (4 * L)) :=
      div_nonneg (by positivity) h1_4L_pos.le
    have hc2_nn : 0 ≤ γ_up / (4 * (L : ℝ)) := div_nonneg hγ_up (by positivity)
    have hcomb := mul_le_mul_of_nonneg_left
      (hsum2.trans (mul_le_mul_of_nonneg_left hkl hc2_nn)) hc_nn
    have hsimp :
        (4 * (L : ℝ) / (1 + excitedNormSum hT i₀ (4 * L))) *
            ((γ_up / (4 * (L : ℝ))) *
              ((1 + excitedNormSum hT i₀ (4 * L)) *
                (2 * Real.log (1 + excitedNormSum hT i₀ (2 * L)) -
                  Real.log (1 + excitedNormSum hT i₀ (4 * L))))) =
          γ_up * tracePowDefect (T β) (2 * L) := by
      rw [hdef_2L]
      have hLne : (L : ℝ) ≠ 0 := hLR_pos.ne'
      have h1ne : 1 + excitedNormSum hT i₀ (4 * L) ≠ 0 := h1_4L_pos.ne'
      field_simp
    rwa [hsimp] at hcomb
  refine ⟨hsup, hhd, ?_⟩
  unfold rayleighDefectDeriv
  linear_combination hsum_dn + hsum_up

/-- **`GSTR2b` (`rayleigh_renyiHalf_defect_deriv_le`).**
    Under single-point Rayleigh relative rate bounds `(γ_dn, γ_up)` on `excitedPosModes hT i₀`,
    with `hT.eigenvalues i₀` maximizing `hT.eigenvalues` (`0 ≤ hT.eigenvalues i ≤ λ_0`, `0 < λ_0`),
    `rayleighDefectDeriv hT T' i₀ L ≤ 2 * γ_dn * tracePowDefect (T β) L +
    γ_up * tracePowDefect (T β) (2 * L)` with zero mode-cardinality factor `|I|` and zero
    eigenvalue branch derivatives. -/
theorem rayleigh_renyiHalf_defect_deriv_le {𝕜 : Type*} [RCLike 𝕜]
    {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ → Matrix I I 𝕜} {T' : Matrix I I 𝕜} {β : ℝ}
    (hderiv : ∀ i j : I, HasDerivAt (fun b ↦ T b i j) (T' i j) β)
    (hT : (T β).IsHermitian) (hnn : ∀ i : I, 0 ≤ hT.eigenvalues i)
    {i₀ : I} (hi₀ : 0 < hT.eigenvalues i₀) (htop : ∀ i : I, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    {L : ℕ} (hL : 1 ≤ L) {γ_dn γ_up : ℝ} (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hdn : ∀ i ∈ excitedPosModes hT i₀,
      rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀ ≤
        γ_dn * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i))
    (hup : ∀ i ∈ excitedPosModes hT i₀,
      rayleighDiag hT T' i₀ / hT.eigenvalues i₀ - rayleighDiag hT T' i / hT.eigenvalues i ≤
        γ_up * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) :
    hT.eigenvalues i₀ = Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ hT.eigenvalues ∧
    HasDerivAt (fun b ↦ tracePowDefect (T b) (2 * L))
      (rayleighDefectDeriv hT T' i₀ L) β ∧
    rayleighDefectDeriv hT T' i₀ L ≤
      2 * γ_dn * tracePowDefect (T β) L + γ_up * tracePowDefect (T β) (2 * L) := by
  refine rayleigh_renyiHalf_defect_deriv_le_of_summed hderiv hT hnn hi₀ htop hL hγ_dn hγ_up ?_ ?_
  · calc ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L) *
              (rayleighDiag hT T' i / hT.eigenvalues i -
                rayleighDiag hT T' i₀ / hT.eigenvalues i₀)
        ≤ ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L) *
              (γ_dn * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hdn i hi) ?_
          exact pow_nonneg (div_nonneg (Finset.mem_filter.mp hi).2.le hi₀.le) (2 * L)
      _ = γ_dn * ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ (2 * L) *
              Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  · calc ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ (4 * L) *
              (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ -
                rayleighDiag hT T' i / hT.eigenvalues i)
        ≤ ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ (4 * L) *
              (γ_up * Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hup i hi) ?_
          exact pow_nonneg (div_nonneg (Finset.mem_filter.mp hi).2.le hi₀.le) (4 * L)
      _ = γ_up * ∑ i ∈ excitedPosModes hT i₀,
            (hT.eigenvalues i / hT.eigenvalues i₀) ^ (4 * L) *
              Real.log (hT.eigenvalues i₀ / hT.eigenvalues i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ## Section 3 (`GSTR3`): `gramSlice` Differentiability, `Icc` Stretch, and `K → ∞` Rung -/

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {β : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) β) :
    HasDerivAt (fun b ↦ ∏ i ∈ s, f i b)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j β) β := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const β 1
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := ha.mul hs
    have heq_fn : (fun b ↦ ∏ i ∈ insert a s, f i b) =
        fun b ↦ f a b * ∏ i ∈ s, f i b := by
      funext b
      exact Finset.prod_insert has
    have heq_val :
        f' a * (∏ i ∈ s, f i β) + f a β * (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j β) =
          ∑ i ∈ insert a s, f' i * ∏ j ∈ (insert a s).erase i, f j β := by
      rw [Finset.sum_insert has, Finset.erase_insert has, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ has (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm,
        Finset.prod_insert (fun h ↦ has (Finset.mem_of_mem_erase h))]
      ring
    rw [heq_fn, ← heq_val]
    exact hmul

/-- Coupling derivative of `wPoly G R b K g`. -/
def wPolyDeriv (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) : ℝ :=
  ∑ n ∈ Finset.range (K + 1),
    ((n : ℝ) * (β * shiftedChar G R g) ^ (n - 1) * shiftedChar G R g) / (n.factorial : ℝ)

/-- Coupling derivative of `spatWeight3D G R b K V`. -/
def spatWeight3DDeriv (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  ∑ p : Plaquette3D M,
    wPolyDeriv G R β K (plaquetteHolonomy3D V p) *
      ∏ q ∈ @Finset.erase _ (Classical.decEq _) Finset.univ p,
        wPoly G R β K (plaquetteHolonomy3D V q)

/-- Coupling derivative of `halfSpat3D G R b K V` on `0 < β`. -/
def halfSpat3DDeriv (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  spatWeight3DDeriv G R β K V / (2 * halfSpat3D G R β K V)

private def sqrtPowFact (n : ℕ) (b : ℝ) : ℝ :=
  Real.sqrt (b ^ n / (n.factorial : ℝ))

private def sqrtPowFactDeriv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, b =>
      (((m + 1 : ℕ) : ℝ) * b ^ m / ((m + 1).factorial : ℝ)) /
        (2 * Real.sqrt (b ^ (m + 1) / ((m + 1).factorial : ℝ)))

/-- Coupling derivative of `polyModeFn G R b γ g` on `0 < β`. -/
def polyModeFnDeriv (G : Type*) [Group G] [TopologicalSpace G] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (γ : PolyMode d K) (g : G) : ℝ :=
  sqrtPowFactDeriv γ.deg.1 β * ∏ r : Fin γ.deg.1, baseModeFn G R (γ.modes r) g

/-- Coupling derivative of `rawSliceFeat G R b Γ V` on `0 < β`. -/
def rawSliceFeatDeriv (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  halfSpat3DDeriv G R β K V * (∏ e : Link3D M, polyModeFn G R β (Γ e) (V e)) +
    halfSpat3D G R β K V *
      ∑ e : Link3D M, polyModeFnDeriv G R β (Γ e) (V e) *
        ∏ e' ∈ @Finset.erase _ (Classical.decEq _) Finset.univ e,
          polyModeFn G R β (Γ e') (V e')

/-- Coupling derivative of `avgSliceFeat G R b Γ V` on `0 < β`. -/
def avgSliceFeatDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  ∫ g : Site3D M → G, rawSliceFeatDeriv G R β Γ (gauge3D g V) ∂(siteHaar3D G M)

/-- Entrywise coupling derivative matrix of `gramSlice G M R b (K := K)` on `0 < β`. -/
def gramSliceDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D M → G,
    (avgSliceFeatDeriv G R β Γ V * avgSliceFeat G R β Δ V +
      avgSliceFeat G R β Γ V * avgSliceFeatDeriv G R β Δ V) ∂(sliceHaar3D G M)

private lemma hasDerivAt_wPoly (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) :
    HasDerivAt (fun b ↦ wPoly G R b K g) (wPolyDeriv G R β K g) β := by
  unfold wPoly wPolyDeriv
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hd := (((hasDerivAt_id β).mul_const (shiftedChar G R g)).pow n).div_const (n.factorial : ℝ)
  simpa only [id_eq, one_mul, Pi.pow_apply] using hd

private lemma continuous_wPoly_pair (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (K : ℕ) :
    Continuous (fun p : ℝ × G ↦ wPoly G R p.1 K p.2) := by
  unfold wPoly shiftedChar
  refine continuous_finsetSum _ fun n _ ↦ ?_
  exact (((continuous_fst.mul
    ((continuous_const.add (continuous_charPlaq G R)).comp continuous_snd)).pow n).div_const _)

private lemma continuous_wPolyDeriv_pair (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (K : ℕ) :
    Continuous (fun p : ℝ × G ↦ wPolyDeriv G R p.1 K p.2) := by
  unfold wPolyDeriv shiftedChar
  refine continuous_finsetSum _ fun n _ ↦ ?_
  have hc : Continuous (fun p : ℝ × G ↦ (d : ℝ) + 1 + charPlaq G R p.2) :=
    (continuous_const.add (continuous_charPlaq G R)).comp continuous_snd
  exact (((continuous_const.mul ((continuous_fst.mul hc).pow (n - 1))).mul hc).div_const _)

private lemma one_le_spatWeight3D (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (V : Link3D M → G) :
    1 ≤ spatWeight3D G R β K V := by
  calc (1 : ℝ) = ∏ _p : Plaquette3D M, (1 : ℝ) := by simp
    _ ≤ ∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p) :=
      prod_le_prod_real Finset.univ (fun _ ↦ 1)
        (fun p ↦ wPoly G R β K (plaquetteHolonomy3D V p))
        (fun _ _ ↦ zero_le_one)
        (fun p _ ↦ (wPoly_bounds G R hβ K (plaquetteHolonomy3D V p)).1)

private lemma hasDerivAt_halfSpat3D (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (K : ℕ) (V : Link3D M → G) :
    HasDerivAt (fun b ↦ halfSpat3D G R b K V) (halfSpat3DDeriv G R β K V) β := by
  have hprod : HasDerivAt (fun b ↦ spatWeight3D G R b K V)
      (spatWeight3DDeriv G R β K V) β :=
    @hasDerivAt_finset_prod (Plaquette3D M) (Classical.decEq _) Finset.univ _ _ β
      (fun p _ ↦ hasDerivAt_wPoly G R β K (plaquetteHolonomy3D V p))
  have hpos : 0 < spatWeight3D G R β K V :=
    lt_of_lt_of_le zero_lt_one (one_le_spatWeight3D G R hβ.le K V)
  dsimp only [halfSpat3D, halfSpat3DDeriv]
  exact hprod.sqrt hpos.ne'

private lemma continuousOn_halfSpat3DDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (K : ℕ) :
    ContinuousOn (fun p : ℝ × (Link3D M → G) ↦ halfSpat3DDeriv G R p.1 K p.2)
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) := by
  have hhol : ∀ q : Plaquette3D M,
      Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V q) := fun q ↦
    (((continuous_apply (q.1, q.2.1.1)).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.1, q.2.1.2))).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.2, q.2.1.1)).inv).mul
      (continuous_apply (q.1, q.2.1.2)).inv
  have hsp_cont : Continuous (fun p : ℝ × (Link3D M → G) ↦ spatWeight3D G R p.1 K p.2) :=
    continuous_finsetProd _ fun q _ ↦
      (continuous_wPoly_pair G R K).comp (continuous_fst.prodMk ((hhol q).comp continuous_snd))
  have hspD_cont : Continuous (fun p : ℝ × (Link3D M → G) ↦ spatWeight3DDeriv G R p.1 K p.2) := by
    unfold spatWeight3DDeriv
    refine continuous_finsetSum Finset.univ fun q _ ↦ ?_
    refine ((continuous_wPolyDeriv_pair G R K).comp
      (continuous_fst.prodMk ((hhol q).comp continuous_snd))).mul ?_
    exact continuous_finsetProd _ fun r _ ↦
      (continuous_wPoly_pair G R K).comp (continuous_fst.prodMk ((hhol r).comp continuous_snd))
  have hden_cont : Continuous (fun p : ℝ × (Link3D M → G) ↦ 2 * halfSpat3D G R p.1 K p.2) :=
    continuous_const.mul (Real.continuous_sqrt.comp hsp_cont)
  refine hspD_cont.continuousOn.div hden_cont.continuousOn fun p hp ↦ ?_
  have hb : 0 < p.1 := hp.1
  have hpos : 0 < spatWeight3D G R p.1 K p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_spatWeight3D G R hb.le K p.2)
  exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'

private lemma hasDerivAt_sqrtPowFact (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (sqrtPowFact n) (sqrtPowFactDeriv n β) β := by
  cases n with
  | zero =>
    have heq : sqrtPowFact 0 = fun _ ↦ 1 := by
      funext b
      simp [sqrtPowFact]
    rw [heq]
    exact hasDerivAt_const β 1
  | succ m =>
    have hpos : 0 < β ^ (m + 1) / ((m + 1).factorial : ℝ) :=
      div_pos (pow_pos hβ (m + 1)) (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))
    have hd := (((hasDerivAt_pow (m + 1) β).div_const ((m + 1).factorial : ℝ)).sqrt hpos.ne')
    have hval :
        (((m + 1 : ℕ) : ℝ) * β ^ (m + 1 - 1) / ((m + 1).factorial : ℝ)) /
            (2 * Real.sqrt (β ^ (m + 1) / ((m + 1).factorial : ℝ))) =
          sqrtPowFactDeriv (m + 1) β := by
      unfold sqrtPowFactDeriv
      rw [Nat.add_sub_cancel]
    rw [hval] at hd
    exact hd

private lemma continuousOn_sqrtPowFactDeriv (n : ℕ) :
    ContinuousOn (sqrtPowFactDeriv n) (Set.Ioi (0 : ℝ)) := by
  cases n with
  | zero => exact continuousOn_const
  | succ m =>
    unfold sqrtPowFactDeriv
    have hnum : Continuous (fun b : ℝ ↦ (((m + 1 : ℕ) : ℝ) * b ^ m) / ((m + 1).factorial : ℝ)) :=
      (continuous_const.mul (continuous_pow m)).div_const _
    have hden : Continuous (fun b : ℝ ↦
        2 * Real.sqrt (b ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
      continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow (m + 1)).div_const _))
    refine hnum.continuousOn.div hden.continuousOn fun b hb ↦ ?_
    have hpos : 0 < b ^ (m + 1) / ((m + 1).factorial : ℝ) :=
      div_pos (pow_pos hb (m + 1)) (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'

private lemma hasDerivAt_rawSliceFeat (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (Γ : SliceMode M d K) (V : Link3D M → G) :
    HasDerivAt (fun b ↦ rawSliceFeat G R b Γ V) (rawSliceFeatDeriv G R β Γ V) β := by
  have h1 := hasDerivAt_halfSpat3D G R hβ K V
  have h2 : HasDerivAt (fun b ↦ ∏ e : Link3D M, polyModeFn G R b (Γ e) (V e))
      (∑ e : Link3D M, polyModeFnDeriv G R β (Γ e) (V e) *
        ∏ e' ∈ @Finset.erase _ (Classical.decEq _) Finset.univ e,
          polyModeFn G R β (Γ e') (V e')) β := by
    refine @hasDerivAt_finset_prod (Link3D M) (Classical.decEq _) Finset.univ _ _ β fun e _ ↦ ?_
    unfold polyModeFn polyModeFnDeriv
    exact (hasDerivAt_sqrtPowFact (Γ e).deg.1 hβ).mul_const _
  exact (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma continuous_rawSliceFeat_pair (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    Continuous (fun p : ℝ × (Link3D M → G) ↦ rawSliceFeat G R p.1 Γ p.2) := by
  have hhol : ∀ q : Plaquette3D M,
      Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V q) := fun q ↦
    (((continuous_apply (q.1, q.2.1.1)).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.1, q.2.1.2))).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.2, q.2.1.1)).inv).mul
      (continuous_apply (q.1, q.2.1.2)).inv
  have hhalf : Continuous (fun p : ℝ × (Link3D M → G) ↦ halfSpat3D G R p.1 K p.2) :=
    Real.continuous_sqrt.comp (continuous_finsetProd _ fun q _ ↦
      (continuous_wPoly_pair G R K).comp (continuous_fst.prodMk ((hhol q).comp continuous_snd)))
  refine hhalf.mul (continuous_finsetProd _ fun e _ ↦ ?_)
  unfold polyModeFn
  exact (Real.continuous_sqrt.comp ((continuous_fst.pow (Γ e).deg.1).div_const _)).mul
    (continuous_finsetProd _ fun r _ ↦
      (continuous_baseModeFn G R ((Γ e).modes r)).comp
        ((continuous_apply e).comp continuous_snd))

private lemma continuousOn_rawSliceFeatDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    ContinuousOn (fun p : ℝ × (Link3D M → G) ↦ rawSliceFeatDeriv G R p.1 Γ p.2)
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) := by
  classical
  have hhol : ∀ q : Plaquette3D M,
      Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V q) := fun q ↦
    (((continuous_apply (q.1, q.2.1.1)).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.1, q.2.1.2))).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.2, q.2.1.1)).inv).mul
      (continuous_apply (q.1, q.2.1.2)).inv
  have hhalf : Continuous (fun p : ℝ × (Link3D M → G) ↦ halfSpat3D G R p.1 K p.2) :=
    Real.continuous_sqrt.comp (continuous_finsetProd _ fun q _ ↦
      (continuous_wPoly_pair G R K).comp (continuous_fst.prodMk ((hhol q).comp continuous_snd)))
  have hpm : ∀ e : Link3D M,
      Continuous (fun p : ℝ × (Link3D M → G) ↦ polyModeFn G R p.1 (Γ e) (p.2 e)) := fun e ↦ by
    unfold polyModeFn
    exact (Real.continuous_sqrt.comp ((continuous_fst.pow (Γ e).deg.1).div_const _)).mul
      (continuous_finsetProd _ fun r _ ↦
        (continuous_baseModeFn G R ((Γ e).modes r)).comp
          ((continuous_apply e).comp continuous_snd))
  have hpmD : ∀ e : Link3D M,
      ContinuousOn (fun p : ℝ × (Link3D M → G) ↦ polyModeFnDeriv G R p.1 (Γ e) (p.2 e))
        ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) := fun e ↦ by
    unfold polyModeFnDeriv
    have h1 : ContinuousOn (fun p : ℝ × (Link3D M → G) ↦ sqrtPowFactDeriv (Γ e).deg.1 p.1)
        ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) :=
      (continuousOn_sqrtPowFactDeriv (Γ e).deg.1).comp continuousOn_fst fun p hp ↦ hp.1
    have h2 : Continuous (fun p : ℝ × (Link3D M → G) ↦
        ∏ r : Fin (Γ e).deg.1, baseModeFn G R ((Γ e).modes r) (p.2 e)) :=
      continuous_finsetProd _ fun r _ ↦
        (continuous_baseModeFn G R ((Γ e).modes r)).comp
          ((continuous_apply e).comp continuous_snd)
    exact h1.mul h2.continuousOn
  unfold rawSliceFeatDeriv
  refine ((continuousOn_halfSpat3DDeriv G R K).mul
      (continuous_finsetProd _ fun e _ ↦ hpm e).continuousOn).add ?_
  refine hhalf.continuousOn.mul (continuousOn_finsetSum Finset.univ fun e _ ↦ ?_)
  exact (hpmD e).mul (continuous_finsetProd _ fun e' _ ↦ hpm e').continuousOn

private lemma hasDerivAt_integral_compact_loc {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {F F' : ℝ → Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hF_cont : ∀ b : ℝ, Continuous (F b))
    (hF'_cont : ContinuousOn (fun p : ℝ × Y ↦ F' p.1 p.2) ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ))
    (hF_deriv : ∀ {b : ℝ}, 0 < b → ∀ y : Y, HasDerivAt (fun t ↦ F t y) (F' b y) b) :
    HasDerivAt (fun b ↦ ∫ y : Y, F b y ∂μ) (∫ y : Y, F' β y ∂μ) β := by
  set r : ℝ := β / 2
  have hr : 0 < r := half_pos hβ
  have hsub : Metric.closedBall β r ×ˢ (Set.univ : Set Y) ⊆ (Set.Ioi (0 : ℝ)) ×ˢ Set.univ := by
    intro p hp
    refine ⟨?_, Set.mem_univ p.2⟩
    rw [Set.mem_Ioi]
    have hd : |p.1 - β| ≤ r := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hp.1
    have hlo : -r ≤ p.1 - β := (abs_le.mp hd).1
    have h2r : 2 * r = β := mul_div_cancel₀ β two_ne_zero
    linarith
  have hK : IsCompact (Metric.closedBall β r ×ˢ (Set.univ : Set Y)) :=
    (isCompact_closedBall β r).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'_cont.mono hsub)
  have hF'_β_cont : Continuous (F' β) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hmem : (β, y) ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set Y) := ⟨hβ, Set.mem_univ y⟩
    have hnhds : (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set Y) ∈ 𝓝 (β, y) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds hmem
    have hcAt := (hF'_cont (β, y) hmem).continuousAt hnhds
    exact hcAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := β) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds β hr)
    (Filter.Eventually.of_forall fun b ↦ (hF_cont b).aestronglyMeasurable)
    ((hF_cont β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_β_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun (y : Y) (b : ℝ) (hb : b ∈ Metric.ball β r) ↦
      hC (b, y) ⟨Metric.ball_subset_closedBall hb, Set.mem_univ y⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun (y : Y) (b : ℝ) (hb : b ∈ Metric.ball β r) ↦ by
      have hmem_by : (b, y) ∈ Metric.closedBall β r ×ˢ (Set.univ : Set Y) :=
        ⟨Metric.ball_subset_closedBall hb, Set.mem_univ y⟩
      have hb_pos : 0 < b := Set.mem_Ioi.mp (hsub hmem_by).1
      exact hF_deriv hb_pos y)).2

private lemma continuous_real_prod_integral_compact {Z Y : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [FirstCountableTopology Z]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F : ℝ → Z → Y → ℝ)
    (hF : Continuous (fun q : ℝ × (Z × Y) ↦ F q.1 q.2.1 q.2.2)) :
    Continuous (fun p : ℝ × Z ↦ ∫ y : Y, F p.1 p.2 y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hK : IsCompact (Metric.closedBall p₀.1 1 ×ˢ (Set.univ : Set (Z × Y))) :=
    (isCompact_closedBall p₀.1 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hU : Metric.ball p₀.1 1 ×ˢ (Set.univ : Set Z) ∈ 𝓝 p₀ :=
    prod_mem_nhds (Metric.ball_mem_nhds p₀.1 one_pos) Filter.univ_mem
  refine continuousAt_of_dominated (F := fun p : ℝ × Z ↦ F p.1 p.2)
      (bound := fun _ : Y ↦ C) ?_ ?_ (integrable_const C) ?_
  · exact Filter.Eventually.of_forall fun p ↦
      (hF.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [hU] with p hp
    exact Filter.Eventually.of_forall fun y ↦
      hC (p.1, (p.2, y)) ⟨Metric.ball_subset_closedBall hp.1, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun y ↦
      (hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousAt

private lemma continuousOn_ioi_prod_integral_compact {Z Y : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [FirstCountableTopology Z]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F : ℝ → Z → Y → ℝ)
    (hF : ContinuousOn (fun q : ℝ × (Z × Y) ↦ F q.1 q.2.1 q.2.2)
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × Z ↦ ∫ y : Y, F p.1 p.2 y ∂μ)
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hb₀ : 0 < p₀.1 := hp₀.1
  set r : ℝ := p₀.1 / 2
  have hr : 0 < r := half_pos hb₀
  have hr_pos : ∀ {b : ℝ}, b ∈ Metric.closedBall p₀.1 r → 0 < b := by
    intro b hb
    have hd : |b - p₀.1| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hb
    have hlo : -r ≤ b - p₀.1 := (abs_le.mp hd).1
    have h2r : 2 * r = p₀.1 := mul_div_cancel₀ p₀.1 two_ne_zero
    linarith
  have hK : IsCompact (Metric.closedBall p₀.1 r ×ˢ (Set.univ : Set (Z × Y))) :=
    (isCompact_closedBall p₀.1 r).prod isCompact_univ
  have hsub : Metric.closedBall p₀.1 r ×ˢ (Set.univ : Set (Z × Y)) ⊆
      (Set.Ioi (0 : ℝ)) ×ˢ Set.univ :=
    fun _ hq ↦ ⟨Set.mem_Ioi.mpr (hr_pos hq.1), Set.mem_univ _⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.mono hsub)
  have hU : Metric.ball p₀.1 r ×ˢ (Set.univ : Set Z) ∈ 𝓝 p₀ :=
    prod_mem_nhds (Metric.ball_mem_nhds p₀.1 hr) Filter.univ_mem
  have hAt : ContinuousAt (fun p : ℝ × Z ↦ ∫ y : Y, F p.1 p.2 y ∂μ) p₀ := by
    refine continuousAt_of_dominated (F := fun p : ℝ × Z ↦ F p.1 p.2)
        (bound := fun _ : Y ↦ C) ?_ ?_ (integrable_const C) ?_
    · filter_upwards [hU] with p hp
      have hp_pos : 0 < p.1 := hr_pos (Metric.ball_subset_closedBall hp.1)
      have hc_y : Continuous (F p.1 p.2) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hm : (p.1, (p.2, y)) ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Z × Y)) :=
          ⟨hp_pos, Set.mem_univ _⟩
        have hn : (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Z × Y)) ∈ 𝓝 (p.1, (p.2, y)) :=
          (isOpen_Ioi.prod isOpen_univ).mem_nhds hm
        have hf_in : ContinuousAt (fun y' : Y ↦ (p.1, (p.2, y'))) y :=
          continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
        have hg_at :
            ContinuousAt (fun q : ℝ × (Z × Y) ↦ F q.1 q.2.1 q.2.2) (p.1, (p.2, y)) :=
          (hF (p.1, (p.2, y)) hm).continuousAt hn
        have hcomp := ContinuousAt.comp_of_eq hg_at hf_in rfl
        exact hcomp
      exact hc_y.aestronglyMeasurable
    · filter_upwards [hU] with p hp
      exact Filter.Eventually.of_forall fun y ↦
        hC (p.1, (p.2, y)) ⟨Metric.ball_subset_closedBall hp.1, Set.mem_univ _⟩
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hm : (p₀.1, (p₀.2, y)) ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Z × Y)) :=
        ⟨hb₀, Set.mem_univ _⟩
      have hn : (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Z × Y)) ∈ 𝓝 (p₀.1, (p₀.2, y)) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds hm
      have hf_in : ContinuousAt (fun p : ℝ × Z ↦ (p.1, (p.2, y))) p₀ :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
      have hg_at :
          ContinuousAt (fun q : ℝ × (Z × Y) ↦ F q.1 q.2.1 q.2.2) (p₀.1, (p₀.2, y)) :=
        (hF (p₀.1, (p₀.2, y)) hm).continuousAt hn
      exact ContinuousAt.comp_of_eq hg_at hf_in rfl
  exact hAt.continuousWithinAt

private lemma continuous_gauge3D_comp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} {X : Type*} [TopologicalSpace X]
    (fg : X → Site3D M → G) (fV : X → Link3D M → G)
    (hg : Continuous fg) (hV : Continuous fV) :
    Continuous (fun x : X ↦ gauge3D (fg x) (fV x)) :=
  (continuous_gauge3D_pair G (M := M)).comp (hg.prodMk hV)

private lemma continuous_rawSliceFeat_comp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) {X : Type*} [TopologicalSpace X]
    (fb : X → ℝ) (fV : X → Link3D M → G)
    (hb : Continuous fb) (hV : Continuous fV) :
    Continuous (fun x : X ↦ rawSliceFeat G R (fb x) Γ (fV x)) :=
  (continuous_rawSliceFeat_pair G R Γ).comp (hb.prodMk hV)

private lemma continuousOn_rawSliceFeatDeriv_comp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) {X : Type*} [TopologicalSpace X]
    {s : Set X} (fb : X → ℝ) (fV : X → Link3D M → G)
    (hb : ContinuousOn fb s) (hV : ContinuousOn fV s)
    (hpos : ∀ x ∈ s, 0 < fb x) :
    ContinuousOn (fun x : X ↦ rawSliceFeatDeriv G R (fb x) Γ (fV x)) s := by
  intro x hx
  have hm : (fb x, fV x) ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Link3D M → G)) :=
    ⟨hpos x hx, Set.mem_univ _⟩
  have hg : ContinuousWithinAt
      (fun p : ℝ × (Link3D M → G) ↦ rawSliceFeatDeriv G R p.1 Γ p.2)
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) (fb x, fV x) :=
    continuousOn_rawSliceFeatDeriv G R Γ (fb x, fV x) hm
  have hf : ContinuousWithinAt (fun y : X ↦ (fb y, fV y)) s x :=
    (hb x hx).prodMk (hV x hx)
  have hmaps : Set.MapsTo (fun y : X ↦ (fb y, fV y)) s
      ((Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set (Link3D M → G))) :=
    fun y hy ↦ ⟨Set.mem_Ioi.mpr (hpos y hy), Set.mem_univ _⟩
  have hcomp := ContinuousWithinAt.comp_of_eq hg hf hmaps rfl
  have heq : ((fun p : ℝ × (Link3D M → G) ↦ rawSliceFeatDeriv G R p.1 Γ p.2) ∘
      (fun y : X ↦ (fb y, fV y))) =
      (fun y : X ↦ rawSliceFeatDeriv G R (fb y) Γ (fV y)) := rfl
  rwa [heq] at hcomp

private lemma continuous_avgSliceFeat_pair (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    Continuous (fun p : ℝ × (Link3D M → G) ↦ avgSliceFeat G R p.1 Γ p.2) := by
  let Q := ℝ × ((Link3D M → G) × (Site3D M → G))
  have h22 : Continuous (fun q : Q ↦ q.2.2) := continuous_snd.comp continuous_snd
  have h21 : Continuous (fun q : Q ↦ q.2.1) := continuous_fst.comp continuous_snd
  have hg : Continuous (fun q : Q ↦ gauge3D q.2.2 q.2.1) :=
    continuous_gauge3D_comp G (X := Q) (fun q ↦ q.2.2) (fun q ↦ q.2.1) h22 h21
  have hraw : Continuous (fun q : Q ↦ rawSliceFeat G R q.1 Γ (gauge3D q.2.2 q.2.1)) :=
    continuous_rawSliceFeat_comp G R Γ (X := Q) (fun q ↦ q.1)
      (fun q ↦ gauge3D q.2.2 q.2.1) continuous_fst hg
  have hint := continuous_real_prod_integral_compact (Z := Link3D M → G) (Y := Site3D M → G)
    (siteHaar3D G M) (fun b V g ↦ rawSliceFeat G R b Γ (gauge3D g V)) hraw
  unfold avgSliceFeat
  exact hint

private lemma continuousOn_avgSliceFeatDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    ContinuousOn (fun p : ℝ × (Link3D M → G) ↦ avgSliceFeatDeriv G R p.1 Γ p.2)
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) := by
  let Q := ℝ × ((Link3D M → G) × (Site3D M → G))
  let S : Set Q := (Set.Ioi (0 : ℝ)) ×ˢ Set.univ
  have h22 : Continuous (fun q : Q ↦ q.2.2) := continuous_snd.comp continuous_snd
  have h21 : Continuous (fun q : Q ↦ q.2.1) := continuous_fst.comp continuous_snd
  have hg : Continuous (fun q : Q ↦ gauge3D q.2.2 q.2.1) :=
    continuous_gauge3D_comp G (X := Q) (fun q ↦ q.2.2) (fun q ↦ q.2.1) h22 h21
  have hraw : ContinuousOn
      (fun q : Q ↦ rawSliceFeatDeriv G R q.1 Γ (gauge3D q.2.2 q.2.1)) S :=
    continuousOn_rawSliceFeatDeriv_comp G R Γ (X := Q) (s := S)
      (fun q ↦ q.1) (fun q ↦ gauge3D q.2.2 q.2.1)
      continuousOn_fst hg.continuousOn (fun _ hq ↦ hq.1)
  have hint := continuousOn_ioi_prod_integral_compact (Z := Link3D M → G) (Y := Site3D M → G)
    (siteHaar3D G M) (fun b V g ↦ rawSliceFeatDeriv G R b Γ (gauge3D g V)) hraw
  unfold avgSliceFeatDeriv
  exact hint

private lemma hasDerivAt_avgSliceFeat (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 < b)
    (Γ : SliceMode M d K) (V : Link3D M → G) :
    HasDerivAt (fun t ↦ avgSliceFeat G R t Γ V) (avgSliceFeatDeriv G R b Γ V) b := by
  let Y := Site3D M → G
  let P := ℝ × Y
  let S : Set P := (Set.Ioi (0 : ℝ)) ×ˢ Set.univ
  have hgY : Continuous (fun g : Y ↦ gauge3D g V) :=
    continuous_gauge3D_comp G (X := Y) (fun g ↦ g) (fun _ ↦ V) continuous_id continuous_const
  have hF_cont : ∀ t : ℝ, Continuous (fun g : Y ↦ rawSliceFeat G R t Γ (gauge3D g V)) :=
    fun t ↦ continuous_rawSliceFeat_comp G R Γ (X := Y) (fun _ ↦ t)
      (fun g ↦ gauge3D g V) continuous_const hgY
  have hgP : Continuous (fun p : P ↦ gauge3D p.2 V) :=
    continuous_gauge3D_comp G (X := P) (fun p ↦ p.2) (fun _ ↦ V)
      continuous_snd continuous_const
  have hF'_cont : ContinuousOn
      (fun p : P ↦ rawSliceFeatDeriv G R p.1 Γ (gauge3D p.2 V)) S :=
    continuousOn_rawSliceFeatDeriv_comp G R Γ (X := P) (s := S)
      (fun p ↦ p.1) (fun p ↦ gauge3D p.2 V) continuousOn_fst hgP.continuousOn (fun _ hp ↦ hp.1)
  have hd := hasDerivAt_integral_compact_loc (Y := Y) (siteHaar3D G M)
    (F := fun t g ↦ rawSliceFeat G R t Γ (gauge3D g V))
    (F' := fun t g ↦ rawSliceFeatDeriv G R t Γ (gauge3D g V))
    hb hF_cont hF'_cont (fun {t} ht g ↦ hasDerivAt_rawSliceFeat G R ht Γ (gauge3D g V))
  unfold avgSliceFeat avgSliceFeatDeriv
  exact hd

/-- **`GSTR3a` (`hasDerivAt_gramSlice_entry`).**
    Unconditional entrywise coupling differentiability of `gramSlice G M R b (K := K)` at every
    `0 < β` (closing the open differentiability remark of `Aperanton.SliceTransferDeriv4D`). -/
theorem hasDerivAt_gramSlice_entry (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    (gramSliceDeriv G M R β (K := K)).IsHermitian ∧
    ∀ Γ Δ : SliceMode M d K,
      HasDerivAt (fun b ↦ gramSlice G M R b (K := K) Γ Δ)
        (gramSliceDeriv G M R β (K := K) Γ Δ) β := by
  refine ⟨?_, fun Γ Δ ↦ ?_⟩
  · ext Γ Δ
    simp only [Matrix.conjTranspose_apply, star_trivial, gramSliceDeriv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
  · let Y := Link3D M → G
    let P := ℝ × Y
    let S : Set P := (Set.Ioi (0 : ℝ)) ×ˢ Set.univ
    have hF_cont : ∀ t : ℝ,
        Continuous (fun V : Y ↦ avgSliceFeat G R t Γ V * avgSliceFeat G R t Δ V) :=
      fun t ↦ (continuous_avgSliceFeat G R t Γ).mul (continuous_avgSliceFeat G R t Δ)
    have h1 : ContinuousOn (fun p : P ↦ avgSliceFeatDeriv G R p.1 Γ p.2) S :=
      continuousOn_avgSliceFeatDeriv G R Γ
    have h2 : ContinuousOn (fun p : P ↦ avgSliceFeat G R p.1 Δ p.2) S :=
      (continuous_avgSliceFeat_pair G R Δ).continuousOn
    have h3 : ContinuousOn (fun p : P ↦ avgSliceFeat G R p.1 Γ p.2) S :=
      (continuous_avgSliceFeat_pair G R Γ).continuousOn
    have h4 : ContinuousOn (fun p : P ↦ avgSliceFeatDeriv G R p.1 Δ p.2) S :=
      continuousOn_avgSliceFeatDeriv G R Δ
    have hF'_cont : ContinuousOn
        (fun p : P ↦ avgSliceFeatDeriv G R p.1 Γ p.2 * avgSliceFeat G R p.1 Δ p.2 +
          avgSliceFeat G R p.1 Γ p.2 * avgSliceFeatDeriv G R p.1 Δ p.2) S :=
      (h1.mul h2).add (h3.mul h4)
    have hF_deriv : ∀ {t : ℝ}, 0 < t → ∀ V : Y,
        HasDerivAt (fun s ↦ avgSliceFeat G R s Γ V * avgSliceFeat G R s Δ V)
          (avgSliceFeatDeriv G R t Γ V * avgSliceFeat G R t Δ V +
            avgSliceFeat G R t Γ V * avgSliceFeatDeriv G R t Δ V) t :=
      fun {t} ht V ↦ ((hasDerivAt_avgSliceFeat G R ht Γ V).mul
        (hasDerivAt_avgSliceFeat G R ht Δ V)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd := hasDerivAt_integral_compact_loc (Y := Y) (sliceHaar3D G M)
      (F := fun t V ↦ avgSliceFeat G R t Γ V * avgSliceFeat G R t Δ V)
      (F' := fun b V ↦ avgSliceFeatDeriv G R b Γ V * avgSliceFeat G R b Δ V +
        avgSliceFeat G R b Γ V * avgSliceFeatDeriv G R b Δ V)
      hβ hF_cont hF'_cont hF_deriv
    unfold gramSlice gramSliceDeriv
    exact hd

/-- Single-point diagonal Rayleigh numerator of `gramSliceDeriv` in the classical eigenbasis of
    `gramSlice`, aligned with `SwapDefectTraceRung4D.gramEig`. -/
def gramRayleighDiag (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (i : SliceMode M d K) : ℝ :=
  @rayleighDiag ℝ _ (SliceMode M d K) inferInstance (Classical.decEq _)
    (gramSlice G M R β (K := K)) (gramSlice_isHermitian G M R β (K := K))
    (gramSliceDeriv G M R β (K := K)) i

/-- Positive excited modes of `gramSlice` relative to a chosen ground index `i₀`. -/
def gramExcitedPosModes (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (i₀ : SliceMode M d K) : Finset (SliceMode M d K) :=
  @excitedPosModes ℝ _ (SliceMode M d K) inferInstance (Classical.decEq _)
    (gramSlice G M R β (K := K)) (gramSlice_isHermitian G M R β (K := K)) i₀

/-- Vacuum-cancelled Rayleigh derivative value for `polyAxis0Defect G R b K (2 * L) M` at `β`. -/
def gramDefectDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K L : ℕ) (i₀ : SliceMode M d K) : ℝ :=
  @rayleighDefectDeriv ℝ _ (SliceMode M d K) inferInstance (Classical.decEq _)
    (gramSlice G M R β (K := K)) (gramSlice_isHermitian G M R β (K := K))
    (gramSliceDeriv G M R β (K := K)) i₀ L

/-- Single-point Rayleigh relative rate predicate on `gramSlice` at `(β, K)`: holds when some ground
    mode `i₀` achieving `gramTopEig` satisfies the relative slope bounds `(γ_dn, γ_up)` on all
    strictly positive excited modes. -/
def GramSliceRayleighRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (γ_dn γ_up : ℝ) : Prop :=
  ∃ i₀ : SliceMode M d K,
    gramEig G M R β K i₀ = gramTopEig G M R β K ∧
    (∀ i ∈ gramExcitedPosModes G M R β K i₀,
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          γ_dn * Real.log (gramTopEig G M R β K / gramEig G M R β K i)) ∧
    (∀ i ∈ gramExcitedPosModes G M R β K i₀,
      gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K -
        gramRayleighDiag G M R β K i / gramEig G M R β K i ≤
          γ_up * Real.log (gramTopEig G M R β K / gramEig G M R β K i))

private lemma polyPartition4D_eq_gramSlice_trace_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n] [hdec : DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R hb0 m M

/-- **`GSTR3b` (`gramSlice_hasDerivAt_polyAxis0Defect`).**
    Binds `GSTR2` directly to `polyAxis0Defect G R b K (2 * L) M` at every `0 < β` and `L > 0`:
    `polyAxis0Defect` is differentiable at `β` with exact vacuum-cancelled derivative
    `gramDefectDeriv G M R β K L i₀` for any top mode `i₀`, and whenever `GramSliceRayleighRates`
    holds at `(β, K)` with `0 ≤ γ_dn`, `0 ≤ γ_up`, that derivative is at most
    `2 * γ_dn * polyAxis0Defect G R β K L M + γ_up * polyAxis0Defect G R β K (2 * L) M`. -/
theorem gramSlice_hasDerivAt_polyAxis0Defect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    {i₀ : SliceMode M d K} (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K) :
    HasDerivAt (fun b ↦ polyAxis0Defect G R b K (2 * L) M)
      (gramDefectDeriv G M R β K L i₀) β ∧
    (∀ {γ_dn γ_up : ℝ}, 0 ≤ γ_dn → 0 ≤ γ_up →
      GramSliceRayleighRates G M R β K γ_dn γ_up →
      gramDefectDeriv G M R β K L i₀ ≤
        2 * γ_dn * polyAxis0Defect G R β K L M +
          γ_up * polyAxis0Defect G R β K (2 * L) M) := by
  let hdec : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (NeZero.pos L)
  have h2L_pos : 0 < 2 * L := NeZero.pos (2 * L)
  have htr_eq : ∀ {b : ℝ}, 0 ≤ b →
      polyAxis0Defect G R b K L M =
        @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
          (gramSlice G M R b (K := K)) L ∧
      polyAxis0Defect G R b K (2 * L) M =
        @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
          (gramSlice G M R b (K := K)) (2 * L) := by
    intro b hb0
    have : NeZero (2 * (2 * L)) := ⟨by omega⟩
    have hpL := polyPartition4D_eq_gramSlice_trace_pow (M := M) (K := K) R hb0 L (hdec := hdec)
    have hp2 := polyPartition4D_eq_gramSlice_trace_pow (M := M) (K := K) R hb0 (2 * L)
      (hdec := hdec)
    have hp4 := polyPartition4D_eq_gramSlice_trace_pow (M := M) (K := K) R hb0 (2 * (2 * L))
      (hdec := hdec)
    refine ⟨?_, ?_⟩
    · unfold polyAxis0Defect tracePowDefect
      rw [hpL, hp2, RCLike.re_to_real, RCLike.re_to_real]
    · unfold polyAxis0Defect tracePowDefect
      rw [hp2, hp4, RCLike.re_to_real, RCLike.re_to_real]
  have htop_pos : 0 < gramTopEig G M R β K := gramTopEig_pos G R hβ.le M K
  have hi₀_pos : 0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ := by
    change 0 < gramEig G M R β K i₀
    rwa [hi₀]
  have hnn : ∀ i : SliceMode M d K,
      0 ≤ (gramSlice_isHermitian G M R β (K := K)).eigenvalues i :=
    fun i ↦ gramEig_nonneg G M R β K i
  have hentry := (hasDerivAt_gramSlice_entry G M R (K := K) hβ).2
  have hd_mat := (@hasDerivAt_log_trace_pow_and_vacuum_cancel ℝ _ (SliceMode M d K)
    inferInstance hdec (fun b ↦ gramSlice G M R b (K := K))
    (gramSliceDeriv G M R β (K := K)) β hentry
    (gramSlice_isHermitian G M R β (K := K)) hnn i₀ hi₀_pos L hL1).2.2.2.2
  have hev : (fun b ↦ polyAxis0Defect G R b K (2 * L) M) =ᶠ[𝓝 β]
      fun b ↦ @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
        (gramSlice G M R b (K := K)) (2 * L) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact (htr_eq hb.le).2
  have hd_poly : HasDerivAt (fun b ↦ polyAxis0Defect G R b K (2 * L) M)
      (gramDefectDeriv G M R β K L i₀) β :=
    hd_mat.congr_of_eventuallyEq hev
  refine ⟨hd_poly, fun {γ_dn γ_up} hγ_dn hγ_up hrates ↦ ?_⟩
  obtain ⟨j₀, hj₀_top, hdn, hup⟩ := hrates
  have hj₀_pos : 0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues j₀ := by
    change 0 < gramEig G M R β K j₀
    rwa [hj₀_top]
  have hj₀_max : ∀ i : SliceMode M d K,
      (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues j₀ := by
    intro i
    change gramEig G M R β K i ≤ gramEig G M R β K j₀
    rw [hj₀_top]
    exact gramEig_le_top G M R β K i
  have hd_j₀_mat := (@hasDerivAt_log_trace_pow_and_vacuum_cancel ℝ _ (SliceMode M d K)
    inferInstance hdec (fun b ↦ gramSlice G M R b (K := K))
    (gramSliceDeriv G M R β (K := K)) β hentry
    (gramSlice_isHermitian G M R β (K := K)) hnn j₀ hj₀_pos L hL1).2.2.2.2
  have hd_j₀ : HasDerivAt (fun b ↦ polyAxis0Defect G R b K (2 * L) M)
      (gramDefectDeriv G M R β K L j₀) β :=
    hd_j₀_mat.congr_of_eventuallyEq hev
  have heq_ij : gramDefectDeriv G M R β K L i₀ = gramDefectDeriv G M R β K L j₀ :=
    hd_poly.unique hd_j₀
  have hray := (@rayleigh_renyiHalf_defect_deriv_le ℝ _ (SliceMode M d K) inferInstance hdec
    (fun b ↦ gramSlice G M R b (K := K)) (gramSliceDeriv G M R β (K := K)) β
    hentry (gramSlice_isHermitian G M R β (K := K)) hnn j₀ hj₀_pos hj₀_max L hL1
    γ_dn γ_up hγ_dn hγ_up
    (fun i hi ↦ by
      change gramRayleighDiag G M R β K i / gramEig G M R β K i -
          gramRayleighDiag G M R β K j₀ / gramEig G M R β K j₀ ≤
        γ_dn * Real.log (gramEig G M R β K j₀ / gramEig G M R β K i)
      rw [hj₀_top]
      exact hdn i hi)
    (fun i hi ↦ by
      change gramRayleighDiag G M R β K j₀ / gramEig G M R β K j₀ -
          gramRayleighDiag G M R β K i / gramEig G M R β K i ≤
        γ_up * Real.log (gramEig G M R β K j₀ / gramEig G M R β K i)
      rw [hj₀_top]
      exact hup i hi)).2.2
  obtain ⟨heqL, heq2L⟩ := htr_eq hβ.le
  rw [heq_ij, heqL, heq2L]
  exact hray

/-- **`GSTR3c` (`polyAxis0Defect_interval_stretch_of_rayleigh`).**
    Integrates `gramSlice_hasDerivAt_polyAxis0Defect` over `Set.Icc β₀ β₁` (`0 < β₀ ≤ β₁`) via
    `sublevel_stretch_Icc` at a single truncation degree `K`. -/
theorem polyAxis0Defect_interval_stretch_of_rayleigh (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ c₀ c₁ γ_dn γ_up S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hc : c₀ ≤ c₁) (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ c₁ - c₀) (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    (h0 : polyAxis0Defect G R β₀ K (2 * L) M ≤ c₀)
    (hsub_half : ∀ b ∈ Icc β₀ β₁, polyAxis0Defect G R b K (2 * L) M ≤ c₁ →
      2 * γ_dn * polyAxis0Defect G R b K L M + γ_up * c₁ ≤ S_max)
    (hrates : ∀ b ∈ Icc β₀ β₁, polyAxis0Defect G R b K (2 * L) M ≤ c₁ →
      GramSliceRayleighRates G M R b K γ_dn γ_up) :
    ∀ b ∈ Icc β₀ β₁, polyAxis0Defect G R b K (2 * L) M ≤ c₁ := by
  set i₀_of : ℝ → SliceMode M d K := fun b ↦
    Classical.choose (exists_gramEig_eq_top G M R b K)
  have hi₀_of : ∀ b : ℝ, gramEig G M R b K (i₀_of b) = gramTopEig G M R b K := fun b ↦
    Classical.choose_spec (exists_gramEig_eq_top G M R b K)
  refine sublevel_stretch_Icc hS hβ hc hstep
    (f := fun b ↦ polyAxis0Defect G R b K (2 * L) M)
    (f' := fun b ↦ gramDefectDeriv G M R b K L (i₀_of b))
    (fun b hb ↦ (gramSlice_hasDerivAt_polyAxis0Defect G M R
      (lt_of_lt_of_le hβ₀ hb.1) K L (hi₀_of b)).1)
    h0
    (fun b hb hfb ↦ ?_)
  have hb_pos : 0 < b := lt_of_lt_of_le hβ₀ hb.1
  have hle1 := (gramSlice_hasDerivAt_polyAxis0Defect G M R hb_pos K L (hi₀_of b)).2
    hγ_dn hγ_up (hrates b hb hfb)
  have hle2 : γ_up * polyAxis0Defect G R b K (2 * L) M ≤ γ_up * c₁ :=
    mul_le_mul_of_nonneg_left hfb hγ_up
  linarith [hsub_half b hb hfb]

/-- **`GSTR3d` (`exactAxis0Defect_of_eventually_rayleigh_stretch`).**
    Passes `K → ∞` on the integrated `Icc` stretch via `tendsto_polyAxis0Defect`, bypassing any
    limit of derivative inequalities: if the finite-`K` Rayleigh stretch hypotheses hold for
    `∀ᶠ K in atTop`, then `exactAxis0Defect G R β₁ (2 * L) M ≤ c₁`. -/
theorem exactAxis0Defect_of_eventually_rayleigh_stretch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ c₀ c₁ γ_dn γ_up S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hc : c₀ ≤ c₁) (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ c₁ - c₀) (L : ℕ) [NeZero L] [NeZero (2 * L)]
    (h0_ev : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β₀ K (2 * L) M ≤ c₀)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β₀ β₁, polyAxis0Defect G R b K (2 * L) M ≤ c₁ →
      2 * γ_dn * polyAxis0Defect G R b K L M + γ_up * c₁ ≤ S_max ∧
        GramSliceRayleighRates G M R b K γ_dn γ_up) :
    exactAxis0Defect G R β₁ (2 * L) M ≤ c₁ := by
  have hev_end : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β₁ K (2 * L) M ≤ c₁ := by
    filter_upwards [h0_ev, hsub_ev] with K h0K hsubK
    exact polyAxis0Defect_interval_stretch_of_rayleigh G M R hβ₀ hβ hc hγ_dn hγ_up hS hstep K L
      h0K (fun b hb hfb ↦ (hsubK b hb hfb).1) (fun b hb hfb ↦ (hsubK b hb hfb).2)
      β₁ ⟨hβ, le_rfl⟩
  exact le_of_tendsto (tendsto_polyAxis0Defect G R (lt_of_lt_of_le hβ₀ hβ).le (2 * L) M) hev_end

/-- **`GSTR3e` (`swapDefect4D_rung_of_eventually_rayleigh_stretch`).**
    Welds `GSTR3d` at the `1 / 45` bar of `OptimalFourDimSymBoxContraction4D`: from a `1 / 900`
    box `(β₀, N)` (which automatically supplies `polyAxis0Defect G R β₀ K (2 * N) (slice4 N) ≤
    1 / 100` for large `K`, leaving `1 / 45 - 1 / 100 = 11 / 900` stretch budget), finite-`K`
    Rayleigh stretch across `[β₀, β₁]` gives `swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 45`
    and hence `swapDefect4D G (charPlaq G R) β₁ (32 * N) ≤ 1 / 80`. -/
theorem swapDefect4D_rung_of_eventually_rayleigh_stretch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ γ_dn γ_up S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 11 / 900) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ N ≤ 1 / 900)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 45 →
        2 * γ_dn * polyAxis0Defect G R b K N (slice4 N) + γ_up * (1 / 45) ≤ S_max ∧
          GramSliceRayleighRates G (slice4 N) R b K γ_dn γ_up) :
    swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 45 ∧
    swapDefect4D G (charPlaq G R) β₁ (32 * N) ≤ 1 / 80 := by
  have hA₀_nn : 0 ≤ swapDefect4D G (charPlaq G R) β₀ N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β₀ N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA₀_nn hA₀
  obtain ⟨-, -, hDq⟩ := kernel_box_facts G R hβ₀.le N
  have hDN : exactAxis0Defect G R β₀ N (slice4 N) ≤ 9 / 1000 := (hDq hq1).trans hq0
  have hD2N : exactAxis0Defect G R β₀ (2 * N) (slice4 N) ≤ 9 / 1000 :=
    (exactAxis0Defect_double_le_self G R hβ₀.le N (NeZero.pos N) (slice4 N)
      (hDN.trans (by norm_num))).trans hDN
  have h0_ev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β₀ K (2 * N) (slice4 N) ≤ 1 / 100 :=
    (tendsto_polyAxis0Defect G R hβ₀.le (2 * N) (slice4 N)).eventually
      (Iic_mem_nhds (lt_of_le_of_lt hD2N (by norm_num)))
  have hexact : exactAxis0Defect G R β₁ (2 * N) (slice4 N) ≤ 1 / 45 :=
    exactAxis0Defect_of_eventually_rayleigh_stretch G (slice4 N) R hβ₀ hβ
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 45) hγ_dn hγ_up hS
      (by linarith : S_max * (β₁ - β₀) ≤ (1 / 45 : ℝ) - 1 / 100) N h0_ev hsub_ev
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R (lt_of_lt_of_le hβ₀ hβ).le N
  have h45 : swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 45 := by
    rwa [hdbl]
  have h80 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β₁ (2 * N) h45
  have he32 : 32 * N = 16 * (2 * N) := by ring
  rw [he32]
  exact ⟨h45, h80⟩

/-! ## Section 4 (`GSTR4`): Rule 15.6 Concrete Eigenvalue-Crossing Foils & `SU(2)`/`SU(3)` Checks -/

/-- Concrete `2 × 2` Hermitian crossing family `diag(1 + b, 1 - b)` with crossing at `b = 0`. -/
def crossing2x2 (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 + b, 1 - b]

/-- Coupling derivative `diag(1, -1)` of `crossing2x2`. -/
def crossing2x2Deriv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

lemma crossing2x2_isHermitian (b : ℝ) : (crossing2x2 b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossing2x2]

/-- Concrete `3 × 3` Hermitian excited-crossing family `diag(3, 1 + b, 1 - b)`. -/
def crossing3x3 (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![3, 1 + b, 1 - b]

/-- Coupling derivative `diag(0, 1, -1)` of `crossing3x3`. -/
def crossing3x3Deriv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 1, -1]

lemma crossing3x3_isHermitian (b : ℝ) : (crossing3x3 b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossing3x3]

private lemma not_differentiableAt_one_add_abs_zero :
    ¬ DifferentiableAt ℝ (fun b : ℝ ↦ 1 + |b|) 0 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hd_pos : HasDerivWithinAt (fun b : ℝ ↦ 1 + |b|) 1 (Set.Icc 0 1) 0 := by
    have h1 : HasDerivWithinAt (fun b : ℝ ↦ 1 + b) 1 (Set.Icc 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt
    refine h1.congr (fun b hb ↦ ?_) (by simp)
    rw [abs_of_nonneg hb.1]
  have hd_neg : HasDerivWithinAt (fun b : ℝ ↦ 1 + |b|) (-1) (Set.Icc (-1) 0) 0 := by
    have h2 : HasDerivWithinAt (fun b : ℝ ↦ 1 - b) (-1) (Set.Icc (-1) 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt
    refine h2.congr (fun b hb ↦ ?_) (by simp)
    rw [abs_of_nonpos hb.2, sub_eq_add_neg]
  have hu_pos : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  have hu_neg : UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) 0 :=
    uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, le_rfl⟩
  have h_eq1 : derivWithin (fun b : ℝ ↦ 1 + |b|) (Set.Icc 0 1) 0 = 1 :=
    hd_pos.derivWithin hu_pos
  have h_eq1' : derivWithin (fun b : ℝ ↦ 1 + |b|) (Set.Icc 0 1) 0 =
      deriv (fun b : ℝ ↦ 1 + |b|) 0 :=
    hd.hasDerivWithinAt.derivWithin hu_pos
  have h_eq2 : derivWithin (fun b : ℝ ↦ 1 + |b|) (Set.Icc (-1) 0) 0 = -1 :=
    hd_neg.derivWithin hu_neg
  have h_eq2' : derivWithin (fun b : ℝ ↦ 1 + |b|) (Set.Icc (-1) 0) 0 =
      deriv (fun b : ℝ ↦ 1 + |b|) 0 :=
    hd.hasDerivWithinAt.derivWithin hu_neg
  linarith

/-- **`GSTR4a` (`crossing2x2_top_not_diff_and_smooth_defect`).**
    At the exact eigenvalue crossing `b = 0` of `crossing2x2 b = diag(1 + b, 1 - b)`:
    1. `sup' univ (crossing2x2_isHermitian b).eigenvalues = 1 + |b|` for all `b : ℝ`,
    2. `b ↦ sup' univ (crossing2x2_isHermitian b).eigenvalues` is NOT differentiable at `b = 0`,
    3. yet `GSTR1` (`HasDerivAt` of `((crossing2x2 b) ^ L).trace` at `0`) and `GSTR2a`
       (`HasDerivAt` of `tracePowDefect (crossing2x2 b) (2 * L)` at `0` with `dD = 0`) hold
       smoothly right through `b = 0` for every `L ≥ 1`. -/
theorem crossing2x2_top_not_diff_and_smooth_defect {L : ℕ} (hL : 1 ≤ L) :
    (∀ b : ℝ,
      Finset.univ.sup' Finset.univ_nonempty (crossing2x2_isHermitian b).eigenvalues = 1 + |b|) ∧
    ¬ DifferentiableAt ℝ
      (fun b : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (crossing2x2_isHermitian b).eigenvalues)
      0 ∧
    (∀ i₀ : Fin 2,
      HasDerivAt (fun b ↦ tracePowDefect (crossing2x2 b) (2 * L))
        (rayleighDefectDeriv (crossing2x2_isHermitian 0) crossing2x2Deriv i₀ L) 0 ∧
      rayleighDefectDeriv (crossing2x2_isHermitian 0) crossing2x2Deriv i₀ L = 0) := by
  have htop_eq : ∀ b : ℝ,
      Finset.univ.sup' Finset.univ_nonempty (crossing2x2_isHermitian b).eigenvalues = 1 + |b| := by
    intro b
    let hA := crossing2x2_isHermitian b
    let x := hA.eigenvalues 0
    let y := hA.eigenvalues 1
    have htr1 : x + y = 2 := by
      have h1 := Aperanton.trace_pow_eq_sum_eigenvalues_pow (crossing2x2 b) hA 1
      have htr_val : ((crossing2x2 b) ^ 1).trace = 2 := by
        rw [pow_one, crossing2x2]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [htr_val, Fin.sum_univ_two, pow_one, pow_one] at h1
      exact h1.symm
    have htr2 : x ^ 2 + y ^ 2 = 2 + 2 * b ^ 2 := by
      have h2 := Aperanton.trace_pow_eq_sum_eigenvalues_pow (crossing2x2 b) hA 2
      have hsq : ((crossing2x2 b) ^ 2).trace = 2 + 2 * b ^ 2 := by
        rw [pow_two, crossing2x2, Matrix.diagonal_mul_diagonal]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hsq, Fin.sum_univ_two] at h2
      exact h2.symm
    have hsq_x : (x - 1) ^ 2 = b ^ 2 := by nlinarith [htr1, htr2]
    have hcases : (x = 1 + b ∧ y = 1 - b) ∨ (x = 1 - b ∧ y = 1 + b) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_x with hx1 | hx2
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩
    have hsup_max : Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues = max x y := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i
        · exact le_max_left x y
        · exact le_max_right x y
      · exact max_le (Finset.le_sup' hA.eigenvalues (Finset.mem_univ 0))
          (Finset.le_sup' hA.eigenvalues (Finset.mem_univ 1))
    rw [hsup_max]
    have hmax_abs : max (1 + b) (1 - b) = 1 + |b| := by
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb, max_eq_left (by linarith)]
      · rw [abs_of_neg hb, max_eq_right (by linarith)]
        ring
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, hmax_abs]
    · rw [hx, hy, max_comm, hmax_abs]
  have hnot_diff : ¬ DifferentiableAt ℝ
      (fun b : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (crossing2x2_isHermitian b).eigenvalues)
      0 := by
    have hfn : (fun b : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (crossing2x2_isHermitian b).eigenvalues) =
        fun b : ℝ ↦ 1 + |b| := funext htop_eq
    rw [hfn]
    exact not_differentiableAt_one_add_abs_zero
  have hentry : ∀ i j : Fin 2,
      HasDerivAt (fun b ↦ crossing2x2 b i j) (crossing2x2Deriv i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [crossing2x2, crossing2x2Deriv]
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have heig0 : ∀ i : Fin 2, (crossing2x2_isHermitian 0).eigenvalues i = 1 := by
    intro i
    have hsup0 := htop_eq 0
    rw [abs_zero, add_zero] at hsup0
    have hle1 : ∀ j : Fin 2, (crossing2x2_isHermitian 0).eigenvalues j ≤ 1 := fun j ↦ by
      rw [← hsup0]
      exact Finset.le_sup' _ (Finset.mem_univ j)
    have htr0 := Aperanton.trace_pow_eq_sum_eigenvalues_pow (crossing2x2 0)
      (crossing2x2_isHermitian 0) 1
    have htr0_val : ((crossing2x2 0) ^ 1).trace = 2 := by
      rw [pow_one, crossing2x2]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [htr0_val, Fin.sum_univ_two, pow_one, pow_one] at htr0
    have h0 := hle1 0
    have h1 := hle1 1
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · linarith
    · rw [Fin.eq_zero k]
      change (crossing2x2_isHermitian 0).eigenvalues 1 = 1
      linarith
  refine ⟨htop_eq, hnot_diff, fun i₀ ↦ ?_⟩
  have hnn0 : ∀ i : Fin 2, 0 ≤ (crossing2x2_isHermitian 0).eigenvalues i := fun i ↦ by
    rw [heig0 i]; norm_num
  have hi₀_pos : 0 < (crossing2x2_isHermitian 0).eigenvalues i₀ := by
    rw [heig0 i₀]; norm_num
  have hd_gstr2 := (hasDerivAt_log_trace_pow_and_vacuum_cancel hentry
    (crossing2x2_isHermitian 0) hnn0 hi₀_pos hL).2.2.2.2
  -- By evenness `tracePowDefect (crossing2x2 (-b)) (2 * L)` equals the value at `b`
  have heven : ∀ b : ℝ,
      tracePowDefect (crossing2x2 (-b)) (2 * L) = tracePowDefect (crossing2x2 b) (2 * L) := by
    intro b
    have hpow_eq : ∀ m : ℕ, ((crossing2x2 (-b)) ^ m).trace = ((crossing2x2 b) ^ m).trace := by
      intro m
      rw [crossing2x2, crossing2x2, Matrix.diagonal_pow, Matrix.diagonal_pow]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Pi.pow_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : 1 + -b = 1 - b := by ring
      have h2 : 1 - -b = 1 + b := by ring
      rw [h1, h2, add_comm]
    unfold tracePowDefect
    simp only [RCLike.re_to_real, hpow_eq (2 * L), hpow_eq (2 * (2 * L))]
  have hd_neg : HasDerivAt (fun b ↦ tracePowDefect (crossing2x2 b) (2 * L))
      (-rayleighDefectDeriv (crossing2x2_isHermitian 0) crossing2x2Deriv i₀ L) 0 := by
    have hd_at_neg0 : HasDerivAt (fun b ↦ tracePowDefect (crossing2x2 b) (2 * L))
        (rayleighDefectDeriv (crossing2x2_isHermitian 0) crossing2x2Deriv i₀ L) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact hd_gstr2
    have hc := hd_at_neg0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simp only [mul_neg, mul_one] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (heven x).symm)
  have hzero : rayleighDefectDeriv (crossing2x2_isHermitian 0) crossing2x2Deriv i₀ L = 0 := by
    linarith [hd_gstr2.unique hd_neg]
  exact ⟨hd_gstr2, hzero⟩

/-- **`GSTR4b` (`crossing3x3_excited_crossing_rayleigh_bound`).**
    At the excited eigenvalue crossing `b = 0` of `crossing3x3 b = diag(3, 1 + b, 1 - b)`, where the
    two excited branches `1 + b` and `1 - b` cross at positive gap `log 3 > 0`, **both** `GSTR2a`
    and `GSTR2b` (`rayleigh_renyiHalf_defect_deriv_le`) hold unconditionally right at `b = 0` with
    explicit finite rate constant `γ_dn = γ_up = 1 / Real.log 3`. -/
theorem crossing3x3_excited_crossing_rayleigh_bound {L : ℕ} (hL : 1 ≤ L) :
    ∃ i₀ : Fin 3,
      (crossing3x3_isHermitian 0).eigenvalues i₀ = 3 ∧
      HasDerivAt (fun b ↦ tracePowDefect (crossing3x3 b) (2 * L))
        (rayleighDefectDeriv (crossing3x3_isHermitian 0) crossing3x3Deriv i₀ L) 0 ∧
      rayleighDefectDeriv (crossing3x3_isHermitian 0) crossing3x3Deriv i₀ L ≤
        2 * (1 / Real.log 3) * tracePowDefect (crossing3x3 0) L +
          (1 / Real.log 3) * tracePowDefect (crossing3x3 0) (2 * L) := by
  let hA := crossing3x3_isHermitian 0
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hA.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1
  have hspec : crossing3x3 0 = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using hA.spectral_theorem
  have hAU : crossing3x3 0 * U = U * Matrix.diagonal hA.eigenvalues := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, hU_left, Matrix.mul_one]
  have hcol_norm : ∀ i : Fin 3, ∑ k : Fin 3, (U k i) ^ 2 = 1 := by
    intro i
    have h1 := congrFun (congrFun hU_left i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    calc ∑ k : Fin 3, (U k i) ^ 2 = ∑ k : Fin 3, Uᵀ i k * U k i :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]; ring
      _ = 1 := h1
  have heig_eq : ∀ (k i : Fin 3),
      (![3, (1 : ℝ), 1] : Fin 3 → ℝ) k * U k i = U k i * hA.eigenvalues i := by
    intro k i
    have h := congrFun (congrFun hAU k) i
    simpa [crossing3x3, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have heig_mem : ∀ i : Fin 3, hA.eigenvalues i = 3 ∨ hA.eigenvalues i = 1 := by
    intro i
    by_contra hnot
    push Not at hnot
    have hz0 : U 0 i = 0 := by
      have hk := heig_eq 0 i
      dsimp at hk
      by_contra hne
      exact hnot.1 (mul_left_cancel₀ hne (by linarith)).symm
    have hz1 : U 1 i = 0 := by
      have hk := heig_eq 1 i
      dsimp at hk
      by_contra hne
      exact hnot.2 (mul_left_cancel₀ hne (by linarith)).symm
    have hz2 : U 2 i = 0 := by
      have hk := heig_eq 2 i
      dsimp at hk
      by_contra hne
      exact hnot.2 (mul_left_cancel₀ hne (by linarith)).symm
    have h0 := hcol_norm i
    rw [Fin.sum_univ_three, hz0, hz1, hz2] at h0
    norm_num at h0
  have hsum_eig : ∑ i : Fin 3, hA.eigenvalues i = 5 := by
    have ht := Aperanton.trace_pow_eq_sum_eigenvalues_pow (crossing3x3 0) hA 1
    have htr3 : ((crossing3x3 0) ^ 1).trace = 5 := by
      rw [pow_one, crossing3x3]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      ring
    rw [htr3] at ht
    simpa only [pow_one] using ht.symm
  have hex_i₀ : ∃ i₀ : Fin 3, hA.eigenvalues i₀ = 3 := by
    by_contra hall
    push Not at hall
    have h1 : ∀ i : Fin 3, hA.eigenvalues i = 1 := fun i ↦
      (heig_mem i).resolve_left (hall i)
    rw [Fin.sum_univ_three, h1 0, h1 1, h1 2] at hsum_eig
    norm_num at hsum_eig
  obtain ⟨i₀, hi₀_3⟩ := hex_i₀
  have hnn : ∀ i : Fin 3, 0 ≤ hA.eigenvalues i := fun i ↦ by
    rcases heig_mem i with h | h <;> linarith
  have htop : ∀ i : Fin 3, hA.eigenvalues i ≤ hA.eigenvalues i₀ := fun i ↦ by
    rw [hi₀_3]
    rcases heig_mem i with h | h <;> linarith
  have hray_formula : ∀ i : Fin 3,
      rayleighDiag hA crossing3x3Deriv i = (U 1 i) ^ 2 - (U 2 i) ^ 2 := by
    intro i
    unfold rayleighDiag
    change ((Uᵀ * crossing3x3Deriv * U) i i : ℝ) = (U 1 i) ^ 2 - (U 2 i) ^ 2
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_three, crossing3x3Deriv, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have hray_i₀ : rayleighDiag hA crossing3x3Deriv i₀ = 0 := by
    have h1 := heig_eq 1 i₀
    have h2 := heig_eq 2 i₀
    rw [hi₀_3] at h1 h2
    dsimp at h1 h2
    have hu1 : U 1 i₀ = 0 := by linarith
    have hu2 : U 2 i₀ = 0 := by linarith
    rw [hray_formula i₀, hu1, hu2]
    ring
  have hother_1 : ∀ i ∈ excitedPosModes hA i₀, hA.eigenvalues i = 1 := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    rcases heig_mem i with hi3 | hi1
    · exfalso
      have hsub : ({i, i₀} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
      rw [Finset.sum_pair hne, hi3, hi₀_3] at hle
      linarith
    · exact hi1
  have hentry : ∀ i j : Fin 3,
      HasDerivAt (fun b ↦ crossing3x3 b i j) (crossing3x3Deriv i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [crossing3x3, crossing3x3Deriv]
    · exact hasDerivAt_const 0 3
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hγ_nn : 0 ≤ 1 / Real.log 3 := div_nonneg zero_le_one hlog3_pos.le
  have hrate_abs : ∀ i ∈ excitedPosModes hA i₀,
      |rayleighDiag hA crossing3x3Deriv i| ≤ 1 := by
    intro i _
    rw [hray_formula i]
    have hn := hcol_norm i
    rw [Fin.sum_univ_three] at hn
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (U 0 i), sq_nonneg (U 1 i)],
      by nlinarith [sq_nonneg (U 0 i), sq_nonneg (U 2 i)]⟩
  have hres := rayleigh_renyiHalf_defect_deriv_le hentry hA hnn
    (by rw [hi₀_3]; norm_num : 0 < hA.eigenvalues i₀) htop hL hγ_nn hγ_nn
    (fun i hi ↦ by
      rw [hother_1 i hi, hi₀_3, hray_i₀, div_one, zero_div, sub_zero, div_one,
        one_div_mul_cancel hlog3_pos.ne']
      exact (le_abs_self _).trans (hrate_abs i hi))
    (fun i hi ↦ by
      rw [hother_1 i hi, hi₀_3, hray_i₀, div_one, zero_div, zero_sub, div_one,
        one_div_mul_cancel hlog3_pos.ne']
      exact (neg_le_abs _).trans (hrate_abs i hi))
  exact ⟨i₀, hi₀_3, hres.2.1, hres.2.2⟩

private lemma polyAxis0Defect_zero_coupling (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (K L : ℕ) [NeZero L] :
    polyAxis0Defect G R 0 K L M = 0 := by
  have hpart1 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], polyPartition4D G R 0 K N = 1 := by
    intro N _
    have hw0 : ∀ g : G, wPoly G R 0 K g = 1 := fun g ↦ by
      unfold wPoly
      rw [Finset.sum_range_succ']
      simp [zero_mul]
    have hb0 : ∀ U : Link4D N → G, polyBoltzmann4D G R 0 K U = 1 := fun U ↦ by
      unfold polyBoltzmann4D
      simp [hw0]
    unfold polyPartition4D
    simp [hb0]
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  unfold polyAxis0Defect
  rw [hpart1 (cons4 L M), hpart1 (cons4 (2 * L) M), Real.log_one]
  ring

private lemma subsingleton_sliceMode_zero (M : Fin 3 → ℕ) (d : ℕ) :
    Subsingleton (SliceMode M d 0) := by
  refine ⟨fun Γ₁ Γ₂ ↦ funext fun e ↦ ?_⟩
  rcases hg1 : Γ₁ e with ⟨⟨n1, hn1⟩, m1⟩
  rcases hg2 : Γ₂ e with ⟨⟨n2, hn2⟩, m2⟩
  have hz1 : n1 = 0 := by omega
  have hz2 : n2 = 0 := by omega
  subst hz1; subst hz2
  congr
  funext r
  exact Fin.elim0 r

private lemma gramSliceRayleighRates_k0 (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (b : ℝ) :
    GramSliceRayleighRates G M R b 0 0 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R b 0
  have hsub : Subsingleton (SliceMode M d 0) := subsingleton_sliceMode_zero M d
  refine ⟨i₀, hi₀, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · rw [hsub.elim i i₀, hi₀, sub_self, zero_mul]
  · rw [hsub.elim i i₀, hi₀, sub_self, zero_mul]

private lemma polyAxis0Defect_k0_eq_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb : 0 ≤ b) (L : ℕ) [NeZero L] :
    polyAxis0Defect G R b 0 L M = 0 := by
  have hsub : Subsingleton (SliceMode M d 0) := subsingleton_sliceMode_zero M d
  have hnt : ∀ n : ℕ, normTrace G M R b 0 n = 1 := fun n ↦ by
    classical
    obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R b 0
    have hpos := gramTopEig_pos G R hb M 0
    unfold normTrace
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hemp : ∑ i ∈ Finset.univ.erase i₀, (gramEig G M R b 0 i) ^ n = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exfalso
      exact (Finset.mem_erase.mp hi).1 (hsub.elim i i₀)
    rw [hemp, add_zero, hi₀, div_self (pow_ne_zero n hpos.ne')]
  have h1 := polyAxis0Defect_eq_normTrace G R (K := 0) hb L (NeZero.pos L) M
  rw [hnt L, hnt (2 * L), Real.log_one] at h1
  linarith

private lemma polyAxis0Defect_k0_le_zero_via_stretch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (L : ℕ) [NeZero L] [NeZero (2 * L)]
    {β₀ β₁ b : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (hb : b ∈ Icc β₀ β₁) :
    polyAxis0Defect G R b 0 (2 * L) M ≤ 0 := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := polyAxis0Defect G R b 0 (2 * L) M / 2 with hε_def
  have hε : 0 < ε := half_pos hgt
  have hd_pos : 0 < β₁ - β₀ + 1 := by linarith
  have hS_pos : 0 < ε / (β₁ - β₀ + 1) := div_pos hε hd_pos
  have hstep_ε : (ε / (β₁ - β₀ + 1)) * (β₁ - β₀) ≤ ε - 0 := by
    have hle1 : β₁ - β₀ ≤ β₁ - β₀ + 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hle1 hS_pos.le
    rw [div_mul_cancel₀ ε hd_pos.ne'] at hm
    linarith
  have hle_ε := polyAxis0Defect_interval_stretch_of_rayleigh G M R hβ₀ hβ hε.le
    le_rfl le_rfl hS_pos hstep_ε 0 L
    (polyAxis0Defect_k0_eq_zero G M R hβ₀.le (2 * L)).le
    (fun x hx _ ↦ by
      rw [polyAxis0Defect_k0_eq_zero G M R (lt_of_lt_of_le hβ₀ hx.1).le L]
      simpa using hS_pos.le)
    (fun x _ _ ↦ gramSliceRayleighRates_k0 G M R x) b hb
  linarith [hle_ε, hε_def]

/-- **`GSTR4c` (`su2_su3_gramSlice_concrete_checks`).**
    Unconditional concrete gauge checks on `SU2Group` (`su2FundRep`) and `SU3Group` (`su3FundRep`):
    1. exact vanishing of `polyAxis0Defect` at `β = 0` for every `(M, K, L)`,
    2. unconditional entrywise `HasDerivAt` of `gramSlice` at every `0 < β` and `(M, K)`, and
    3. unconditional `K = 0` `GramSliceRayleighRates` (`γ_dn = γ_up = 0`) and interval stretch
       across every `[β₀, β₁]` (`0 < β₀ ≤ β₁`). -/
theorem su2_su3_gramSlice_concrete_checks
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) :
    polyAxis0Defect SU2Group su2FundRep 0 K L M = 0 ∧
    polyAxis0Defect SU3Group su3FundRep 0 K L M = 0 ∧
    (∀ Γ Δ : SliceMode M 2 K,
      HasDerivAt (fun b ↦ gramSlice SU2Group M su2FundRep b (K := K) Γ Δ)
        (gramSliceDeriv SU2Group M su2FundRep β₀ (K := K) Γ Δ) β₀) ∧
    (∀ Γ Δ : SliceMode M 3 K,
      HasDerivAt (fun b ↦ gramSlice SU3Group M su3FundRep b (K := K) Γ Δ)
        (gramSliceDeriv SU3Group M su3FundRep β₀ (K := K) Γ Δ) β₀) ∧
    (∀ b ∈ Icc β₀ β₁,
      polyAxis0Defect SU2Group su2FundRep b 0 (2 * L) M ≤ 0 ∧
      polyAxis0Defect SU3Group su3FundRep b 0 (2 * L) M ≤ 0) ∧
    0 < faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) := by
  have hc1_pos : 0 < faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) := by
    unfold faithfulOneLoopSlope
    have hcR := (sunFaithfulGaugeCarrier 3 (by decide)).hc_R_pos
    positivity
  exact ⟨polyAxis0Defect_zero_coupling SU2Group M su2FundRep K L,
    polyAxis0Defect_zero_coupling SU3Group M su3FundRep K L,
    (hasDerivAt_gramSlice_entry SU2Group M su2FundRep (K := K) hβ₀).2,
    (hasDerivAt_gramSlice_entry SU3Group M su3FundRep (K := K) hβ₀).2,
    fun b hb ↦ ⟨polyAxis0Defect_k0_le_zero_via_stretch SU2Group M su2FundRep L hβ₀ hβ hb,
      polyAxis0Defect_k0_le_zero_via_stretch SU3Group M su3FundRep L hβ₀ hβ hb⟩,
    hc1_pos⟩

end

end Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
