/-
  Aperanton/SliceTransferDeriv4D.lean -- THE SLICE TRANSFER DERIVATIVE, AND THE RUNG FROM ONE
  OPERATOR INEQUALITY.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  sections 29 and 29.1 (staked before this module, commits 1990ad7bc1 and 595c45b6cc).

  Part 1.  TD1.  For a family of real square matrices whose entries are differentiable at `β`:
    `hasDerivAt_trace_pow`, the derivative of `b ↦ tr (M b ^ n)` is `n · tr (M' · M β ^ (n-1))`.
  Part 2.  TD2.  `hasDerivAt_defect`: the derivative of `2 log tr (M ^ L) - log tr (M ^ (2L))` is
    `2L (tr (M' M^(L-1)) / tr (M^L) - tr (M' M^(2L-1)) / tr (M^(2L)))`.
  Part 3.  TD3.  On a frame `M β = U diag(λ) Uᵀ`: `trace_mul_conj_diag_pow` (the trace against the
    derivative is a sum over the levels), `levels_identity` (the bracket of TD2 is
    `∑ k, (w L k - w (2L) k) (s k - s k₀)`: the slope of the level `k₀` cancels), and
    `hasDerivAt_defect_levels`.
  Part 4.  TD4.  `trace_pow_le_of_loewner`: for `A` and `B - A` positive semidefinite,
    `tr (A ^ n) ≤ tr (B ^ n)`.
  Part 5.  TD5.  The normalised Gram slice `normGram` of the kernel, the operator inequality
    `SqLeLoewner` (the square of the normalised Gram slice at `β'` is under the normalised Gram
    slice at `β`), `normTrace_double_le_of_loewner`, the witness at equal couplings
    `sqLeLoewner_self` (which returns D34 of `SwapDefectTraceRung4D`), the rung
    `swapDefect4D_rung_of_loewner` and the walk `walk_of_loewner`.
  Part 5, TD6 (section 29.3 of the page).  THE RIGIDITY: `fixed_of_loewner` and
    `fixed_of_sqLeLoewner`: the operator inequality of TD5 forces every vector fixed by the
    normalised Gram slice at `β'` to be fixed by the one at `β`.  It asks the vacuum not to move.
  Part 5, TD7 (section 29.3 of the page).  THE OPERATOR INEQUALITY UP TO A ROTATION OF THE FRAME:
    `SqLeLoewnerConj`, `normTrace_double_le_of_loewner_conj`, `swapDefect4D_rung_of_loewner_conj`,
    `walk_of_loewner_conj`; the hypothesis of TD5 is its case `O = 1`.

  What is NOT in this module.  The operator inequality, in either form, at any `β' > β`; whether
  the vacuum vector of the truncated Gram slice moves with the coupling; any bound of a difference
  of slopes `s k - s k₀`; the differentiability in the coupling of the kernel's Gram slice (its
  modes carry a square root of a power of the coupling); `(UNB)`.  The four-dimensional continuum
  gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectTraceRung4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.SliceTransferDeriv4D

open Aperanton.LatticeGaugeModel4D Aperanton.TraceRung

noncomputable section

section Algebra

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ## Part 1. TD1: the derivative of the trace of a power -/

/-- The derivative of the `n`-th power of a matrix along a direction `A'`, as a matrix:
`∑_{i < n} A^i A' A^(n-1-i)`. -/
def powDeriv (A A' : Matrix I I ℝ) (n : ℕ) : Matrix I I ℝ :=
  ∑ i ∈ Finset.range n, A ^ i * A' * A ^ (n - 1 - i)

lemma powDeriv_zero (A A' : Matrix I I ℝ) : powDeriv A A' 0 = 0 := by
  simp [powDeriv]

lemma powDeriv_succ (A A' : Matrix I I ℝ) (n : ℕ) :
    powDeriv A A' (n + 1) = powDeriv A A' n * A + A ^ n * A' := by
  unfold powDeriv
  rw [Finset.sum_range_succ, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have e : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
    rw [e, pow_succ, ← Matrix.mul_assoc]
  · have e : n + 1 - 1 - n = 0 := by omega
    rw [e, pow_zero, Matrix.mul_one]

/-- The trace of the derivative of the `n`-th power: `n · tr (A' A^(n-1))`. -/
lemma trace_powDeriv (A A' : Matrix I I ℝ) (n : ℕ) :
    (powDeriv A A' n).trace = (n : ℝ) * (A' * A ^ (n - 1)).trace := by
  unfold powDeriv
  rw [Matrix.trace_sum]
  have h : ∀ i ∈ Finset.range n,
      (A ^ i * A' * A ^ (n - 1 - i)).trace = (A' * A ^ (n - 1)).trace := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have e : n - 1 - i + i = n - 1 := by omega
    rw [Matrix.trace_mul_cycle, ← pow_add, e, Matrix.trace_mul_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [DecidableEq I] in
/-- The product rule, entry by entry. -/
lemma hasDerivAt_mul_entry {A B : ℝ → Matrix I I ℝ} {A' B' : Matrix I I ℝ} {β : ℝ}
    (hA : ∀ i j, HasDerivAt (fun b ↦ A b i j) (A' i j) β)
    (hB : ∀ i j, HasDerivAt (fun b ↦ B b i j) (B' i j) β) (i j : I) :
    HasDerivAt (fun b ↦ (A b * B b) i j) ((A' * B β + A β * B') i j) β := by
  have h : HasDerivAt (fun b ↦ ∑ k, A b i k * B b k j)
      (∑ k, (A' i k * B β k j + A β i k * B' k j)) β :=
    HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  have e1 : (fun b ↦ (A b * B b) i j) = fun b ↦ ∑ k, A b i k * B b k j := by
    funext b
    rw [Matrix.mul_apply]
  have e2 : (A' * B β + A β * B') i j = ∑ k, (A' i k * B β k j + A β i k * B' k j) := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [e1, e2]
  exact h

/-- The entries of the `n`-th power are differentiable, with the entries of `powDeriv`. -/
lemma hasDerivAt_pow_entry {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β) (n : ℕ) :
    ∀ i j, HasDerivAt (fun b ↦ ((M b) ^ n) i j) (powDeriv (M β) M' n i j) β := by
  induction n with
  | zero =>
    intro i j
    have e : (fun b ↦ ((M b) ^ 0) i j) = fun _ ↦ (1 : Matrix I I ℝ) i j := by
      funext b
      rw [pow_zero]
    rw [e, powDeriv_zero]
    exact hasDerivAt_const β _
  | succ n ih =>
    intro i j
    have h := hasDerivAt_mul_entry ih hM i j
    have e : (fun b ↦ ((M b) ^ (n + 1)) i j) = fun b ↦ ((M b) ^ n * M b) i j := by
      funext b
      rw [pow_succ]
    rw [e, powDeriv_succ]
    exact h

/-- **TD1, THE DERIVATIVE OF THE TRACE OF A POWER.** -/
theorem hasDerivAt_trace_pow {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β) (n : ℕ) :
    HasDerivAt (fun b ↦ ((M b) ^ n).trace) ((n : ℝ) * (M' * (M β) ^ (n - 1)).trace) β := by
  have h : HasDerivAt (fun b ↦ ∑ i, ((M b) ^ n) i i) (∑ i, powDeriv (M β) M' n i i) β :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pow_entry hM n i i
  have ht : ∑ i, powDeriv (M β) M' n i i = (n : ℝ) * (M' * (M β) ^ (n - 1)).trace :=
    trace_powDeriv (M β) M' n
  rw [← ht]
  exact h

/-! ## Part 2. TD2: the derivative of the defect of a family of matrices -/

/-- **TD2, THE SLOPE OF THE DEFECT.** -/
theorem hasDerivAt_defect {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β) (L : ℕ)
    (h1 : ((M β) ^ L).trace ≠ 0) (h2 : ((M β) ^ (2 * L)).trace ≠ 0) :
    HasDerivAt
      (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace))
      (2 * (L : ℝ) * ((M' * (M β) ^ (L - 1)).trace / ((M β) ^ L).trace -
        (M' * (M β) ^ (2 * L - 1)).trace / ((M β) ^ (2 * L)).trace)) β := by
  have d1 := ((hasDerivAt_trace_pow hM L).log h1).const_mul 2
  have d2 := (hasDerivAt_trace_pow hM (2 * L)).log h2
  have d := d1.sub d2
  have e : 2 * (L : ℝ) * ((M' * (M β) ^ (L - 1)).trace / ((M β) ^ L).trace -
        (M' * (M β) ^ (2 * L - 1)).trace / ((M β) ^ (2 * L)).trace) =
      2 * ((L : ℝ) * (M' * (M β) ^ (L - 1)).trace / ((M β) ^ L).trace) -
        ((2 * L : ℕ) : ℝ) * (M' * (M β) ^ (2 * L - 1)).trace / ((M β) ^ (2 * L)).trace := by
    push_cast
    ring
  rw [e]
  exact d

/-! ## Part 3. TD3: the levels -/

/-- The powers of a matrix on a frame. -/
lemma conj_diag_pow (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (n : ℕ) :
    (U * diagonal lam * Uᵀ) ^ n = U * diagonal (fun k ↦ lam k ^ n) * Uᵀ := by
  induction n with
  | zero =>
    have e : (diagonal (fun k : I ↦ lam k ^ 0) : Matrix I I ℝ) = 1 := by
      simp only [pow_zero]
      exact Matrix.diagonal_one
    rw [pow_zero, e, Matrix.mul_one, hU']
  | succ n ih =>
    rw [pow_succ, ih]
    calc U * diagonal (fun k ↦ lam k ^ n) * Uᵀ * (U * diagonal lam * Uᵀ)
        = U * diagonal (fun k ↦ lam k ^ n) * (Uᵀ * U) * diagonal lam * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun k ↦ lam k ^ n) * diagonal lam) * Uᵀ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc U]
      _ = U * diagonal (fun k ↦ lam k ^ (n + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]

/-- The trace of a power on a frame is the power sum of the levels. -/
lemma trace_conj_diag_pow (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) (n : ℕ) :
    ((U * diagonal lam * Uᵀ) ^ n).trace = ∑ k, lam k ^ n := by
  rw [conj_diag_pow U lam hU hU' n, Matrix.trace_mul_cycle, hU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **TD3, the trace against the derivative is a sum over the levels.** -/
lemma trace_mul_conj_diag_pow (U M' : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) (n : ℕ) :
    (M' * (U * diagonal lam * Uᵀ) ^ n).trace = ∑ k, lam k ^ n * (Uᵀ * M' * U) k k := by
  rw [conj_diag_pow U lam hU hU' n]
  have e : M' * (U * diagonal (fun k ↦ lam k ^ n) * Uᵀ) =
      M' * U * diagonal (fun k ↦ lam k ^ n) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  ring

omit [DecidableEq I] in
/-- **TD3, THE LEVELS IDENTITY.**  With the weights `w n k = λ_k^n / ∑ λ_j^n` and the slopes
`s k = d k / λ_k`, the bracket of TD2 is `∑ k, (w L k - w (2L) k) (s k - s k₀)`, at every index
`k₀`: both families of weights sum to one, so the slope of the level `k₀` cancels. -/
theorem levels_identity (lam d : I → ℝ) (L : ℕ) (hL : 0 < L) (hlam : ∀ k, lam k ≠ 0)
    (h1 : ∑ j, lam j ^ L ≠ 0) (h2 : ∑ j, lam j ^ (2 * L) ≠ 0) (k₀ : I) :
    (∑ k, lam k ^ (L - 1) * d k) / (∑ j, lam j ^ L) -
        (∑ k, lam k ^ (2 * L - 1) * d k) / (∑ j, lam j ^ (2 * L)) =
      ∑ k, (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        (d k / lam k - d k₀ / lam k₀) := by
  have key : ∀ (n : ℕ), 0 < n → ∀ k,
      lam k ^ n / (∑ j, lam j ^ n) * (d k / lam k) =
        lam k ^ (n - 1) * d k / (∑ j, lam j ^ n) := by
    intro n hn k
    have hk := hlam k
    have e : lam k ^ n = lam k ^ (n - 1) * lam k := by
      rw [← pow_succ]
      congr 1
      omega
    rw [e]
    field_simp
  have hw1 : ∑ k, lam k ^ L / (∑ j, lam j ^ L) = 1 := by
    rw [← Finset.sum_div, div_self h1]
  have hw2 : ∑ k, lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) = 1 := by
    rw [← Finset.sum_div, div_self h2]
  have hs1 : ∑ k, lam k ^ L / (∑ j, lam j ^ L) * (d k / lam k) =
      (∑ k, lam k ^ (L - 1) * d k) / (∑ j, lam j ^ L) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ key L hL k
  have hs2 : ∑ k, lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) * (d k / lam k) =
      (∑ k, lam k ^ (2 * L - 1) * d k) / (∑ j, lam j ^ (2 * L)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ key (2 * L) (by omega) k
  have hterm : ∀ k,
      (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        (d k / lam k - d k₀ / lam k₀) =
      lam k ^ L / (∑ j, lam j ^ L) * (d k / lam k) -
        lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) * (d k / lam k) -
        (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
          (d k₀ / lam k₀) := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib, hw1, hw2, hs1, hs2]
  ring

/-- **TD2 and TD3 together**: the slope of the defect of a family that sits on a frame at `β`. -/
theorem hasDerivAt_defect_levels {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β) (U : Matrix I I ℝ) (lam : I → ℝ)
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ)
    (hL : 0 < L) (hlam : ∀ k, lam k ≠ 0) (h1 : ∑ j, lam j ^ L ≠ 0)
    (h2 : ∑ j, lam j ^ (2 * L) ≠ 0) (k₀ : I) :
    HasDerivAt
      (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace))
      (2 * (L : ℝ) * ∑ k, (lam k ^ L / (∑ j, lam j ^ L) -
          lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)) β := by
  have t1 : ((M β) ^ L).trace = ∑ j, lam j ^ L := by
    rw [hspec]
    exact trace_conj_diag_pow U lam hU hU' L
  have t2 : ((M β) ^ (2 * L)).trace = ∑ j, lam j ^ (2 * L) := by
    rw [hspec]
    exact trace_conj_diag_pow U lam hU hU' (2 * L)
  have m1 : (M' * (M β) ^ (L - 1)).trace = ∑ k, lam k ^ (L - 1) * (Uᵀ * M' * U) k k := by
    rw [hspec]
    exact trace_mul_conj_diag_pow U M' lam hU hU' (L - 1)
  have m2 : (M' * (M β) ^ (2 * L - 1)).trace =
      ∑ k, lam k ^ (2 * L - 1) * (Uᵀ * M' * U) k k := by
    rw [hspec]
    exact trace_mul_conj_diag_pow U M' lam hU hU' (2 * L - 1)
  have hd := hasDerivAt_defect hM L (by rw [t1]; exact h1) (by rw [t2]; exact h2)
  rw [t1, t2, m1, m2,
    levels_identity lam (fun k ↦ (Uᵀ * M' * U) k k) L hL hlam h1 h2 k₀] at hd
  exact hd

/-! ## Part 4. TD4: the powers of two ordered matrices -/

/-- A real symmetric matrix sits on a frame of its eigenvectors. -/
lemma exists_frame (A : Matrix I I ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix I I ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      A = U * diagonal hA.eigenvalues * Uᵀ := by
  set U : Matrix I I ℝ := hA.eigenvectorUnitary.1 with hUdef
  have hspecH : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hA.spectral_theorem
  have hUUH : Uᴴ * U = 1 := (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1
  have hUUH' : U * Uᴴ = 1 := (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2
  have hT : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  rw [hT] at hspecH hUUH hUUH'
  exact ⟨U, hUUH, hUUH', hspecH⟩

/-- The powers of a conjugate. -/
lemma conj_pow (U B : Matrix I I ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (n : ℕ) :
    (Uᵀ * B * U) ^ n = Uᵀ * B ^ n * U := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc Uᵀ * B ^ n * U * (Uᵀ * B * U) = Uᵀ * B ^ n * (U * Uᵀ) * B * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * (B ^ n * B) * U := by rw [hU', Matrix.mul_one, Matrix.mul_assoc Uᵀ]

/-- A diagonal entry of a matrix on a frame. -/
lemma conj_diag_apply_diag (U : Matrix I I ℝ) (v : I → ℝ) (i : I) :
    (U * diagonal v * Uᵀ) i i = ∑ k, U i k ^ 2 * v k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- For a positive semidefinite matrix, the power of a diagonal entry is at most the diagonal
entry of the power (the power mean inequality on the weights of a row of the frame). -/
lemma diag_pow_le_pow_diag {C : Matrix I I ℝ} (hC : C.PosSemidef) (n : ℕ) (i : I) :
    (C i i) ^ n ≤ (C ^ n) i i := by
  obtain ⟨V, hV, hV', hspec⟩ := exists_frame C hC.1
  have hc : ∀ k, 0 ≤ hC.1.eigenvalues k := hC.eigenvalues_nonneg
  have hw : ∑ k, V i k ^ 2 = 1 := by
    have h := congrFun (congrFun hV' i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    calc ∑ k, V i k ^ 2 = ∑ k, V i k * Vᵀ k i :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]; ring
      _ = 1 := h
  have e1 : C i i = ∑ k, V i k ^ 2 * hC.1.eigenvalues k := by
    conv_lhs => rw [hspec]
    exact conj_diag_apply_diag V _ i
  have e2 : (C ^ n) i i = ∑ k, V i k ^ 2 * hC.1.eigenvalues k ^ n := by
    conv_lhs => rw [hspec, conj_diag_pow V _ hV hV' n]
    exact conj_diag_apply_diag V _ i
  rw [e1, e2]
  exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun k ↦ V i k ^ 2)
    (fun k ↦ hC.1.eigenvalues k) (fun k _ ↦ sq_nonneg _) hw (fun k _ ↦ hc k) n

/-- **TD4, THE POWERS OF TWO ORDERED MATRICES.**  For `A` and `B - A` positive semidefinite,
`tr (A ^ n) ≤ tr (B ^ n)`. -/
theorem trace_pow_le_of_loewner {A B : Matrix I I ℝ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) (n : ℕ) : (A ^ n).trace ≤ (B ^ n).trace := by
  have hB : B.PosSemidef := by
    have h := hA.add hBA
    rwa [add_sub_cancel] at h
  obtain ⟨U, hU, hU', hspec⟩ := exists_frame A hA.1
  have ha : ∀ i, 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg
  have hC : (Uᵀ * B * U).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same U
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hD : (Uᵀ * (B - A) * U).PosSemidef := by
    have h := hBA.conjTranspose_mul_mul_same U
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUAU : Uᵀ * A * U = diagonal hA.1.eigenvalues := by
    conv_lhs => rw [hspec]
    calc Uᵀ * (U * diagonal hA.1.eigenvalues * Uᵀ) * U
        = (Uᵀ * U) * diagonal hA.1.eigenvalues * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal hA.1.eigenvalues := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hle : ∀ i, hA.1.eigenvalues i ≤ (Uᵀ * B * U) i i := by
    intro i
    have h := hD.diag_nonneg (i := i)
    have e : Uᵀ * (B - A) * U = Uᵀ * B * U - diagonal hA.1.eigenvalues := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hUAU]
    rw [e, Matrix.sub_apply, Matrix.diagonal_apply_eq] at h
    linarith
  have htrA : (A ^ n).trace = ∑ i, hA.1.eigenvalues i ^ n := by
    conv_lhs => rw [hspec]
    exact trace_conj_diag_pow U _ hU hU' n
  have htrB : (B ^ n).trace = ((Uᵀ * B * U) ^ n).trace := by
    rw [conj_pow U B hU hU' n, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  rw [htrA, htrB]
  calc ∑ i, hA.1.eigenvalues i ^ n ≤ ∑ i, ((Uᵀ * B * U) i i) ^ n :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (ha i) (hle i) n
    _ ≤ ∑ i, ((Uᵀ * B * U) ^ n) i i :=
        Finset.sum_le_sum fun i _ ↦ diag_pow_le_pow_diag hC n i
    _ = ((Uᵀ * B * U) ^ n).trace := rfl

/-- A matrix on a frame with levels in `[0, 1]`, minus its square, is positive semidefinite. -/
lemma sub_sq_posSemidef_of_frame (U : Matrix I I ℝ) (q : I → ℝ) (hU : Uᵀ * U = 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (U * diagonal q * Uᵀ - (U * diagonal q * Uᵀ) * (U * diagonal q * Uᵀ)).PosSemidef := by
  have h1 : (U * diagonal q * Uᵀ) * (U * diagonal q * Uᵀ) =
      U * diagonal (fun i ↦ q i * q i) * Uᵀ := by
    calc (U * diagonal q * Uᵀ) * (U * diagonal q * Uᵀ)
        = U * diagonal q * (Uᵀ * U) * diagonal q * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal q * diagonal q) * Uᵀ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc U]
      _ = U * diagonal (fun i ↦ q i * q i) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]
  have e : U * diagonal q * Uᵀ - (U * diagonal q * Uᵀ) * (U * diagonal q * Uᵀ) =
      U * diagonal (fun i ↦ q i - q i * q i) * Uᴴ := by
    rw [h1, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.diagonal_sub]
  rw [e]
  have hv : ∀ i, 0 ≤ q i - q i * q i := fun i ↦ by nlinarith [hq0 i, hq1 i]
  exact (Matrix.posSemidef_diagonal_iff.mpr hv).mul_mul_conjTranspose_same U

/-- One minus a matrix on a frame with levels at most `1` is positive semidefinite. -/
lemma one_sub_posSemidef_of_frame (U : Matrix I I ℝ) (q : I → ℝ) (hU' : U * Uᵀ = 1)
    (hq1 : ∀ i, q i ≤ 1) : (1 - U * diagonal q * Uᵀ).PosSemidef := by
  have h1 : (diagonal (fun i ↦ 1 - q i) : Matrix I I ℝ) = 1 - diagonal q := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  have e : 1 - U * diagonal q * Uᵀ = U * diagonal (fun i ↦ 1 - q i) * Uᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hU']
  rw [e]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    sub_nonneg.mpr (hq1 i)).mul_mul_conjTranspose_same U

/-- **TD6, THE RIGIDITY.**  If `1 - B` and `B - A * A` are positive semidefinite, every vector
fixed by `A` is fixed by `B`. -/
theorem fixed_of_loewner {A B : Matrix I I ℝ} (hB1 : (1 - B).PosSemidef)
    (hBA : (B - A * A).PosSemidef) {v : I → ℝ} (hv : A *ᵥ v = v) : B *ᵥ v = v := by
  have hAA : (A * A) *ᵥ v = v := by
    rw [← Matrix.mulVec_mulVec, hv]
    exact hv
  have h1 := hB1.dotProduct_mulVec_nonneg v
  have h2 := hBA.dotProduct_mulVec_nonneg v
  have hsum : star v ⬝ᵥ ((1 - B) *ᵥ v) + star v ⬝ᵥ ((B - A * A) *ᵥ v) = 0 := by
    have e : (1 - B) + (B - A * A) = 1 - A * A := by abel
    rw [← dotProduct_add, ← Matrix.add_mulVec, e, Matrix.sub_mulVec, Matrix.one_mulVec, hAA,
      sub_self, dotProduct_zero]
  have h0 : star v ⬝ᵥ ((1 - B) *ᵥ v) = 0 := by linarith
  have hz := hB1.dotProduct_mulVec_zero_iff.mp h0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
  exact hz.symm

end Algebra

/-! ## Part 5. TD5: the rung from one operator inequality -/

section Rung

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Gram slice divided by its largest eigenvalue. -/
def normGram (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (K : ℕ) : Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  (gramTopEig G M R β K)⁻¹ • gramSlice G M R β (K := K)

omit [T2Space G] [SecondCountableTopology G] in
lemma normGram_isHermitian (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) : (normGram G M R β K).IsHermitian := by
  have h := gramSlice_isHermitian G M R β (K := K)
  refine Matrix.IsHermitian.ext fun Γ Δ ↦ ?_
  have e : gramSlice G M R β (K := K) Δ Γ = gramSlice G M R β (K := K) Γ Δ := by
    simpa using h.apply Γ Δ
  simp only [normGram, star_trivial, Matrix.smul_apply, smul_eq_mul, e]

/-- The normalised trace is the trace of a power of the normalised Gram slice. -/
lemma normTrace_eq_trace_normGram_pow (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) (β : ℝ) (n : ℕ) :
    normTrace G M R β K n = ((normGram G M R β K) ^ n).trace := by
  unfold normTrace normGram
  rw [smul_pow, Matrix.trace_smul,
    Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (gramSlice_isHermitian G M R β (K := K)) n,
    eigenvalues_eq_gramEig, smul_eq_mul, inv_pow, div_eq_inv_mul]

/-- **THE OPERATOR INEQUALITY OF TD5**: the square of the normalised Gram slice at `β'` is under
the normalised Gram slice at `β`, in the order of the positive semidefinite matrices. -/
def SqLeLoewner (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β β' : ℝ) (K : ℕ) : Prop :=
  (normGram G M R β K - normGram G M R β' K * normGram G M R β' K).PosSemidef

/-- **TD5, THE COMPARISON OF TRACES FROM ONE OPERATOR INEQUALITY.** -/
theorem normTrace_double_le_of_loewner (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β β' : ℝ) (h : SqLeLoewner G M R β β' K) (n : ℕ) :
    normTrace G M R β' K (2 * n) ≤ normTrace G M R β K n := by
  classical
  rw [normTrace_eq_trace_normGram_pow, normTrace_eq_trace_normGram_pow, pow_mul, pow_two]
  have hherm := normGram_isHermitian G M R β' K
  have hA : (normGram G M R β' K * normGram G M R β' K).PosSemidef := by
    have h0 := Matrix.posSemidef_conjTranspose_mul_self (normGram G M R β' K)
    rwa [hherm.eq] at h0
  exact trace_pow_le_of_loewner hA h n

/-- **K-TD3, THE WITNESS AT EQUAL COUPLINGS**: at `β' = β ≥ 0` the operator inequality holds,
because the levels of the normalised Gram slice lie in `[0, 1]`. -/
theorem sqLeLoewner_self (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) : SqLeLoewner G M R β β K := by
  classical
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨U, hU, hU', hspec⟩ :=
    exists_frame (gramSlice G M R β (K := K)) (gramSlice_isHermitian G M R β (K := K))
  rw [eigenvalues_eq_gramEig] at hspec
  have hN : normGram G M R β K =
      U * diagonal (fun i ↦ gramEig G M R β K i / gramTopEig G M R β K) * Uᵀ := by
    have e : (fun i ↦ gramEig G M R β K i / gramTopEig G M R β K) =
        (gramTopEig G M R β K)⁻¹ • gramEig G M R β K := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    unfold normGram
    rw [e, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← hspec]
  unfold SqLeLoewner
  rw [hN]
  exact sub_sq_posSemidef_of_frame U _ hU
    (fun i ↦ div_nonneg (gramEig_nonneg G M R β K i) hlam.le)
    (fun i ↦ (div_le_one hlam).mpr (gramEig_le_top G M R β K i))

/-- **K-TD3**: at equal couplings TD5 returns the comparison of D34. -/
theorem normTrace_double_le_self_of_loewner {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K n : ℕ) :
    normTrace G M R β K (2 * n) ≤ normTrace G M R β K n :=
  normTrace_double_le_of_loewner G M R β β (sqLeLoewner_self G M R hβ K) n

/-- **TD5, THE RUNG**: a box of side `N` with a defect of at most `1/900` at `β`, and the operator
inequality between `β` and `β'` on the slice `(4N)³` at every large truncation: the box of side
`2N` is cold at `β'`. -/
theorem swapDefect4D_rung_of_loewner {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hloew : ∀ᶠ K : ℕ in atTop, SqLeLoewner G (slice4 N) R β β' K) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 :=
  swapDefect4D_rung_of_trace_comparison G R hβ hβ' N hA
    (hloew.mono fun K h ↦ normTrace_double_le_of_loewner G (slice4 N) R β β' h N)

/-- **TD5, THE WALK**: the walk of D31 with the operator inequality at each step. -/
theorem walk_of_loewner {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hloew : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, SqLeLoewner G (slice4 N) C.rep (βs j) (βs (j + 1)) K) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star :=
  walk_of_trace_comparison G C βs hβs hL J hanchor fun j hj N _ hA ↦
    (hloew j hj N hA).mono fun K h ↦
      normTrace_double_le_of_loewner G (slice4 N) C.rep (βs j) (βs (j + 1)) h N

/-! ### TD6: the operator inequality of TD5 asks the vacuum not to move -/

/-- The normalised Gram slice on a frame of eigenvectors of the Gram slice. -/
lemma normGram_eq_frame (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) (β : ℝ) :
    ∃ U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      normGram G M R β K =
        U * diagonal (fun i ↦ gramEig G M R β K i / gramTopEig G M R β K) * Uᵀ := by
  obtain ⟨U, hU, hU', hspec⟩ :=
    exists_frame (gramSlice G M R β (K := K)) (gramSlice_isHermitian G M R β (K := K))
  rw [eigenvalues_eq_gramEig] at hspec
  refine ⟨U, hU, hU', ?_⟩
  have e : (fun i ↦ gramEig G M R β K i / gramTopEig G M R β K) =
      (gramTopEig G M R β K)⁻¹ • gramEig G M R β K := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  unfold normGram
  rw [e, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← hspec]

/-- One minus the normalised Gram slice is positive semidefinite, at `β ≥ 0`. -/
lemma one_sub_normGram_posSemidef (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) :
    (1 - normGram G M R β K).PosSemidef := by
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨U, hU, hU', hN⟩ := normGram_eq_frame G M R β (K := K)
  rw [hN]
  exact one_sub_posSemidef_of_frame U _ hU'
    (fun i ↦ (div_le_one hlam).mpr (gramEig_le_top G M R β K i))

/-- **TD6, THE RIGIDITY OF THE OPERATOR INEQUALITY OF TD5.**  At `β ≥ 0`: under the operator
inequality between `β` and `β'`, every vector fixed by the normalised Gram slice at `β'` is fixed
by the normalised Gram slice at `β`. -/
theorem fixed_of_sqLeLoewner (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (β' : ℝ) (h : SqLeLoewner G M R β β' K)
    {v : SliceMode M d K → ℝ} (hv : normGram G M R β' K *ᵥ v = v) :
    normGram G M R β K *ᵥ v = v := by
  classical
  exact fixed_of_loewner (one_sub_normGram_posSemidef G M R hβ) h hv

/-! ### TD7: the operator inequality up to a rotation of the frame -/

open Classical in
/-- **TD7, THE OPERATOR INEQUALITY UP TO A ROTATION OF THE FRAME**: for some matrix `O` with
`Oᵀ O = 1 = O Oᵀ`, the rotated square of the normalised Gram slice at `β'` is under the normalised
Gram slice at `β`. -/
def SqLeLoewnerConj (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β β' : ℝ) (K : ℕ) : Prop :=
  ∃ O : Matrix (SliceMode M d K) (SliceMode M d K) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
    (normGram G M R β K - O * (normGram G M R β' K * normGram G M R β' K) * Oᵀ).PosSemidef

open Classical in
/-- The hypothesis of TD5 is the case `O = 1` of TD7. -/
theorem sqLeLoewnerConj_of_sqLeLoewner (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β β' : ℝ) (K : ℕ) (h : SqLeLoewner G M R β β' K) :
    SqLeLoewnerConj G M R β β' K := by
  refine ⟨1, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_one, Matrix.one_mul]
  · rw [Matrix.transpose_one, Matrix.one_mul]
  · rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact h

open Classical in
/-- **TD7, THE COMPARISON OF TRACES FROM THE OPERATOR INEQUALITY UP TO A ROTATION.** -/
theorem normTrace_double_le_of_loewner_conj (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β β' : ℝ) (h : SqLeLoewnerConj G M R β β' K) (n : ℕ) :
    normTrace G M R β' K (2 * n) ≤ normTrace G M R β K n := by
  obtain ⟨O, hO, hO', hpsd⟩ := h
  rw [normTrace_eq_trace_normGram_pow, normTrace_eq_trace_normGram_pow, pow_mul, pow_two]
  have hherm := normGram_isHermitian G M R β' K
  have hA0 : (normGram G M R β' K * normGram G M R β' K).PosSemidef := by
    have h0 := Matrix.posSemidef_conjTranspose_mul_self (normGram G M R β' K)
    rwa [hherm.eq] at h0
  have hA : (O * (normGram G M R β' K * normGram G M R β' K) * Oᵀ).PosSemidef := by
    have h1 := hA0.mul_mul_conjTranspose_same O
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hle := trace_pow_le_of_loewner hA hpsd n
  have hconj : (O * (normGram G M R β' K * normGram G M R β' K) * Oᵀ) ^ n =
      O * (normGram G M R β' K * normGram G M R β' K) ^ n * Oᵀ := by
    have h2 := conj_pow Oᵀ (normGram G M R β' K * normGram G M R β' K)
      (by rw [Matrix.transpose_transpose]; exact hO')
      (by rw [Matrix.transpose_transpose]; exact hO) n
    rw [Matrix.transpose_transpose] at h2
    exact h2
  rw [hconj, Matrix.trace_mul_cycle, hO, Matrix.one_mul] at hle
  exact hle

/-- **TD7, THE RUNG** from the operator inequality up to a rotation, at every large truncation. -/
theorem swapDefect4D_rung_of_loewner_conj {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hloew : ∀ᶠ K : ℕ in atTop, SqLeLoewnerConj G (slice4 N) R β β' K) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 :=
  swapDefect4D_rung_of_trace_comparison G R hβ hβ' N hA
    (hloew.mono fun K h ↦ normTrace_double_le_of_loewner_conj G (slice4 N) R β β' h N)

/-- **TD7, THE WALK** of D31 with the operator inequality up to a rotation at each step. -/
theorem walk_of_loewner_conj {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hloew : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, SqLeLoewnerConj G (slice4 N) C.rep (βs j) (βs (j + 1)) K) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star :=
  walk_of_trace_comparison G C βs hβs hL J hanchor fun j hj N _ hA ↦
    (hloew j hj N hA).mono fun K h ↦
      normTrace_double_le_of_loewner_conj G (slice4 N) C.rep (βs j) (βs (j + 1)) h N

end Rung

end

end Aperanton.SliceTransferDeriv4D

#print axioms Aperanton.SliceTransferDeriv4D.hasDerivAt_trace_pow
#print axioms Aperanton.SliceTransferDeriv4D.hasDerivAt_defect
#print axioms Aperanton.SliceTransferDeriv4D.levels_identity
#print axioms Aperanton.SliceTransferDeriv4D.hasDerivAt_defect_levels
#print axioms Aperanton.SliceTransferDeriv4D.trace_pow_le_of_loewner
#print axioms Aperanton.SliceTransferDeriv4D.normTrace_double_le_of_loewner
#print axioms Aperanton.SliceTransferDeriv4D.sqLeLoewner_self
#print axioms Aperanton.SliceTransferDeriv4D.swapDefect4D_rung_of_loewner
#print axioms Aperanton.SliceTransferDeriv4D.walk_of_loewner
#print axioms Aperanton.SliceTransferDeriv4D.fixed_of_loewner
#print axioms Aperanton.SliceTransferDeriv4D.fixed_of_sqLeLoewner
#print axioms Aperanton.SliceTransferDeriv4D.normTrace_double_le_of_loewner_conj
#print axioms Aperanton.SliceTransferDeriv4D.swapDefect4D_rung_of_loewner_conj
#print axioms Aperanton.SliceTransferDeriv4D.walk_of_loewner_conj
