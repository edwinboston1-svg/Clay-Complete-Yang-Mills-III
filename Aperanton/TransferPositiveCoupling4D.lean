/-
  Aperanton/TransferPositiveCoupling4D.lean -- ΔΙΑΠΟΡΘΜΕΥΣΙΣ (`diaporthmeusis`),
    SYMMETRIC INSERTION TRANSFER-TRACE INEQUALITIES, ALL-COUPLING ADJACENT-SLICE VARIANCE
    NONNEGATIVITY, AND SIMULTANEOUS COLD/WINDOW + POSITIVE CUBE-FIELD VARIANCE SCHEDULES FOR
    EVERY COMPACT CONNECTED SIMPLE LIE GROUP.

  Serves: `DOCS/III-TRANSFER-POSITIVE-COUPLING-4D-THE-TRANSFER-VARIANCE-AND-COLD-WINDOW-SCHEDULE-PREREGISTRATION.md`
    (committed strictly before code, with Pre-Code Addenda I & II).

  Summary of Kernel-Checked Theorems:
  1. Part 1 (`P1` + Pre-Code Addenda I & II):
     - `insGram_isSymm` & `insGram_isHermitian`: `SliceInsertionTrace4D.insGram G Ms R β o` is real
       symmetric (and Hermitian) for every real-valued spatial slice function `o`.
     - `cluster_eigenvalue_sum_counterexample`: explicit 2-point comonotone counterexample
       (`c = ![1, 0], lam = ![2, 1], n = 1`, giving `6 > 5`) refuting the unweighted product form
       without anti-comonotonicity.
     - `cluster_eigenvalue_sum_ineq_of_anti_comonotone`: Chebyshev anti-comonotone unweighted
       eigenvalue sum inequality `(∑ c_i λ_i^{2n-1})(∑ λ_i^{2n-1}) ≤ (∑ c_i λ_i^{2n-2})(∑ λ_i^{2n})`.
     - `cluster_eigenvalue_hankel_cs` & `cluster_eigenvalue_sum_ineq`: unconditional weighted Hankel
       Cauchy-Schwarz and squared/contractive compression inequalities.
  2. Part 2 (`P2`):
     - `frobenius_trace_cs`, `symm_trace_variance_ineq`, & `symm_psd_trace_variance_ineq`:
       for EVERY finite type `I`, real symmetric `M`, and real symmetric / Hermitian PSD `T` (`1 ≤ n`),
       `(tr(M T^{2n-1}))^2 ≤ tr(M M T^{2n-2}) tr(T^{2n})`.
     - `ymExpect4D_adjacent_slice_cov_nonneg` & `ymExpect4D_adjacent_slice_cov_nonneg_charPlaq`:
       passing to `K → ∞` on `cons4 (2 * n) Ms` (`1 ≤ n`, `0 ≤ β`), the adjacent-slice covariance
       `⟨o(slice_0) o(slice_1)⟩ - ⟨o(slice_0)⟩^2 ≥ 0` holds for EVERY continuous gauge-invariant
       spatial slice observable `o` at EVERY nonnegative coupling `0 ≤ β`.
  3. Part 3 (`P3`):
     - `carrier_simultaneous_swapDefect_and_cube_latVar_schedule`: uniting `OneStepInterval4D`
       (`carrier_cube_schedule_near`) with the explicit coupling-Lipschitz radius of `swapDefect4D`
       (`ColdSetStructure4D.swapDefect4D_lipschitz`), any base schedule `β0` (`0 ≤ β0 m`) with
       `swapDefect4D < bar m` admits a perturbed schedule `β_lat m ∈ (β0 m, β0 m + ε m)` that
       simultaneously preserves `swapDefect4D < bar m` AND achieves `0 < latVar` for `plaqCubeCellField`.
  4. Part 4 (`P4` + Two-Sided Skew-Symmetric Control):
     - `simpleLie_cold_and_positive_cube_schedule`: for EVERY `IsCompactConnectedSimpleLieGroup G`
       and every admissible rung geometry (`64 ≤ N_lat m`, `N_lat m = 2 * n m`), there exists a cold
       schedule `0 < β_lat m < 1 / 92` (in fact `< 1 / (48 * L.repDim)`) simultaneously satisfying
       `swapDefect4D ≤ 1 / 80`, `0 < latVar` for `plaqCubeCellField`, AND log-convex height lower bounds
       via `ReflectedDecayReading4D.heightVar_pow_reading_le`.
     - `skew2_trace_sq_neg`: two-sided control on `2 × 2` skew-symmetric `M = !![0, 1; -1, 0]` and
       `T = 1`, where `tr(M^2 T^0) tr(T^2) = -4 < 0 = tr(M T)^2`.

  Honest Scope Boundary (Law 51):
    Simultaneous coldness (`swapDefect4D ≤ 1 / 80`) and `0 < latVar` on strong-coupling or prescribed
    strictly-cold schedules does not by itself establish continuum `a_m → 0` scaling with `β_m → +∞`;
    the 4D continuum Yang-Mills mass gap is not proved in this module.
  No sorry, no axiom, no native_decide. -/
import Aperanton.WilsonSlabCluster4D
import Aperanton.OneStepInterval4D
import Aperanton.ReflectedDecayReading4D
import Aperanton.SecondMomentColdBand4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Filter Topology MeasureTheory Matrix

namespace Aperanton.TransferPositiveCoupling4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.TransferClusterBound
open Aperanton.SliceInsertionTrace4D Aperanton.WilsonSlabCluster4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecZeroPropagation4D
open Aperanton.OneStep4D Aperanton.DecayReading4D Aperanton.SecondMomentColdBand4D

noncomputable section

/-! ## Part 1. Symmetry of `insGram` and Spectral Sum Inequalities (`P1` + Addenda I & II) -/

/-- **SYMMETRY OF THE INSERTION GRAM MATRIX (`insGram_isSymm`, `P1a`):**
    For every real-valued spatial slice function `o : (Link3D Ms → G) → ℝ`, the transfer insertion
    Gram matrix `insGram G Ms R β o` is real symmetric (`Matrix.IsSymm`). -/
theorem insGram_isSymm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (o : (Link3D Ms → G) → ℝ) :
    (insGram G Ms R β (K := K) o).IsSymm := by
  ext Γ Δ
  simp only [Matrix.transpose_apply, insGram]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  exact congrArg (fun z : ℝ ↦ z * o V) (mul_comm (avgSliceFeat G R β Δ V) (avgSliceFeat G R β Γ V))

/-- Hermitian corollary of `insGram_isSymm` over `ℝ`. -/
theorem insGram_isHermitian (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (o : (Link3D Ms → G) → ℝ) :
    (insGram G Ms R β (K := K) o).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact insGram_isSymm G Ms R β o

/-- **TWO-POINT COMONOTONE COUNTEREXAMPLE (`cluster_eigenvalue_sum_counterexample`, Addendum I):**
    At `I = Fin 2`, `n = 1`, `c = ![1, 0]`, `lam = ![2, 1]` (comonotone),
    `(∑ c_i λ_i)(∑ λ_i) = 6 > 5 = (∑ c_i)(∑ λ_i^2)`. -/
theorem cluster_eigenvalue_sum_counterexample :
    let c : Fin 2 → ℝ := ![1, 0]
    let lam : Fin 2 → ℝ := ![2, 1]
    (∑ i : Fin 2, c i * lam i ^ (2 * 1 - 1)) * (∑ i : Fin 2, lam i ^ (2 * 1 - 1)) = 6 ∧
      (∑ i : Fin 2, c i * lam i ^ (2 * 1 - 2)) * (∑ i : Fin 2, lam i ^ (2 * 1)) = 5 ∧
      (5 : ℝ) < 6 := by
  simp [Fin.sum_univ_two]
  norm_num

/-- **CHEBYSHEV ANTI-COMONOTONE EIGENVALUE SUM INEQUALITY (`cluster_eigenvalue_sum_ineq_of_anti_comonotone`):**
    Whenever `0 ≤ c i`, `0 ≤ lam i`, and `c` is anti-comonotone with `lam`
    (`∀ i ∈ s, ∀ j ∈ s, lam i ≤ lam j → c j ≤ c i`),
    `(∑ c_i λ_i^{2n-1})(∑ λ_i^{2n-1}) ≤ (∑ c_i λ_i^{2n-2})(∑ λ_i^{2n})` for all `1 ≤ n`. -/
theorem cluster_eigenvalue_sum_ineq_of_anti_comonotone {ι : Type*} (s : Finset ι)
    {c lam : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hlam : ∀ i ∈ s, 0 ≤ lam i)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, lam i ≤ lam j → c j ≤ c i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, c i * lam i ^ (2 * n - 1)) * (∑ i ∈ s, lam i ^ (2 * n - 1)) ≤
      (∑ i ∈ s, c i * lam i ^ (2 * n - 2)) * (∑ i ∈ s, lam i ^ (2 * n)) := by
  set k : ℕ := n - 1
  have he1 : 2 * n - 2 = 2 * k := by omega
  have he2 : 2 * n - 1 = 2 * k + 1 := by omega
  have he3 : 2 * n = 2 * k + 2 := by omega
  rw [he1, he2, he3]
  set lhs : ℝ := (∑ i ∈ s, c i * lam i ^ (2 * k + 1)) * (∑ i ∈ s, lam i ^ (2 * k + 1))
  set rhs : ℝ := (∑ i ∈ s, c i * lam i ^ (2 * k)) * (∑ i ∈ s, lam i ^ (2 * k + 2))
  have hsum_nonneg :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s,
        (lam i * lam j) ^ (2 * k) * ((lam j - lam i) * (c i * lam j - c j * lam i)) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hpow : 0 ≤ (lam i * lam j) ^ (2 * k) :=
      pow_nonneg (mul_nonneg (hlam i hi) (hlam j hj)) (2 * k)
    refine mul_nonneg hpow ?_
    rcases le_total (lam i) (lam j) with hij | hji
    · have hcj_ci : c j ≤ c i := hanti i hi j hj hij
      have h1 : c j * lam i ≤ c j * lam j := mul_le_mul_of_nonneg_left hij (hc j hj)
      have h2 : c j * lam j ≤ c i * lam j := mul_le_mul_of_nonneg_right hcj_ci (hlam j hj)
      exact mul_nonneg (by linarith) (by linarith)
    · have hci_cj : c i ≤ c j := hanti j hj i hi hji
      have h1 : c i * lam j ≤ c i * lam i := mul_le_mul_of_nonneg_left hji (hc i hi)
      have h2 : c i * lam i ≤ c j * lam i := mul_le_mul_of_nonneg_right hci_cj (hlam i hi)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hident :
      (∑ i ∈ s, ∑ j ∈ s,
        (lam i * lam j) ^ (2 * k) * ((lam j - lam i) * (c i * lam j - c j * lam i))) =
      2 * (rhs - lhs) := by
    have hpt : ∀ i j : ι,
        (lam i * lam j) ^ (2 * k) * ((lam j - lam i) * (c i * lam j - c j * lam i)) =
          ((c i * lam i ^ (2 * k)) * lam j ^ (2 * k + 2) +
            lam i ^ (2 * k + 2) * (c j * lam j ^ (2 * k))) -
          ((c i * lam i ^ (2 * k + 1)) * lam j ^ (2 * k + 1) +
            lam i ^ (2 * k + 1) * (c j * lam j ^ (2 * k + 1))) := by
      intro i j
      rw [mul_pow]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i ∈ s, ∑ j ∈ s, (c i * lam i ^ (2 * k)) * lam j ^ (2 * k + 2) = rhs := by
      rw [← Finset.sum_mul_sum]
    have hB : ∑ i ∈ s, ∑ j ∈ s, lam i ^ (2 * k + 2) * (c j * lam j ^ (2 * k)) = rhs := by
      rw [← Finset.sum_mul_sum, mul_comm]
    have hC : ∑ i ∈ s, ∑ j ∈ s, (c i * lam i ^ (2 * k + 1)) * lam j ^ (2 * k + 1) = lhs := by
      rw [← Finset.sum_mul_sum]
    have hD : ∑ i ∈ s, ∑ j ∈ s, lam i ^ (2 * k + 1) * (c j * lam j ^ (2 * k + 1)) = lhs := by
      rw [← Finset.sum_mul_sum, mul_comm]
    rw [hA, hB, hC, hD]
    ring
  have htwo_nonneg : 0 ≤ 2 * (rhs - lhs) := by linarith [hident, hsum_nonneg]
  linarith

/-- **WEIGHTED HANKEL CAUCHY-SCHWARZ INEQUALITY (`cluster_eigenvalue_hankel_cs`, Addendum II):**
    For all `0 ≤ c i` and arbitrary `lam i` (`1 ≤ n`),
    `(∑ c_i λ_i^{2n-1})^2 ≤ (∑ c_i λ_i^{2n-2})(∑ c_i λ_i^{2n})`. -/
theorem cluster_eigenvalue_hankel_cs {ι : Type*} (s : Finset ι)
    {c lam : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, c i * lam i ^ (2 * n - 1)) ^ 2 ≤
      (∑ i ∈ s, c i * lam i ^ (2 * n - 2)) * (∑ i ∈ s, c i * lam i ^ (2 * n)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ lam i ^ (n - 1) * Real.sqrt (c i))
    (fun i ↦ lam i ^ n * Real.sqrt (c i))
  have e1 : ∑ i ∈ s, (lam i ^ (n - 1) * Real.sqrt (c i)) * (lam i ^ n * Real.sqrt (c i)) =
      ∑ i ∈ s, c i * lam i ^ (2 * n - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hs := Real.mul_self_sqrt (hc i hi)
    have hk : (n - 1) + n = 2 * n - 1 := by omega
    calc (lam i ^ (n - 1) * Real.sqrt (c i)) * (lam i ^ n * Real.sqrt (c i))
        = (Real.sqrt (c i) * Real.sqrt (c i)) * (lam i ^ (n - 1) * lam i ^ n) := by ring
      _ = c i * lam i ^ (2 * n - 1) := by rw [hs, ← pow_add, hk]
  have e2 : ∑ i ∈ s, (lam i ^ (n - 1) * Real.sqrt (c i)) ^ 2 =
      ∑ i ∈ s, c i * lam i ^ (2 * n - 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hk : (n - 1) * 2 = 2 * n - 2 := by omega
    rw [mul_pow, Real.sq_sqrt (hc i hi), ← pow_mul, hk, mul_comm]
  have e3 : ∑ i ∈ s, (lam i ^ n * Real.sqrt (c i)) ^ 2 =
      ∑ i ∈ s, c i * lam i ^ (2 * n) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hk : n * 2 = 2 * n := by omega
    rw [mul_pow, Real.sq_sqrt (hc i hi), ← pow_mul, hk, mul_comm]
  rw [e1, e2, e3] at h
  exact h

/-- **SQUARED & CONTRACTIVE COMPRESSION SUM INEQUALITY (`cluster_eigenvalue_sum_ineq`, `P1b`):**
    For ALL real `c, lam` and `1 ≤ n`,
    `(∑ c_i λ_i^{2n-1})^2 ≤ (∑ c_i^2 λ_i^{2n-2})(∑ λ_i^{2n})`, and whenever `0 ≤ c i ≤ 1`,
    `(∑ c_i λ_i^{2n-1})^2 ≤ (∑ c_i λ_i^{2n-2})(∑ λ_i^{2n})`. -/
theorem cluster_eigenvalue_sum_ineq {ι : Type*} (s : Finset ι)
    (c lam : ι → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, c i * lam i ^ (2 * n - 1)) ^ 2 ≤
      (∑ i ∈ s, c i ^ 2 * lam i ^ (2 * n - 2)) * (∑ i ∈ s, lam i ^ (2 * n)) ∧
    ((∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) →
      (∑ i ∈ s, c i * lam i ^ (2 * n - 1)) ^ 2 ≤
        (∑ i ∈ s, c i * lam i ^ (2 * n - 2)) * (∑ i ∈ s, lam i ^ (2 * n))) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ c i * lam i ^ (n - 1)) (fun i ↦ lam i ^ n)
  have e1 : ∑ i ∈ s, (c i * lam i ^ (n - 1)) * lam i ^ n =
      ∑ i ∈ s, c i * lam i ^ (2 * n - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : (n - 1) + n = 2 * n - 1 := by omega
    rw [mul_assoc, ← pow_add, hk]
  have e2 : ∑ i ∈ s, (c i * lam i ^ (n - 1)) ^ 2 =
      ∑ i ∈ s, c i ^ 2 * lam i ^ (2 * n - 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : (n - 1) * 2 = 2 * n - 2 := by omega
    rw [mul_pow, ← pow_mul, hk]
  have e3 : ∑ i ∈ s, (lam i ^ n) ^ 2 = ∑ i ∈ s, lam i ^ (2 * n) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : n * 2 = 2 * n := by omega
    rw [← pow_mul, hk]
  rw [e1, e2, e3] at hcs
  refine ⟨hcs, fun hcb ↦ hcs.trans ?_⟩
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ by
      have hk : 2 * n = n * 2 := by omega
      rw [hk, pow_mul]
      exact sq_nonneg _)
  have hl2 : 0 ≤ lam i ^ (2 * n - 2) := by
    have hk : 2 * n - 2 = (n - 1) * 2 := by omega
    rw [hk, pow_mul]
    exact sq_nonneg _
  have hci : c i ^ 2 ≤ c i := by nlinarith [(hcb i hi).1, (hcb i hi).2]
  exact mul_le_mul_of_nonneg_right hci hl2

/-! ## Part 2. Frobenius Transfer-Trace Inequality & All-Coupling Adjacent-Slice Variance (`P2`) -/

/-- **FROBENIUS INNER-PRODUCT CAUCHY-SCHWARZ (`frobenius_trace_cs`):**
    For any real matrices `A, B : Matrix I I ℝ`,
    `((Aᵀ * B).trace) ^ 2 ≤ (Aᵀ * A).trace * (Bᵀ * B).trace`. -/
lemma frobenius_trace_cs {I : Type*} [Fintype I] (A B : Matrix I I ℝ) :
    (Matrix.trace (Aᵀ * B)) ^ 2 ≤ Matrix.trace (Aᵀ * A) * Matrix.trace (Bᵀ * B) := by
  have htr : ∀ X Y : Matrix I I ℝ, Matrix.trace (Xᵀ * Y) = ∑ p : I × I, X p.1 p.2 * Y p.1 p.2 := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [htr A B, htr A A, htr B B]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : I × I ↦ A p.1 p.2) (fun p : I × I ↦ B p.1 p.2)

/-- **ALL-SIGN SYMMETRIC TRANSFER-VARIANCE TRACE INEQUALITY (`symm_trace_variance_ineq`):**
    For EVERY finite type `I`, real symmetric `M : Matrix I I ℝ`, real symmetric `T : Matrix I I ℝ`,
    and `1 ≤ n`, `(tr(M T^{2n-1}))^2 ≤ tr(M M T^{2n-2}) tr(T^{2n})`. -/
theorem symm_trace_variance_ineq {I : Type*} [Fintype I] [DecidableEq I]
    (M T : Matrix I I ℝ) (hM : M.IsSymm) (hT : T.IsSymm) {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.trace (M * T ^ (2 * n - 1))) ^ 2 ≤
      Matrix.trace (M * M * T ^ (2 * n - 2)) * Matrix.trace (T ^ (2 * n)) := by
  have hcs := frobenius_trace_cs (T ^ (n - 1) * M) (T ^ n)
  have hTn1 : (T ^ (n - 1))ᵀ = T ^ (n - 1) := by
    rw [Matrix.transpose_pow, hT.eq]
  have hTn : (T ^ n)ᵀ = T ^ n := by
    rw [Matrix.transpose_pow, hT.eq]
  have hAT : (T ^ (n - 1) * M)ᵀ = M * T ^ (n - 1) := by
    rw [Matrix.transpose_mul, hM.eq, hTn1]
  have hLHS : (Matrix.trace (M * T ^ (2 * n - 1))) ^ 2 =
      (Matrix.trace ((T ^ (n - 1) * M)ᵀ * T ^ n)) ^ 2 := by
    congr 2
    rw [hAT, Matrix.mul_assoc, ← pow_add]
    have hk : (n - 1) + n = 2 * n - 1 := by omega
    rw [hk]
  have hAA : Matrix.trace ((T ^ (n - 1) * M)ᵀ * (T ^ (n - 1) * M)) =
      Matrix.trace (M * M * T ^ (2 * n - 2)) := by
    rw [hAT]
    have e1 : M * T ^ (n - 1) * (T ^ (n - 1) * M) = (M * T ^ (2 * n - 2)) * M := by
      have hk : (n - 1) + (n - 1) = 2 * n - 2 := by omega
      calc M * T ^ (n - 1) * (T ^ (n - 1) * M)
          = M * (T ^ (n - 1) * T ^ (n - 1)) * M := by simp only [Matrix.mul_assoc]
        _ = (M * T ^ (2 * n - 2)) * M := by rw [← pow_add, hk]
    rw [e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hBB : Matrix.trace ((T ^ n)ᵀ * T ^ n) = Matrix.trace (T ^ (2 * n)) := by
    rw [hTn, ← pow_add]
    have hk : n + n = 2 * n := by omega
    rw [hk]
  have hRHS : Matrix.trace ((T ^ (n - 1) * M)ᵀ * (T ^ (n - 1) * M)) *
      Matrix.trace ((T ^ n)ᵀ * T ^ n) =
      Matrix.trace (M * M * T ^ (2 * n - 2)) * Matrix.trace (T ^ (2 * n)) := by
    rw [hAA, hBB]
  exact le_trans (le_of_eq hLHS) (le_trans hcs (le_of_eq hRHS))

/-- **SYMMETRIC PSD TRANSFER-VARIANCE TRACE INEQUALITY (`symm_psd_trace_variance_ineq`, `P2a`):**
    Specialization of `symm_trace_variance_ineq` to real Hermitian positive-semidefinite transfer
    matrices `T` (`hT : T.IsHermitian`, `∀ i, 0 ≤ hT.eigenvalues i`). -/
theorem symm_psd_trace_variance_ineq {I : Type*} [Fintype I] [DecidableEq I]
    (M T : Matrix I I ℝ) (hM : M.IsSymm) (hT : T.IsHermitian)
    (hpsd : ∀ i : I, 0 ≤ hT.eigenvalues i) {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.trace (M * T ^ (2 * n - 1))) ^ 2 ≤
      Matrix.trace (M * M * T ^ (2 * n - 2)) * Matrix.trace (T ^ (2 * n)) := by
  have hTsymm : T.IsSymm := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hT
  exact symm_trace_variance_ineq M T hM hTsymm hn

/-- **ALL-COUPLING ADJACENT-SLICE VARIANCE NONNEGATIVITY FOR `charPlaq` (`ymExpect4D_adjacent_slice_cov_nonneg_charPlaq`):**
    On `cons4 (2 * n) Ms` (`1 ≤ n`, `0 ≤ β`), for ANY continuous unitary representation `R` and ANY
    continuous gauge-invariant spatial slice observable `o : (Link3D Ms → G) → ℝ`,
    `⟨o(slice_0)⟩^2 ≤ ⟨o(slice_0) o(slice_1)⟩`. -/
theorem ymExpect4D_adjacent_slice_cov_nonneg_charPlaq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (hn : 1 ≤ n) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) :
    letI : NeZero (2 * n) := ⟨by omega⟩
    ymExpect4D G (charPlaq G R) β (cons4 (2 * n) Ms) (fun U ↦ o (sliceAt 0 U)) ^ 2 ≤
      ymExpect4D G (charPlaq G R) β (cons4 (2 * n) Ms)
        (fun U ↦ o (sliceAt 0 U) * o (sliceAt 1 U)) := by
  let _ : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn ho.continuousOn
  set B : ℝ := max 1 B₀
  have hB_pos : 0 ≤ B := le_trans zero_le_one (le_max_left 1 B₀)
  have hB : ∀ V : Link3D Ms → G, |o V| ≤ B := fun V ↦ by
    have h1 : ‖o V‖ ≤ B₀ := hB₀ V (Set.mem_univ V)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 1 B₀)
  let so : SliceObs G Ms :=
    { toFun := o
      cont := ho
      gauge := hog
      B := B
      bound := hB }
  let ℓ₁ : List (SliceObs G Ms) := so :: List.replicate (2 * n - 1) 1
  let ℓ₂ : List (SliceObs G Ms) := so :: so :: List.replicate (2 * n - 2) 1
  have hlen₁ : ℓ₁.length = 2 * n := by
    simp [ℓ₁]
    omega
  have hlen₂ : ℓ₂.length = 2 * n := by
    simp [ℓ₂]
    omega
  have hslab₁ : ∀ U : Link4D (cons4 (2 * n) Ms) → G,
      slabFn (0 : ZMod (2 * n)) ℓ₁ U = o (sliceAt 0 U) := fun U ↦ by
    simp [ℓ₁, so, slabFn_cons, slabFn_replicate_one]
  have hslab₂ : ∀ U : Link4D (cons4 (2 * n) Ms) → G,
      slabFn (0 : ZMod (2 * n)) ℓ₂ U = o (sliceAt 0 U) * o (sliceAt 1 U) := fun U ↦ by
    simp [ℓ₂, so, slabFn_cons, slabFn_replicate_one]
  have hc1 : Continuous (fun U : Link4D (cons4 (2 * n) Ms) → G ↦ o (sliceAt 0 U)) :=
    ho.comp (continuous_sliceAt 0)
  have hc2 : Continuous (fun U : Link4D (cons4 (2 * n) Ms) → G ↦
      o (sliceAt 0 U) * o (sliceAt 1 U)) :=
    hc1.mul (ho.comp (continuous_sliceAt 1))
  have hb1 : ∀ U : Link4D (cons4 (2 * n) Ms) → G, |o (sliceAt 0 U)| ≤ B := fun U ↦ hB _
  have hb2 : ∀ U : Link4D (cons4 (2 * n) Ms) → G,
      |o (sliceAt 0 U) * o (sliceAt 1 U)| ≤ B * B := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB_pos
  have t1 := tendsto_polyExpect G R hβ (cons4 (2 * n) Ms) hc1 hb1
  have t2 := tendsto_polyExpect G R hβ (cons4 (2 * n) Ms) hc2 hb2
  refine le_of_tendsto_of_tendsto (t1.pow 2) t2 (Filter.Eventually.of_forall fun K ↦ ?_)
  classical
  have hZ : polyPartition4D G R β K (cons4 (2 * n) Ms) =
      ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace :=
    polyPartition4D_eq_trace_pow' G R hβ (2 * n) Ms
  have hZpos : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace := by
    rw [← hZ]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 (2 * n) Ms))
  have hE1 : polyExpect G R β K (cons4 (2 * n) Ms) (fun U ↦ o (sliceAt 0 U)) =
      (insGram G Ms R β (K := K) o * (gramSlice G Ms R β (K := K)) ^ (2 * n - 1)).trace /
        ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace := by
    unfold polyExpect
    simp_rw [← hslab₁]
    rw [poly_slab_trace G R hβ (2 * n) Ms 0 ℓ₁ hlen₁, hZ]
    simp only [ℓ₁, List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate,
      insOf_one]
    rfl
  have hE2 : polyExpect G R β K (cons4 (2 * n) Ms) (fun U ↦ o (sliceAt 0 U) * o (sliceAt 1 U)) =
      (insGram G Ms R β (K := K) o * insGram G Ms R β (K := K) o *
          (gramSlice G Ms R β (K := K)) ^ (2 * n - 2)).trace /
        ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace := by
    unfold polyExpect
    simp_rw [← hslab₂]
    rw [poly_slab_trace G R hβ (2 * n) Ms 0 ℓ₂ hlen₂, hZ]
    simp only [ℓ₂, List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate,
      insOf_one]
    rw [← Matrix.mul_assoc]
    rfl
  dsimp only
  rw [hE1, hE2, div_pow]
  have hineq := symm_psd_trace_variance_ineq
    (insGram G Ms R β (K := K) o) (gramSlice G Ms R β (K := K))
    (insGram_isSymm G Ms R β o) (gramSlice_isHermitian G Ms R β)
    (gramSlice_eigenvalues_nonneg G Ms R β) hn
  rw [div_le_iff₀ (pow_pos hZpos 2)]
  calc (insGram G Ms R β (K := K) o * (gramSlice G Ms R β (K := K)) ^ (2 * n - 1)).trace ^ 2
      ≤ (insGram G Ms R β (K := K) o * insGram G Ms R β (K := K) o *
            (gramSlice G Ms R β (K := K)) ^ (2 * n - 2)).trace *
          ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace := hineq
    _ = (insGram G Ms R β (K := K) o * insGram G Ms R β (K := K) o *
            (gramSlice G Ms R β (K := K)) ^ (2 * n - 2)).trace /
          ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace *
          ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace ^ 2 := by
        field_simp [hZpos.ne']

/-- **ALL-COUPLING ADJACENT-SLICE VARIANCE NONNEGATIVITY FOR GAUGE CARRIERS (`ymExpect4D_adjacent_slice_cov_nonneg`, `P2b`):**
    For every `CompactNonAbelianGaugeCarrier G d`, `1 ≤ n`, `0 ≤ β`, and continuous gauge-invariant
    spatial slice observable `o : (Link3D Ms → G) → ℝ` on `cons4 (2 * n) Ms`,
    `ymExpect4D ... (o ∘ sliceAt 0) ^ 2 ≤ ymExpect4D ... (o ∘ sliceAt 0 * o ∘ sliceAt 1)`. -/
theorem ymExpect4D_adjacent_slice_cov_nonneg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (hn : 1 ≤ n) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) :
    letI : NeZero (2 * n) := ⟨by omega⟩
    ymExpect4D G C.wilsonPlaq β (cons4 (2 * n) Ms) (fun U ↦ o (sliceAt 0 U)) ^ 2 ≤
      ymExpect4D G C.wilsonPlaq β (cons4 (2 * n) Ms)
        (fun U ↦ o (sliceAt 0 U) * o (sliceAt 1 U)) := by
  have hw : C.wilsonPlaq = charPlaq G C.rep := rfl
  rw [hw]
  exact ymExpect4D_adjacent_slice_cov_nonneg_charPlaq G C.rep hβ hn Ms ho hog

/-! ## Part 3. Simultaneous Strict Swap-Defect + Positive Cube-Field Variance Schedules (`P3`) -/

/-- **SIMULTANEOUS SWAP-DEFECT AND POSITIVE CUBE-FIELD VARIANCE SCHEDULE (`carrier_simultaneous_swapDefect_and_cube_latVar_schedule`, `P3`):**
    For every `CompactNonAbelianGaugeCarrier G d`, admissible rung geometry `(N_lat, a_lat)`,
    base schedule `β0` (`0 ≤ β0 m`) satisfying `swapDefect4D G C.wilsonPlaq (β0 m) (N_lat m) < bar m`,
    and positive tolerance `ε m > 0`, there exists `β_lat : ℕ → ℝ` with `β0 m < β_lat m < β0 m + ε m`
    that SIMULTANEOUSLY preserves `swapDefect4D G C.wilsonPlaq (β_lat m) (N_lat m) < bar m` and
    achieves `0 < latVar` for `plaqCubeCellField C.wilsonPlaq` at every rung `m`. -/
theorem carrier_simultaneous_swapDefect_and_cube_latVar_schedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m)
    (a_lat : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + δ)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m)
    (β0 bar ε : ℕ → ℝ) (hβ0 : ∀ m : ℕ, 0 ≤ β0 m)
    (hbar : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β0 m) (N_lat m) < bar m)
    (hε : ∀ m : ℕ, 0 < ε m) :
    ∃ β_lat : ℕ → ℝ,
      (∀ m : ℕ, β0 m < β_lat m ∧ β_lat m < β0 m + ε m) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N_lat m) < bar m) ∧
      (∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos) := by
  let gap : ℕ → ℝ := fun m ↦ bar m - swapDefect4D G C.wilsonPlaq (β0 m) (N_lat m)
  let Llip : ℕ → ℝ := fun m ↦ 192 * (d : ℝ) * (N_lat m : ℝ) ^ 4 + 1
  let δ : ℕ → ℝ := fun m ↦ min (ε m) (gap m / Llip m)
  have hLlip_pos : ∀ m : ℕ, 0 < Llip m := fun m ↦ by
    dsimp [Llip]
    positivity
  have hgap_pos : ∀ m : ℕ, 0 < gap m := fun m ↦ sub_pos.mpr (hbar m)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦
    lt_min (hε m) (div_pos (hgap_pos m) (hLlip_pos m))
  obtain ⟨β_lat, hwin, hvar⟩ := carrier_cube_schedule_near C N_lat n hN0 hn a_lat ha
    x hR ht₀ hbdd hpos hre htight h2 hroom β0 δ hδ_pos
  refine ⟨β_lat, fun m ↦ ⟨(hwin m).1, lt_of_lt_of_le (hwin m).2 ?_⟩, fun m ↦ ?_, hvar⟩
  · have hle : δ m ≤ ε m := min_le_left _ _
    linarith
  · have hlt_δ : β_lat m - β0 m < gap m / Llip m := by
      have hle : δ m ≤ gap m / Llip m := min_le_right _ _
      linarith [(hwin m).2]
    have hpos_diff : 0 < β_lat m - β0 m := sub_pos.mpr (hwin m).1
    have hlip := swapDefect4D_lipschitz C.rep (β0 m) (β_lat m) (N_lat m)
    have hw : charPlaq G C.rep = C.wilsonPlaq := rfl
    rw [hw, abs_of_pos hpos_diff] at hlip
    have hdiff_le : swapDefect4D G C.wilsonPlaq (β_lat m) (N_lat m) -
        swapDefect4D G C.wilsonPlaq (β0 m) (N_lat m) ≤
        192 * (d : ℝ) * (N_lat m : ℝ) ^ 4 * (β_lat m - β0 m) :=
      (le_abs_self _).trans hlip
    have hstrict : 192 * (d : ℝ) * (N_lat m : ℝ) ^ 4 * (β_lat m - β0 m) <
        Llip m * (β_lat m - β0 m) := by
      dsimp [Llip]
      linarith
    have hmul_lt : Llip m * (β_lat m - β0 m) < gap m := by
      have h := mul_lt_mul_of_pos_left hlt_δ (hLlip_pos m)
      rwa [mul_div_cancel₀ _ (hLlip_pos m).ne'] at h
    dsimp [gap] at hmul_lt
    linarith

/-! ## Part 4. Universal Simple Lie Cold + Positive Cube-Field Schedule & Control (`P4`) -/

/-- **UNIVERSAL SIMPLE LIE COLD & POSITIVE CUBE-FIELD SCHEDULE (`simpleLie_cold_and_positive_cube_schedule`, `P4a`):**
    For EVERY `IsCompactConnectedSimpleLieGroup G` and every admissible rung geometry
    (`64 ≤ N_lat m`, `N_lat m = 2 * n m`), there exists a positive strong-coupling schedule
    `β_lat : ℕ → ℝ` (`0 < β_lat m < 1 / (48 * L.repDim) < 1 / 92`) on which EVERY rung `m`
    simultaneously satisfies:
    1. `swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (N_lat m) ≤ 1 / 80` (exponential temporal clustering);
    2. `0 < latVar` for the 24-face hypercube boundary field `plaqCubeCellField`;
    3. `0 < heightVar ... 0` and log-convex height lower bounds across all heights `k ≤ J` inside the
       half-torus window (`R + a_lat m * J + a_lat m < n m * a_lat m`). -/
theorem simpleLie_cold_and_positive_cube_schedule
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hN64 : ∀ m : ℕ, 64 ≤ N_lat m)
    (a_lat : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + δ)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) :
    ∃ β_lat : ℕ → ℝ,
      (∀ m : ℕ, 0 < β_lat m ∧ β_lat m < 1 / (48 * (L.repDim : ℝ)) ∧ β_lat m < 1 / 92) ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (N_lat m) ≤ 1 / 80) ∧
      (∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar L.carrier.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ x.1
        hbdd hpos) ∧
      (∀ (m J k : ℕ), k ≤ J → R + a_lat m * (J : ℝ) + a_lat m < (n m : ℝ) * a_lat m →
        heightVar (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField L.carrier.wilsonPlaq)
          L.carrier.wilsonPlaq (β_lat m) (MvPolynomial.X x) 1 ^ k *
        heightVar (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField L.carrier.wilsonPlaq)
          L.carrier.wilsonPlaq (β_lat m) (MvPolynomial.X x) 0 ≤
        heightVar (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField L.carrier.wilsonPlaq)
          L.carrier.wilsonPlaq (β_lat m) (MvPolynomial.X x) k *
        heightVar (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField L.carrier.wilsonPlaq)
          L.carrier.wilsonPlaq (β_lat m) (MvPolynomial.X x) 0 ^ k) := by
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.carrier.two_le_dim
  have hcut_pos : 0 < 1 / (48 * (L.repDim : ℝ)) := by positivity
  have h48d_le_96 : 1 / (48 * (L.repDim : ℝ)) ≤ 1 / 96 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcut_lt_92 : 1 / (48 * (L.repDim : ℝ)) < 1 / 92 := by linarith [h48d_le_96]
  have hn8 : ∀ m : ℕ, 8 ≤ n m := fun m ↦ by
    have := hN0 m
    have := hN64 m
    omega
  obtain ⟨β_lat, hwin, hvar⟩ := carrier_cube_schedule_near L.carrier N_lat n hN0 hn8 a_lat ha
    x hR ht₀ hbdd hpos hre htight h2 hroom (fun _ ↦ 0)
    (fun _ ↦ 1 / (48 * (L.repDim : ℝ))) (fun _ ↦ hcut_pos)
  refine ⟨β_lat, fun m ↦ ?_, fun m ↦ ?_, hvar, fun m J k hkJ hhigh ↦ ?_⟩
  · have h0 : 0 < β_lat m := (hwin m).1
    have h48 : β_lat m < 1 / (48 * (L.repDim : ℝ)) := by simpa using (hwin m).2
    exact ⟨h0, h48, h48.trans hcut_lt_92⟩
  · have h0 : 0 ≤ β_lat m := (hwin m).1.le
    have h48 : β_lat m ≤ 1 / (48 * (L.repDim : ℝ)) := (by simpa using (hwin m).2 : β_lat m < _).le
    exact (carrier_uniform_cold_band L.carrier).1 h0 h48 (hN64 m)
  · have hmem : (MvPolynomial.X x : MvPolynomial Sym ℝ) ∈ boxAlg t₀ R :=
      MvPolynomial.X_mem_supported.mpr ⟨hpos, hbdd⟩
    have hlow : ((1 : ℕ) : ℝ) * a_lat m ≤ t₀ := by
      push_cast
      linarith [h2 m, ha m]
    have hhigh' : R + a_lat m * (J : ℝ) + ((1 : ℕ) : ℝ) * a_lat m < (n m : ℝ) * a_lat m := by
      push_cast
      linarith [hhigh]
    exact heightVar_pow_reading_le (N := cube4 (N_lat m)) (hN0 m)
      L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      (β_lat m) (ha m) (fun σ ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq σ)
      1 (fun σ U V h ↦ plaqCubeCellField_local L.carrier.wilsonPlaq σ U V h)
      (fun σ v U ↦ plaqCubeCellField_shift L.carrier.wilsonPlaq σ v U)
      (fun σ U ↦ plaqCubeCellField_cellRefl0 L.carrier.wilsonPlaq L.carrier.wilsonPlaq_conj
        L.carrier.wilsonPlaq_inv σ U)
      hR hlow J hhigh' hmem hkJ

/-- Standard `2 × 2` skew-symmetric matrix `!![0, 1; -1, 0]` for the two-sided symmetry control. -/
def skewMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- **TWO-SIDED SKEW-SYMMETRIC CONTROL (`skew2_trace_sq_neg`, `P4b`):**
    When symmetry `M.IsSymm` is dropped (`skewMat2ᵀ = -skewMat2 ≠ skewMat2`), at `T = 1` and `n = 1`
    the product `tr(M M T^0) tr(T^2) = (-2) * 2 = -4` is strictly less than `tr(M T)^2 = 0`. -/
theorem skew2_trace_sq_neg :
    ¬ skewMat2.IsSymm ∧
    Matrix.trace (skewMat2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 0 ∧
    Matrix.trace (skewMat2 * skewMat2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) = -4 ∧
    Matrix.trace (skewMat2 * skewMat2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) <
      Matrix.trace (skewMat2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [skewMat2] at h01
    norm_num at h01
  · simp [skewMat2, Matrix.trace, Fin.sum_univ_two]
  · simp [skewMat2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [skewMat2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

end

end Aperanton.TransferPositiveCoupling4D

#print axioms Aperanton.TransferPositiveCoupling4D.insGram_isSymm
#print axioms Aperanton.TransferPositiveCoupling4D.cluster_eigenvalue_sum_counterexample
#print axioms Aperanton.TransferPositiveCoupling4D.cluster_eigenvalue_sum_ineq_of_anti_comonotone
#print axioms Aperanton.TransferPositiveCoupling4D.cluster_eigenvalue_hankel_cs
#print axioms Aperanton.TransferPositiveCoupling4D.cluster_eigenvalue_sum_ineq
#print axioms Aperanton.TransferPositiveCoupling4D.symm_trace_variance_ineq
#print axioms Aperanton.TransferPositiveCoupling4D.symm_psd_trace_variance_ineq
#print axioms Aperanton.TransferPositiveCoupling4D.ymExpect4D_adjacent_slice_cov_nonneg
#print axioms Aperanton.TransferPositiveCoupling4D.carrier_simultaneous_swapDefect_and_cube_latVar_schedule
#print axioms Aperanton.TransferPositiveCoupling4D.simpleLie_cold_and_positive_cube_schedule
#print axioms Aperanton.TransferPositiveCoupling4D.skew2_trace_sq_neg
