/-
  Aperanton/WilsonExcitedTrace4D.lean -- THE EXCITED TRACE OF THE TRANSFER MATRIX OF THE WILSON
  MEASURE IS PINNED BY THE SWAP DEFECT.

  `ExcitedTraceAtTheBar` is about finite families of reals.  This module ties it to the Wilson
  measure: the family is the family of the ratios of the eigenvalues of the truncated transfer
  matrix `gramSlice` of the slice, whose traces of powers are the truncated partition functions
  (`polyPartition4D_eq_trace_pow`).

  What is proved, for every compact group with the tree's instances, every continuous unitary
  representation `R`, every `β ≥ 0`, every truncation degree `K`, every time `L > 0` and every
  spatial sides `M`:
   1. `poly_family`: with `λ` the eigenvalues of `gramSlice` and `i₀` an index of the largest,
      the family `w i = ((λ i / λ i₀)^L)^(1/4)` (and `w i₀ = 0`) has
      `polyAxis0Defect = ExcitedTrace.defect w`.
   2. `poly_excited_trace_window`:
      `exp(polyAxis0Defect / 2) - 1 ≤ Σ_{i ≠ i₀} (λ i / λ i₀)^L ≤ exp(polyAxis0Defect) - 1`.
   3. `poly_exists_state`: if `polyAxis0Defect > 0`, some `i ≠ i₀` has
      `(exp(polyAxis0Defect / 2) - 1)² ≤ (λ i / λ i₀)^L · (Σ_{j ≠ i₀} √((λ j / λ i₀)^L))²`.
   4. `excited_trace_eventually_window`: for every `ε > 0` and all large `K`, the same window
      with the exact defect `exactAxis0Defect ∓ ε`.
   5. `su2_bar_excited_trace_window`: for SU(2) at the last cold coupling of a rung, where the
      defect is exactly `1/80`: for every `ε > 0` and all large `K`,
      `exp((1/80 - ε)/2) - 1 ≤ Σ_{i ≠ i₀} (λ i / λ i₀)^N ≤ exp(1/80 + ε) - 1`.

   6. `finite_gap_of_correlation_limits`: on one reconstruction datum, a state `ψ` orthogonal
      to the vacuum, a family converging to `‖ψ‖²` and at most `B`, a family converging to
      `⟪ψ, P_t ψ⟫` and at least `ε > 0`, at one time `t > 0`: `ψ ≠ 0`, and every `Δ` with
      `OSHasMassGap D Δ` is at most `log (B / ε) / t`.
   7. `timeAxis_gap_le_of_correlation_limits`: the same on a time-axis datum, for the class of
      a centred observable of positive time, read on its reflected pairings.
   8. `slice_gap_le_of_surviving_correlation`: on the datum of the time-slice fields of a
      carrier at every schedule, with the two bounds asked of the lattice states of the rungs
      along the hyperfilter; the convergence to the datum is `tendsto_evLat`.
   9. `su2_lastCold_gap_le_of_surviving_correlation`: for SU(2) along the last cold couplings,
      the gap `(13/80)/(M a_UV)` of `su2_slice_gap_along_lastCold` is at most
      `log (B / ε) / t`, and the datum holds a state orthogonal to the vacuum that is not zero.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ExcitedTraceAtTheBar
import Aperanton.SliceGapAlongLastCold

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.WilsonExcitedTrace4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D Aperanton.LastColdCoupling
open Aperanton.SliceGapAlongLastCold Aperanton.ExcitedTrace

noncomputable section

section Tie

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE FAMILY OF `ExcitedTraceAtTheBar` IS THE FAMILY OF THE EIGENVALUE RATIOS OF THE
TRUNCATED TRANSFER MATRIX.** -/
theorem poly_family {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K L : ℕ)
    (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] [DecidableEq (SliceMode M d K)] :
    letI : NeZero L := ⟨hL.ne'⟩
    ∃ (i₀ : SliceMode M d K) (w : SliceMode M d K → ℝ),
      0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ ∧
      (∀ i, (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ∧
      (∀ i, |w i| ≤ 1) ∧
      (∀ i, i ≠ i₀ → w i ^ 4 = ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L) ∧
      w i₀ = 0 ∧
      P w 4 = ∑ i ∈ Finset.univ.erase i₀,
        ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
          (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L ∧
      P w 2 = ∑ i ∈ Finset.univ.erase i₀,
        Real.sqrt (((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
          (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L) ∧
      polyAxis0Defect G R β K L M = defect w := by
  have hNZ : NeZero L := ⟨hL.ne'⟩
  have h2NZ : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
  have htr1 : 1 ≤ ((gramSlice G M R β (K := K)) ^ 1).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
    rwa [polyPartition4D_eq_trace_pow G R hβ 0 M] at h1
  rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (gramSlice_isHermitian G M R β (K := K)) 1]
    at htr1
  simp only [pow_one] at htr1
  have hne_univ : (Finset.univ : Finset (SliceMode M d K)).Nonempty :=
    ⟨fun _ ↦ default, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (gramSlice_isHermitian G M R β (K := K)).eigenvalues hne_univ
  have hmax : ∀ i, (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
      (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ := fun i ↦
    hi₀_max i (Finset.mem_univ i)
  have hlam0_pos : 0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ := by
    by_contra hle
    have hle' := not_lt.mp hle
    have hsum_le : ∑ i : SliceMode M d K,
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hmax i) hle'
    linarith
  -- the ratios
  have hq0 : ∀ i, 0 ≤ (gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
      (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ := fun i ↦
    div_nonneg (gramSlice_eigenvalues_nonneg G M R β i) hlam0_pos.le
  have hq1 : ∀ i, (gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
      (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ ≤ 1 := fun i ↦
    (div_le_one hlam0_pos).mpr (hmax i)
  -- the family
  obtain ⟨w, hwdef⟩ : ∃ w : SliceMode M d K → ℝ, ∀ i, w i = if i = i₀ then 0 else
      Real.sqrt (Real.sqrt (((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L)) := ⟨_, fun _ ↦ rfl⟩
  have hw0 : w i₀ = 0 := by rw [hwdef]; simp
  have hwne : ∀ i, i ≠ i₀ → w i =
      Real.sqrt (Real.sqrt (((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L)) := fun i hi ↦ by
    rw [hwdef]; simp [hi]
  have hw2 : ∀ i, i ≠ i₀ → w i ^ 2 =
      Real.sqrt (((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L) := fun i hi ↦ by
    rw [hwne i hi, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hw4 : ∀ i, i ≠ i₀ → w i ^ 4 =
      ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L := fun i hi ↦ by
    have e : w i ^ 4 = (w i ^ 2) ^ 2 := by ring
    rw [e, hw2 i hi, Real.sq_sqrt (pow_nonneg (hq0 i) L)]
  have hw8 : ∀ i, i ≠ i₀ → w i ^ 8 =
      ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ (2 * L) := fun i hi ↦ by
    have e : w i ^ 8 = (w i ^ 4) ^ 2 := by ring
    rw [e, hw4 i hi, ← pow_mul, mul_comm]
  have hwabs : ∀ i, |w i| ≤ 1 := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, hw0, abs_zero]
      exact zero_le_one
    · rw [hwne i hi, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hy1 : ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
          (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L ≤ 1 :=
        pow_le_one₀ (hq0 i) (hq1 i)
      exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hy1)
  -- the power sums
  have hP4 : P w 4 = ∑ i ∈ Finset.univ.erase i₀,
      ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L := by
    have h := Finset.sum_erase (Finset.univ : Finset (SliceMode M d K)) (f := fun i ↦ w i ^ 4)
      (a := i₀) (by show w i₀ ^ 4 = 0; rw [hw0]; norm_num)
    calc P w 4 = ∑ i ∈ Finset.univ.erase i₀, w i ^ 4 := h.symm
      _ = _ := Finset.sum_congr rfl fun i hi ↦ hw4 i (Finset.ne_of_mem_erase hi)
  have hP8 : P w 8 = ∑ i ∈ Finset.univ.erase i₀,
      ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ (2 * L) := by
    have h := Finset.sum_erase (Finset.univ : Finset (SliceMode M d K)) (f := fun i ↦ w i ^ 8)
      (a := i₀) (by show w i₀ ^ 8 = 0; rw [hw0]; norm_num)
    calc P w 8 = ∑ i ∈ Finset.univ.erase i₀, w i ^ 8 := h.symm
      _ = _ := Finset.sum_congr rfl fun i hi ↦ hw8 i (Finset.ne_of_mem_erase hi)
  have hP2 : P w 2 = ∑ i ∈ Finset.univ.erase i₀,
      Real.sqrt (((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L) := by
    have h := Finset.sum_erase (Finset.univ : Finset (SliceMode M d K)) (f := fun i ↦ w i ^ 2)
      (a := i₀) (by show w i₀ ^ 2 = 0; rw [hw0]; norm_num)
    calc P w 2 = ∑ i ∈ Finset.univ.erase i₀, w i ^ 2 := h.symm
      _ = _ := Finset.sum_congr rfl fun i hi ↦ hw2 i (Finset.ne_of_mem_erase hi)
  -- the partition functions through the eigenvalues
  have hrn_nn : ∀ n : ℕ, 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ n := fun n ↦
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (hq0 i) n
  have htrace_decomp : ∀ n : ℕ, (hn : 0 < n) →
      letI : NeZero n := ⟨hn.ne'⟩
      polyPartition4D G R β K (cons4 n M) =
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ ^ n *
          (1 + ∑ i ∈ Finset.univ.erase i₀,
            ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
              (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ n) := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [polyPartition4D_eq_trace_pow G R hβ m M,
      Aperanton.trace_pow_eq_sum_eigenvalues_pow _ (gramSlice_isHermitian G M R β (K := K))
        (m + 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hlam0_pos.ne')]
  have hdef : polyAxis0Defect G R β K L M = SwapDefectSpine.swapDefect (P w 4) (P w 8) := by
    unfold polyAxis0Defect
    rw [htrace_decomp L hL, htrace_decomp (2 * L) (Nat.mul_pos two_pos hL), hP4, hP8]
    exact SwapDefectSpine.swapDefect_vacuum_cancel _ hlam0_pos L _ _ (hrn_nn L) (hrn_nn (2 * L))
  have hdefw : defect w = SwapDefectSpine.swapDefect (P w 4) (P w 8) := by
    unfold defect SwapDefectSpine.swapDefect
    have h4 := P4_nonneg w
    have h8 := P8_nonneg w
    have hne1 : (1 + P w 4) ^ 2 ≠ 0 := by positivity
    have hne2 : 1 + P w 8 ≠ 0 := by positivity
    rw [Real.log_div hne1 hne2, Real.log_pow]
    push_cast
    ring
  exact ⟨i₀, w, hlam0_pos, hmax, hwabs, hw4, hw0, hP4, hP2, by rw [hdef, hdefw]⟩

/-- **THE EXCITED TRACE OF THE TRUNCATED TRANSFER MATRIX IS PINNED BY THE TRUNCATED DEFECT.** -/
theorem poly_excited_trace_window {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (K L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    [DecidableEq (SliceMode M d K)] :
    letI : NeZero L := ⟨hL.ne'⟩
    ∃ i₀ : SliceMode M d K,
      0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ ∧
      (∀ i, (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ∧
      Real.exp (polyAxis0Defect G R β K L M / 2) - 1 ≤
        ∑ i ∈ Finset.univ.erase i₀,
          ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
            (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L ∧
      ∑ i ∈ Finset.univ.erase i₀,
          ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
            (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L ≤
        Real.exp (polyAxis0Defect G R β K L M) - 1 := by
  have hNZ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨i₀, w, hpos, hmax, hwabs, hw4, hw0, hP4, hP2, hdef⟩ := poly_family G R hβ K L hL M
  refine ⟨i₀, hpos, hmax, ?_, ?_⟩
  · have h := exp_half_defect_le_one_add_P4 w
    rw [← hdef, hP4] at h
    linarith
  · have h := one_add_P4_le_exp_defect hwabs
    rw [← hdef, hP4] at h
    linarith

/-- **A STATE FROM THE HALF-TIME SUM.**  If the truncated defect is positive, some excited
eigenvalue has its ratio at the time `L` bounded below by the defect and the half-time sum. -/
theorem poly_exists_state {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (K L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    [DecidableEq (SliceMode M d K)]
    (hdpos : letI : NeZero L := ⟨hL.ne'⟩; 0 < polyAxis0Defect G R β K L M) :
    letI : NeZero L := ⟨hL.ne'⟩
    ∃ i₀ i : SliceMode M d K, i ≠ i₀ ∧
      0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ ∧
      (∀ j, (gramSlice_isHermitian G M R β (K := K)).eigenvalues j ≤
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ∧
      (Real.exp (polyAxis0Defect G R β K L M / 2) - 1) ^ 2 ≤
        ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
          (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L *
        (∑ j ∈ Finset.univ.erase i₀,
          Real.sqrt (((gramSlice_isHermitian G M R β (K := K)).eigenvalues j /
            (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L)) ^ 2 := by
  have hNZ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨i₀, w, hpos, hmax, hwabs, hw4, hw0, hP4, hP2, hdef⟩ := poly_family G R hβ K L hL M
  have hnonempty : Nonempty (SliceMode M d K) := ⟨fun _ ↦ default⟩
  obtain ⟨i, hi⟩ := exists_ratio_ge_of_half_trace w
  rw [← hdef, hP2] at hi
  have hd : 0 < polyAxis0Defect G R β K L M := hdpos
  have hexp : 1 < Real.exp (polyAxis0Defect G R β K L M / 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hlhs : 0 < (Real.exp (polyAxis0Defect G R β K L M / 2) - 1) ^ 2 := by
    have : 0 < Real.exp (polyAxis0Defect G R β K L M / 2) - 1 := by linarith
    positivity
  have hne : i ≠ i₀ := by
    intro hEq
    rw [hEq, hw0] at hi
    norm_num at hi
    linarith
  refine ⟨i₀, i, hne, hpos, hmax, ?_⟩
  rw [← hw4 i hne]
  exact hi

open Classical in
/-- **THE WINDOW AT THE EXACT DEFECT, FOR ALL LARGE TRUNCATIONS.** -/
theorem excited_trace_eventually_window {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ i₀ : SliceMode M d K,
      0 < (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀ ∧
      (∀ i, (gramSlice_isHermitian G M R β (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ∧
      Real.exp ((exactAxis0Defect G R β L M - ε) / 2) - 1 ≤
        ∑ i ∈ Finset.univ.erase i₀,
          ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
            (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L ∧
      ∑ i ∈ Finset.univ.erase i₀,
          ((gramSlice_isHermitian G M R β (K := K)).eigenvalues i /
            (gramSlice_isHermitian G M R β (K := K)).eigenvalues i₀) ^ L ≤
        Real.exp (exactAxis0Defect G R β L M + ε) - 1 := by
  have hL : 0 < L := NeZero.pos L
  have ht := tendsto_polyAxis0Defect G R hβ L M
  have h1 := (tendsto_order.1 ht).1 (exactAxis0Defect G R β L M - ε) (by linarith)
  have h2 := (tendsto_order.1 ht).2 (exactAxis0Defect G R β L M + ε) (by linarith)
  filter_upwards [h1, h2] with K hK1 hK2
  obtain ⟨i₀, hpos, hmax, hlo, hhi⟩ := poly_excited_trace_window G R hβ K L hL M
  refine ⟨i₀, hpos, hmax, le_trans ?_ hlo, le_trans hhi ?_⟩
  · have := Real.exp_le_exp.mpr
      (show (exactAxis0Defect G R β L M - ε) / 2 ≤ polyAxis0Defect G R β K L M / 2 by linarith)
    linarith
  · have := Real.exp_le_exp.mpr
      (show polyAxis0Defect G R β K L M ≤ exactAxis0Defect G R β L M + ε by linarith)
    linarith

end Tie

open Classical in
/-- **FOR SU(2) AT THE LAST COLD COUPLING OF A RUNG**, where the swap defect is exactly `1/80`:
for all large truncations the excited trace of the transfer matrix at the time of the rung lies
between `exp((1/80 - ε)/2) - 1` and `exp(1/80 + ε) - 1`. -/
theorem su2_bar_excited_trace_window (M : ℕ) [NeZero M] (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ i₀ : SliceMode (spatSides M m) 2 K,
      0 < (gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
        (lastColdSchedule M m) (K := K)).eigenvalues i₀ ∧
      (∀ i, (gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
          (lastColdSchedule M m) (K := K)).eigenvalues i ≤
        (gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
          (lastColdSchedule M m) (K := K)).eigenvalues i₀) ∧
      Real.exp ((1 / 80 - ε) / 2) - 1 ≤
        ∑ i ∈ Finset.univ.erase i₀,
          ((gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
              (lastColdSchedule M m) (K := K)).eigenvalues i /
            (gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
              (lastColdSchedule M m) (K := K)).eigenvalues i₀) ^ rungN M m ∧
      ∑ i ∈ Finset.univ.erase i₀,
          ((gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
              (lastColdSchedule M m) (K := K)).eigenvalues i /
            (gramSlice_isHermitian SU2Group (spatSides M m) su2GaugeCarrier.rep
              (lastColdSchedule M m) (K := K)).eigenvalues i₀) ^ rungN M m ≤
        Real.exp (1 / 80 + ε) - 1 := by
  have hM : 0 < M := NeZero.pos M
  have hb : 0 ≤ lastColdSchedule M m := (lastCold_pos (rungN_pos hM m)).le
  have hbar := bar_along_lastColdSchedule hM m
  rw [swapDefect4D_rung su2GaugeCarrier (lastColdSchedule M m) M m, max_eq_left hb] at hbar
  have h := excited_trace_eventually_window SU2Group su2GaugeCarrier.rep hb (rungN M m)
    (spatSides M m) hε
  rw [hbar] at h
  exact h

/-! ## A correlation that survives at one positive time -/

section CorrelationWitness

open scoped RealInnerProductSpace

/-- **A CORRELATION THAT SURVIVES AT ONE POSITIVE TIME BOUNDS EVERY GAP FROM ABOVE.** On one
reconstruction datum: a state `ψ` orthogonal to the vacuum, a family of reals converging to
`‖ψ‖ ^ 2` and at most `B` along a filter, a family converging to `⟪ψ, P_t ψ⟫` and at least
`ε > 0` along it, at one time `t > 0`. Then `ψ ≠ 0`, and every `Δ` with `OSHasMassGap D Δ` is at
most `log (B / ε) / t`. -/
theorem finite_gap_of_correlation_limits {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : OSData E} {ψ : OSHilbert D} {t B ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (horth : ⟪osVacuum D, ψ⟫ = 0) {ι : Type*} {l : Filter ι} [l.NeBot]
    {c₀ c : ι → ℝ} (h₀ : Tendsto c₀ l (𝓝 (‖ψ‖ ^ 2)))
    (hc : Tendsto c l (𝓝 ⟪ψ, osSemigroup D t ψ⟫))
    (hB : ∀ᶠ i in l, c₀ i ≤ B) (hl : ∀ᶠ i in l, ε ≤ c i) :
    ψ ≠ 0 ∧ ∀ Δ : ℝ, OSHasMassGap D Δ → Δ ≤ Real.log (B / ε) / t := by
  have hu : ‖ψ‖ ^ 2 ≤ B := le_of_tendsto h₀ hB
  have hd : ε ≤ ⟪ψ, osSemigroup D t ψ⟫ := ge_of_tendsto hc hl
  constructor
  · intro hx
    rw [hx, inner_zero_left] at hd
    exact he.not_ge hd
  intro Δ hgap
  have hv := hd.trans (((hgap.2.1 ht.le ψ horth).2).trans
    (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le))
  have hp : Real.exp (Δ * t) ≤ B / ε := by
    rw [le_div_iff₀ he, mul_comm]
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div] at hv
    exact (le_div_iff₀ (Real.exp_pos _)).mp hv
  rw [le_div_iff₀ ht]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp)).mpr hp

/-- **THE SAME ON A TIME-AXIS DATUM, FOR THE CLASS OF ONE OBSERVABLE.** A centred observable
`x` of positive time, a family of reals converging to the reflected pairing of `x` with itself
and at most `B` along a filter, a family converging to the reflected pairing of `x` with its
translate by `t > 0` and at least `ε > 0` along it. Then the class of `x` is orthogonal to the
vacuum and is not zero, and every `Δ` with `OSHasMassGap` of the datum is at most
`log (B / ε) / t`. -/
theorem timeAxis_gap_le_of_correlation_limits (𝔗 : TimeAxisDatum) (x : 𝔗.Pos)
    (hcen : 𝔗.ev (x : 𝔗.Obs) = 0) {t B ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    {ι : Type*} {l : Filter ι} [l.NeBot] {c₀ c : ι → ℝ}
    (h₀ : Tendsto c₀ l (𝓝 (𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)))))
    (hc : Tendsto c l (𝓝 (𝔗.ev (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans t (x : 𝔗.Obs)))))
    (hB : ∀ᶠ i in l, c₀ i ≤ B) (hl : ∀ᶠ i in l, ε ≤ c i) :
    ⟪osVacuum 𝔗.toOSData, osEmbed 𝔗.toOSData x⟫ = 0 ∧ osEmbed 𝔗.toOSData x ≠ 0 ∧
      ∀ Δ : ℝ, OSHasMassGap 𝔗.toOSData Δ → Δ ≤ Real.log (B / ε) / t := by
  have hS0 : 𝔗.toOSData.S x x = 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) := by
    change 𝔗.rpForm x x = _
    rw [TimeAxisDatum.rpForm_apply]
  have hS1 : 𝔗.toOSData.S x (𝔗.toOSData.shift t x) =
      𝔗.ev (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans t (x : 𝔗.Obs)) := by
    change 𝔗.rpForm x (𝔗.posShift t x) = _
    rw [TimeAxisDatum.rpForm_apply, 𝔗.posShift_coe ht.le]
  have hS2 : 𝔗.toOSData.S 𝔗.toOSData.u0 x = 𝔗.ev (x : 𝔗.Obs) := by
    change 𝔗.rpForm 1 x = _
    rw [TimeAxisDatum.rpForm_apply]
    simp
  have horth : ⟪osVacuum 𝔗.toOSData, osEmbed 𝔗.toOSData x⟫ = 0 := by
    rw [osVacuum, osEmbed_inner, hS2, hcen]
  have hn : ‖osEmbed 𝔗.toOSData x‖ ^ 2 = 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) := by
    rw [osEmbed_norm_sq, hS0]
  have hi : ⟪osEmbed 𝔗.toOSData x, osSemigroup 𝔗.toOSData t (osEmbed 𝔗.toOSData x)⟫ =
      𝔗.ev (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans t (x : 𝔗.Obs)) := by
    rw [osSemigroup_embed _ ht.le, osEmbed_inner, hS1]
  have h := finite_gap_of_correlation_limits ht he horth (by rw [hn]; exact h₀)
    (by rw [hi]; exact hc) hB hl
  exact ⟨horth, h.1, h.2⟩

/-- **ON THE DATUM OF THE TIME-SLICE FIELDS OF A CARRIER, AT EVERY SCHEDULE.** A centred
observable `x` of positive time whose lattice states along the rungs have the reflected pairing
of `x` with itself at most `B`, and the reflected pairing of `x` with its translate by `t > 0`
at least `ε > 0`, along the hyperfilter in the rung. Then the datum holds a state orthogonal to
the vacuum that is not zero, and every `Δ` with `OSHasMassGap` of the datum is at most
`log (B / ε) / t`. The convergence of the lattice states to the datum is `tendsto_evLat`. -/
theorem slice_gap_le_of_surviving_correlation
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]
    (ha : 0 < a_UV) {x : Obs G M} (hx : x ∈ posAlg G M) (hcen : ev C β M ha x = 0)
    {t B ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (hB : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      evLat C β M ha m (reflAlg x * x) ≤ B)
    (hl : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ε ≤ evLat C β M ha m (reflAlg x * transAlg t x)) :
    (∃ ψ : OSHilbert (sliceDatum C β M ha).toOSData,
        ⟪osVacuum (sliceDatum C β M ha).toOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
      ∀ Δ : ℝ, OSHasMassGap (sliceDatum C β M ha).toOSData Δ → Δ ≤ Real.log (B / ε) / t := by
  have := (Filter.hyperfilter ℕ).neBot
  have h := timeAxis_gap_le_of_correlation_limits (sliceDatum C β M ha)
    (⟨x, hx⟩ : (sliceDatum C β M ha).Pos) hcen ht he
    (tendsto_evLat C β M ha (reflAlg x * x))
    (tendsto_evLat C β M ha (reflAlg x * transAlg t x)) hB hl
  exact ⟨⟨_, h.1, h.2.1⟩, h.2.2⟩

/-- **ON THE DATUM OF SU(2) ALONG THE LAST COLD COUPLINGS, BOTH SIDES.** A centred observable
`x` of positive time whose lattice states along the rungs, at the last cold couplings, have the
reflected pairing of `x` with itself at most `B` and the reflected pairing of `x` with its
translate by `t > 0` at least `ε > 0`, along the hyperfilter in the rung. Then the datum holds
a state orthogonal to the vacuum that is not zero, and the gap `(13 / 80) / (M a_UV)` of
`su2_slice_gap_along_lastCold` is at most `log (B / ε) / t`. -/
theorem su2_lastCold_gap_le_of_surviving_correlation (M : ℕ) [NeZero M] {a_UV : ℝ}
    (ha : 0 < a_UV) {x : Obs SU2Group M} (hx : x ∈ posAlg SU2Group M)
    (hcen : ev su2GaugeCarrier (lastColdSchedule M) M ha x = 0)
    {t B ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (hB : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      evLat su2GaugeCarrier (lastColdSchedule M) M ha m (reflAlg x * x) ≤ B)
    (hl : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ε ≤ evLat su2GaugeCarrier (lastColdSchedule M) M ha m (reflAlg x * transAlg t x)) :
    (∃ ψ : OSHilbert (sliceDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData,
        ⟪osVacuum (sliceDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData, ψ⟫ = 0 ∧
          ψ ≠ 0) ∧
      (13 / 80 : ℝ) / ((M : ℝ) * a_UV) ≤ Real.log (B / ε) / t := by
  have h := slice_gap_le_of_surviving_correlation su2GaugeCarrier (lastColdSchedule M) M ha
    hx hcen ht he hB hl
  exact ⟨h.1, h.2 _ (su2_slice_gap_along_lastCold M ha)⟩

end CorrelationWitness

end

end Aperanton.WilsonExcitedTrace4D

#print axioms Aperanton.WilsonExcitedTrace4D.poly_family
#print axioms Aperanton.WilsonExcitedTrace4D.poly_excited_trace_window
#print axioms Aperanton.WilsonExcitedTrace4D.poly_exists_state
#print axioms Aperanton.WilsonExcitedTrace4D.excited_trace_eventually_window
#print axioms Aperanton.WilsonExcitedTrace4D.su2_bar_excited_trace_window
#print axioms Aperanton.WilsonExcitedTrace4D.finite_gap_of_correlation_limits
#print axioms Aperanton.WilsonExcitedTrace4D.timeAxis_gap_le_of_correlation_limits
#print axioms Aperanton.WilsonExcitedTrace4D.slice_gap_le_of_surviving_correlation
#print axioms Aperanton.WilsonExcitedTrace4D.su2_lastCold_gap_le_of_surviving_correlation

